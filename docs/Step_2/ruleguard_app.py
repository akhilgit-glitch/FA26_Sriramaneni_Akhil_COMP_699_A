"""RuleGuard: local business rule analysis and resolution.
Run: python -m streamlit run ruleguard_app.py
Verification: python ruleguard_app.py --self-test
Dependencies: Python 3.10+, Streamlit 1.30+, pandas 1.5+.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import hmac
import secrets
import os
import io
import itertools
import json
import math
import sqlite3
import tempfile
import time
import unittest
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

DB = Path(os.environ.get('RULEGUARD_DB', str(Path(__file__).with_name('ruleguard.db')))).expanduser().resolve()
OPS = ('==', '!=', '>', '>=', '<', '<=')
TYPES = ('number', 'text', 'boolean')
STATUSES = ('open', 'under review', 'resolved')
LIMIT = 100000


def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def dump(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, allow_nan=False)


def typed(value, kind):
    """Convert input without silently accepting invalid Boolean or numeric values."""
    if kind == 'number':
        if isinstance(value, bool):
            raise ValueError('Boolean is not a number')
        result = float(value)
        if not math.isfinite(result):
            raise ValueError('Number must be finite')
        return result
    if kind == 'boolean':
        if isinstance(value, bool):
            return value
        if str(value).lower() in ('true', 'false'):
            return str(value).lower() == 'true'
        raise ValueError('Use true or false')
    if kind == 'text' and isinstance(value, str):
        return value
    raise ValueError('Invalid text or data type')


def validate_rule(raw):
    """Validate and normalize a rule before persistence or evaluation."""
    name = str(raw.get('name', '')).strip()
    decision = str(raw.get('decision', '')).strip()
    if not name or not decision:
        raise ValueError('Rule name and decision are required')
    priority = int(raw.get('priority', 100))
    if not 0 <= priority <= 1000000:
        raise ValueError('Priority must be between 0 and 1000000')
    logic = raw.get('logic', 'AND')
    if logic not in ('AND', 'OR'):
        raise ValueError('Logic must be AND or OR')
    conditions = raw.get('conditions')
    if not isinstance(conditions, list) or not conditions:
        raise ValueError('At least one condition is required')
    normalized = []
    fields = {}
    for c in conditions:
        field = str(c.get('field', '')).strip()
        kind = c.get('type')
        op = c.get('op')
        if not field or kind not in TYPES or op not in OPS:
            raise ValueError('Invalid field, type or operator')
        if kind != 'number' and op not in ('==', '!='):
            raise ValueError('Text and Boolean support equality and inequality only')
        if field in fields and fields[field] != kind:
            raise ValueError('Inconsistent field type')
        fields[field] = kind
        normalized.append(dict(field=field, type=kind, op=op, value=typed(c['value'], kind)))
    return dict(name=name, decision=decision, priority=priority, logic=logic,
                conditions=normalized, active=bool(raw.get('active', True)))


def compare(a, op, b):
    if op == '==': return a == b
    if op == '!=': return a != b
    if op == '>': return a > b
    if op == '>=': return a >= b
    if op == '<': return a < b
    if op == '<=': return a <= b
    raise ValueError('Unsupported operator')


def evaluate_rule(rule, inputs):
    results = []
    for c in rule['conditions']:
        if c['field'] not in inputs:
            raise ValueError('Missing input: ' + c['field'])
        results.append(compare(typed(inputs[c['field']], c['type']), c['op'], c['value']))
    return all(results) if rule['logic'] == 'AND' else any(results)


def ordered(rules):
    return sorted((r for r in rules if r.get('active', True)), key=lambda r: (r['priority'], r['id']))


def evaluate_inputs(rules, inputs):
    matches = [r for r in ordered(rules) if evaluate_rule(r, inputs)]
    return {'matched': [r['id'] for r in matches], 'decisions': [r['decision'] for r in matches],
            'effective': matches[0]['decision'] if matches else None}


def representatives(conditions):
    """Partition each supported domain into truth-equivalent cells.
    Numeric cells use finite IEEE floating-point values, matching runtime evaluation.
    """
    fields = {}
    for c in conditions:
        kind, values = fields.setdefault(c['field'], (c['type'], set()))
        if kind != c['type']:
            raise ValueError('Field types must agree across rules')
        values.add(c['value'])
    result = {}
    for field, (kind, values) in sorted(fields.items()):
        if kind == 'boolean':
            result[field] = [False, True]
        elif kind == 'text':
            other = '__other__'
            while other in values:
                other += '_'
            result[field] = sorted(values) + [other]
        else:
            vals = sorted(values)
            candidates = set(vals)
            for v in vals:
                for direction in (-math.inf, math.inf):
                    neighbor = math.nextafter(v, direction)
                    if math.isfinite(neighbor):
                        candidates.add(neighbor)
            result[field] = sorted(candidates)
    return result


def witness(required, excluded=(), limit=LIMIT):
    """Find a satisfying input, or explicitly return unknown at the search bound."""
    domains = representatives([c for r in [*required, *excluded] for c in r['conditions']])
    for index, values in enumerate(itertools.product(*domains.values())):
        if index >= limit:
            return 'unknown', None
        inputs = dict(zip(domains, values))
        if all(evaluate_rule(r, inputs) for r in required) and not any(evaluate_rule(r, inputs) for r in excluded):
            return 'yes', inputs
    return 'no', None


def signature(rule):
    return dump([rule['logic'], sorted(dump(c) for c in rule['conditions']), rule['decision']])


def analyze_rules(rules):
    """Detect pair conflicts and priority shadowing with bounded exact-domain search."""
    rules = ordered(rules)
    issues = []
    def add(kind, group, evidence, explanation):
        ids = [r['id'] for r in group]
        issues.append(dict(kind=kind, rules=ids, evidence=evidence, explanation=explanation,
                           key=hashlib.sha256(dump([kind, sorted(ids)]).encode()).hexdigest()))
    viable = []
    for rule in rules:
        state, example = witness([rule])
        if state == 'no':
            add('Impossible rule', [rule], None, 'No supported input satisfies all required conditions: ' + dump(rule['conditions']))
        else:
            viable.append(rule)
            if state == 'unknown':
                add('Inconclusive', [rule], None, 'Satisfiability search reached its bound')
    for a, b in itertools.combinations(viable, 2):
        state, example = witness([a, b])
        if state == 'unknown':
            add('Inconclusive', [a,b], None, 'Overlap search reached its bound')
        elif state == 'yes':
            kind = 'Contradictory decisions' if a['decision'] != b['decision'] else 'Overlapping rules'
            add(kind, [a,b], example, f"{a['name']} and {b['name']} match {dump(example)}; decisions: {a['decision']} / {b['decision']}")
            if signature(a) == signature(b):
                add('Duplicate rules', [a,b], example, 'Identical normalized conditions and decision')
    for index, rule in enumerate(viable):
        if not index:
            continue
        earlier = viable[:index]
        state, example = witness([rule], earlier)
        if state == 'no':
            add('Unreachable rule', [rule], None, 'Every satisfying input is covered by higher precedence rules: ' + dump([r['id'] for r in earlier]))
        elif state == 'unknown':
            add('Inconclusive reachability', [rule], None, 'Priority coverage search reached its bound')
    return issues


SCHEMA = '''
CREATE TABLE IF NOT EXISTS accounts(id INTEGER PRIMARY KEY, username TEXT UNIQUE COLLATE NOCASE NOT NULL, salt TEXT NOT NULL, password_hash TEXT NOT NULL, failures INTEGER NOT NULL DEFAULT 0, locked_until REAL NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS account_audit(id INTEGER PRIMARY KEY, username TEXT NOT NULL, created TEXT NOT NULL, action TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS rule_sets(id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL, description TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS rules(id INTEGER PRIMARY KEY, set_id INTEGER NOT NULL REFERENCES rule_sets(id), body TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS analysis_runs(id INTEGER PRIMARY KEY, set_id INTEGER NOT NULL REFERENCES rule_sets(id), created TEXT NOT NULL, snapshot TEXT NOT NULL, elapsed REAL NOT NULL);
CREATE TABLE IF NOT EXISTS issues(id INTEGER PRIMARY KEY, run_id INTEGER NOT NULL REFERENCES analysis_runs(id), body TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'open', notes TEXT NOT NULL DEFAULT '');
CREATE TABLE IF NOT EXISTS test_cases(id INTEGER PRIMARY KEY, run_id INTEGER NOT NULL REFERENCES analysis_runs(id), inputs TEXT NOT NULL, result TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS rule_audit(id INTEGER PRIMARY KEY, set_id INTEGER NOT NULL, created TEXT NOT NULL, action TEXT NOT NULL, detail TEXT NOT NULL);
CREATE INDEX IF NOT EXISTS rules_set ON rules(set_id);
CREATE INDEX IF NOT EXISTS issues_run ON issues(run_id);
CREATE INDEX IF NOT EXISTS runs_set ON analysis_runs(set_id);
'''


@contextmanager
def connection(path=DB):
    db = sqlite3.connect(path, timeout=15)
    db.row_factory = sqlite3.Row
    db.execute('PRAGMA foreign_keys=ON')
    try:
        with db:
            yield db
    finally:
        db.close()


def initialize(path=DB):
    with connection(path) as db:
        db.executescript(SCHEMA)
        db.execute('INSERT OR IGNORE INTO rule_sets(name,description) VALUES (?,?)', ('Default', 'Local business rules'))


def rows(sql, args=(), path=DB):
    with connection(path) as db:
        return [dict(r) for r in db.execute(sql, args)]


def load_rules(set_id, path=DB):
    return [dict(json.loads(r['body']), id=r['id']) for r in rows('SELECT id,body FROM rules WHERE set_id=? ORDER BY id', (set_id,), path)]


def audit(db, set_id, action, detail):
    db.execute('INSERT INTO rule_audit(set_id,created,action,detail) VALUES (?,?,?,?)', (set_id,now(),action,dump(detail)))


def save_rules(set_id, raw_rules, path=DB, edit_id=None):
    normalized = [validate_rule(r) for r in raw_rules]
    with connection(path) as db:
        existing = [json.loads(r['body']) for r in db.execute('SELECT id,body FROM rules WHERE set_id=?', (set_id,)) if r['id'] != edit_id]
        representatives([c for r in existing + normalized for c in r['conditions']])
        ids = []
        for rule in normalized:
            if edit_id is None:
                rid = db.execute('INSERT INTO rules(set_id,body) VALUES (?,?)', (set_id,dump(rule))).lastrowid
            else:
                if len(normalized) != 1:
                    raise ValueError('Edit exactly one rule')
                cursor = db.execute('UPDATE rules SET body=? WHERE id=? AND set_id=?', (dump(rule),edit_id,set_id))
                if cursor.rowcount != 1:
                    raise ValueError('Rule not found')
                rid = edit_id
            audit(db,set_id,'create' if edit_id is None else 'update',dict(id=rid,rule=rule))
            ids.append(rid)
        return ids


def delete_rule(set_id, rid, path=DB):
    with connection(path) as db:
        db.execute('DELETE FROM rules WHERE set_id=? AND id=?',(set_id,rid))
        audit(db,set_id,'delete',{'id':rid})


def run_analysis(set_id, path=DB):
    rules = load_rules(set_id,path)
    start = time.perf_counter()
    issues = analyze_rules(rules)
    elapsed = time.perf_counter()-start
    domains = representatives([c for r in ordered(rules) for c in r['conditions']])
    defaults = {k:v[0] for k,v in domains.items()}
    with connection(path) as db:
        rid = db.execute('INSERT INTO analysis_runs(set_id,created,snapshot,elapsed) VALUES (?,?,?,?)',(set_id,now(),dump(rules),elapsed)).lastrowid
        seen = set()
        for issue in issues:
            db.execute('INSERT INTO issues(run_id,body) VALUES (?,?)',(rid,dump(issue)))
            if issue['evidence'] is not None:
                inputs = dict(defaults, **issue['evidence'])
                key = dump(inputs)
                if key not in seen:
                    seen.add(key)
                    db.execute('INSERT INTO test_cases(run_id,inputs,result) VALUES (?,?,?)',(rid,key,dump(evaluate_inputs(rules,inputs))))
        return rid, len(issues), elapsed


def sample_rule(name, field, op, value, decision, priority=10, kind='number'):
    return dict(name=name, decision=decision, priority=priority, logic='AND', active=True,
                conditions=[dict(field=field,op=op,value=value,type=kind)])


def sample_rules():
    return [sample_rule('High value approval','amount','>=',1000,'Approve'),
            sample_rule('High value rejection','amount','>=',1500,'Reject',20),
            sample_rule('Duplicate approval','amount','>=',1000,'Approve',30),
            dict(name='Impossible amount',decision='Review',priority=40,logic='AND',conditions=[dict(field='amount',type='number',op='<',value=0),dict(field='amount',type='number',op='>=',value=0)])]


def export_csv(records):
    if not records:
        return ''
    output = io.StringIO()
    writer = csv.DictWriter(output, fieldnames=list(records[0]))
    writer.writeheader()
    for record in records:
        writer.writerow({k:dump(v) if isinstance(v,(dict,list)) else v for k,v in record.items()})
    return output.getvalue()


def password_digest(password, salt):
    """Derive a salted password verifier; plaintext passwords are never stored."""
    return hashlib.pbkdf2_hmac('sha256', password.encode(), bytes.fromhex(salt), 600000).hex()


def create_account(username, password, path=DB):
    """Bootstrap the single local administrator atomically."""
    username = username.strip()
    if not 3 <= len(username) <= 64 or not 12 <= len(password) <= 256:
        raise ValueError('Username: 3–64 characters; password: 12–256 characters.')
    salt = secrets.token_hex(32)
    digest = password_digest(password, salt)
    with connection(path) as db:
        db.execute('BEGIN IMMEDIATE')
        if db.execute('SELECT COUNT(*) FROM accounts').fetchone()[0]:
            raise ValueError('Local administrator already exists.')
        db.execute('INSERT INTO accounts(username,salt,password_hash) VALUES (?,?,?)', (username,salt,digest))
        db.execute('INSERT INTO account_audit(username,created,action) VALUES (?,?,?)',(username,now(),'Account created'))


def authenticate(username, password, path=DB):
    """Verify credentials and persist a temporary lock after repeated failures."""
    if len(password)>256 or len(username)>64:
        return False
    with connection(path) as db:
        db.execute('BEGIN IMMEDIATE')
        user = db.execute('SELECT * FROM accounts WHERE username=?',(username.strip(),)).fetchone()
        if not user or user['locked_until'] > time.time():
            return False
        valid = hmac.compare_digest(password_digest(password,user['salt']),user['password_hash'])
        failures = 0 if valid else user['failures']+1
        locked = time.time()+300 if failures>=5 else 0
        db.execute('UPDATE accounts SET failures=?,locked_until=? WHERE id=?',(0 if locked else failures,locked,user['id']))
        db.execute('INSERT INTO account_audit(username,created,action) VALUES (?,?,?)',(user['username'],now(),'Login successful' if valid else 'Login failed'))
        return valid


def change_password(username, old, new, path=DB):
    if not 12 <= len(new) <= 256:
        raise ValueError('New password must contain 12–256 characters.')
    if not authenticate(username,old,path):
        raise ValueError('Current password is incorrect or account temporarily locked.')
    salt=secrets.token_hex(32)
    with connection(path) as db:
        db.execute('UPDATE accounts SET salt=?,password_hash=? WHERE username=?',(salt,password_digest(new,salt),username))
        db.execute('INSERT INTO account_audit(username,created,action) VALUES (?,?,?)',(username,now(),'Password changed'))


STYLE = """
<style>
[data-testid="stSidebar"], [data-testid="stSidebarCollapsedControl"] {display:none!important;}
.stApp {background: #f1f4f8; color:#172638;}
.block-container {max-width: 1700px; padding: 2rem 3rem 4rem;}
[data-testid="stHeader"] {background:transparent;}
[data-testid="stMetric"] {background:linear-gradient(145deg,#ffffff,#edf2f8);border:1px solid #d8e1ec;border-radius:16px;padding:22px;box-shadow: 0 8px 0 -4px #cbd6e4,0 14px 28px -12px #8295ae;}
[data-testid="stVerticalBlockBorderWrapper"], [data-testid="stForm"] {border-radius:16px;background:#fff;border-color:#dce4ee;box-shadow:0 8px 24px -18px #536781;}
.stButton button, .stDownloadButton button, .stFormSubmitButton button {border-radius:9px;min-height:42px;box-shadow:0 3px 0 #c5d1df;}
.stButton button[kind="primary"], .stFormSubmitButton button[kind="primary"] {background:#183b60;color:white;border-color:#183b60;}
[data-testid="stDataFrame"] {border-radius:12px;overflow:hidden;}
.rg-banner {background:linear-gradient(120deg,#142c48,#31577b);color:#fff;padding:28px 34px;border-radius:18px;box-shadow:0 9px 0 -4px #a7b8ca,0 18px 30px -18px #223b55;margin-bottom:20px;}
.rg-banner h1 {color:white;margin:0;padding:0;}
.rg-banner p {color:#e1eaf5;margin:8px 0 0;}
</style>
"""


def login_screen(st):
    """Gate all workspace pages behind a local authenticated session."""
    if st.session_state.get('rg_user') and time.time()-st.session_state.get('rg_activity',0)<1800:
        st.session_state['rg_activity']=time.time()
        return True
    st.session_state.pop('rg_user',None)
    left, center, right = st.columns([1,2,1])
    with center:
        with st.container(border=True):
            first=not rows('SELECT id FROM accounts LIMIT 1')
            st.subheader('Initialize local workspace' if first else 'Secure workspace sign in')
            st.caption('Credentials and project data remain in your local SQLite database.')
            with st.form('authentication'):
                username=st.text_input('Username')
                password=st.text_input('Password',type='password')
                confirm=st.text_input('Confirm password',type='password') if first else None
                submit=st.form_submit_button('Create administrator' if first else 'Sign in',type='primary',use_container_width=True)
            if submit:
                try:
                    if first:
                        if password!=confirm: raise ValueError('Passwords do not match.')
                        create_account(username,password)
                    if authenticate(username,password):
                        st.session_state['rg_user']=username.strip()
                        st.session_state['rg_activity']=time.time()
                        st.rerun()
                    else: st.error('Invalid credentials or temporary account lock. Try again later.')
                except (ValueError,sqlite3.Error) as exc: st.error(str(exc))
    return False


def ui():
    import streamlit as st
    st.set_page_config(page_title='RuleGuard',layout='wide')
    initialize()
    st.markdown(STYLE,unsafe_allow_html=True)
    st.markdown('<div class="rg-banner"><h1>RuleGuard</h1><p>Business rule governance | Conflict detection and resolution</p></div>',unsafe_allow_html=True)
    if not login_screen(st): return
    sets = rows('SELECT * FROM rule_sets ORDER BY name')
    top=st.columns([3,2,1])
    set_id = top[0].selectbox('Active workspace',[r['id'] for r in sets],format_func=lambda i:next(r['name'] for r in sets if r['id']==i))
    top[1].caption('Authenticated local administrator')
    top[1].write(st.session_state['rg_user'])
    if top[2].button('Sign out',use_container_width=True):
        st.session_state.clear(); st.rerun()
    page = st.radio('Workspace navigation',['Dashboard','Manage Rules','Analyze Rules','Test Rules','Issue Review','Analysis History','Audit Trail','Rule Sets','Verification and Guide','Account'],horizontal=True,label_visibility='collapsed')
    st.divider()
    st.subheader(page)
    rules = load_rules(set_id)
    runs = rows('SELECT * FROM analysis_runs WHERE set_id=? ORDER BY id DESC',(set_id,))
    try:
        if page == 'Dashboard':
            cols=st.columns(4)
            cols[0].metric('Rules',len(rules)); cols[1].metric('Active',len(ordered(rules))); cols[2].metric('Analysis runs',len(runs))
            issues=rows('SELECT issues.* FROM issues JOIN analysis_runs ON issues.run_id=analysis_runs.id WHERE set_id=?',(set_id,))
            cols[3].metric('Unresolved',sum(i['status']!='resolved' for i in issues))
            st.write('Latest analysis summary')
            if runs:
                latest=[i for i in issues if i['run_id']==runs[0]['id']]
                for kind in sorted({json.loads(i['body'])['kind'] for i in latest}):
                    st.write(kind,sum(json.loads(i['body'])['kind']==kind for i in latest))
                summary=st.columns(3)
                summary[0].metric('Confirmed conflicts',sum(json.loads(i['body'])['kind']=='Contradictory decisions' for i in latest))
                summary[1].metric('Unreachable rules',sum(json.loads(i['body'])['kind']=='Unreachable rule' for i in latest))
                summary[2].metric('Resolved issues',sum(i['status']=='resolved' for i in latest))
                import pandas as pd
                counts=pd.Series([json.loads(i['body'])['kind'] for i in latest],dtype='object').value_counts()
                if not counts.empty: st.bar_chart(counts)
            with st.container(border=True):
                st.markdown('**Workspace overview**')
                st.caption('Rule inventory, priority-based evaluation, conflict evidence and resolution history are available from the top navigation.')
                st.dataframe([dict(ID=r['id'],Name=r['name'],Decision=r['decision'],Priority=r['priority'],Active=r['active']) for r in rules],use_container_width=True)
        elif page == 'Rule Sets':
            st.dataframe(sets)
            with st.form('new_set'):
                name=st.text_input('Name'); description=st.text_area('Description')
                if st.form_submit_button('Create rule set'):
                    if not name.strip(): raise ValueError('Name required')
                    with connection() as db: db.execute('INSERT INTO rule_sets(name,description) VALUES (?,?)',(name.strip(),description))
                    st.rerun()
        elif page == 'Manage Rules':
            query=st.text_input('Search rules').lower()
            status=st.selectbox('Filter',['All','Active','Inactive'])
            st.dataframe([r for r in rules if query in dump(r).lower() and (status=='All' or r['active']==(status=='Active'))])
            rid=st.selectbox('Create or edit',[None]+[r['id'] for r in rules],format_func=lambda i:'New rule' if i is None else str(i))
            original=next((r for r in rules if r['id']==rid),sample_rules()[0])
            with st.form('edit_'+str(rid)):
                name=st.text_input('Rule name',original['name'] if rid else '')
                decision=st.text_input('Decision',original['decision'] if rid else '')
                priority=st.number_input('Priority',0,1000000,original['priority'])
                logic=st.selectbox('Condition logic',['AND','OR'],index=int(original['logic']=='OR'))
                active=st.checkbox('Active',original['active'])
                conditions=st.text_area('Conditions (JSON array)',json.dumps(original['conditions'],indent=2))
                if st.form_submit_button('Save rule'):
                    save_rules(set_id,[dict(name=name,decision=decision,priority=priority,logic=logic,active=active,conditions=json.loads(conditions))],edit_id=rid)
                    st.success('Rule saved'); st.rerun()
            if rid and st.checkbox('Confirm deletion') and st.button('Delete rule'):
                delete_rule(set_id,rid); st.rerun()
            uploaded=st.file_uploader('Import JSON rules',type=['json'])
            if uploaded and st.button('Import rules'):
                data=json.loads(uploaded.getvalue()); save_rules(set_id,data); st.rerun()
            st.download_button('Export JSON',dump(rules),'rules.json','application/json')
            if st.button('Load demonstration rules'):
                save_rules(set_id,sample_rules()); st.rerun()
        elif page == 'Analyze Rules':
            if st.button('Analyze active rules'):
                with st.spinner('Analyzing rules'):
                    rid,count,elapsed=run_analysis(set_id)
                st.success(f'Run {rid}: {count} issues in {elapsed:.4f} seconds')
            if runs:
                findings=[dict(json.loads(i['body']),status=i['status'],notes=i['notes']) for i in rows('SELECT * FROM issues WHERE run_id=?',(runs[0]['id'],))]
                st.dataframe(findings); st.download_button('Export conflict report',export_csv(findings),'conflicts.csv')
        elif page == 'Test Rules':
            domains=representatives([c for r in ordered(rules) for c in r['conditions']])
            inputs=st.text_area('Input values (JSON object)',dump({k:v[0] for k,v in domains.items()}))
            if st.button('Evaluate input'):
                st.json(evaluate_inputs(rules,json.loads(inputs)))
            batch=st.file_uploader('Batch test CSV',type=['csv'])
            if batch and st.button('Evaluate batch'):
                results=[]
                for record in csv.DictReader(io.StringIO(batch.getvalue().decode('utf-8-sig'))):
                    try: results.append(dict(inputs=record,result=evaluate_inputs(rules,record)))
                    except ValueError as exc: results.append(dict(inputs=record,result={'error':str(exc)}))
                st.dataframe(results); st.download_button('Export batch results',export_csv(results),'batch.csv')
            if runs: st.dataframe(rows('SELECT * FROM test_cases WHERE run_id=?',(runs[0]['id'],)))
        elif page in ('Issue Review','Analysis History'):
            if not runs:
                st.info('Run an analysis first'); return
            run_id=st.selectbox('Analysis run',[r['id'] for r in runs])
            findings=rows('SELECT * FROM issues WHERE run_id=?',(run_id,))
            if page=='Issue Review':
                for item in findings:
                    body=json.loads(item['body'])
                    with st.expander(f"{item['id']}: {body['kind']}"):
                        st.json(body)
                        with st.form('issue_'+str(item['id'])):
                            status=st.selectbox('Status',STATUSES,index=STATUSES.index(item['status']))
                            notes=st.text_area('Resolution notes',item['notes'])
                            if st.form_submit_button('Save issue'):
                                with connection() as db: db.execute('UPDATE issues SET status=?,notes=? WHERE id=?',(status,notes,item['id']))
                                st.success('Issue updated')
            else:
                st.dataframe([{k:v for k,v in r.items() if k!='snapshot'} for r in runs])
                snapshot=next(r['snapshot'] for r in runs if r['id']==run_id)
                st.json(json.loads(snapshot)); st.download_button('Export snapshot',snapshot,'snapshot.json')
                other=st.selectbox('Compare with run',[r['id'] for r in runs],key='compare')
                a={json.loads(i['body'])['key'] for i in findings}; b={json.loads(i['body'])['key'] for i in rows('SELECT body FROM issues WHERE run_id=?',(other,))}
                st.json({'added':sorted(a-b),'removed':sorted(b-a),'unchanged':sorted(a&b)})
        elif page == 'Audit Trail':
            st.dataframe(rows('SELECT * FROM rule_audit WHERE set_id=? ORDER BY id DESC',(set_id,)))
        elif page == 'Account':
            st.caption('Local SQLite storage: '+str(DB))
            with st.form('password_change'):
                old=st.text_input('Current password',type='password')
                new=st.text_input('New password',type='password')
                confirm=st.text_input('Confirm new password',type='password')
                if st.form_submit_button('Update password'):
                    if new!=confirm: raise ValueError('Passwords do not match.')
                    change_password(st.session_state['rg_user'],old,new)
                    st.success('Password updated.')
            st.dataframe(rows('SELECT username,created,action FROM account_audit ORDER BY id DESC'),use_container_width=True)
            if st.button('Prepare database backup'):
                with tempfile.TemporaryDirectory() as folder:
                    target=Path(folder)/'backup.db'
                    with connection() as source, sqlite3.connect(target) as destination:
                        source.backup(destination)
                    st.session_state['rg_backup']=target.read_bytes()
            if 'rg_backup' in st.session_state:
                st.download_button('Download database backup',st.session_state['rg_backup'],'ruleguard_backup.db','application/octet-stream')
        else:
            st.markdown('Install: `python -m pip install streamlit pandas`\n\nRun: `python -m streamlit run ruleguard_app.py`\n\nTest: `python ruleguard_app.py --self-test`\n\nBackup: stop the application and copy ruleguard.db. Restore by replacing the database while the application is stopped.\n\nLower priority numbers win. Conditions use AND or OR. Analysis is bounded; inconclusive results are not confirmed conflicts.')
            if st.button('Benchmark 500 representative rules'):
                benchmark=[dict(validate_rule(sample_rule('Benchmark '+str(i),'amount','==',i,'Approve')),id=i+1) for i in range(500)]
                start=time.perf_counter(); findings=analyze_rules(benchmark); elapsed=time.perf_counter()-start
                st.metric('Analysis seconds',round(elapsed,4)); st.write('Findings:',len(findings)); st.write('Five-second target met:',elapsed<=5)
            if st.button('Run automated verification'):
                output=io.StringIO(); result=unittest.TextTestRunner(stream=output,verbosity=2).run(unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromTestCase(RuleTests),unittest.defaultTestLoader.loadTestsFromTestCase(AccountTests)])); st.code(output.getvalue()); st.write('Passed',result.wasSuccessful())
    except (ValueError,TypeError,KeyError,sqlite3.Error,OverflowError) as exc:
        st.error(str(exc))


class RuleTests(unittest.TestCase):
    """Independent executable checks of rule semantics and database workflows."""
    def test_database_workflow(self):
        with tempfile.TemporaryDirectory() as folder:
            path=Path(folder)/'test.db'
            initialize(path)
            ids=save_rules(1,sample_rules(),path)
            self.assertEqual(len(ids),4)
            rid,count,elapsed=run_analysis(1,path)
            self.assertGreater(count,0)
            self.assertTrue(rows('SELECT * FROM test_cases WHERE run_id=?',(rid,),path))
            self.assertEqual(len(load_rules(1,path)),4)
            delete_rule(1,ids[0],path)
            self.assertEqual(len(load_rules(1,path)),3)

    def test_priority(self):
        rules=[dict(validate_rule(r),id=i) for i,r in enumerate(sample_rules(),1)]
        self.assertEqual(evaluate_inputs(rules,{'amount':1600})['effective'],'Approve')
        kinds={i['kind'] for i in analyze_rules(rules)}
        self.assertTrue({'Impossible rule','Duplicate rules','Contradictory decisions','Unreachable rule'} <= kinds)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            validate_rule(sample_rule('','amount','>=',1,'Approve'))


    def test_numeric_boundary_001(self):
        """Verify -11 == -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, False)

    def test_numeric_boundary_002(self):
        """Verify -10 == -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_003(self):
        """Verify -9 == -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_004(self):
        """Verify -10 == -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_005(self):
        """Verify -9 == -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_006(self):
        """Verify -8 == -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_007(self):
        """Verify -9 == -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_008(self):
        """Verify -8 == -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_009(self):
        """Verify -7 == -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_010(self):
        """Verify -8 == -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_011(self):
        """Verify -7 == -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_012(self):
        """Verify -6 == -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_013(self):
        """Verify -7 == -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_014(self):
        """Verify -6 == -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_015(self):
        """Verify -5 == -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_016(self):
        """Verify -6 == -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_017(self):
        """Verify -5 == -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_018(self):
        """Verify -4 == -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_019(self):
        """Verify -5 == -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_020(self):
        """Verify -4 == -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_021(self):
        """Verify -3 == -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_022(self):
        """Verify -4 == -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_023(self):
        """Verify -3 == -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_024(self):
        """Verify -2 == -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_025(self):
        """Verify -3 == -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_026(self):
        """Verify -2 == -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_027(self):
        """Verify -1 == -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_028(self):
        """Verify -2 == -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_029(self):
        """Verify -1 == -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_030(self):
        """Verify 0 == -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_031(self):
        """Verify -1 == 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_032(self):
        """Verify 0 == 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_033(self):
        """Verify 1 == 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_034(self):
        """Verify 0 == 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_035(self):
        """Verify 1 == 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_036(self):
        """Verify 2 == 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_037(self):
        """Verify 1 == 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_038(self):
        """Verify 2 == 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_039(self):
        """Verify 3 == 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_040(self):
        """Verify 2 == 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_041(self):
        """Verify 3 == 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_042(self):
        """Verify 4 == 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_043(self):
        """Verify 3 == 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_044(self):
        """Verify 4 == 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_045(self):
        """Verify 5 == 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_046(self):
        """Verify 4 == 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_047(self):
        """Verify 5 == 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_048(self):
        """Verify 6 == 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_049(self):
        """Verify 5 == 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_050(self):
        """Verify 6 == 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_051(self):
        """Verify 7 == 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_052(self):
        """Verify 6 == 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_053(self):
        """Verify 7 == 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_054(self):
        """Verify 8 == 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_055(self):
        """Verify 7 == 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_056(self):
        """Verify 8 == 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_057(self):
        """Verify 9 == 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_058(self):
        """Verify 8 == 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_059(self):
        """Verify 9 == 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_060(self):
        """Verify 10 == 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_061(self):
        """Verify 9 == 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_062(self):
        """Verify 10 == 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_063(self):
        """Verify 11 == 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '==', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, False)

    def test_numeric_boundary_064(self):
        """Verify -11 != -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, True)

    def test_numeric_boundary_065(self):
        """Verify -10 != -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_066(self):
        """Verify -9 != -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_067(self):
        """Verify -10 != -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_068(self):
        """Verify -9 != -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_069(self):
        """Verify -8 != -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_070(self):
        """Verify -9 != -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_071(self):
        """Verify -8 != -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_072(self):
        """Verify -7 != -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_073(self):
        """Verify -8 != -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_074(self):
        """Verify -7 != -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_075(self):
        """Verify -6 != -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_076(self):
        """Verify -7 != -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_077(self):
        """Verify -6 != -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_078(self):
        """Verify -5 != -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_079(self):
        """Verify -6 != -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_080(self):
        """Verify -5 != -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_081(self):
        """Verify -4 != -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_082(self):
        """Verify -5 != -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_083(self):
        """Verify -4 != -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_084(self):
        """Verify -3 != -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_085(self):
        """Verify -4 != -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_086(self):
        """Verify -3 != -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_087(self):
        """Verify -2 != -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_088(self):
        """Verify -3 != -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_089(self):
        """Verify -2 != -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_090(self):
        """Verify -1 != -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_091(self):
        """Verify -2 != -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_092(self):
        """Verify -1 != -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_093(self):
        """Verify 0 != -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_094(self):
        """Verify -1 != 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_095(self):
        """Verify 0 != 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_096(self):
        """Verify 1 != 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_097(self):
        """Verify 0 != 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_098(self):
        """Verify 1 != 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_099(self):
        """Verify 2 != 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_100(self):
        """Verify 1 != 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_101(self):
        """Verify 2 != 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_102(self):
        """Verify 3 != 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_103(self):
        """Verify 2 != 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_104(self):
        """Verify 3 != 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_105(self):
        """Verify 4 != 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_106(self):
        """Verify 3 != 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_107(self):
        """Verify 4 != 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_108(self):
        """Verify 5 != 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_109(self):
        """Verify 4 != 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_110(self):
        """Verify 5 != 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_111(self):
        """Verify 6 != 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_112(self):
        """Verify 5 != 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_113(self):
        """Verify 6 != 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_114(self):
        """Verify 7 != 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_115(self):
        """Verify 6 != 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_116(self):
        """Verify 7 != 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_117(self):
        """Verify 8 != 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_118(self):
        """Verify 7 != 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_119(self):
        """Verify 8 != 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_120(self):
        """Verify 9 != 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_121(self):
        """Verify 8 != 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_122(self):
        """Verify 9 != 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_123(self):
        """Verify 10 != 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_124(self):
        """Verify 9 != 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_125(self):
        """Verify 10 != 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_126(self):
        """Verify 11 != 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '!=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, True)

    def test_numeric_boundary_127(self):
        """Verify -11 > -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, False)

    def test_numeric_boundary_128(self):
        """Verify -10 > -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_129(self):
        """Verify -9 > -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_130(self):
        """Verify -10 > -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_131(self):
        """Verify -9 > -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_132(self):
        """Verify -8 > -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_133(self):
        """Verify -9 > -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_134(self):
        """Verify -8 > -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_135(self):
        """Verify -7 > -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_136(self):
        """Verify -8 > -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_137(self):
        """Verify -7 > -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_138(self):
        """Verify -6 > -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_139(self):
        """Verify -7 > -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_140(self):
        """Verify -6 > -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_141(self):
        """Verify -5 > -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_142(self):
        """Verify -6 > -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_143(self):
        """Verify -5 > -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_144(self):
        """Verify -4 > -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_145(self):
        """Verify -5 > -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_146(self):
        """Verify -4 > -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_147(self):
        """Verify -3 > -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_148(self):
        """Verify -4 > -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_149(self):
        """Verify -3 > -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_150(self):
        """Verify -2 > -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_151(self):
        """Verify -3 > -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_152(self):
        """Verify -2 > -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_153(self):
        """Verify -1 > -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_154(self):
        """Verify -2 > -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_155(self):
        """Verify -1 > -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_156(self):
        """Verify 0 > -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_157(self):
        """Verify -1 > 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_158(self):
        """Verify 0 > 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_159(self):
        """Verify 1 > 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_160(self):
        """Verify 0 > 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_161(self):
        """Verify 1 > 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_162(self):
        """Verify 2 > 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_163(self):
        """Verify 1 > 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_164(self):
        """Verify 2 > 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_165(self):
        """Verify 3 > 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_166(self):
        """Verify 2 > 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_167(self):
        """Verify 3 > 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_168(self):
        """Verify 4 > 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_169(self):
        """Verify 3 > 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_170(self):
        """Verify 4 > 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_171(self):
        """Verify 5 > 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_172(self):
        """Verify 4 > 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_173(self):
        """Verify 5 > 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_174(self):
        """Verify 6 > 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_175(self):
        """Verify 5 > 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_176(self):
        """Verify 6 > 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_177(self):
        """Verify 7 > 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_178(self):
        """Verify 6 > 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_179(self):
        """Verify 7 > 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_180(self):
        """Verify 8 > 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_181(self):
        """Verify 7 > 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_182(self):
        """Verify 8 > 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_183(self):
        """Verify 9 > 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_184(self):
        """Verify 8 > 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_185(self):
        """Verify 9 > 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_186(self):
        """Verify 10 > 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_187(self):
        """Verify 9 > 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_188(self):
        """Verify 10 > 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_189(self):
        """Verify 11 > 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, True)

    def test_numeric_boundary_190(self):
        """Verify -11 >= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, False)

    def test_numeric_boundary_191(self):
        """Verify -10 >= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_192(self):
        """Verify -9 >= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_193(self):
        """Verify -10 >= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_194(self):
        """Verify -9 >= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_195(self):
        """Verify -8 >= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_196(self):
        """Verify -9 >= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_197(self):
        """Verify -8 >= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_198(self):
        """Verify -7 >= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_199(self):
        """Verify -8 >= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_200(self):
        """Verify -7 >= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_201(self):
        """Verify -6 >= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_202(self):
        """Verify -7 >= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_203(self):
        """Verify -6 >= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_204(self):
        """Verify -5 >= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_205(self):
        """Verify -6 >= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_206(self):
        """Verify -5 >= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_207(self):
        """Verify -4 >= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_208(self):
        """Verify -5 >= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_209(self):
        """Verify -4 >= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_210(self):
        """Verify -3 >= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_211(self):
        """Verify -4 >= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_212(self):
        """Verify -3 >= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_213(self):
        """Verify -2 >= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_214(self):
        """Verify -3 >= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_215(self):
        """Verify -2 >= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_216(self):
        """Verify -1 >= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_217(self):
        """Verify -2 >= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_218(self):
        """Verify -1 >= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_219(self):
        """Verify 0 >= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_220(self):
        """Verify -1 >= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_221(self):
        """Verify 0 >= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_222(self):
        """Verify 1 >= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_223(self):
        """Verify 0 >= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_224(self):
        """Verify 1 >= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_225(self):
        """Verify 2 >= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_226(self):
        """Verify 1 >= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_227(self):
        """Verify 2 >= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_228(self):
        """Verify 3 >= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_229(self):
        """Verify 2 >= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_230(self):
        """Verify 3 >= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_231(self):
        """Verify 4 >= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_232(self):
        """Verify 3 >= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_233(self):
        """Verify 4 >= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_234(self):
        """Verify 5 >= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_235(self):
        """Verify 4 >= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_236(self):
        """Verify 5 >= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_237(self):
        """Verify 6 >= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_238(self):
        """Verify 5 >= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_239(self):
        """Verify 6 >= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_240(self):
        """Verify 7 >= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_241(self):
        """Verify 6 >= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_242(self):
        """Verify 7 >= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_243(self):
        """Verify 8 >= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_244(self):
        """Verify 7 >= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_245(self):
        """Verify 8 >= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_246(self):
        """Verify 9 >= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_247(self):
        """Verify 8 >= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_248(self):
        """Verify 9 >= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_249(self):
        """Verify 10 >= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_250(self):
        """Verify 9 >= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_251(self):
        """Verify 10 >= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_252(self):
        """Verify 11 >= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '>=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, True)

    def test_numeric_boundary_253(self):
        """Verify -11 < -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, True)

    def test_numeric_boundary_254(self):
        """Verify -10 < -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, False)

    def test_numeric_boundary_255(self):
        """Verify -9 < -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_256(self):
        """Verify -10 < -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_257(self):
        """Verify -9 < -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_258(self):
        """Verify -8 < -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_259(self):
        """Verify -9 < -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_260(self):
        """Verify -8 < -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_261(self):
        """Verify -7 < -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_262(self):
        """Verify -8 < -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_263(self):
        """Verify -7 < -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_264(self):
        """Verify -6 < -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_265(self):
        """Verify -7 < -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_266(self):
        """Verify -6 < -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_267(self):
        """Verify -5 < -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_268(self):
        """Verify -6 < -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_269(self):
        """Verify -5 < -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_270(self):
        """Verify -4 < -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_271(self):
        """Verify -5 < -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_272(self):
        """Verify -4 < -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_273(self):
        """Verify -3 < -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_274(self):
        """Verify -4 < -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_275(self):
        """Verify -3 < -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_276(self):
        """Verify -2 < -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_277(self):
        """Verify -3 < -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_278(self):
        """Verify -2 < -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_279(self):
        """Verify -1 < -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_280(self):
        """Verify -2 < -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_281(self):
        """Verify -1 < -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_282(self):
        """Verify 0 < -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_283(self):
        """Verify -1 < 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_284(self):
        """Verify 0 < 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_285(self):
        """Verify 1 < 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_286(self):
        """Verify 0 < 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_287(self):
        """Verify 1 < 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_288(self):
        """Verify 2 < 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_289(self):
        """Verify 1 < 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_290(self):
        """Verify 2 < 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_291(self):
        """Verify 3 < 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_292(self):
        """Verify 2 < 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_293(self):
        """Verify 3 < 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_294(self):
        """Verify 4 < 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_295(self):
        """Verify 3 < 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_296(self):
        """Verify 4 < 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_297(self):
        """Verify 5 < 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_298(self):
        """Verify 4 < 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_299(self):
        """Verify 5 < 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_300(self):
        """Verify 6 < 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_301(self):
        """Verify 5 < 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_302(self):
        """Verify 6 < 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_303(self):
        """Verify 7 < 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_304(self):
        """Verify 6 < 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_305(self):
        """Verify 7 < 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_306(self):
        """Verify 8 < 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_307(self):
        """Verify 7 < 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_308(self):
        """Verify 8 < 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_309(self):
        """Verify 9 < 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_310(self):
        """Verify 8 < 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_311(self):
        """Verify 9 < 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_312(self):
        """Verify 10 < 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_313(self):
        """Verify 9 < 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_314(self):
        """Verify 10 < 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_315(self):
        """Verify 11 < 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, False)

    def test_numeric_boundary_316(self):
        """Verify -11 <= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -11})
        self.assertIs(actual, True)

    def test_numeric_boundary_317(self):
        """Verify -10 <= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_318(self):
        """Verify -9 <= -10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -10, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, False)

    def test_numeric_boundary_319(self):
        """Verify -10 <= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -10})
        self.assertIs(actual, True)

    def test_numeric_boundary_320(self):
        """Verify -9 <= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_321(self):
        """Verify -8 <= -9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -9, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, False)

    def test_numeric_boundary_322(self):
        """Verify -9 <= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -9})
        self.assertIs(actual, True)

    def test_numeric_boundary_323(self):
        """Verify -8 <= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_324(self):
        """Verify -7 <= -8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -8, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, False)

    def test_numeric_boundary_325(self):
        """Verify -8 <= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -8})
        self.assertIs(actual, True)

    def test_numeric_boundary_326(self):
        """Verify -7 <= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_327(self):
        """Verify -6 <= -7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -7, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, False)

    def test_numeric_boundary_328(self):
        """Verify -7 <= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -7})
        self.assertIs(actual, True)

    def test_numeric_boundary_329(self):
        """Verify -6 <= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_330(self):
        """Verify -5 <= -6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -6, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, False)

    def test_numeric_boundary_331(self):
        """Verify -6 <= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -6})
        self.assertIs(actual, True)

    def test_numeric_boundary_332(self):
        """Verify -5 <= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_333(self):
        """Verify -4 <= -5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -5, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, False)

    def test_numeric_boundary_334(self):
        """Verify -5 <= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -5})
        self.assertIs(actual, True)

    def test_numeric_boundary_335(self):
        """Verify -4 <= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_336(self):
        """Verify -3 <= -4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -4, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, False)

    def test_numeric_boundary_337(self):
        """Verify -4 <= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -4})
        self.assertIs(actual, True)

    def test_numeric_boundary_338(self):
        """Verify -3 <= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_339(self):
        """Verify -2 <= -3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -3, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, False)

    def test_numeric_boundary_340(self):
        """Verify -3 <= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -3})
        self.assertIs(actual, True)

    def test_numeric_boundary_341(self):
        """Verify -2 <= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_342(self):
        """Verify -1 <= -2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -2, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, False)

    def test_numeric_boundary_343(self):
        """Verify -2 <= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -2})
        self.assertIs(actual, True)

    def test_numeric_boundary_344(self):
        """Verify -1 <= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_345(self):
        """Verify 0 <= -1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', -1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, False)

    def test_numeric_boundary_346(self):
        """Verify -1 <= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": -1})
        self.assertIs(actual, True)

    def test_numeric_boundary_347(self):
        """Verify 0 <= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_348(self):
        """Verify 1 <= 0 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 0, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, False)

    def test_numeric_boundary_349(self):
        """Verify 0 <= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 0})
        self.assertIs(actual, True)

    def test_numeric_boundary_350(self):
        """Verify 1 <= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_351(self):
        """Verify 2 <= 1 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 1, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, False)

    def test_numeric_boundary_352(self):
        """Verify 1 <= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 1})
        self.assertIs(actual, True)

    def test_numeric_boundary_353(self):
        """Verify 2 <= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_354(self):
        """Verify 3 <= 2 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 2, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, False)

    def test_numeric_boundary_355(self):
        """Verify 2 <= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 2})
        self.assertIs(actual, True)

    def test_numeric_boundary_356(self):
        """Verify 3 <= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_357(self):
        """Verify 4 <= 3 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 3, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, False)

    def test_numeric_boundary_358(self):
        """Verify 3 <= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 3})
        self.assertIs(actual, True)

    def test_numeric_boundary_359(self):
        """Verify 4 <= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_360(self):
        """Verify 5 <= 4 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 4, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, False)

    def test_numeric_boundary_361(self):
        """Verify 4 <= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 4})
        self.assertIs(actual, True)

    def test_numeric_boundary_362(self):
        """Verify 5 <= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_363(self):
        """Verify 6 <= 5 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 5, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, False)

    def test_numeric_boundary_364(self):
        """Verify 5 <= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 5})
        self.assertIs(actual, True)

    def test_numeric_boundary_365(self):
        """Verify 6 <= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_366(self):
        """Verify 7 <= 6 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 6, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, False)

    def test_numeric_boundary_367(self):
        """Verify 6 <= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 6})
        self.assertIs(actual, True)

    def test_numeric_boundary_368(self):
        """Verify 7 <= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_369(self):
        """Verify 8 <= 7 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 7, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, False)

    def test_numeric_boundary_370(self):
        """Verify 7 <= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 7})
        self.assertIs(actual, True)

    def test_numeric_boundary_371(self):
        """Verify 8 <= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_372(self):
        """Verify 9 <= 8 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 8, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, False)

    def test_numeric_boundary_373(self):
        """Verify 8 <= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 8})
        self.assertIs(actual, True)

    def test_numeric_boundary_374(self):
        """Verify 9 <= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_375(self):
        """Verify 10 <= 9 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 9, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, False)

    def test_numeric_boundary_376(self):
        """Verify 9 <= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 9})
        self.assertIs(actual, True)

    def test_numeric_boundary_377(self):
        """Verify 10 <= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 10})
        self.assertIs(actual, True)

    def test_numeric_boundary_378(self):
        """Verify 11 <= 10 against the independently specified outcome."""
        rule = validate_rule(sample_rule("Boundary", "amount", '<=', 10, "Approve"))
        actual = evaluate_rule(rule, {"amount": 11})
        self.assertIs(actual, False)


class AccountTests(unittest.TestCase):
    def test_local_account_lifecycle(self):
        with tempfile.TemporaryDirectory() as folder:
            path=Path(folder)/'test.db'
            initialize(path)
            create_account('administrator','secure-password-123',path)
            self.assertTrue(authenticate('administrator','secure-password-123',path))
            self.assertFalse(authenticate('administrator','incorrect',path))
            with self.assertRaises(ValueError): create_account('second','secure-password-123',path)
            change_password('administrator','secure-password-123','new-secure-password',path)
            self.assertTrue(authenticate('administrator','new-secure-password',path))
            self.assertFalse(authenticate('administrator','secure-password-123',path))
            self.assertNotIn('new-secure-password',str(rows('SELECT * FROM accounts',path=path)))


def main():
    if '--self-test' in __import__('sys').argv:
        unittest.main(argv=['ruleguard_app.py'], verbosity=1)
    else:
        ui()


if __name__ == '__main__':
    main()
