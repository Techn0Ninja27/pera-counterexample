"""Build the pinned Lean project and record an explicit axiom audit."""
import argparse
import datetime
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
ALLOWED_AXIOMS={'propext','Classical.choice','Quot.sound'}

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def write_lf(p,text):
    # Receipt files are UTF-8 with LF line endings on every platform. CRLF from
    # subprocess output is normalized to LF before writing, so the log hashes
    # (taken from the written files) do not depend on the operating system.
    with open(p,'w',encoding='utf-8',newline='\n') as f: f.write(text.replace('\r\n','\n'))

def verify(output):
    if output.exists(): raise FileExistsError('Preserve previous verification; choose a fresh output directory')
    output.mkdir(parents=True)
    files=[HERE/'PeraVerification.lean',HERE/'Audit.lean',*sorted((HERE/'PeraVerification').glob('*.lean'))]
    for p in files:
        text=p.read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text):
            raise ValueError(f'Prohibited proof escape or declaration in {p.name}')
    lake=shutil.which('lake') or str(Path.home()/'.elan/bin/lake')
    commands=[('build',[lake,'build']),('axioms',[lake,'env','lean','Audit.lean']),('version',[lake,'env','lean','--version'])]
    logs={};codes={}
    for name,cmd in commands:
        run=subprocess.run(cmd,cwd=HERE,text=True,encoding='utf-8',errors='replace',
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        logs[name]=run.stdout.replace('\r\n','\n');codes[name]=run.returncode
        write_lf(output/(name+'.log'),logs[name])
        if run.returncode: break
    expected=json.loads((HERE/'theorems.json').read_text(encoding='utf-8'))
    found={}
    for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",logs.get('axioms','')):
        found[name]=[x.strip() for x in body.split(',') if x.strip()]
    checked=(len(codes)==3 and all(c==0 for c in codes.values()) and set(found)==set(expected)
             and all(set(xs)<=ALLOWED_AXIOMS for xs in found.values()))
    record={'schema':'pera-lean-verification.v1','date_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'status':'verified' if checked else 'verification_failed','command_exit_codes':codes,
            'theorem_axioms':found,'expected_theorems':expected,
            'allowed_standard_axioms':sorted(ALLOWED_AXIOMS),
            'source_sha256':{p.relative_to(HERE).as_posix():sha(p) for p in files},
            'toolchain':(HERE/'lean-toolchain').read_text(encoding='utf-8').strip(),
            'manifest_sha256':sha(HERE/'lake-manifest.json'),'lakefile_sha256':sha(HERE/'lakefile.toml'),
            'verifier_sha256':sha(Path(__file__)),
            'log_sha256':{n:sha(output/(n+'.log')) for n in logs},
            'scope':'Lean checked the listed formal statements using the pinned mathlib dependency. Paper-to-statement translation and downstream usefulness are separate claims.',
            'task_usefulness_established':False,'novelty_established':False}
    write_lf(output/'result.json',json.dumps(record,indent=2)+'\n')
    if not checked: raise RuntimeError('Verification failed; logs and result retained')
    print(json.dumps({'status':record['status'],'theorems':len(found),'output':str(output)}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    verify(ap.parse_args().output.resolve())
