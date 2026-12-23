"""Check the supplementary fixed-product estimate after rebuilding FullPaper11."""
from pathlib import Path
import os, json, argparse, hashlib, subprocess, sys, shutil, re, graphlib
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean',default='lean')
parser.add_argument('--packages',type=Path,required=True)
parser.add_argument('--build',type=Path,required=True,help='The build directory used by parallel_recheck.py')
parser.add_argument('--out',type=Path,default=Path('lemma32-check'))
parser.add_argument('--jobs',type=int,default=3,help='Number of parallel Lean invocations')
a=parser.parse_args()
tool=Path(shutil.which(a.lean) or a.lean).resolve()
folder=Path(__file__).resolve().parent
src=folder/'src'
dst=a.out.resolve()
dst.mkdir(parents=True,exist_ok=True)
build=a.build.resolve()
def load(f): return json.loads(f.read_text(encoding='utf-8-sig'))
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
info=load(build/'complete.json')
plan=load(folder/'sources.json')
if info['source_graph']!=plan['source_graph'] or info['modules']!=2224:
    raise RuntimeError('Please run the main theorem replay for this edition first.')
libs=[build/'lib']+[a.packages.resolve()/n/'.lake/build/lib/lean' for n in plan['packages']]
if not (libs[0]/'Paper11.olean').is_file() or not any((p/'Mathlib.olean').is_file() for p in libs): raise RuntimeError('Missing Mathlib package or replay')
version=subprocess.check_output([tool,'--version'],text=True).strip()
if 'version 4.36.0,' not in version:raise RuntimeError(version)
mods=plan['sources']
order=list(graphlib.TopologicalSorter({k:m['local'] for k,m in mods.items()}).static_order())
if set(order)!=set(mods):raise RuntimeError('Invalid module plan')
env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[dst]+libs)))
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
def check_module(n):
    f=src/(n.replace('.','/')+'.lean')
    if sha(f)!=mods[n]['sha256']:raise RuntimeError('Source hash mismatch in '+n)
    output=dst/f.relative_to(src).with_suffix('.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    stamp=dst/(n+'.json')
    log=dst/(n+'.log')
    digest=hashlib.sha256((version+info['source_graph']+mods[n]['sha256']+''.join(sha(dst/(d+'.json')) for d in mods[n]['local'])).encode()).hexdigest()
    if stamp.exists() and output.exists() and log.exists() and load(stamp)==[digest,sha(output),sha(log)]:
        return 'Cached'
    r=subprocess.run([tool,'-j2','-DwarningAsError=true','-o',output,f.relative_to(src).as_posix()],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log.write_bytes(r.stdout)
    if r.returncode or b'sorryAx' in r.stdout or b'ofReduceBool' in r.stdout:
        print(r.stdout.decode('utf8','replace')[-1450:],flush=True)
        raise RuntimeError('Lean failure in '+n)
    stamp.write_text(json.dumps([digest,sha(output),sha(log)]),encoding='utf8')
    return 'PASS'
todo=graphlib.TopologicalSorter({k:m['local'] for k,m in mods.items()})
todo.prepare()
pool={}
count=0
with ThreadPoolExecutor(max_workers=a.jobs) as executor:
    while todo.is_active():
        for n in sorted(todo.get_ready()): pool[executor.submit(check_module,n)]=n
        for t in wait(pool,return_when=FIRST_COMPLETED).done:
            n=pool.pop(t)
            count+=1
            try:status=t.result()
            except Exception:
                for u in pool:u.cancel()
                raise
            print(count,status,n,flush=True)
            todo.done(n)
s=(dst/'AuditLemma32.log').read_text(encoding='utf8')
if '0 nonstandard axioms' not in s:raise RuntimeError('Audit did not complete')
print(s.strip()[-820:])
