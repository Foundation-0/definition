"""Rebuild and replay in a temporary directory. No generated files in the source tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
           MKL_NUM_THREADS='1', LC_ALL='C')
PY = [sys.executable,'-I','-B']


def call(cmd,env=ENV):
    return subprocess.run(cmd,cwd=ROOT,env=env,check=True,text=True,stdout=subprocess.PIPE).stdout.strip()


def lean(tmp):
    src = (ROOT/'GFMTheorem.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',src):
        raise ValueError("unsupported declaration or proof")
    log = call(['lean','-o',tmp/'GFMTheorem.olean','GFMTheorem.lean'])
    if 'sorryAx' in log or 'warning:' in log or log.count('depends on axioms') < 11:
        raise ValueError(log)
    print(log,flush=True)
    print(call(['leanchecker','--fresh','-v','GFMTheorem'],dict(ENV,LEAN_PATH=str(tmp))),flush=True)


def task(name,*args):
    start = time.monotonic()
    out = call(PY+[name+'.py',*args])
    print(f'{name} ({time.monotonic()-start:.1f}s)',out if len(out)<800 else '',flush=True)
    return out


def validate_report(report,extended):
    frozen = json.loads((ROOT/('extended_results.json' if extended else 'results.json')).read_text())
    if report!=frozen:
        raise ValueError(f"benchmark results changed {report}")
    for name,d in report['survival'].items():
        if d['divergent'] or d['peak_current']>1+1e-9:
            raise ValueError(name)
        print(name, 'passed',d['passed'],'/',d['total'],'resynced',d['resync'],'median s',d['median_s'])


# Final voltage deviation of the deliberately unfiltered (wf=0) chaotic
# negative-control orbit, the model of Theorem 2 without its stabilising
# filter. The orbit diverges exponentially, so 1-ulp libm differences between
# x86_64 CPUs (glibc IFUNC dispatches sin/cos/cexp to CPU-specific code)
# amplify to O(0.1) spread in the final sample. The certifiable invariant is
# that both machines exceed the judge resync threshold, not float equality.
CHAOTIC_DV_PATH = re.compile(r'^\.unfiltered_steps\[\d+\]\[3\]$')
DIVERGENCE_THRESHOLD = 0.1


def close(a,b,path=''):
    if isinstance(a,bool) or isinstance(b,bool):
        if a!=b: raise ValueError(f"adversarial mismatch at {path}: {a} vs {b}")
        return
    if isinstance(a,(int,float)) and isinstance(b,(int,float)):
        if isinstance(a,float) or isinstance(b,float):
            if CHAOTIC_DV_PATH.match(path):
                if not (a>DIVERGENCE_THRESHOLD and b>DIVERGENCE_THRESHOLD):
                    raise ValueError(f"unfiltered orbit not diverging at {path}: {a} vs {b}")
            elif abs(a-b)>1e-6*max(1.0,abs(a),abs(b)):
                raise ValueError(f"adversarial mismatch at {path}: {a} vs {b}")
        elif a!=b:
            raise ValueError(f"adversarial mismatch at {path}: {a} vs {b}")
        return
    if type(a)!=type(b):
        raise ValueError(f"adversarial type mismatch at {path}")
    if isinstance(a,dict):
        if set(a)!=set(b): raise ValueError(f"adversarial keys mismatch at {path}")
        for k in a: close(a[k],b[k],f'{path}.{k}')
        return
    if isinstance(a,list):
        if len(a)!=len(b): raise ValueError(f"adversarial length mismatch at {path}")
        for i,(x,y) in enumerate(zip(a,b)): close(x,y,f'{path}[{i}]')
        return
    if a!=b: raise ValueError(f"adversarial mismatch at {path}: {a} vs {b}")


def suite(tmp,extended):
    lib = tmp/'kernel.so'
    call(['cc','-Wall','-Wextra','-Werror','-std=c11','-O2','-ffp-contract=off',
          '-fno-fast-math','-fPIC','-shared','gfm_kernel.c','-lm','-o',lib])
    extra = ['--extended'] if extended else []
    report, traces = tmp/'report.json', tmp/'trajectories.json'
    # Launch independent processes. Each script uses its own interpreter and imports.
    with ThreadPoolExecutor(3) as pool:
        algebra = pool.submit(task,'symbolic_proof')
        primary = pool.submit(task,'certificate','certificates.json')
        stress = pool.submit(task,'adversarial',lib)
        summary = json.loads(task('benchmark',lib,tmp,*extra))
        validate_report(summary,extended)
        algebra.result()
        if json.loads(primary.result())['verified']!=46:
            raise ValueError("certificate set changed")
        close(json.loads(stress.result()),json.loads((ROOT/'adversarial_results.json').read_text()))
        checks = pool.submit(task,'independent_verifier','certificates.json',traces,report)
        task('negative_controls',traces,report)
        iv = json.loads(checks.result())
        if iv['certificates']!=46 or iv['trajectories_verified']!=196 or iv['cleared']!=24:
            raise ValueError("incomplete evidence")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--extended',action='store_true',help='include additional sweeps and ablations')
    parser.add_argument('--lean',action='store_true',help='only compile and replay the Lean module')
    opts = parser.parse_args()
    start = time.monotonic()
    if (ROOT/'SHA256SUMS').exists():
        call(['sha256sum','--check','--quiet','SHA256SUMS'])
    with tempfile.TemporaryDirectory(prefix='gfm-') as tmp:
        if opts.lean:
            lean(Path(tmp))
        else:
            suite(Path(tmp),opts.extended)
    print(f'PASS in {time.monotonic()-start:.2f} s')


if __name__=='__main__':
    main()
