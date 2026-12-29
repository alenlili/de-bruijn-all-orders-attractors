"""Reproduce the study offline with Python 3.10+ and, optionally, Git and Lean."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
# Topological order. Each file is elaborated from source, one at a time.
MODULES = [
    'Attractors', 'SupportTours', 'Obstruction', 'OrderFour', 'OrderSix',
    'RotationTours', 'CompositeTours', 'Study',
]
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def python(*args):
    print('+ python -B', *args, flush=True)
    subprocess.run([sys.executable, '-B', *args], cwd=ROOT, check=True)


def check_lean(executable):
    path = shutil.which(executable)
    if not path:
        raise SystemExit('Lean executable missing. Use --lean PATH with Lean 4.24.0.')
    compiler = str(Path(path).resolve())
    src = ROOT / 'lean'
    pin = (ROOT / 'lean-toolchain').read_text(encoding='ascii').strip().split(':v')[-1]
    version = subprocess.check_output([compiler, '--version'], cwd=ROOT, encoding='utf8')
    print(version.strip(), flush=True)
    if not re.search(r'\bversion ' + re.escape(pin) + r'\b', version):
        raise SystemExit('Expected Lean ' + pin)
    reports = 0
    with TemporaryDirectory(prefix='.check-', dir=ROOT) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS='1')
        for mod in MODULES:
            print('Lean', mod, flush=True)
            src_text = (src / (mod+'.lean')).read_text(encoding='utf8')
            if re.search(r'\b(sorry|admit|axiom|native_decide)\b', src_text):
                raise SystemExit('Unexpected proof shortcut in ' + mod)
            args = [compiler, '-j1', '-M', '2000', '-o', str(Path(tmp) / (mod+'.olean')), mod+'.lean']
            run = subprocess.run(args, cwd=src, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding='utf8', errors='replace')
            if run.returncode:
                print(run.stdout, flush=True)
                raise SystemExit('Lean failed in ' + mod)
            rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
            if len(rows) != src_text.count('#print axioms'):
                raise SystemExit('Incomplete axiom report in ' + mod + '\n' + run.stdout)
            for theorem, deps in rows:
                if {d.strip() for d in deps.split(',')} - ALLOWED:
                    raise SystemExit('Unexpected axioms in ' + theorem + ' ' + deps)
            if mod in {'Study', 'OrderFour', 'OrderSix', 'Obstruction'} or 'warning:' in run.stdout:
                print(run.stdout.strip())
            reports += len(rows)
    print(f'Lean OK: {len(MODULES)} modules, {reports} axiom reports', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', nargs='?', const='lean', metavar='PATH',
                        help='also compile all proofs with lean or an explicit executable')
    parser.add_argument('--git', action='store_true', help='also check ancestry in a full checkout')
    args = parser.parse_args()
    python('history/restore.py', *(['--git'] if args.git else []))
    python('-m', 'unittest', 'discover', '-s', 'tests', '-v')
    for name in ('templates', 'rebuild', 'examples', 'phases'):
        python('-m', 'checks.' + name)
    python('verify.py', 'data/ternary-three.txt', 'data/binary-six.txt', 'data/six-cut29.txt')
    if args.lean:
        check_lean(args.lean)
    print('All requested checks passed.')


if __name__ == '__main__':
    try:
        main()
    except subprocess.CalledProcessError as e:
        raise SystemExit(e.returncode) from e
