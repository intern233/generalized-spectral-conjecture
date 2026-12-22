"""Run all finite and numerical checks supplied in this directory."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for path in sorted(root.glob('verify_*.py')):
    print(f'\n{path.name}', flush=True)
    subprocess.run([sys.executable, str(path)], cwd=root, check=True)
print('\nSolving the quadratic test inputs', flush=True)
subprocess.run([sys.executable, str(root/'solve_quadratic.py'), '--test'], cwd=root, check=True)
