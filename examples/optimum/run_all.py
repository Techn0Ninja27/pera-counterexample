"""Rerun the whole numerical companion: python run_all.py [--quick]

--quick skips the float searches and the high-precision refinement and uses
the committed hp.txt.
"""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
steps = [["search.py"], ["refine.py"], ["certify.py"], ["stationarity.py"], ["verpoly.py"], ["parrott.py"], ["relax.py"]]
if "--quick" in sys.argv:
    steps = steps[2:]
for step in steps:
    print(f"\n=== {' '.join(step)}", flush=True)
    subprocess.run([sys.executable, *step], cwd=HERE, check=True)
