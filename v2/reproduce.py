"""Repeat the numerical search in a disposable directory. The proof never imports it."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess, sys

here = Path(__file__).resolve().parent
env = os.environ.copy()
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS','MKL_NUM_THREADS'):
    env[key] = '1'
with TemporaryDirectory() as t:
    d = Path(t)
    for name in ['profile.txt', 'cover.tsv']:
        (d/('baseline_'+name)).write_bytes((here.parent/name).read_bytes())
    (d/'upstream').symlink_to(here.parent/'upstream',target_is_directory=True)
    (d/'optimize_fast.py').write_bytes((here/'optimize_fast.py').read_bytes())
    out = d/'result'
    out.mkdir()
    subprocess.run([sys.executable,'-B','optimize_fast.py',out,'--iters','8'],cwd=d,env=env,check=True)
    for name in ['profile.txt','cover.tsv']:
        if (here/name).read_bytes() != (out/name).read_bytes():
            sys.exit('Regenerated output differs for '+name)
print('Both regenerated files match the second certificate byte for byte.')
