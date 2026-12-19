"""Generate private Lean inputs from the pinned checkout. Run from RamseyLean."""
from pathlib import Path
import hashlib, subprocess, sys

PIN = 'f1ae579423838533405f9c3c84d616667760427a'
BASE = Path(__file__).resolve().parent

def tracked():
    raw = subprocess.check_output(['git','ls-tree','-r',PIN,'.'],text=True)
    return {row.split('\t')[1]:row.split()[2] for row in raw.splitlines()
            if row.endswith(('.lean','.toml','.json','lean-toolchain'))}

def verify(partial=False):
    files = tracked()
    if 'Subthree/Table/Rows004.lean' not in files:
        raise ValueError('Expected the RamseyLean directory of wamlat/swarm-math')
    seen = 0
    for name,blob in files.items():
        file = Path(name)
        if partial and not file.exists():
            continue
        data = file.read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=blob:
            raise ValueError(f'Upstream source differs from {PIN}: {name}')
        seen += 1
    print(f'Checked {seen}/{len(files)} Git blob hashes at {PIN}',flush=True)

def copy_changed(source,dest):
    data = source.read_bytes()
    if not dest.exists() or dest.read_bytes()!=data:
        dest.write_bytes(data)

def prepare():
    hashes = (BASE/'inputs.sha256').read_text().splitlines()
    (BASE/'upstream').mkdir(exist_ok=True)
    for line in hashes:
        digest,rel = line.split()
        name = Path(rel).name
        file = Path('Subthree')/('' if name=='Profile.lean' else 'Table')/name
        if hashlib.sha256(file.read_bytes()).hexdigest()!=digest:
            raise ValueError(f'Input digest mismatch: {name}')
        dst = BASE/rel
        if dst.exists() and dst.read_bytes()!=file.read_bytes():
            raise ValueError(f'Local reference input differs: {name}')
        copy_changed(file,dst)
    for script in ['graph.py','data.py']:
        subprocess.run([sys.executable,'-B',BASE/script],check=True)
    for file in (BASE/'lean').glob('*.lean'):
        copy_changed(file,Path('Pool')/file.name)
    copy_changed(BASE/'listed_price.lean',Path('Pool/ListedPrice.lean'))

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--partial']):
        sys.exit('Usage: python3 -B prepare.py [--partial]')
    verify(bool(sys.argv[1:]))
    prepare()
