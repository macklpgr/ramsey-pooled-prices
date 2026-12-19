"""Build the second profile in a separate namespace from the same pinned source tree."""
from pathlib import Path
import sys, tempfile, os, subprocess
from hashlib import sha256

here = Path(__file__).resolve().parent
base = here.parent
ramsey = Path.cwd()
dst = ramsey/'PoolV2'
dst.mkdir(exist_ok=True)
assert sha256((here/'profile.txt').read_bytes()).hexdigest()=='f99bddc2572966cd837366015cb0c460a80032526d9902ff308e3b2cec7843be'
assert sha256((here/'cover.tsv').read_bytes()).hexdigest()=='a5e2d3397e18826e241f1961d52c4d9dcb4703283012f085b6f1babfc6fc8529'

def emit(name,text):
    out=dst/(name+'.lean')
    text=text.replace('Pool','PoolV2')
    for old,new in [('80802686832','80402686992'),('0.547719250141','0.547710363091'),
                   ('1.095438500282','1.095420726182'),('2.99049372826875','2.99044057540655'),
                   ('199049372826875','199044057540655'),('399049372826875','399044057540655'),
                   ('2.9905','2.99045')]:
        text=text.replace(old,new)
    if name=='Diagonal':
        text=text.replace('9905/49905','99045/499045').replace('(9905:ℝ)/49905','(99045:ℝ)/499045').replace('1-9905/49905','1-99045/499045')
    if name=='Profile':
        extra=(here/'entropy.lean.inc').read_text()
        text=text.replace('lemma first_segment_new',extra+'\nlemma first_segment_new').replace('only [log99,log100]', 'only [log99,log100_tight]')
    if name=='Final':
        text=text.replace('import PoolV2.ListedPrice','import Pool.ListedPrice')
    if not out.exists() or out.read_text()!=text:
        out.write_text(text)

with tempfile.TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    (tmp/'Subthree').symlink_to(ramsey/'Subthree',target_is_directory=True)
    for name in ('profile.txt','cover.tsv','upstream','inputs.sha256'):
        (tmp/name).symlink_to((here if name in ('profile.txt','cover.tsv') else base)/name)
    for name in ('graph.py','data.py','check_exact.py'):
        (tmp/name).write_bytes((base/name).read_bytes())
    for name in ('graph.py','data.py'):
        subprocess.run([sys.executable,'-B',name],cwd=tmp,check=True)
    for file in (tmp/'Pool').glob('*.lean'):
        emit(file.stem,file.read_text())
for file in (base/'lean').glob('*.lean'):
    emit(file.stem,file.read_text())
