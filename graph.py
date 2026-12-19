"""Build private local variants against the pinned, unmodified Swarm Math sources."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent
profile=dict(tuple(map(int,l.split())) for l in (base/'profile.txt').read_text().splitlines())
def interp(j):
    i,v=divmod(j,8)
    return (8-v)*profile[i]+v*profile.get(i+1,0)
def read(name):return Path('Subthree/'+name+'.lean').read_text()
def write(name,s):
    dest=Path('Pool/'+name+'.lean')
    dest.parent.mkdir(exist_ok=True)
    if not dest.exists() or s!=dest.read_text():dest.write_text(s)
def change(s):
    return s.replace('namespace Subthree','namespace Pool').replace('end Subthree','end Pool').replace('import Subthree.','import Pool.')
def grid(s):
    for a,b in [(401,3201),(400,3200),(399,3199),(396,3168),(393,3137),(200,1600),(199,1599),(4,32),(5,33)]:
        s=re.sub(r'\b'+str(a)+r'\b',str(b),s)
    return s.replace('0.547979446','0.547719250141')
def aux(s):
    return re.sub(r'P\.(b|e|hb|he|sup1|sup2)\b',r'P.\1New',s)
s=read('Profile')
s=s[:s.index('def ordinates')]+s[s.index('def value'):]
s=grid(change(s)).replace('import Overlaps.Ramsey','import Subthree.Initial')
s=s.replace('namespace Pool','namespace Pool\nset_option maxRecDepth 16000\nset_option maxHeartbeats 1600000\nopen Subthree (Setting)')
s=s.replace('def value', 'def ordinates : List ℕ := ['+','.join(str(interp(i)) for i in range(32,1601))+']\ndef value')
s=s.replace('/ 10^12','/ 8000000000000').replace('10100335854 /','80802686832 /').replace('547979446000:',str(interp(1600))+':').replace('56051534355:',str(interp(32))+':').replace('64858816460:',str(interp(33))+':').replace('/10^12','/8000000000000')
s=s.replace(':= coordinate j',':= (j:ℝ)/3200').replace('unfold x coordinate','unfold x')
s=s[:s.index('structure Setting')]+'''structure Plan (s : Setting) extends Subthree.Plan s where
  bNew : ℝ
  eNew : ℝ
  hbNew : 0 ≤ bNew
  heNew : 0 ≤ eNew
  sup1New : supports 1 a bNew
  sup2New : supports s.u c eNew

'''+s[s.index('namespace Plan'):]
write('Profile',aux(s))
s=change(read('Descent')).replace('import Pool.Exposure','import Pool.Profile')
s=s.replace('open Overlaps Real Finset','open Overlaps Real Finset\nopen Subthree (Setting Scale)\nopen Subthree.Scale (cost_bound support)').replace('{K : Scale P}', '{K : Subthree.Scale P.toPlan}')
s=s[:s.index('namespace Scale')] + s[s.index('set_option maxHeartbeats'):]
s=s.replace('end Scale','').replace('unfold pen normCost','unfold Subthree.Scale.pen Subthree.Scale.normCost').replace('theorem upper','theorem pooled_upper')
write('Descent',aux(s))
s=change(read('Initial')).replace('open Overlaps Real Finset Filter','open Overlaps Real Finset Filter\nopen Subthree (Setting Scale)')
s=s[:s.index('variable {P}')]+s[s.index('set_option maxHeartbeats 900000'):]
s=s.replace('P.Admissible','P.toPlan.Admissible').replace('P.choose_scale','P.toPlan.choose_scale').replace('Scale.upper hs','pooled_upper (P := P) hs').replace('Scale.start','Subthree.Scale.start')
write('Initial',aux(s))
for name in ['Cover','Records','Induction','Diagonal']:
    s=change(read(name)).replace('namespace Pool','namespace Pool\nopen Subthree (Setting)')
    s=grid(s) if name!='Diagonal' else grid(s[:s.index('theorem base_change')])+s[s.index('theorem base_change'):s.index('lemma diagonal_track')].replace('0.547979446','0.547719250141').replace('2.9921','2.9905').replace('9921','9905')+grid(s[s.index('lemma diagonal_track'):]).replace('2.9921','2.9905')
    s=s.replace('P.Admissible','P.toPlan.Admissible')
    write(name,aux(s))
