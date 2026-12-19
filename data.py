"""Generate proof inputs only. Lean independently checks the integers and table references."""
from check_exact import source, S, D
from pathlib import Path
from functools import cache
from decimal import Decimal,ROUND_CEILING, getcontext
getcontext().prec=60
F=dict(tuple(map(int,l.split())) for l in (D/'profile.txt').read_text().splitlines())
F.update({400-j:f for j,f in F.items()})
rows=source()
ids={(i,k):n for n,(i,k) in enumerate((i,k) for i,r in rows.items() for k in range(len(r)))}
@cache
def intercept(v,a,h):
    return max(-((j*a*S-400*v*f*h)//((400-j)*S*h)) for j,f in F.items() if j!=400)
def point(i,k,z):
    d,w,u,p,q,a,b,c,e,*r=rows[i][k]
    m,n=(d-z,z-p-100) if r else (1,0)
    h=m+n
    assert m>=0 and n>=0 and h>0
    B=intercept(S,m*a+(n*r[2] if r else 0),h)
    E=intercept(u,m*c+(n*r[4] if r else 0),h)
    return f'⟨{m},{n},{B},{E}⟩'
def piece(i,k,h,l,r):
    lo=point(i,k,S-l if h else l);hi=point(i,k,S-r if h else r)
    return f'⟨{ids[i,k]},{str(bool(h)).lower()},{r},{lo},{hi}⟩'
strips=[]
for i in range(4,71):
    d=rows[i][0][0]
    cap=int(((Decimal(S)/(S-d)).ln()*S).to_integral_value(rounding=ROUND_CEILING))+1
    strips.extend((j,d,cap,[piece(i,0,0,d,S)]) for j in range(8*i,8*i+8))
end=S
for line in (D/'cover.tsv').read_text().splitlines():
    x,y,i,k,h,d=map(int,line.split())
    if end==S:items=[];end=0
    items.append(piece(i,k,h,end,d))
    end=d
    if d==S:strips.extend((j,0,0,items) for j in range(x,y))
assert [i for i,*_ in strips]==list(range(32,1600))
def emit(p,s):
    path=Path('Pool/'+p+'.lean')
    if not path.exists() or path.read_text()!=s:path.write_text(s)
names=[]
for count in range(0,len(strips),64):
    chunk=strips[count:count+64];name=f'Batch{count:04d}';names.append(name)
    out='import Pool.Cert\nnamespace Pool.Proof\nset_option maxRecDepth 32000\nset_option maxHeartbeats 4000000\n'
    code={}
    for j,d,c,items in chunk:
        key=tuple(items)
        if key not in code:
            code[key]=f'L{j}'
            out+=f'def L{j} : List Piece := ['+',\n'.join(items)+']\n'
    out+=f'def {name} : List Strip := ['+',\n'.join(f'⟨{j},{d},{c},{code[tuple(items)]}⟩' for j,d,c,items in chunk)+']\n'
    out+=f'theorem {name}_ok : {name}.all Strip.ok = true := by native_decide\nend Pool.Proof\n'
    emit(name,out)
out=''.join(f'import Pool.{n}\n' for n in names)+'namespace Pool.Proof\nset_option maxRecDepth 32000\nset_option maxHeartbeats 20000000\n'
out+='def book := '+' ++ '.join(names)+'\n'
out+='theorem validOffers : offers.all valid = true := by native_decide\n'
out+='theorem ordered : book.map Strip.i = List.range\' 32 1568 := by decide +kernel\n'
out+='theorem passed : book.all Strip.ok = true := by\n  simp only [book, List.all_append, '+','.join(n+'_ok' for n in names)+', Bool.and_true]\nend Pool.Proof\n'
emit('Book',out)
