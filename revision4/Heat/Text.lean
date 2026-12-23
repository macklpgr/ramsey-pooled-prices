import Heat.Cert

/-! Compact form of the cover. A piece is given by its offer, its orientation
and its last degree. The interpolation weights and support prices are computed
here and are then tested like any other data. -/
namespace Heat.Proof
open Overlaps.Cert (S)

def need (w a t : ℕ) : ℕ := knots.foldl (fun m z =>
  if z.1 < 3200 then
    let e := 8*S*(3200-z.1)*t
    max m ((3200*z.2*w*t-8*S*(z.1*a)+(e-1))/e)
  else m) 0

def place (a : Offer) (d : ℕ) : Point :=
  let p : Point := if a.o.u = 0 then ⟨1,0,0,0⟩ else
    let m := a.r.p+100-d
    let n := d-(a.l.p+100)
    let g := Nat.gcd m n
    ⟨m/g,n/g,0,0⟩
  ⟨p.m,p.n,need S (p.A a) p.t,need a.o.u (p.C a) p.t⟩

def fields (s : String) := (s.splitOn " ").map fun n => n.toNat?.getD 0

def follow : ℕ → List String → List Piece
  | _, [] => []
  | d, s :: ss =>
    match fields s with
    | [k,f,e] =>
      let a := get k
      let b := f == 1
      ⟨k,b,e,place a (orient b d),place a (orient b e)⟩ :: follow e ss
    | _ => []

/-- An unreadable strip becomes an empty chain, which fails its test. -/
def strip (s : String) : Strip :=
  match s.splitOn "," with
  | h :: t =>
    match fields h with
    | [i,d,c] => ⟨i,d,c,follow d t⟩
    | _ => ⟨0,0,0,[]⟩
  | [] => ⟨0,0,0,[]⟩

end Heat.Proof
