import Pool.Diagonal
import Subthree.Listed

namespace Pool.Proof
open Subthree.Grid
open Overlaps.Cert (S)
set_option maxRecDepth 20000
structure Offer where
  o : Design
  l : Row
  r : Row

def outer (a : Outer) : Offer := ⟨a.o,a.z,a.z⟩
def ofSpan (a : Span) : Offer := ⟨a.o,a.lo,a.hi⟩
def choices (b : Block) : List Offer :=
  outer b.red :: (match b.lane with
    | .low _ => []
    | .high a ss => outer a :: ss.map ofSpan)
def offers := Table.rows.flatMap choices
def get (j : ℕ) : Offer := offers.getD j (outer Table.block4.red)
def validRow (o : Design) (z : Row) : Bool :=
  decide (0 < z.p ∧ z.p < S ∧ 0 < z.q ∧ z.q < S) &&
    Subthree.indices.all (z.rates.supports o.u)
def valid (a : Offer) := a.o.ok && validRow a.o a.l && validRow a.o a.r

structure Point where
  m : ℕ
  n : ℕ
  b : ℕ
  e : ℕ
def Point.t (p : Point) := p.m + p.n
def Point.avg (p : Point) (a b : ℕ) := p.m*a + p.n*b
def Point.A (p : Point) (a : Offer) := p.avg a.l.rates.a a.r.rates.a
def Point.C (p : Point) (a : Offer) := p.avg a.l.rates.c a.r.rates.c
def heightN (j : ℕ) := if j=0 ∨ j=3200 then 80802686832 else value j
def knots := indices.map fun j => (j,heightN j)

def supportTest (w a b t : ℕ) (z : ℕ × ℕ) :=
  decide (3200*z.2*w*t ≤ 8*S*(z.1*a+(3200-z.1)*b*t))
def budget (p : Point) (a : Offer) (i : ℕ) :=
  decide (i ≤ 3200 ∧
   8*S*((3200-i)*(p.A a+p.e*p.t)+i*(p.C a+p.b*p.t)) <
       3200*(S+a.o.w+a.o.u)*heightN i*p.t)
def Point.ok (p : Point) (a : Offer) (d i : ℕ) :=
  decide (0 < p.t ∧ p.avg a.l.p a.r.p < d*p.t ∧
         (a.o.u = 0 ∨ p.avg a.l.q a.r.q + d*p.t < S*p.t)) &&
  knots.all (supportTest S (p.A a) p.b p.t) &&
  knots.all (supportTest a.o.u (p.C a) p.e p.t) &&
  budget p a i && budget p a (i+1)

structure Piece where
  idx : ℕ
  flip : Bool
  stop : ℕ
  l : Point
  r : Point

def orient (b : Bool) (d : ℕ) := if b then S-d else d
def axis (b : Bool) (i : ℕ) := if b then 3199-i else i
def Piece.ok (z : Piece) (start i : ℕ) :=
  decide (start < z.stop ∧ z.stop ≤ S ∧ z.idx < offers.length) &&
  z.l.ok (get z.idx) (orient z.flip start) (axis z.flip i) &&
  z.r.ok (get z.idx) (orient z.flip z.stop) (axis z.flip i)
def chain (i : ℕ) : ℕ → List Piece → Bool
  | d, [] => decide (d=S)
  | d, a::as => a.ok d i && chain i a.stop as

structure Strip where
  i : ℕ
  start : ℕ
  cap : ℕ
  pieces : List Piece
def Strip.ok (z : Strip) :=
  decide (32 ≤ z.i ∧ z.i < 1600 ∧ z.start < S) &&
  Overlaps.Cert.upper S (S-z.start) z.cap &&
  decide (8*z.cap + (3200-z.i)*heightN z.i <
      heightN z.i+(3200-z.i)*heightN (z.i+1)) &&
  chain z.i z.start z.pieces

end Pool.Proof
