import Move.Final
/-! Damaged data must fail the same Boolean checks that the proof evaluates. -/
namespace Move
open Subthree.Numeric Heat.Proof

def sample := (records.zipIdx.filter fun z => z.2 % 40 = 0).map Prod.fst
def bump (b : Base) : Base := {b with x := {b.x with D := b.x.D*(1+scaled 1 1000)}}
def drop (b : Base) : Base := {b with row := {b.row with tests := b.row.tests.drop 1}}
def light (e : Entry) : Entry :=
  {e with span := {e.span with o := {e.span.o with w := e.span.o.w*99/100}}}
def cheap (e : Entry) : Subthree.Grid.Span := {e.span with
  lo := {e.span.lo with rates := {e.span.lo.rates with a := e.span.lo.rates.a*9999/10000}}}
def strips := part5.take 12

/-- Every sampled item passes unaltered and fails after each change. -/
def rejected : Bool :=
  sample.length == 32 && sample.all Base.ok &&
  sample.all (fun b => !(bump b).ok && !(drop b).ok) &&
  entries.length == 1761 && entries.all (fun e => e.fits records) &&
  entries.all (fun e => !(light e).fits records && !(e.caps records).ok (cheap e)) &&
  strips.length == 12 && strips.all Strip.ok &&
  strips.all (fun s => !({s with pieces := s.pieces.eraseIdx 3} : Strip).ok &&
    !({s with i := s.i-12} : Strip).ok && !({s with pieces := []} : Strip).ok) &&
  !(strip "700 nonsense").ok
example : rejected = true := by native_decide
end Move
