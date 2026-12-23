import Window.Closure
import Move.Data

/-! Scalar records. Each one excludes its own pair of sites. -/
namespace Move
open Subthree Subthree.Numeric Heat.Schedule

structure Base where
  x : Site
  y : Site
  row : Row

def Base.ok (b : Base) := b.row.ok b.x b.y

/-- Text of a record: minimum densities, design, caps and gain, then its tests. -/
def base (s : String) : Base :=
  match s.splitOn "#" with
  | [a,r] =>
    match nums a with
    | [p,q,w,u,d,e,g] =>
      let c := 1+scaled g 1000000
      ⟨⟨fix p,1/fix w,fix d*c⟩,⟨fix q,fix u/fix w,fix e*c⟩,decode r⟩
    | _ => ⟨⟨0,0,0⟩,⟨0,0,0⟩,decode ""⟩
  | _ => ⟨⟨0,0,0⟩,⟨0,0,0⟩,decode ""⟩

theorem Base.sound {b : Base} (h : b.ok = true) : Excluded b.x b.y := Row.sound h

#print axioms Base.sound
end Move
