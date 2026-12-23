import Heat.Reduction
import Move.Base

/-! A list of checked records settles every span carried by one of them. -/
namespace Move
open Subthree Subthree.Numeric Heat.Scalar

def Entry.caps (bs : List Base) (e : Entry) : Caps :=
  let b := bs.getD e.base (Move.base "")
  ⟨⟨b.x.D,fix e.red.1,fix e.red.2.1,fix e.red.2.2⟩,
   ⟨b.y.D,fix e.blue.1,fix e.blue.2.1,fix e.blue.2.2⟩⟩

def Entry.fits (bs : List Base) (e : Entry) : Bool :=
  match bs[e.base]? with
  | some b => carries b.x ((e.caps bs).left e.span) && carries b.y ((e.caps bs).right e.span)
  | none => false

theorem Entry.sound {bs : List Base} (hb : bs.all Base.ok = true) {e : Entry}
    (h : e.fits bs = true) :
    Heat.Scalar.Impossible ((e.caps bs).left e.span) ((e.caps bs).right e.span) := by
  unfold fits at h
  split at h
  · rename_i b hget
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    have hm : b ∈ bs := List.mem_of_getElem? hget
    have he : Excluded b.x b.y := @Base.sound b (List.all_eq_true.mp hb b hm)
    have hi : Move.Impossible ((e.caps bs).left e.span) ((e.caps bs).right e.span) :=
      @Excluded.carry _ _ _ _ @he (carries_ok hx) (carries_ok hy)
    exact @hi
  · contradiction

theorem settled {bs : List Base} (hb : bs.all Base.ok = true) (es : List Entry)
    (h : es.all (Entry.fits bs) = true) :
    gaps (es.map Entry.span) (es.map (Entry.caps bs)) := by
  induction es with
  | nil => exact trivial
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact ⟨Entry.sound hb h.1,ih h.2⟩

#print axioms settled
end Move
