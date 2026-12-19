import Window.Heated

/-! Cover all six bands in each order and discharge the list of scalar
obstructions attached to the interpolated spans. -/
namespace Heat.Schedule
open Subthree Subthree.Numeric Subthree.Marginal Subthree.Poisson
open Ramsey Real MeasureTheory Heat.Scalar

structure Row where
  gain : Q
  red : Q
  blue : Q
  tests : List (Trial × List Budget)

def numbers (s : String) := (s.splitOn " ").map fun x => x.toNat?.getD 0

def budget (s : String) : Budget :=
  let v := s.splitOn "/"
  let f := fun n => fix ((numbers (v.getD 0 "")).getD n 0)
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,numbers (v.getD 1 ""),numbers (v.getD 2 "")⟩

def test (s : String) : Trial × List Budget :=
  let v := s.splitOn "+"
  let a := numbers (v.getD 0 "")
  (⟨a.getD 0 0,a.getD 1 0,a.getD 2 0,a.getD 3 0⟩,v.tail.map budget)

def decode (s : String) : Row :=
  let v := s.splitOn "|"
  let a := numbers (v.getD 0 "")
  ⟨1+scaled (a.getD 0 0) 1000000,fix (a.getD 1 0),fix (a.getD 2 0),v.tail.map test⟩

def bands : List Band := [.b0,.b1,.b2,.b3,.b4,.b5]

def start : Band → ℕ
  | .b0 => 0 | .b1 => 2 | .b2 => 4 | .b3 => 6 | .b4 => 8 | .b5 => 10

def Row.pass (r : Row) (x y : Site) (i : Band) (j : Bool) :=
  let z := r.tests.getD (start i + if j then 0 else 1) (⟨0,0,0,0⟩,[])
  checkTest x y r.red r.blue r.gain i j z.1 z.2

def Row.ok (r : Row) (x y : Site) :=
  near x r.red && near y r.blue && bands.all fun i => r.pass x y i true && r.pass x y i false

theorem Row.sound {r : Row} {x y : Site} (h : r.ok x y = true) : Impossible x y := by
  intro Ω M _ _ a μ _ D d e hd hd' he he' _ _ _ _ hk hl hx hy law fee ha hD hL hB
  simp only [ok,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨hr,hb⟩,h⟩ := h
  have red := column hx hd hd' hk hr
  have blue := column hy he he' hl hb
  have cap (s : Bool) : V (marginal a μ s) ≤ 5 := by
    cases s
    · exact (blue.fee.bound law fee).trans blue.top
    · exact (red.fee.bound law fee).trans red.top
  have order : ∃ j : Bool, V (marginal a μ (!j)) ≤ V (marginal a μ j) := by
    rcases le_total (V (marginal a μ false)) (V (marginal a μ true)) with hh|hh
    · exact ⟨true,hh⟩
    · exact ⟨false,hh⟩
  obtain ⟨j,hj⟩ := order
  obtain ⟨i,lo,hi⟩ := Band.cover (V_nonneg _) (cap (!j))
  have hv := h i (by cases i <;> simp [bands])
  have pass : r.pass x y i j = true := by cases j; exact hv.2; exact hv.1
  exact checkTest_ok ⟨red,blue,law,fee,ha,hD,hL,hB,hj,lo,hi⟩ pass

def verify : List Grid.Span → List Caps → List Row → Bool
  | [], [], [] => true
  | b::bs, z::zs, r::rs => r.ok (z.left b) (z.right b) && verify bs zs rs
  | _,_,_ => false

theorem close {bs : List Grid.Span} {zs : List Caps} {rs : List Row}
    (h : verify bs zs rs = true) : gaps bs zs := by
  induction bs generalizing zs rs with
  | nil => cases zs <;> cases rs <;> simp_all [verify,gaps]
  | cons b bs ih =>
    cases zs with
    | nil => simp [verify] at h
    | cons z zs =>
      cases rs with
      | nil => simp [verify] at h
      | cons r rs =>
        simp only [verify,Bool.and_eq_true] at h
        rw [gaps]
        exact ⟨Row.sound h.1,ih h.2⟩

#print axioms close
end Heat.Schedule
