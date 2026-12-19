import Window.Arms
import Subthree.Material

/-! A nondecreasing schedule, certified at both ends of each interval. -/
namespace Heat.Schedule
open Subthree.Numeric Heat.Window Real

lemma interpolate (c x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    exp (c*(a*x+b*y)) ≤ a*exp (c*x)+b*exp (c*y) := by
  have h := convexOn_exp.2 (Set.mem_univ (c*x)) (Set.mem_univ (c*y)) ha hb hs
  simp only [smul_eq_mul] at h
  convert h using 2
  ring

lemma segment {U F R ρ d L x y z : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d) (ht : d ≤ 1)
    (hx : expense U F R ρ d x ≤ L) (hy : expense U F R ρ d y ≤ L)
    (h : x ≤ z) (h' : z ≤ y) : expense U F R ρ d z ≤ L := by
  rcases h.eq_or_lt with rfl | h
  · exact hx
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have hp := sub_pos.mpr (h.trans_le h')
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h') hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h.le) hp.le
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have hz : z = a*x+b*y := by unfold a b; field_simp; ring
  suffices expense U F R ρ d z ≤ a*expense U F R ρ d x+b*expense U F R ρ d y by
    apply this.trans
    calc
      _ ≤ a*L+b*L := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = L := by rw [← add_mul,hs,one_mul]
  rw [hz]
  have he : 0 ≤ 1-d := sub_nonneg.mpr ht
  have hi (c : ℝ) := interpolate c x y a b ha hb hs
  unfold expense Mix.variance
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (hi 2) (show 0 ≤ R*(1-d)^2 by positivity),
    mul_le_mul_of_nonneg_left (hi (-2*((1-d)/d))) (show 0 ≤ R*(2*d*(1-d)) by positivity),
    mul_le_mul_of_nonneg_left (hi (2*((1-d)/d)^2)) (show 0 ≤ R*d^2 by positivity),
    congrArg (fun w => w*((F-U)*d-R)) hs]

def edge (U F R ρ d L z : Q) :=
  let a := 1-d
  let k := a/d
  let t := num 2
  let v := a*a*(t*z).ehi + t*d*a*(t*k*z).decay + d*d*(t*k*k*z).ehi
  (F*d+R*v).le (L+U*d+ρ*z+R)

lemma edge_ok {U F R ρ d L z : Q} (ht : d.v ≤ 1) (h : edge U F R ρ d L z = true) :
    expense U.v F.v R.v ρ.v d.v z.v ≤ L.v := by
  let a := 1-d
  let k := a/d
  have ha : a.v = 1-d.v := by rw [show a = 1-d from rfl,Q.sub (by simpa using ht),Q.one]
  have hk : k.v = (1-d.v)/d.v := by rw [show k = a/d from rfl,Q.div,ha]
  have h1 := (num 2*z).ehi_ok
  have h2 := (num 2*k*z).decay_ok
  have h3 := (num 2*k*k*z).ehi_ok
  norm_num only [Q.mul,Q.num_v,Nat.cast_ofNat] at h1 h2 h3
  rw [show 2*k.v*k.v = 2*k.v^2 by ring] at h3
  rw [show -(2*k.v*z.v) = -2*k.v*z.v by ring] at h2
  have hm := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg a.nn a.nn))
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) d.nn) a.nn)))
    (mul_le_mul_of_nonneg_left h3 (mul_nonneg d.nn d.nn))
  have hu := add_le_add_right (mul_le_mul_of_nonneg_left hm R.nn) (F.v*d.v)
  have H := Q.le_iff.mp h
  norm_num only [Q.add,Q.mul,Q.num_v,Nat.cast_ofNat] at H
  have HH := hu.trans H
  rw [hk,ha] at HH
  unfold expense Mix.variance
  dsimp only
  linarith only [HH]

def finish (i : ℕ) := scaled (i/1000) 1000
def fraction (i : ℕ) := scaled (i%1000) 100

def schedule (U F R ρ L m : Q) : Q → Q → List ℕ → Bool
  | _, _, [] => false
  | x, prev, i::rest =>
    let y := finish i
    let d := fraction i
    d.pos && d.le 1 && prev.le d && edge U F R ρ d L x && edge U F R ρ d L y &&
      (m.le y || schedule U F R ρ L m y d rest)

lemma schedule_ok {U F R ρ L m x prev : Q} {xs : List ℕ}
    (h : schedule U F R ρ L m x prev xs = true) :
    ∃ f : ℝ →o UnitI, (∀ z, 0 < (f z).val) ∧ (∀ z, prev.v ≤ (f z).val) ∧
       ∀ z, x.v ≤ z → z ≤ m.v → expense U.v F.v R.v ρ.v (f z).val z ≤ L.v := by
  induction xs generalizing x prev with
  | nil => simp [schedule] at h
  | cons i rest ih =>
    simp only [schedule,Bool.and_eq_true,Bool.or_eq_true,Q.le_iff,Q.one] at h
    obtain ⟨⟨⟨⟨⟨hp,hu⟩,hl⟩,hx⟩,hy⟩,he⟩ := h
    have hd := Q.pos_ok hp
    let d : UnitI := ⟨(fraction i).v,hd.le,hu⟩
    have hs := fun z => segment (z := z) R.nn hd.le hu (edge_ok hu hx) (edge_ok hu hy)
    rcases he with he|he
    · exact ⟨⟨fun _ => d,monotone_const⟩,fun _ => hd,fun _ => hl,
        fun z h1 h2 => hs z h1 (h2.trans he)⟩
    obtain ⟨f,hf,hb,hg⟩ := ih he
    let g := fun z => if z ≤ (finish i).v then d else f z
    have mono : Monotone g := by
      intro z w hw
      unfold g
      split_ifs with hz hw'
      · exact le_rfl
      · exact hb w
      · exfalso; order
      · exact f.monotone hw
    refine ⟨⟨g,mono⟩,?_,?_,?_⟩
    · intro z
      change 0 < (g z).val
      unfold g
      split
      · exact hd
      · exact hf z
    · intro z
      change prev.v ≤ (g z).val
      unfold g
      split
      · exact hl
      · exact hl.trans (hb z)
    · intro z h1 h2
      change expense _ _ _ _ (g z).val _ ≤ _
      unfold g
      split
      next hz => exact hs z h1 hz
      next hz => exact hg z (le_of_not_ge hz) h2

structure Budget where
  U : Q
  F : Q
  V : Q
  H : Q
  P : Q
  m : Q
  dep : Q
  L : Q
  K : Q
  left : List ℕ
  right : List ℕ

def Budget.ok (b : Budget) (R : Q) :=
  b.m.pos && b.m.le 1 && b.U.le b.F && b.V.le b.H &&
  (b.dep + b.U*b.m/num 2).le b.U && (b.dep+b.V*b.m/num 2).le b.V &&
  (b.F*b.m.decay+b.H).le b.P && (b.F+b.H*b.m.decay).le b.P &&
  (b.U+b.V+b.L+b.K).le b.P &&
  schedule b.U b.F R b.dep b.L b.m 0 0 b.left &&
  schedule b.V b.H R b.dep b.K b.m 0 0 b.right

theorem Budget.sound {b : Budget} {R : Q} (h : b.ok R = true) :
    Nonempty (Bank b.U.v b.F.v b.V.v b.H.v R.v b.P.v) := by
  simp only [ok,Bool.and_eq_true,Q.le_iff,Q.one,Q.add,Q.div,Q.mul,Q.num_v,Nat.cast_ofNat] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,ht⟩,hf⟩,hh⟩,hr⟩,hb⟩,h1⟩,h2⟩,hs⟩,hx⟩,hy⟩ := h
  obtain ⟨f,hf',_,hx⟩ := schedule_ok hx
  obtain ⟨g,hg',_,hy⟩ := schedule_ok hy
  rw [Q.zero] at hx hy
  exact ⟨⟨b.m.v,b.dep.v,b.L.v,b.K.v,Q.pos_ok hm,ht,b.U.nn,hf,b.V.nn,hh,b.dep.nn,
    by linarith only [hr],by linarith only [hb],⟨f,hf',hx⟩,⟨g,hg',hy⟩,
    (add_le_add_left (mul_le_mul_of_nonneg_left b.m.decay_ok b.F.nn) _).trans h1,
    (add_le_add_right (mul_le_mul_of_nonneg_left b.m.decay_ok b.H.nn) _).trans h2,hs⟩⟩

#print axioms Budget.sound
end Heat.Schedule
