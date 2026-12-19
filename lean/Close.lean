import Pool.Fill
import Pool.Book

noncomputable section
namespace Pool.Proof
open Overlaps Filter Real
open Overlaps.Cert (S val val_S val_sub val_lt_one sPos upper upper_ok)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

lemma start_sound {i d c : ℕ} (hi : i < 1600) (hd : d < S) (hu : upper S (S-d) c = true)
    (h : 8*c + (3200-i)*heightN i < heightN i + (3200-i)*heightN (i+1)) :
    val d < 1 - exp (-slope i) := by
  have hs := sPos
  have hlog := upper_ok (by decide : 0 < S) (Nat.sub_pos_of_lt hd) hu
  have he : (S:ℝ)/((S-d:ℕ):ℝ) = (1-val d)⁻¹ := by
    rw [← val_S, ← val_sub hd.le, val, inv_div]
  rw [he, Real.log_inv] at hlog
  have hc : val c < slope i := by
    have h' : 8*(c:ℝ) + ((3200-i:ℕ):ℝ)*heightN i <
        (heightN i:ℝ) + ((3200-i:ℕ):ℝ)*heightN (i+1) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : i ≤ 3200)] at h'
    push_cast at h'
    unfold slope
    rw [ordinate_eq,ordinate_eq]
    unfold val
    field_simp
    linarith only [h']
  have hd' : 0 < 1-val d := sub_pos.mpr (val_lt_one hd)
  have h' : exp (-slope i) < 1-val d := (Real.lt_log_iff_exp_lt hd').mp (by linarith)
  linarith

theorem of_certificate {strips : List Strip}
    (ho : strips.map Strip.i = List.range' 32 1568)
    (ha : offers.all valid = true) (hp : strips.all Strip.ok = true)
    (pay : Pay) : Criterion := by
  intro i hi hi' d hd hu
  have hm : i ∈ strips.map Strip.i := by
    rw [ho]
    exact List.mem_range'.mpr ⟨i-32, by omega, by omega⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp hp _ hz
  simp only [Strip.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hh,hl⟩,hs⟩,hc⟩ := h
  obtain ⟨_,_,ht⟩ := of_decide_eq_true hh
  have hstart := start_sound hi' ht hl (of_decide_eq_true hs)
  exact chain_sound pay ha hc (hstart.le.trans hd) hu ht

theorem criterion (pay : Pay) : Criterion :=
  of_certificate ordered validOffers passed pay

theorem decimal : exp (2*0.547719250141) < 2.99049372826875 := by
  have h := Real.sum_range_le_log_div (x := 199049372826875/399049372826875)
    (by norm_num) (by norm_num) 26
  rw [show (1+(199049372826875:ℝ)/399049372826875)/(1-199049372826875/399049372826875)
          = 2.99049372826875 by norm_num] at h
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem from_prices (pay : Pay) :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.095438500282 ∧
    exp 1.095438500282 < 2.99049372826875 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.9905:ℝ)^n := by
  rw [show (1.095438500282:ℝ) = 2*0.547719250141 by norm_num]
  have h := criterion pay
  obtain ⟨N,hN⟩ := diagonal h
  exact ⟨root_bound h,decimal,N,fun n hn => (hN n hn).1⟩

#print axioms Pool.Proof.of_certificate
#print axioms Pool.Proof.decimal
#print axioms Pool.root_bound
#print axioms Pool.Proof.from_prices
end Pool.Proof
