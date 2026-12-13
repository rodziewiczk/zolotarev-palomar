module

public import Proof.TwoNormal

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

lemma u_sq (b : ℝ) : (u b)^2*(1+b^2) = b^2 := by
  have hp := rpos b
  rw [← radius,u,div_pow];field_simp

lemma u_small {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.28) : u b ∈ Icc (0:ℝ) 0.27 := by
  have h := div_nonneg hb.1 (rpos b).le
  refine ⟨h,?_⟩
  by_contra! h'
  have hu : (0.27:ℝ)^2 < u b ^ 2 := by nlinarith
  nlinarith [u_sq b,mul_lt_mul_of_pos_right hu (show 0 < 1+b^2 by positivity),
    pow_le_pow_left₀ hb.1 hb.2 2]

lemma atom_lower {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.28) :
    1/4 + b/2 - b^3/4 + 0.23125*b^2 ≤ atom b^2 := by
  have hh : 0 ≤ b := hb.1
  have hs : b^2 ≤ 0.28^2 := pow_le_pow_left₀ hb.1 hb.2 2
  have hu : 0.925*b^2 ≤ u b ^ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+b^2 by positivity)
    rw [u_sq]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]
  have he : b-b^3/2 ≤ u b := by
    rw [u, le_div_iff₀ (rpos b)]
    have hr : R b ≤ 1+b^2/2 := by nlinarith [radius b,sq_nonneg (b^2)]
    have hn : 0 ≤ b-b^3/2 := by nlinarith [mul_le_mul_of_nonneg_right hs hh]
    nlinarith only [mul_le_mul_of_nonneg_left hr hn,pow_nonneg hh 5]
  rw [atom]
  linarith

lemma third_lower {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.28) :
    1+1.44*b^2 ≤ third b := by
  have hs : b^2 ≤ 0.28^2 := pow_le_pow_left₀ hb.1 hb.2 2
  have ht := pow_le_pow_left₀ (sq_nonneg b) hs 2
  have hp := rpos b
  rw [third,le_sub_iff_add_le]
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,one_div,mul_assoc,inv_mul_cancel₀ hp.ne']
  suffices (1+1.44*b^2)*R b ≤ 1+2*b^2 by linarith [radius b]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,radius]
  have hw : 0 ≤ 0.12-0.9536*b^2-2.0736*(b^2)^2 := by linarith
  linarith only [mul_nonneg hw (sq_nonneg b)]

theorem central_reference {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.28) :
    G b ≤ atom b^2 + cost*third b := by
  rcases le_total (CQ 2/√2) 0.252 with h|h
  · rw [cost,min_eq_left h]
    linarith [reference b]
  rw [cost,min_eq_right h]
  linarith only [atom_lower hb,third_lower hb,G_linear hb.1,
    mul_le_mul_of_nonneg_right hb.2 (sq_nonneg b),sq_nonneg (b-0.0615),sq_nonneg b,hb.1]

end Zolotarev.Two
