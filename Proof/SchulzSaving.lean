module

public import Proof.SchulzHeight

@[expose] public section

/-! The inverse relative height of a jump at its mean. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def saving := j.m*(1/j.B-1)

lemma height_inv : 1+j.c/j.m ≤ 1/j.B := by
  let z := j.c/j.m
  have hz : 0 < z := div_pos j.cp j.mp
  have hu : z ≤ 1/6 := (div_le_iff₀ j.mp).mpr (by linarith only [j.c_bounds.2,j.mf])
  have hl : z-2/5*z^2 ≤ -log j.B := j.height_loss
  have he : 14/15*z ≤ -log j.B := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hz.le]
  have ht := quadratic_le_exp_of_nonneg ((show 0 ≤ 14/15*z by positivity).trans he)
  rw [exp_neg,exp_log j.bp,← one_div] at ht
  have hs := pow_le_pow_left₀ (by positivity) he 2
  change 1+z ≤ _
  linarith only [ht,hs,hl,sq_nonneg z]

lemma saving_ge : j.c ≤ j.saving := by
  have hh := mul_le_mul_of_nonneg_left j.height_inv j.mp.le
  rw [mul_add,mul_div_cancel₀ _ j.mp.ne'] at hh
  unfold saving
  linarith only [hh]

lemma height_le : j.B*(1+j.c/j.m) ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_left j.height_inv j.bp.le
  rwa [mul_div_cancel₀ _ j.bp.ne'] at hh

lemma height_lt : j.B < 1 := by
  linarith only [j.height_le,mul_pos j.bp (div_pos j.cp j.mp)]

lemma height_linear : j.B ≤ 1-1/(24*j.m) := by
  have hm := j.mp
  have hh : j.B*(j.m+1/16) ≤ j.m := by
    have hg := mul_le_mul_of_nonneg_right j.height_le hm.le
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hm.ne'] at hg
    linarith only [hg,mul_le_mul_of_nonneg_left j.c_bounds.1 j.bp.le]
  apply le_of_mul_le_mul_right _ (show 0 < j.m + 1/16 by positivity)
  apply hh.trans
  field_simp
  linarith only [j.mf]

end Jump
end Zolotarev.Schulz
