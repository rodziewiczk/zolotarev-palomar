module

public import Proof.SchulzEdges

@[expose] public section

/-! For one trial, use the larger of the two elementary comparisons
between the standard deviation and the smaller atom probability. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

lemma one_linear (hp : p ∈ Ioo (0:ℝ) 1) :
    2*b p*Z 1 0 p ≤ (1-2*p)*σ 1 p+4*p/5 := by
  have hs := σpos (by decide : 0 < 1) hp
  have hq := sub_pos.mpr hp.2
  have ht := tail_line (div_pos hs hq).le
  have he : σ 1 p*(σ 1 p/(1-p)) = p := by
    rw [← mul_div_assoc,← sq,σsq (by decide) hp,Nat.cast_one,one_mul,mul_div_cancel_right₀ _ hq.ne']
  rw [Z_zero (by decide) hp,pow_one]
  rw [show 2*b p*(σ 1 p/b p*(1-p-tail (σ 1 p/(1-p)))) =
      2*σ 1 p*(1-p-tail (σ 1 p/(1-p))) by have := b_pos p;field_simp]
  linarith only [mul_le_mul_of_nonneg_left ht hs.le,he]

lemma Z_one (hp : p ∈ Ioo (0:ℝ) 1) : Z 1 0 p < esseenConstant := by
  apply lt_of_le_of_lt _ esseen_gt
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) (b_pos p))
  apply (one_linear hp).trans
  have hs := σsq (by decide : 0 < 1) hp
  rw [Nat.cast_one,one_mul] at hs
  have ht := σpos (by decide : 0 < 1) hp
  rw [b_skew,Jump.skew]
  rcases le_total (2*p) 1 with h|h
  · have hh : σ 1 p ≤ 1/2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [hs,sq_nonneg (2*p-1)]
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h),
      sq_nonneg (8*(2*p-1)+1),sq_nonneg (2*p-1)]
  have hh : 1-p ≤ σ 1 p := by
    apply le_of_sq_le_sq _ ht.le
    linarith only [hs,mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hp.2).le]
  linarith only [mul_le_mul_of_nonpos_left hh (sub_nonpos.mpr h),
    mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hp.2).le,sq_nonneg (2*p-1)]

end Zolotarev.Schulz
