module

public import Proof.TwoOrdering

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Match Phase Bridge Truncation

lemma cdf_eq (P : ProbabilityMeasure ℝ) (b : ℝ) :
    closedCDF (normalizedSumLaw P 2) (-(√2*b)) = 1-prob P b := by
  let μ := (P:Measure ℝ)
  let Y (z : ℝ × ℝ) := -2*b-(z.1+z.2)
  have hy : Measurable Y := by unfold Y;fun_prop
  have he : prob P b = 1-(μ.prod μ).real {z | 0 ≤ Y z} := by
    change (∫ z, 1-closed (Y z) ∂μ.prod μ) = _
    rw [integral_sub (integrable_const _) (closed_int hy),mean_closed hy,
      integral_const,probReal_univ,one_smul]
  rw [he,sub_sub_cancel]
  have hc := closedCDF_normalizedSumLaw_raw P 2 (by decide) (-2*b)
  rw [Nat.cast_ofNat,show -2*b/√2 = -(√2*b) by
    rw [div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun z : ℝ => z*b) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]] at hc
  rw [hc]
  have h := measurePreserving_finTwoArrow μ
  rw [← h.map_eq,Measure.real,Measure.real,Measure.map_apply h.measurable
    (measurableSet_le measurable_const hy)]
  congr 2
  ext x
  simp [Fin.sum_univ_two,Y,sub_nonneg]

lemma normal_eq (b : ℝ) : gaussianCDF (-(√2*b)) = 1-G b := gaussianCDF_neg _

def Lower (c : ℝ) (b : ℝ) := ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
  G b ≤ prob P b + c*ρ P

theorem equality_of_tests {c : ℝ} (hc : √2*c ≤ CQ 2) (h : ∀ b : ℝ, Lower c b) :
    BerryEsseen.optimalConstant 2 = Zolotarev.Bridge.CQ 2 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  have hr : 0 ≤ ρ P := thirdAbsoluteMoment_nonneg P
  let b := -x/√2
  have hx : -(√2*b) = x := by unfold b;field_simp
  apply hb.not_ge
  change √(↑(2:ℕ):ℝ)*(closedCDF (normalizedSumLaw P 2) x - gaussianCDF x) ≤ CQ 2 * ρ P
  rw [Nat.cast_ofNat,← hx,cdf_eq,normal_eq]
  linarith only [mul_le_mul_of_nonneg_right hc hr,mul_le_mul_of_nonneg_left (h b P hP)
    (sqrt_nonneg (2:ℝ))]

end Zolotarev.Two
