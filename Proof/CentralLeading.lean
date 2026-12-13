module

public import Proof.CentralGaussian

@[expose] public section

/-! The limiting majorant is integrated at the actual threshold, which
is allowed to vary with the sample size. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Cut Bridge Match Phase Frequency

def mainWave (v x u : ℝ) := (3*wave0 x u + v*wave2 x u)/(6*π)

lemma mainWave_int (v x : ℝ) : IntegrableOn (mainWave v x) (Ioi 0) :=
  (((wave0_int x).const_mul 3).add ((wave2_int x).const_mul v)).div_const _

lemma mainWave_eq (v x : ℝ) :
    normalScale * (∫ u in Ioi (0:ℝ), mainWave v x u) =
      exp (-(x^2/2)) * (3+v*(1-x^2))/6 := by
  unfold mainWave
  rw [integral_div,integral_add ((wave0_int x).const_mul 3) ((wave2_int x).const_mul v),
    integral_const_mul,integral_const_mul,second_transform,
    show (∫ u in Ioi (0:ℝ), wave0 x u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two x,
    gaussianPDFReal_def,normalScale]
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div]
  field_simp

def lead (μ : Measure ℝ) (x u : ℝ) :=
  (period μ / ρ μ) * mainWave (1-2*p μ) x u +
  (excess μ / ρ μ) * mainWave 1 0 u

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma lead_int (μ : Measure ℝ) (x : ℝ) : IntegrableOn (lead μ x) (Ioi 0) :=
  ((mainWave_int _ _).const_mul _).add ((mainWave_int _ _).const_mul _)

lemma rho_ge_one (hm : Standard μ) : 1 ≤ ρ μ := by
  have he := hm.excess_nonneg
  unfold excess at he
  linarith [binary_one hm]

theorem lead_eq (hm : Standard μ) (x : ℝ) :
    normalScale * (∫ u in Ioi (0:ℝ), lead μ x u) * ρ μ =
      shape (p μ) x / r μ + 2/3*excess μ := by
  have hρ : 0 < ρ μ := lt_of_lt_of_le zero_lt_one (rho_ge_one hm)
  have hr := hm.r_pos
  unfold lead
  rw [integral_add ((mainWave_int _ _).const_mul _) ((mainWave_int _ _).const_mul _),
    integral_const_mul,integral_const_mul,mul_add,mul_left_comm normalScale (period μ/ρ μ),
    mul_left_comm normalScale (excess μ/ρ μ),mainWave_eq,mainWave_eq,period]
  norm_num [shape]
  field_simp

end Zolotarev.Central
