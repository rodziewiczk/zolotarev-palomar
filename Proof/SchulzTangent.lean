module

public import Proof.SchulzSharp

@[expose] public section

/-! The two supporting-line bounds for the normal tail. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def unit := normalScale*√j.m
def H (x : ℝ) := j.unit*gaussianCDF (-√j.m*x)
def fall (x : ℝ) := j.m*exp (-(j.m*x^2/2))

lemma unit_pos : 0 < j.unit := mul_pos normalScale_pos (sqrt_pos.mpr j.mp)
lemma fall_pos (x : ℝ) : 0 < j.fall x := mul_pos j.mp (exp_pos _)
lemma H_deriv (x : ℝ) : HasDerivAt j.H (-j.fall x) x := by
  have he := ((hasDerivAt_gaussianCDF (-√j.m*x)).comp x
    ((hasDerivAt_id' x).const_mul (-√j.m))).const_mul j.unit
  have hm := j.mp
  convert he using 1
  · rfl
  · simp only [unit,fall,normalScale,gaussianPDFReal_def,NNReal.coe_one,sub_zero,
      mul_one,mul_pow,neg_sq,sq_sqrt hm.le]
    field_simp
    simp only [sq_sqrt hm.le]

lemma H_bounds (hx : 0 ≤ x) (hxy : x < y) :
    j.fall y*(y-x) ≤ j.H x-j.H y ∧ j.H x-j.H y ≤ j.fall x*(y-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope j.H (fun t => -j.fall t) hxy
    (fun t _ => (j.H_deriv t).continuousAt.continuousWithinAt) (fun t _ => j.H_deriv t)
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  have h₁ : j.fall y ≤ j.fall z := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) j.mp.le
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx.trans hz.1.le) hz.2.le 2) j.mp.le]
  have h₂ : j.fall z ≤ j.fall x := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) j.mp.le
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hz.1.le 2) j.mp.le]
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hxy).le]
  · linarith only [he,mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hxy).le]

lemma H_tangent (hx : 0 ≤ x) (hy : 0 ≤ y) :
    j.H x-j.H y ≤ j.fall x*(y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · exact (j.H_bounds hx h).2
  · simp [h]
  · linarith only [(j.H_bounds hy h).1]

lemma H_anti (hx : 0 ≤ x) (h : x ≤ y) : j.H y ≤ j.H x := by
  have he := j.H_tangent (hx.trans h) hx
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (j.fall_pos y).le (sub_nonpos.mpr h)]

end Jump
end Zolotarev.Schulz
