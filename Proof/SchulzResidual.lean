module

public import Proof.SchulzMass

@[expose] public section

/-! Compare the binomial tail with a Gaussian plus a multiple of the
actual jump. The multiplier can be any differentiable function of t. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory

def normal (p : ℝ) := gaussianCDF (-√j.m*j.t p)
def residual (f : ℝ → ℝ) (p : ℝ) := j.cdf p-j.normal p-j.mass p*f (j.t p)

lemma normal_deriv (hp : p ∈ Ioo j.s 1) :
    HasDerivAt j.normal (-(j.mass p * j.speed p * j.m / j.B)) p := by
  have hm := j.mp
  have he := (hasDerivAt_gaussianCDF (-√j.m*j.t p)).comp p ((j.t_deriv hp).const_mul (-√j.m))
  have hs : 0 < j.mass j.s := j.mass_pos ⟨j.sp,j.slt⟩
  have hsq : (-√j.m*j.t p)^2 = j.m*j.t p^2 := by rw [mul_pow,neg_sq,sq_sqrt hm.le]
  convert he using 1
  · rfl
  · rw [j.mass_eq (Ioo_subset_Ico_self hp),B,gaussianPDFReal_def]
    simp only [NNReal.coe_one,sub_zero,mul_one,hsq,neg_div]
    change -(j.mass j.s * _ * _ * _ / (normalScale*√j.m*j.mass j.s)) = _
    unfold normalScale
    field_simp
    simp only [sq_sqrt hm.le]
    ring

lemma residual_deriv {f : ℝ → ℝ} {a : ℝ} (hp : p ∈ Ioo j.s 1)
    (hf : HasDerivAt f a (j.t p)) :
    HasDerivAt (j.residual f)
      (j.mass p*j.speed p*(j.m*j.t p*(f (j.t p)-j.G p)+j.saving-a)) p := by
  have ht := j.tp hp
  have hb := j.bp
  have hh := ((j.cdf_deriv hp).sub (j.normal_deriv hp)).sub
    ((j.mass_deriv hp).mul (hf.comp p (j.t_deriv hp)))
  convert hh using 1
  · rfl
  · simp only [Function.comp_apply,G,saving]
    field_simp
    ring

lemma rate_factor (hp : p ∈ Ioo j.s 1) : 0 < j.mass p*j.speed p :=
  mul_pos (j.mass_pos (j.inside (Ioo_subset_Ico_self hp))) (j.speed_pos hp)

end Jump
end Zolotarev.Schulz
