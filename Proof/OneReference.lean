module

public import Proof.SevenEndpoint

@[expose] public section

/-! The two-point test for one summand is parametrized by the distance
to the negative atom. The other atom is its reciprocal. -/
noncomputable section
namespace Zolotarev.One
open MeasureTheory Set Real BerryEsseen Bridge Cut

def mass (a : ℝ) := 1/(1+a^2)
def moment (a : ℝ) := (1+a^4)/(a*(1+a^2))

theorem test {a : ℝ} (ha : 0 < a) :
    mass a - gaussianCDF (-a) ≤ CQ 1 * moment a := by
  let v := a^2/(1+a^2)
  have hp : v ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold v; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hq : 1-v = mass a := by unfold v mass;field_simp;ring
  have hs : √(v*(1-v)) = a/(1+a^2) := by
    rw [hq]
    apply (sqrt_eq_iff_eq_sq (by unfold v mass;positivity) (by positivity)).mpr
    unfold v mass
    ring
  have he : bernoulliSumAtom v 1 0 = -a := by
    rw [bernoulliSumAtom,Nat.cast_one,Nat.cast_zero,one_mul,one_mul,hs]
    unfold v
    field_simp
    ring
  have hr : binaryThird v = moment a := by
    rw [binaryThird,hs,hq]
    unfold v mass moment
    field_simp
    ring
  have ht := binary_error hp 1 (bernoulliSumAtom v 1 0)
  rw [closedCDF_standardizedBernoulli_sum _ _ _ (by decide) _ (by decide),he,hr] at ht
  simpa [bernoulliSumMass,hq] using ht

theorem cq_floor : 0.36 ≤ CQ 1 := by
  have hg := gaussian_cubic (show -(4/5:ℝ) ≤ 0 by norm_num)
  have hs : gaussianCDF (-(4/5)) - 1/2 ≤ 0 := by
    by_contra! h
    linarith [mul_pos normalScale_pos h]
  have ht := test (by norm_num : (0:ℝ) < 4/5)
  norm_num [mass,moment] at ht
  linarith [mul_le_mul_of_nonpos_right normalScale_window.2 hs]

lemma slope {x y : ℝ} (h : x ≤ y) :
    gaussianCDF y - gaussianCDF x ≤ 0.4*(y-x) := by
  let f (z : ℝ) := z-normalScale*gaussianCDF z
  have hd (z : ℝ) : HasDerivAt f (1-exp (-(z^2/2))) z :=
    (hasDerivAt_id' z).sub (normal_bell z)
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv];exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
  have he := hm h
  dsimp [f] at he
  by_cases hh : gaussianCDF y - gaussianCDF x ≤ 0
  · linarith
  linarith [mul_le_mul_of_nonneg_right normalScale_window.1 (le_of_not_ge hh)]

lemma positive_side {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.4) :
    0.5 + 0.35*x ≤ gaussianCDF x := by
  have he := gaussian_cubic (neg_nonpos.mpr hx)
  rw [gaussianCDF_neg] at he
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu 2) hx
  apply le_of_mul_le_mul_left _ normalScale_pos
  linarith [mul_le_mul_of_nonneg_right normalScale_window.2 hx]

end Zolotarev.One
