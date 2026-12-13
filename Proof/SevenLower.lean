module

public import Proof.BinaryBridge
public import BerryEsseen.Probability.Reflection
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
One jump gives a rational lower bound at seven. The choice p = 343/743
makes the square root of the total binomial variance equal to 980/743.
The linear tangent to the exponential suffices for the Gaussian integral.
-/

noncomputable section
namespace Zolotarev.Bridge

open MeasureTheory Set Real BerryEsseen Cut

lemma gaussian_cubic {z : ℝ} (hz : z ≤ 0) :
    normalScale*(gaussianCDF z - 1/2) ≤ z-z^3/6 := by
  let f (x : ℝ) := normalScale*gaussianCDF x - (x-x^3/6)
  have hd (x : ℝ) : HasDerivAt f (exp (-(x^2/2)) - (1-x^2/2)) x := by
    convert (normal_bell x).sub
      ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)) using 1
    push_cast
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-(x^2/2))])
  have hg := gaussianCDF_neg 0
  rw [neg_zero] at hg
  have he := hm hz
  dsimp [f] at he
  rw [show gaussianCDF 0 = 1/2 by linarith] at he
  linarith

lemma normalScale_window : normalScale ∈ Icc (5/2:ℝ) (250663/100000) := by
  have he : normalScale^2 = 2*π := Real.sq_sqrt (by positivity)
  have hh := normalScale_pos
  constructor
  · nlinarith [Real.pi_gt_d2]
  · nlinarith [Real.pi_lt_d6]

lemma seven_jump_gaussian :
    gaussianCDF (-(43/245)) ≤ 1/2 - (43/245-(43/245)^3/6)/(250663/100000) := by
  have he := gaussian_cubic (show -(43/245:ℝ) ≤ 0 by norm_num)
  have hh : gaussianCDF (-(43/245)) - 1/2 ≤ 0 := by
    by_contra! h
    linarith [mul_pos normalScale_pos h]
  linarith [mul_le_mul_of_nonpos_right normalScale_window.2 hh]

lemma binary_scaled {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    √(n*(p*(1-p)))*(closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x -
      gaussianCDF x) ≤ CQ n * (1-2*p*(1-p)) := by
  have hv := mul_pos hp.1 (sub_pos.mpr hp.2)
  have he := mul_le_mul_of_nonneg_right (binary_error hp n x) (sqrt_nonneg (p*(1-p)))
  rw [binaryThird,mul_assoc (CQ n),div_mul_cancel₀ _ (sqrt_pos_of_pos hv).ne'] at he
  rw [Real.sqrt_mul (by positivity)]
  linarith only [he]

theorem seven_lower : (40144:ℝ)/100000 < CQ 7 := by
  let p : ℝ := 343/743
  have hp : p ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [p]
  have hs : √((7:ℝ)*(p*(1-p))) = 980/743 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num [p]) (by norm_num)).mpr
    norm_num [p]
  have ht : bernoulliSumAtom p 7 3 = -(43/245) := by
    unfold bernoulliSumAtom
    rw [Nat.cast_ofNat,Nat.cast_ofNat,hs]
    norm_num [p]
  have he := binary_scaled hp 7 (bernoulliSumAtom p 7 3)
  rw [closedCDF_standardizedBernoulli_sum p hp 7 (by decide) 3 (by decide),ht,
    Nat.cast_ofNat,hs] at he
  norm_num [Finset.sum_range_succ,bernoulliSumMass,p,Nat.choose] at he
  linarith only [he,seven_jump_gaussian]

theorem seven_scale : 99/100 ≤ normalScale * CQ 7 := by
  have he := mul_le_mul normalScale_window.1 seven_lower.le (by norm_num) normalScale_pos.le
  linarith only [he]

end Zolotarev.Bridge
