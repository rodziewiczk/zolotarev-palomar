module

public import BerryEsseen.Analysis.GaussianPhase
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian density derivatives and elementary uniform bounds

The first three derivatives are proved by the ordinary chain/product rules.
The bounds use polynomial lower estimates for the exponential. In particular,
the third-derivative bound `2/3` does not require a Fourier representation.
-/

@[expose] public section
noncomputable section

open ProbabilityTheory

namespace BerryEsseen

def gaussianDensityD1 (x : ℝ) : ℝ := -x * gaussianPDFReal 0 1 x

def gaussianDensityD2 (x : ℝ) : ℝ := (x ^ 2 - 1) * gaussianPDFReal 0 1 x

def gaussianDensityD3 (x : ℝ) : ℝ := (3 * x - x ^ 3) * gaussianPDFReal 0 1 x

theorem gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

theorem hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (gaussianDensityD1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
    (gaussianPDFReal 0 1 0)
  convert h using 1
  · funext t
    exact gaussianPDFReal_std_eq t
  · dsimp only [Pi.neg_apply, Pi.pow_apply, id_eq]
    simp only [gaussianDensityD1, gaussianPDFReal_std_eq x]
    ring

theorem hasDerivAt_gaussianDensityD1 (x : ℝ) :
    HasDerivAt gaussianDensityD1 (gaussianDensityD2 x) x := by
  have h := ((hasDerivAt_id x).neg).mul (hasDerivAt_gaussianPDFReal_std x)
  convert h using 1
  · rfl
  · dsimp only [Pi.neg_apply, id_eq]
    simp only [gaussianDensityD1, gaussianDensityD2]
    ring

theorem hasDerivAt_gaussianDensityD2 (x : ℝ) :
    HasDerivAt gaussianDensityD2 (gaussianDensityD3 x) x := by
  have h := (((hasDerivAt_id x).pow 2).sub_const 1).mul (hasDerivAt_gaussianPDFReal_std x)
  convert h using 1
  · rfl
  · dsimp only [Pi.pow_apply, id_eq]
    simp only [gaussianDensityD1, gaussianDensityD3]
    ring

theorem continuous_gaussianDensityD1 : Continuous gaussianDensityD1 := by
  unfold gaussianDensityD1 gaussianPDFReal
  fun_prop

theorem continuous_gaussianDensityD2 : Continuous gaussianDensityD2 := by
  unfold gaussianDensityD2 gaussianPDFReal
  fun_prop

theorem continuous_gaussianDensityD3 : Continuous gaussianDensityD3 := by
  unfold gaussianDensityD3 gaussianPDFReal
  fun_prop

theorem gaussianPDFReal_zero_lt_two_fifths : gaussianPDFReal 0 1 0 < 2 / 5 := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hb : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    nlinarith [Real.pi_gt_d2, Real.sqrt_nonneg (2 * Real.pi)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  rw [inv_eq_one_div]
  exact (div_lt_iff₀ hs).mpr (by linarith)

private theorem abs_quadratic_sub_one_le_exp (u : ℝ) (hu : 0 ≤ u) :
    |u - 1| ≤ Real.exp (u / 2) := by
  have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (u - 2)]

theorem abs_gaussianDensityD2_le (x : ℝ) :
    |gaussianDensityD2 x| ≤ gaussianPDFReal 0 1 0 := by
  have he := mul_le_mul_of_nonneg_right
    (abs_quadratic_sub_one_le_exp (x ^ 2) (sq_nonneg x))
    (Real.exp_nonneg (-x ^ 2 / 2))
  have hc : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    rw [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [hc] at he
  calc
    |gaussianDensityD2 x| = gaussianPDFReal 0 1 0 *
        (|x ^ 2 - 1| * Real.exp (-x ^ 2 / 2)) := by
      rw [gaussianDensityD2, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_std_eq x]
      ring
    _ ≤ gaussianPDFReal 0 1 0 * 1 := mul_le_mul_of_nonneg_left he (gaussianPDFReal_nonneg _ _ _)
    _ = gaussianPDFReal 0 1 0 := mul_one _

theorem abs_gaussianDensityD2_lt_two_fifths (x : ℝ) :
    |gaussianDensityD2 x| < 2 / 5 :=
  (abs_gaussianDensityD2_le x).trans_lt gaussianPDFReal_zero_lt_two_fifths

/-- The fourth-order exponential lower polynomial controls the squared
third Hermite polynomial. The displayed sum of squares works for every u. -/
private theorem cubic_sq_le_exp (u : ℝ) (hu : 0 ≤ u) :
    u * (u - 3) ^ 2 ≤ (25 / 9 : ℝ) * Real.exp u := by
  have he := Real.sum_le_exp_of_nonneg hu 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hp : u * (u - 3) ^ 2 ≤ (25 / 9 : ℝ) *
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
    have hi : (25 / 9 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) -
        u * (u - 3) ^ 2 =
        (25 / 9 : ℝ) * (1 - 28 * u / 25) ^ 2 +
        (25 / 216 : ℝ) * u ^ 2 * (u - 58 / 25) ^ 2 + (443 / 135 : ℝ) * u ^ 2 := by ring
    have hnonneg : 0 ≤ (25 / 9 : ℝ) * (1 - 28 * u / 25) ^ 2 +
        (25 / 216 : ℝ) * u ^ 2 * (u - 58 / 25) ^ 2 + (443 / 135 : ℝ) * u ^ 2 := by positivity
    linarith
  nlinarith only [hp, he]

private theorem abs_cubic_mul_exp_le (x : ℝ) :
    |3 * x - x ^ 3| * Real.exp (-x ^ 2 / 2) ≤ 5 / 3 := by
  have he := mul_le_mul_of_nonneg_right (cubic_sq_le_exp (x ^ 2) (sq_nonneg x))
    (Real.exp_nonneg (-(x ^ 2)))
  have hc : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-(x ^ 2)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hb : (|3 * x - x ^ 3| * Real.exp (-x ^ 2 / 2)) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := by
    rw [mul_pow, sq_abs, hs]
    calc
      (3 * x - x ^ 3) ^ 2 * Real.exp (-(x ^ 2)) =
          (x ^ 2 * (x ^ 2 - 3) ^ 2) * Real.exp (-(x ^ 2)) := by ring
      _ ≤ (25 / 9 : ℝ) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by
        simpa only [mul_assoc] using he
      _ = (5 / 3 : ℝ) ^ 2 := by rw [hc]; norm_num
  nlinarith only [hb]

theorem abs_gaussianDensityD3_le (x : ℝ) :
    |gaussianDensityD3 x| ≤ (5 / 3 : ℝ) * gaussianPDFReal 0 1 0 := by
  calc
    |gaussianDensityD3 x| = gaussianPDFReal 0 1 0 *
        (|3 * x - x ^ 3| * Real.exp (-x ^ 2 / 2)) := by
      rw [gaussianDensityD3, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_std_eq x]
      ring
    _ ≤ gaussianPDFReal 0 1 0 * (5 / 3) :=
      mul_le_mul_of_nonneg_left (abs_cubic_mul_exp_le x) (gaussianPDFReal_nonneg _ _ _)
    _ = (5 / 3 : ℝ) * gaussianPDFReal 0 1 0 := mul_comm _ _

theorem abs_gaussianDensityD3_lt_two_thirds (x : ℝ) :
    |gaussianDensityD3 x| < 2 / 3 := by
  have hb := abs_gaussianDensityD3_le x
  have hc := gaussianPDFReal_zero_lt_two_fifths
  linarith

end BerryEsseen
