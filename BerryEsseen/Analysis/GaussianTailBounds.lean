module

public import BerryEsseen.Analysis.GaussianDensityDerivatives
public import BerryEsseen.Certificates.FourierAndPearsonCerts
public import BerryEsseen.Probability.Reflection
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Probability.CDF

/-!
# Quantitative Tail and Polynomial Enclosures for `gaussianCDF`

This module proves self-contained lower and upper rational enclosures for the
standard normal cumulative distribution function `gaussianCDF` across `ℝ`, along
with the classical Mills tail inequality and `C29` (`CERT-CONST-PHI-NEG5-TAIL`):

1. **Symmetry at zero and monotonicity:** `gaussianCDF_zero_eq_half : gaussianCDF 0 = 1 / 2`,
   `gaussianCDF_nonneg`, and `gaussianCDF_mono`.
2. **Tight rational bounds for `φ(0) = 1 / √(2π)`:**
   `phi0RatLo < gaussianPDFReal 0 1 0 < phi0RatHi` (`10⁻¹²` width).
3. **Alternating Gaussian integral enclosures:**
   For every `m : ℕ` and `a : ℚ`, the executable rational functions
   `gaussianCDFRatLower m a` and `gaussianCDFRatUpper m a` satisfy
   `(gaussianCDFRatLower m a : ℝ) ≤ gaussianCDF a ≤ (gaussianCDFRatUpper m a : ℝ)`
   with no domain restriction on `a`.
4. **Mills tail bound and `C29` (`CERT-CONST-PHI-NEG5-TAIL`):**
   `gaussianCDF (-x) ≤ gaussianPDFReal 0 1 x / x` for every `0 < x`, yielding
   `gaussianCDF (-5) < 3 / 10000000` (`j:finite:direct-gaussian-support-criterion`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

/-! ## 1. Value at zero, monotonicity, and `10⁻¹²` rational enclosure of `φ(0)` -/

/-- `gaussianCDF` is non-negative everywhere. -/
theorem gaussianCDF_nonneg (x : ℝ) : 0 ≤ gaussianCDF x :=
  measureReal_nonneg

/-- `gaussianCDF` is monotone on `ℝ`. -/
theorem gaussianCDF_mono : Monotone gaussianCDF :=
  fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)

/-- Exact midpoint value `Φ(0) = 1 / 2` from Gaussian reflection symmetry. -/
theorem gaussianCDF_zero_eq_half : gaussianCDF 0 = 1 / 2 := by
  have h := gaussianCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- Lower `10⁻¹²` rational bound for `φ(0) = 1 / √(2π)`. -/
def phi0RatLo : ℚ := 398942280401 / 1000000000000

/-- Upper `10⁻¹²` rational bound for `φ(0) = 1 / √(2π)`. -/
def phi0RatHi : ℚ := 398942280402 / 1000000000000

/-- Strict lower bound `(phi0RatLo : ℝ) < gaussianPDFReal 0 1 0`. -/
theorem phi0RatLo_lt : (phi0RatLo : ℝ) < gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ (phi0RatLo : ℝ) * Real.sqrt (2 * Real.pi) := by
    unfold phi0RatLo; positivity
  have hnum : (phi0RatLo : ℝ) ^ 2 * (2 * 3.14159265358979323847) < 1 := by
    norm_num [phi0RatLo]
  have hprod : ((phi0RatLo : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 < 1 := by
    calc
      ((phi0RatLo : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 =
          (phi0RatLo : ℝ) ^ 2 * (2 * Real.pi) := by rw [mul_pow, hsq]
      _ < (phi0RatLo : ℝ) ^ 2 * (2 * 3.14159265358979323847) := by
          have hlo_pos : 0 < (phi0RatLo : ℝ) ^ 2 := by norm_num [phi0RatLo]
          nlinarith [Real.pi_lt_d20]
      _ < 1 := hnum
  nlinarith

/-- Strict upper bound `gaussianPDFReal 0 1 0 < (phi0RatHi : ℝ)`. -/
theorem lt_phi0RatHi : gaussianPDFReal 0 1 0 < (phi0RatHi : ℝ) := by
  rw [gaussianPDFReal_zero_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ (phi0RatHi : ℝ) * Real.sqrt (2 * Real.pi) := by
    unfold phi0RatHi; positivity
  have hnum : (1 : ℝ) < (phi0RatHi : ℝ) ^ 2 * (2 * 3.14159265358979323846) := by
    norm_num [phi0RatHi]
  have hprod : (1 : ℝ) < ((phi0RatHi : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    calc
      (1 : ℝ) < (phi0RatHi : ℝ) ^ 2 * (2 * 3.14159265358979323846) := hnum
      _ < (phi0RatHi : ℝ) ^ 2 * (2 * Real.pi) := by
          have hhi_pos : 0 < (phi0RatHi : ℝ) ^ 2 := by norm_num [phi0RatHi]
          nlinarith [Real.pi_gt_d20]
      _ = ((phi0RatHi : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by rw [mul_pow, hsq]
  nlinarith

/-! ## 2. Alternating Taylor polynomials for `exp (-u)` and `∫₀ᶻ exp (-s²/2) ds` -/

/-- Degree-`(N - 1)` alternating Taylor polynomial `∑_{k < N} (-1)^k u^k / k!` for `exp (-u)`. -/
def expNegAltSum (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ k / (Nat.factorial k : ℝ)

private theorem expNegAltSum_succ_zero (N : ℕ) : expNegAltSum (N + 1) 0 = 1 := by
  unfold expNegAltSum
  rw [Finset.sum_range_succ']
  simp

private theorem hasDerivAt_expNegAltSum_succ :
    ∀ N : ℕ, ∀ u : ℝ, HasDerivAt (expNegAltSum (N + 1)) (-expNegAltSum N u) u
  | 0, u => by
    have hfn : expNegAltSum 1 = fun _ : ℝ => (1 : ℝ) := by
      funext s
      simp [expNegAltSum]
    rw [hfn]
    simpa [expNegAltSum] using (hasDerivAt_const u (1 : ℝ))
  | N + 1, u => by
    have hfn :
        expNegAltSum (N + 2) = fun s : ℝ =>
          expNegAltSum (N + 1) s +
            (-1 : ℝ) ^ (N + 1) * s ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
      funext s
      simp [expNegAltSum, Finset.sum_range_succ]
    rw [hfn]
    have hp : HasDerivAt (fun s : ℝ => s ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * u ^ N) u := by
      simpa using hasDerivAt_pow (N + 1) u
    have hterm :
        HasDerivAt
          (fun s : ℝ => (-1 : ℝ) ^ (N + 1) * s ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
          (-((-1 : ℝ) ^ N * u ^ N / (Nat.factorial N : ℝ))) u := by
      refine ((hp.const_mul ((-1 : ℝ) ^ (N + 1))).div_const
        (Nat.factorial (N + 1) : ℝ)).congr_deriv ?_
      have hjf : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hj1 : (N + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℝ)]
      field_simp [hjf, hj1]
    refine ((hasDerivAt_expNegAltSum_succ N u).add hterm).congr_deriv ?_
    simp [expNegAltSum, Finset.sum_range_succ]
    ring

private theorem hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
  convert ((hasDerivAt_id s).neg).exp using 1
  · rfl
  · dsimp only [Pi.neg_apply, id_eq]
    ring

private theorem expNegAltSum_even_odd_bounds :
    ∀ N : ℕ,
      (Even N → ∀ u : ℝ, 0 ≤ u → expNegAltSum N u ≤ Real.exp (-u)) ∧
      (Odd N → ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ expNegAltSum N u)
  | 0 =>
    ⟨fun _ u _ => by simp [expNegAltSum, (Real.exp_pos (-u)).le],
     fun h => absurd h (by decide)⟩
  | N + 1 => by
    obtain ⟨heven, hodd⟩ := expNegAltSum_even_odd_bounds N
    constructor
    · intro hN1 u hu
      have hN : Odd N := by
        rcases hN1 with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        omega
      let g : ℝ → ℝ := fun s => Real.exp (-s) - expNegAltSum (N + 1) s
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (expNegAltSum N s - Real.exp (-s)) s := fun s =>
        ((hasDerivAt_exp_neg s).sub (hasDerivAt_expNegAltSum_succ N s)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Differentiable.continuous fun s => (hg_deriv s).differentiableAt).continuousOn
        · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hg_deriv s).deriv]
          linarith [hodd hN s hs.le]
      have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
      have hg0 : g 0 = 0 := by simp [g, expNegAltSum_succ_zero]
      linarith
    · intro hN1 u hu
      have hN : Even N := by
        rcases hN1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        omega
      let g : ℝ → ℝ := fun s => expNegAltSum (N + 1) s - Real.exp (-s)
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp (-s) - expNegAltSum N s) s := fun s =>
        ((hasDerivAt_expNegAltSum_succ N s).sub (hasDerivAt_exp_neg s)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Differentiable.continuous fun s => (hg_deriv s).differentiableAt).continuousOn
        · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hg_deriv s).deriv]
          linarith [heven hN s hs.le]
      have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
      have hg0 : g 0 = 0 := by simp [g, expNegAltSum_succ_zero]
      linarith

/-- Even alternating Taylor partial sums bound `Real.exp (-u)` from below for all `u ≥ 0`. -/
theorem expNegAltSum_two_mul_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expNegAltSum (2 * m) u ≤ Real.exp (-u) :=
  (expNegAltSum_even_odd_bounds (2 * m)).1 ⟨m, by ring⟩ u hu

/-- Odd alternating Taylor partial sums bound `Real.exp (-u)` from above for all `u ≥ 0`. -/
theorem le_expNegAltSum_two_mul_add_one (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ expNegAltSum (2 * m + 1) u :=
  (expNegAltSum_even_odd_bounds (2 * m + 1)).2 ⟨m, rfl⟩ u hu

/-- Term-by-term integral `∑_{k < N} (-1)^k z^(2k+1) / (2^k k! (2k+1))` of `expNegAltSum N (s²/2)`. -/
def gaussHalfIntPoly (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))

/-- Executable rational counterpart of `gaussHalfIntPoly`. -/
def gaussHalfIntRat (N : ℕ) (z : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℚ) ^ k * z ^ (2 * k + 1) / ((2 : ℚ) ^ k * (Nat.factorial k : ℚ) * (2 * k + 1 : ℚ))

theorem gaussHalfIntRat_coe (N : ℕ) (z : ℚ) :
    (gaussHalfIntRat N z : ℝ) = gaussHalfIntPoly N (z : ℝ) := by
  unfold gaussHalfIntRat gaussHalfIntPoly
  push_cast
  rfl

private theorem gaussHalfIntPoly_zero (N : ℕ) : gaussHalfIntPoly N 0 = 0 := by
  unfold gaussHalfIntPoly
  apply Finset.sum_eq_zero
  intro k _
  simp [zero_pow (Nat.succ_ne_zero (2 * k))]

private theorem hasDerivAt_gaussHalfIntPoly :
    ∀ N : ℕ, ∀ s : ℝ, HasDerivAt (gaussHalfIntPoly N) (expNegAltSum N (s ^ 2 / 2)) s
  | 0, s => by
    have hfn : gaussHalfIntPoly 0 = fun _ : ℝ => (0 : ℝ) := by
      funext t
      simp [gaussHalfIntPoly]
    rw [hfn]
    simpa [expNegAltSum] using (hasDerivAt_const s (0 : ℝ))
  | N + 1, s => by
    have hfn :
        gaussHalfIntPoly (N + 1) = fun t : ℝ =>
          gaussHalfIntPoly N t +
            (-1 : ℝ) ^ N * t ^ (2 * N + 1) /
              ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) * (2 * N + 1 : ℝ)) := by
      funext t
      simp [gaussHalfIntPoly, Finset.sum_range_succ]
    rw [hfn]
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * s ^ (2 * N)) s := by
      simpa using hasDerivAt_pow (2 * N + 1) s
    have hterm :
        HasDerivAt
          (fun t : ℝ =>
            (-1 : ℝ) ^ N * t ^ (2 * N + 1) /
              ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) * (2 * N + 1 : ℝ)))
          ((-1 : ℝ) ^ N * (s ^ 2 / 2) ^ N / (Nat.factorial N : ℝ)) s := by
      refine ((hp.const_mul ((-1 : ℝ) ^ N)).div_const
        ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) * (2 * N + 1 : ℝ))).congr_deriv ?_
      have hk2 : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hkf : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have h2k : (2 : ℝ) ^ N ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_pow, ← pow_mul]
      field_simp [hk2, hkf, h2k]
    refine ((hasDerivAt_gaussHalfIntPoly N s).add hterm).congr_deriv ?_
    simp [expNegAltSum, Finset.sum_range_succ]

/-- Lower bound `gaussHalfIntPoly (2*m) z ≤ ∫₀ᶻ exp(-s²/2) ds` for `0 ≤ z`. -/
theorem gaussHalfIntPoly_two_mul_le_integral (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    gaussHalfIntPoly (2 * m) z ≤ ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2 / 2)) := by
  have hint_poly : IntervalIntegrable (fun s : ℝ => expNegAltSum (2 * m) (s ^ 2 / 2)) volume 0 z := by
    unfold expNegAltSum
    exact Continuous.intervalIntegrable (by fun_prop) 0 z
  have hint_exp : IntervalIntegrable (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) volume 0 z :=
    Continuous.intervalIntegrable (by fun_prop) 0 z
  have hftc :
      (∫ s in (0 : ℝ)..z, expNegAltSum (2 * m) (s ^ 2 / 2)) = gaussHalfIntPoly (2 * m) z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_gaussHalfIntPoly (2 * m) s) hint_poly, gaussHalfIntPoly_zero, sub_zero]
  rw [← hftc]
  exact intervalIntegral.integral_mono_on hz hint_poly hint_exp fun s _ =>
    expNegAltSum_two_mul_le m (by positivity)

/-- Upper bound `∫₀ᶻ exp(-s²/2) ds ≤ gaussHalfIntPoly (2*m+1) z` for `0 ≤ z`. -/
theorem integral_le_gaussHalfIntPoly_two_mul_add_one (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2 / 2))) ≤ gaussHalfIntPoly (2 * m + 1) z := by
  have hint_poly : IntervalIntegrable (fun s : ℝ => expNegAltSum (2 * m + 1) (s ^ 2 / 2)) volume 0 z := by
    unfold expNegAltSum
    exact Continuous.intervalIntegrable (by fun_prop) 0 z
  have hint_exp : IntervalIntegrable (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) volume 0 z :=
    Continuous.intervalIntegrable (by fun_prop) 0 z
  have hftc :
      (∫ s in (0 : ℝ)..z, expNegAltSum (2 * m + 1) (s ^ 2 / 2)) =
        gaussHalfIntPoly (2 * m + 1) z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_gaussHalfIntPoly (2 * m + 1) s) hint_poly,
      gaussHalfIntPoly_zero, sub_zero]
  rw [← hftc]
  exact intervalIntegral.integral_mono_on hz hint_exp hint_poly fun s _ =>
    le_expNegAltSum_two_mul_add_one m (by positivity)

private theorem gaussianCDF_nonneg_eq_half_add {z : ℝ} :
    gaussianCDF z =
      1 / 2 + gaussianPDFReal 0 1 0 * ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2 / 2)) := by
  have hsub := gaussianCDF_sub_eq_integral 0 z
  rw [gaussianCDF_zero_eq_half] at hsub
  have hpdf : (fun s : ℝ => gaussianPDFReal 0 1 s) =
      fun s : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(s ^ 2 / 2)) := by
    funext s
    simpa [neg_div] using gaussianPDFReal_std_eq s
  rw [hpdf, intervalIntegral.integral_const_mul] at hsub
  linarith

/-- Executable rational lower enclosure of `gaussianCDF a` valid for every `m : ℕ` and `a : ℚ`. -/
def gaussianCDFRatLower (m : ℕ) (a : ℚ) : ℚ :=
  if 0 ≤ a then
    1 / 2 + phi0RatLo * max 0 (gaussHalfIntRat (2 * m) a)
  else
    1 / 2 - phi0RatHi * gaussHalfIntRat (2 * m + 1) (-a)

/-- Executable rational upper enclosure of `gaussianCDF a` valid for every `m : ℕ` and `a : ℚ`. -/
def gaussianCDFRatUpper (m : ℕ) (a : ℚ) : ℚ :=
  if 0 ≤ a then
    1 / 2 + phi0RatHi * gaussHalfIntRat (2 * m + 1) a
  else
    1 / 2 - phi0RatLo * max 0 (gaussHalfIntRat (2 * m) (-a))

/-- Soundness of `gaussianCDFRatLower`: `(gaussianCDFRatLower m a : ℝ) ≤ gaussianCDF a`
for every `m : ℕ` and every rational threshold `a : ℚ`. -/
theorem gaussianCDFRatLower_le (m : ℕ) (a : ℚ) :
    (gaussianCDFRatLower m a : ℝ) ≤ gaussianCDF (a : ℝ) := by
  unfold gaussianCDFRatLower
  split_ifs with ha
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(a : ℝ), Real.exp (-(s ^ 2 / 2)) :=
      intervalIntegral.integral_nonneg haR fun s _ => (Real.exp_pos _).le
    let c : ℚ := max 0 (gaussHalfIntRat (2 * m) a)
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast (le_max_left 0 (gaussHalfIntRat (2 * m) a))
    have hc_le : (c : ℝ) ≤ ∫ s in (0 : ℝ)..(a : ℝ), Real.exp (-(s ^ 2 / 2)) := by
      dsimp [c]
      rcases le_total 0 (gaussHalfIntRat (2 * m) a) with hq | hq
      · rw [max_eq_right hq, gaussHalfIntRat_coe]
        exact gaussHalfIntPoly_two_mul_le_integral m haR
      · rw [max_eq_left hq]
        simpa using hint_nonneg
    change ((1 / 2 + phi0RatLo * c : ℚ) : ℝ) ≤ gaussianCDF (a : ℝ)
    rw [gaussianCDF_nonneg_eq_half_add]
    have hmul :
        (phi0RatLo : ℝ) * (c : ℝ) ≤
          gaussianPDFReal 0 1 0 * ∫ s in (0 : ℝ)..(a : ℝ), Real.exp (-(s ^ 2 / 2)) :=
      mul_le_mul phi0RatLo_lt.le hc_le hc_nn (gaussianPDFReal_nonneg 0 1 0)
    push_cast
    linarith
  · have hna : 0 ≤ -a := by linarith [lt_of_not_ge ha]
    have hnaR : (0 : ℝ) ≤ ((-a : ℚ) : ℝ) := by exact_mod_cast hna
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..((-a : ℚ) : ℝ), Real.exp (-(s ^ 2 / 2)) :=
      intervalIntegral.integral_nonneg hnaR fun s _ => (Real.exp_pos _).le
    have hub :
        (∫ s in (0 : ℝ)..((-a : ℚ) : ℝ), Real.exp (-(s ^ 2 / 2))) ≤
          (gaussHalfIntRat (2 * m + 1) (-a) : ℝ) := by
      rw [gaussHalfIntRat_coe]
      exact integral_le_gaussHalfIntPoly_two_mul_add_one m hnaR
    have hneg_eq : gaussianCDF (a : ℝ) = 1 - gaussianCDF ((-a : ℚ) : ℝ) := by
      have hn := gaussianCDF_neg ((-a : ℚ) : ℝ)
      push_cast at hn ⊢
      simpa using hn
    rw [hneg_eq, gaussianCDF_nonneg_eq_half_add]
    have hhi_nn : 0 ≤ (phi0RatHi : ℝ) := by norm_num [phi0RatHi]
    have hmul :
        gaussianPDFReal 0 1 0 * ∫ s in (0 : ℝ)..((-a : ℚ) : ℝ), Real.exp (-(s ^ 2 / 2)) ≤
          (phi0RatHi : ℝ) * (gaussHalfIntRat (2 * m + 1) (-a) : ℝ) :=
      mul_le_mul lt_phi0RatHi.le hub hint_nonneg hhi_nn
    push_cast at hmul ⊢
    linarith

/-- Soundness of `gaussianCDFRatUpper`: `gaussianCDF a ≤ (gaussianCDFRatUpper m a : ℝ)`
for every `m : ℕ` and every rational threshold `a : ℚ`. -/
theorem le_gaussianCDFRatUpper (m : ℕ) (a : ℚ) :
    gaussianCDF (a : ℝ) ≤ (gaussianCDFRatUpper m a : ℝ) := by
  have hneg := gaussianCDFRatLower_le m (-a)
  have hcdf : gaussianCDF ((-a : ℚ) : ℝ) = 1 - gaussianCDF (a : ℝ) := by
    push_cast
    exact gaussianCDF_neg (a : ℝ)
  rw [hcdf] at hneg
  unfold gaussianCDFRatUpper
  unfold gaussianCDFRatLower at hneg
  split_ifs with ha
  · by_cases ha0 : a = 0
    · subst ha0
      simp [gaussHalfIntRat, gaussianCDF_zero_eq_half]
    · have hna : ¬(0 ≤ -a) := by linarith [lt_of_le_of_ne ha (Ne.symm ha0)]
      simp only [hna, ite_false, neg_neg] at hneg
      push_cast at hneg ⊢
      linarith
  · have hna : 0 ≤ -a := by linarith [lt_of_not_ge ha]
    simp only [hna, ite_true] at hneg
    push_cast at hneg ⊢
    linarith

/-! ## 3. Mills tail inequality and `C29` (`CERT-CONST-PHI-NEG5-TAIL`) -/

private theorem tendsto_gaussianCDF_atTop :
    Tendsto gaussianCDF atTop (𝓝 1) := by
  have heq : gaussianCDF = cdf (gaussianReal 0 1) := by
    funext x
    exact (cdf_eq_real (gaussianReal 0 1) x).symm
  rw [heq]
  exact tendsto_cdf_atTop (gaussianReal 0 1)

/-- Classical Mills upper bound on the upper Gaussian tail:
`1 - gaussianCDF x ≤ gaussianPDFReal 0 1 x / x` for every `0 < x`. -/
theorem one_sub_gaussianCDF_le_mills {x : ℝ} (hx : 0 < x) :
    1 - gaussianCDF x ≤ gaussianPDFReal 0 1 x / x := by
  have hstep : ∀ T : ℝ, x ≤ T → gaussianCDF T - gaussianCDF x ≤ gaussianPDFReal 0 1 x / x := by
    intro T hxT
    rw [gaussianCDF_sub_eq_integral x T]
    have hint1 : IntervalIntegrable (gaussianPDFReal 0 1) volume x T :=
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s : ℝ => (s / x) * gaussianPDFReal 0 1 s) volume x T := by
      unfold gaussianPDFReal
      exact Continuous.intervalIntegrable (by fun_prop) x T
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ => -(gaussianPDFReal 0 1 t / x))
          ((s / x) * gaussianPDFReal 0 1 s) s := fun s =>
      (((hasDerivAt_gaussianPDFReal_std s).div_const x).neg).congr_deriv
        (by unfold gaussianDensityD1; ring)
    have hmono :
        (∫ s in x..T, gaussianPDFReal 0 1 s) ≤
          ∫ s in x..T, (s / x) * gaussianPDFReal 0 1 s := by
      refine intervalIntegral.integral_mono_on hxT hint1 hint2 fun s hs => ?_
      have hsx : 1 ≤ s / x := (one_le_div hx).mpr hs.1
      nlinarith [gaussianPDFReal_nonneg 0 1 s]
    have hftc :
        (∫ s in x..T, (s / x) * gaussianPDFReal 0 1 s) =
          gaussianPDFReal 0 1 x / x - gaussianPDFReal 0 1 T / x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint2]
      ring
    have hT_nn : 0 ≤ gaussianPDFReal 0 1 T / x :=
      div_nonneg (gaussianPDFReal_nonneg 0 1 T) hx.le
    linarith
  have hlim : Tendsto (fun T : ℝ => gaussianCDF T - gaussianCDF x) atTop (𝓝 (1 - gaussianCDF x)) :=
    tendsto_gaussianCDF_atTop.sub_const (gaussianCDF x)
  exact le_of_tendsto hlim (eventually_ge_atTop x |>.mono hstep)

/-- Classical Mills upper bound on the lower Gaussian tail:
`gaussianCDF (-x) ≤ gaussianPDFReal 0 1 x / x` for every `0 < x`. -/
theorem gaussianCDF_neg_le_mills {x : ℝ} (hx : 0 < x) :
    gaussianCDF (-x) ≤ gaussianPDFReal 0 1 x / x := by
  rw [gaussianCDF_neg]
  exact one_sub_gaussianCDF_le_mills hx

/-- Strict inequality `gaussianCDF (-5) < 3 / 10000000` (`C29`, `CERT-CONST-PHI-NEG5-TAIL`). -/
theorem certConstPhiNeg5Tail_upper_strict :
    gaussianCDF (-5) < (3 / 10000000 : ℝ) := by
  have hm := gaussianCDF_neg_le_mills (by norm_num : (0 : ℝ) < 5)
  have hpdf : gaussianPDFReal 0 1 5 = gaussianPDFReal 0 1 0 * Real.exp (-(25 / 2 : ℝ)) := by
    simpa [neg_div] using (gaussianPDFReal_std_eq 5).trans (by norm_num)
  have hexp_split : Real.exp (25 / 2 : ℝ) = Real.exp (5 / 4 : ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hs : (349 / 100 : ℝ) ≤ Real.exp (5 / 4 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) 8)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp_lb : (349 / 100 : ℝ) ^ 10 ≤ Real.exp (25 / 2 : ℝ) := by
    rw [hexp_split]
    exact pow_le_pow_left₀ (by norm_num) hs 10
  have hinv : Real.exp (-(25 / 2 : ℝ)) ≤ 1 / (349 / 100 : ℝ) ^ 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hexp_lb
  have h0 : gaussianPDFReal 0 1 0 < (39895 / 100000 : ℝ) :=
    lt_phi0RatHi.trans (by norm_num [phi0RatHi])
  have hphi5 :
      gaussianPDFReal 0 1 5 / 5 < (39895 / 500000 : ℝ) * (1 / (349 / 100 : ℝ) ^ 10) := by
    rw [hpdf]
    have hexp_nn : 0 < Real.exp (-(25 / 2 : ℝ)) := Real.exp_pos _
    have h1 : gaussianPDFReal 0 1 0 * Real.exp (-(25 / 2 : ℝ)) <
        (39895 / 100000 : ℝ) * Real.exp (-(25 / 2 : ℝ)) :=
      mul_lt_mul_of_pos_right h0 hexp_nn
    have h2 : (39895 / 100000 : ℝ) * Real.exp (-(25 / 2 : ℝ)) ≤
        (39895 / 100000 : ℝ) * (1 / (349 / 100 : ℝ) ^ 10) :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    linarith
  have hnum : (39895 / 500000 : ℝ) * (1 / (349 / 100 : ℝ) ^ 10) < 3 / 10000000 := by
    norm_num
  linarith

/-- `CERT-CONST-PHI-NEG5-TAIL` (`C29`, anchor `j:finite:direct-gaussian-support-criterion`):
`0 ≤ gaussianCDF (-5) ≤ 3 / 10000000`. -/
theorem certConstPhiNeg5Tail :
    0 ≤ gaussianCDF (-5) ∧ gaussianCDF (-5) ≤ (3 / 10000000 : ℝ) :=
  ⟨gaussianCDF_nonneg (-5), certConstPhiNeg5Tail_upper_strict.le⟩

/-- Right-ray Gaussian tail inequality `1 - gaussianCDF 1 < 2 / 5` used in the `n = 1`
one-summand exterior bound (`j:finite:n123`, line 2249). -/
theorem one_sub_gaussianCDF_one_lt_two_fifths :
    1 - gaussianCDF 1 < (2 / 5 : ℝ) := by
  have hlo := gaussianCDFRatLower_le 2 1
  have hnum : (3 / 5 : ℝ) < (gaussianCDFRatLower 2 1 : ℝ) := by
    unfold gaussianCDFRatLower phi0RatLo gaussHalfIntRat
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  norm_num at hlo
  linarith

/-- Right-ray Gaussian tail inequality `1 - gaussianCDF (1 / √2) < 2 / 7`
(`1 - gaussianCDF (7 / 10) < 2 / 7` and `7 / 10 < 1 / √2`, `j:finite:n123`, line 2297). -/
theorem one_sub_gaussianCDF_inv_sqrt_two_lt_two_sevenths :
    1 - gaussianCDF (1 / Real.sqrt 2) < (2 / 7 : ℝ) := by
  have h710 : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith
  have hmono : gaussianCDF (7 / 10 : ℝ) ≤ gaussianCDF (1 / Real.sqrt 2) :=
    gaussianCDF_mono h710
  have hlo := gaussianCDFRatLower_le 2 (7 / 10)
  have hnum : (5 / 7 : ℝ) < (gaussianCDFRatLower 2 (7 / 10) : ℝ) := by
    unfold gaussianCDFRatLower phi0RatLo gaussHalfIntRat
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  push_cast at hlo
  linarith

/-- Right-ray Gaussian tail inequality `1 - gaussianCDF (3 / (2 * √3)) < 59 / 250`
(`j:finite:n123`, line 2314). -/
theorem one_sub_gaussianCDF_three_div_two_sqrt_three_lt :
    1 - gaussianCDF (3 / (2 * Real.sqrt 3)) < (59 / 250 : ℝ) := by
  have h86 : (43 / 50 : ℝ) ≤ 3 / (2 * Real.sqrt 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith
  have hmono : gaussianCDF (43 / 50 : ℝ) ≤ gaussianCDF (3 / (2 * Real.sqrt 3)) :=
    gaussianCDF_mono h86
  have hlo := gaussianCDFRatLower_le 2 (43 / 50)
  have hnum : (191 / 250 : ℝ) < (gaussianCDFRatLower 2 (43 / 50) : ℝ) := by
    unfold gaussianCDFRatLower phi0RatLo gaussHalfIntRat
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  push_cast at hlo
  linarith

end BerryEsseen
