module

public import BerryEsseen.Certificates.Bernstein
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Concrete univariate Bernstein pilot certificates

This file formalizes four registered univariate algebraic certificates from the
manuscript's analytic-interface suite (`certificates/analytic_interfaces`),
using the verified Bernstein mechanism in `BerryEsseen/Certificates/Bernstein.lean`:

1. `CERT-ATLAS-A5-RHOB-111` (anchor `j:local:mom:rho-lower`, strict):
   for every real `p ∈ [37/100, 47/100]`,
   `(111/100)^2 * p * (1 - p) - (1 - 2 * p * (1 - p))^2 > 0`,
   with quantitative lower margin `226007 / 100000000` obtained via the exact
   affine substitution `p = 37/100 + t/10`.

2. `CERT-ATLAS-A5-K-BRACE1` (anchor `j:local:mom:K-error`, non-strict):
   for every real `v ∈ [2/3, 1]`,
   `(3/2) * v^3 - v^2 ≥ 0`,
   via the exact affine substitution `v = 2/3 + t/3`. At the left endpoint
   `v = 2/3`, the polynomial vanishes (`b_0 = 0`), confirming that the mechanism
   preserves non-strictness when a boundary Bernstein coefficient is zero.

3. `CERT-ATLAS-A5-K-BRACE2` (anchor `j:local:mom:K-error`, strict):
   for every real `v ∈ [2/3, 1]`,
   `-3 * v^3 + v^2 + 3 * v ≥ 1 > 0`,
   via `v = 2/3 + t/3` with exact coefficients `![14/9, 43/27, 13/9, 1]`.

4. `CERT-ATLAS-A5-K-DV` (anchor `j:local:mom:K-error`, strict):
   for every real `v ∈ [2/3, 1]`,
   `9 * v^2 - 6 * v + 3 ≥ 3 > 0`,
   via `v = 2/3 + t/3` with exact coefficients `![3, 4, 6]`.

These four results discharge only their stated univariate polynomial obligations;
they do not certify any other entry of the 73-certificate interface suite.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-! ## Certificate `CERT-ATLAS-A5-RHOB-111` (`j:local:mom:rho-lower`) -/

/-- Target polynomial for `CERT-ATLAS-A5-RHOB-111`:
`(111/100)^2 * p * (1 - p) - (1 - 2 * p * (1 - p))^2`. -/
def certAtlasA5RhoB111Poly (p : ℝ) : ℝ :=
  (111 / 100 : ℝ) ^ 2 * p * (1 - p) - (1 - 2 * p * (1 - p)) ^ 2

/-- Exact degree-4 rational Bernstein coefficients of `certAtlasA5RhoB111Poly`
on `[37/100, 47/100]` under `p = 37/100 + t/10`. -/
def certAtlasA5RhoB111Coeffs : Fin 5 → ℚ :=
  ![226007 / 100000000,
    2414752 / 100000000,
    11991641 / 300000000,
    5025392 / 100000000,
    5511287 / 100000000]

/-- Exact polynomial-to-Bernstein identity under `p = 37/100 + t/10`. -/
theorem certAtlasA5RhoB111_bernstein_eq (t : ℝ) :
    certAtlasA5RhoB111Poly (37 / 100 + t / 10) =
      bernsteinExpansion 4 (fun i => (certAtlasA5RhoB111Coeffs i : ℝ)) t := by
  unfold certAtlasA5RhoB111Poly certAtlasA5RhoB111Coeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-ATLAS-A5-RHOB-111` is at least
`226007 / 100000000` (attained at `i = 0`). -/
theorem certAtlasA5RhoB111_coeffs_ge (i : Fin 5) :
    (226007 / 100000000 : ℚ) ≤ certAtlasA5RhoB111Coeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certAtlasA5RhoB111Coeffs]

/-- Quantitative lower margin for `CERT-ATLAS-A5-RHOB-111` across the entire
closed interval `[37/100, 47/100]`. -/
theorem certAtlasA5RhoB111_ge_margin {p : ℝ}
    (hp : p ∈ Set.Icc (37 / 100 : ℝ) (47 / 100 : ℝ)) :
    (226007 / 100000000 : ℝ) ≤
      (111 / 100 : ℝ) ^ 2 * p * (1 - p) - (1 - 2 * p * (1 - p)) ^ 2 := by
  have hp' : p ∈ Set.Icc ((37 / 100 : ℚ) : ℝ) ((47 / 100 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hp
  have hf : ∀ t : ℝ, certAtlasA5RhoB111Poly
      (((37 / 100 : ℚ) : ℝ) + (((47 / 100 : ℚ) : ℝ) - ((37 / 100 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 4 (fun i => (certAtlasA5RhoB111Coeffs i : ℝ)) t := by
    intro t
    have hsub : ((37 / 100 : ℚ) : ℝ) + (((47 / 100 : ℚ) : ℝ) - ((37 / 100 : ℚ) : ℝ)) * t =
        37 / 100 + t / 10 := by
      norm_num
      ring
    rw [hsub]
    exact certAtlasA5RhoB111_bernstein_eq t
  have h := bernstein_ge_on_Icc_rat (a := 37 / 100) (b := 47 / 100)
    (m := 226007 / 100000000) (by norm_num) hf certAtlasA5RhoB111_coeffs_ge hp'
  simpa only [certAtlasA5RhoB111Poly, Rat.cast_div, Rat.cast_ofNat] using h

/-- Formalized target `CERT-ATLAS-A5-RHOB-111` (`j:local:mom:rho-lower`):
strict positivity throughout the closed interval `[37/100, 47/100]`. -/
theorem certAtlasA5RhoB111_pos {p : ℝ}
    (hp : p ∈ Set.Icc (37 / 100 : ℝ) (47 / 100 : ℝ)) :
    0 < (111 / 100 : ℝ) ^ 2 * p * (1 - p) - (1 - 2 * p * (1 - p)) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (certAtlasA5RhoB111_ge_margin hp)

/-! ## Certificate `CERT-ATLAS-A5-K-BRACE1` (`j:local:mom:K-error`) -/

/-- Target polynomial for `CERT-ATLAS-A5-K-BRACE1`: `(3/2) * v^3 - v^2`. -/
def certAtlasA5KBrace1Poly (v : ℝ) : ℝ :=
  (3 / 2 : ℝ) * v ^ 3 - v ^ 2

/-- Exact degree-3 rational Bernstein coefficients of `certAtlasA5KBrace1Poly`
on `[2/3, 1]` under `v = 2/3 + t/3`. Note `b_0 = 0`. -/
def certAtlasA5KBrace1Coeffs : Fin 4 → ℚ :=
  ![0, 2 / 27, 2 / 9, 1 / 2]

/-- Exact polynomial-to-Bernstein identity under `v = 2/3 + t/3`. -/
theorem certAtlasA5KBrace1_bernstein_eq (t : ℝ) :
    certAtlasA5KBrace1Poly (2 / 3 + t / 3) =
      bernsteinExpansion 3 (fun i => (certAtlasA5KBrace1Coeffs i : ℝ)) t := by
  unfold certAtlasA5KBrace1Poly certAtlasA5KBrace1Coeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-ATLAS-A5-K-BRACE1` is nonnegative. -/
theorem certAtlasA5KBrace1_coeffs_nonneg (i : Fin 4) :
    (0 : ℚ) ≤ certAtlasA5KBrace1Coeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certAtlasA5KBrace1Coeffs]

/-- Formalized target `CERT-ATLAS-A5-K-BRACE1` (`j:local:mom:K-error`):
nonnegativity of `(3/2) * v^3 - v^2` throughout the closed interval `[2/3, 1]`. -/
theorem certAtlasA5KBrace1_nonneg {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    0 ≤ (3 / 2 : ℝ) * v ^ 3 - v ^ 2 := by
  have hv' : v ∈ Set.Icc ((2 / 3 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hv
  have hf : ∀ t : ℝ, certAtlasA5KBrace1Poly
      (((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 3 (fun i => (certAtlasA5KBrace1Coeffs i : ℝ)) t := by
    intro t
    have hsub : ((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t =
        2 / 3 + t / 3 := by
      norm_num
      ring
    rw [hsub]
    exact certAtlasA5KBrace1_bernstein_eq t
  simpa only [certAtlasA5KBrace1Poly] using
    bernstein_nonneg_on_Icc_rat (a := 2 / 3) (b := 1)
      (by norm_num) hf certAtlasA5KBrace1_coeffs_nonneg hv'

/-- Explicit endpoint equality for `CERT-ATLAS-A5-K-BRACE1` at `v = 2/3`. -/
theorem certAtlasA5KBrace1_eq_zero_at_two_thirds :
    (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ 3 - (2 / 3 : ℝ) ^ 2 = 0 := by
  norm_num

/-- Strict positivity of `(3/2) * v^3 - v^2` across the full closed interval
`[2/3, 1]` is false because equality holds at `v = 2/3`. -/
theorem not_forall_certAtlasA5KBrace1_pos :
    ¬ ∀ v ∈ Set.Icc (2 / 3 : ℝ) 1, 0 < (3 / 2 : ℝ) * v ^ 3 - v ^ 2 := by
  intro h
  have hmem : (2 / 3 : ℝ) ∈ Set.Icc (2 / 3 : ℝ) 1 := by norm_num
  have hpos := h (2 / 3 : ℝ) hmem
  rw [certAtlasA5KBrace1_eq_zero_at_two_thirds] at hpos
  exact lt_irrefl 0 hpos

/-! ## Certificate `CERT-ATLAS-A5-K-BRACE2` (`j:local:mom:K-error`) -/

/-- Target polynomial for `CERT-ATLAS-A5-K-BRACE2`: `-3 * v^3 + v^2 + 3 * v`. -/
def certAtlasA5KBrace2Poly (v : ℝ) : ℝ :=
  -3 * v ^ 3 + v ^ 2 + 3 * v

/-- Exact degree-3 rational Bernstein coefficients of `certAtlasA5KBrace2Poly`
on `[2/3, 1]` under `v = 2/3 + t/3`. -/
def certAtlasA5KBrace2Coeffs : Fin 4 → ℚ :=
  ![14 / 9, 43 / 27, 13 / 9, 1]

/-- Exact polynomial-to-Bernstein identity under `v = 2/3 + t/3`. -/
theorem certAtlasA5KBrace2_bernstein_eq (t : ℝ) :
    certAtlasA5KBrace2Poly (2 / 3 + t / 3) =
      bernsteinExpansion 3 (fun i => (certAtlasA5KBrace2Coeffs i : ℝ)) t := by
  unfold certAtlasA5KBrace2Poly certAtlasA5KBrace2Coeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-ATLAS-A5-K-BRACE2` is at least `1`
(attained at `i = 3`, corresponding to `v = 1`). -/
theorem certAtlasA5KBrace2_coeffs_ge (i : Fin 4) :
    (1 : ℚ) ≤ certAtlasA5KBrace2Coeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certAtlasA5KBrace2Coeffs]

/-- Quantitative lower margin `1` for `CERT-ATLAS-A5-K-BRACE2` across the entire
closed interval `[2/3, 1]`. -/
theorem certAtlasA5KBrace2_ge_one {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    1 ≤ -3 * v ^ 3 + v ^ 2 + 3 * v := by
  have hv' : v ∈ Set.Icc ((2 / 3 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hv
  have hf : ∀ t : ℝ, certAtlasA5KBrace2Poly
      (((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 3 (fun i => (certAtlasA5KBrace2Coeffs i : ℝ)) t := by
    intro t
    have hsub : ((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t =
        2 / 3 + t / 3 := by
      norm_num
      ring
    rw [hsub]
    exact certAtlasA5KBrace2_bernstein_eq t
  have h := bernstein_ge_on_Icc_rat (a := 2 / 3) (b := 1) (m := 1)
    (by norm_num) hf certAtlasA5KBrace2_coeffs_ge hv'
  simpa only [certAtlasA5KBrace2Poly, Rat.cast_one] using h

/-- Formalized target `CERT-ATLAS-A5-K-BRACE2` (`j:local:mom:K-error`):
strict positivity of `-3 * v^3 + v^2 + 3 * v` throughout `[2/3, 1]`. -/
theorem certAtlasA5KBrace2_pos {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    0 < -3 * v ^ 3 + v ^ 2 + 3 * v :=
  lt_of_lt_of_le zero_lt_one (certAtlasA5KBrace2_ge_one hv)

/-! ## Certificate `CERT-ATLAS-A5-K-DV` (`j:local:mom:K-error`) -/

/-- Target polynomial for `CERT-ATLAS-A5-K-DV`: `9 * v^2 - 6 * v + 3`. -/
def certAtlasA5KDvPoly (v : ℝ) : ℝ :=
  9 * v ^ 2 - 6 * v + 3

/-- Exact degree-2 rational Bernstein coefficients of `certAtlasA5KDvPoly`
on `[2/3, 1]` under `v = 2/3 + t/3`. -/
def certAtlasA5KDvCoeffs : Fin 3 → ℚ :=
  ![3, 4, 6]

/-- Exact polynomial-to-Bernstein identity under `v = 2/3 + t/3`. -/
theorem certAtlasA5KDv_bernstein_eq (t : ℝ) :
    certAtlasA5KDvPoly (2 / 3 + t / 3) =
      bernsteinExpansion 2 (fun i => (certAtlasA5KDvCoeffs i : ℝ)) t := by
  unfold certAtlasA5KDvPoly certAtlasA5KDvCoeffs bernsteinExpansion bernsteinBasis
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num [Nat.choose]
  ring

/-- Every Bernstein coefficient of `CERT-ATLAS-A5-K-DV` is at least `3`
(attained at `i = 0`, corresponding to `v = 2/3`). -/
theorem certAtlasA5KDv_coeffs_ge (i : Fin 3) :
    (3 : ℚ) ≤ certAtlasA5KDvCoeffs i := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  norm_num [certAtlasA5KDvCoeffs]

/-- Quantitative lower margin `3` for `CERT-ATLAS-A5-K-DV` across the entire
closed interval `[2/3, 1]`. -/
theorem certAtlasA5KDv_ge_three {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    3 ≤ 9 * v ^ 2 - 6 * v + 3 := by
  have hv' : v ∈ Set.Icc ((2 / 3 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hv
  have hf : ∀ t : ℝ, certAtlasA5KDvPoly
      (((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t) =
      bernsteinExpansion 2 (fun i => (certAtlasA5KDvCoeffs i : ℝ)) t := by
    intro t
    have hsub : ((2 / 3 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((2 / 3 : ℚ) : ℝ)) * t =
        2 / 3 + t / 3 := by
      norm_num
      ring
    rw [hsub]
    exact certAtlasA5KDv_bernstein_eq t
  have h := bernstein_ge_on_Icc_rat (a := 2 / 3) (b := 1) (m := 3)
    (by norm_num) hf certAtlasA5KDv_coeffs_ge hv'
  simpa only [certAtlasA5KDvPoly, Rat.cast_ofNat] using h

/-- Formalized target `CERT-ATLAS-A5-K-DV` (`j:local:mom:K-error`):
strict positivity of `9 * v^2 - 6 * v + 3` throughout `[2/3, 1]`. -/
theorem certAtlasA5KDv_pos {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    0 < 9 * v ^ 2 - 6 * v + 3 :=
  lt_of_lt_of_le (by norm_num) (certAtlasA5KDv_ge_three hv)

end BerryEsseen
