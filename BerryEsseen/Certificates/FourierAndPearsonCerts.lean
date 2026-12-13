module

public import BerryEsseen.Probability.Basic
public import BerryEsseen.Certificates.SignMassAndKExactCerts
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fundamental Fourier/Berry–Esseen Constants (`C6`–`C10`, `C39`, `C66`), Gaussian Derivative Norms (`j:fourier:constants`), and Pearson Polynomial Identities (`C17`, `C72`)

This module discharges nine active-route obligations from
`certificates/certificate_index.md`, together with all scalar and derivative-norm
assertions of Lemma `j:fourier:constants` (`sections/fourier.tex`, lines 8–26):

- `C6` (`CERT-CONST-PI`, anchors `j:cert:arithmetic`, `j:local:entry:remainder`):
  `333 / 106 < π < 355 / 113` (and `π < 22 / 7`).
- `C66` (`CERT-CONST-TWO-OVER-PI`, anchor `j:local:entry:remainder`):
  `636 / 1000 < 2 / π < 212 / 333` (and `2 / π < 16 / 25`).
- `C9` (`CERT-FOURIER-CONST-SQRT-PI`, anchor `j:fourier:constants`):
  `4431 / 2500 < √π < 9 / 5`.
- `C10` (`CERT-FOURIER-CONST-SQRT-PI-2`, anchors `j:fourier:constants`, `j:fourier:low`):
  `5 / 4 < √(π / 2) < 251 / 200`.
- `C7` (`CERT-CONST-PHI0`, anchors `j:local:support:panels`, `j:local:sign`, `dc:tail-normalization`):
  `39886 / 100000 < φ(0) < 2 / 5` (and `997 / 2500 < φ(0)`), where `φ = gaussianPDFReal 0 1`.
- `C39` (`CERT-CONST-KAPPA`, anchors `j:core:license`, `j:local:budget`):
  `997 / 15000 < φ(0) / 6 < 1 / 15`.
- `C8` (`CERT-CONST-CE`, anchors `j:main`, `j:local:sign`, `j:local:transfer`):
  `4097 / 10000 < esseenConstant < 40974 / 100000` (and `819 / 2000 < esseenConstant < 20487 / 50000`).
- **Lemma `j:fourier:constants` derivative norms:** exact first, second, and third
  derivatives of `φ = gaussianPDFReal 0 1`, `|φ''(x)| ≤ φ(0) < 2 / 5` (with equality at `0`),
  and `|φ'''(x)| ≤ 2 / π`.
- `C17` (`CERT-PAIRED-PEARSON-X5`) and `C72` (`CERT-PAIRED-PEARSON-X6`, anchors
  `j:fourier:pearson-envelope`, `j:local:fourier:pearson`, `j:local:paired-rectangle`):
  exact polynomial decompositions of `x^5` and `x^6` relative to `Q(x, g) = x^2 - g x - 1`.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped Real NNReal

namespace BerryEsseen

/-! ## `C6` and `C66`: Rational enclosures for `π` and `2 / π` -/

/-- `CERT-CONST-PI` (`C6`, lower bound): `333 / 106 < π`. -/
theorem certConstPi_lower : (333 / 106 : ℝ) < Real.pi := by
  have h : (333 / 106 : ℝ) < 3.141592 := by norm_num
  linarith [Real.pi_gt_d6]

/-- `CERT-CONST-PI` (`C6`, upper bound): `π < 355 / 113`. -/
theorem certConstPi_upper : Real.pi < (355 / 113 : ℝ) := by
  have h : (3.14159265358979323847 : ℝ) < 355 / 113 := by norm_num
  linarith [Real.pi_lt_d20]

/-- `CERT-CONST-PI` (`C6`, anchors `j:cert:arithmetic`, `j:local:entry:remainder`):
two-sided strict rational enclosure of `π`. -/
theorem certConstPi :
    (333 / 106 : ℝ) < Real.pi ∧ Real.pi < (355 / 113 : ℝ) :=
  ⟨certConstPi_lower, certConstPi_upper⟩

/-- Archimedes upper bound `π < 22 / 7` in Lemma `j:fourier:constants`. -/
theorem pi_lt_twenty_two_div_seven : Real.pi < (22 / 7 : ℝ) := by
  have h : (355 / 113 : ℝ) < 22 / 7 := by norm_num
  linarith [certConstPi_upper]

/-- `CERT-CONST-TWO-OVER-PI` (`C66`, lower bound): `636 / 1000 < 2 / π`. -/
theorem certConstTwoOverPi_lower : (636 / 1000 : ℝ) < 2 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  have h : (636 / 1000 : ℝ) * (355 / 113) < 2 := by norm_num
  nlinarith [certConstPi_upper]

/-- `CERT-CONST-TWO-OVER-PI` (`C66`, upper bound): `2 / π < 212 / 333`. -/
theorem certConstTwoOverPi_upper : 2 / Real.pi < (212 / 333 : ℝ) := by
  rw [div_lt_iff₀ Real.pi_pos]
  have h : (2 : ℝ) = (212 / 333 : ℝ) * (333 / 106) := by norm_num
  nlinarith [certConstPi_lower]

/-- `CERT-CONST-TWO-OVER-PI` (`C66`, anchor `j:local:entry:remainder`):
two-sided strict rational enclosure of `2 / π`. -/
theorem certConstTwoOverPi :
    (636 / 1000 : ℝ) < 2 / Real.pi ∧ 2 / Real.pi < (212 / 333 : ℝ) :=
  ⟨certConstTwoOverPi_lower, certConstTwoOverPi_upper⟩

/-- Coarser rational upper bound `2 / π < 16 / 25` cited at `j:local:entry:remainder`
(`sections/acquisition.tex`, line 536). -/
theorem two_div_pi_lt_sixteen_div_twenty_five : 2 / Real.pi < (16 / 25 : ℝ) := by
  have h : (212 / 333 : ℝ) < 16 / 25 := by norm_num
  linarith [certConstTwoOverPi_upper]

/-! ## `C9` and `C10`: Rational enclosures for `√π` and `√(π / 2)` -/

/-- `CERT-FOURIER-CONST-SQRT-PI` (`C9`, lower bound): `4431 / 2500 < √π`. -/
theorem certFourierConstSqrtPi_lower : (4431 / 2500 : ℝ) < Real.sqrt Real.pi := by
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hnn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h : ((4431 / 2500 : ℝ)) ^ 2 < 333 / 106 := by norm_num
  nlinarith [certConstPi_lower]

/-- `CERT-FOURIER-CONST-SQRT-PI` (`C9`, upper bound): `√π < 9 / 5`. -/
theorem certFourierConstSqrtPi_upper : Real.sqrt Real.pi < (9 / 5 : ℝ) := by
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hnn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h : (355 / 113 : ℝ) < (9 / 5) ^ 2 := by norm_num
  nlinarith [certConstPi_upper]

/-- `CERT-FOURIER-CONST-SQRT-PI` (`C9`, anchor `j:fourier:constants`):
two-sided strict rational enclosure of `√π`. -/
theorem certFourierConstSqrtPi :
    (4431 / 2500 : ℝ) < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < (9 / 5 : ℝ) :=
  ⟨certFourierConstSqrtPi_lower, certFourierConstSqrtPi_upper⟩

/-- `CERT-FOURIER-CONST-SQRT-PI-2` (`C10`, lower bound): `5 / 4 < √(π / 2)`. -/
theorem certFourierConstSqrtPi2_lower : (5 / 4 : ℝ) < Real.sqrt (Real.pi / 2) := by
  have hsq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 :=
    Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  have h : ((5 / 4 : ℝ)) ^ 2 < (333 / 106) / 2 := by norm_num
  nlinarith [certConstPi_lower]

/-- `CERT-FOURIER-CONST-SQRT-PI-2` (`C10`, upper bound): `√(π / 2) < 251 / 200`. -/
theorem certFourierConstSqrtPi2_upper : Real.sqrt (Real.pi / 2) < (251 / 200 : ℝ) := by
  have hsq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 :=
    Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  have h : ((355 / 113 : ℝ)) / 2 < (251 / 200) ^ 2 := by norm_num
  nlinarith [certConstPi_upper]

/-- `CERT-FOURIER-CONST-SQRT-PI-2` (`C10`, anchors `j:fourier:constants`, `j:fourier:low`):
two-sided strict rational enclosure of `√(π / 2)`. -/
theorem certFourierConstSqrtPi2 :
    (5 / 4 : ℝ) < Real.sqrt (Real.pi / 2) ∧ Real.sqrt (Real.pi / 2) < (251 / 200 : ℝ) :=
  ⟨certFourierConstSqrtPi2_lower, certFourierConstSqrtPi2_upper⟩

/-! ## `C7`, `C39`, and `C8`: Enclosures for `φ(0)`, `φ(0) / 6`, and `esseenConstant` -/

/-- Exact value `φ(0) = 1 / √(2π)` for the standard Gaussian density `gaussianPDFReal 0 1`. -/
theorem gaussianPDFReal_zero_eq :
    gaussianPDFReal 0 1 0 = 1 / Real.sqrt (2 * Real.pi) := by
  simp [gaussianPDFReal, one_div]

/-- `CERT-CONST-PHI0` (`C7`, lower bound): `39886 / 100000 < φ(0)`. -/
theorem certConstPhi0_lower :
    (39886 / 100000 : ℝ) < gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hnum : ((39886 / 100000 : ℝ)) ^ 2 * (2 * (355 / 113)) < 1 := by norm_num
  have hprod : ((39886 / 100000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 < 1 := by
    calc
      ((39886 / 100000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 =
          ((39886 / 100000 : ℝ)) ^ 2 * (2 * Real.pi) := by rw [mul_pow, hsq]
      _ < ((39886 / 100000 : ℝ)) ^ 2 * (2 * (355 / 113)) := by
          gcongr
          exact certConstPi_upper
      _ < 1 := hnum
  nlinarith

/-- `CERT-CONST-PHI0` (`C7`, upper bound): `φ(0) < 2 / 5`. -/
theorem certConstPhi0_upper :
    gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) := by
  rw [gaussianPDFReal_zero_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hnum : (1 : ℝ) < (2 / 5) ^ 2 * (2 * (333 / 106)) := by norm_num
  have hprod : (1 : ℝ) < ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    calc
      (1 : ℝ) < (2 / 5) ^ 2 * (2 * (333 / 106)) := hnum
      _ < (2 / 5) ^ 2 * (2 * Real.pi) := by
          gcongr
          exact certConstPi_lower
      _ = ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by rw [mul_pow, hsq]
  nlinarith

/-- `CERT-CONST-PHI0` (`C7`, anchors `j:local:support:panels`, `j:local:sign`,
`dc:tail-normalization`): two-sided strict rational enclosure of `φ(0)`. -/
theorem certConstPhi0 :
    (39886 / 100000 : ℝ) < gaussianPDFReal 0 1 0 ∧
      gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) :=
  ⟨certConstPhi0_lower, certConstPhi0_upper⟩

/-- Lower bound `997 / 2500 < φ(0)` in Lemma `j:fourier:constants`. -/
theorem phi0_gt_997_div_2500 :
    (997 / 2500 : ℝ) < gaussianPDFReal 0 1 0 := by
  have h : (997 / 2500 : ℝ) < 39886 / 100000 := by norm_num
  linarith [certConstPhi0_lower]

/-- `CERT-CONST-KAPPA` (`C39`, lower bound): `997 / 15000 < φ(0) / 6`. -/
theorem certConstKappa_lower :
    (997 / 15000 : ℝ) < gaussianPDFReal 0 1 0 / 6 := by
  linarith [phi0_gt_997_div_2500]

/-- `CERT-CONST-KAPPA` (`C39`, upper bound): `φ(0) / 6 < 1 / 15`. -/
theorem certConstKappa_upper :
    gaussianPDFReal 0 1 0 / 6 < (1 / 15 : ℝ) := by
  linarith [certConstPhi0_upper]

/-- `CERT-CONST-KAPPA` (`C39`, anchors `j:core:license`, `j:local:budget`):
two-sided strict rational enclosure of `φ(0) / 6`. -/
theorem certConstKappa :
    (997 / 15000 : ℝ) < gaussianPDFReal 0 1 0 / 6 ∧
      gaussianPDFReal 0 1 0 / 6 < (1 / 15 : ℝ) :=
  ⟨certConstKappa_lower, certConstKappa_upper⟩

/-- Exact relation `esseenConstant = (3 + √10) * φ(0) / 6` (`sections/core.tex`, line 370). -/
theorem esseenConstant_eq_phi0 :
    esseenConstant = (3 + Real.sqrt 10) * gaussianPDFReal 0 1 0 / 6 := by
  unfold esseenConstant
  rw [gaussianPDFReal_zero_eq]
  ring

/-- `CERT-CONST-CE` (`C8`, lower bound): `4097 / 10000 < esseenConstant`. -/
theorem certConstCE_lower : (4097 / 10000 : ℝ) < esseenConstant := by
  unfold esseenConstant
  have hden : 0 < 6 * Real.sqrt (2 * Real.pi) := by positivity
  rw [lt_div_iff₀ hden]
  have hsq_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h10 := certConstSqrt10_lower
  have hnum :
      ((4097 / 10000 : ℝ)) ^ 2 * 36 * (2 * (355 / 113)) <
        (3 + (3162277660 / 1000000000 : ℝ)) ^ 2 := by norm_num
  have hlhs :
      ((4097 / 10000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 <
        (3 + Real.sqrt 10) ^ 2 := by
    calc
      ((4097 / 10000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 =
          ((4097 / 10000 : ℝ)) ^ 2 * 36 * (2 * Real.pi) := by
          rw [mul_pow, mul_pow, hsq_pi]
          ring
      _ < ((4097 / 10000 : ℝ)) ^ 2 * 36 * (2 * (355 / 113)) := by
          gcongr
          exact certConstPi_upper
      _ < (3 + (3162277660 / 1000000000 : ℝ)) ^ 2 := hnum
      _ < (3 + Real.sqrt 10) ^ 2 := by
          gcongr
  have hpos1 : 0 ≤ (4097 / 10000 : ℝ) * (6 * Real.sqrt (2 * Real.pi)) := by positivity
  have hpos2 : 0 ≤ 3 + Real.sqrt 10 := by positivity
  nlinarith

/-- `CERT-CONST-CE` (`C8`, upper bound): `esseenConstant < 40974 / 100000`. -/
theorem certConstCE_upper : esseenConstant < (40974 / 100000 : ℝ) := by
  unfold esseenConstant
  have hden : 0 < 6 * Real.sqrt (2 * Real.pi) := by positivity
  rw [div_lt_iff₀ hden]
  have hsq_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h10 := certConstSqrt10_upper
  have hnum :
      (3 + (3162277661 / 1000000000 : ℝ)) ^ 2 <
        ((40974 / 100000 : ℝ)) ^ 2 * 36 * (2 * 3.141592) := by norm_num
  have hrhs :
      (3 + Real.sqrt 10) ^ 2 <
        ((40974 / 100000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
    calc
      (3 + Real.sqrt 10) ^ 2 < (3 + (3162277661 / 1000000000 : ℝ)) ^ 2 := by
        have hpos : 0 ≤ 3 + Real.sqrt 10 := by positivity
        nlinarith
      _ < ((40974 / 100000 : ℝ)) ^ 2 * 36 * (2 * 3.141592) := hnum
      _ < ((40974 / 100000 : ℝ)) ^ 2 * 36 * (2 * Real.pi) := by
          gcongr
          exact Real.pi_gt_d6
      _ = ((40974 / 100000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_pi]
          ring
  have hpos1 : 0 ≤ 3 + Real.sqrt 10 := by positivity
  have hpos2 : 0 ≤ (40974 / 100000 : ℝ) * (6 * Real.sqrt (2 * Real.pi)) := by positivity
  nlinarith

/-- `CERT-CONST-CE` (`C8`, anchors `j:main`, `j:local:sign`, `j:local:transfer`):
two-sided strict rational enclosure of `esseenConstant`. -/
theorem certConstCE :
    (4097 / 10000 : ℝ) < esseenConstant ∧ esseenConstant < (40974 / 100000 : ℝ) :=
  ⟨certConstCE_lower, certConstCE_upper⟩

/-- Displayed rational bounds `819 / 2000 < esseenConstant < 20487 / 50000`
in Lemma `j:fourier:constants` (`sections/fourier.tex`, line 15). -/
theorem fourierConstants_esseenConstant_bounds :
    (819 / 2000 : ℝ) < esseenConstant ∧ esseenConstant < (20487 / 50000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · linarith [certConstCE_lower]
  · linarith [certConstCE_upper]

/-! ## Lemma `j:fourier:constants`: Derivatives and uniform supremum norms of `φ` -/

/-- Exact first derivative `φ'(x) = -x φ(x)` of `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hfun : gaussianPDFReal 0 1 =
      fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    funext y
    simp [gaussianPDFReal, neg_div]
  rw [hfun]
  have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · funext y; simp [sq]
      · ring
    convert (hsq.div_const (2 : ℝ)).neg using 1
    ring
  convert (hinner.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring

/-- Pointwise formula `deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x`. -/
theorem deriv_gaussianPDFReal_eq (x : ℝ) :
    deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x :=
  (hasDerivAt_gaussianPDFReal x).deriv

/-- Exact second derivative `φ''(x) = (x^2 - 1) φ(x)` of `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_deriv_gaussianPDFReal (x : ℝ) :
    HasDerivAt (deriv (gaussianPDFReal 0 1)) ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := by
  have hfun : deriv (gaussianPDFReal 0 1) = fun y : ℝ => -y * gaussianPDFReal 0 1 y :=
    funext deriv_gaussianPDFReal_eq
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    convert (hasDerivAt_id' x).const_mul (-1 : ℝ) using 1
    · funext y; ring
    · ring
  convert h1.mul (hasDerivAt_gaussianPDFReal x) using 1
  ring

/-- Pointwise formula `φ''(x) = (x^2 - 1) φ(x)`. -/
theorem deriv2_gaussianPDFReal_eq (x : ℝ) :
    deriv (deriv (gaussianPDFReal 0 1)) x = (x ^ 2 - 1) * gaussianPDFReal 0 1 x :=
  (hasDerivAt_deriv_gaussianPDFReal x).deriv

/-- Exact third derivative `φ'''(x) = (3 x - x^3) φ(x)` of `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_deriv2_gaussianPDFReal (x : ℝ) :
    HasDerivAt (deriv (deriv (gaussianPDFReal 0 1)))
      ((3 * x - x ^ 3) * gaussianPDFReal 0 1 x) x := by
  have hfun : deriv (deriv (gaussianPDFReal 0 1)) =
      fun y : ℝ => (y ^ 2 - 1) * gaussianPDFReal 0 1 y :=
    funext deriv2_gaussianPDFReal_eq
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).sub_const (1 : ℝ)
  convert h1.mul (hasDerivAt_gaussianPDFReal x) using 1
  ring

/-- Pointwise formula `φ'''(x) = (3 x - x^3) φ(x)`. -/
theorem deriv3_gaussianPDFReal_eq (x : ℝ) :
    deriv (deriv (deriv (gaussianPDFReal 0 1))) x =
      (3 * x - x ^ 3) * gaussianPDFReal 0 1 x :=
  (hasDerivAt_deriv2_gaussianPDFReal x).deriv

/-- Uniform second-derivative bound `|φ''(x)| ≤ φ(0)` in Lemma `j:fourier:constants`. -/
theorem abs_deriv2_gaussianPDFReal_le_phi0 (x : ℝ) :
    |deriv (deriv (gaussianPDFReal 0 1)) x| ≤ gaussianPDFReal 0 1 0 := by
  rw [deriv2_gaussianPDFReal_eq, gaussianPDFReal_zero_eq, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  set u : ℝ := x ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have hexp_half : 1 + u / 2 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  have hexp_u : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    calc
      (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 := by gcongr
      _ = Real.exp (u / 2 + u / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp u := by ring_nf
  have habs_le : |x ^ 2 - 1| ≤ (1 + u / 2) ^ 2 := by
    have hxu : x ^ 2 - 1 = 2 * u - 1 := by simp [u]; ring
    rw [hxu, abs_le]
    constructor
    · nlinarith [hu, sq_nonneg u]
    · nlinarith [sq_nonneg (u - 2)]
  have hprod : |x ^ 2 - 1| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    have hneg : -x ^ 2 / 2 = -u := by simp [u]; ring
    rw [hneg]
    calc
      |x ^ 2 - 1| * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (habs_le.trans hexp_u) (Real.exp_pos _).le
      _ = Real.exp (u + -u) := (Real.exp_add u (-u)).symm
      _ = 1 := by simp
  calc
    |x ^ 2 - 1| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (|x ^ 2 - 1| * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 1 / Real.sqrt (2 * Real.pi) := by ring

/-- Attainment `|φ''(0)| = φ(0)` in Lemma `j:fourier:constants` (`‖φ''‖_∞ = φ(0)`). -/
theorem abs_deriv2_gaussianPDFReal_zero :
    |deriv (deriv (gaussianPDFReal 0 1)) 0| = gaussianPDFReal 0 1 0 := by
  rw [deriv2_gaussianPDFReal_eq]
  simp [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 0)]

/-- Strict numerical bound `|φ''(x)| < 2 / 5` for every `x : ℝ` (Lemma `j:fourier:constants`). -/
theorem abs_deriv2_gaussianPDFReal_lt_two_fifths (x : ℝ) :
    |deriv (deriv (gaussianPDFReal 0 1)) x| < (2 / 5 : ℝ) :=
  (abs_deriv2_gaussianPDFReal_le_phi0 x).trans_lt certConstPhi0_upper

/-- Uniform third-derivative bound `|φ'''(x)| ≤ 2 / π` in Lemma `j:fourier:constants`. -/
theorem abs_deriv3_gaussianPDFReal_le_two_div_pi (x : ℝ) :
    |deriv (deriv (deriv (gaussianPDFReal 0 1))) x| ≤ 2 / Real.pi := by
  rw [deriv3_gaussianPDFReal_eq, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  set t : ℝ := x ^ 2
  have ht : 0 ≤ t := sq_nonneg x
  have hsum := Real.sum_le_exp_of_nonneg ht 5
  have htaylor : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    have hexpand :
        (∑ i ∈ Finset.range 5, t ^ i / (Nat.factorial i : ℝ)) =
          1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hsos :
      t * (3 - t) ^ 2 ≤
        (5 / 2 : ℝ) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by
    have hid :
        (5 / 2 : ℝ) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) - t * (3 - t) ^ 2 =
          (17 / 4 : ℝ) * (t - 13 / 17) ^ 2 + 1 / 68 +
            t ^ 2 * ((5 / 48 : ℝ) * (t - 14 / 5) ^ 2 + 131 / 60) := by ring
    have hpos :
        0 ≤ (17 / 4 : ℝ) * (t - 13 / 17) ^ 2 + 1 / 68 +
          t ^ 2 * ((5 / 48 : ℝ) * (t - 14 / 5) ^ 2 + 131 / 60) := by positivity
    linarith
  have hsq_exp : ((3 * x - x ^ 3) * Real.exp (-x ^ 2 / 2)) ^ 2 ≤ 5 / 2 := by
    have hpoly : (3 * x - x ^ 3) ^ 2 = t * (3 - t) ^ 2 := by simp [t]; ring
    have hexp_sq : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      simp [t]
    rw [mul_pow, hpoly, hexp_sq]
    calc
      t * (3 - t) ^ 2 * Real.exp (-t) ≤
          ((5 / 2 : ℝ) * Real.exp t) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right
          (hsos.trans (mul_le_mul_of_nonneg_left htaylor (by positivity)))
          (Real.exp_pos _).le
      _ = (5 / 2 : ℝ) * (Real.exp t * Real.exp (-t)) := by ring
      _ = (5 / 2 : ℝ) * Real.exp (t + -t) := by rw [← Real.exp_add]
      _ = 5 / 2 := by simp
  have hpi_bound : (5 / 2 : ℝ) < 8 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    have h : (5 / 2 : ℝ) * (355 / 113) < 8 := by norm_num
    nlinarith [certConstPi_upper]
  have hsq_goal :
      (|3 * x - x ^ 3| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) ^ 2 ≤
        (2 / Real.pi) ^ 2 := by
    have hsq_two_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have hrew :
        (|3 * x - x ^ 3| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) ^ 2 =
          ((3 * x - x ^ 3) * Real.exp (-x ^ 2 / 2)) ^ 2 / (2 * Real.pi) := by
      rw [mul_pow, sq_abs, mul_pow, inv_pow, hsq_two_pi]
      ring
    rw [hrew]
    calc
      ((3 * x - x ^ 3) * Real.exp (-x ^ 2 / 2)) ^ 2 / (2 * Real.pi) ≤
          (5 / 2 : ℝ) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hsq_exp (by positivity)
      _ ≤ (8 / Real.pi) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hpi_bound.le (by positivity)
      _ = (2 / Real.pi) ^ 2 := by
        field_simp [Real.pi_pos.ne']
        ring
  have hnn_lhs :
      0 ≤ |3 * x - x ^ 3| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    positivity
  have hnn_rhs : 0 ≤ 2 / Real.pi := by positivity
  nlinarith

/-! ## `C17` and `C72`: Pearson defect polynomial identities (`j:fourier:pearson-envelope`) -/

/-- The quadratic Pearson residual `Q(g, x) = x^2 - g x - 1` (`sections/fourier.tex`, line 361). -/
def pearsonPoly (g x : ℝ) : ℝ :=
  x ^ 2 - g * x - 1

/-- Zero-mean decomposition of `Q(g, x)^2` showing `E[Q(γ, X)^2] = μ_4 - 1 - γ^2`
when `E X = 0`, `E X^2 = 1`, and `E X^3 = γ`. -/
theorem pearsonPoly_sq_expand (g x : ℝ) :
    pearsonPoly g x ^ 2 =
      (x ^ 4 - 1 - g ^ 2) - 2 * g * (x ^ 3 - g) + (g ^ 2 - 2) * (x ^ 2 - 1) + 2 * g * x := by
  unfold pearsonPoly
  ring

/-- `CERT-PAIRED-PEARSON-X5` (`C17`, anchors `j:fourier:pearson-envelope`,
`j:local:fourier:pearson`, `j:local:paired-rectangle`):
exact zero-mean polynomial identity for `x^5`. -/
theorem certPairedPearsonX5 (x g : ℝ) :
    x ^ 5 - (pearsonPoly g x ^ 2 * (x + 2 * g) + g ^ 3 + 2 * g) =
      (3 * g ^ 2 + 2) * (x ^ 3 - g) +
        (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
        (4 * g ^ 2 + 1) * x := by
  unfold pearsonPoly
  ring

/-- `CERT-PAIRED-PEARSON-X6` (`C72`, anchors `j:fourier:pearson-envelope`,
`j:local:fourier:pearson`, `j:local:paired-rectangle`):
exact zero-mean polynomial identity for `x^6`. -/
theorem certPairedPearsonX6 (x g : ℝ) :
    x ^ 6 - (pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2) +
        1 + 3 * g ^ 2 + g ^ 4) =
      (4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
        (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
        (6 * g ^ 3 + 6 * g) * x := by
  unfold pearsonPoly
  ring

end BerryEsseen
