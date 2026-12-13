module

public import BerryEsseen.Certificates.AtlasPilot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-!
# Standardized Bernoulli third-moment bounds (`j:local:mom:rho-lower`)

This file defines the third absolute moment `rhoB p = (1 - 2 p (1 - p)) / sqrt(p (1 - p))`
of the standardized two-point Bernoulli law (`sections/core.tex`,
`sections/acquisition.tex`) and proves two consequences used at manuscript
anchor `j:local:mom:rho-lower`:

1. From the kernel-checked Bernstein certificate `CERT-ATLAS-A5-RHOB-111`,
   together with proved positivity of the radical denominator and numerator,
   `rhoB p < 111 / 100` for every real `p ∈ [37/100, 47/100]`.

2. Conditional on the manuscript's radial/conditional pricing lower bound
   `rho ≥ (1 - theta)^(3/2) * rhoB p + 3 * min A B * theta`, for
   `p ∈ [37/100, 47/100]`, `0 ≤ theta ≤ 1`, `A ≥ 3/4`, and `B ≥ 21/20`,
   one has `rho ≥ rhoB p + (9/20) * theta`.

The probabilistic derivation of the pricing inequality itself (`Lemma j:local:re:pricing`)
is **not** proved here and remains an explicit hypothesis in
`rho_ge_rhoB_add_nine_twentieths_of_pricing`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- Third absolute moment of a standardized two-point Bernoulli law with
positive-atom probability `p`:
`rhoB(p) = (1 - 2 * p * (1 - p)) / sqrt(p * (1 - p))`. -/
def rhoB (p : ℝ) : ℝ :=
  (1 - 2 * p * (1 - p)) / Real.sqrt (p * (1 - p))

/-- The numerator `1 - 2 * p * (1 - p) = 1/2 + 2 * (p - 1/2)^2` is strictly
positive for every real `p`. -/
theorem one_sub_two_mul_self_sub_pos (p : ℝ) :
    0 < 1 - 2 * p * (1 - p) := by
  have hid : 1 - 2 * p * (1 - p) = 1 / 2 + 2 * (p - 1 / 2) ^ 2 := by ring
  rw [hid]
  positivity

/-- Variance product `p * (1 - p)` is strictly positive on `(0, 1)`. -/
theorem mul_one_sub_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < p * (1 - p) :=
  mul_pos hp.1 (sub_pos.mpr hp.2)

/-- Denominator positivity `sqrt(p * (1 - p)) > 0` for `p ∈ (0, 1)`. -/
theorem sqrt_mul_one_sub_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (p * (1 - p)) :=
  Real.sqrt_pos.mpr (mul_one_sub_pos_of_mem_Ioo hp)

/-- `rhoB p` is strictly positive for every `p ∈ (0, 1)`. -/
theorem rhoB_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < rhoB p :=
  div_pos (one_sub_two_mul_self_sub_pos p) (sqrt_mul_one_sub_pos_of_mem_Ioo hp)

/-- Standard lower bound `1 ≤ rhoB p` for every `p ∈ (0, 1)`. -/
theorem one_le_rhoB_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ rhoB p := by
  have hs : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hsqrt : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hs
  rw [rhoB, one_le_div hsqrt]
  have hnum : 0 < 1 - 2 * p * (1 - p) := one_sub_two_mul_self_sub_pos p
  have hsq_sqrt : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hs.le
  have hdiff : (1 - 2 * p * (1 - p)) ^ 2 - p * (1 - p) =
      (1 - p * (1 - p)) * (2 * p - 1) ^ 2 := by ring
  have hs_lt_one : p * (1 - p) < 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hge : 0 ≤ (1 - p * (1 - p)) * (2 * p - 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [hsqrt, hnum, hsq_sqrt, hdiff, hge]

/-- Mathematical consequence of `CERT-ATLAS-A5-RHOB-111` (`j:local:mom:rho-lower`):
for every real `p ∈ [37/100, 47/100]`, `rhoB p < 111 / 100`. -/
theorem rhoB_lt_111_div_100 {p : ℝ}
    (hp : p ∈ Set.Icc (37 / 100 : ℝ) (47 / 100 : ℝ)) :
    rhoB p < 111 / 100 := by
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hs : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hsqrt : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hs
  rw [rhoB, div_lt_iff₀ hsqrt]
  set R : ℝ := (111 / 100 : ℝ) * Real.sqrt (p * (1 - p))
  have hR : 0 < R := by positivity
  have hRsq : R ^ 2 = (111 / 100 : ℝ) ^ 2 * p * (1 - p) := by
    calc
      R ^ 2 = (111 / 100 : ℝ) ^ 2 * (Real.sqrt (p * (1 - p))) ^ 2 := by ring
      _ = (111 / 100 : ℝ) ^ 2 * (p * (1 - p)) := by rw [Real.sq_sqrt hs.le]
      _ = (111 / 100 : ℝ) ^ 2 * p * (1 - p) := by ring
  have hcert := certAtlasA5RhoB111_pos hp
  nlinarith [hR, hRsq, hcert]

/-- Tangent lower bound `(1 - theta)^(3/2) ≥ 1 - (3/2) * theta` for
`theta ∈ [0, 1]`, using the ordinary real power `Real.rpow`. -/
theorem one_sub_three_halves_mul_le_rpow {theta : ℝ}
    (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    1 - (3 / 2 : ℝ) * theta ≤ (1 - theta) ^ (3 / 2 : ℝ) := by
  have hx : 0 ≤ 1 - theta := sub_nonneg.mpr htheta.2
  set y : ℝ := (1 - theta) ^ (3 / 2 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx (3 / 2 : ℝ)
  by_cases hlin : 1 - (3 / 2 : ℝ) * theta ≤ 0
  · exact hlin.trans hy
  · have hpos : 0 < 1 - (3 / 2 : ℝ) * theta := lt_of_not_ge hlin
    have hy2 : y ^ 2 = (1 - theta) ^ 3 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hx]
      have hexp : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hdiff : (1 - theta) ^ 3 - (1 - (3 / 2 : ℝ) * theta) ^ 2 =
        theta ^ 2 * (3 / 4 - theta) := by ring
    have hrem : 0 ≤ theta ^ 2 * (3 / 4 - theta) :=
      mul_nonneg (sq_nonneg theta) (by linarith)
    nlinarith [hy, hpos, hy2, hdiff, hrem]

/-- Conditional scalar bridge at manuscript anchor `j:local:mom:rho-lower`:
given `p ∈ [37/100, 47/100]`, `theta ∈ [0, 1]`, `A ≥ 3/4`, `B ≥ 21/20`, and the
explicit pricing lower bound
`rho ≥ (1 - theta)^(3/2) * rhoB p + 3 * min A B * theta`,
one obtains `rho ≥ rhoB p + (9/20) * theta`.

The pricing premise is retained explicitly and is not proved from probability
assumptions in this module. -/
theorem rho_ge_rhoB_add_nine_twentieths_of_pricing
    {p theta A B rho : ℝ}
    (hp : p ∈ Set.Icc (37 / 100 : ℝ) (47 / 100 : ℝ))
    (htheta : theta ∈ Set.Icc (0 : ℝ) 1)
    (hA : 3 / 4 ≤ A)
    (hB : 21 / 20 ≤ B)
    (hpricing : (1 - theta) ^ (3 / 2 : ℝ) * rhoB p + 3 * min A B * theta ≤ rho) :
    rhoB p + (9 / 20 : ℝ) * theta ≤ rho := by
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hrhoB_pos : 0 < rhoB p := rhoB_pos_of_mem_Ioo hp_ioo
  have hrhoB_lt : rhoB p < 111 / 100 := rhoB_lt_111_div_100 hp
  have hrpow : 1 - (3 / 2 : ℝ) * theta ≤ (1 - theta) ^ (3 / 2 : ℝ) :=
    one_sub_three_halves_mul_le_rpow htheta
  have hterm1 : (1 - (3 / 2 : ℝ) * theta) * rhoB p ≤
      (1 - theta) ^ (3 / 2 : ℝ) * rhoB p :=
    mul_le_mul_of_nonneg_right hrpow hrhoB_pos.le
  have hmin : (3 / 4 : ℝ) ≤ min A B := le_min hA (by linarith [hB])
  have hterm2 : (9 / 4 : ℝ) * theta ≤ 3 * min A B * theta :=
    mul_le_mul_of_nonneg_right (by linarith [hmin]) htheta.1
  have htheta_rhoB : theta * rhoB p ≤ theta * (111 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hrhoB_lt.le htheta.1
  have hexp : (1 - (3 / 2 : ℝ) * theta) * rhoB p =
      rhoB p - (3 / 2 : ℝ) * (theta * rhoB p) := by ring
  linarith [hpricing, hterm1, hterm2, htheta_rhoB, hexp, htheta.1]

end BerryEsseen
