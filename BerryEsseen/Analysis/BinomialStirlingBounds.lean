module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quantitative Stirling and Taylor Bounds for Central Binomial Asymptotics

This module establishes the non-asymptotic remainder estimates needed for the
incomplete-Beta / Laplace derivation of the central binomial CDF asymptotic:

1. **Robbins' Stirling remainder enclosure:**
   `0 ≤ stirlingLogRemainder n ≤ 1 / (12 * n)` for all `1 ≤ n`, obtained by
   telescoping `Stirling.log_stirlingSeq_sdiff_le` and passing to the limit
   `Stirling.tendsto_stirlingSeq_sqrt_pi`.
2. **Elementary logarithm and exponential remainder bounds:**
   - `-x - x^2 ≤ log(1 - x) ≤ -x` on `[0, 1/2]`.
   - `1 - y ≤ exp(-y - y^2 / 2)` for all `0 ≤ y`.
   - `-(1/2) z^4 ≤ log(1 + z) - (z - z^2 / 2 + z^3 / 3) ≤ 0` on `[-1/2, 1/2]`.
   - `0 ≤ exp y - (1 + y) ≤ y^2` for all `y ≤ 1/2`.
3. **`O(1/n)` expansion of the Beta-integral Stirling prefactor:**
   For `p ∈ (0, 1)` and `k_n = ⌊n p⌋`, the prefactor `binomialBetaPrefactor p n k_n`
   satisfies `|binomialBetaPrefactor p n k_n - 1| = O(1/n)`, hence
   `binomialBetaPrefactor p n k_n → 1` and
   `√n * (binomialBetaPrefactor p n k_n - 1) → 0`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace BerryEsseen

/-! ## 1. Robbins' bounds on the logarithmic Stirling remainder -/

/-- Logarithmic remainder in Stirling's formula:
`log(n!) - (n log n - n + log(2 π n) / 2)`. -/
def stirlingLogRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) -
    ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2)

/-- Identification of `stirlingLogRemainder n` with `log (Stirling.stirlingSeq n) - log √π`
for positive `n`. -/
theorem stirlingLogRemainder_eq_log_stirlingSeq {n : ℕ} (hn : 0 < n) :
    stirlingLogRemainder n =
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Stirling.log_stirlingSeq_formula n]
  unfold stirlingLogRemainder
  rw [Real.log_div hnR.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt hpi.le, Real.log_mul (by positivity) hnR.ne',
    Real.log_mul two_ne_zero hpi.ne', Real.log_mul two_ne_zero hnR.ne']
  ring

/-- Nonnegativity `0 ≤ stirlingLogRemainder n` for every `0 < n`. -/
theorem stirlingLogRemainder_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ stirlingLogRemainder n := by
  rw [stirlingLogRemainder_eq_log_stirlingSeq hn, sub_nonneg]
  exact Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')

private theorem log_stirlingSeq_sub_le_telescoped {n : ℕ} (hn : 0 < n) :
    ∀ M : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + M : ℕ) : ℝ))
  | 0 => by simp
  | M + 1 => by
    have ih := log_stirlingSeq_sub_le_telescoped hn M
    have hstep := Stirling.log_stirlingSeq_sdiff_le (n + M)
    have ha : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hn M
    have ha1 : (0 : ℝ) < ((n + M : ℕ) : ℝ) + 1 := by positivity
    have hfrac :
        1 / (12 * ((n + M : ℕ) : ℝ) * (((n + M : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + M : ℕ) : ℝ)) - 1 / (12 * (((n + M : ℕ) : ℝ) + 1)) := by
      field_simp [ha.ne', ha1.ne']
      ring
    have hcast : ((n + (M + 1) : ℕ) : ℝ) = ((n + M : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hsplit :
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + (M + 1))) =
          (Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M))) +
            (Real.log (Stirling.stirlingSeq (n + M)) -
              Real.log (Stirling.stirlingSeq (n + M + 1))) := by
      rw [show n + (M + 1) = n + M + 1 by omega]
      ring
    rw [hsplit, hcast]
    linarith [ih, hstep, hfrac]

/-- Robbins' upper bound `stirlingLogRemainder n ≤ 1 / (12 * n)` for every `0 < n`. -/
theorem stirlingLogRemainder_le {n : ℕ} (hn : 0 < n) :
    stirlingLogRemainder n ≤ 1 / (12 * (n : ℝ)) := by
  rw [stirlingLogRemainder_eq_log_stirlingSeq hn]
  have hshift : Tendsto (fun M : ℕ => Stirling.stirlingSeq (n + M)) atTop (𝓝 (Real.sqrt Real.pi)) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
    refine h1.congr fun M => ?_
    simp [Nat.add_comm]
  have hlog :
      Tendsto (fun M : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub
      ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hshift)
  refine le_of_tendsto' hlog fun M => ?_
  have htel := log_stirlingSeq_sub_le_telescoped hn M
  have hnn : 0 ≤ 1 / (12 * ((n + M : ℕ) : ℝ)) := by positivity
  linarith

/-! ## 2. Elementary logarithm and exponential remainder bounds -/

/-- Quadratic bounds `-x - x^2 ≤ log(1 - x) ≤ -x` for `x ∈ [0, 1/2]`. -/
theorem log_one_sub_bounds_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -x - x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  constructor
  · let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := by
      intro t ht
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_id t).const_sub 1).log h1t
      refine (((hd1.add (hasDerivAt_id t)).add (hasDerivAt_pow 2 t))).congr_deriv ?_
      field_simp [h1t]
      ring
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · refine continuousOn_of_forall_continuousAt fun t ht => ?_
        exact (hg_deriv t ht).continuousAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (by linarith [ht.2])
    have h0 : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
    have hg0 : g 0 = 0 := by simp [g]
    dsimp [g] at h0
    linarith
  · rw [Real.log_le_iff_le_exp (by linarith [hx.2])]
    linarith [Real.add_one_le_exp (-x)]

/-- Shifted logarithmic cancellation `|-(W - θ + 1/2) log(1 - θ / W) - θ| ≤ 2 / W`
for `2 ≤ W` and `θ ∈ [0, 1]`. -/
theorem abs_shifted_log_one_sub_add_le {W θ : ℝ} (hW : 2 ≤ W) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |-(W - θ + 1 / 2) * Real.log (1 - θ / W) - θ| ≤ 2 / W := by
  have hW_pos : 0 < W := by linarith
  have hx : θ / W ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg hθ.1 hW_pos.le, ?_⟩
    rw [div_le_div_iff₀ hW_pos two_pos]
    linarith [hθ.2]
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_sub_bounds_of_mem_Icc hx
  have hcoeff_nn : 0 ≤ W - θ + 1 / 2 := by linarith [hθ.2]
  rw [abs_le]
  constructor
  · have hmul : (W - θ + 1 / 2) * (θ / W) ≤ -(W - θ + 1 / 2) * Real.log (1 - θ / W) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_hi hcoeff_nn]
    suffices -(2 / W) ≤ (W - θ + 1 / 2) * (θ / W) - θ by linarith
    rw [← neg_div, div_le_iff₀ hW_pos]
    have hcalc : ((W - θ + 1 / 2) * (θ / W) - θ) * W = -θ * (θ - 1 / 2) := by
      field_simp [hW_pos.ne']
      ring
    rw [hcalc]
    nlinarith [hθ.1, hθ.2]
  · have hmul :
        -(W - θ + 1 / 2) * Real.log (1 - θ / W) ≤
          (W - θ + 1 / 2) * (θ / W + (θ / W) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_lo hcoeff_nn]
    suffices (W - θ + 1 / 2) * (θ / W + (θ / W) ^ 2) - θ ≤ 2 / W by linarith
    have hW2_pos : 0 < W ^ 2 := sq_pos_of_pos hW_pos
    rw [ ← mul_le_mul_iff_left₀ hW2_pos]
    have hcalc1 :
        ((W - θ + 1 / 2) * (θ / W + (θ / W) ^ 2) - θ) * W ^ 2 =
          W * ((1 / 2) * θ) + θ ^ 2 * (1 / 2 - θ) := by
      field_simp [hW_pos.ne']
      ring
    have hcalc2 : 2 / W * W ^ 2 = 2 * W := by
      field_simp [hW_pos.ne']
    rw [hcalc1, hcalc2]
    have hterm2 : θ ^ 2 * (1 / 2 - θ) ≤ 1 / 2 := by
      nlinarith [sq_nonneg θ, hθ.1, hθ.2]
    nlinarith [hθ.1, hθ.2, hW, hterm2]

/-- Global Gaussian-decay majorant `1 - y ≤ exp(-y - y^2 / 2)` for every `0 ≤ y`. -/
theorem one_sub_le_exp_neg_sub_sq {y : ℝ} (hy : 0 ≤ y) :
    1 - y ≤ Real.exp (-y - y ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => 1 - (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 * Real.exp (t + t ^ 2 / 2)) t := by
    intro t
    have hd_lin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd_quad : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := by
      have hp := (hasDerivAt_pow 2 t).div_const 2
      refine ((hasDerivAt_id t).add hp).congr_deriv ?_
      ring
    have hd_prod := hd_lin.mul hd_quad.exp
    refine ((hasDerivAt_const t (1 : ℝ)).sub hd_prod).congr_deriv ?_
    ring
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hg_deriv t).differentiableAt
    · intro t
      rw [(hg_deriv t).deriv]
      positivity
  have h0 : g 0 ≤ g y := hmono hy
  have hg0 : g 0 = 0 := by simp [g]
  have hprod : (1 - y) * Real.exp (y + y ^ 2 / 2) ≤ 1 := by
    rw [hg0] at h0
    dsimp [g] at h0
    linarith
  have hexp_pos : 0 < Real.exp (y + y ^ 2 / 2) := Real.exp_pos _
  have hrew : Real.exp (-y - y ^ 2 / 2) = 1 / Real.exp (y + y ^ 2 / 2) := by
    rw [show -y - y ^ 2 / 2 = -(y + y ^ 2 / 2) by ring, Real.exp_neg, one_div]
  rw [hrew, le_div_iff₀ hexp_pos]
  exact hprod

/-- Quartic Taylor bounds for `log(1 + z)` on `[-1/2, 1/2]`:
`-(1/2) z^4 ≤ log(1 + z) - (z - z^2 / 2 + z^3 / 3) ≤ 0`. -/
theorem log_one_add_cubic_bounds {z : ℝ} (hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    -(1 / 2 : ℝ) * z ^ 4 ≤ Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3) ∧
      Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3) ≤ 0 := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  have hh_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt h (-t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1t
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have hp2 := (hasDerivAt_pow 2 t).div_const 2
      have hp3 := (hasDerivAt_pow 3 t).div_const 3
      refine (((hasDerivAt_id t).sub hp2).add hp3).congr_deriv ?_
      ring
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t]
    ring
  let ψ : ℝ → ℝ := fun t => h t + (1 / 2 : ℝ) * t ^ 4
  have hψ_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt ψ (t ^ 3 * (1 + 2 * t) / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hp4 := (hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ)
    refine ((hh_deriv t ht).add hp4).congr_deriv ?_
    field_simp [h1t]
    ring
  have hh0 : h 0 = 0 := by simp [h]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hh0]
  constructor
  · suffices 0 ≤ ψ z by
      dsimp [ψ, h] at this
      linarith
    rcases le_total z 0 with hz0 | hz0
    · have hanti : AntitoneOn ψ (Set.Icc (-1 / 2 : ℝ) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hψ_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hψ_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hψ_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t, ht.2]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg ht3 (by linarith [ht.1])) (by linarith [ht.1])
      simpa [hψ0] using hanti ⟨hz.1, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
    · have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hψ_deriv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hψ_deriv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          exact div_nonneg
            (mul_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.1])) (by linarith [ht.1])
      simpa [hψ0] using hmono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz.2⟩ hz0
  · change h z ≤ 0
    rcases le_total z 0 with hz0 | hz0
    · have hmono : MonotoneOn h (Set.Icc (-1 / 2 : ℝ) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) 0)
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hh_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hh_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          have hnt3 : 0 ≤ -t ^ 3 := by nlinarith [sq_nonneg t, ht.2]
          exact div_nonneg hnt3 (by linarith [ht.1])
      simpa [hh0] using hmono ⟨hz.1, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
    · have hanti : AntitoneOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hh_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hh_deriv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          have hnt3 : -t ^ 3 ≤ 0 := by nlinarith [pow_nonneg ht.1.le 3]
          exact div_nonpos_of_nonpos_of_nonneg hnt3 (by linarith [ht.1])
      simpa [hh0] using hanti ⟨le_rfl, by norm_num⟩ ⟨hz0, hz.2⟩ hz0

/-- Quadratic Taylor bounds `0 ≤ exp y - (1 + y) ≤ y^2` for all `y ≤ 1/2`. -/
theorem exp_sub_one_sub_bounds {y : ℝ} (hy : y ≤ 1 / 2) :
    0 ≤ Real.exp y - (1 + y) ∧ Real.exp y - (1 + y) ≤ y ^ 2 := by
  constructor
  · linarith [Real.add_one_le_exp y]
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hprod := mul_le_mul_of_nonneg_right h hpos.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
      linarith
    let φ₁ : ℝ → ℝ := fun t => 2 * t - (Real.exp t - 1)
    have hφ₁_deriv : ∀ t : ℝ, HasDerivAt φ₁ (2 - Real.exp t) t := by
      intro t
      refine (((hasDerivAt_id t).const_mul 2).sub
        ((Real.hasDerivAt_exp t).sub_const 1)).congr_deriv ?_
      ring
    have hφ₁_mono : MonotoneOn φ₁ (Set.Iic (1 / 2 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic (1 / 2))
      · exact (Differentiable.continuous fun t => (hφ₁_deriv t).differentiableAt).continuousOn
      · exact fun t _ => (hφ₁_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Iic] at ht
        rw [(hφ₁_deriv t).deriv]
        linarith [Real.exp_le_exp.mpr ht.le, hexp_half]
    have hφ₁0 : φ₁ 0 = 0 := by simp [φ₁]
    let ξ : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
    have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ (φ₁ t) t := by
      intro t
      refine ((((hasDerivAt_id t).const_add 1).add (hasDerivAt_pow 2 t)).sub
        (Real.hasDerivAt_exp t)).congr_deriv ?_
      dsimp [φ₁]
      ring
    have hξ0 : ξ 0 = 0 := by simp [ξ]
    suffices 0 ≤ ξ y by
      dsimp [ξ] at this
      linarith
    rcases le_total 0 y with hy0 | hy0
    · have hmono : MonotoneOn ξ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · exact (Differentiable.continuous fun t => (hξ_deriv t).differentiableAt).continuousOn
        · exact fun t _ => (hξ_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hξ_deriv t).deriv]
          have h0t : φ₁ 0 ≤ φ₁ t :=
            hφ₁_mono (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr ht.2.le) ht.1.le
          linarith [hφ₁0]
      simpa [hξ0] using hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy⟩ hy0
    · have hanti : AntitoneOn ξ (Set.Iic (0 : ℝ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact (Differentiable.continuous fun t => (hξ_deriv t).differentiableAt).continuousOn
        · exact fun t _ => (hξ_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hξ_deriv t).deriv]
          have ht0 : φ₁ t ≤ φ₁ 0 :=
            hφ₁_mono (Set.mem_Iic.mpr (by linarith [ht.le])) (Set.mem_Iic.mpr (by norm_num)) ht.le
          linarith [hφ₁0]
      simpa [hξ0] using hanti (Set.mem_Iic.mpr hy0) (Set.mem_Iic.mpr le_rfl) hy0

/-! ## 3. Asymptotics of the Beta-integral Stirling prefactor -/

/-- Normalizing prefactor in the rescaled incomplete-Beta representation of the binomial CDF:
`n * C(n - 1, k) * p^k * (1 - p)^(n - 1 - k) * √(2π) * (√(p(1-p)) / √n)`. -/
def binomialBetaPrefactor (p : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) * ((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k) *
    Real.sqrt (2 * Real.pi) * (Real.sqrt (p * (1 - p)) / Real.sqrt (n : ℝ))

/-- Quantitative `O(1/n)` bound on `log (binomialBetaPrefactor p n ⌊n p⌋)` once
`2 ≤ n p` and `2 ≤ n (1 - p)`. -/
theorem abs_log_binomialBetaPrefactor_floor_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hnp : 2 ≤ (n : ℝ) * p) (hnq : 2 ≤ (n : ℝ) * (1 - p)) :
    |Real.log (binomialBetaPrefactor p n (Nat.floor ((n : ℝ) * p)))| ≤
      (3 / p + 3 / (1 - p)) / (n : ℝ) := by
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  set m : ℕ := n - 1 - k
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hnR_pos : 0 < (n : ℝ) := by
    by_contra hle
    have hn0 : (n : ℝ) ≤ 0 := not_lt.mp hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn0 hp_pos.le]
  have hn_pos : 0 < n := Nat.cast_pos.mp hnR_pos
  have hk_le_np : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
  have hnp_lt_k1 : (n : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_pos : 0 < k := by
    have h1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    omega
  have hkn2 : k + 2 ≤ n := by
    have hR : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hR
  have hk_le_pred : k ≤ n - 1 := by omega
  have hm_pos : 0 < m := by omega
  have hkm_eq : k + m = n - 1 := by omega
  have hfact_nat : n * (n - 1).choose k * (k.factorial * m.factorial) = n.factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial hk_le_pred
    have hm_sub : n - 1 - k = m := rfl
    rw [hm_sub] at hc
    calc
      n * (n - 1).choose k * (k.factorial * m.factorial) =
          n * ((n - 1).choose k * k.factorial * m.factorial) := by ring
      _ = n * (n - 1).factorial := by rw [hc]
      _ = n.factorial := Nat.mul_factorial_pred hn_pos.ne'
  have hk_fact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hm_fact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hn_fact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hchoose_eq :
      (n : ℝ) * ((n - 1).choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
    rw [eq_div_iff (mul_pos hk_fact_pos hm_fact_pos).ne']
    exact_mod_cast hfact_nat
  set θ : ℝ := (n : ℝ) * p - (k : ℝ)
  set η : ℝ := 1 - θ
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hη_mem : η ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [η]; linarith [hθ_mem.2], by dsimp [η]; linarith [hθ_mem.1]⟩
  have hkR_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hmR_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmR_eq : (m : ℝ) = (n : ℝ) * (1 - p) - η := by
    have hkmR : (k : ℝ) + (m : ℝ) = (n : ℝ) - 1 := by
      have h1 : ((k + m : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [hkm_eq]
      rw [Nat.cast_add, Nat.cast_sub (Nat.succ_le_of_lt hn_pos), Nat.cast_one] at h1
      exact h1
    dsimp [η, θ]
    linarith
  have hk_ratio : 1 - θ / ((n : ℝ) * p) = (k : ℝ) / ((n : ℝ) * p) := by
    have hnp_ne : (n : ℝ) * p ≠ 0 := by positivity
    dsimp [θ]
    field_simp [hnp_ne]
    ring
  have hm_ratio : 1 - η / ((n : ℝ) * (1 - p)) = (m : ℝ) / ((n : ℝ) * (1 - p)) := by
    have hnq_ne : (n : ℝ) * (1 - p) ≠ 0 := by positivity
    rw [hmR_eq]
    field_simp [hnq_ne]
  have hlog_eq :
      Real.log (binomialBetaPrefactor p n k) =
        (stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m) +
          (-((n : ℝ) * p - θ + 1 / 2) * Real.log (1 - θ / ((n : ℝ) * p)) - θ) +
          (-((n : ℝ) * (1 - p) - η + 1 / 2) *
            Real.log (1 - η / ((n : ℝ) * (1 - p))) - η) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hq_pos
    unfold binomialBetaPrefactor
    rw [hchoose_eq, hk_ratio, hm_ratio]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div hn_fact_pos.ne' (mul_pos hk_fact_pos hm_fact_pos).ne',
      Real.log_mul hk_fact_pos.ne' hm_fact_pos.ne',
      Real.log_pow, Real.log_pow,
      Real.log_sqrt (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_sqrt hpq_pos.le, Real.log_sqrt hnR_pos.le,
      Real.log_mul hp_pos.ne' hq_pos.ne',
      Real.log_div hkR_pos.ne' (by positivity),
      Real.log_mul hnR_pos.ne' hp_pos.ne',
      Real.log_div hmR_pos.ne' (by positivity),
      Real.log_mul hnR_pos.ne' hq_pos.ne']
    have hst_n :
        Real.log (n.factorial : ℝ) =
          stirlingLogRemainder n +
            ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
              (Real.log (2 * Real.pi) + Real.log (n : ℝ)) / 2) := by
      unfold stirlingLogRemainder
      rw [Real.log_mul (by positivity) hnR_pos.ne']
      ring
    have hst_k :
        Real.log (k.factorial : ℝ) =
          stirlingLogRemainder k +
            ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) +
              (Real.log (2 * Real.pi) + Real.log (k : ℝ)) / 2) := by
      unfold stirlingLogRemainder
      rw [Real.log_mul (by positivity) hkR_pos.ne']
      ring
    have hst_m :
        Real.log (m.factorial : ℝ) =
          stirlingLogRemainder m +
            ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
              (Real.log (2 * Real.pi) + Real.log (m : ℝ)) / 2) := by
      unfold stirlingLogRemainder
      rw [Real.log_mul (by positivity) hmR_pos.ne']
      ring
    rw [hst_n, hst_k, hst_m]
    have hk_sub : (n : ℝ) * p - θ = (k : ℝ) := by dsimp [θ]; ring
    have hm_sub : (n : ℝ) * (1 - p) - η = (m : ℝ) := hmR_eq.symm
    rw [hk_sub, hm_sub, hmR_eq]
    dsimp [η, θ]
    ring
  rw [hlog_eq]
  have hb_p := abs_shifted_log_one_sub_add_le hnp hθ_mem
  have hb_q := abs_shifted_log_one_sub_add_le hnq hη_mem
  have hr_n_nn := stirlingLogRemainder_nonneg hn_pos
  have hr_n_le := stirlingLogRemainder_le hn_pos
  have hr_k_nn := stirlingLogRemainder_nonneg hk_pos
  have hr_k_le := stirlingLogRemainder_le hk_pos
  have hr_m_nn := stirlingLogRemainder_nonneg hm_pos
  have hr_m_le := stirlingLogRemainder_le hm_pos
  have hk_half : (n : ℝ) * p / 2 ≤ (k : ℝ) := by linarith [hθ_mem.2, hnp]
  have hm_half : (n : ℝ) * (1 - p) / 2 ≤ (m : ℝ) := by linarith [hmR_eq, hη_mem.2, hnq]
  have hrk_bound : 1 / (12 * (k : ℝ)) ≤ 1 / (6 * ((n : ℝ) * p)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hrm_bound : 1 / (12 * (m : ℝ)) ≤ 1 / (6 * ((n : ℝ) * (1 - p))) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hrn_bound : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * ((n : ℝ) * p)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [hp.2, hnR_pos]
  have hrem_abs :
      |stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m| ≤
        1 / (12 * ((n : ℝ) * p)) + 1 / (6 * ((n : ℝ) * p)) +
          1 / (6 * ((n : ℝ) * (1 - p))) := by
    rw [abs_le]
    constructor <;> linarith
  have htri :
      |(stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m) +
          (-((n : ℝ) * p - θ + 1 / 2) * Real.log (1 - θ / ((n : ℝ) * p)) - θ) +
          (-((n : ℝ) * (1 - p) - η + 1 / 2) *
            Real.log (1 - η / ((n : ℝ) * (1 - p))) - η)| ≤
        |stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m| +
          |-((n : ℝ) * p - θ + 1 / 2) * Real.log (1 - θ / ((n : ℝ) * p)) - θ| +
          |-((n : ℝ) * (1 - p) - η + 1 / 2) *
            Real.log (1 - η / ((n : ℝ) * (1 - p))) - η| := by
    linarith [abs_add_le
      ((stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m) +
        (-((n : ℝ) * p - θ + 1 / 2) * Real.log (1 - θ / ((n : ℝ) * p)) - θ))
      (-((n : ℝ) * (1 - p) - η + 1 / 2) * Real.log (1 - η / ((n : ℝ) * (1 - p))) - η),
      abs_add_le
        (stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder m)
        (-((n : ℝ) * p - θ + 1 / 2) * Real.log (1 - θ / ((n : ℝ) * p)) - θ)]
  have hsum_le :
      1 / (12 * ((n : ℝ) * p)) + 1 / (6 * ((n : ℝ) * p)) +
          1 / (6 * ((n : ℝ) * (1 - p))) + 2 / ((n : ℝ) * p) + 2 / ((n : ℝ) * (1 - p)) ≤
        (3 / p + 3 / (1 - p)) / (n : ℝ) := by
    have h1 :
        1 / (12 * ((n : ℝ) * p)) + 1 / (6 * ((n : ℝ) * p)) + 2 / ((n : ℝ) * p) =
          (9 / 4 : ℝ) / ((n : ℝ) * p) := by
      field_simp [hnR_pos.ne', hp_pos.ne']
      ring
    have h2 :
        1 / (6 * ((n : ℝ) * (1 - p))) + 2 / ((n : ℝ) * (1 - p)) =
          (13 / 6 : ℝ) / ((n : ℝ) * (1 - p)) := by
      field_simp [hnR_pos.ne', hq_pos.ne']
      ring
    have h3 :
        (3 / p + 3 / (1 - p)) / (n : ℝ) =
          3 / ((n : ℝ) * p) + 3 / ((n : ℝ) * (1 - p)) := by
      field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    have hp_le : (9 / 4 : ℝ) / ((n : ℝ) * p) ≤ 3 / ((n : ℝ) * p) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hq_le : (13 / 6 : ℝ) / ((n : ℝ) * (1 - p)) ≤ 3 / ((n : ℝ) * (1 - p)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  linarith

/-- `√n * (binomialBetaPrefactor p n ⌊n p⌋ - 1) → 0` as `n → ∞` for every `p ∈ (0, 1)`. -/
theorem tendsto_sqrt_mul_binomialBetaPrefactor_sub_one
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          (binomialBetaPrefactor p n (Nat.floor ((n : ℝ) * p)) - 1))
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  set C : ℝ := 3 / p + 3 / (1 - p)
  have hC_pos : 0 < C := by positivity
  set N₀ : ℕ := max (Nat.ceil (2 / p)) (max (Nat.ceil (2 / (1 - p))) (Nat.ceil (2 * C))) + 1
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖Real.sqrt (n : ℝ) *
            (binomialBetaPrefactor p n (Nat.floor ((n : ℝ) * p)) - 1)‖ ≤
          (2 * C) / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn_pos : 0 < n := by omega
    have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnp : 2 ≤ (n : ℝ) * p := by
      have hceil : (Nat.ceil (2 / p) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (Nat.le_of_succ_le hn))
      have hdiv : 2 / p ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceil
      rwa [div_le_iff₀ hp_pos] at hdiv
    have hnq : 2 ≤ (n : ℝ) * (1 - p) := by
      have hceil : (Nat.ceil (2 / (1 - p)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_of_succ_le hn))
      have hdiv : 2 / (1 - p) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceil
      rwa [div_le_iff₀ hq_pos] at hdiv
    have h2C : 2 * C ≤ (n : ℝ) := by
      have hceil : (Nat.ceil (2 * C) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_of_succ_le hn))
      exact le_trans (Nat.le_ceil _) hceil
    set k : ℕ := Nat.floor ((n : ℝ) * p)
    have hk_le_pred : k ≤ n - 1 := by
      have hk_le_np : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
      have hR : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      have hnat : k + 1 ≤ n := Nat.cast_le.mp hR
      omega
    have hA_pos : 0 < binomialBetaPrefactor p n k := by
      unfold binomialBetaPrefactor
      have hchoose_pos : 0 < ((n - 1).choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hk_le_pred)
      positivity
    have hlog_le : |Real.log (binomialBetaPrefactor p n k)| ≤ C / (n : ℝ) :=
      abs_log_binomialBetaPrefactor_floor_le hp hnp hnq
    have hCn_half : C / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnR_pos two_pos]
      linarith
    set y : ℝ := Real.log (binomialBetaPrefactor p n k)
    have hy_half : y ≤ 1 / 2 := (le_abs_self y).trans (hlog_le.trans hCn_half)
    have hy_abs_le_one : |y| ≤ 1 := hlog_le.trans (by linarith)
    obtain ⟨hexp_lo, hexp_hi⟩ := exp_sub_one_sub_bounds hy_half
    have hexp_eq : Real.exp y = binomialBetaPrefactor p n k := Real.exp_log hA_pos
    rw [hexp_eq] at hexp_lo hexp_hi
    have hA_sub : |binomialBetaPrefactor p n k - 1| ≤ 2 * (C / (n : ℝ)) := by
      have hy2 : y ^ 2 ≤ |y| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y, hy_abs_le_one]
      have habs : |binomialBetaPrefactor p n k - 1| ≤ |y| + y ^ 2 := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le y, sq_nonneg y]
        · linarith [le_abs_self y]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (n : ℝ) * |binomialBetaPrefactor p n k - 1| ≤
          Real.sqrt (n : ℝ) * (2 * (C / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hA_sub (Real.sqrt_nonneg _)
      _ = (2 * C) / Real.sqrt (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hnR_pos.le
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
        field_simp [hnR_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rcases le_or_gt B 0 with hB | hB
    · exact Eventually.of_forall fun n => hB.trans (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop (Nat.ceil (B ^ 2))] with n hn
      have hB2 : B ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simpa only [Real.sqrt_sq hB.le] using Real.sqrt_le_sqrt hB2
  have hzero : Tendsto (fun n : ℕ => (2 * C) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  exact squeeze_zero_norm' hbound hzero

/-- `binomialBetaPrefactor p n ⌊n p⌋ → 1` as `n → ∞` for every `p ∈ (0, 1)`. -/
theorem tendsto_binomialBetaPrefactor
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ => binomialBetaPrefactor p n (Nat.floor ((n : ℝ) * p)))
      atTop (𝓝 1) := by
  have hsub :
      Tendsto
        (fun n : ℕ => binomialBetaPrefactor p n (Nat.floor ((n : ℝ) * p)) - 1)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_sqrt_mul_binomialBetaPrefactor_sub_one hp).norm)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt hn1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  simpa using hsub.add_const (1 : ℝ)

end BerryEsseen
