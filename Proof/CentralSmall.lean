module

public import Proof.CentralIntegral

@[expose] public section

/-!
For any sequence of laws with third absolute moment o(√n),
the binary upper bound holds eventually at every threshold.
No binary upper estimate, support assumption or moment bound is used.
-/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real Filter BerryEsseen Match Phase Frequency Bridge
open scoped Topology

def margin : ℝ := tol/(2*normalScale*38048)

lemma margin_pos : 0 < margin := by
  have := normalScale_pos
  unfold margin tol
  positivity

theorem small_envelope {P : ProbabilityMeasure ℝ} {n : ℕ} (hP : StandardizedLaw P)
    (hn : 4 ≤ n) (ha : ratio P n ≤ margin) (x : ℝ) : Envelope P n x := by
  apply envelope_of_integral hP (by omega)
  apply (remainder_total hP hn x).trans
  apply (mul_le_mul_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 38048)).trans
  unfold margin
  have := normalScale_pos
  exact le_of_eq (by field_simp)

theorem small_ratio : SmallRatio := by
  intro k P x hk hs ha
  filter_upwards [hk.eventually (eventually_ge_atTop 4),
    (tendsto_order.mp ha).2 _ margin_pos] with i hn hi
  exact small_envelope (hs i) hn hi.le _

theorem small_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      ratio P n ≤ margin → ∀ x : ℝ, score P n x ≤ CQ n * ρ P := by
  filter_upwards [eventually_ge_atTop 100,almost_optimal,eventually_scale] with n hn ho hq
  intro P hP hr x
  by_contra! h
  have hb : Beats P n x := h
  have hw := window_of_envelope ho hP hb (small_envelope hP (by omega) hr x)
  exact hb.not_ge (strict_on_window hn hq hP (hb.excess_pos hP) hw).le

theorem binary_bound_of_ratio {k : ℕ → ℕ} {P : ℕ → ProbabilityMeasure ℝ}
    (hk : Tendsto k atTop atTop) (hs : ∀ i, StandardizedLaw (P i))
    (ha : Tendsto (fun i => ρ (P i) / √(k i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ x : ℝ,
      √(k i)*(closedCDF (normalizedSumLaw (P i) (k i)) x - gaussianCDF x) ≤
        CQ (k i) * thirdAbsoluteMoment (P i) := by
  filter_upwards [hk.eventually small_uniform, (tendsto_order.mp ha).2 _ margin_pos] with i h hi
  exact h _ (hs i) hi.le

theorem eventual_of_positive_ratio (large : PositiveRatio) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n :=
  eventual_of_envelope small_ratio large

end Zolotarev.Central
