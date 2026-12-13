module

public import Proof.CentralFold

@[expose] public section

/-! Only the positive part of the Fourier remainder needs to vanish.
In particular the threshold may oscillate or escape to infinity. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real Filter BerryEsseen Match Phase Frequency Bridge
open scoped Topology

def remainder (μ : Measure ℝ) (n : ℕ) (x u : ℝ) :=
  max (spectrum μ n x u - lead μ x u) 0

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ProbabilityMeasure ℝ} {n : ℕ}

lemma remainder_int (hm : Standard μ) (hn : 0 < n) (x : ℝ) :
    IntegrableOn (remainder μ n x) (Ioi 0) :=
  ((spectrum_data hm hn x).1.sub (lead_int μ x)).pos_part

lemma score_le (hP : StandardizedLaw P) (hn : 0 < n) (x : ℝ) :
    score P n x / ρ P ≤ ∫ u in Ioi (0:ℝ), spectrum P n x u := by
  have hm := standard_iff.mp hP
  have hr : 0 < ρ P := zero_lt_one.trans_le (rho_ge_one hm)
  have he := closedCDF_normalizedSumLaw_raw P n hn (x*√n)
  rw [mul_div_cancel_right₀ _ (by positivity)] at he
  rw [score,he,(spectrum_data hm hn x).2,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (Fourier.majorization hm n (x*√n) (length_pos hm)) le_rfl)
    (by positivity)

lemma envelope_of_integral (hP : StandardizedLaw P) (hn : 0 < n) (x : ℝ)
    (he : (∫ u in Ioi (0:ℝ), remainder P n x u) ≤ tol/(2*normalScale)) :
    Envelope P n x := by
  have hm := standard_iff.mp hP
  have hr : 0 < ρ P := zero_lt_one.trans_le (rho_ge_one hm)
  have hs := normalScale_pos
  have hi := (spectrum_data hm hn x).1
  have hl := lead_int P x
  have h : (∫ u in Ioi (0:ℝ), spectrum P n x u) - (∫ u in Ioi (0:ℝ), lead P x u) ≤
      tol/(2*normalScale) := by
    rw [← integral_sub hi hl]
    exact (integral_mono (hi.sub hl) (remainder_int hm hn x)
      (fun _ => le_max_left _ _)).trans he
  rw [le_div_iff₀ (by positivity)] at h
  have hh := mul_le_mul_of_nonneg_right h hr.le
  have hx := (div_le_iff₀ hr).mp (score_le hP hn x)
  rw [Envelope,← lead_eq hm x]
  linarith only [hh,mul_le_mul_of_nonneg_left hx hs.le]

theorem envelope_limit {k : ℕ → ℕ} {Q : ℕ → ProbabilityMeasure ℝ} {x : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hs : ∀ i, StandardizedLaw (Q i))
    {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0))
    (hb : ∀ᶠ i in atTop, ∀ u : ℝ, 0 < u → remainder (Q i) (k i) (x i) u ≤ g u)
    (hl : ∀ u : ℝ, 0 < u →
      Tendsto (fun i => remainder (Q i) (k i) (x i) u) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Envelope (Q i) (k i) (x i) := by
  have hn := hk.eventually (eventually_gt_atTop 0)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun i => remainder (Q i) (k i) (x i)) (f := fun _ => 0)
    (μ := volume.restrict (Ioi 0)) g
    (by filter_upwards [hn] with i h
        exact (remainder_int (standard_iff.mp (hs i)) h _).aestronglyMeasurable)
    (by filter_upwards [hb] with i h
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ remainder _ _ _ _ from le_max_right _ _)]
        exact h u hu)
    hi (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
           exact hl u hu)
  rw [integral_zero] at ht
  have ha : 0 < tol/(2*normalScale) := by
    have := normalScale_pos
    unfold tol
    positivity
  filter_upwards [hn,(tendsto_order.mp ht).2 _ ha] with i h h'
  exact envelope_of_integral (hs i) h _ h'.le

end Zolotarev.Central
