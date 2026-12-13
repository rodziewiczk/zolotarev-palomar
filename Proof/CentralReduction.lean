module

public import Proof.CentralCut
public import Proof.CentralLower

@[expose] public section

/-!
The cut uses a fixed open neighborhood of the limiting triple.
A subsequence entering this neighborhood is enough, even with no rate.
-/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real Filter BerryEsseen Match Cut Bridge
open scoped Topology

theorem eventual_of_localization
    (locate : ∀ᶠ n : ℕ in atTop, ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      ∀ x : ℝ, Beats P n x → Window P x) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n := by
  filter_upwards [locate, eventually_scale, eventually_ge_atTop 100] with n hl hs hn
  exact equality hn hs hl

/-- A sequence of violations with the optimal limiting parameters cannot persist. -/
theorem no_convergent_challenge {k : ℕ → ℕ} {P : ℕ → ProbabilityMeasure ℝ} {x : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hs : ∀ i, StandardizedLaw (P i))
    (hb : ∀ i, Beats (P i) (k i) (x i))
    (hp : Tendsto (fun i => p (P i)) atTop (𝓝 peak))
    (hd : Tendsto (fun i => excess (P i)) atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 0)) : False := by
  have he : ∀ᶠ i in atTop, Window (P i) (x i) := by
    filter_upwards [hp.eventually (Ioo_mem_nhds peak_bounds.1 peak_bounds.2),
      hd.eventually (gt_mem_nhds (show (0:ℝ) < 0.004 by norm_num)),
      hx.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 0.04 by norm_num))] with i hi hd' hx'
    exact ⟨⟨hi.1.le,hi.2.le⟩,le_of_lt hd',le_of_lt hx'⟩
  obtain ⟨i, hw, hi, hsc⟩ :=
    (he.and ((hk.eventually (eventually_ge_atTop 100)).and (hk.eventually eventually_scale))).exists
  exact (hb i).not_ge (strict_on_window hi hsc (hs i) ((hb i).excess_pos (hs i)) hw).le

theorem eventual_of_limits
    (limits : ∀ (k : ℕ → ℕ) (P : ℕ → ProbabilityMeasure ℝ) (x : ℕ → ℝ),
      Tendsto k atTop atTop → (∀ i, StandardizedLaw (P i)) →
      (∀ i, Beats (P i) (k i) (x i)) →
      Tendsto (fun i => p (P i)) atTop (𝓝 peak) ∧
      Tendsto (fun i => excess (P i)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n := by
  apply eventual_of_localization
  by_contra ht
  rw [eventually_atTop] at ht
  push Not at ht
  choose k hge P hs x hb _ using ht
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨hp,hd,hx⟩ := limits k P x hk hs hb
  exact no_convergent_challenge hk hs hb hp hd hx

end Zolotarev.Central
