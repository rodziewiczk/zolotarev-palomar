module

public import Proof.ShortScale
public import Proof.SevenThreshold

@[expose] public section

/-! Any nonnegative surplus must fall in the part of the continuous
domain marked by the interpolation test. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Seven.Comparison (sampleSize A)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} {H c : ℝ}

theorem locate {m : Model} {g : Grid.Tests} (hg : g.model = m)
    (he : m.n = sampleSize d) (hc : 0.395 ≤ c)
    (hm : Standard μ) (hr : ρ μ ≤ 2.13) (hb : Small.Above d c μ H)
    (hu : 0 ≤ Small.room d c μ H)
    (ha : Seven.Wide μ → A d (period μ) + quadratic m (p μ) ≤ c*B μ/√(m.n))
    (hs : Grid.Covers g 917504 5636096 0 ((m.n+4)*Grid.unit)) :
    0 ≤ net m (p μ) (position m μ H) ∧
    Small.room d c μ H ≤ √(m.n)*net m (p μ) (position m μ H) ∧
    Grid.Located g (p μ) (position m μ H) := by
  have hp := Seven.wide_range hm hr
  have hn : (0:ℝ) < m.n := by linarith [(size_bounds m).1]
  have hz : Small.room d c μ H ≤ √(m.n)*net m (p μ) (position m μ H) := by
    apply le_of_mul_le_mul_left _ hn
    rw [Small.room,← he,← mul_assoc]
    exact actual_at m d he hm H (ha hp)
  have hv := nonneg_of_mul_nonneg_right (hu.trans hz) (by positivity)
  have h₀ : 0.395*ρ μ < √(m.n)*((iid μ m.n).real {x | S x ≤ H}-gaussianCDF (H/√(m.n))) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right hc (by linarith [rho_min hm] : 0 ≤ ρ μ)).trans_lt hb
  obtain ⟨ht,hw⟩ := initial_range m hm h₀
  refine ⟨hv,hz,hs _ ?_ _ ?_ ?_⟩
  · norm_num [Grid.point,Grid.unit]
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · rw [show Grid.time 0 = -3 by norm_num [Grid.time,Grid.point],
      show Grid.time ((m.n+4)*Grid.unit) = m.n+1 by
        norm_num [Grid.time,Grid.point,Grid.unit]; ring]
    exact ht
  · exact Or.inr (by rw [hg,position,add_sub_cancel_left]; exact hw)

end Zolotarev.Short
