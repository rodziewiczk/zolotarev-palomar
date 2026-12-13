module

public import Proof.Zolotarev.SafeCoupling

@[expose] public section

/-!
The product model with the half-open interval packing estimate.
The same coupling works simultaneously for every n and every cut
position for which the two marginal bounds hold.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

structure Packed (γ : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) (τ : ℝ) : Prop where
  prob : IsProbabilityMeasure γ
  left : MeasurePreserving Prod.fst γ μ
  right : MeasurePreserving Prod.snd γ ν
  moments : ∀ n : ℕ, Hyp (sampleLaw n γ) (coord n) (second μ) (second ν)
  ordered : ∀ {η : ℝ}, (∀ᵐ u ∂μ, u ≤ η) → (∀ᵐ u ∂ν, η ≤ 1+u) →
    ∀ n : ℕ, ∀ᵐ ω ∂sampleLaw n γ, Ordered (coord n) η ω
  intervals : ∀ {η : ℝ}, (∀ᵐ u ∂μ, u ≤ η) → (∀ᵐ u ∂ν, η ≤ 1+u) →
    ∀ (n : ℕ) (z : ℝ), ∑ i, (∫ ω, window z (1/2) (D (coord n) η i ω) ∂sampleLaw n γ) ≤ fee τ
  overshoot_le : ∀ {η : ℝ}, (∀ᵐ u ∂μ, u ≤ η) → (∀ᵐ u ∂ν, η ≤ 1+u) →
    ∀ (n : ℕ) (t x : ℝ), 0 < x → x ≤ η → x ≤ 1/4 →
      (∫ ω, overshoot (coord n) η t ω ∂sampleLaw n γ) ≤ fee τ * ∫ u, staircase x u ∂ν

variable {p τ : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem packed_model (hp : p ∈ Ioo (0:ℝ) 1) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hi : Integrable (fun u => u^2) μ) (hj : Integrable (fun u => u^2) ν)
    (hm : (∫ u, u ∂μ) = 0) (hn : (∫ u, u ∂ν) = 0)
    (hv : (1-p)*second μ+p*second ν ≤ p*(1-p)*(τ/(1-τ))) :
    ∃ γ : Measure (ℝ × ℝ), Packed γ μ ν τ := by
  obtain ⟨a,b,ha,hb,hab,hs,ht⟩ := thresholds hp hτ
    (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)) hv
  obtain ⟨γ,hγ,hu,hv,he⟩ := safe_coupling ha hb (fee_pos hτ) hi hj hm hn hs ht
  have hc (n : ℕ) (i : Fin n) : MeasurePreserving (coord n i) (sampleLaw n γ) γ :=
    measurePreserving_eval (fun _ : Fin n => γ) i
  have hd (n : ℕ) (i : Fin n) : 1 ≤ fee τ * (∫ ω, safe a b (coord n i ω) ∂sampleLaw n γ) := by
    have hh := integral_map (f := safe a b) (hc n i).aemeasurable
      (measurable_safe a b).aestronglyMeasurable
    rw [(hc n i).map_eq] at hh
    rwa [← hh]
  have hw (n : ℕ) := sample_hyp n hu hv hi hj hm hn
  have hp' : 0 < fee τ := lt_trans zero_lt_one (fee_pos hτ)
  have hg (n : ℕ) {η : ℝ} (h₀ : ∀ᵐ u ∂μ, u ≤ η) (h₁ : ∀ᵐ u ∂ν, η ≤ 1+u) :=
    (hw n).packing (sample_ordered n hu hv h₀ h₁) (show a+b=1-1/2 by linarith) hp' (hd n)
  refine ⟨γ,hγ,hu,hv,hw,fun h₀ h₁ n => sample_ordered n hu hv h₀ h₁,
    fun h₀ h₁ n => hg n h₀ h₁,?_⟩
  intro η h₀ h₁ n t x hx hη hx'
  exact (hw n).overshoot_bound (fun i => hv.comp (hc n i)) hj hx hη
    (show 2*x ≤ 1/2 by linarith) hp' (hg n h₀ h₁) t

end Zolotarev.Cut
