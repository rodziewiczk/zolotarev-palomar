module

public import Proof.Zolotarev.JointBoxes

@[expose] public section

/-!
Localization for four observations, conditional on the preliminary
domain, the Fourier majorization, price bounds and joint certificates.
-/

noncomputable section
namespace Zolotarev.Band

open Set MeasureTheory Match

lemma score_order (μ : Measure ℝ) (K : ℝ → ℂ) (c Φ : ℝ) :
    V μ K c Φ ≤ U μ K c Φ := by
  apply le_add_of_nonneg_right
  unfold integralGap
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro s
  change 0 ≤ gap (K s) (F μ s)
  rw [gap_loss]
  exact loss_nonneg _ _

structure Prices (μ : Measure ℝ) (K : ℝ → ℂ) (c d a b : ℝ) : Prop where
  integrals : Integrals lower upper K (F μ) (G μ) (T μ) (L μ) d
  margin_le : a ≤ margin lower upper K (F μ) (T μ) (L μ) c d
  cap_ge : cap upper K (F μ) (T μ) (L μ) d ≤ b^2

theorem four_localize {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)
    {K : ℝ → ℂ} {Φ H : ℝ}
    (hp : p μ ∈ Icc (0.324:ℝ) 0.49) (hu : -(H*r μ) ∈ Icc (0:ℝ) 0.58)
    (hd : excess μ ≤ 0.11)
    (hbad : 0.39508*ρ μ ≤ 2*((Phase.iid μ 4).real {x | Phase.S x ≤ H} - Φ))
    (hmain : (Phase.iid μ 4).real {x | Phase.S x ≤ H} ≤ 1/2 + integralScore lower upper K (G μ))
    (h₁ : Prices μ K 0.39508 0.11 0.10 1.09)
    (h₂ : p μ ∈ Icc (0.35:ℝ) 0.39 → excess μ ≤ 0.055 →
      Prices μ K 0.39508 0.055 0.126 1.01)
    (hc : Joint.First (U μ K 0.39508 Φ) (V μ K 0.39508 Φ) (p μ) (-(H*r μ)))
    (hc' : Joint.Second (U μ K 0.39508 Φ) (V μ K 0.39508 Φ) (p μ) (-(H*r μ))) :
    p μ ∈ Ioo (0.355:ℝ) 0.365 ∧ H*r μ ∈ Ioo (-0.45:ℝ) (-0.40) ∧ excess μ < 0.01 := by
  have he := score_order μ K 0.39508 Φ
  have h₀ : 0 ≤ 4*excess μ := mul_nonneg (by norm_num) hm.excess_nonneg
  have hs := four_model hm hp hd h₁.integrals hd hbad hmain h₁.margin_le
    (by norm_num : (0:ℝ) ≤ 1.09) h₁.cap_ge
  obtain ⟨hp',hx⟩ := hc.bound hp hu he h₀ hs
  have hd' : excess μ ≤ 0.055 := by linarith
  have h₂' := h₂ ⟨hp'.1.le,hp'.2.le⟩ hd'
  have ht := four_model hm hp hd h₂'.integrals hd' hbad hmain h₂'.margin_le
    (by norm_num : (0:ℝ) ≤ 1.01) h₂'.cap_ge
  obtain ⟨h₃,h₄,h₅⟩ := hc'.bound ⟨hp'.1.le,hp'.2.le⟩ hu he h₀ ht
  exact ⟨h₃,⟨by linarith [h₄.2],by linarith [h₄.1]⟩,by linarith⟩

end Zolotarev.Band
