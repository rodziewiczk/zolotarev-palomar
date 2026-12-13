module

public import Proof.Zolotarev.FourPrices

@[expose] public section

/-!
Two-band comparison for n=4. The premises distinguish the original
majorant inequality from numerical estimates on three price integrals.
-/

noncomputable section
namespace Zolotarev.Band

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {I J : Measure Ω}
  {K F G : Ω → ℂ} {T L : Ω → ℝ} {a b c d δ : ℝ}

structure Integrals (I J : Measure Ω) (K F G : Ω → ℂ) (T L : Ω → ℝ) (d : ℝ) : Prop where
  lowF : Integrable (fun s => score (K s) (F s)) I
  lowG : Integrable (fun s => score (K s) (G s)) I
  highF : Integrable (fun s => score (K s) (F s)) J
  highG : Integrable (fun s => score (K s) (G s)) J
  gapF : Integrable (fun s => gap (K s) (F s)) J
  gapG : Integrable (fun s => gap (K s) (G s)) J
  priceI : Integrable (fun s => lowPrice d (K s) (F s) (T s)) I
  priceJ : Integrable (fun s => highPrice d (K s) (F s) (L s)) J
  budget : Integrable (fun s => allowance d (K s) (F s) (T s) (L s)) J

structure Estimates (I J : Measure Ω) (F G : Ω → ℂ) (T L : Ω → ℝ) (δ : ℝ) : Prop where
  low : ∀ᵐ s ∂I, 0 ≤ T s ∧ ‖G s-F s‖ ≤ δ*T s
  high : ∀ᵐ s ∂J, 0 ≤ L s ∧ ‖G s-F s‖ ≤ δ*T s ∧ ‖G s‖^2 ≤ ‖F s‖^2 + δ*L s

def integralScore (I J : Measure Ω) (K F : Ω → ℂ) :=
  (∫ s, score (K s) (F s) ∂I) + ∫ s, score (K s) (F s) ∂J

def integralGap (J : Measure Ω) (K F : Ω → ℂ) := 8 * ∫ s, gap (K s) (F s) ∂J

def margin (I J : Measure Ω) (K F : Ω → ℂ) (T L : Ω → ℝ) (c d : ℝ) :=
  c - 2 * (∫ s, lowPrice d (K s) (F s) (T s) ∂I) -
      2 * (∫ s, highPrice d (K s) (F s) (L s) ∂J)

def cap (J : Measure Ω) (K F : Ω → ℂ) (T L : Ω → ℝ) (d : ℝ) :=
  2 * ∫ s, allowance d (K s) (F s) (T s) (L s) ∂J

theorem retained (hi : Integrals I J K F G T L d) (he : Estimates I J F G T L δ)
    (hδ : 0 ≤ δ) (hd : δ ≤ d) (ha : a ≤ margin I J K F T L c d) :
    8 * integralScore I J K G + integralGap J K G + a*(4*δ) ≤
      8 * integralScore I J K F + integralGap J K F + 4*c*δ := by
  have h₁ := integral_mono_ae (hi.lowG.sub hi.lowF) (hi.priceI.const_mul δ) (by
    filter_upwards [he.low] with s h
    exact simple_price (K s) h.1 hδ hd h.2)
  have h₂ := integral_mono_ae (((hi.highG.sub hi.highF).add hi.gapG).sub hi.gapF)
    (hi.priceJ.const_mul δ) (by
      filter_upwards [he.high] with s h
      exact sharp_price (K s) hδ hd h.2.2)
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  rw [integral_sub hi.lowG hi.lowF,integral_const_mul] at h₁
  have hg : Integrable (fun s => score (K s) (G s) - score (K s) (F s)) J :=
    hi.highG.sub hi.highF
  have hh : Integrable (fun s => score (K s) (G s) - score (K s) (F s) + gap (K s) (G s)) J :=
    hg.add hi.gapG
  rw [integral_sub hh hi.gapF,
      integral_add hg hi.gapG,integral_sub hi.highG hi.highF,
      integral_const_mul] at h₂
  unfold integralScore integralGap
  unfold margin at ha
  linear_combination 8 * h₁ + 8 * h₂ + 4*δ * ha

theorem recover (hi : Integrals I J K F G T L d) (he : Estimates I J F G T L δ)
    (hδ : 0 ≤ δ) (hd : δ ≤ d) (hb : 0 ≤ b) (hcap : cap J K F T L d ≤ b^2) :
    (max (Real.sqrt (integralGap J K F) - b*(4*δ)) 0)^2 ≤ integralGap J K G := by
  have h₁ := hi.gapF
  have h₂ := hi.gapG
  unfold integralGap
  simp_rw [gap_loss] at h₁ h₂ ⊢
  refine integrated_loss (F := fun s => F s^2) (G := fun s => G s^2)
    (by norm_num) (by positivity) h₁ h₂ (hi.budget.const_mul (4*δ^2)) ?_ ?_
  · filter_upwards [he.high] with s hs
    exact squared_price (K s) hs.1 hd hs.2.1 hs.2.2
  · rw [integral_const_mul]
    unfold cap at hcap
    linear_combination 16*δ^2 * hcap

theorem four_band {V₀ V U : ℝ}
    (hi : Integrals I J K F G T L d) (he : Estimates I J F G T L δ)
    (hδ : 0 ≤ δ) (hd : δ ≤ d)
    (hmain : 4*c*δ ≤ V₀ + 8 * integralScore I J K G)
    (hV : V = V₀ + 8 * integralScore I J K F)
    (hU : U = V + integralGap J K F)
    (ha : a ≤ margin I J K F T L c d) (hb : 0 ≤ b) (hcap : cap J K F T L d ≤ b^2) :
    a*(4*δ) + (max (Real.sqrt (U-V) - b*(4*δ)) 0)^2 ≤ U := by
  have h₁ := retained hi he hδ hd ha
  have h₂ := recover hi he hδ hd hb hcap
  rw [show U - V = integralGap J K F by linarith]
  linarith

end Zolotarev.Band
