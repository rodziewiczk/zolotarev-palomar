module

public import Proof.SevenComparison

@[expose] public section

/-!
The binary inequality, fixed cut, projection certificate, scale
bootstrap, and phase argument share the public probability model.
The remaining assumptions are analytic bounds on that model.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

theorem window_of_fourier (hP : StandardizedLaw P) (hb : Beats P 7 x)
    (hρ : ρ P ≤ 2.13) {J : ℝ}
    (hc : RatesAt P (x*√7) J)
    (he : 0 ≤ surplus P (x*√7) J → Estimate P (surplus P (x*√7) J) (x*√7)) :
    SevenWindow P x := by
  have hm := standard_iff.mp hP
  have ha := above_of_beats hP hb
  have hs := hc.costs hm ha
  have hp := wide_range hm hρ
  have h₀ := first_scale hm (hp := ⟨by linarith [hp.1],by linarith [hp.2]⟩) hρ
  have h₁ := hs.start h₀.1 (by linarith [h₀.2])
  have hu := he (by linarith only [hm.excess_nonneg,h₁])
  obtain ⟨hl,hr,ht,ht',hn⟩ := bootstrap hm hρ hu hs
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩

theorem seven_of_fourier
    (tail : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
      Above P H → ρ P ≤ 2.13)
    (comparison : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
      Above P H → ρ P ≤ 2.13 → Wide P → 0 < excess P →
        ∃ J : ℝ, RatesAt P H J ∧ (0 ≤ surplus P H J → Estimate P (surplus P H J) H)) :
    optimalConstant 7 = CQ 7 := by
  apply Quarter.seven_of_window
  intro P hP x hb he
  have ha := above_of_beats hP hb
  have hρ := tail P hP _ ha
  obtain ⟨J,hc,hu⟩ := comparison P hP _ ha hρ (wide_range (standard_iff.mp hP) hρ) he
  exact window_of_fourier hP hb hρ hc hu

end Zolotarev.Seven
