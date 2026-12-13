module

public import Proof.SevenProjection
public import Proof.SevenCombined

@[expose] public section

/-!
Combined reduction with the original power input. The projection data
and the four analytic enclosures are needed only on the broad domain.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

open NormalProjection
open scoped RealInnerProductSpace

def ProjectionData (p u U : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (e₀ e₁ f g : E) (A B T γ : ℝ),
    Frame e₀ e₁ ∧ Normal e₀ e₁ g ((u-1/3)/√(time7 p)) ∧
    ⟪f,e₀⟫=A ∧ ⟪f,e₁⟫=√(time7 p)*B ∧ 0 ≤ γ ∧
    2*(‖f‖^2-A^2-(√(time7 p)*B)^2) ≤ γ^2 ∧
    U ≤ 7*√7*(⟪f,g⟫-T) ∧ Approx p A B T γ

lemma ProjectionData.estimate {μ : Measure ℝ} {H U : ℝ}
    (h : ProjectionData (p μ) (-(H*r μ)) U) (hp : Wide μ) (hu : 0 ≤ U) :
    Estimate μ U H := by
  obtain ⟨E,i,j,e₀,e₁,f,g,A,B,T,γ,he,hg,ha,hb,hγ,hf,hU,hh⟩ := h
  exact ⟨γ,hh.radius,hh.projected hp he hg ha hb hγ hf hU hu⟩

theorem seven_of_projection
    (tail : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
      Above P H → ρ P ≤ 2.13)
    (compare : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
      Above P H → ρ P ≤ 2.13 → Wide P → 0 < excess P →
        ∃ J : ℝ, RatesAt P H J ∧ ProjectionData (p P) (-(H*r P)) (surplus P H J)) :
    optimalConstant 7 = CQ 7 := by
  apply seven_of_fourier tail
  intro P hP H ha hρ hp he
  obtain ⟨J,hc,hu⟩ := compare P hP H ha hρ hp he
  exact ⟨J,hc,hu.estimate hp⟩

end Zolotarev.Seven
