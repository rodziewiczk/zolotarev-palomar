module

public import Proof.Zolotarev.BellCosts

@[expose] public section

/-!
The full Gaussian part of the cut comparison. The conclusion compares
the stopped cut against a deterministic variance. Both variance and
quadratic-charge hypotheses pertain to the original stopped cut.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]

variable {s : Rates} {p V E M : ℝ}

def distanceCap (V R : ℝ) := √(1/4+V)+√(V+R^2)

namespace Hyp
variable (h : Hyp μ U s₀ s₁)
include h

theorem gaussian (hr : Recovery F r v m R S) (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (h₀ : Noise ν₀) (h₁ : Noise ν₁) (h₁' : ∀ᵐ u ∂ν₁, -1 ≤ u)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁)
    (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1) (hp : (k:ℝ)+γ=n*p)
    (hp' : p ∈ Icc (0:ℝ) 1) (hs : n*variance ν₀ ν₁ p ≤ S)
    (hM : (∫ ω, |(L U η t ω:ℝ)-n*p| ∂μ) ≤ M)
    (hc : s.Cover n p m M ν₀ ν₁) :
    (selected F U η t r v μ-heat F r v (v+n*variance ν₀ ν₁ p) 0)/n ≤
      s.expectedCost ν₀ ν₁ p + (second ν₁-second ν₀)*charge U μ η t r v k γ/(2*n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := h.rounded_taylor hr.bell ho h₀ h₁ hl hu t r hr.vpos hk hγ
  rw [hp] at he
  have hi := h.reference_bound hr (show Price ν₀ (cube ν₀/6) from ⟨h₀,Or.inl rfl⟩)
    (show Price ν₁ (reduced ν₁) from ⟨h₁,Or.inr ⟨rfl,h₁'⟩⟩) hl hu hk hγ hp hs
  have hj := Rates.covered hc hp' h₁ hn
  have h₀' : 0 ≤ cube ν₀ := integral_nonneg (fun _ => by positivity)
  have h₂' : 0 ≤ cube ν₁ := integral_nonneg (fun _ => by positivity)
  have hq := mul_le_mul_of_nonneg_right hM (add_nonneg h₀' h₂')
  rw [div_le_iff₀ hn,add_mul,show (second ν₁-second ν₀)*charge U μ η t r v k γ/(2*n)*n =
    (second ν₁-second ν₀)*charge U μ η t r v k γ/2 by field_simp]
  linarith

theorem gaussian_bound (hr : Recovery F r v m R S) (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (h₀ : Noise ν₀) (h₁ : Noise ν₁) (h₁' : ∀ᵐ u ∂ν₁, -1 ≤ u)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁)
    (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1) (hp : (k:ℝ)+γ=n*p)
    (hp' : p ∈ Icc (0:ℝ) 1) (hs : n*variance ν₀ ν₁ p ≤ S)
    (hη : η ∈ Icc (1/10:ℝ) (9/10)) (ht : t=n*p+r) (hz : t+1/2-η ∈ Icc (0:ℝ) n)
    (hV : varianceAt U μ η t ≤ V) (hE : η ≤ E) (hRE : 1/2 ≤ R+E)
    (hd : |r+1/2-η| ≤ R) (hc : s.Cover n p m (distanceCap V R) ν₀ ν₁) :
    ∃ z ∈ Icc (-c₀ V R E m) (1/4:ℝ),
    (selected F U η t r v μ-heat F r v (v+n*variance ν₀ ν₁ p) 0)/n ≤
      s.expectedCost ν₀ ν₁ p + (second ν₁-second ν₀)*z/(2*n) := by
  have hR : 0 < R := by linarith [hr.radius]
  have hM := h.mean_distance ho hz hV hR (z := n*p)
    (by rw [show t+1/2-η-n*p = r+1/2-η by linarith]; exact hd)
  exact ⟨charge U μ η t r v k γ,h.quadratic_charge ho hk hγ hη (by rw [hp,ht]) hz
    hr.positive hr.floor hV hR hr.position hE hRE,
    h.gaussian hr ho h₀ h₁ h₁' hl hu hk hγ hp hp' hs hM hc⟩

end Hyp
end Zolotarev.Cut
