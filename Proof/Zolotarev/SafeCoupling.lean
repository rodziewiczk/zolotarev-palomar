module

public import Proof.Zolotarev.PairEvents

@[expose] public section

/-!
Selecting the thresholds and building a coupling for interval packing.
No continuity or non-degeneracy of the marginal laws is required.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {p τ s₀ s₁ a b K : ℝ} {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma weighted_roots (p : ℝ) (hs : 0 ≤ s₀) (ht : 0 ≤ s₁) :
    p*(1-p)*(Real.sqrt s₀+Real.sqrt s₁)^2 ≤ (1-p)*s₀+p*s₁ := by
  linear_combination
    sq_nonneg ((1-p)*Real.sqrt s₀ - p*Real.sqrt s₁)
    + (1-p) * Real.sq_sqrt hs + p * Real.sq_sqrt ht

def fee (τ : ℝ) := (1+3*τ)/(1-τ)

lemma fee_sub (hτ : τ < 1) : fee τ - 1 = 4*τ/(1-τ) := by
  unfold fee
  have hh : 0 < 1-τ := by linarith
  field_simp
  ring

lemma fee_pos (hτ : τ ∈ Ioo (0:ℝ) 1) : 1 < fee τ := by
  rw [← sub_pos,fee_sub hτ.2]
  exact div_pos (mul_pos (by norm_num) hτ.1) (sub_pos.mpr hτ.2)

lemma thresholds (hp : p ∈ Ioo (0:ℝ) 1) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hs : 0 ≤ s₀) (ht : 0 ≤ s₁) (hv : (1-p)*s₀+p*s₁ ≤ p*(1-p)*(τ/(1-τ))) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1/2 ∧
      s₀ ≤ (fee τ-1)*a^2 ∧ s₁ ≤ (fee τ-1)*b^2 := by
  have hu := le_of_mul_le_mul_left ((weighted_roots p hs ht).trans hv)
    (mul_pos hp.1 (sub_pos.mpr hp.2))
  let r := Real.sqrt (fee τ-1)
  have he : 0 < fee τ-1 := sub_pos.mpr (fee_pos hτ)
  have hr : 0 < r := Real.sqrt_pos.mpr he
  have hq : r^2 = fee τ-1 := Real.sq_sqrt he.le
  have hb : Real.sqrt s₀ + Real.sqrt s₁ ≤ r/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,hq,fee_sub hτ.2]
    exact hu.trans (by ring_nf; exact le_rfl)
  let a := Real.sqrt s₀/r
  let b := 1/2-a
  have ha : Real.sqrt s₀ = a*r := (div_mul_cancel₀ _ hr.ne').symm
  have hd : Real.sqrt s₁ ≤ b*r := by unfold b; linarith
  have hb' : 0 ≤ b := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans hd) hr
  refine ⟨a,b,div_nonneg (Real.sqrt_nonneg _) hr.le,hb',by unfold b; ring,?_,?_⟩
  · rw [← hq,← mul_pow,mul_comm,← ha,Real.sq_sqrt hs]
  · rw [← hq,← mul_pow,mul_comm]
    exact (Real.sq_sqrt ht).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2)

theorem safe_coupling (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 < K)
    (hi : Integrable (fun u => u^2) μ) (hj : Integrable (fun u => u^2) ν)
    (hm : (∫ u, u ∂μ) = 0) (hn : (∫ u, u ∂ν) = 0)
    (hs : second μ ≤ (K-1)*a^2) (ht : second ν ≤ (K-1)*b^2) :
    ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ MeasurePreserving Prod.fst γ μ ∧
      MeasurePreserving Prod.snd γ ν ∧ 1 ≤ K*(∫ u, safe a b u ∂γ) := by
  let c := ENNReal.ofReal (1/K)
  have hK' : 0 < K := by linarith
  have hc : c ∈ Ioo (0:ENNReal) 1 :=
    ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_one.mpr
      (by rw [div_lt_iff₀ hK']; simpa)⟩
  have he : c ≤ μ (Iic a) := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    ((div_le_iff₀' hK').mpr (upper_mass ha hK.le hi hm hs))
  have hf : c ≤ ν (Ici (-b)) := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr
    ((div_le_iff₀' hK').mpr (lower_mass hb hK.le hj hn ht))
  obtain ⟨γ,hγ,hu,hv,hw⟩ := couple_events hc measurableSet_Iic measurableSet_Ici he hf
  refine ⟨γ,hγ,hu,hv,?_⟩
  have hi' : safe a b = ((Iic a) ×ˢ (Ici (-b))).indicator (1 : ℝ × ℝ → ℝ) := by
    funext u
    simp [safe,indicator]
  rw [hi',integral_indicator_one (measurableSet_Iic.prod measurableSet_Ici)]
  exact (div_le_iff₀' hK').mp
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top γ _)).mp hw)

end Zolotarev.Cut
