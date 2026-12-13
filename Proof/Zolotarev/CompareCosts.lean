module

public import Proof.Zolotarev.ExpectedCosts

@[expose] public section

/-!
Cost comparison in the original Berry–Esseen units. In this theorem
the standardized third moment and the row bounds are supplied. The
strict balance with zero charge proves positivity before changing scale.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open MeasureTheory Set

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : Rates} {p y K τ n N C z a b u ρ H : ℝ}

lemma budget_scaled (h : s.Admissible) (hμ : Noise μ) (hν : Noise ν)
    (hp : p ∈ Ioo (0:ℝ) 1) (hv : 0 < variance μ ν p)
    (hρ : massThird μ ν p = scales (p*(1-p)+variance μ ν p)*ρ)
    (hB : (1-2*(p*(1-p)))*(3/2+3*(variance μ ν p/(p*(1-p)))/8) ≤ s.B)
    (hs : s.A*scales (p*(1-p)+variance μ ν p) ≤ H*scales (p*(1-p)))
    (hb : 0 < s.expectedBudget μ ν p) :
    s.expectedBudget μ ν p ≤ H*scales (p*(1-p))*(ρ-binaryThird p) := by
  have hw := mul_pos hp.1 (sub_pos.mpr hp.2)
  have he := expected_budget hμ hν (Ioo_subset_Icc_self hp) h.positive.le
  rw [hρ] at he
  have hg := binary_growth hw (by nlinarith [sq_nonneg (p-1/2)]) hv.le hB
  have hi : s.expectedBudget μ ν p ≤
      s.A*scales (p*(1-p)+variance μ ν p)*(ρ-binaryThird p) := by
    refine he.trans ?_
    unfold binaryMass binaryThird
    linear_combination mul_le_mul_of_nonneg_left hg h.positive.le
  have hk : 0 < ρ-binaryThird p := by
    by_contra! hbad
    exact (hb.trans_le hi).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg h.positive.le (scale_nonneg _)) hbad)
  exact hi.trans (mul_le_mul_of_nonneg_right hs hk.le)

theorem comparison (h : s.Admissible) (hμ : Noise μ) (hν : Noise ν)
    (hp : p ∈ Icc s.l u) (hl : 0 < s.l) (hu : u < 1) (hy : y < s.l)
    (h₀ : ∀ᵐ u ∂μ, u ≤ p-y) (h₁ : ∀ᵐ u ∂ν, p-y ≤ 1+u)
    (hv : 0 < variance μ ν p) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hvar : variance μ ν p ≤ p*(1-p)*(τ/(1-τ)))
    (hρ : massThird μ ν p = scales (p*(1-p)+variance μ ν p)*ρ)
    (hA : s.A ≤ 99/100*scales (1-τ))
    (hB : (1-2*(p*(1-p)))*(3/2+3*(variance μ ν p/(p*(1-p)))/8) ≤ s.B)
    (hH : 99/100 ≤ H) (hK : 0 ≤ K) (hJ : (1-p)*K ≤ s.J)
    (hN : 0 < N) (hn : N ≤ n) (hC : 0 ≤ C) (hz : z ∈ Icc (-C) (1/4:ℝ))
    (hcheck : s.Check (C/(2*N*(1-u))) (1/(8*N*s.l)) (second μ) (second ν) p y) :
    s.expectedCost μ ν p + s.stairCost ν p y K + (second ν-second μ)*z/(2*n) <
      H*scales (p*(1-p))*(ρ-binaryThird p) := by
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hp.1,hp.2.trans_lt hu⟩
  have hm : 0 ≤ second μ := integral_nonneg (fun _ => sq_nonneg _)
  have hq : 0 ≤ second ν := integral_nonneg (fun _ => sq_nonneg _)
  have hc := pays_cost h hμ hν (Ioo_subset_Icc_self hp') hp.1 hy h₀ h₁ hJ
  have hs : 0 ≤ s.stairCost ν p y K := by
    have hx : 0 < clipped (s.l-y) := lt_min (sub_pos.mpr hy) (by norm_num)
    exact mul_nonneg (mul_nonneg (mul_nonneg hp'.1.le (sub_nonneg.mpr hp'.2.le)) hK)
      (integral_nonneg (fun _ => staircase_nonneg hx _))
  have hb : 0 < s.balance μ ν p y := by
    simpa [balance] using pays_charge hN hn hl hu hp hm hq hv hC
      (show (0:ℝ) ∈ Icc (-C) (1/4:ℝ) from ⟨neg_nonpos.mpr hC,by norm_num⟩) hcheck
  have hd : 0 < s.expectedBudget μ ν p := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (add_nonneg
      (expectedCost_nonneg h μ ν (Ioo_subset_Icc_self hp')) hs) hb) hc
  have he := budget_scaled h hμ hν hp' hv hρ hB (scale_factor hτ hvar hA hH) hd
  exact (add_lt_add_right (pays_charge hN hn hl hu hp hm hq hv hC hz hcheck) _).trans_le
    (hc.trans he)

end Zolotarev.Cut.Rates
