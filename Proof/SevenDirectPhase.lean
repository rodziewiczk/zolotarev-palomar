module

public import Proof.SevenThreshold

@[expose] public section

/-!
Only the dichotomy j ≤ 2 or j ≥ 3 is needed. The same supporting
line in the second case enforces both the small window and the excess
budget. The previous five-rate argument applies without a projection.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open Frequency MeasureTheory ProbabilityTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y t : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

lemma phase_tight {b : Bool} {N : ℝ} (hn : 0 ≤ N)
    (hs : Grid.Safe Grid.sevenTests b x t) (hx : U ≤ 18.521*x)
    (hf : PhaseBound U N t) : b = true ∧ N < 0.11 := by
  have h₁ : 18.521*x < 0.03302 := by
    have hh := hs.1
    norm_num [Grid.sevenTests] at hh
    linarith
  have h₂ : 18.521*x < 0.100625*t-0.202001 := by
    have hh := hs.2.1
    norm_num [Grid.sevenTests] at hh
    linarith
  have h₃ := hs.2.2
  obtain ⟨j,hj⟩ := near_phase (hf.small (by linarith only [h₁,hx]))
  have he := hf.tangent (by norm_num : (0:ℝ) ≤ 0.0175)
  have hc : 3 ≤ j := by
    by_contra! h
    have hq : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
    have hl := mul_le_mul_of_nonneg_left (neg_le_abs ((j:ℝ)-t)) (by norm_num : (0:ℝ) ≤ 5.75)
    linarith only [he,hl,hj,hq,hn,h₂,hx]
  have hq : 3 ≤ (j:ℝ) := by exact_mod_cast hc
  have hr := mul_le_mul_of_nonneg_left (le_abs_self ((j:ℝ)-t)) (by norm_num : (0:ℝ) ≤ 5.75)
  cases b
  · norm_num [Grid.sevenTests] at h₃
    exfalso
    linarith only [he,hr,hj,hq,hn,h₃,hx]
  · norm_num [Grid.sevenTests] at h₃
    exact ⟨rfl,by linarith only [he,hr,hj,hq,h₃,hx]⟩

lemma direct_bootstrap (hm : Standard μ) (ha : Above μ H) (hρ : ρ μ ≤ 2.13)
    (hc : Costs μ U H) (hU : U ≤ 7*√7*net atSeven (p μ) (location μ H)) :
    0.42 < p μ ∧ p μ < 0.471 ∧ 0 < -(H*r μ) ∧ -(H*r μ) < 0.55 ∧ 7*excess μ < 0.11 := by
  have hp := wide_range hm hρ
  have hp' : p μ ∈ band := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  obtain ⟨h₀,h₁⟩ := first_scale hm hp' hρ
  have h₂ := hc.start h₀ (by linarith)
  have hn : 0 ≤ 7*excess μ := mul_nonneg (by norm_num) hm.excess_nonneg
  have hv : 0 ≤ net atSeven (p μ) (location μ H) := by
    exact nonneg_of_mul_nonneg_right (by linarith only [h₂,hU,hn] :
      0 ≤ 7*√7*net atSeven (p μ) (location μ H)) (by positivity)
  have hm' : 7*√(7:ℝ) ≤ 18.521 := by
    have hs : √(7:ℝ) ≤ 2.6458 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  have hv' := hU.trans (mul_le_mul_of_nonneg_right hm' hv)
  obtain ⟨hl,hr,ht,ht',b,hb,hb'⟩ := Grid.locate hp' (within hm ha hp) hv
  change Grid.Safe Grid.sevenTests b (net atSeven (p μ) (location μ H)) (location μ H) at hb
  norm_num [Grid.sevenTests,atSeven] at hr ht ht' hb'
  have hu : U < 0.03302 := by
    have he := hb.1
    norm_num [Grid.sevenTests] at he
    linarith only [he,hv']
  have hR : Preliminary μ := ⟨hl.le,by linarith only [hr]⟩
  have hd := period_bound hm hR
  have h₃ := hc.step h₀ (by unfold costScale; linarith only [hu,h₂,hd])
  have h₄ := hc.next h₀ (by unfold costScale; linarith only [hu,h₃,hd])
  have h₅ : excess μ ≤ 0.15 := by linarith only [hu,h₄]
  have h₆ := second_scale hm hR h₅
  have h₇ := hc.mid hR h₅ h₆.1 h₆.2
  have h₈ : excess μ ≤ 0.06 := by linarith only [hu,h₇]
  have h₉ := hc.last hR h₈ (final_scale hm hR h₈).1
    (by unfold costScale; linarith only [h₈,hd])
  have hz : H*r μ ∈ Icc (-0.57:ℝ) 0 := by
    rw [location] at ht ht'
    constructor <;> linarith only [ht,ht']
  have hf : PhaseBound U (7*excess μ) (location μ H) := by
    simpa only [location,sub_neg_eq_add] using to_phase hm hz h₉
  obtain ⟨he,hN⟩ := phase_tight hn hb hv' hf
  obtain ⟨hq,hw⟩ := hb' he
  rw [location] at ht hw
  exact ⟨by linarith only [hq],by linarith only [hr],by linarith only [ht],by linarith only [hw],hN⟩

end Zolotarev.Seven.Direct
