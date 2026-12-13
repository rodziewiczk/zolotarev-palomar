module

public import Proof.FivePhase

@[expose] public section

/-! A purely affine interface for the final localization.
The two tests come from jumps at one and two. The initial slope 0.125
places the law in the small window. There the same tests can be used
a second time with slope 0.15. -/

noncomputable section
namespace Zolotarev.Five
open MeasureTheory Match Phase Frequency Set Real

def location (μ : Measure ℝ) (H : ℝ) := 5*p μ+H*r μ

def slope (b : Bool) : ℝ := if b then 0.07722 else 0.12771
def level (b : Bool) : ℝ := if b then 0.159820 else 0.254010

def Safe (b : Bool) (x t : ℝ) : Prop :=
  11.181*x < 0.0212 ∧ 11.181*x < 0.12771*t-0.129120 ∧
  11.181*x < level b-slope b*t

def Located (u t x : ℝ) : Prop :=
  0.34 < u ∧ u < 0.462 ∧ 0 < 5*u-t ∧ 5*u-t < 0.52 ∧
    ∃ b : Bool, Safe b x t ∧ (b = true → 0.427 < u ∧ 5*u-t < 0.36)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U N t x : ℝ} {b : Bool}

lemma phase_tight (hn : 0 ≤ N) (hs : Safe b x t) (hx : U ≤ 11.181*x)
    (hf : PhaseBound 0.125 U N t) :
    b = true ∧ N ≤ 0.12 ∧ (PhaseBound 0.150 U N t → N ≤ 0.0785) := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  obtain ⟨j,hj⟩ := near_phase (hf.small (by linarith only [h₁,hx]))
  have he := hf.tangent (by norm_num : (0:ℝ) ≤ 0.0215)
  have hc : 2 ≤ j := by
    by_contra! h
    have hq : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    have hl := mul_le_mul_of_nonneg_left (neg_le_abs ((j:ℝ)-t)) (by norm_num : (0:ℝ) ≤ 5.94)
    linarith only [he,hl,hj,hq,hn,h₂,hx]
  have hq : 2 ≤ (j:ℝ) := by exact_mod_cast hc
  have hr := mul_le_mul_of_nonneg_left (le_abs_self ((j:ℝ)-t)) (by norm_num : (0:ℝ) ≤ 5.94)
  cases b
  · simp only [level,slope,Bool.false_eq_true,ite_false] at h₃
    exfalso
    linarith only [he,hr,hj,hq,hn,h₃,hx]
  · simp only [level,slope,ite_true] at h₃
    refine ⟨rfl,?_,?_⟩
    · linarith only [hf.tangent (by norm_num : (0:ℝ) ≤ 0.013),hr,hj,hq,h₃,hx]
    · intro hg
      linarith only [hg.tangent (by norm_num : (0:ℝ) ≤ 0.013),hr,hj,hq,h₃,hx]

theorem localize (hm : Standard μ) (ha : Above μ H) (hr : ρ μ ≤ 2.13)
    (hl : Located (p μ) (location μ H) x) (hx : surplus μ H ≤ 11.181*x) :
    p μ ∈ Icc (0.427:ℝ) 0.462 ∧ H*r μ ∈ Icc (-0.36:ℝ) 0 ∧ excess μ ≤ 0.0157 := by
  obtain ⟨hp,hq,hl,hu,b,hs,hb⟩ := hl
  have hR : Seven.Preliminary μ := ⟨hp.le,by linarith⟩
  have hw : H*r μ ∈ Icc (-0.52:ℝ) 0 := by
    unfold location at hl hu
    constructor <;> linarith
  have he := small_excess hm ha hr hR (hx.trans hs.1.le)
  have hf := to_phase hm hw (last_rate hm ha hR he)
  obtain ⟨ht,hN,hfine⟩ := phase_tight (mul_nonneg (by norm_num) hm.excess_nonneg) hs hx hf
  obtain ⟨h₁,h₂⟩ := hb ht
  have hp' : p μ ∈ Icc (0.427:ℝ) 0.462 := ⟨h₁.le,hq.le⟩
  have hh := hfine (to_phase hm hw (fine_rate hm ha hp' hN))
  unfold location at h₂
  exact ⟨hp',⟨by linarith only [h₂],hw.2⟩,by linarith only [hh]⟩

end Zolotarev.Five
