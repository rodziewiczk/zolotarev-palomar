module

public import Proof.SevenFees

@[expose] public section

/-!
Bootstrap of the three cutoff scales at seven. All thresholds are
derived before the corresponding stronger comparison is invoked.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

def Wide (μ : Measure ℝ) : Prop := p μ ∈ Icc (14/100:ℝ) (86/100)

def Preliminary (μ : Measure ℝ) : Prop := p μ ∈ Icc (0.34:ℝ) 0.48

def Estimate (μ : Measure ℝ) (U H : ℝ) : Prop :=
  ∃ γ : ℝ, γ^2 * denom ≤ raw (p μ) 0 - 10000 ∧ Envelope (p μ) (-(H*r μ)) γ U

structure Costs (μ : Measure ℝ) (U H : ℝ) : Prop where
  start : Valid μ 0.94 → costScale μ 0.94 ≤ 3.14 → 0.008*(7*excess μ) ≤ U
  step : Valid μ 0.94 → costScale μ 0.94 ≤ 2.7 → 0.016*(7*excess μ) ≤ U
  next : Valid μ 0.94 → costScale μ 0.94 ≤ 2.4 → 0.032*(7*excess μ) ≤ U
  mid : Preliminary μ → excess μ ≤ 0.15 → Valid μ 0.77 → costScale μ 0.77 ≤ 2.23 →
    0.080*(7*excess μ) ≤ U
  last : Preliminary μ → excess μ ≤ 0.06 → Valid μ 0.74 → costScale μ 0.74 ≤ 2.156 →
    0.155*(7*excess μ)+slack7 μ H 0.74 ≤ U

variable (hm : Standard μ)
include hm

theorem wide_range (hρ : ρ μ ≤ 2.13) : Wide μ := by
  have he : B μ ≤ 2.13 := by
    have hh := hm.excess_nonneg
    unfold excess at hh
    linarith
  have hr : 0.347 ≤ r μ := by
    by_contra! h
    have h₀ := mul_le_mul_of_nonneg_right he hm.r_pos.le
    rw [binary_identity hm] at h₀
    nlinarith [hm.r_sq,hm.r_pos,congrArg (fun x : ℝ => x^2) hm.p_add_q]
  have hq := hm.r_sq
  rw [show q μ=1-p μ by linarith [hm.p_add_q]] at hq
  have hh : (p μ-1/2)^2 ≤ (0.36:ℝ)^2 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (p μ-0.14),sq_nonneg (p μ-0.86)]

theorem bootstrap (hρ : ρ μ ≤ 2.13) (he : Estimate μ U H) (hc : Costs μ U H) :
    0.42 < p μ ∧ p μ < 0.471 ∧ 0 < -(H*r μ) ∧ -(H*r μ) < 0.55 ∧ 7*excess μ < 0.11 := by
  have hp := wide_range hm hρ
  have hp' : p μ ∈ Icc (0.14:ℝ) 0.86 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  obtain ⟨h₀,h₁⟩ := first_scale hm hp' hρ
  have h₂ := hc.start h₀ (by linarith)
  have hn : 0 ≤ 7*excess μ := mul_nonneg (by norm_num) hm.excess_nonneg
  obtain ⟨γ,hg,hw⟩ := he
  have ha : Upper (p μ) (-(H*r μ)) γ U := ⟨hp,hg,by linarith only [hn,h₂],hw⟩
  obtain ⟨hq,hz,hu⟩ := ha.coarse
  have hR : Preliminary μ := ⟨hq.1.le,by linarith [hq.2]⟩
  have hd := period_bound hm hR
  have h₃ := hc.step h₀ (by unfold costScale; linarith only [hu,h₂,hd])
  have h₄ := hc.next h₀ (by unfold costScale; linarith only [hu,h₃,hd])
  have h₅ : excess μ ≤ 0.15 := by linarith only [hu,h₄]
  have h₆ := second_scale hm hR h₅
  have h₇ := hc.mid hR h₅ h₆.1 h₆.2
  have h₈ : excess μ ≤ 0.06 := by linarith only [hu,h₇]
  have h₉ := hc.last hR h₈ (final_scale hm hR h₈).1
    (by unfold costScale; linarith only [h₈,hd])
  exact ha.tight hn (to_phase hm ⟨by linarith [hz.2],by linarith [hz.1]⟩ h₉)

end Zolotarev.Seven
