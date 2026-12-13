module

public import Proof.SevenTighten

@[expose] public section

/-! Specialization of the phase inequality to the seven-summand window. -/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

lemma b_upper : bUpper 7 ≤ 5.65 := by
  have he : √(Mmax 7) ≤ 1.447 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [Mmax]⟩
  have hh := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 3
  have hk := mul_le_mul pi_lt_d4.le he (sqrt_nonneg _) (by norm_num)
  rw [bUpper,Nat.cast_ofNat]
  linarith only [hh,hk]

variable (hm : Standard μ)
include hm

lemma c_lower (hz : H*r μ ∈ Icc (-0.57:ℝ) 0) : 0.102 ≤ cFee μ 7 H := by
  have hr := hm.r_pos
  have hv : r μ ^ 2 ≤ 1/4 := by nlinarith [radius_le hm]
  have hi : 0 < M μ 7 H := by unfold M; positivity
  have hb := budget_pos (z := H*r μ) hi
    (show (H*r μ)^2 ≤ M μ 7 H from le_add_of_nonneg_left (by positivity))
  have hu : M μ 7 H ≤ 2.0749 := by
    rw [M,Nat.cast_ofNat]
    nlinarith [hz.1,hz.2]
  have hs : √(M μ 7 H) ≤ 1.441 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have ht : (H*r μ)^2 + (H*r μ)/4 ≤ 0.57^2-0.57/4 := by nlinarith [hz.1,hz.2]
  have hk : budget (M μ 7 H) (H*r μ) ≤ 2.293 := by
    unfold budget
    generalize √(M μ 7 H) = z at hs ⊢
    rw [M,Nat.cast_ofNat]
    linarith
  have hπ := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  have ht' := mul_le_mul hπ hk hb.le (sq_nonneg _)
  have hn : (2.645:ℝ) ≤ √7 := le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  rw [cFee,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [ht',hn]

lemma period_bound (hp : p μ ∈ Icc (0.34:ℝ) 0.48) :
    period μ ≤ 2.1115 := by
  have he : 0.34*0.66 ≤ r μ^2 := by
    rw [hm.r_sq,show q μ = 1-p μ by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hl : 0.4737 ≤ r μ := by nlinarith [hm.r_pos]
  rw [period,div_le_iff₀ hm.r_pos]
  linarith

def slack7 (μ : Measure ℝ) (H lam : ℝ) :=
  7*√7*((∫ x, majorant ((H-S x)/costScale μ lam) ∂iid μ 7) - (iid μ 7).real {x | S x ≤ H})

theorem to_phase (hz : H*r μ ∈ Icc (-0.57:ℝ) 0)
    (hu : 0.155*(7*excess μ)+slack7 μ H 0.74 ≤ U) :
    PhaseBound U (7*excess μ) (7*p μ-(-(H*r μ))) := by
  have hb := (fee_bounds hm (by decide : 0 < 7) (H := H)
    ⟨by linarith [hz.1],by linarith [hz.2]⟩).1.trans b_upper
  have hf := phase_price hm (by decide : 0 < 7) H (by norm_num : (0:ℝ) ≤ 0.74)
  simp only [Nat.cast_ofNat, mul_assoc (bFee μ 7 H 0.74)] at hf
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 7) hm.excess_nonneg
  rw [PhaseBound,sub_neg_eq_add]
  refine le_trans (add_le_add le_rfl (le_trans ?_ hf)) hu
  exact mul_le_mul (c_lower hm hz) (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hb hn) _) le_rfl) _)
    (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 0.102).trans (c_lower hm hz))

end Zolotarev.Seven
