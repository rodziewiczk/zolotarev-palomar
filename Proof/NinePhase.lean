module

public import Proof.NineFinePrices
public import Proof.NineTail
public import Proof.FivePhase

@[expose] public section

/-! At nine summands the two neighbouring jumps have different costs.
We keep the majorant slack and separate them by a single tangent. -/

noncomputable section
namespace Zolotarev.Nine
open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U N t α : ℝ}

def surplus (μ : Measure ℝ) (H : ℝ) :=
  9*(√9*(reference 6 μ H-gaussianCDF (H/√9)) - lowConstant*B μ)

def slack (μ : Measure ℝ) (H lam : ℝ) :=
  9*√9*((∫ x, majorant ((H-S x)/costScale μ lam) ∂iid μ 9) - (iid μ 9).real {x | S x ≤ H})

def PhaseBound (α U N t : ℝ) :=
  α*N + 0.115*(max (2*|sin (π*t)|-5.59*N) 0)^2 ≤ U

lemma PhaseBound.tangent (h : PhaseBound α U N t) {w : ℝ} (hw : 0 ≤ w) :
    (α-5.59*w)*N+w*(2*|sin (π*t)|)-w^2/(4*0.115) ≤ U := by
  let z := max (2*|sin (π*t)|-5.59*N) 0
  have he := mul_le_mul_of_nonneg_left (show 2*|sin (π*t)|-5.59*N ≤ z from
    le_max_left _ _) hw
  change α*N + 0.115*z^2 ≤ U at h
  linear_combination h + he + (1/(4*0.115))*sq_nonneg (2*0.115*z-w)

lemma fee_low : 0.115 ≤ cLower 9 := by
  have he : √(Mmax 9) ≤ 1.611 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [Mmax]⟩
  have h₀ : 0 < Mmax 9 := by norm_num [Mmax]
  have hb := budget_pos (z := -0.585) h₀ (by norm_num [Mmax])
  have hk : budget (Mmax 9) (-0.585) ≤ 2.85 := by
    unfold budget
    generalize √(Mmax 9) = z at he ⊢
    norm_num [Mmax]
    linarith
  have ht := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2) hk hb.le (sq_nonneg _)
  have hn : (3:ℝ) ≤ √9 := le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  rw [cLower,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [ht,hn]

lemma fee_high : bUpper 9 ≤ 5.59 := by
  have he : √(Mmax 9) ≤ 1.611 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [Mmax]⟩
  have hh := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 3
  have hk := mul_le_mul pi_lt_d4.le he (sqrt_nonneg _) (by norm_num)
  rw [bUpper,Nat.cast_ofNat]
  linarith only [hh,hk]

lemma improved (hm : Standard μ) (ha : Above μ H)
    (hp : p μ ∈ Icc (0.367:ℝ) 0.463) (he : excess μ ≤ 0.023) :
    0.168*(9*excess μ)+slack μ H 0.74 ≤ surplus μ H := by
  have hr : 0.481 ≤ r μ := by
    have hh := hm.r_sq
    rw [show q μ=1-p μ by linarith [hm.p_add_q]] at hh
    nlinarith [hp.1,hp.2,hm.r_pos]
  have hd : costScale μ 0.74 ≤ 2.10 := by
    have ht : period μ ≤ 2.08 := by rw [period,div_le_iff₀ hm.r_pos];linarith
    unfold costScale
    linarith
  have h₀ : excess μ ≤ 0.06 := by linarith
  have hv := (final_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ h₀).1
  have hh := priced_at 6 hm H hv le_rfl (zone_last hm h₀) (bound := 0.40367-0.168)
    (fun D hD z hz => (NineFine.prices D ⟨hD.1,hD.2.trans hd⟩ z hz).last
      (by linarith only [hD.2,hd]))
  simp only [sampleIntegral,show sampleSize 6 = 9 from rfl,Nat.cast_ofNat] at hh
  change √9*((1/2 + ∫ s in Ioo (0:ℝ) 1, Fourier.amplitude μ 9 (2*π/costScale μ 0.74) H s)
    - reference 6 μ H) ≤ (0.40367-0.168)*excess μ at hh
  rw [← Fourier.expectation hm _ _ (scale_pos hm hv.lam_nn)] at hh
  simp only [Above,Small.Above,show sampleSize 6 = 9 from rfl,Nat.cast_ofNat] at ha
  change lowConstant*ρ μ < √9*((iid μ 9).real {x | S x ≤ H}-gaussianCDF (H/√9)) at ha
  unfold slack surplus lowConstant
  rw [lowConstant] at ha
  unfold excess at hh ⊢
  linarith only [hh,ha]

theorem to_phase (hm : Standard μ) (ha : Above μ H)
    (hp : p μ ∈ Icc (0.367:ℝ) 0.463) (he : excess μ ≤ 0.023)
    (hz : H*r μ ∈ Icc (-0.525:ℝ) 0) :
    PhaseBound 0.168 (surplus μ H) (9*excess μ) (9*p μ+H*r μ) := by
  have hu := improved hm ha hp he
  obtain ⟨hb,hc⟩ := fee_bounds hm (by decide : 0 < 9) (H := H)
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hf := phase_price hm (by decide : 0 < 9) H (by norm_num : (0:ℝ) ≤ 0.74)
  simp only [Nat.cast_ofNat, mul_assoc (bFee μ 9 H 0.74)] at hf
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hm.excess_nonneg
  rw [PhaseBound]
  refine le_trans (add_le_add le_rfl (le_trans ?_ hf)) hu
  exact mul_le_mul (fee_low.trans hc) (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right (hb.trans fee_high) hn) _) le_rfl) _)
    (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 0.115).trans (fee_low.trans hc))

lemma localize (hf : PhaseBound 0.168 U N t) (hn : 0 ≤ N) (hs : U < 0.0293)
    (hl : U < 0.07722*(t+3)-0.454250) (hr : U < 0.540172-0.07722*(t+3)) :
    N ≤ 0.099 ∧ t ≤ 3.18 := by
  have h : 2*|sin (π*t)| < 1.044 := by
    linarith only [hf.tangent (w := 0.168/5.59) (by norm_num),hs]
  obtain ⟨j,hj⟩ := Five.near_phase h
  have he := hf.tangent (w := 0.013) (by norm_num)
  have hc : j ≤ 3 := by
    by_contra! h
    have hq : 4 ≤ (j:ℝ) := by exact_mod_cast (show 4 ≤ j by omega)
    linarith only [he,hn,hr,hj,hq,le_abs_self ((j:ℝ)-t)]
  have hq : (j:ℝ) ≤ 3 := by exact_mod_cast hc
  constructor <;> linarith only [he,hn,hl,h,hj,hq,neg_le_abs ((j:ℝ)-t)]

end Zolotarev.Nine
