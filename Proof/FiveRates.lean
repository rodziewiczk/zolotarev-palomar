module

public import Proof.FivePrices

@[expose] public section

/-! A scale-dependent first rate and a single intermediate comparison
bring the excess down to 0.06. The final comparison retains the full
Prawitz slack for the phase estimate. -/

noncomputable section
namespace Zolotarev.Five

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H lam fee : ℝ} {tight : Bool}

def surplus (μ : Measure ℝ) (H : ℝ) :=
  5*(√5*(reference 2 μ H-gaussianCDF (H/√5)) - lowConstant*B μ)

def slack (μ : Measure ℝ) (H lam : ℝ) :=
  5*√5*((∫ x, majorant ((H-S x)/costScale μ lam) ∂iid μ 5) - (iid μ 5).real {x | S x ≤ H})

lemma recover (hm : Standard μ) (ha : Above μ H) (hv : Valid μ lam)
    (hz : zone μ (costScale μ lam) tight)
    (hc : ∀ D ∈ Icc 2 (costScale μ lam), ∀ z ∈ Icc 2 D,
      V 2 D tight + lam*G 2 z ≤ lowConstant-fee) :
    fee*(5*excess μ)+slack μ H lam ≤ surplus μ H := by
  have hh := priced_at 2 hm H hv le_rfl hz hc
  change √5*((1/2 + ∫ s in Ioo (0:ℝ) 1, Fourier.amplitude μ 5 (2*π/costScale μ lam) H s)
    - reference 2 μ H) ≤ (lowConstant-fee)*excess μ at hh
  rw [← Fourier.expectation hm _ _ (scale_pos hm hv.lam_nn)] at hh
  rw [Above] at ha
  unfold slack surplus
  unfold excess at hh ⊢
  linarith only [hh,ha]

lemma slack_nonneg (hm : Standard μ) (H : ℝ) (hv : Valid μ lam) : 0 ≤ slack μ H lam := by
  have hd := scale_pos hm hv.lam_nn
  rw [slack,Fourier.expectation hm _ _ hd]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Fourier.majorization hm _ _ hd))

lemma first_rate (hm : Standard μ) (ha : Above μ H) (hr : ρ μ ≤ 2.13) :
    startFee (costScale μ 0.94)*(5*excess μ) ≤ surplus μ H := by
  have hp := Seven.wide_range hm hr
  obtain ⟨hv,hd⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr
  refine le_trans (le_add_of_nonneg_right (slack_nonneg hm H hv))
    (recover hm ha hv (zone_start hm hr) ?_)
  intro D hD z hz
  have h := (prices D ⟨hD.1,hD.2.trans hd⟩ z hz).start
  exact h.trans (sub_le_sub_left (start_anti hD.2) _)

lemma first_reduction (hm : Standard μ) (hp : Seven.Preliminary μ)
    (hu : surplus μ H ≤ 0.0212)
    (h : startFee (costScale μ 0.94)*(5*excess μ) ≤ surplus μ H) :
    excess μ ≤ 0.15 := by
  by_contra! hbad
  have hd := (free_region hm hp).2.1
  have hw : width (costScale μ 0.94) ≤ 0.94*excess μ := by
    unfold width costScale
    exact max_le (by linarith) (by linarith)
  have he := (h.trans hu)
  rw [startFee,div_mul_eq_mul_div,div_le_iff₀ (width_pos _)] at he
  linarith only [he,hw,hbad]

lemma small_excess (hm : Standard μ) (ha : Above μ H) (hr : ρ μ ≤ 2.13)
    (hp : Seven.Preliminary μ) (hu : surplus μ H ≤ 0.0212) : excess μ ≤ 0.06 := by
  have he := first_reduction hm hp hu (first_rate hm ha hr)
  obtain ⟨hv,hd⟩ := second_scale hm hp he
  have h := recover hm ha hv (fee := 0.075) (zone_mid hm he)
    (fun D hD z hz => (prices D ⟨hD.1,by linarith [hD.2]⟩ z hz).mid (hD.2.trans hd))
  linarith only [h,hu,slack_nonneg hm H hv]

lemma last_rate (hm : Standard μ) (ha : Above μ H) (hp : Seven.Preliminary μ)
    (he : excess μ ≤ 0.06) :
    0.125*(5*excess μ)+slack μ H 0.74 ≤ surplus μ H := by
  have hd : costScale μ 0.74 ≤ 2.156 := by
    unfold costScale
    linarith [Seven.period_bound hm hp]
  exact recover hm ha (final_scale hm hp he).1 (zone_last hm he)
    (fun D hD z hz => (prices D ⟨hD.1,by linarith [hD.2]⟩ z hz).last (hD.2.trans hd))

lemma fine_rate (hm : Standard μ) (ha : Above μ H)
    (hp : p μ ∈ Icc (0.427:ℝ) 0.462) (he : 5*excess μ ≤ 0.12) :
    0.150*(5*excess μ)+slack μ H 0.74 ≤ surplus μ H := by
  have hv : 0.427*0.573 ≤ r μ^2 := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hr : 0.4946 ≤ r μ := by nlinarith [hm.r_pos]
  have hD : period μ ≤ 2.022 := by rw [period,div_le_iff₀ hm.r_pos]; linarith
  have hd : costScale μ 0.74 ≤ 2.04 := by unfold costScale; linarith
  have hh : excess μ ≤ 0.06 := by linarith
  have hq : Seven.Preliminary μ := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  exact recover hm ha (final_scale hm hq hh).1 (zone_last hm hh)
    (fun D hD z hz => (prices D ⟨hD.1,by linarith [hD.2]⟩ z hz).fine (hD.2.trans hd))

end Zolotarev.Five
