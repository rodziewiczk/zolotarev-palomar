module

public import Proof.SmallPrices

@[expose] public section

noncomputable section
namespace Zolotarev.Small
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison Seven.FP Seven.Tariff

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H c fee lam : ℝ} {d : ℕ} {tight : Bool}

def Above (d : ℕ) (c : ℝ) (μ : Measure ℝ) (H : ℝ) : Prop :=
  c*ρ μ < √(sampleSize d)*((iid μ (sampleSize d)).real {x | S x ≤ H}-gaussianCDF (H/√(sampleSize d)))

def room (d : ℕ) (c : ℝ) (μ : Measure ℝ) (H : ℝ) :=
  √(sampleSize d)*(reference d μ H-gaussianCDF (H/√(sampleSize d))) - c*B μ

lemma above_raw {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hc : c ≤ CQ (sampleSize d)) {x : ℝ} (hb : Beats P (sampleSize d) x) :
    Above d c P (x*√(sampleSize d)) := by
  have hn : 0 < sampleSize d := by unfold sampleSize;omega
  have hs : √(sampleSize d) ≠ 0 := by positivity
  have he := closedCDF_normalizedSumLaw_raw P (sampleSize d) hn (x*√(sampleSize d))
  rw [Above,mul_div_cancel_right₀ _ hs]
  rw [mul_div_cancel_right₀ _ hs] at he
  have he' : (iid P (sampleSize d)).real {y | S y ≤ x*√(sampleSize d)} = closedCDF (normalizedSumLaw P (sampleSize d)) x := he.symm
  rw [he']
  exact (mul_le_mul_of_nonneg_right hc hP.thirdAbsoluteMoment_pos.le).trans_lt hb

lemma fee_le (hm : Standard μ) (ha : Above d c μ H) (hc : 0.40367 ≤ c)
    (hv : Valid μ lam) (hz : zone μ (costScale μ lam) tight)
    (h : ∀ D ∈ Icc 2 (costScale μ lam), ∀ z ∈ Icc 2 D,
      V d D tight + lam*G d z ≤ 0.40367-fee) :
    fee*excess μ ≤ room d c μ H := by
  have hh := priced_at d hm H hv le_rfl hz h
  have hd := scale_pos hm hv.lam_nn
  have he := Fourier.majorization hm (sampleSize d) H hd
  unfold sampleIntegral at hh
  have hf := mul_le_mul_of_nonneg_right hc hm.excess_nonneg
  unfold Above at ha
  unfold room
  unfold excess at hh hf ⊢
  linarith only [hh,ha,hf,mul_le_mul_of_nonneg_left he (sqrt_nonneg (sampleSize d:ℝ))]

lemma start (hm : Standard μ) (ha : Above d c μ H) (hc : 0.40367 ≤ c)
    (hr : ρ μ ≤ 2.13) (h : Prices d) : 0.008*excess μ ≤ room d c μ H := by
  have hp := Seven.wide_range hm hr
  obtain ⟨hv,hd⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr
  exact fee_le hm ha hc hv (zone_start hm hr)
    (fun D hD z hz => (h D ⟨hD.1,hD.2.trans hd⟩ z hz).start)

theorem final_rate (hm : Standard μ) (ha : Above d c μ H) (hc : 0.40367 ≤ c)
    (hr : ρ μ ≤ 2.13) (h : Prices d) (hp : p μ ∈ Icc (0.34:ℝ) 0.48)
    (hu : room d c μ H ≤ 0.0035) :
    0.146*excess μ ≤ room d c μ H := by
  have hl := (free_region hm hp).2.1
  obtain ⟨hv,hd⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr
  have h₀ := start hm ha hc hr h
  have hs : costScale μ 0.94 ≤ 2.7 := by unfold costScale;linarith
  have h₁ := fee_le hm ha hc hv (zone_start hm hr) (fee := 0.014)
    (fun D hD z hz => (h D ⟨hD.1,hD.2.trans hd⟩ z hz).step (hD.2.trans hs))
  have ht : costScale μ 0.94 ≤ 2.4 := by unfold costScale;linarith
  have h₂ := fee_le hm ha hc hv (zone_start hm hr) (fee := 0.028)
    (fun D hD z hz => (h D ⟨hD.1,hD.2.trans hd⟩ z hz).next (hD.2.trans ht))
  have he : excess μ ≤ 0.15 := by linarith
  obtain ⟨hv',hd'⟩ := second_scale hm hp he
  have h₃ := fee_le hm ha hc hv' (zone_mid hm he) (fee := 0.060)
    (fun D hD z hz => (h D ⟨hD.1,by linarith only [hD.2,hd']⟩ z hz).mid (hD.2.trans hd'))
  have hf : excess μ ≤ 0.06 := by linarith
  have hd'' : costScale μ 0.74 ≤ 2.156 := by unfold costScale;linarith
  exact fee_le hm ha hc (final_scale hm hp hf).1 (zone_last hm hf)
    (fun D hD z hz => (h D ⟨hD.1,by linarith only [hD.2,hd'']⟩ z hz).last (hD.2.trans hd''))

end Zolotarev.Small
