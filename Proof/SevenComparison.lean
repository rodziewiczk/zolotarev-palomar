module

public import Proof.SevenRates
public import Proof.SevenCut
public import Proof.FourierBridge

@[expose] public section

/-!
Interface to the exact closed-half-line Fourier integral. The reference
value is in CDF units, before subtraction of the Gaussian CDF.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

def lowConstant : ℝ := 40144/100000

def integral7 (μ : Measure ℝ) (H D : ℝ) :=
  1/2 + ∫ s in Ioo (0:ℝ) 1, Fourier.amplitude μ 7 (2*π/D) H s

def surplus (μ : Measure ℝ) (H J : ℝ) :=
  7*(√7*(J-gaussianCDF (H/√7)) - lowConstant*B μ)

def FitsRate (μ : Measure ℝ) (H J lam A : ℝ) :=
  √7*(integral7 μ H (costScale μ lam) - J) ≤ (lowConstant-A)*excess μ

structure RatesAt (μ : Measure ℝ) (H J : ℝ) : Prop where
  start : Valid μ 0.94 → costScale μ 0.94 ≤ 3.14 → FitsRate μ H J 0.94 0.008
  step : Valid μ 0.94 → costScale μ 0.94 ≤ 2.7 → FitsRate μ H J 0.94 0.016
  next : Valid μ 0.94 → costScale μ 0.94 ≤ 2.4 → FitsRate μ H J 0.94 0.032
  mid : Preliminary μ → excess μ ≤ 0.15 → Valid μ 0.77 → costScale μ 0.77 ≤ 2.23 →
    FitsRate μ H J 0.77 0.080
  last : Preliminary μ → excess μ ≤ 0.06 → Valid μ 0.74 → costScale μ 0.74 ≤ 2.156 →
    FitsRate μ H J 0.74 0.155

variable {P : ProbabilityMeasure ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {x H J lam A : ℝ}

def Above (μ : Measure ℝ) (H : ℝ) : Prop :=
  lowConstant*ρ μ < √7*((iid μ 7).real {x | S x ≤ H}-gaussianCDF (H/√7))

lemma above_of_beats (hP : StandardizedLaw P) (hb : Beats P 7 x) : Above P (x*√7) := by
  have he := closedCDF_normalizedSumLaw_raw P 7 (by decide) (x*√7)
  norm_num only [Nat.cast_ofNat,mul_div_cancel_right₀ _ (show √(7:ℝ) ≠ 0 by positivity)] at he
  rw [Above,mul_div_cancel_right₀ _ (by positivity)]
  have he' : (iid P 7).real {y | S y ≤ x*√7} = closedCDF (normalizedSumLaw P 7) x := he.symm
  rw [he']
  rw [Beats,Nat.cast_ofNat] at hb
  exact (mul_lt_mul_of_pos_right seven_lower hP.thirdAbsoluteMoment_pos).trans hb

lemma FitsRate.recover (h : FitsRate μ H J lam A) (hm : Standard μ) (ha : Above μ H)
    (hv : Valid μ lam) :
    A*(7*excess μ)+slack7 μ H lam ≤ surplus μ H J := by
  have hd := scale_pos hm hv.lam_nn
  rw [FitsRate,integral7,← Fourier.expectation hm _ _ hd] at h
  rw [Above] at ha
  unfold slack7 surplus
  unfold excess at h ⊢
  linarith only [h,ha]

lemma FitsRate.basic (h : FitsRate μ H J lam A) (hm : Standard μ) (ha : Above μ H)
    (hv : Valid μ lam) : A*(7*excess μ) ≤ surplus μ H J := by
  refine le_trans (le_add_of_nonneg_right ?_) (h.recover hm ha hv)
  have hd := scale_pos hm hv.lam_nn
  rw [slack7,Fourier.expectation hm _ _ hd]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Fourier.majorization hm _ _ hd))

theorem RatesAt.costs (h : RatesAt μ H J) (hm : Standard μ) (ha : Above μ H) :
    Costs μ (surplus μ H J) H :=
  ⟨fun hv hd => (h.start hv hd).basic hm ha hv,
    fun hv hd => (h.step hv hd).basic hm ha hv,
    fun hv hd => (h.next hv hd).basic hm ha hv,
    fun hp he hv hd => (h.mid hp he hv hd).basic hm ha hv,
    fun hp he hv hd => (h.last hp he hv hd).recover hm ha hv⟩

end Zolotarev.Seven
