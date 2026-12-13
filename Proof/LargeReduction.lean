module

public import Proof.LargeBands

@[expose] public section

/-! The only remaining numerical assertion is a one-parameter
integral bound. Its proof need not use any probability theory. -/
noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real Filter BerryEsseen Match Phase Frequency Bridge Seven.Smoothing

def Estimate (l : ℝ) : Prop :=
  ∀ L H : ℝ → ℝ, IntegrableOn L (Ioc 0 τ) → IntegrableOn H (Ioc τ 1) →
    (∀ s ∈ Ioo 0 τ, L s ≤ low l s) → (∀ s ∈ Ioo τ 1, H s ≤ high l s) →
    l*((∫ s in Ioc 0 τ, L s) + (∫ s in Ioc τ 1, H s) + tail l) ≤ 0.39

variable {b : ℝ} {n : ℕ}

theorem quad (hn : 0 < n) (hb : 1000 ≤ b) (he : Estimate (parameter n b)) :
    Quadrature n 0.4 b := by
  intro L H hL hH h₁ h₂
  have hp : 0 < b+4/5 := by linarith
  have h := he L H hL hH (fun s hs => (h₁ s hs).trans (bound_low hn hb hs))
    (fun s hs => (h₂ s hs).trans (bound_high n b hs))
  rw [parameter,div_mul_eq_mul_div,div_le_iff₀ hp] at h
  have ht := mul_le_mul_of_nonneg_left (bound_tail hn hb) (sqrt_nonneg (n:ℝ))
  unfold parameter at ht
  linarith only [h,hb,ht]

theorem excluded (all : ∀ l : ℝ, 0.39 ≤ l → Estimate l) (hn : 0 < n)
    (hc : 0.4 ≤ CQ n) {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {x : ℝ} (hb : Beats P n x) : ρ P < 1000 := by
  by_contra! h
  have hm := standard_iff.mp hP
  have hr : 0 < ρ P := zero_lt_one.trans_le (Central.rho_ge_one hm)
  have he := (mul_le_mul_of_nonneg_right hc hr.le).trans_lt
    (show CQ n * ρ P < Central.score P n x from hb)
  have hg : 0 ≤ gaussianCDF x := measureReal_nonneg
  have hx : closedCDF (normalizedSumLaw P n) x ≤ 1 := by
    unfold closedCDF
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  have hl : 0.39 ≤ parameter n (ρ P) := by
    rw [parameter,le_div_iff₀ (by positivity)]
    unfold Central.score at he
    linarith [mul_le_mul_of_nonneg_left ((sub_le_self _ hg).trans hx) (sqrt_nonneg (n:ℝ))]
  have hh : 2 ≤ ρ P := by linarith
  have hu := four_le hn hP hh (quad hn h (all _ hl))
  have hd := closedCDF_sub_gaussianCDF_le_prawitzFourTermBound_of_beurling
    closedCDF_le_beurling_limit hP hn (scale_pos hh) split_mem x
  exact he.not_ge ((mul_le_mul_of_nonneg_left hd (sqrt_nonneg _)).trans hu)

theorem positive_ratio (all : ∀ l : ℝ, 0.39 ≤ l → Estimate l) : Central.PositiveRatio := by
  intro a ha
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,Central.eventually_lower Central.esseen_gt,
    ht.eventually (eventually_ge_atTop (1000/a))] with n hn hc hl
  intro P hP x hb
  have he := excluded all hn hc.le hP hb
  rw [div_lt_iff₀ (by positivity)]
  exact he.trans_le (by rw [mul_comm];exact (div_le_iff₀ ha).mp hl)

theorem eventual (all : ∀ l : ℝ, 0.39 ≤ l → Estimate l) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n :=
  Central.eventual_of_positive_ratio (positive_ratio all)

end Zolotarev.Large
