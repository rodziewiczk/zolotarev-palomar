module

public import Proof.CentralCore

@[expose] public section

/-! A uniform estimate on the positive part of the remainder.
Only the factor ρ/√n depends on the law or sample size. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

def majorant (u : ℝ) := (10*u+10*u^3+u^5)*wide u

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u : ℝ}

lemma inner_pre (hP : StandardizedLaw P) (hn : 4 ≤ n) (x : ℝ)
    (hu : 0 < u) (hs : step P n*u ∈ half) :
    spectrum P n x u ≤ weight P * wave0 x u +
      (numerator P n x u + ratio P n ^2*(u^6+2*u^4)*wide u)/(π*ratio P n*u) +
      weight P * (ratio P n*u^3*wide u + 5*(step P n*u)*wide u) := by
  have hm := standard_iff.mp hP
  have hn' : 0 < n := by omega
  have hw := weight_pos hm
  have hp := hs.1
  have h₀ := pole_bound hs (u*x) (gauss u) (correction P n u) (sumWave P n u)
  have h₁ := first_scaled hP hn hu (low_mem hs)
  have h₂ := second_scaled hP hn hu (low_mem hs)
  have h₃ := mul_le_mul_of_nonneg_left (sum_norm hm hn' hu hs)
    (by positivity : 0 ≤ 3*(step P n*u))
  have h₄ := reflected_signal hm hn' x hu hs
  rw [inner_eq hm hn' x hs,← cancel_weight hm,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw.le
  change _ ≤ cos (u*x)*gauss u + _ + _
  unfold numerator
  have h₅ := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ π*(step P n*u))
  simp only [add_div] at h₀ h₅ ⊢
  linarith only [h₀,h₁,h₃,h₄,h₅]

theorem interior (hP : StandardizedLaw P) (hn : 4 ≤ n) (x : ℝ)
    (hu : 0 < u) (hs : step P n*u ∈ half) :
    spectrum P n x u - lead P x u ≤ ratio P n * majorant u := by
  have hm := standard_iff.mp hP
  have hn' : 0 < n := by omega
  have hw : 0 < wide u := exp_pos _
  have hr := ratio_pos hm hn'
  have ha := inner_pre hP hn x hu hs
  rw [add_div] at ha
  have hb := main_le hm hn' x hu
  have hc := extra_pole hm hn' hu
  have hd := mul_le_of_le_one_left
    (show 0 ≤ ratio P n*u^3*wide u + 5*(step P n*u)*wide u by have := hs.1;positivity)
    (weight_le hm)
  have he := mul_le_mul_of_nonneg_right (step_le hm hn') (show 0 ≤ u*wide u by positivity)
  unfold majorant
  linarith only [ha,hb,hc,hd,he,show 0 ≤ ratio P n*u*wide u by positivity,
    show 0 ≤ ratio P n*u^3*wide u by positivity]

end Zolotarev.Central
