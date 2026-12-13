module

public import Proof.CentralInterior

@[expose] public section

/-! Beyond the cutoff only the Gaussian inversion integral remains. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {u : ℝ}

lemma wave_floor {v : ℝ} (hv : |v| ≤ 1) (x u : ℝ) :
    -(1+u^2)*gauss u/2 ≤ mainWave v x u := by
  have hh : -(gauss u) ≤ wave0 x u := by
    unfold gauss wave0
    nlinarith only [mul_le_mul_of_nonneg_right (neg_one_le_cos (u*x)) (exp_pos (-u^2/2)).le]
  have hb : v * wave2 x u ≥ - (u^2*gauss u) := by
    have hc : -(v*cos (u*x)) ≤ 1 := (neg_le_abs (v*cos (u*x))).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (abs_cos_le_one _))
    unfold gauss wave2 wave0
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^2*exp (-u^2/2))]
  rw [mainWave,le_div_iff₀ (by positivity)]
  have hg : 0 < gauss u := exp_pos _
  linarith only [hb,hh,mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_d2])
    (show 0 ≤ (1+u^2)*gauss u by positivity),show 0 ≤ u^2*gauss u by positivity]

lemma lead_floor (hm : Standard μ) (x u : ℝ) :
    -(1+u^2)*gauss u ≤ lead μ x u := by
  have hr := zero_lt_one.trans_le (rho_ge_one hm)
  have he := hm.excess_nonneg
  have hp : 0 < period μ := one_div_pos.mpr hm.r_pos
  have hl : period μ/ρ μ ≤ 2 := by
    rw [div_le_iff₀ hr]
    exact (le_add_of_nonneg_right he).trans (length_bounds hm).2
  have hv : |1-2*p μ| ≤ 1 := by rw [abs_le];constructor <;> linarith [hm.p_pos,hm.q_pos,hm.p_add_q]
  have hc : 0 ≤ mainWave 1 0 u := by
    simp only [mainWave,wave2,wave0,mul_zero,cos_zero]
    positivity
  have hg : 0 < gauss u := exp_pos _
  rw [lead]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hc)
  linarith only [mul_le_mul_of_nonneg_left (wave_floor hv x u) (by positivity : 0 ≤ period μ/ρ μ),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (1+u^2)*gauss u by positivity)]

lemma exterior (hm : Standard μ) (hn : 0 < n) (x : ℝ)
    (hu : 0 < u) (hs : step μ n*u ∉ half) :
    spectrum μ n x u - lead μ x u ≤ ratio μ n * majorant u := by
  have hp := mul_pos (step_pos hm hn) hu
  have he : 1/2 ≤ ratio μ n * u :=
    (le_of_not_gt (fun h => hs ⟨hp,h⟩)).trans
      (mul_le_mul_of_nonneg_right (step_le hm hn) hu.le)
  have hr := ratio_pos hm hn
  have hg : 0 < gauss u := exp_pos _
  have hw : 0 < wide u := exp_pos _
  have ha : spectrum μ n x u ≤ 2*gauss u := by
    rw [spectrum,folded,indicator_of_notMem hs,mul_zero,zero_sub]
    have hb : -(√n/ρ μ*(1/π)*(sin (u*x)/u*exp (-u^2/2))) =
        -sin (u*x)*gauss u / (π*(ratio μ n*u)) := by
      unfold ratio gauss
      have hh := zero_lt_one.trans_le (rho_ge_one hm)
      field_simp
    rw [hb,div_le_iff₀ (by positivity)]
    have hc := mul_le_mul (show 1 ≤ π by linarith [pi_gt_d2]) he
      (by norm_num) pi_pos.le
    linarith only [mul_le_mul_of_nonneg_right hc hg.le,
      mul_le_mul_of_nonneg_right (neg_one_le_sin (u*x)) hg.le]
  have hb := lead_floor hm x u
  have hc := mul_le_mul_of_nonneg_left (gauss_le_wide u)
    (show 0 ≤ 3+u^2 by positivity)
  have hd := mul_le_mul_of_nonneg_right he (show 0 ≤ (6+2*u^2)*wide u by positivity)
  unfold majorant
  linarith only [ha,hb,hc,hd,show 0 ≤ ratio μ n*(4*u+8*u^3+u^5)*wide u by positivity]

end Zolotarev.Central
