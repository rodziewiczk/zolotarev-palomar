module

public import Proof.TwoRadii

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ}

lemma arc {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hu : t^2+c^2 = 1)
    (hw : w ∈ Icc (0:ℝ) (1/2)) :
    (t+√2*w)*c ≤ 0.5+1.2*w := by
  have ha : t*c ≤ 0.5 := by nlinarith [sq_nonneg (t-c)]
  have he : 3*t+4*c ≤ 5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hu,sq_nonneg (4*t-3*c)]
  have hs : √2 ≤ (1.42:ℝ) := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : (t+√2/2)*c ≤ 1.1 := by
    linarith only [mul_le_mul_of_nonneg_right hs hc,
      mul_le_mul_of_nonneg_left he (show 0 ≤ t+0.71 by positivity),
      sq_nonneg (t-287/600)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-2*w by linarith [hw.2]),
    mul_le_mul_of_nonneg_right hb hw.1]

lemma rho_min (hm : Standard μ) : 1 ≤ ρ μ := by
  have he := excess_eval hm
  have hp : 0 ≤ ∫ x, excess x ∂μ := integral_nonneg (fun x => by unfold excess;positivity)
  rw [he.val] at hp
  linarith

lemma rad_lower (hm : Standard μ) (hw : w ∈ Icc (0:ℝ) (1/2)) :
    1-meanRad μ (-w) ≤ (0.5+1.2*w)*√(ρ μ-1) := by
  have hm0 := hm.m_pos
  have hm1 : 2*m μ ≤ 1 := by
    have hu := meanRad_upper hm 0
    have he := (mean_abs hm).val
    rw [meanRad] at hu
    simp only [add_zero,he] at hu
    simpa [R] using hu
  let t := √(1-2*m μ)
  let c := √(2*m μ)
  have hc : 0 < c := by unfold c;positivity
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-2*m μ := sq_sqrt (sub_nonneg.mpr hm1)
  have hc2 : c^2 = 2*m μ := sq_sqrt (by positivity)
  have hd : t ≤ c*√(ρ μ-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr (rho_min hm)),hc2,ht2]
    linarith only [mean_product hm]
  have hr := move_mean hm hw.1
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hr
  have h := arc ht hc.le (show t^2+c^2 = 1 by linarith) hw
  change 1-meanRad μ (-w) ≤ 1-2*m μ+w*(√2*t) at hr
  have hw0 := hw.1
  linarith only [hr,ht2,mul_le_mul_of_nonneg_left hd (show 0 ≤ t+√2*w by positivity),
    mul_le_mul_of_nonneg_right h (sqrt_nonneg (ρ μ-1))]

end Zolotarev.Two
