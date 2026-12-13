module

public import Proof.TwoDispersion

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match Phase

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ}

def leftRate (w : ℝ) := (1-w)/2

lemma left_charge (hw : w ∈ Icc (0:ℝ) (1/2)) :
    leftRate w^2*(0.4+2*(0.5+1.2*w)^2) ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := hw
  unfold leftRate
  linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),pow_nonneg hl 3,
    sq_nonneg (w-5/17)]

lemma left_tail (hw : w ∈ Icc (0:ℝ) (1/2)) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (x : ℝ) :
    2*(1-p)*(leftRate w*(x + -w)-1) ≤ 0.4*leftRate w^2*excess x := by
  have ha : leftRate w ∈ Icc (0:ℝ) (1/2) := by
    unfold leftRate
    constructor <;> linarith [hw.1,hw.2]
  have ht : 0 ≤ excess x := by unfold excess;positivity
  rcases le_total (leftRate w*(x + -w)) 1 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(1-p) by linarith [hp.2]) (sub_nonpos.mpr h)).trans (by positivity)
  have hx : 2 ≤ x := by
    by_contra! hh
    have hg : 0 < leftRate w := by unfold leftRate; linarith [hw.2]
    linarith only [mul_lt_mul_of_pos_left (show x + -w < 2 by linarith [hw.1]) hg,ha.2,h]
  have hb : 2*(1-p)*(leftRate w*(x + -w)-1) ≤ 2*(leftRate w*x-1) := by
    linarith only [mul_nonneg hp.1 (sub_nonneg.mpr h),mul_nonneg ha.1 hw.1]
  rw [excess,abs_of_nonneg (by linarith : 0 ≤ x)]
  linarith only [hb,sq_nonneg (leftRate w*(x-1)-1),ha.2,
    mul_le_mul_of_nonneg_left hx (sq_nonneg (leftRate w*(x-1)))]

lemma left_balance (hm : Standard μ) (hw : w ∈ Icc (0:ℝ) (1/2)) :
    (1/2-leftRate w*meanRad μ (-w))^2 + 0.4*leftRate w^2*(ρ μ-1) ≤
      w^2/2 + (ρ μ-1)/4 := by
  have ha : 0 ≤ leftRate w := by unfold leftRate; linarith [hw.2]
  have he : 0 ≤ 1/2-leftRate w*meanRad μ (-w) := by
    have hr : R (-w) ≤ 1+w := by
      apply le_of_sq_le_sq _ (by linarith [hw.1])
      linarith [radius (-w),hw.1]
    have hh := mul_le_mul_of_nonneg_left ((meanRad_upper hm (-w)).trans hr) ha
    unfold leftRate at *
    linarith only [hh,sq_nonneg w]
  have hb : 1/2-leftRate w*meanRad μ (-w) ≤ w/2+leftRate w*(0.5+1.2*w)*√(ρ μ-1) := by
    linarith only [mul_le_mul_of_nonneg_left (rad_lower hm hw) ha,show leftRate w = (1-w)/2 by rfl]
  have hs := sub_nonneg.mpr (rho_min hm)
  have hu := mul_le_mul_of_nonneg_right (left_charge hw) hs
  have hv := congrArg (fun z : ℝ => (leftRate w*(0.5+1.2*w))^2*z) (sq_sqrt hs)
  linarith only [hu,hv,pow_le_pow_left₀ he hb 2,
    sq_nonneg (w/2-leftRate w*(0.5+1.2*w)*√(ρ μ-1))]

lemma left_half (hw : w ∈ Icc (0:ℝ) (1/2)) : G (-w) ≤ 1/2-w/2 := by
  rw [G,mul_neg,normal_eq]
  linarith only [G_lower hw.1 (by linarith [hw.2]),hw.1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.1 hw.2 2) hw.1]

lemma neg_short (hm : Standard μ) (hw : w ∈ Icc (0:ℝ) (1/2)) :
    G (-w) ≤ prob μ (-w) + cost*ρ μ := by
  have ha : 0 ≤ leftRate w := by rw [leftRate];linarith [hw.2]
  have hr := linear_rank hm ha (by positivity : 0 ≤ 0.4*leftRate w^2)
    (left_tail hw (mass_mem μ (-w)))
  have hb := left_balance hm hw
  have he : leftRate w*w = (1-w)*w/2 := by rw [leftRate];ring
  linarith only [hr,hb,he,left_half hw,sq_nonneg (mass μ (-w)-leftRate w*meanRad μ (-w)),
    mul_le_mul_of_nonneg_right (show 1/4 ≤ cost by linarith [cost_min])
      (show 0 ≤ ρ μ by linarith [rho_min hm])]

theorem negative {b : ℝ} (hb : b ≤ 0) : Lower cost b := by
  intro P hP
  have hm := standard_iff.mp hP
  rcases le_total (-1/2) b with h|h
  · simpa only [neg_neg] using neg_short hm (show -b ∈ Icc (0:ℝ) (1/2) from
      ⟨by linarith,by linarith⟩)
  have hg : G b ≤ G (-(1/2)) := measureReal_mono (Iic_subset_Iic.mpr
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg (2:ℝ))))
  have hp : 0 ≤ prob P b := by
    exact integral_nonneg (fun z => by unfold event closed;split <;> norm_num)
  linarith only [hg,hp,left_half (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2)),
    mul_le_mul cost_min (rho_min hm) (by norm_num) (by linarith [cost_min])]

end Zolotarev.Two
