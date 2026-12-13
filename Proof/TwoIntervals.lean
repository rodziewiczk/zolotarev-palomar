module

public import Proof.TwoBell
public import Proof.TwoCantelli

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {b : ℝ}

set_option maxHeartbeats 1500000 in
lemma tail_poly (hb : b ∈ Icc (1.04:ℝ) 1.25) :
    1 ≤ (1.25-upperG b)*(1+2*b^2) := by
  unfold upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := b-1.04
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 1.25-1.04-j by unfold j;linarith)
  rw [show b = 1.04+j by unfold j;ring]
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9,
    he 9,pow_nonneg hj 10,he 10,pow_nonneg hj 11]

theorem far (hb : 1.04 ≤ b) : Lower cost b := by
  intro P hP
  have hm := standard_iff.mp hP
  have hr : 1/4 ≤ cost*ρ P := by
    linarith only [mul_le_mul cost_min (rho_min hm) (by norm_num) (by linarith [cost_min])]
  have hh := cantelli hm (by linarith : 0 ≤ b)
  suffices 1 ≤ (1.25-G b)*(1+2*b^2) by
    have hu : 1-prob P b ≤ 1.25-G b :=
      le_of_mul_le_mul_right (hh.trans this) (by positivity)
    linarith
  rcases le_total b 1.25 with h|h
  · exact (tail_poly ⟨hb,h⟩).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (G_upper (by linarith : 0 ≤ b)) _) (by positivity))
  have hg : G b ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  nlinarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ 1+2*b^2 by positivity),
    pow_le_pow_left₀ (by norm_num) h 2]

def Tangent (b r : ℝ) :=
  (upperG b-0.48725)*(1+b^2+r^2) ≤ 1.24*r*b

set_option maxHeartbeats 1500000 in
lemma segment0 (hb : b ∈ Icc (0.28:ℝ) 0.6) : Tangent b 1.08 := by
  unfold Tangent upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := b-0.28
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 0.6-0.28-j by unfold j;linarith)
  rw [show b = 0.28+j by unfold j;ring]
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9,
    he 9,pow_nonneg hj 10,he 10,pow_nonneg hj 11]

set_option maxHeartbeats 1500000 in
lemma segment1 (hb : b ∈ Icc (0.6:ℝ) 0.85) : Tangent b 1.23 := by
  unfold Tangent upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := b-0.6
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 0.85-0.6-j by unfold j;linarith)
  rw [show b = 0.6+j by unfold j;ring]
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9,
    he 9,pow_nonneg hj 10,he 10,pow_nonneg hj 11]

set_option maxHeartbeats 1500000 in
lemma segment2 (hb : b ∈ Icc (0.85:ℝ) 1.04) : Tangent b 1.38 := by
  unfold Tangent upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := b-0.85
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 1.04-0.85-j by unfold j;linarith)
  rw [show b = 0.85+j by unfold j;ring]
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9,
    he 9,pow_nonneg hj 10,he 10,pow_nonneg hj 11]

theorem right_line (hb : b ∈ Icc (0.28:ℝ) 1.04) : G b ≤ 0.62*u b+0.48725 := by
  have he : ∃ t : ℝ, 0 < t ∧ Tangent b t := by
    rcases le_total b 0.6 with h|h
    · exact ⟨1.08,by norm_num,segment0 ⟨hb.1,h⟩⟩
    rcases le_total b 0.85 with h'|h'
    · exact ⟨1.23,by norm_num,segment1 ⟨h,h'⟩⟩
    exact ⟨1.38,by norm_num,segment2 ⟨h',hb.2⟩⟩
  obtain ⟨t,ht,hs⟩ := he
  have hr := rpos b
  have hl : 0 ≤ b := by linarith [hb.1]
  rw [u,← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ hr]
  by_cases hu : G b ≤ 0.48725
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hr.le).trans (by positivity)
  have hc : 2*t*R b ≤ 1+b^2+t^2 := by linarith [radius b,sq_nonneg (R b-t)]
  apply le_of_mul_le_mul_left _ ht
  unfold Tangent at hs
  linarith only [hs,mul_le_mul hc (sub_le_sub (G_upper hl) (le_refl 0.48725))
    (sub_nonneg.mpr (le_of_not_ge hu)) (by positivity)]

end Zolotarev.Two
