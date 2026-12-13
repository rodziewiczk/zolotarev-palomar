module

public import Proof.LargeReduction

@[expose] public section

/-! Elementary bounds used when the smoothing scale is large. -/
noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing

variable {s : ℝ}

lemma pole_coarse (hs : s ∈ Ioo 0 τ) : 37 * poleCap s ≤ 16 := by
  have hp := hs.1
  have hq : s ≤ 3/8 := hs.2.le
  have hf : 0 ≤ s*(1-s) := by nlinarith
  have hg : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have he : |0.31848-1.046*(1-s)*s^2| ≤ 0.32 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hg hp.le,
      mul_nonneg hf hp.le]
  have hh : poleCap s ≤ 0.42 := by
    rw [poleCap,sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hu
    linarith only [hu,pow_le_pow_left₀ hf hg 2]
  linarith

lemma norm_coarse (hs : s ∈ Ioo 0 τ) : (1-s) * √(1+cubic s^2) ≤ 1 := by
  have hp := hs.1
  have hq : s ≤ 3/8 := hs.2.le
  have hu : cubic s ≤ 1.3*s := by
    unfold cubic
    nlinarith only [hp,mul_le_mul_of_nonneg_right
      (show s^2 ≤ (3/8:ℝ)^2 by nlinarith) hp.le]
  have hv : √(1+cubic s^2) ≤ 1+s := by
    rw [sqrt_le_iff]
    refine ⟨by linarith,?_⟩
    nlinarith [pow_le_pow_left₀ (by unfold cubic;positivity) hu 2]
  nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-s by linarith),sq_nonneg s]

lemma arc_coarse (hs : s ∈ Ioo τ 1) : kernelCap (1-s) ≤ 2*(1-s) := by
  have h : 0 ≤ 1-s := by linarith [hs.2]
  have hu : 1-s ≤ 5/8 := by linarith [hs.1,show τ=3/8 from rfl]
  have hh : cubic (1-s) ≤ 1 := by
    unfold cubic
    linarith only [hu,pow_le_pow_left₀ h hu 3]
  rw [kernelCap,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ h
  rw [sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith [show 0 ≤ cubic (1-s) by unfold cubic;positivity]⟩

lemma line_lb {a : ℝ} (ha : 6*s ≤ a) (hb : a ≤ 4) :
    (6*s)^2*(1-a/5-1/70) ≤ largeProfile (6*s) := by
  rw [largeProfile,ite_eq_left (ha.trans hb)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (6*s-2)]

lemma high_profile (hs : s ∈ Ioo τ 1) :
    4*(1-s)^2 ≤ largeProfile (6*s) := by
  have hp : 3/8 ≤ s := hs.1.le
  have hq := hs.2
  rcases le_total (6*s) 3 with h|h
  · apply le_trans _ (line_lb h (by norm_num))
    nlinarith
  rcases le_or_gt (6*s) 4 with h'|h'
  · apply le_trans _ (line_lb h' le_rfl)
    nlinarith
  rw [largeProfile,ite_eq_right (not_le.mpr h'),← cos_two_pi_sub (6*s)]
  have hπ := Real.pi_gt_d2
  have hb := Real.pi_lt_d2
  apply le_trans _ (Central.chord_lower ⟨by linarith,by linarith⟩)
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 6*(1-s) by linarith)
    (show 6*(1-s) ≤ 2*π-6*s by linarith) 2,sq_nonneg (1-s)]

end Zolotarev.Large
