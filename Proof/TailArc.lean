module

public import Proof.PolarKernel

@[expose] public section

/-! Bound both copies of the Prawitz factor beyond two radians. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

lemma cos_two (hy : y ∈ Icc (2:ℝ) π) : 2.8 ≤ 2*(1-cos y) := by
  have hh := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 2) hy.2 hy.1
  linarith only [hh,actual8 (by norm_num : (0:ℝ) ≤ 2)]

lemma profile_high (hs : s ∈ half) (hy : 2 ≤ 2*π*s) : 2.8 ≤ aProfile s := by
  unfold aProfile
  split
  next => exact cos_two ⟨hy,by nlinarith only [hs.2,pi_pos]⟩
  next h =>
    let t := 2*π*(1-s)
    have hl : 3 ≤ t := by unfold t;nlinarith only [hs.2,pi_gt_three]
    have hu : t ≤ 4.04 := by
      unfold t
      linarith only [pi_lt_d2,mul_le_mul_of_nonneg_left (le_of_not_ge h) pi_pos.le]
    change 2.8 ≤ t^2*(1-t/5)
    nlinarith only [hl,hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      (show 0 ≤ t+2.04 by linarith)]

lemma gen_size (he : v = p*(1-p)) (s : ℝ) :
    ‖gen s p‖ = √(factor v (2*π*s)) := by
  rw [Complex.norm_def,Complex.normSq_apply,Seven.Direct.gen_eq,Seven.Direct.angle]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [factor,he]
  linear_combination p^2*sin_sq_add_cos_sq (2*π*s)

lemma kernel_pair (hs : s ∈ half) (hy : 2 ≤ 2*π*s) :
    ‖prawitzKernelK2 s‖ + ‖prawitzKernelK2 (1-s)‖ ≤ 2 := by
  have hl : 0.31 ≤ s := by nlinarith only [hy,hs.1,pi_lt_d2]
  obtain ⟨ha,hb⟩ := gap_bound hs
  have hc : ‖prawitzKernelK2 (1-s)‖ ≤ 0.71 := by
    rw [norm_prawitzKernelK2_eq_of_ne_one (by linarith [hs.1] : 1-s ≠ 1),
      sub_sub_cancel,abs_of_pos hs.1]
    change s*√(1+cotGap s^2) ≤ 0.71
    have hh : √(1+cotGap s^2) ≤ 1.42 := sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
    linarith only [hs.2,mul_le_mul_of_nonneg_left hh hs.1.le]
  have hd : ‖prawitzKernelK2 s‖ ≤ 1.29 := by
    obtain ⟨hr,hi⟩ := low_parts hs rfl
    rw [gapCoef,mul_assoc (1-s),mul_div_cancel₀ _ (by have := hs.1;positivity)] at hi
    have he : 2/(2*π*s) ≤ 1 := (div_le_one (by linarith)).mpr hy
    have hf : 0 ≤ 2/(2*π*s) := div_nonneg (by norm_num) (by linarith)
    have hg : (prawitzKernelK2 s).im ∈ Icc (-1:ℝ) 1 := by
      rw [hi]
      constructor <;> nlinarith only [ha,hb,hs.1,hs.2,he,hf]
    rw [Complex.norm_def,Complex.normSq_apply,hr]
    exact sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hl,hs.2,hg.1,hg.2]⟩
  linarith

end Zolotarev.Projection
