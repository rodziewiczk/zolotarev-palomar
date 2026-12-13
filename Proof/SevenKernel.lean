module

public import Proof.SevenSmoothing

@[expose] public section

/-!
Scalar kernel bounds for the split at 3/8. The same polynomial applies
to the Gaussian correction at s and to the Prawitz factor at 1-s.
-/

noncomputable section
namespace Zolotarev.Seven.Smoothing

open MeasureTheory Set Real BerryEsseen

def cubic (v : ℝ) : ℝ := 1.048*v+1.18*v^3

def kernelCap (v : ℝ) : ℝ := v * √(1+cubic v^2)

def poleCap (s : ℝ) : ℝ :=
  √((s*(1-s))^2 + (0.31848 - 1.046*(1-s)*s^2)^2)

lemma cubic_check {x : ℝ} (hx : x ≤ 2) (hp : 0 ≤ x) :
    x^3*(1/3-x^2/30+x^4/840) ≤
      (x/3+0.038*x^3)*x*(x-x^3/6+x^5/120-x^7/5040) := by
  have hh : 0 ≤ 4-x^2 := by nlinarith
  rw [← sub_nonneg]
  convert (show 0 ≤ x^5*(12080+117320*(4-x^2)+6050*(4-x^2)^2+
      285*(4-x^2)^3)/37800000 by positivity) using 1
  ring

lemma cot_high {v : ℝ} (hv : v ∈ Ioc (0:ℝ) (5/8)) :
    0 ≤ 1/(π*v)-Real.cos (π*v)/Real.sin (π*v) ∧
    1/(π*v)-Real.cos (π*v)/Real.sin (π*v) ≤ cubic v := by
  have hvp := hv.1
  have hx : 0 < π*v := by positivity
  have hx' : π*v ≤ 2 := by nlinarith [hv.2,pi_lt_d4,pi_pos]
  have hl : π*v < π := by linarith [pi_gt_d2]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hl
  refine ⟨cotSurplus_nonneg_of_mem_Ioo ⟨hx,hl⟩,?_⟩
  have hu : π*v/3+0.038*(π*v)^3 ≤ cubic v := by
    have hc : π*v ≤ 3.1416*v := by nlinarith [Real.pi_lt_d4]
    unfold cubic
    nlinarith only [hc,hvp,pow_le_pow_left₀ hx.le hc 3,pow_nonneg hvp.le 3]
  apply le_trans _ hu
  rw [div_sub_div _ _ hx.ne' hs.ne',div_le_iff₀ (mul_pos hx hs)]
  have he := (sin_sub_mul_cos_le_septic hx.le).trans (cubic_check hx' hx.le)
  linarith only [he,mul_le_mul_of_nonneg_left (septic_le_sin_of_nonneg hx.le)
    (show 0 ≤ (π*v/3+0.038*(π*v)^3)*(π*v) by positivity)]

lemma cot_low {x : ℝ} (hx : 0 < x) (hπ : x < π) :
    x/3 ≤ 1/x-Real.cos x/Real.sin x := by
  let f (z : ℝ) := Real.sin z-z*Real.cos z-z^2/3*Real.sin z
  have hmono : MonotoneOn f (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (by unfold f; fun_prop)
      (by unfold f; fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have hd : HasDerivAt f (z/3*(Real.sin z-z*Real.cos z)) z := by
      convert ((Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul
        (Real.hasDerivAt_cos z))).sub ((((hasDerivAt_id' z).pow 2).div_const 3).mul
          (Real.hasDerivAt_sin z)) using 1
      dsimp
      ring
    rw [hd.deriv]
    exact mul_nonneg (div_nonneg hz.1.le (by norm_num)) (sin_sub_mul_cos_nonneg hz.1.le hz.2.le)
  have he := hmono ⟨le_rfl,pi_pos.le⟩ ⟨hx.le,hπ.le⟩ hx.le
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hπ
  rw [div_sub_div _ _ hx.ne' hs.ne',le_div_iff₀ (mul_pos hx hs)]
  simp only [f,Real.sin_zero,Real.cos_zero] at he
  linarith


lemma highK {s : ℝ} (hs : s ∈ Ioo τ 1) :
    ‖prawitzKernelK2 s‖ ≤ kernelCap (1-s) := by
  have hv : 1-s ∈ Ioc (0:ℝ) (5/8) := by
    constructor <;> linarith [hs.1,hs.2,show τ=3/8 from rfl]
  rw [norm_prawitzKernelK2_eq_of_ne_one hs.2.ne,abs_of_pos hv.1,kernelCap]
  obtain ⟨hl,hh⟩ := cot_high hv
  gcongr
  exact hv.1.le

lemma normalK {s : ℝ} (hs : s ∈ Ioo 0 τ) :
    ‖prawitzKernelK2 s - Complex.I / ((π*s : ℝ):ℂ)‖ ≤
      (1-s) * √(1+cubic s^2) := by
  have hv := hs.2.trans_le split_mem.2
  rw [norm_prawitzKernelK2_sub_I_div_eq hs.1.ne',abs_of_pos (sub_pos.mpr hv)]
  obtain ⟨hl,hh⟩ := cot_high (show s ∈ Ioc (0:ℝ) (5/8) from
    ⟨hs.1,by linarith [hs.2,show τ=3/8 from rfl]⟩)
  gcongr

lemma lowK {s : ℝ} (hs : s ∈ Ioo 0 τ) :
    s*‖prawitzKernelK2 s‖ ≤ poleCap s := by
  have hs₀ := hs.1
  have hv := sub_pos.mpr (hs.2.trans_le split_mem.2)
  have hx : 0 < π*s := by positivity
  have hx' : π*s ≤ π/2 := by
    nlinarith [hs.2,show τ=3/8 from rfl,pi_pos]
  have hl : π*s < π := by linarith [pi_pos]
  have hc : 0 ≤ Real.cos (π*s) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos],hx'⟩
  have hu : 0 ≤ prawitzCotReal s := by
    have hh := Real.sin_pos_of_pos_of_lt_pi hx hl
    unfold prawitzCotReal
    positivity
  have h₁ : s*prawitzCotReal s ≤ 1/π - (1-s)*s^2*π/3 := by
    have hh := mul_le_mul_of_nonneg_left (cot_low hx hl) (mul_pos hv hs₀).le
    unfold prawitzCotReal
    have he : (1-s)*s*(1/(π*s)) = (1-s)/π := by field_simp
    rw [mul_sub,he] at hh
    rw [sub_div,show s/π = s*(1/π) by ring] at hh
    linarith
  have h₂ : s*prawitzCotReal s ≤ 0.31848 - 1.046*(1-s)*s^2 := by
    have hπ : 1/π ≤ 0.31848 := by
      rw [div_le_iff₀ pi_pos]
      linarith [pi_gt_d4]
    have hh := mul_le_mul_of_nonneg_left (show 3*1.046 ≤ π by linarith [pi_gt_d4])
      (show 0 ≤ (1-s)*s^2 by positivity)
    linarith only [hh,h₁,hπ]
  rw [poleCap,Complex.norm_eq_sqrt_sq_add_sq,prawitzKernelK2_re,prawitzKernelK2_im]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg hs₀.le hu) h₂ 2]

end Zolotarev.Seven.Smoothing
