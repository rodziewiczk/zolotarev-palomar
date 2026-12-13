module

public import Proof.Zolotarev.Scale

@[expose] public section

/-!
For large third moments it helps to retain the first moment until
after clipping. This gives a bound in terms of the third moment alone.
-/

noncomputable section
namespace Zolotarev.Frequency

open MeasureTheory Match Phase Truncation Set
open scoped Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma cutoff_le_rho : 2*max (p μ) (q μ)/m μ ≤ 5/2 * ρ μ := by
  have h := third_lower hm
  rw [binary_identity hm] at h
  have he (a b : ℝ) (ha : a+b = 1) :
      2*a ≤ 5/2 * (a^2+b^2) := by
    rw [show b = 1-a by linarith]
    nlinarith [sq_nonneg (a-7/10)]
  rw [div_le_iff₀ hm.m_pos,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le (by linarith [he _ _ hm.p_add_q])
    (by linarith [he (q μ) (p μ) (by linarith [hm.p_add_q])])

include hm in
theorem large_clip {R : ℝ} (hρ : 2 ≤ ρ μ) (hR : 5/2 * ρ μ ≤ R) :
    (∫ z, clip R z.1 z.2 ∂μ.prod μ)/2 ≤ ρ μ + 1 - (ρ μ - 1)/R := by
  have hr : 0 < R := by linarith
  apply (truncated_raw hm ((cutoff_le_rho hm).trans hR)).trans
  have hu := mul_nonneg (sub_nonneg.mpr hm.m_le_r) (show 0 ≤ R-ρ μ by linarith)
  have hv := mul_nonneg (show 0 ≤ 1-2*r μ by linarith [radius_le hm])
    (show 0 ≤ R-ρ μ-1-2*r μ by linarith [radius_le hm])
  field_simp
  nlinarith only [hu,hv,hm.r_sq,congrArg (fun x : ℝ => x^2) hm.p_add_q]

def largeD (μ : Measure ℝ) := ρ μ + 4/5

def largeProfile (y : ℝ) : ℝ :=
  if y ≤ 4 then y^2*(1-y/5-y*(4-y)/280) else 2*(1-Real.cos y)

include hm in
theorem large_line {t y : ℝ} (hρ : 2 ≤ ρ μ) (ht : 0 < t)
    (hy : t * largeD μ = y) (hy' : y ≤ 4) :
    ‖charFun μ t‖^2 ≤ 1 - t^2*(1-y/5-y*(4-y)/280) := by
  unfold largeD at hy
  have hp : 0 < y := hy ▸ mul_pos ht (by linarith)
  let R := 10*ρ μ/y
  have hR : 5/2 * ρ μ ≤ R := by
    unfold R
    rw [le_div_iff₀ hp]
    nlinarith
  have hr : 0 < R := by linarith
  have h₁ : 5 ≤ t*R := by
    unfold R
    rw [← mul_div_assoc,le_div_iff₀ hp]
    nlinarith
  have h₂ : y/20 ≤ (ρ μ-1)/R := by
    rw [le_div_iff₀ hr]
    unfold R
    field_simp
    linarith
  have hu := (large_clip hm hρ hR).trans
    (show ρ μ + 1 - (ρ μ-1)/R ≤ ρ μ + 1-y/20 by linarith)
  have hl (x : ℝ) (hx : 0 ≤ x) : (1/2+(-1/10)*x)*x^2 ≤ 1 - Real.cos x := by
    linarith [linear_minorant hx]
  have hh := affine_of_clip hm hr.le hu ht.le hl (by norm_num) (by linarith)
  have ht' : 14/5*t ≤ y := by nlinarith
  have hu' := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hy')
  apply hh.trans
  rw [sub_le_sub_iff_left]
  convert mul_le_mul_of_nonneg_left
    (show 1-y/5-y*(4-y)/280 ≤ 2*(1/2+(-1/10)*(t*(ρ μ+1-y/20))) by
      linarith only [hu',hy]) (sq_nonneg t) using 1
  ring

include hm in
theorem large_curve {t y : ℝ} (hρ : 2 ≤ ρ μ) (ht : 0 < t)
    (hy : t * largeD μ = y) (hy' : y ∈ Icc (4:ℝ) (2*π)) :
    ‖charFun μ t‖^2 ≤ 1 - 2*(1-Real.cos y)/(largeD μ)^2 := by
  let R := 5/2 * ρ μ
  have hr : 0 < R := by unfold R; linarith
  have hd : 0 < largeD μ := by unfold largeD; linarith
  have h₁ : 2*π ≤ t*R := by
    have hh : 5/3*largeD μ ≤ R := by unfold R largeD; linarith
    linarith only [mul_le_mul_of_nonneg_left hh ht.le,hy,hy'.1,Real.pi_lt_d2]
  have hu := (large_clip hm hρ (le_refl R)).trans
    (show ρ μ + 1 - (ρ μ-1)/R ≤ largeD μ by
      have hh : 1/5 ≤ (ρ μ-1)/R := by
        rw [le_div_iff₀ hr]
        unfold R
        linarith
      unfold largeD
      linarith)
  have hp : y ∈ Icc π (2*π) := ⟨by linarith [Real.pi_lt_d2,hy'.1],hy'.2⟩
  have hl (x : ℝ) (hx : 0 ≤ x) :
      ((kernel y - tilt y*y) + tilt y*x)*x^2 ≤ 1 - Real.cos x := by
    linarith [tangent_minorant hx hy']
  have hs := tilt_nonpos hp
  have hh := affine_of_clip hm hr.le hu ht.le hl hs (by
    linarith [mul_le_mul_of_nonpos_left h₁ hs,tangent_final hp])
  rw [hy,sub_add_cancel,kernel,← hy] at hh
  rw [← hy]
  convert hh using 1
  field_simp

include hm in
theorem large_modulus {t : ℝ} (hρ : 2 ≤ ρ μ) (ht : 0 < t)
    (hy : t * largeD μ ≤ 2*π) :
    ‖charFun μ t‖^2 ≤ 1 - largeProfile (t * largeD μ) / (largeD μ)^2 := by
  have hd : 0 < largeD μ := by unfold largeD; linarith
  unfold largeProfile
  split
  next h =>
    convert large_line hm hρ ht rfl h using 1
    field_simp
  next h => exact large_curve hm hρ ht rfl ⟨(not_le.mp h).le,hy⟩

end Zolotarev.Frequency
