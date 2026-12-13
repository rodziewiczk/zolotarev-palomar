module

public import Proof.ThreeCost
public import Proof.FourData

@[expose] public section

/-! The threefold sum uses the real part below 2/3 and only the
modulus beyond that point. All integrals use the exact Bernoulli scale. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real BerryEsseen
open Seven.Comparison (norm_K k_bound)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H d : ℝ}

def marginThree (μ : Measure ℝ) (H : ℝ) := Three.lowConstant -
    √3*((∫ s, lowThree μ H s ∂lower)+(∫ s, highThree μ H s ∂upper))

def roomThree (μ : Measure ℝ) (H : ℝ) :=
  √3 * (1/2+(∫ s, term 3 μ H (F μ) s ∂lower) +
    (∫ s, edgeThree μ H s ∂upper) - gaussianCDF (H/√3)) - Three.lowConstant*B μ

lemma main_three (hm : Standard μ) (H : ℝ) :
    (iid μ 3).real {x | S x ≤ H} ≤
      1/2+(∫ s, term 3 μ H (G μ) s ∂lower)+(∫ s, term 3 μ H (G μ) s ∂upper) := by
  have hr := hm.r_pos
  have hh := Fourier.majorization hm 3 H (D := period μ) (one_div_pos.mpr hr)
  rw [show 2*π/period μ = 2*π*r μ by unfold period; field_simp,
    Fourier.split_band (Fourier.amplitude_int hm 3 H (by positivity)),← add_assoc] at hh
  unfold Fourier.amplitude at hh
  simp_rw [show ∀ s, 2*π*r μ*s = y s*r μ by intro s; unfold y; ring] at hh
  exact hh

lemma comparison_three (hm : Standard μ) (hw : Three.FirstWindow μ H) :
    (iid μ 3).real {x | S x ≤ H} ≤
      1/2+(∫ s, term 3 μ H (F μ) s ∂lower)+(∫ s, edgeThree μ H s ∂upper)+
        excess μ*((∫ s, lowThree μ H s ∂lower)+(∫ s, highThree μ H s ∂upper)) := by
  have hh := estimates hm (side_three hw)
  let _ := hm.binary_prob
  have h₁ := (term_G hm 3 H).mono_set lo_subset
  have h₂ := (term_F hm 3 H).mono_set lo_subset
  have h₃ := (term_G hm 3 H).mono_set hi_subset
  change Integrable _ lower at h₁ h₂
  change Integrable _ upper at h₃
  have hl := integral_mono_ae (h₁.sub h₂) ((lowThree_int hm H).const_mul (excess μ)) (by
    filter_upwards [hh.low] with s h
    exact cubic_price _ h.1 hm.excess_nonneg hw.2.2 (norm_charFun_le_one _) h.2)
  have hu := integral_mono_ae h₃ ((edgeThree_int hm H).add
    ((highThree_int μ H).const_mul (excess μ))) (by
      filter_upwards [hh.high] with s h
      exact cubic_high _ h.1 hm.excess_nonneg (norm_charFun_le_one _) (norm_charFun_le_one _) h.2.2)
  simp only [Pi.sub_apply] at hl
  simp only [Pi.add_apply] at hu
  rw [integral_sub h₁ h₂,integral_const_mul] at hl
  rw [integral_add (edgeThree_int hm H) ((highThree_int μ H).const_mul _),
    integral_const_mul] at hu
  linarith only [main_three hm H,hl,hu]

theorem retained_three (hm : Standard μ) (hw : Three.FirstWindow μ H)
    (ha : Three.Above μ H) :
    marginThree μ H * excess μ ≤ roomThree μ H := by
  have hc := comparison_three hm hw
  change Three.lowConstant*ρ μ < √(↑(3:ℕ):ℝ)*((iid μ 3).real {x | S x ≤ H} -
    gaussianCDF (H/√(↑(3:ℕ):ℝ))) at ha
  rw [Nat.cast_ofNat] at ha
  unfold marginThree roomThree
  unfold excess at hc ⊢
  linarith only [ha,mul_le_mul_of_nonneg_left hc (sqrt_nonneg 3)]

end Zolotarev.Short
