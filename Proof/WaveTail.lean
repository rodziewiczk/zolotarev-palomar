module

public import Proof.SevenBinomialSignal
public import Proof.SevenKernel

@[expose] public section

/-! Away from the central shifts the full Fourier majorant controls
the truncated integral, with an absolute cost for the missing half. -/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase

lemma flat_as_sum (x s : ℝ) :
    2*(prawitzKernelK s * (Complex.exp (2*π*Complex.I*(s:ℂ)*↑(-x))-1)).re + (1-s) =
      flat x s := by
  have hx : ↑(-(π*x*(2*s))) * Complex.I = 2*π*Complex.I*(s:ℂ)*↑(-x) := by
    push_cast
    ring
  rw [flat,hx,show (1-s)=(prawitzKernelK2 s).re by rw [prawitzKernelK2_re]]
  rw [prawitzKernelK2,mul_assoc]
  simp only [mul_sub,mul_one,Complex.sub_re,Complex.mul_re,Complex.mul_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring

lemma flat_full (x : ℝ) :
    1/2 + (∫ s in half, flat x s) + (∫ s in hiHalf, flat x s) = majorant x := by
  let f := fun s : ℝ => prawitzKernelK s * (Complex.exp (2*π*Complex.I*(s:ℂ)*↑(-x))-1)
  have he : flat x = fun s => 2*(f s).re + (1-s) := funext fun s => (flat_as_sum x s).symm
  have hi : IntegrableOn f (Ioo (0:ℝ) 1) := integrableOn_prawitzKernelK_mul_exp_sub_one (-x)
  have hr : IntegrableOn (fun s => (f s).re) (Ioo (0:ℝ) 1) := Complex.reCLM.integrable_comp hi
  have hc : IntegrableOn (fun s : ℝ => 1-s) (Ioo (0:ℝ) 1) :=
    (show Continuous (fun s : ℝ => 1-s) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hall : IntegrableOn (flat x) (Ioo (0:ℝ) 1) := by
    rw [he]
    exact (hr.const_mul 2).add hc
  have hl := flat_int x
  have hu := hall.mono_set (show hiHalf ⊆ Ioo (0:ℝ) 1 from Ioo_subset_Ioo (by norm_num) le_rfl)
  have hh : Ioc (0:ℝ) (1/2) ∪ Ioc (1/2) 1 = Ioc 0 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have hd : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [half,← integrableOn_Ioc_iff_integrableOn_Ioo] at hl
  rw [hiHalf,← integrableOn_Ioc_iff_integrableOn_Ioo] at hu
  rw [add_assoc,half,hiHalf,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← setIntegral_union hd measurableSet_Ioc hl hu,hh,integral_Ioc_eq_integral_Ioo,he,
    integral_add (hr.const_mul 2) hc,integral_const_mul,show (∫ s in Ioo (0:ℝ) 1, (f s).re) = (∫ s in Ioo (0:ℝ) 1, f s).re from integral_re hi,Fourier.pointwise]
  have hb : (∫ s in Ioo (0:ℝ) 1, 1-s) = (1:ℝ)/2 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)]
    rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by exact continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    norm_num
  rw [hb]
  unfold f
  ring

lemma flat_upper_tail (x : ℝ) :
    1/2 + (∫ s in half, flat x s) ≤ majorant x + 0.35 := by
  have hb : ∀ s ∈ hiHalf, -0.7 ≤ flat x s ∧ |flat x s| ≤ 0.7 := by
    intro s hs
    have hu := Smoothing.highK (s := s)
      ⟨by linarith [hs.1,show Smoothing.τ = 3/8 from rfl],hs.2⟩
    have hc : Smoothing.cubic (1-s) ≤ 0.7 := by
      unfold Smoothing.cubic
      linarith [hs.1,pow_le_pow_left₀ (sub_nonneg.mpr hs.2.le) (show 1-s ≤ 1/2 by linarith [hs.1]) 3]
    have hn := sub_nonneg.mpr hs.2.le
    have he : Smoothing.kernelCap (1-s) ≤ 0.7 := by
      have hh : 0 ≤ Smoothing.cubic (1-s) := by unfold Smoothing.cubic;positivity
      have ht : √(1+Smoothing.cubic (1-s)^2) ≤ 1.4 :=
        sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
      exact (mul_le_mul (show 1-s ≤ 1/2 by linarith [hs.1]) ht (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
    have h : |flat x s| ≤ 0.7 := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hu.trans he
    exact ⟨(abs_le.mp h).1,h⟩
  have hi : IntegrableOn (fun _ : ℝ => (0.7:ℝ)) hiHalf := by unfold hiHalf;exact integrableOn_const (by simp)
  have hf : IntegrableOn (flat x) hiHalf := by
    refine hi.mono' ?_ ?_
    · rw [show flat x = (fun s => (prawitzKernelK2 s * Complex.exp (↑(-(π*x*(2*s))) * Complex.I)).re) from rfl]
      have := measurable_prawitzKernelK2
      fun_prop
    filter_upwards [ae_restrict_mem (show MeasurableSet hiHalf from measurableSet_Ioo)] with s hs
    rw [Real.norm_eq_abs]
    exact (hb s hs).2
  have ht := setIntegral_mono_on hi.neg hf measurableSet_Ioo (fun s hs => (hb s hs).1)
  change (∫ _ in hiHalf, -(0.7:ℝ)) ≤ _ at ht
  rw [setIntegral_const,hiHalf,Real.volume_real_Ioo,smul_eq_mul] at ht
  norm_num at ht
  rw [← flat_full,hiHalf]
  linarith

end Zolotarev.Seven.Direct
