module

public import Proof.ShortHigh

@[expose] public section

/-! On the lower interval, the cubic zero in T cancels the pole.
On the upper interval the kernel is bounded. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real BerryEsseen
open Seven.Comparison (norm_K k_bound)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H d : ℝ}

lemma weighted (A H : ℝ) :
    IntegrableOn (fun s => s*‖Fourier.K A H s‖) (Icc 0 1) := by
  simp_rw [norm_K]
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  obtain ⟨C,hC,h⟩ := k_bound
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := integrableOn_const (by simp)
  refine hi.mono' (measurable_id.mul measurable_prawitzKernelK2.norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs₀ := hs.1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact h s hs

lemma weighted_upper (A H : ℝ) :
    IntegrableOn (fun s => ‖Fourier.K A H s‖) highInterval := by
  have h : highInterval ⊆ Icc (0:ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.1],hs.2⟩
  have hg : ContinuousOn (fun s : ℝ => s⁻¹) highInterval :=
    continuousOn_id.inv₀ (fun s hs => by change s ≠ 0; linarith [hs.1])
  have hi := ((weighted A H).mono_set h).mul_continuousOn_of_subset
    hg measurableSet_Icc isCompact_Icc (Subset.refl highInterval)
  apply hi.congr_fun _ measurableSet_Icc
  intro s hs
  have hh : s ≠ 0 := by linarith [hs.1]
  change s*‖Fourier.K A H s‖*s⁻¹ = _
  field_simp

lemma upper_int {f : ℝ → ℝ} (hf : Continuous f) (μ : Measure ℝ) (H : ℝ) :
    Integrable (fun s => ‖Fourier.k μ H s‖ * f s) upper :=
  (weighted_upper _ _).mul_continuousOn_of_subset hf.continuousOn
    measurableSet_Icc isCompact_Icc (Subset.refl highInterval)

lemma lower_int {f : ℝ → ℝ} (hf : Continuous f) (μ : Measure ℝ) (H : ℝ) :
    Integrable (fun s => ‖Fourier.k μ H s‖ * T μ s * f s) lower := by
  let g (s : ℝ) := (2*π*r μ)^3*s^2/6 * f s
  have hc : Continuous g := by unfold g; fun_prop
  have he : (fun s => ‖Fourier.k μ H s‖ * T μ s * f s) =
      fun s => (s*‖Fourier.k μ H s‖)*g s := by
    funext s
    unfold g T y
    ring
  rw [he]
  have h : lowInterval ⊆ Icc (0:ℝ) 1 :=
    fun _ hs => ⟨hs.1,by linarith [hs.2]⟩
  exact ((weighted _ _).mono_set h).mul_continuousOn_of_subset hc.continuousOn
    measurableSet_Ico isCompact_Icc h

lemma continuous_F (hm : Standard μ) : Continuous (F μ) := by
  let _ := hm.binary_prob
  unfold F y
  fun_prop

lemma continuous_G (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (G μ) := by
  unfold G y
  fun_prop

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def term (n : ℕ) (μ : Measure ℝ) (H : ℝ) (f : ℝ → ℂ) (s : ℝ) :=
  (Fourier.k μ H s * f s ^ n).re

lemma term_int (hm : Standard μ) (hn : Standard ν) (H : ℝ) (n : ℕ) :
    IntegrableOn (term n μ H (fun s => charFun ν (y s * r μ))) (Icc 0 1) := by
  have hr := hm.r_pos
  have hi := Fourier.amplitude_int hn n H (A := 2*π*r μ) (by positivity)
  unfold Fourier.amplitude at hi
  simp_rw [show ∀ s, 2*π*r μ*s = y s*r μ by intro s; unfold y; ring] at hi
  exact hi

lemma term_F (hm : Standard μ) (n : ℕ) (H : ℝ) :
    IntegrableOn (term n μ H (F μ)) (Icc 0 1) :=
  by
    let _ := hm.binary_prob
    exact term_int hm hm.binary_standard H n

lemma term_G (hm : Standard μ) (n : ℕ) (H : ℝ) :
    IntegrableOn (term n μ H (G μ)) (Icc 0 1) :=
  term_int hm hm H n

end Zolotarev.Short
