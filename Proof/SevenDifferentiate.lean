module

public import Proof.SevenOsc

@[expose] public section

/-!
Differentiation under the low-band integral. The dominating constant
may depend on H. It will disappear after integration by parts.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

open Filter
open scoped Topology

lemma weighted_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ half, ‖weighted s‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := k_bound
  refine ⟨C,hc,fun s hs => ?_⟩
  rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  exact h s ⟨hs.1,by linarith [hs.2]⟩

lemma osc_deriv_cont (hm : Standard μ) (H : ℝ) : Continuous (deriv (osc k μ H)) :=
  (osc_smooth k hm H).continuous_deriv (by norm_num)

lemma raw_bound (hm : Standard μ) (H : ℝ) :
    ∃ B : ℝ, ∀ s ∈ half, ∀ D ∈ Ioi (1:ℝ), ‖rawSlope k μ H D s‖ ≤ B := by
  obtain ⟨C,hc,h⟩ := weighted_bound
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (osc_deriv_cont k hm H).continuousOn
  refine ⟨C*B,fun s hs D hd => ?_⟩
  change 1 < D at hd
  have hp : 0 < D := by linarith
  have hx : s / D ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1.le hp.le,(div_le_iff₀ hp).mpr (by linarith [hs.2])⟩
  rw [rawSlope,norm_div,norm_neg,Real.norm_eq_abs (D^2),abs_of_nonneg (sq_nonneg _)]
  apply (div_le_self (norm_nonneg _) (by nlinarith : 1 ≤ D^2)).trans
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul (h s hs) (hb _ hx) (norm_nonneg _) hc

lemma differentiate (hm : Standard μ) (H : ℝ) (hd : 1 < D) :
    IntegrableOn (rawSlope k μ H D) half ∧
    HasDerivAt (binaryLow k μ H) (∫ s in half, rawSlope k μ H D s) D := by
  obtain ⟨B,hb⟩ := raw_bound k hm H
  let _ := hm.binary_prob
  have he : ∀ᶠ z in 𝓝 D, AEStronglyMeasurable (amp k (binary μ) H z)
      (volume.restrict half) := by
    filter_upwards [lt_mem_nhds (show 0 < D by linarith)] with z hz
    exact (low_int k hm.binary_standard H hz).aestronglyMeasurable
  have hj : Measurable (rawSlope k μ H D) := by
    have hh := measurable_prawitzKernelK2
    have hu := (osc_deriv_cont k hm H).measurable
    unfold rawSlope weighted
    fun_prop
  have hi : IntegrableOn (fun _ : ℝ => B) half := by
    unfold half
    exact integrableOn_const (by simp)
  have hc : ∀ᵐ s ∂volume.restrict half, s ∈ half :=
    ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => amp k (binary μ) H z s)
    (F' := fun z s => rawSlope k μ H z s) (bound := fun _ => B)
    (Ioi_mem_nhds hd) he (low_int k hm.binary_standard H (by linarith))
    hj.aestronglyMeasurable (hc.mono fun s hs => hb s hs) hi
    (Eventually.of_forall fun s z hz => amp_deriv k hm H s (lt_trans zero_lt_one hz))

lemma kernel_limit :
    Tendsto weighted (𝓝[>] (0:ℝ)) (𝓝 (Complex.I / (π:ℂ))) := by
  obtain ⟨B,hb,h⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun u : ℝ => u*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).mul_const B
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
  have hp := hu.1
  have he : weighted u - Complex.I / (π:ℂ) =
      (u:ℂ)*(prawitzKernelK2 u-Complex.I / ((π*u:ℝ):ℂ)) := by
    rw [weighted,mul_sub,Complex.ofReal_mul]
    field_simp [show (u:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hp.ne']
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (h _ hu) hp.le

end Zolotarev.Seven.Comparison
