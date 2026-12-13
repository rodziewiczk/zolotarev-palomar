module

public import Proof.SevenParts

@[expose] public section

/-!
A scalar bound for the derivative of the low-frequency binary integral.
All dependence on the threshold disappears.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

open Filter
open scoped Topology

def P (D s : ℝ) := √(chord D (2*π*s))
def jDensity (D s : ℝ) := ‖slopeK s‖ * P D s ^ (sampleSize k)
def J (D : ℝ) := (∫ s in half, jDensity k D s) +
  1/2 * ‖prawitzKernelK2 (1/2)‖ * P D (1/2)^(sampleSize k)

lemma j_int (D : ℝ) : IntegrableOn (jDensity k D) half := by
  have hi : IntegrableOn (fun _ : ℝ => (5:ℝ)) half := by
    unfold half
    exact integrableOn_const (by simp)
  have hc : Continuous (fun s : ℝ => P D s ^ (sampleSize k)) := by unfold P chord; fun_prop
  have hs : IntegrableOn (fun s => ‖slopeK s‖) half := by
    refine hi.mono' slope_meas.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)] with s h
    rw [norm_norm]
    exact slope_bound h
  exact hs.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

lemma norm_osc_le (hm : Standard μ) (H : ℝ) (hd : period μ ≤ D)
    (hs : s ∈ Icc (0:ℝ) (1/2)) :
    ‖osc k μ H (s/D)‖ ≤ P D s ^ (sampleSize k) := by
  have hp : 0 < D := by linarith [two_period hm]
  have hs₀ := hs.1
  have he : 2*π*(s/D)*D = 2*π*s := by field_simp
  have hu := binary_cap hm hd (show 0 ≤ 2*π*(s/D) by positivity)
    (by rw [he]; nlinarith [hs.2,pi_pos])
  rw [he] at hu
  rw [osc_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (Real.le_sqrt_of_sq_le hu) (sampleSize k)

theorem slope_cost (hm : Standard μ) (H : ℝ) (hd : period μ ≤ D) :
    D*(∫ s in half, rawSlope k μ H D s) ≤ J k D := by
  rw [by_parts k hm H (by linarith [two_period hm]),J,sub_eq_add_neg]
  refine add_le_add (setIntegral_mono_on (product_int k hm H D) (j_int k D)
    (show MeasurableSet half from measurableSet_Ioo) ?_) ?_
  · intro s hs
    unfold productPart
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_osc_le k hm H hd ⟨hs.1.le,hs.2.le⟩) (norm_nonneg _)
  · unfold primitive
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_osc_le k hm H hd ⟨by norm_num,le_rfl⟩) (by positivity)

end Zolotarev.Seven.Comparison
