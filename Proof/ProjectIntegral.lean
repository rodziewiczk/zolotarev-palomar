module

public import Proof.ProjectVector

@[expose] public section

/-! Scale by the standard deviation of the binomial count. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology
open Seven.Comparison
open Seven.Direct (phaseAt gen angle phase_norm)
open Zolotarev.Uniform (integrand reflected lowerHalf surplus)
variable {n : ℕ} {p v z w u s : ℝ}

lemma upper_int (hn : 19 ≤ n) (hv : 0 < v) : IntegrableOn (upper n v) half := by
  convert a_int (n-3) (1/√v) using 1
  funext s
  rw [upper,aDensity,show sampleSize (n-3) = n by unfold sampleSize;omega,
    div_pow,sq_sqrt hv.le,one_pow,one_div,div_inv_eq_mul,mul_comm (aProfile _)]

lemma scalar_int (hn : 19 ≤ n) (hv : 0 < v) (p z : ℝ) :
    IntegrableOn (half.indicator (scalar n p v z)) (Ioi 0) ∧
    (∫ s in Ioi 0, half.indicator (scalar n p v z) s) =
      (∫ s in half, integrand n p (n*p+z) s) + reflected n v := by
  have ha := Zolotarev.Uniform.signal_int n p (n*p+z)
  have hb := upper_int hn hv
  have hc : IntegrableOn (scalar n p v z) half := ha.add hb
  have hs : MeasurableSet half := measurableSet_Ioo
  refine ⟨(hc.integrable_indicator hs).integrableOn,?_⟩
  rw [setIntegral_indicator hs,inter_eq_self_of_subset_right (show half ⊆ Ioi 0 from
    fun _ h => h.1)]
  unfold scalar
  rw [integral_add ha hb]
  rfl

theorem signed_data (hn : 19 ≤ n) (hv : 0 < v) (hw : 0 < w) (p z : ℝ) :
    IntegrableOn (signed n p v w z) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), signed n p v w z u) =
      1/w * (lowerHalf n p (n*p+z)+reflected n v-gaussianCDF (z*w)) := by
  obtain ⟨hi,he⟩ := scalar_int hn hv p z
  have hs : 0 < stepSize w := by unfold stepSize;positivity
  have ha := (integrableOn_Ioi_comp_mul_left_iff (half.indicator (scalar n p v z)) 0 hs).mpr
    (by simpa only [mul_zero] using hi)
  have hl := ha.div_const (2*π)
  have hu := (integrableOn_gilPelaez_gaussian (z*w)).const_mul (1/w*(1/π))
  refine ⟨hl.sub hu,?_⟩
  unfold signed
  rw [integral_sub hl hu,integral_div,integral_const_mul,
    integral_comp_mul_left_Ioi (half.indicator (scalar n p v z)) 0 hs,mul_zero,smul_eq_mul,he,
    gaussianCDF_eq_gilPelaez,stepSize,lowerHalf]
  field_simp
  ring

end Zolotarev.Projection
