module

public import BerryEsseen.Probability.OriginalLawMixture
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# First moments of the actual partition noise laws

For a part of positive mass, normalization multiplies the restriction by
the inverse of its actual mass. Integrability therefore passes from the
original marginal to the component. The affine noise has mean
`(componentMean - a) / d`; it is centered when `a` is that component mean.
No centering is asserted for an arbitrary choice of `a`.

The nonzero-mass hypothesis is explicit: a normalized null restriction is
an arbitrary probability law and is not treated as a conditional law here.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- The normalized component on a nonzero-mass part is the actual restriction
multiplied by the inverse of that mass. -/
theorem partitionComponent_eq_inv_mass_smul (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) :
    (partitionComponent P S : Measure ℝ) =
      (P S)⁻¹ • (P : Measure ℝ).restrict S := by
  calc
    (partitionComponent P S : Measure ℝ) =
        (P S)⁻¹ • (P S • (partitionComponent P S : Measure ℝ)) := by
          rw [smul_smul, inv_mul_cancel₀ hS, one_smul]
    _ = (P S)⁻¹ • (P : Measure ℝ).restrict S := by
      rw [mass_smul_partitionComponent]

/-- Integrability under the original law passes to its actual normalized
restriction when that part has nonzero mass. -/
theorem integrable_partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) {f : ℝ → ℝ} (hf : Integrable f (P : Measure ℝ)) :
    Integrable f (partitionComponent P S : Measure ℝ) := by
  rw [partitionComponent_eq_inv_mass_smul P S hS]
  exact hf.restrict.smul_measure_nnreal

/-- The actual affine partition noise has an integrable first moment.
No nonzero-scale premise is necessary for this integrability statement. -/
theorem partitionNoise_integrable (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (hP : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (a d : ℝ) : Integrable (fun x : ℝ => x) (partitionNoise P S a d) := by
  unfold partitionNoise
  apply (integrable_map_measure (g := fun x : ℝ => x) (by fun_prop)
    (show AEMeasurable (fun x : ℝ => (x - a) / d)
      (partitionComponent P S : Measure ℝ) by fun_prop)).2
  exact ((integrable_partitionComponent P S hS hP).sub (integrable_const a)).div_const d

/-- The mean of the actual affine noise retains its component mean explicitly.
In particular, an arbitrary center `a` does not make the noise centered. -/
theorem integral_partitionNoise (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (hP : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (a d : ℝ) :
    (∫ x : ℝ, x ∂partitionNoise P S a d) =
      ((∫ x : ℝ, x ∂(partitionComponent P S : Measure ℝ)) - a) / d := by
  unfold partitionNoise
  rw [integral_map (f := fun x : ℝ => x) (by fun_prop) (by fun_prop),
    integral_div, integral_sub (integrable_partitionComponent P S hS hP) (integrable_const a)]
  simp

/-- Choosing the actual conditional mean as the affine center gives mean zero.
The identity includes zero scale, although the sum-CDF affine bridge uses d>0. -/
theorem integral_partitionNoise_centered (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (hP : Integrable (fun x : ℝ => x) (P : Measure ℝ)) (d : ℝ) :
    (∫ x : ℝ, x ∂partitionNoise P S
      (∫ y : ℝ, y ∂(partitionComponent P S : Measure ℝ)) d) = 0 := by
  rw [integral_partitionNoise P S hS hP]
  simp

end BerryEsseen.Mixture
