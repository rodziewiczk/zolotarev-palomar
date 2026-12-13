module

public import BerryEsseen.Probability.PartitionMoments

/-!
# Integrating the actual marginal partition

Weighted component expectations recover the original expectation, including
zero-mass parts. For a nonnull component, finite first and second moments
pass to its affine noise. The centered second-moment identity below uses a
nonzero scale and retains the original component mean explicitly.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- Expectations against the two actual components recombine to the original
expectation. Null parts cause no division: their weight is zero. -/
theorem integral_marginal_partition (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) {f : ℝ → ℝ} (hf : Integrable f (P : Measure ℝ)) :
    (P Sᶜ : ℝ) * (∫ x, f x ∂(partitionComponent P Sᶜ : Measure ℝ)) +
      (P S : ℝ) * (∫ x, f x ∂(partitionComponent P S : Measure ℝ)) =
      ∫ x, f x ∂(P : Measure ℝ) := by
  have h0 : Integrable f (P Sᶜ • (partitionComponent P Sᶜ : Measure ℝ)) := by
    rw [mass_smul_partitionComponent]
    exact hf.restrict
  have h1 : Integrable f (P S • (partitionComponent P S : Measure ℝ)) := by
    rw [mass_smul_partitionComponent]
    exact hf.restrict
  have h := congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ) (marginal_partition P S hS)
  rw [integral_add_measure h0 h1, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure] at h
  simpa only [NNReal.smul_def, smul_eq_mul] using h

private theorem integrable_centered_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x) μ)
    (hs : Integrable (fun x : ℝ => x ^ 2) μ) (a : ℝ) :
    Integrable (fun x : ℝ => (x - a) ^ 2) μ := by
  convert (hs.sub (hi.const_mul (2 * a))).add (integrable_const (a ^ 2)) using 1
  ext x
  dsimp
  ring

/-- Finite first and second moments of the original law give a finite second
moment for the actual affine noise on a nonnull part. -/
theorem partitionNoise_integrable_sq (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (hi : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (hs : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ)) (a d : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (partitionNoise P S a d) := by
  unfold partitionNoise
  apply (integrable_map_measure (g := fun x : ℝ => x ^ 2) (by fun_prop)
    (show AEMeasurable (fun x : ℝ => (x - a) / d)
      (partitionComponent P S : Measure ℝ) by fun_prop)).2
  simpa only [Function.comp_def, div_pow] using
    (integrable_centered_sq (partitionComponent P S : Measure ℝ)
      (integrable_partitionComponent P S hS hi)
      (integrable_partitionComponent P S hS hs) a).div_const (d ^ 2)

/-- The second moment after affine centering, before imposing any relation
between `a` and the component mean. -/
theorem partitionNoise_second_moment (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (hi : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (hs : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ))
    (a d : ℝ) (hd : d ≠ 0) :
    d ^ 2 * (∫ x : ℝ, x ^ 2 ∂partitionNoise P S a d) =
      (∫ x : ℝ, x ^ 2 ∂(partitionComponent P S : Measure ℝ)) -
        2 * a * (∫ x : ℝ, x ∂(partitionComponent P S : Measure ℝ)) + a ^ 2 := by
  have hci := integrable_partitionComponent P S hS hi
  have hcs := integrable_partitionComponent P S hS hs
  have hsub : Integrable (fun x : ℝ => x ^ 2 - (2 * a) * x)
      (partitionComponent P S : Measure ℝ) := hcs.sub (hci.const_mul (2 * a))
  have hpoly : (fun x : ℝ => (x - a) ^ 2) =
      fun x : ℝ => x ^ 2 - (2 * a) * x + a ^ 2 := by
    ext x
    ring
  unfold partitionNoise
  rw [integral_map (f := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div, hpoly, integral_add hsub (integrable_const _),
    integral_sub hcs (hci.const_mul _), integral_const_mul]
  simp only [integral_const, smul_eq_mul]
  simp
  field_simp

end BerryEsseen.Mixture
