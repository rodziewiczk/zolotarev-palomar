module

public import BerryEsseen.Probability.PartitionSecondMoments

/-!
# Cubic moments of actual affine partition laws

Finite first, second and third absolute moments pass to each nonnull
conditional component and its affine noise. The reconstruction identity
uses the same component law and retains the nonzero affine scale.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- Absolute cubic integrability gives signed cubic integrability. -/
theorem integrable_cube_of_abs_cube (μ : Measure ℝ)
    (h : Integrable (fun x : ℝ => |x| ^ 3) μ) :
    Integrable (fun x : ℝ => x ^ 3) μ := by
  apply (integrable_norm_iff (show AEStronglyMeasurable (fun x : ℝ => x ^ 3) μ by fun_prop)).mp
  simpa only [Real.norm_eq_abs, abs_pow] using h

private theorem integrable_centered_cube (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ)
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ => x ^ 3) μ) (a : ℝ) :
    Integrable (fun x : ℝ => (x - a) ^ 3) μ := by
  convert (((h3.sub (h2.const_mul (3 * a))).add (h1.const_mul (3 * a ^ 2))).sub
    (integrable_const (a ^ 3))) using 1
  funext x
  dsimp
  ring

/-- The actual affine partition noise has a finite signed cubic moment. -/
theorem partitionNoise_integrable_cube (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (h1 : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (h2 : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ))
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)) (a d : ℝ) :
    Integrable (fun x : ℝ => x ^ 3) (partitionNoise P S a d) := by
  unfold partitionNoise
  apply (integrable_map_measure (g := fun x : ℝ => x ^ 3) (by fun_prop)
    (show AEMeasurable (fun x : ℝ => (x - a) / d)
      (partitionComponent P S : Measure ℝ) by fun_prop)).2
  simpa only [Function.comp_def, div_pow] using
    (integrable_centered_cube (partitionComponent P S : Measure ℝ)
      (integrable_partitionComponent P S hS h1)
      (integrable_partitionComponent P S hS h2)
      (integrable_partitionComponent P S hS (integrable_cube_of_abs_cube _ h3)) a).div_const (d ^ 3)

/-- The same affine noise has a finite absolute third moment. -/
theorem partitionNoise_integrable_abs_cube (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : P S ≠ 0) (h1 : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (h2 : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ))
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)) (a d : ℝ) :
    Integrable (fun x : ℝ => |x| ^ 3) (partitionNoise P S a d) := by
  simpa only [Real.norm_eq_abs, abs_pow] using
    (partitionNoise_integrable_cube P S hS h1 h2 h3 a d).norm

/-- Undoing the affine coordinates recovers the component's actual absolute
third moment. Measurability suffices for this integral identity; applications
separately establish moment finiteness. -/
theorem partitionNoise_reconstruct_abs_cube (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (a d : ℝ) (hd : d ≠ 0) :
    (∫ u : ℝ, |a + d * u| ^ 3 ∂partitionNoise P S a d) =
      ∫ x : ℝ, |x| ^ 3 ∂(partitionComponent P S : Measure ℝ) := by
  unfold partitionNoise
  rw [integral_map (f := fun u : ℝ => |a + d * u| ^ 3) (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [mul_div_cancel₀ _ hd]
  simp

/-- A centered cubic expansion keeps its signed cubic moment. -/
theorem integral_add_cube_of_centered (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ)
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ => x ^ 3) μ)
    (hmean : (∫ x : ℝ, x ∂μ) = 0) (a : ℝ) :
    (∫ x : ℝ, (a + x) ^ 3 ∂μ) = a ^ 3 + 3 * a * (∫ x : ℝ, x ^ 2 ∂μ) +
      ∫ x : ℝ, x ^ 3 ∂μ := by
  have he : (fun x : ℝ => (a + x) ^ 3) =
      fun x : ℝ => ((a ^ 3 + (3 * a ^ 2) * x) + (3 * a) * x ^ 2) + x ^ 3 := by
    funext x
    ring
  have hi1 := integral_add (integrable_const (a ^ 3)) (h1.const_mul (3 * a ^ 2))
  have hi2 := integral_add ((integrable_const (a ^ 3)).add (h1.const_mul (3 * a ^ 2)))
    (h2.const_mul (3 * a))
  have hi3 := integral_add
    (((integrable_const (a ^ 3)).add (h1.const_mul (3 * a ^ 2))).add (h2.const_mul (3 * a))) h3
  simp only [Pi.add_apply] at hi1 hi2 hi3
  rw [he, hi3, hi2, hi1, integral_const_mul, integral_const_mul, hmean]
  simp

/-- The negative sign-class expansion reverses the cubic moment's sign. -/
theorem integral_sub_cube_of_centered (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ)
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ => x ^ 3) μ)
    (hmean : (∫ x : ℝ, x ∂μ) = 0) (a : ℝ) :
    (∫ x : ℝ, (a - x) ^ 3 ∂μ) = a ^ 3 + 3 * a * (∫ x : ℝ, x ^ 2 ∂μ) -
      ∫ x : ℝ, x ^ 3 ∂μ := by
  have he : (fun x : ℝ => (a - x) ^ 3) =
      fun x : ℝ => ((a ^ 3 - (3 * a ^ 2) * x) + (3 * a) * x ^ 2) - x ^ 3 := by
    funext x
    ring
  have hi1 := integral_sub (integrable_const (a ^ 3)) (h1.const_mul (3 * a ^ 2))
  have hi2 := integral_add ((integrable_const (a ^ 3)).sub (h1.const_mul (3 * a ^ 2)))
    (h2.const_mul (3 * a))
  have hi3 := integral_sub
    (((integrable_const (a ^ 3)).sub (h1.const_mul (3 * a ^ 2))).add (h2.const_mul (3 * a))) h3
  simp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2 hi3
  rw [he, hi3, hi2, hi1, integral_const_mul, integral_const_mul, hmean]
  simp

end BerryEsseen.Mixture
