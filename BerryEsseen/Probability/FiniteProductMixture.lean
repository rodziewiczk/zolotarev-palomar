module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring

/-!
# Expanding a finite product of one two-component marginal

The coordinate marginal is the same measure `a • ν₀ + b • ν₁` at every
position. Expanding on measurable rectangles yields a sum over the subset of
coordinates using the second component. No positivity beyond nonnegativity
of the coefficients is needed: zero coefficients and the empty product are
included. This is a measure identity, before grouping subsets by their sizes
or identifying any original-law conditional decomposition.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace BerryEsseen.Mixture

private theorem subset_product_factor (n : ℕ) (a b : ℝ≥0∞)
    (f₀ f₁ : Fin n → ℝ≥0∞) (S : Finset (Fin n)) :
    (b ^ S.card * a ^ (n - S.card)) * (∏ i : Fin n, if i ∈ S then f₁ i else f₀ i) =
      (∏ i ∈ S, b * f₁ i) * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, a * f₀ i := by
  classical
  have hprod : (∏ i : Fin n, if i ∈ S then f₁ i else f₀ i) =
      (∏ i ∈ S, f₁ i) * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, f₀ i := by
    rw [Finset.prod_ite]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  have hcard : ((Finset.univ : Finset (Fin n)) \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, hcard]
  ring

/-- The exact finite product expansion of a common two-component marginal.
Finite component measures suffice; the weights need not sum to one. -/
theorem pi_two_component_mixture (ν₀ ν₁ : Measure ℝ)
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] (a b : ℝ≥0) (n : ℕ) :
    Measure.pi (fun _ : Fin n => a • ν₀ + b • ν₁) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (b ^ S.card * a ^ (n - S.card)) •
          Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀) := by
  classical
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_pow]
  have hcomm :
      (∏ i : Fin n, ((a : ℝ≥0∞) * ν₀ (s i) + (b : ℝ≥0∞) * ν₁ (s i))) =
      ∏ i : Fin n, ((b : ℝ≥0∞) * ν₁ (s i) + (a : ℝ≥0∞) * ν₀ (s i)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact add_comm _ _
  rw [hcomm, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  have : ∀ i : Fin n, IsFiniteMeasure (if i ∈ S then ν₁ else ν₀) := by
    intro i
    split <;> infer_instance
  rw [Measure.pi_pi]
  have hval (i : Fin n) : (if i ∈ S then ν₁ else ν₀) (s i) =
      if i ∈ S then ν₁ (s i) else ν₀ (s i) := by
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte]
  simp_rw [hval]
  exact subset_product_factor n a b (fun i => ν₀ (s i)) (fun i => ν₁ (s i)) S

end BerryEsseen.Mixture
