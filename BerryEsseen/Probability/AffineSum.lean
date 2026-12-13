module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FunProp

/-!
# Affine coordinates for an actual iid sum

Transforming every coordinate by `(x - a) / d` transforms the sum threshold
by `(H - n*a) / d`, provided `d > 0`. The finite product pushforward is proved
from coordinatewise measure transport. The closed-event identity retains
all threshold atoms, and it also holds for the empty sum `n = 0`.
-/

public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- Exact affine identity for the raw sum, including the empty index set.
No positivity or nonzero assumption is needed for this algebraic identity. -/
theorem sum_affine_coordinates (n : ℕ) (a d : ℝ) (x : Fin n → ℝ) :
    (∑ i, (x i - a) / d) = ((∑ i, x i) - (n : ℝ) * a) / d := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The closed raw-sum events agree under the positive affine rescaling.
The same weak inequality is used on both sides, so collisions are preserved. -/
theorem sum_affine_coordinates_le_iff (n : ℕ) (a d H : ℝ) (hd : 0 < d)
    (x : Fin n → ℝ) :
    (∑ i, (x i - a) / d) ≤ (H - (n : ℝ) * a) / d ↔ (∑ i, x i) ≤ H := by
  rw [sum_affine_coordinates, div_le_div_iff_of_pos_right hd]
  exact sub_le_sub_iff_right ((n : ℝ) * a)

/-- Coordinatewise affine transport commutes with the finite product.
Finite component measures suffice; probability measures are a special case. -/
theorem pi_affine_map (μ : Measure ℝ) [IsFiniteMeasure μ] (a d : ℝ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x i => (x i - a) / d) =
      Measure.pi (fun _ : Fin n => μ.map (fun x => (x - a) / d)) := by
  apply Measure.pi_map_pi (μ := fun _ : Fin n => μ)
    (f := fun _ : Fin n => fun x : ℝ => (x - a) / d)
  intro i
  exact (show Measurable (fun x : ℝ => (x - a) / d) by fun_prop).aemeasurable

/-- Equality of the actual closed raw-sum probabilities before and after the
affine coordinate change. It requires no moment or atomlessness assumptions. -/
theorem raw_sum_closedProbability_affine
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a d : ℝ) (hd : 0 < d) (n : ℕ) (H : ℝ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) ≤ H} =
      (Measure.pi (fun _ : Fin n => μ.map (fun x => (x - a) / d))).real
        {y | (∑ i, y i) ≤ (H - (n : ℝ) * a) / d} := by
  have hmap : Measurable (fun x : Fin n → ℝ => fun i => (x i - a) / d) := by
    fun_prop
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by
    fun_prop
  have hevent : (fun x : Fin n → ℝ => fun i => (x i - a) / d) ⁻¹'
      {y | (∑ i, y i) ≤ (H - (n : ℝ) * a) / d} =
        {x | (∑ i, x i) ≤ H} := by
    ext x
    exact sum_affine_coordinates_le_iff n a d H hd x
  unfold Measure.real
  rw [← pi_affine_map μ a d n,
    Measure.map_apply hmap (measurableSet_le hsum measurable_const), hevent]

end BerryEsseen.Mixture
