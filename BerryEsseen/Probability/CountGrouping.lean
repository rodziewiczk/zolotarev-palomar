module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Basic.NNReal.Basic

/-!
# Grouping label subsets by their count

Every subset of `Fin n` occurs once. Grouping by cardinality supplies the
binomial coefficient; no division by a label probability is used.
-/

public section

open scoped NNReal

namespace BerryEsseen.Mixture

/-- A sum over all label subsets, whose summand depends only on their count,
has exactly the binomial multiplicities, including the empty sample. -/
theorem sum_subsets_by_count {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S.card) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • f k := by
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.sum_powersetCard k (Finset.univ : Finset (Fin n)) f

/-- Exact weighted grouping for two label probabilities. Both probabilities
may be zero; the exponents retain the usual zeroth-power convention. -/
theorem sum_subsets_weighted_by_count {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]
    (n : ℕ) (a b : ℝ≥0) (f : ℕ → M) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (b ^ S.card * a ^ (n - S.card)) • f S.card) =
    ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ≥0) * b ^ k * a ^ (n - k)) • f k := by
  rw [sum_subsets_by_count n (fun k => (b ^ k * a ^ (n - k)) • f k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]
  simp only [mul_assoc]

end BerryEsseen.Mixture
