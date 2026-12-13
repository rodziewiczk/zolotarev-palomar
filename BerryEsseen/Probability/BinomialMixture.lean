module

public import BerryEsseen.Probability.FiniteProductMixture
public import BerryEsseen.Probability.CountPermutation
public import BerryEsseen.Probability.CountGrouping
public import BerryEsseen.Probability.CommonNoiseLaw

/-!
# The exact iid binomial mixture of common count laws

The finite product is expanded over all label subsets, each subset is
reindexed to the canonical initial segment, and subsets are grouped by their
cardinality. The result is an equality of actual measures and hence preserves
closed-threshold atoms. Zero label weights and the empty sample are included.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- Exact count weight for label-zero mass `a` and label-one mass `b`. -/
def binomialWeight (n : ℕ) (a b : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (n.choose k : ℝ≥0) * b ^ k * a ^ (n - k)

/-- Every legal count has positive weight when both labels have positive mass. -/
theorem binomialWeight_pos (n k : ℕ) (a b : ℝ≥0) (hkn : k ≤ n)
    (ha : 0 < a) (hb : 0 < b) : 0 < binomialWeight n a b k := by
  have hchoose : (0 : ℝ≥0) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  unfold binomialWeight
  exact mul_pos (mul_pos hchoose (pow_pos hb _)) (pow_pos ha _)

/-- The count weights have exactly the mass of the original product measure. -/
theorem sum_binomialWeight (n : ℕ) (a b : ℝ≥0) :
    (∑ k ∈ Finset.range (n + 1), binomialWeight n a b k) = (a + b) ^ n := by
  rw [add_comm a b, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  unfold binomialWeight
  ring

/-- The actual iid sum law is a binomially weighted sum of canonical component
sum laws. This identity does not require the weights to sum to one. -/
theorem iid_sum_law_two_component (ν₀ ν₁ : Measure ℝ)
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] (a b : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => a • ν₀ + b • ν₁)).map
        (fun x : Fin n → ℝ => ∑ i, x i) =
      ∑ k ∈ Finset.range (n + 1), binomialWeight n a b k •
        (Measure.pi (fun i : Fin n => if i.val < k then ν₁ else ν₀)).map
          (fun x : Fin n → ℝ => ∑ i, x i) := by
  classical
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  rw [pi_two_component_mixture, Measure.map_finset_sum hsum.aemeasurable]
  simp_rw [Measure.map_smul _ hsum.aemeasurable, selected_sum_law_eq_prefix]
  exact sum_subsets_weighted_by_count n a b
    (fun k => (Measure.pi (fun i : Fin n => if i.val < k then ν₁ else ν₀)).map
      (fun x : Fin n → ℝ => ∑ i, x i))

/-- Equality with the common paired-noise count construction. Each component
law is proved to match; the equality of laws is not a supplied premise. -/
theorem iid_sum_law_commonNoise (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (a b : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => a • ν₀ + b • shiftOneLaw ν₁)).map
        (fun x : Fin n → ℝ => ∑ i, x i) =
      ∑ k ∈ Finset.range (n + 1), binomialWeight n a b k •
        (pairedNoiseLaw ν₀ ν₁ n).map
          (fun ω => commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2)) := by
  rw [iid_sum_law_two_component]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [commonCountPosition_law ν₀ ν₁ n k hkn]

/-- Real probabilities of the finite measure sum, with finiteness established
before converting from extended nonnegative reals. -/
theorem real_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (E : Set ℝ) :
    (∑ i ∈ s, μ i).real E = ∑ i ∈ s, (μ i).real E := by
  simp only [Measure.real, Measure.finsetSum_apply]
  exact ENNReal.toReal_sum (fun i _ => measure_ne_top (μ i) E)

/-- The exact closed-CDF mixture identity. All events are closed at the
threshold, and the coefficient at each count is the actual binomial weight. -/
theorem iid_closedProbability_commonNoise (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (a b : ℝ≥0) (n : ℕ) (H : ℝ) :
    (Measure.pi (fun _ : Fin n => a • ν₀ + b • shiftOneLaw ν₁)).real
        {x | (∑ i : Fin n, x i) ≤ H} =
      ∑ k ∈ Finset.range (n + 1), (binomialWeight n a b k : ℝ) *
        (pairedNoiseLaw ν₀ ν₁ n).real
          {ω | commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2) ≤ H} := by
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  have hpos (k : ℕ) : Measurable (fun ω : Fin n → ℝ × ℝ =>
      commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2)) :=
    measurable_commonCountPosition (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) k
  have h := congrArg (fun μ : Measure ℝ => μ.real (Set.Iic H))
    (iid_sum_law_commonNoise ν₀ ν₁ a b n)
  rw [real_finset_sum] at h
  simp only [measureReal_nnreal_smul_apply,
    map_measureReal_apply hsum measurableSet_Iic,
    map_measureReal_apply (hpos _) measurableSet_Iic] at h
  exact h

end BerryEsseen.Mixture
