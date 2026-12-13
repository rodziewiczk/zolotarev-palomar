module

public import BerryEsseen.Probability.MarginalPartition
public import BerryEsseen.Probability.AffineSum
public import BerryEsseen.Probability.BinomialMixture
public import BerryEsseen.Probability.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The common count mixture for an actual original iid marginal

Both label laws are constructed from the same probability measure by
normalizing its restrictions. Their affine coordinates use centers `a` and
`a+d`. The original raw threshold `H` becomes `(H-n*a)/d`, with `d>0`.
Neither the marginal decomposition nor the count-law identity is assumed.

These are probability identities: support, centering and analytic acquisition
of parameters are separate obligations for using them in inequalities.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- The noise coordinate of an actual normalized part of the marginal. -/
def partitionNoise (P : ProbabilityMeasure ℝ) (S : Set ℝ) (a d : ℝ) : Measure ℝ :=
  (partitionComponent P S : Measure ℝ).map (fun x => (x - a) / d)

instance partitionNoise_isProbability (P : ProbabilityMeasure ℝ) (S : Set ℝ) (a d : ℝ) :
    IsProbabilityMeasure (partitionNoise P S a d) := by
  unfold partitionNoise
  infer_instance

/-- Restoring the unit label translates the second noise center back to the
first affine frame. The nonzero scale is explicit. -/
theorem shiftOne_partitionNoise (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (a d : ℝ) (hd : d ≠ 0) :
    shiftOneLaw (partitionNoise P S (a + d) d) = partitionNoise P S a d := by
  unfold shiftOneLaw partitionNoise
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  field_simp [hd]
  ring

/-- The two constructed noise laws decompose the affine image of the actual
original marginal. This includes zero-mass labels. -/
theorem affine_marginal_partition (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (a d : ℝ) (hd : d ≠ 0) :
    (P : Measure ℝ).map (fun x => (x - a) / d) =
      P Sᶜ • partitionNoise P Sᶜ a d +
        P S • shiftOneLaw (partitionNoise P S (a + d) d) := by
  have hf : Measurable (fun x : ℝ => (x - a) / d) := by fun_prop
  calc
    (P : Measure ℝ).map (fun x => (x - a) / d) =
      (P Sᶜ • (partitionComponent P Sᶜ : Measure ℝ) +
        P S • (partitionComponent P S : Measure ℝ)).map (fun x => (x - a) / d) := by
          rw [marginal_partition P S hS]
    _ = P Sᶜ • partitionNoise P Sᶜ a d + P S • partitionNoise P S a d := by
      rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
        Measure.map_smul _ hf.aemeasurable]
      rfl
    _ = _ := by rw [shiftOne_partitionNoise P S a d hd]

/-- The actual original iid closed CDF is exactly the binomial mixture of the
common count positions made from its two normalized parts. No moment or
atomlessness assumption is needed, and the identity includes `n=0`. -/
theorem original_iid_closedProbability_commonNoise (P : ProbabilityMeasure ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) (a d : ℝ) (hd : 0 < d) (n : ℕ) (H : ℝ) :
    let ν₀ := partitionNoise P Sᶜ a d
    let ν₁ := partitionNoise P S (a + d) d
    (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {x | (∑ i : Fin n, x i) ≤ H} =
      ∑ j ∈ Finset.range (n + 1), (binomialWeight n (P Sᶜ) (P S) j : ℝ) *
        (pairedNoiseLaw ν₀ ν₁ n).real
          {ω | commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            (H - (n : ℝ) * a) / d} := by
  dsimp only
  rw [raw_sum_closedProbability_affine (P : Measure ℝ) a d hd n H,
    affine_marginal_partition P S hS a d hd.ne']
  exact iid_closedProbability_commonNoise
    (partitionNoise P Sᶜ a d) (partitionNoise P S (a + d) d)
    (P Sᶜ) (P S) n ((H - (n : ℝ) * a) / d)

/-- At the raw threshold `n*a+d*(k+u)`, the count-space threshold is exactly
`k+u`; the centered noise phase is `u`, not the raw threshold. -/
theorem original_iid_closedProbability_commonNoise_phase (P : ProbabilityMeasure ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) (a d : ℝ) (hd : 0 < d)
    (n k : ℕ) (u : ℝ) :
    let ν₀ := partitionNoise P Sᶜ a d
    let ν₁ := partitionNoise P S (a + d) d
    (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {x | (∑ i : Fin n, x i) ≤ (n : ℝ) * a + d * ((k : ℝ) + u)} =
      ∑ j ∈ Finset.range (n + 1), (binomialWeight n (P Sᶜ) (P S) j : ℝ) *
        (pairedNoiseLaw ν₀ ν₁ n).real
          {ω | commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            (k : ℝ) + u} := by
  have h := original_iid_closedProbability_commonNoise P S hS a d hd n
    ((n : ℝ) * a + d * ((k : ℝ) + u))
  have he : ((n : ℝ) * a + d * ((k : ℝ) + u) - (n : ℝ) * a) / d =
      (k : ℝ) + u := by
    field_simp [hd.ne']
    ring
  simpa only [he] using h

/-- The same identity in the normalized-sum CDF used by the main targets.
The positive-index premise is required only for this normalization. -/
theorem normalized_iid_closedCDF_commonNoise (P : ProbabilityMeasure ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) (a d : ℝ) (hd : 0 < d)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    let ν₀ := partitionNoise P Sᶜ a d
    let ν₁ := partitionNoise P S (a + d) d
    closedCDF (normalizedSumLaw P n) (H / Real.sqrt (n : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), (binomialWeight n (P Sᶜ) (P S) j : ℝ) *
        (pairedNoiseLaw ν₀ ν₁ n).real
          {ω | commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            (H - (n : ℝ) * a) / d} := by
  rw [closedCDF_normalizedSumLaw_raw P n hn H]
  exact original_iid_closedProbability_commonNoise P S hS a d hd n H

end BerryEsseen.Mixture
