module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.FunProp

/-!
# Decomposing an actual marginal into two probability laws

Normalize the restrictions to a measurable set and its complement. When a
part has zero mass its normalized law is an arbitrary probability law, but
its coefficient is zero. Thus the decomposition includes degenerate labels
without conditioning on a null event or dividing by its mass in the theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- A genuine probability law on a part of the marginal, with a total
definition also for zero-mass parts. -/
def partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ) : ProbabilityMeasure ℝ :=
  FiniteMeasure.normalize (⟨(P : Measure ℝ).restrict S, inferInstance⟩ : FiniteMeasure ℝ)

/-- Multiplying the component by its actual label mass recovers the restriction,
including the case of a zero-mass label. -/
theorem mass_smul_partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ) :
    P S • (partitionComponent P S : Measure ℝ) = (P : Measure ℝ).restrict S := by
  let ν : FiniteMeasure ℝ := ⟨(P : Measure ℝ).restrict S, inferInstance⟩
  have h := congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ))
    ν.self_eq_mass_smul_normalize.symm
  have hm : ν.mass = P S := by
    simp [ν, FiniteMeasure.mass, ProbabilityMeasure.coeFn_def, Measure.restrict_apply]
  simpa only [FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hm, ν,
    partitionComponent, FiniteMeasure.toMeasure_mk] using h

/-- The original law is the weighted sum of its two actual normalized parts. -/
theorem marginal_partition (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) :
    P Sᶜ • (partitionComponent P Sᶜ : Measure ℝ) +
      P S • (partitionComponent P S : Measure ℝ) = (P : Measure ℝ) := by
  rw [mass_smul_partitionComponent, mass_smul_partitionComponent]
  exact Measure.restrict_compl_add_restrict hS

/-- The two label masses sum to one. -/
theorem partition_masses_add (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) : P Sᶜ + P S = 1 := by
  apply ENNReal.coe_injective
  simp only [ENNReal.coe_add, ENNReal.coe_one,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [add_comm, measure_add_measure_compl hS, measure_univ]

end BerryEsseen.Mixture
