module

public import BerryEsseen.Probability.Basic
public import BerryEsseen.Analysis.BernoulliRhoBounds
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The actual standardized Bernoulli law

For `0 < p < 1`, the negative atom `-p / sqrt(p(1-p))` has mass
`1-p`, and the positive atom `(1-p) / sqrt(p(1-p))` has mass `p`.
The resulting Borel probability measure satisfies exactly `StandardizedLaw`,
and its third absolute moment is the scalar function `rhoB` used in the
analytic estimates. No claim about a sum law or its CDF is made here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The standardized two-point law, parametrized by its positive-atom mass. -/
def standardizedBernoulli (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityMeasure ℝ :=
  (bernoulliMeasure ((1-p) / Real.sqrt (p*(1-p)))
    (-p / Real.sqrt (p*(1-p))) ⟨p, hp.1.le, hp.2.le⟩).toProbabilityMeasure

/-- Explicit measure identity, with the negative component written first. -/
theorem standardizedBernoulli_coe (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (standardizedBernoulli p hp : Measure ℝ) =
      ENNReal.ofReal (1-p) • Measure.dirac (-p / Real.sqrt (p*(1-p))) +
      ENNReal.ofReal p • Measure.dirac ((1-p) / Real.sqrt (p*(1-p))) := by
  unfold standardizedBernoulli
  rw [Measure.coe_toProbabilityMeasure, bernoulliMeasure_def, add_comm]
  congr 1 <;> congr 1 <;> ext <;>
    simp [hp.1.le, sub_nonneg.mpr hp.2.le]

/-- Integration against this law is the explicit weighted two-point sum. -/
theorem integral_standardizedBernoulli (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : ℝ → ℝ) :
    (∫ x, f x ∂(standardizedBernoulli p hp : Measure ℝ)) =
      (1-p) * f (-p / Real.sqrt (p*(1-p))) +
      p * f ((1-p) / Real.sqrt (p*(1-p))) := by
  unfold standardizedBernoulli
  rw [Measure.coe_toProbabilityMeasure, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-- Every real-valued function is integrable against a law with two atoms. -/
theorem integrable_standardizedBernoulli (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : ℝ → ℝ) : Integrable f (standardizedBernoulli p hp : Measure ℝ) :=
  integrable_bernoulliMeasure _ _ _ f

/-- The parameter really is the strictly positive sign-class probability. -/
theorem standardizedBernoulli_positive_mass (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (standardizedBernoulli p hp (Set.Ioi 0) : ℝ) = p := by
  have hs := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  change (bernoulliMeasure ((1-p) / Real.sqrt (p*(1-p)))
    (-p / Real.sqrt (p*(1-p))) ⟨p, hp.1.le, hp.2.le⟩).real (Set.Ioi 0) = p
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ measurableSet_Ioi
    (div_pos (sub_pos.mpr hp.2) hs)
    (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1.le) hs.le))

/-- The law has zero mean, unit second moment and finite absolute third moment. -/
theorem standardizedBernoulli_standardized (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : StandardizedLaw (standardizedBernoulli p hp) := by
  have hv := mul_one_sub_pos_of_mem_Ioo hp
  have hs := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  constructor
  · exact integrable_standardizedBernoulli p hp _
  · rw [integral_standardizedBernoulli]
    ring
  · rw [integral_standardizedBernoulli]
    calc
      (1-p) * (-p / Real.sqrt (p*(1-p)))^2 +
          p * ((1-p) / Real.sqrt (p*(1-p)))^2 =
          (p*(1-p)) / (Real.sqrt (p*(1-p)))^2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hv.le, div_self hv.ne']

/-- The scalar Bernoulli third moment is the moment of the actual measure. -/
theorem thirdAbsoluteMoment_standardizedBernoulli (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    thirdAbsoluteMoment (standardizedBernoulli p hp) = rhoB p := by
  have hv := mul_one_sub_pos_of_mem_Ioo hp
  have hs := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  unfold thirdAbsoluteMoment
  rw [integral_standardizedBernoulli]
  rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hs),
    abs_of_pos (div_pos (sub_pos.mpr hp.2) hs)]
  have hcube : (Real.sqrt (p*(1-p)))^3 = Real.sqrt (p*(1-p)) * (p*(1-p)) := by
    calc
      (Real.sqrt (p*(1-p)))^3 = Real.sqrt (p*(1-p)) * (Real.sqrt (p*(1-p)))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hv.le]
  calc
    (1-p) * (-(-p / Real.sqrt (p*(1-p))))^3 +
        p * ((1-p) / Real.sqrt (p*(1-p)))^3 =
        (p*(1-p)) * (1-2*p*(1-p)) / (Real.sqrt (p*(1-p)))^3 := by ring
    _ = rhoB p := by
      rw [hcube, rhoB]
      field_simp [hv.ne']
      rw [div_eq_iff hv.ne']
      ring

end BerryEsseen
