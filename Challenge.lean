module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The sharp i.i.d. Berry–Esseen constant
Each positive sample size has the same supremum over all standardized laws
as over standardized two-point laws. These constants are strictly below
Esseen's constant and converge to it. In particular no smaller constant
works for every sample size. The distance uses closed half-lines.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BerryEsseen

/-- Esseen's constant. -/
def esseenConstant : ℝ := (3 + Real.sqrt 10) / (6 * Real.sqrt (2 * Real.pi))

/-- Third absolute moment of a single summand. -/
def thirdAbsoluteMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ 3 ∂(P : Measure ℝ)

/-- Centered laws with unit variance and finite third absolute moment. -/
structure StandardizedLaw (P : ProbabilityMeasure ℝ) : Prop where
  integrable_abs_cube : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)
  mean_zero : (∫ x : ℝ, x ∂(P : Measure ℝ)) = 0
  second_moment_one : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 1

/-- Sum of the observations divided by the square root of the sample size. -/
def normalizedSum (n : ℕ) (sample : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, sample i) / Real.sqrt (n : ℝ)

/-- Distribution under the product of n copies of the given law. -/
def normalizedSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (normalizedSum n)

/-- Probability of the closed half-line ending at x. -/
def closedCDF (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Set.Iic x)

/-- Standard normal distribution function. -/
def gaussianCDF (x : ℝ) : ℝ := closedCDF (gaussianReal 0 1) x

/-- Absolute discrepancy at a threshold. -/
def cdfError (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |closedCDF (normalizedSumLaw P n) x - gaussianCDF x|

/-- Kolmogorov distance from the standard normal law. -/
def kolmogorovDistance (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (cdfError P n))

/-- Distance multiplied by √n and divided by the third absolute moment. -/
def normalizedScore (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * kolmogorovDistance P n / thirdAbsoluteMoment P

/-- Scores over all admissible summand laws. -/
def scoreSet (n : ℕ) : Set ℝ :=
  {c | ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ c = normalizedScore P n}

/-- Optimal constant at sample size n. -/
def optimalConstant (n : ℕ) : ℝ := sSup (scoreSet n)

/-- Bernoulli(p) centered and divided by its standard deviation. -/
def standardizedBernoulli (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  (bernoulliMeasure ((1-p) / Real.sqrt (p*(1-p)))
    (-p / Real.sqrt (p*(1-p))) ⟨p, hp.1.le, hp.2.le⟩).toProbabilityMeasure

end BerryEsseen
open BerryEsseen

/-- Scores over all standardized two-point laws. -/
def Zolotarev.Bridge.binaryScores (n : ℕ) : Set ℝ :=
  {c | ∃ (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1), c = normalizedScore (standardizedBernoulli p hp) n}

/-- Optimal two-point constant at sample size n. -/
def Zolotarev.Bridge.CQ (n : ℕ) : ℝ := sSup (Zolotarev.Bridge.binaryScores n)

/-- Sharp i.i.d. inequality, two-point optimality, strictness and sharpness in the limit. -/
theorem SharpIID.zolotarev :
    (∀ n : ℕ, 1 ≤ n → ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → optimalConstant n = Zolotarev.Bridge.CQ n ∧ optimalConstant n < esseenConstant) ∧
    IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant ∧
    Tendsto optimalConstant atTop (𝓝 esseenConstant) := by
  sorry
