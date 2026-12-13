module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# One common family of noises for every count

At count `j`, the first `j` coordinates use the label-one noise and the rest
use the label-zero noise. The total position includes the count itself.
Switching one coordinate changes that position by exactly `1 + U₁ - U₀`.
These identities use actual finite sums; independence is a separate property
of the paired random variables, used when estimating moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

def commonNoiseSum (n j : ℕ) (U₀ U₁ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if i.val < j then U₁ i else U₀ i

def commonCountPosition (n j : ℕ) (U₀ U₁ : Fin n → ℝ) : ℝ :=
  (j : ℝ) + commonNoiseSum n j U₀ U₁

theorem commonNoiseSum_zero (n : ℕ) (U₀ U₁ : Fin n → ℝ) :
    commonNoiseSum n 0 U₀ U₁ = ∑ i : Fin n, U₀ i := by
  simp [commonNoiseSum]

theorem commonNoiseSum_full (n : ℕ) (U₀ U₁ : Fin n → ℝ) :
    commonNoiseSum n n U₀ U₁ = ∑ i : Fin n, U₁ i := by
  simp [commonNoiseSum]

/-- The single-coordinate replacement identity, including the first and
last legal transitions. -/
theorem commonNoiseSum_succ_sub (n j : ℕ) (hj : j < n) (U₀ U₁ : Fin n → ℝ) :
    commonNoiseSum n (j + 1) U₀ U₁ - commonNoiseSum n j U₀ U₁ =
      U₁ ⟨j, hj⟩ - U₀ ⟨j, hj⟩ := by
  classical
  unfold commonNoiseSum
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
  · simp
  · intro i _ hne
    have hv : i.val ≠ j := fun he => hne (Fin.ext he)
    have hiff : i.val < j + 1 ↔ i.val < j := by omega
    simp only [hiff, sub_self]
  · simp

theorem commonCountPosition_succ_sub (n j : ℕ) (hj : j < n) (U₀ U₁ : Fin n → ℝ) :
    commonCountPosition n (j + 1) U₀ U₁ - commonCountPosition n j U₀ U₁ =
      1 + U₁ ⟨j, hj⟩ - U₀ ⟨j, hj⟩ := by
  have h := commonNoiseSum_succ_sub n j hj U₀ U₁
  unfold commonCountPosition
  push_cast
  linarith

/-- The manuscript's inward-support assumptions imply the positive spacing
needed by the count staircase. Positivity of `c` is imposed by that consumer. -/
theorem commonCountPosition_gap (n : ℕ) (U₀ U₁ : Fin n → ℝ)
    {a₀ a₁ d₀ c : ℝ}
    (h₀ : ∀ i, U₀ i ≤ a₀) (h₁ : ∀ i, -a₁ ≤ U₁ i)
    (hd : a₀ + a₁ ≤ d₀) (hc : c ≤ 1 - d₀) :
    ∀ j, j < n → c ≤ commonCountPosition n (j + 1) U₀ U₁ -
      commonCountPosition n j U₀ U₁ := by
  intro j hj
  rw [commonCountPosition_succ_sub n j hj]
  linarith [h₀ ⟨j, hj⟩, h₁ ⟨j, hj⟩]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {U₀ U₁ : Fin n → Ω → ℝ}

theorem measurable_commonNoiseSum (h₀ : ∀ i, Measurable (U₀ i))
    (h₁ : ∀ i, Measurable (U₁ i)) (j : ℕ) :
    Measurable (fun ω => commonNoiseSum n j (fun i => U₀ i ω) (fun i => U₁ i ω)) := by
  apply Finset.measurable_sum
  intro i _
  by_cases hi : i.val < j
  · simpa only [ite_eq_left hi] using h₁ i
  · simpa only [ite_eq_right hi] using h₀ i

theorem measurable_commonCountPosition (h₀ : ∀ i, Measurable (U₀ i))
    (h₁ : ∀ i, Measurable (U₁ i)) (j : ℕ) :
    Measurable (fun ω => commonCountPosition n j (fun i => U₀ i ω) (fun i => U₁ i ω)) :=
  measurable_const.add (measurable_commonNoiseSum h₀ h₁ j)

theorem integrable_commonNoiseSum (h₀ : ∀ i, Integrable (U₀ i) μ)
    (h₁ : ∀ i, Integrable (U₁ i) μ) (j : ℕ) :
    Integrable (fun ω => commonNoiseSum n j (fun i => U₀ i ω) (fun i => U₁ i ω)) μ := by
  apply integrable_finsetSum
  intro i _
  by_cases hi : i.val < j
  · simpa only [ite_eq_left hi] using h₁ i
  · simpa only [ite_eq_right hi] using h₀ i

/-- Choosing one coordinate of each independent pair preserves mutual
independence. No independence of the two entries within a pair is needed. -/
theorem independent_selectedNoise
    (hInd : iIndepFun (fun i ω => (U₀ i ω, U₁ i ω)) μ) (j : ℕ) :
    iIndepFun (fun i ω => if i.val < j then U₁ i ω else U₀ i ω) μ := by
  let g (i : Fin n) (x : ℝ × ℝ) : ℝ := if i.val < j then x.2 else x.1
  have hg : ∀ i, Measurable (g i) := by
    intro i
    dsimp [g]
    split <;> fun_prop
  exact hInd.comp g hg

end RandomVariables

end BerryEsseen
