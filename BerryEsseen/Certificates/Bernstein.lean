module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Univariate Bernstein positivity and lower-bound soundness

This file provides a small, kernel-checked soundness mechanism for univariate
polynomial inequalities on `[0, 1]` and on closed intervals `[a, b]`, matching
the univariate case of manuscript Lemma `j:cert:bernstein`(i).

For degree `d` and index `i`, `bernsteinBasis d i t` is
`choose(d, i) * t ^ i * (1 - t) ^ (d - i)`. Using Mathlib's `bernsteinPolynomial`
and `bernstein` APIs, these basis polynomials are nonnegative on the closed unit
interval `[0, 1]` (including both endpoints) and sum to `1` everywhere. Hence an
expansion `P(t) = ∑ i : Fin (d + 1), b i * bernsteinBasis d i t` with `m ≤ b i`
for all `i` satisfies `m ≤ P(t)` for every `t ∈ [0, 1]`, and `0 < P(t)` whenever
`0 < m`.

External certificate generators are untrusted: to apply these lemmas to a target
polynomial, the caller must supply a Lean proof of the exact polynomial identity
relating the target expression to its Bernstein expansion.
-/

@[expose] public section

noncomputable section

open scoped unitInterval Polynomial

namespace BerryEsseen

/-- The degree-`d` Bernstein basis polynomial evaluated at a real point `t`:
`B(d, i, t) = choose(d, i) * t^i * (1 - t)^(d - i)`. -/
def bernsteinBasis (d i : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i)

/-- `bernsteinBasis` agrees everywhere with evaluation of Mathlib's algebraic
`bernsteinPolynomial ℝ d i`. -/
theorem bernsteinBasis_eq_eval (d i : ℕ) (t : ℝ) :
    bernsteinBasis d i t = (bernsteinPolynomial ℝ d i).eval t := by
  simp [bernsteinBasis, bernsteinPolynomial]

/-- On the closed unit interval `[0, 1]`, `bernsteinBasis` agrees with Mathlib's
bundled continuous Bernstein basis function `bernstein`. -/
theorem bernsteinBasis_eq_bernstein (d i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinBasis d i t = bernstein d i ⟨t, ht⟩ := by
  rw [bernstein_apply]
  rfl

/-- Every Bernstein basis function is nonnegative throughout `[0, 1]`,
including the endpoints `t = 0` and `t = 1`. -/
theorem bernsteinBasis_nonneg (d i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBasis d i t := by
  rw [bernsteinBasis_eq_bernstein d i ht]
  exact bernstein_nonneg

/-- Partition of unity for the degree-`d` Bernstein basis at every real `t`. -/
theorem sum_bernsteinBasis (d : ℕ) (t : ℝ) :
    (∑ i : Fin (d + 1), bernsteinBasis d i t) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bernsteinBasis d i t)]
  simp_rw [bernsteinBasis_eq_eval]
  rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ d, Polynomial.eval_one]

/-- Finite linear combination `∑_{i=0}^d b_i * B(d, i, t)` in the degree-`d`
Bernstein basis. -/
def bernsteinExpansion (d : ℕ) (b : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (d + 1), b i * bernsteinBasis d i t

/-- At the left endpoint `t = 0`, a Bernstein expansion evaluates to `b 0`. -/
theorem bernsteinExpansion_zero (d : ℕ) (b : Fin (d + 1) → ℝ) :
    bernsteinExpansion d b 0 = b 0 := by
  unfold bernsteinExpansion
  simp_rw [bernsteinBasis_eq_eval, bernsteinPolynomial.eval_at_0]
  have h : ∀ i : Fin (d + 1), ((i : ℕ) = 0 ↔ i = 0) := fun i => Fin.val_eq_zero_iff
  simp_rw [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- At the right endpoint `t = 1`, a Bernstein expansion evaluates to `b (Fin.last d)`. -/
theorem bernsteinExpansion_one (d : ℕ) (b : Fin (d + 1) → ℝ) :
    bernsteinExpansion d b 1 = b (Fin.last d) := by
  unfold bernsteinExpansion
  simp_rw [bernsteinBasis_eq_eval, bernsteinPolynomial.eval_at_1]
  have h : ∀ i : Fin (d + 1), ((i : ℕ) = d ↔ i = Fin.last d) := fun i =>
    ⟨fun hi => Fin.ext (hi.trans (Fin.val_last d).symm), fun hi => hi ▸ Fin.val_last d⟩
  simp_rw [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Core Bernstein lower-bound soundness on `[0, 1]`: if every Bernstein
coefficient is at least `m`, then the expansion is at least `m` throughout the
closed unit interval `[0, 1]` (with no sign restriction on `m`). -/
theorem bernsteinExpansion_ge_of_forall_ge {d : ℕ} {b : Fin (d + 1) → ℝ} {m : ℝ}
    (hb : ∀ i : Fin (d + 1), m ≤ b i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    m ≤ bernsteinExpansion d b t := by
  calc
    m = m * 1 := (mul_one m).symm
    _ = m * ∑ i : Fin (d + 1), bernsteinBasis d i t := by rw [sum_bernsteinBasis]
    _ = ∑ i : Fin (d + 1), m * bernsteinBasis d i t := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin (d + 1), b i * bernsteinBasis d i t := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hb i) (bernsteinBasis_nonneg d i ht)

/-- Strict positivity of a Bernstein expansion throughout `[0, 1]` when all
coefficients are bounded below by a positive margin `m > 0`. -/
theorem bernsteinExpansion_pos_of_forall_ge {d : ℕ} {b : Fin (d + 1) → ℝ} {m : ℝ}
    (hm : 0 < m) (hb : ∀ i : Fin (d + 1), m ≤ b i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < bernsteinExpansion d b t :=
  lt_of_lt_of_le hm (bernsteinExpansion_ge_of_forall_ge hb ht)

/-- Lower-bound soundness for any function `P` identified with a Bernstein
expansion on `[0, 1]`. -/
theorem bernstein_ge_on_unitInterval {d : ℕ} {P : ℝ → ℝ} {b : Fin (d + 1) → ℝ} {m : ℝ}
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = bernsteinExpansion d b t)
    (hb : ∀ i : Fin (d + 1), m ≤ b i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    m ≤ P t := by
  rw [hP t ht]
  exact bernsteinExpansion_ge_of_forall_ge hb ht

/-- Strict positivity throughout `[0, 1]` for any function `P` identified with a
Bernstein expansion whose coefficients are bounded below by `m > 0`. -/
theorem bernstein_pos_on_unitInterval {d : ℕ} {P : ℝ → ℝ} {b : Fin (d + 1) → ℝ} {m : ℝ}
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = bernsteinExpansion d b t)
    (hm : 0 < m) (hb : ∀ i : Fin (d + 1), m ≤ b i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < P t :=
  lt_of_lt_of_le hm (bernstein_ge_on_unitInterval hP hb ht)

/-- Nonnegativity throughout `[0, 1]` for any function `P` identified with a
Bernstein expansion with nonnegative coefficients. -/
theorem bernstein_nonneg_on_unitInterval {d : ℕ} {P : ℝ → ℝ} {b : Fin (d + 1) → ℝ}
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = bernsteinExpansion d b t)
    (hb : ∀ i : Fin (d + 1), 0 ≤ b i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P t :=
  bernstein_ge_on_unitInterval hP hb ht

/-- The normalized coordinate `(x - a) / (b - a)` maps the closed interval
`[a, b]` (with `a < b`) into the closed unit interval `[0, 1]`. -/
theorem affineUnitCoord_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, ?_⟩
  exact (div_le_one hba).mpr (by linarith [hx.2])

/-- Exact inversion of the affine parametrization `t ↦ a + (b - a) * t` when `a < b`. -/
theorem affineFromUnit_coord {a b x : ℝ} (hab : a < b) :
    a + (b - a) * ((x - a) / (b - a)) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [mul_div_cancel₀ _ hba]
  ring

/-- Closed-interval Bernstein lower-bound soundness on `[a, b]` via the affine
map `t ↦ a + (b - a) * t`. Both endpoints `x = a` and `x = b` are included. -/
theorem bernstein_ge_on_Icc {d : ℕ} {f : ℝ → ℝ} {a b m : ℝ} {c : Fin (d + 1) → ℝ}
    (hab : a < b)
    (hf : ∀ t : ℝ, f (a + (b - a) * t) = bernsteinExpansion d c t)
    (hc : ∀ i : Fin (d + 1), m ≤ c i)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    m ≤ f x := by
  have ht : (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := affineUnitCoord_mem_Icc hab hx
  rw [← affineFromUnit_coord hab (x := x), hf]
  exact bernsteinExpansion_ge_of_forall_ge hc ht

/-- Exact rational certificate lower-bound soundness on a closed interval `[a, b]`. -/
theorem bernstein_ge_on_Icc_rat {d : ℕ} {f : ℝ → ℝ} {a b m : ℚ} {c : Fin (d + 1) → ℚ}
    (hab : a < b)
    (hf : ∀ t : ℝ, f ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) =
      bernsteinExpansion d (fun i => (c i : ℝ)) t)
    (hc : ∀ i : Fin (d + 1), m ≤ c i)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    (m : ℝ) ≤ f x := by
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hc' : ∀ i : Fin (d + 1), (m : ℝ) ≤ (c i : ℝ) := fun i => by exact_mod_cast hc i
  exact bernstein_ge_on_Icc hab' hf hc' hx

/-- Exact rational certificate strict-positivity soundness on `[a, b]` when `0 < m`. -/
theorem bernstein_pos_on_Icc_rat {d : ℕ} {f : ℝ → ℝ} {a b m : ℚ} {c : Fin (d + 1) → ℚ}
    (hab : a < b)
    (hf : ∀ t : ℝ, f ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) =
      bernsteinExpansion d (fun i => (c i : ℝ)) t)
    (hm : 0 < m)
    (hc : ∀ i : Fin (d + 1), m ≤ c i)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    0 < f x := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact lt_of_lt_of_le hm' (bernstein_ge_on_Icc_rat hab hf hc hx)

/-- Exact rational certificate nonnegativity soundness on `[a, b]`. -/
theorem bernstein_nonneg_on_Icc_rat {d : ℕ} {f : ℝ → ℝ} {a b : ℚ} {c : Fin (d + 1) → ℚ}
    (hab : a < b)
    (hf : ∀ t : ℝ, f ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) =
      bernsteinExpansion d (fun i => (c i : ℝ)) t)
    (hc : ∀ i : Fin (d + 1), 0 ≤ c i)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    0 ≤ f x := by
  simpa only [Rat.cast_zero] using bernstein_ge_on_Icc_rat (m := 0) hab hf hc hx

end BerryEsseen
