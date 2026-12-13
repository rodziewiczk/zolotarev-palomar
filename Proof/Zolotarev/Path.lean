module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Switching on a finite path, with zero-based column numbers.
Column i switches at the step from i to i+1. Both endpoints share the
same omitted sum. No probability assumptions are needed in this file.
-/

noncomputable section
namespace Zolotarev.Cut

variable {n : ℕ} {Ω : Type*}

abbrev Columns (n : ℕ) (Ω : Type*) := Fin n → Ω → ℝ × ℝ

def pick (j : ℕ) (i : Fin n) (x : ℝ × ℝ) : ℝ := if i.val < j then x.2 else x.1

def W (U : Columns n Ω) (j : ℕ) (ω : Ω) : ℝ := ∑ i, pick j i (U i ω)

def A (U : Columns n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, pick i.val k (U k ω)

def D (U : Columns n Ω) (η : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  i.val + η + A U i ω

def T (U : Columns n Ω) (j : ℕ) (ω : Ω) : ℝ := j + W U j ω

def gate (η t : ℝ) (i : Fin n) (a : ℝ) : ℝ :=
  if i.val + η + a ≤ t then 1 else 0

def I (U : Columns n Ω) (η t : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  gate η t i (A U i ω)

def L (U : Columns n Ω) (η t : ℝ) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i => D U η i ω ≤ t).card

def Ordered (U : Columns n Ω) (η : ℝ) (ω : Ω) : Prop :=
  ∀ i, (U i ω).1 ≤ η ∧ η ≤ 1 + (U i ω).2

variable {U : Columns n Ω} {η t : ℝ} {ω : Ω}

lemma W_left (U : Columns n Ω) (i : Fin n) (ω : Ω) :
    W U i.val ω = A U i ω + (U i ω).1 := by
  unfold W A
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp [pick]

lemma W_right (U : Columns n Ω) (i : Fin n) (ω : Ω) :
    W U (i.val + 1) ω = A U i ω + (U i ω).2 := by
  unfold W A
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have h : k.val ≠ i.val := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
    simp [pick, show k.val < i.val + 1 ↔ k.val < i.val by omega]
  · simp [pick]

lemma sandwich (ho : Ordered U η ω) (i : Fin n) :
    T U i.val ω ≤ D U η i ω ∧ D U η i ω ≤ T U (i.val + 1) ω := by
  unfold T D
  rw [W_left, W_right]
  push_cast
  constructor <;> linarith [ho i]

lemma T_mono (ho : Ordered U η ω) : Monotone fun j => T U j ω := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < n
  · exact (sandwich ho ⟨j,hj⟩).1.trans (sandwich ho ⟨j,hj⟩).2
  · have heq : W U (j+1) ω = W U j ω := by
      unfold W
      apply Finset.sum_congr rfl
      intro i _
      simp [pick, show i.val < j by omega, show i.val < j + 1 by omega]
    simp only [T, heq, Nat.cast_add, Nat.cast_one]
    linarith

lemma D_mono (ho : Ordered U η ω) : Monotone fun i => D U η i ω := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (sandwich ho i).2.trans
      ((T_mono ho (show i.val+1 ≤ j.val from hij)).trans (sandwich ho j).1)

lemma L_le (U : Columns n Ω) (η t : ℝ) (ω : Ω) : L U η t ω ≤ n := by
  simpa [L] using Finset.card_filter_le (s := Finset.univ) (fun i => D U η i ω ≤ t)

lemma prefix_iff (ho : Ordered U η ω) (i : Fin n) :
    D U η i ω ≤ t ↔ i.val < L U η t ω := by
  constructor
  · intro h
    have hs : Finset.Iic i ⊆ Finset.univ.filter fun j => D U η j ω ≤ t := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D_mono ho (Finset.mem_Iic.mp hj)).trans h⟩
    simpa [L, Fin.card_Iic] using Finset.card_le_card hs
  · intro h
    by_contra hn
    have hs : (Finset.univ.filter fun j => D U η j ω ≤ t) ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hji =>
          hn ((D_mono ho hji).trans (Finset.mem_filter.mp hj).2))
    exact (not_le_of_gt h) (by simpa [L, Fin.card_Iio] using Finset.card_le_card hs)

lemma I_eq (ho : Ordered U η ω) (i : Fin n) :
    I U η t i ω = if i.val < L U η t ω then 1 else 0 := by
  change (if D U η i ω ≤ t then (1:ℝ) else 0) = _
  simp only [prefix_iff ho]

lemma L_sum (U : Columns n Ω) (η t : ℝ) (ω : Ω) :
    (L U η t ω : ℝ) = ∑ i, I U η t i ω := by
  unfold L
  rw [← Finset.sum_boole]
  rfl

lemma telescope (ho : Ordered U η ω) (t : ℝ) (f : ℕ → ℝ) :
    f (L U η t ω) = f 0 + ∑ i, I U η t i ω * (f (i.val+1) - f i.val) := by
  let g (j : ℕ) := f (min j (L U η t ω))
  have hs : ∑ i, I U η t i ω * (f (i.val+1) - f i.val) =
      ∑ i : Fin n, (g (i.val+1) - g i.val) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [I_eq ho]
    by_cases h : i.val < L U η t ω
    · simp [h, g, min_eq_left h.le]
    · simp [h, g, min_eq_right (not_lt.mp h), min_eq_right
        (show L U η t ω ≤ i.val+1 by omega)]
  rw [hs, Fin.sum_univ_eq_sum_range (fun j => g (j+1)-g j), Finset.sum_range_sub]
  simp [g, min_eq_right (L_le U η t ω)]

def stopped (U : Columns n Ω) (η t : ℝ) (ω : Ω) : ℝ := W U (L U η t ω) ω

lemma stopped_formula (ho : Ordered U η ω) (t : ℝ) :
    stopped U η t ω = ∑ i, ((U i ω).1 + I U η t i ω * ((U i ω).2 - (U i ω).1)) := by
  unfold stopped W
  apply Finset.sum_congr rfl
  intro i _
  rw [I_eq ho]
  unfold pick
  split <;> ring

def sqInc (U : Columns n Ω) (η t : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  I U η t i ω * ((U i ω).2 ^ 2 - (U i ω).1 ^ 2) +
    2 * (I U η t i ω * A U i ω * ((U i ω).2 - (U i ω).1))

lemma stopped_sq_formula (ho : Ordered U η ω) (t : ℝ) :
    (stopped U η t ω)^2 = W U 0 ω ^ 2 + ∑ i, sqInc U η t i ω := by
  unfold stopped
  rw [telescope ho t (fun j => W U j ω ^ 2)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [W_left, W_right]
  unfold sqInc
  ring

end Zolotarev.Cut
