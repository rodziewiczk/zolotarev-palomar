module

public import Proof.Zolotarev.BernsteinPower
public import Proof.Zolotarev.PadBench

@[expose] public section

/-!
Semantic interpretation of the direct integer kernel sign check.
-/

noncomputable section
namespace Zolotarev.Bernstein

open PadBench Finset Set

def atIdx (c : List ℤ) (j : ℕ) : ℝ := ((c[j]?).getD 0 : ℤ)
def unpack (n : ℕ) (c : List ℤ) (j : ℕ) : ℝ := atIdx c j * n.descFactorial j

lemma row_expansion (c : List ℤ) (i n : ℕ) (hi : i ≤ n) :
    (row c i : ℝ) = ∑ j ∈ range (n+1), atIdx c j * i.descFactorial j := by
  induction n generalizing c i with
  | zero =>
    have hh : i = 0 := by omega
    cases c <;> simp [hh,row,atIdx]
  | succ n ih =>
    rw [sum_range_succ']
    cases c with
    | nil => simp [row,atIdx]
    | cons x xs =>
      cases i with
      | zero => simp [row,atIdx]
      | succ i =>
        rw [row]
        push_cast
        rw [ih xs i (by omega),Finset.mul_sum]
        simp only [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_succ,atIdx,
          List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
          Nat.descFactorial_zero,Nat.cast_zero,zero_add,mul_one]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro j hj
        ring

lemma packed (c : List ℤ) (n i : ℕ) (hi : i ≤ n) :
    (row c i : ℝ) = coefficients n (unpack n c) i := by
  rw [row_expansion c i n hi]
  apply sum_congr rfl
  intro j hj
  have hp : (n.choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne'
  unfold unpack
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

lemma row_negative {c : List ℤ} {n i : ℕ} (h : check c n = true) (hi : i ≤ n) :
    row c i < 0 := by
  induction n with
  | zero =>
    have hh : i = 0 := by omega
    simpa [hh,check] using h
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hi with he|he
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem sign {c : List ℤ} {n : ℕ} (h : check c n = true)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    polynomial n (unpack n c) t < 0 := by
  rw [← conversion]
  apply below ht
  intro i hi
  rw [← packed c n i hi]
  exact_mod_cast row_negative h hi

theorem packed_residual {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    polynomial 33 (unpack 33 above) t < 0 ∧ polynomial 33 (unpack 33 PadBench.below) t < 0 :=
  ⟨sign residual.1 ht,sign residual.2 ht⟩

end Zolotarev.Bernstein
