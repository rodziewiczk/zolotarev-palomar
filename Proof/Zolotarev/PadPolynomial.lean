module

public import Proof.Zolotarev.PadSign
public import Proof.Zolotarev.PadData

@[expose] public section

/-!
Verification of the supplied Padé fraction against the polynomial
of degree 26. The transfer from integer arithmetic is uniform on [0,5].
-/

noncomputable section
namespace Zolotarev.Pade

open Bernstein PadBench Finset Set

def value : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::c, x => a + x*value c x

lemma val_add (c d : List ℤ) (x : ℝ) :
    value (plus c d) x = value c x + value d x := by
  induction c generalizing d with
  | nil => simp [plus,value]
  | cons a c ih =>
    cases d with
    | nil => simp [plus,value]
    | cons b d =>
      simp only [plus,value,ih,Int.cast_add]
      ring

lemma val_scale (c : List ℤ) (a : ℤ) (x : ℝ) :
    value (mulC a c) x = a * value c x := by
  unfold mulC
  induction c with
  | nil => simp [value]
  | cons b c ih =>
    simp only [List.map_cons,value,ih,Int.cast_mul]
    ring

lemma val_mul (c d : List ℤ) (x : ℝ) :
    value (times c d) x = value c x * value d x := by
  induction c with
  | nil => simp [times,value]
  | cons a c ih =>
    rw [times,val_add,val_scale,value,value,ih,Int.cast_zero]
    ring

lemma val_sum (c : List ℤ) (x : ℝ) {n : ℕ} (h : c.length ≤ n+1) :
    value c x = ∑ j ∈ range (n+1), atIdx c j * x^j := by
  induction n generalizing c with
  | zero =>
    cases c with
    | nil => simp [value,atIdx]
    | cons a c =>
      have he : c = [] := by simpa using h
      simp [he,value,atIdx]
  | succ n ih =>
    cases c with
    | nil => simp [value,atIdx]
    | cons a c =>
      rw [sum_range_succ',value,ih c (by simpa using h),Finset.mul_sum]
      simp only [atIdx,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        pow_zero,mul_one]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      ring

lemma fact_ok (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact,ih,Nat.factorial_succ]

lemma unpack_pack (c : List ℤ) {n j : ℕ} (hj : j ≤ n) :
    unpack n (pack n c) j = atIdx c j * 5^j * n.factorial := by
  have he : (n.choose j:ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold unpack pack atIdx
  rw [List.getElem?_map,List.getElem?_range (by omega : j < n+1)]
  simp only [Option.map_some,Option.getD_some,fact_ok,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [← he]
  ring

lemma packed_eval (c : List ℤ) {n : ℕ} (h : c.length ≤ n+1) (t : ℝ) :
    polynomial n (unpack n (pack n c)) t = n.factorial * value c (5*t) := by
  rw [val_sum c _ h,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [unpack_pack c (Nat.le_of_lt_succ (mem_range.mp hj)),mul_pow]
  ring

lemma atIdx_mulC (c : List ℤ) (j : ℕ) (a : ℤ) :
    atIdx (mulC a c) j = a*atIdx c j := by
  unfold atIdx mulC
  rw [List.getElem?_map]
  cases c[j]? <;> simp

lemma packed_scale (c : List ℤ) (n : ℕ) (a : ℤ) (t : ℝ) :
    polynomial n (unpack n (mulC a c)) t = a * polynomial n (unpack n c) t := by
  unfold polynomial
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  unfold unpack
  rw [atIdx_mulC]
  ring

lemma raw_negative {c k : List ℤ} (hc : c.length = 34)
    (he : pack 33 c = mulC 19305 k)
    (hs : check k 33 = true) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) : value c x < 0 := by
  have ht : x/5 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh := packed_eval c (n := 33) hc.le (x/5)
  rw [he,packed_scale,mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)] at hh
  have he' := mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < (19305:ℤ)) (sign hs ht)
  rw [hh] at he'
  exact neg_of_mul_neg_right he' (by positivity)

end Zolotarev.Pade
