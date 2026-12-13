module

public import Proof.Seven.Horner
public import Proof.Seven.Tree

@[expose] public section

/-!
The radix is independent of the particular input data. The numerical
estimate at the end prevents carries between adjacent signed fields.
-/
namespace Zolotarev.Seven
open Finset
noncomputable section

def inputCoeff (j i : ℕ) := wide (powerData j) 384 i
def tabCoeff (c : Cell) (j i : ℕ) := choose i * c.get j i
def source (c : Cell) (j : ℕ) (x y : ℝ) :=
  H (fun i => inputCoeff j (416-i)) (c.left*x+c.right*y) (16000*(x+y)) 416
def target (c : Cell) (j : ℕ) (x y : ℝ) :=
  (16000:ℝ)^416 * H (fun i => tabCoeff c j (416-i)) y x 416
def slack (x y : ℝ) := 10000*(16000*(x+y))^416

def inputMax : ℤ := 417*2^384*32000^416
def tabMax : ℤ := 16000^416*2^512
def slackMax : ℤ := 10000*32000^416

theorem wide_size (a w i : ℕ) : |wide a w i| ≤ (2:ℤ)^w := by
  have ha : (a >>> (w*i)) % (2^w) < 2^w := Nat.mod_lt _ (by positivity)
  have hb : (2:ℕ)^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  rw [wide,abs_le,← show ((2^w:ℕ):ℤ) = 2^w by push_cast; rfl]
  change -((2^w:ℕ):ℤ) ≤ (((a >>> (w*i)) % (2^w):ℕ):ℤ) - ((2^(w-1):ℕ):ℤ) ∧
    (((a >>> (w*i)) % (2^w):ℕ):ℤ) - ((2^(w-1):ℕ):ℤ) ≤ ((2^w:ℕ):ℤ)
  have hd : (0:ℤ) ≤ ((2^(w-1):ℕ):ℤ) := by positivity
  have he : (0:ℤ) ≤ (((a >>> (w*i)) % (2^w):ℕ):ℤ) := by positivity
  omega

lemma coeff_size (c : Cell) (j i : ℕ) : |tabCoeff c j i| ≤ (2:ℤ)^512 := by
  have hd : |c.get j i| ≤ (2:ℤ)^64 := wide_size (c.data j) 64 i
  rw [tabCoeff, abs_mul, show (2:ℤ)^512 = 2^448*2^64 by decide +kernel]
  exact mul_le_mul (wide_size _ _ _) hd (abs_nonneg _) (by positivity)

theorem bound_source {c : Cell} (j : ℕ) (hl : c.left ≤ 16000)
    (hr : c.right ≤ 16000) : Bound 416 inputMax (source c j) := by
  have ht := H_bound (s := 16000) (l := c.left) (r := c.right)
    (a := fun i => inputCoeff j (416-i)) (by decide)
    (by simpa using hl) (by simpa using hr)
    (fun i => wide_size (powerData j) 384 (416-i)) 416
  simp only [Int.cast_natCast,Int.cast_ofNat, Nat.cast_ofNat] at ht
  unfold source inputMax
  exact ht

theorem bound_target (c : Cell) (j : ℕ) : Bound 416 tabMax (target c j) := by
  have ht : Bound 416 ((2:ℤ)^512)
      (fun x y => H (fun i => tabCoeff c j (416-i)) y x 416) := by
    refine ⟨fun i => tabCoeff c j (416-(416-i)), fun i _ => coeff_size c j _, ?_⟩
    exact fun x y => H_form _ y x 416
  have hs := ht.scale (c := (16000:ℤ)^416) (abs_of_nonneg (by positivity)).le
  simp only [Int.cast_pow,Int.cast_ofNat] at hs
  unfold target tabMax
  exact hs

theorem bound_slack : Bound 416 slackMax slack := by
  have hh := (bound_pow (s := 16000) (by decide) 416).scale
    (c := (10000:ℤ)) (abs_of_nonneg (by decide)).le
  simp only [Int.cast_ofNat] at hh
  unfold slack slackMax
  exact hh

theorem capacity : slackMax+(inputMax+tabMax) < (2:ℤ)^6655 := by decide +kernel

theorem eval_source (c : Cell) (j : ℕ) : (evalInput c j:ℝ) = source c j 1 base := by
  rw [evalInput,tree_zero,H_cast]
  simp only [source,inputCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_one]

set_option exponentiation.threshold 500 in
theorem eval_target (c : Cell) (j : ℕ) : (evalT c j:ℝ) = target c j 1 base := by
  rw [evalT,Int.cast_mul,tree_zero,H_cast,mul_comm]
  unfold target tabCoeff
  push_cast
  congr 1
  norm_num

theorem eval_slack : (margin:ℝ) = slack 1 base := by
  simp only [margin,slack,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

end
end Zolotarev.Seven
