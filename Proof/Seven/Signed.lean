module

public import Proof.Seven.Quadratic
public import Proof.Seven.Transform

@[expose] public section

/-!
A signed coefficient vector can be checked in one binary numeral.
If every coefficient has absolute value below half the radix and no
field has its sign bit set, the coefficients are nonnegative.
-/
namespace Zolotarev.Seven
open Finset

lemma bit_low (x j : ℕ) (h : x.testBit j = false) : x % (2 * 2^j) < 2^j := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have ha : x / 2^j % 2 = 0 := by simp at h; omega
  have hb : (x % (2 * 2^j)) / 2^j = 0 := by
    rw [mul_comm, Nat.mod_mul_right_div_self, ha]
  exact (Nat.div_eq_zero_iff.mp hb).resolve_left (by positivity)

lemma take_low {m x : ℕ} (hm : 0 < m) (hx : x % (2*m) < m)
    {a b : ℤ} (ha : |a| < (m:ℤ)) (he : (x:ℤ) = a + (2*(m:ℤ))*b) :
    0 ≤ a ∧ ((x / (2*m) : ℕ):ℤ) = b := by
  have h₁ : (x:ℤ) % (2*(m:ℤ)) < m := by exact_mod_cast hx
  have h₂ : (x:ℤ) % (2*(m:ℤ)) = a % (2*(m:ℤ)) := by
    rw [he, Int.add_mul_emod_self_left]
  rw [h₂] at h₁
  rw [abs_lt] at ha
  have h₃ : 0 ≤ a := by
    by_contra! h
    have hh : (a+2*(m:ℤ)) % (2*(m:ℤ)) = a+2*(m:ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hid := Int.add_mul_emod_self_left a (2*(m:ℤ)) 1
    rw [mul_one] at hid
    rw [hid] at hh
    omega
  have hm' : 0 < 2*(m:ℤ) := by omega
  refine ⟨h₃, ?_⟩
  rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat, he,
    Int.add_mul_ediv_left _ _ hm'.ne', Int.ediv_eq_zero_of_lt h₃ (by omega), zero_add]

theorem signed_fields {n j x : ℕ} {f : ℕ → ℤ}
    (hval : (x:ℤ) = ∑ i ∈ range n, f i * ((2:ℤ)^(j+1))^i)
    (hmag : ∀ i < n, |f i| < (2:ℤ)^j)
    (hbits : ∀ i < n, x.testBit (j+(j+1)*i) = false) :
    ∀ i < n, 0 ≤ f i := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero,mul_one,add_comm] at hval
    simp_rw [pow_succ ((2:ℤ)^(j+1)), ← mul_assoc] at hval
    rw [← sum_mul, mul_comm _ ((2:ℤ)^(j+1))] at hval
    have hb := hbits 0 (Nat.zero_lt_succ n)
    simp only [mul_zero,add_zero] at hb
    let B := 2*2^j
    have hh := take_low (by positivity : 0 < 2^j) (bit_low x j hb)
      (a := f 0) (b := ∑ i ∈ range n, f (i+1) * ((2:ℤ)^(j+1))^i)
      (by simpa using hmag 0 (by omega)) (by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ' (2:ℤ) j]
        exact hval)
    have hc : ∀ i < n, (x/B).testBit (j+(j+1)*i) = false := by
      intro i hi
      unfold B
      rw [← pow_succ', Nat.testBit_div_two_pow]
      convert hbits (i+1) (by omega) using 2
      ring
    have hd := ih (f := fun i => f (i+1)) hh.2 (fun i hi => hmag (i+1) (by omega)) hc
    rintro (_|i) hi
    · exact hh.1
    · exact hd i (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem mask_bits : every (fun i => mask.testBit (6655+6656*i)) 417 = true := by
  decide +kernel

theorem packed_sign {x : ℤ} {f : ℕ → ℤ} (hx : 0 ≤ x)
    (hc : x.toNat &&& mask = 0)
    (hval : x = ∑ i ∈ range 417, f i * (base:ℤ)^i)
    (hmag : ∀ i < 417, |f i| < (2:ℤ)^6655) :
    ∀ i < 417, 0 ≤ f i := by
  apply signed_fields (j := 6655) (x := x.toNat) _ hmag
  · intro i hi
    have hh := congrArg (fun z : ℕ => z.testBit (6655+6656*i)) hc
    simp only [Nat.testBit_and, (every_iff _ _).mp mask_bits i hi,
      Bool.and_true, Nat.zero_testBit] at hh
    exact hh
  · rw [Int.toNat_of_nonneg hx]
    simpa only [base, Nat.cast_pow, Nat.cast_ofNat] using hval

end Zolotarev.Seven
