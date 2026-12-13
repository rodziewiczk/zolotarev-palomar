module

public import Proof.Seven.Forms

@[expose] public section

namespace Zolotarev.Seven
open Finset
noncomputable section

def H (a : ℕ → ℤ) (p q : ℝ) : ℕ → ℝ
  | 0 => a 0
  | n+1 => H a p q n * p + a (n+1)*q^(n+1)

theorem H_cast (a : ℕ → ℤ) (p q n : ℕ) :
    (hom a p q n:ℝ) = H a p q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hom,H,Int.cast_add,Int.cast_mul,Int.cast_mul,ih]
    simp

theorem H_form (a : ℕ → ℤ) (p q : ℝ) (n : ℕ) :
    H a p q n = form n (fun i => a (n-i)) q p := by
  induction n with
  | zero => simp [form,H]
  | succ n ih =>
    rw [H,ih,form,form]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,mul_one,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_succ,mul_assoc]

theorem H_bound {a : ℕ → ℤ} {s l r k : ℤ} (hs : 0 ≤ s)
    (hl : |l| ≤ s) (hr : |r| ≤ s) (ha : ∀ i, |a i| ≤ k) (n : ℕ) :
    Bound n (((n:ℤ)+1)*k*(2*s)^n)
      (fun x y => H a (l*x+r*y) (s*(x+y)) n) := by
  induction n with
  | zero => simpa [H] using bound_constant (ha 0)
  | succ n ih =>
    have hh := (ih.linear hl hr).add ((bound_pow hs (n+1)).scale (ha (n+1)))
    rw [show (((n+1:ℕ):ℤ)+1)*k*(2*s)^(n+1) =
       (2*s)*(((n:ℤ)+1)*k*(2*s)^n) + k*(2*s)^(n+1) by
        push_cast; rw [pow_succ]; ring]
    exact hh

theorem Bound.accept {f : ℝ → ℝ → ℝ} {m z : ℤ} (hf : Bound 416 m f)
    (hm : m < (2:ℤ)^6655) (hz : 0 ≤ z) (hc : z.toNat &&& mask = 0)
    (he : (z:ℝ) = f 1 base) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ f x y := by
  obtain ⟨u,hu,ha⟩ := hf
  rw [ha,form] at he
  have hval : z = ∑ i ∈ range 417, u i * (base:ℤ)^i := by
    apply Int.cast_injective (α := ℝ)
    rw [he]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,one_pow,mul_one]
  have hp := packed_sign hz hc hval (fun i hi => (hu i (by omega)).trans_lt hm)
  rw [ha,form]
  apply sum_nonneg
  intro i hi
  have hi' := hp i (mem_range.mp hi)
  exact mul_nonneg (mul_nonneg (show 0 ≤ (u i:ℝ) by exact_mod_cast hi') (pow_nonneg hx _))
    (pow_nonneg hy _)

end
end Zolotarev.Seven
