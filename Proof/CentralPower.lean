module

public import Proof.CentralDecay

@[expose] public section

/-! Quadratic remainder of the power map on a disk.
Keeping the linear term at the Gaussian, with its exact coefficient,
preserves the full exponential decay on the term involving the excess. -/
noncomputable section
namespace Zolotarev.Central
open Real

variable {a b : ℂ} {W : ℝ}

def remPow (a b : ℂ) (n : ℕ) := a^n-b^n-(n:ℂ)*(a-b)*b^(n-1)

lemma remPow_succ (a b : ℂ) (k : ℕ) :
    remPow a b (k+2) = a * remPow a b (k+1) + (k+1:ℂ)*(a-b)^2*b^k := by
  simp only [remPow,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    show k+2-1 = k+1 by omega,pow_succ]
  ring

lemma disk_second (ha : ‖a‖ ≤ W) (hb : ‖b‖ ≤ W) (k : ℕ) :
    ‖remPow a b (k+2)‖ ≤ ((k:ℝ)+2)*((k:ℝ)+1)/2 * ‖a-b‖^2 * W^k := by
  have hw := (norm_nonneg _).trans ha
  have hstep (i : ℕ) :
      ‖remPow a b (i+2)‖ ≤ W*‖remPow a b (i+1)‖ + ((i:ℝ)+1)*‖a-b‖^2*W^i := by
    rw [remPow_succ]
    apply (norm_add_le _ _).trans
    have hc : ‖(i:ℂ)+1‖ = (i:ℝ)+1 := by
      rw [show (i:ℂ)+1 = ((i+1:ℕ):ℂ) by push_cast;rfl,Complex.norm_natCast]
      push_cast
      rfl
    simp only [norm_mul,norm_pow,hc]
    gcongr
  induction k with
  | zero =>
    have hz : remPow a b (0+1) = 0 := by simp [remPow]
    simpa [hz] using hstep 0
  | succ k ih =>
    apply (hstep (k+1)).trans
    push_cast
    rw [pow_succ W, show k+1+1 = k+2 from rfl]
    linarith only [mul_le_mul_of_nonneg_left ih hw]

lemma power_bound (ha : ‖a‖ ≤ W) (hb : ‖b‖ ≤ W) {n : ℕ} (hn : 2 ≤ n) :
    ‖remPow a b n‖ ≤ (n:ℝ)^2 * ‖a-b‖^2 * W^(n-2) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2,by omega⟩
  apply (disk_second ha hb k).trans
  rw [Nat.add_sub_cancel]
  have hw := (norm_nonneg _).trans ha
  push_cast
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end Zolotarev.Central
