module

public import Proof.Seven.Transform
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Zolotarev.Seven

lemma hom_join (a : ℕ → ℤ) (p q m r : ℕ) :
    hom a p q (m+r+1) =
      hom a p q m * ((p^(r+1):ℕ):ℤ) +
      hom (fun i => a (m+1+i)) p q r * ((q^(m+1):ℕ):ℤ) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, pow_one, hom]
  | succ r ih =>
    rw [show m+(r+1)+1=(m+r+1)+1 by omega,hom,ih]
    conv_rhs => rw [hom]
    rw [show m+r+1+1=m+1+(r+1) by omega, pow_add, pow_succ p (r+1)]
    push_cast
    ring

theorem tree_spec (a : ℕ → ℤ) (p q k o n : ℕ) :
    tree a p q k o n = hom (fun i => a (o+i)) p q n := by
  induction k generalizing n o with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => simp [tree,hom]
    | succ n =>
      rw [tree]
      rw [ih,ih]
      have h := hom_join (fun i => a (o+i)) p q (n/2) (n-n/2)
      rw [show n/2+(n-n/2)=n by omega] at h
      simpa only [Nat.add_assoc] using h.symm

theorem tree_zero (a : ℕ → ℤ) (p q k n : ℕ) :
    tree a p q k 0 n = hom a p q n := by
  simp only [tree_spec,Nat.zero_add]

end Zolotarev.Seven
