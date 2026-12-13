module

public import Proof.Seven.Signed

@[expose] public section

/-!
Homogeneous polynomials in the two barycentric coordinates. Keeping the
degree explicit lets us include the right endpoint without a limit.
-/
noncomputable section
namespace Zolotarev.Seven
open Finset

def form (n : ℕ) (u : ℕ → ℤ) (x y : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (u i:ℝ)*x^(n-i)*y^i

def Bound (n : ℕ) (m : ℤ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℤ, (∀ i ≤ n, |u i| ≤ m) ∧ ∀ x y, f x y = form n u x y

variable {n : ℕ} {m k : ℤ} {f g : ℝ → ℝ → ℝ}

theorem Bound.mono (hf : Bound n m f) (h : m ≤ k) : Bound n k f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,fun i hi => (hu i hi).trans h,he⟩

theorem Bound.add (hf : Bound n m f) (hg : Bound n k g) :
    Bound n (m+k) (fun x y => f x y + g x y) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hd⟩ := hg
  refine ⟨fun i => u i + v i, fun i hi => (abs_add_le _ _).trans
    (add_le_add (hu i hi) (hv i hi)), ?_⟩
  intro x y
  simp only [he,hd,form,Int.cast_add,add_mul,sum_add_distrib]

theorem Bound.neg (hf : Bound n m f) :
    Bound n m (fun x y => -f x y) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun i => -u i, fun i hi => by simpa using hu i hi, ?_⟩
  intro x y
  simp only [he,form,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem Bound.scale (hf : Bound n m f) {c : ℤ} (hc : |c| ≤ k) :
    Bound n (k*m) (fun x y => (c:ℝ)*f x y) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun i => c*u i,fun i hi => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hc (hu i hi) (abs_nonneg _) ((abs_nonneg c).trans hc)
  · intro x y
    simp only [he,form,Int.cast_mul,mul_sum,mul_assoc]

theorem Bound.left (hf : Bound n m f) :
    Bound (n+1) m (fun x y => x * f x y) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun i => if i ≤ n then u i else 0, fun i hi => ?_, ?_⟩
  · dsimp only
    split
    · exact hu i ‹_›
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hu 0 (Nat.zero_le _))
  · intro x y
    dsimp only
    rw [he,form,form]
    conv_rhs => rw [sum_range_succ,ite_eq_right (by omega : ¬ n+1 ≤ n)]
    simp only [Int.cast_zero,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hh : i ≤ n := by simpa using hi
    rw [ite_eq_left hh,show n+1-i=n-i+1 by omega,pow_succ]
    ring

theorem Bound.right (hf : Bound n m f) :
    Bound (n+1) m (fun x y => y * f x y) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun i => if i=0 then 0 else u (i-1), fun i hi => ?_, ?_⟩
  · dsimp only
    split
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hu 0 (Nat.zero_le _))
    · exact hu _ (by omega)
  · intro x y
    dsimp only
    rw [he,form,form]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,Int.cast_zero,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem Bound.linear (hf : Bound n m f) {l r : ℤ} (hl : |l| ≤ k) (hr : |r| ≤ k) :
    Bound (n+1) ((2*k)*m) (fun x y => f x y * ((l:ℝ)*x + (r:ℝ)*y)) := by
  have hh := (hf.left.scale hl).add (hf.right.scale hr)
  rw [show 2*k*m = k*m+k*m by ring]
  convert hh using 1
  funext x y
  ring

theorem bound_constant {a : ℤ} (ha : |a| ≤ m) :
    Bound 0 m (fun _ _ => (a:ℝ)) := by
  refine ⟨fun _ => a,fun _ _ => ha,?_⟩
  simp [form]

theorem bound_pow {s : ℤ} (hs : 0 ≤ s) (n : ℕ) :
    Bound n ((2*s)^n) (fun x y => ((s:ℝ)*(x+y))^n) := by
  induction n with
  | zero => simpa using (bound_constant (a := 1) (m := 1) (by simp))
  | succ n ih =>
    rw [pow_succ']
    have hh := ih.linear (abs_of_nonneg hs).le (abs_of_nonneg hs).le
    convert hh using 1
    funext x y
    rw [pow_succ,mul_add]

end Zolotarev.Seven
