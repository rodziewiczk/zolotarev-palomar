module

public import Proof.Zolotarev.BernsteinPower

@[expose] public section

/-!
de Casteljau restriction to a subinterval, including propagation of
outward rounding through a triangular table.
-/

noncomputable section
namespace Zolotarev.Bernstein

open Set

def first (a : ℝ) (f : ℕ → ℝ) (i : ℕ) := curve i f a
def last (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  curve (n-i) (fun j => f (i+j)) a

lemma first_succ (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    first a f (i+1) = (1-a)*first a f i + a*first a (fun j => f (j+1)) i := by
  rfl

lemma last_succ {n i : ℕ} (a : ℝ) (f : ℕ → ℝ) (hi : i ≤ n) :
    last (n+1) a f i =
      (1-a)*last n a f i + a*last n a (fun j => f (j+1)) i := by
  unfold last
  rw [show n+1-i=n-i+1 by omega,curve]
  simp only [← Nat.add_assoc]

lemma last_shift (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    last (n+1) a f (i+1) = last n a (fun j => f (j+1)) i := by
  unfold last
  simp only [Nat.succ_sub_succ_eq_sub]
  congr 1
  funext j
  rw [show i+1+j=i+j+1 by omega]

theorem restrict_first (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    curve n (first a f) t = curve n f (a*t) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hh := affine n (first a f) (first a (fun j => f (j+1))) (1-a) a 0 t
    simp only [add_zero] at hh
    conv_rhs => rw [curve]
    rw [curve]
    simp only [first_succ,hh,ih]
    ring

theorem restrict_last (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    curve n (last n a f) t = curve n f (a+(1-a)*t) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hh := affine n (last n a f) (last n a (fun j => f (j+1))) (1-a) a 0 t
    simp only [add_zero] at hh
    have hc : curve n (last (n+1) a f) t =
        curve n (fun i => (1-a)*last n a f i + a*last n a (fun j => f (j+1)) i) t :=
      congr t (fun _ hi => last_succ a f hi)
    conv_rhs => rw [curve]
    rw [curve,hc,hh]
    simp only [last_shift,ih]
    ring

structure Table (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (T : ℕ → ℕ → ℝ) : Prop where
  start : ∀ i ≤ n, f i ≤ T 0 i
  step : ∀ i j, i+j < n → (1-a)*T j i + a*T j (i+1) ≤ T (j+1) i

variable {n : ℕ} {a : ℝ} {f : ℕ → ℝ} {T : ℕ → ℕ → ℝ}

theorem Table.bound (h : Table n a f T) (ha : a ∈ Icc (0:ℝ) 1) (i j : ℕ)
    (hi : i+j ≤ n) : curve j (fun k => f (i+k)) a ≤ T j i := by
  induction j generalizing i with
  | zero => exact h.start i hi
  | succ j ih =>
    rw [curve]
    have he := blend_le ha (ih i (by omega)) (ih (i+1) (by omega))
    have hj := he.trans (h.step i j (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using hj

theorem Table.left (h : Table n a f T) (ha : a ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curve n f (a*t) ≤ curve n (fun i => T i 0) t := by
  rw [← restrict_first]
  apply mono ht
  intro i hi
  simpa only [first,Nat.zero_add] using h.bound ha 0 i (by omega)

theorem Table.right (h : Table n a f T) (ha : a ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curve n f (a+(1-a)*t) ≤ curve n (fun i => T (n-i) i) t := by
  rw [← restrict_last]
  exact mono ht (fun i hi => h.bound ha i (n-i) (by omega))

theorem restricted_cost {g : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (h : Table n a f T) (hg : Table n a g U) (ha : a ∈ Icc (0:ℝ) 1)
    {s t u C : ℝ} (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t ≤ s) (hu : 0 ≤ u)
    (hc : ∀ i j : ℕ, i ≤ j → j ≤ n → T (n-i) i + u*U (n-j) j ≤ C) :
    curve n f (a+(1-a)*t) + u*curve n g (a+(1-a)*s) ≤ C :=
  cost ht hs hts hu (h.right ha ⟨ht,hts.trans hs⟩) (hg.right ha ⟨ht.trans hts,hs⟩) hc

end Zolotarev.Bernstein
