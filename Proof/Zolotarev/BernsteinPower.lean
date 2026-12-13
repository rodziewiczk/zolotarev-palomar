module

public import Proof.Zolotarev.Bernstein

@[expose] public section

/-!
Conversion from the power basis to the de Casteljau recurrence. The
identity for the kth monomial follows directly from Pascal's rule.
-/

noncomputable section
namespace Zolotarev.Bernstein

open Set Finset

lemma congr {n : ℕ} {f g : ℕ → ℝ} (t : ℝ) (h : ∀ i ≤ n, f i = g i) :
    curve n f t = curve n g t := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [curve,curve]
    rw [ih (f := f) (g := g) (fun i hi => h i (by omega))]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))]

lemma constant (n : ℕ) (c t : ℝ) : curve n (fun _ => c) t = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [curve,ih]; ring

lemma scale (n : ℕ) (f : ℕ → ℝ) (a t : ℝ) :
    curve n (fun i => a*f i) t = a*curve n f t := by
  simpa using affine n f f a 0 0 t

lemma sum_curve {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ → ℝ) (t : ℝ) :
    curve n (fun i => ∑ j ∈ s, f j i) t = ∑ j ∈ s, curve n (f j) t := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [curve,ih,ih (fun j i => f j (i+1))]
    simp only [curve,Finset.sum_add_distrib,Finset.mul_sum]

lemma moment (n k : ℕ) (t : ℝ) :
    curve n (fun i => (i.choose k : ℝ)) t = n.choose k * t^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [curve]
  | succ n ih =>
    cases k with
    | zero => simp [constant]
    | succ k =>
      have hh := affine n (fun i => (i.choose k : ℝ)) (fun i => (i.choose (k+1) : ℝ)) 1 1 0 t
      simp only [one_mul,add_zero] at hh
      simp only [curve,Nat.choose_succ_succ,Nat.cast_add]
      rw [hh,ih,ih,pow_succ]
      ring

def coefficients (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range (n+1), (a j / n.choose j) * i.choose j

def polynomial (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range (n+1), a j * t^j

theorem conversion (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    curve n (coefficients n a) t = polynomial n a t := by
  unfold coefficients polynomial
  rw [sum_curve (f := fun j i => (a j / n.choose j) * i.choose j)]
  apply sum_congr rfl
  intro j hj
  have he : 0 < (n.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [scale,moment,← mul_assoc,div_mul_cancel₀ _ he.ne']

def poly2 (m n : ℕ) (a : ℕ → ℕ → ℝ) (s t : ℝ) :=
  polynomial m (fun i => polynomial n (a i) t) s

def coeff2 (m n : ℕ) (a : ℕ → ℕ → ℝ) (i j : ℕ) :=
  coefficients m (fun k => coefficients n (a k) j) i

theorem conversion2 (m n : ℕ) (a : ℕ → ℕ → ℝ) (s t : ℝ) :
    surface m n (coeff2 m n a) s t = poly2 m n a s t := by
  unfold surface poly2
  rw [← conversion m]
  congr 1
  funext i
  unfold coeff2
  change curve n (fun j => ∑ k ∈ range (m+1),
    (coefficients n (a k) j / m.choose k) * i.choose k) t = _
  rw [sum_curve (f := fun k j => (coefficients n (a k) j / m.choose k) * i.choose k)]
  unfold coefficients
  apply sum_congr rfl
  intro k _
  have hh := scale n (coefficients n (a k)) ((i.choose k:ℝ) / m.choose k) t
  rw [conversion] at hh
  convert hh using 1
  · congr 1
    funext j
    unfold coefficients
    ring
  · ring

end Zolotarev.Bernstein
