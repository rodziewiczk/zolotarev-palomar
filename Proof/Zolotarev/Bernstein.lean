module

public import Proof.Zolotarev.Joint

@[expose] public section

/-!
Bernstein polynomials via the de Casteljau recurrence. Two ordered
arguments can be evaluated together with three nonnegative weights.
-/

noncomputable section
namespace Zolotarev.Bernstein

open Set

def curve : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, f, _ => f 0
  | n+1, f, t => (1-t)*curve n f t + t*curve n (fun i => f (i+1)) t

def surface (m n : ℕ) (f : ℕ → ℕ → ℝ) (s t : ℝ) :=
  curve m (fun i => curve n (f i) t) s

variable {n m : ℕ} {u t s : ℝ} {f g : ℕ → ℝ}

lemma blend_le {a b c d : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    (1-t)*a + t*b ≤ (1-t)*c + t*d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem mono (ht : t ∈ Icc (0:ℝ) 1) (h : ∀ i ≤ n, f i ≤ g i) :
    curve n f t ≤ curve n g t := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [curve,curve]
    apply blend_le ht
    · exact ih (fun i hi => h i (by omega))
    · exact ih (fun i hi => h (i+1) (by omega))

theorem below (ht : t ∈ Icc (0:ℝ) 1) (h : ∀ i ≤ n, f i < u) :
    curve n f t < u := by
  induction n generalizing f with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have h₁ := ih (f := f) (fun i hi => h i (by omega))
    have h₂ := ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have hh := max_lt h₁ h₂
    have hu := blend_le ht (le_max_left (curve n f t) (curve n (fun i => f (i+1)) t))
      (le_max_right (curve n f t) (curve n (fun i => f (i+1)) t))
    rw [curve]
    linarith

theorem affine (n : ℕ) (f g : ℕ → ℝ) (a b c t : ℝ) :
    curve n (fun i => a*f i+b*g i+c) t = a*curve n f t+b*curve n g t+c := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [curve,curve,curve,ih,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem ordered (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t ≤ s)
    (h : ∀ i j : ℕ, i ≤ j → j ≤ n → f i + u*g j ≤ 0) :
    curve n f t + u*curve n g s ≤ 0 := by
  induction n generalizing f g with
  | zero => exact h 0 0 le_rfl le_rfl
  | succ n ih =>
    have h₁ := ih (f := f) (g := g) (fun i j hij hj => h i j hij (by omega))
    have h₂ := ih (f := f) (g := fun j => g (j+1))
      (fun i j hij hj => h i (j+1) (by omega) (by omega))
    have h₃ := ih (f := fun i => f (i+1)) (g := fun j => g (j+1))
      (fun i j hij hj => h (i+1) (j+1) (by omega) (by omega))
    rw [curve,curve]
    linear_combination (1-s) * h₁ + (s-t) * h₂ + t * h₃

/-- The suffix maximum used in the price checker bounds all intermediate
arguments simultaneously. -/
theorem cost {a V G : ℝ} (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t ≤ s)
    (hu : 0 ≤ u) (hv : V ≤ curve n f t) (hg : G ≤ curve n g s)
    (h : ∀ i j : ℕ, i ≤ j → j ≤ n → f i + u*g j ≤ a) : V+u*G ≤ a := by
  have hh := ordered (f := fun i => 1*f i+0*g i+(-a)) (g := g) (u := u) ht hs hts
    (n := n) (fun i j hij hj => by linarith [h i j hij hj])
  rw [affine] at hh
  linarith [mul_le_mul_of_nonneg_left hg hu]

theorem surface_mono {f g : ℕ → ℕ → ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ i ≤ m, ∀ j ≤ n, f i j ≤ g i j) :
    surface m n f s t ≤ surface m n g s t :=
  mono hs (fun i hi => mono ht (h i hi))

theorem negative {f : ℕ → ℕ → ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ i ≤ m, ∀ j ≤ n, f i j < 0) :
    surface m n f s t < 0 :=
  below hs (fun i hi => below ht (h i hi))

theorem joint_curve {L τ : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ i ≤ n, Joint.test L τ (f i) (g i) < 0) :
    Joint.test L τ (curve n f t) (curve n g t) < 0 := by
  obtain ⟨x,hx,he⟩ := Joint.contact L τ (curve n f t) (curve n g t)
  let a := 2*x/(4*τ)
  let c := -L + (-2*x*(L+τ)-x^2)/(4*τ)
  have he' (u v : ℝ) : a*u+1*v+c = v-L+(2*x*(u-L-τ)-x^2)/(4*τ) := by
    unfold a c
    ring
  rw [he,← he',← affine]
  refine below ht ?_
  intro i hi
  rw [he']
  exact (Joint.support hτ x hx).trans_lt (h i hi)

theorem joint_surface {L τ U V : ℝ} {f g : ℕ → ℕ → ℝ} (hτ : 0 < τ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : U ≤ surface m n f s t) (hv : V ≤ surface m n g s t)
    (h : ∀ i ≤ m, ∀ j ≤ n, Joint.test L τ (f i j) (g i j) < 0) :
    Joint.test L τ U V < 0 :=
  (Joint.monotone hτ hu hv).trans_lt (joint_curve hτ hs (fun i hi => joint_curve hτ ht (h i hi)))

end Zolotarev.Bernstein
