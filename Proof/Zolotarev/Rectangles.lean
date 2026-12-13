module

public import Proof.Zolotarev.Interpolation

@[expose] public section

/-! Composition of the one-dimensional bounds and geometric subdivision. -/

noncomputable section
namespace Zolotarev.Grid

open Set

structure Rect where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ

namespace Rect

def inside (b : Rect) (x y : ℝ) : Prop :=
  x ∈ Icc b.x₀ b.x₁ ∧ y ∈ Icc b.y₀ b.y₁

def vertex (b : Rect) (x y : ℝ) : Prop :=
  (x = b.x₀ ∨ x = b.x₁) ∧ (y = b.y₀ ∨ y = b.y₁)

def error (b : Rect) (M N : ℝ) : ℝ := Error b.x₀ b.x₁ M + Error b.y₀ b.y₁ N

def bounds (b : Rect) (M N : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc b.y₀ b.y₁, Curvature b.x₀ b.x₁ M (fun x => F x y)) ∧
  (∀ x ∈ Icc b.x₀ b.x₁, Curvature b.y₀ b.y₁ N (F x))

variable {b : Rect} {F : ℝ → ℝ → ℝ} {M N C x y : ℝ}

theorem upper (hM : 0 ≤ M) (hN : 0 ≤ N) (hc : b.bounds M N F)
    (hv : ∀ u v, b.vertex u v → F u v ≤ C) (hi : b.inside x y) :
    F x y ≤ C + b.error M N := by
  have hr (u : ℝ) (hu : u = b.x₀ ∨ u = b.x₁) : F u y ≤ C + Error b.y₀ b.y₁ N := by
    have hu' : u ∈ Icc b.x₀ b.x₁ := by
      rcases hu with rfl | rfl
      · exact left_mem_Icc.mpr (hi.1.1.trans hi.1.2)
      · exact right_mem_Icc.mpr (hi.1.1.trans hi.1.2)
    exact interpolate hi.2 hN (hc.2 _ hu') (hv _ _ ⟨hu,Or.inl rfl⟩) (hv _ _ ⟨hu,Or.inr rfl⟩)
  refine (interpolate hi.1 hM (hc.1 _ hi.2) (hr _ (Or.inl rfl)) (hr _ (Or.inr rfl))).trans ?_
  unfold error
  linarith

theorem upper_strict (hM : 0 ≤ M) (hN : 0 ≤ N) (hc : b.bounds M N F)
    (hv : ∀ u v, b.vertex u v → F u v + b.error M N < C) (hi : b.inside x y) :
    F x y < C := by
  let k := max (max (F b.x₀ b.y₀) (F b.x₀ b.y₁)) (max (F b.x₁ b.y₀) (F b.x₁ b.y₁))
  have hk : ∀ u v, b.vertex u v → F u v ≤ k := by
    intro u v huv
    rcases huv with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [k,le_max_iff]
  refine (upper hM hN hc hk hi).trans_lt ?_
  rw [← lt_sub_iff_add_lt]
  simp only [k,max_lt_iff]
  simp only [lt_sub_iff_add_lt]
  exact ⟨⟨hv _ _ ⟨Or.inl rfl,Or.inl rfl⟩, hv _ _ ⟨Or.inl rfl,Or.inr rfl⟩⟩,
    ⟨hv _ _ ⟨Or.inr rfl,Or.inl rfl⟩, hv _ _ ⟨Or.inr rfl,Or.inr rfl⟩⟩⟩

/-- A closed bisection tree. The split point need not be the exact
midpoint and may be rounded to an integer grid. -/
inductive Cover (leaf : Rect → Prop) : Rect → Prop where
  | done {b : Rect} (ok : leaf b) : Cover leaf b
  | splitX {b : Rect} {z : ℝ}
      (left : Cover leaf {b with x₁ := z}) (right : Cover leaf {b with x₀ := z}) :
      Cover leaf b
  | splitY {b : Rect} {z : ℝ}
      (left : Cover leaf {b with y₁ := z}) (right : Cover leaf {b with y₀ := z}) :
      Cover leaf b

theorem Cover.locate {leaf : Rect → Prop} (ht : Cover leaf b) (hi : b.inside x y) :
    ∃ c, leaf c ∧ c.inside x y := by
  induction ht with
  | done h => exact ⟨_,h,hi⟩
  | @splitX b z _ _ il ir =>
    rcases le_total x z with hx | hx
    · exact il ⟨⟨hi.1.1,hx⟩,hi.2⟩
    · exact ir ⟨⟨hx,hi.1.2⟩,hi.2⟩
  | @splitY b z _ _ il ir =>
    rcases le_total y z with hy | hy
    · exact il ⟨hi.1,hi.2.1,hy⟩
    · exact ir ⟨hi.1,hy,hi.2.2⟩

end Rect

/-- Interpolate first in the two ordinary coordinates, then apply
the weighted bound in the third coordinate at each remaining vertex. -/
theorem weighted_box {b : Rect} {l r x y z C M N R : ℝ}
    {a : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hi : b.inside x y) (hz : z ∈ Icc l r)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hr : 0 ≤ R)
    (hc : b.bounds M N (fun u v => F u v z))
    (ha : ∀ u v, b.vertex u v → 0 < l + a u v)
    (hξ : ∀ u v, b.vertex u v → Curvature l r ((l + a u v) * R)
      (fun ξ => (ξ + a u v) * F u v ξ))
    (hv : ∀ u v, b.vertex u v → ∀ ξ, ξ = l ∨ ξ = r →
      F u v ξ + (b.error M N + Error l r R) < C) :
    F x y z < C := by
  refine Rect.upper_strict (F := fun u v => F u v z) hm hn hc ?_ hi
  intro u v huv
  let k := max (F u v l) (F u v r)
  have he := weighted (f := F u v) (C := k) hz (ha u v huv) hr (hξ u v huv)
    (le_max_left _ _) (le_max_right _ _)
  have hk : k + (b.error M N + Error l r R) < C := by
    rw [← lt_sub_iff_add_lt, max_lt_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt]
    exact ⟨hv _ _ huv _ (Or.inl rfl), hv _ _ huv _ (Or.inr rfl)⟩
  linarith

end Zolotarev.Grid
