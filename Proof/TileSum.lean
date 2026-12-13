module

public import Proof.TileScore

@[expose] public section

/-! Three integration intervals allow lower resolution on the far side
of the Gaussian. Each subdivision count is free. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}
variable {l r N c : ℕ}

def Roof.area (R : Roof) (l r N : ℕ) :=
  Roof.ratio ((r-l)*R.p) ((r-l)*R.q) (N*M)

def sliceRoof (mode : Bool) (J W : Box) (l r N : ℕ) :=
  (rowRoof mode J W l r N).area l r N

def totalRoof (mode : Bool) (J W : Box) (a b c : ℕ) : Roof :=
  let d := sliceRoof mode J W 0 4 a
  let e := sliceRoof mode J W 4 6 b
  let f := sliceRoof mode J W 6 12 c
  ((d.add e).add f).add ⟨1000,0⟩

lemma Roof.area_le (R : Roof) (hl : l ≤ r) (hn : 0 < N) :
    Below (stride l r N*R.value) (R.area l r N) := by
  have he := ratio_bound ((r-l)*R.p) ((r-l)*R.q) (Nat.mul_pos hn mn)
  rw [val_nat] at he
  apply he.mono
  unfold stride Roof.value val
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl]
  exact le_of_eq (by ring)

lemma Window.slice (h : Window n p v w mode J W) (hl : l ≤ r) (hr : r ≤ 12)
    (hn : 0 < N) : Cover (need mode n p v w) (Ioc (l:ℝ) r) (sliceRoof mode J W l r N).value :=
  (h.row hl hr hn).increase (Roof.area_le _ hl hn)

lemma Window.sums (h : Window n p v w mode J W) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ L, Cover (need mode n p v w) (Ioc 0 12) L ∧ Below (L+0.0000001) (totalRoof mode J W a b c) := by
  have h₀ := h.slice (show 0 ≤ 4 by decide) (by decide) ha
  have h₁ := h.slice (show 4 ≤ 6 by decide) (by decide) hb
  have h₂ := h.slice (show 6 ≤ 12 by decide) (by decide) hc
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at h₀ h₁ h₂
  have he := (h₀.append h₁ (by norm_num) (by norm_num)).append h₂ (by norm_num) (by norm_num)
  refine ⟨_,he,?_⟩
  rw [totalRoof,Below,Roof.plus,Roof.plus,Roof.plus]
  exact add_le_add_right (by norm_num [Roof.value,val,M]) _

end Zolotarev.Projection
