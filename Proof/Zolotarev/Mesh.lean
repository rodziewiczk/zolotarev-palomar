module

public import Proof.Zolotarev.Rectangles

@[expose] public section

/-! Exact coverage of the generator mesh, including both endpoints. -/

noncomputable section
namespace Zolotarev.Grid.Generator

open Set

lemma mesh_cover {a d x : ℝ} {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hx : x ∈ Icc a (a + m*d)) :
    ∃ i : ℕ, i < m ∧ x ∈ Icc (a + i*d) (a + (↑i+1)*d) := by
  let y := (x-a)/d
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have h₀ : y ≤ m := (div_le_iff₀ hd).mpr (by linarith [hx.2])
  let i := min ⌊y⌋₊ (m-1)
  have hi : i < m := by unfold i; omega
  have hu : (i : ℝ) ≤ y := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hv : y ≤ (i : ℝ) + 1 := by
    rcases le_total ⌊y⌋₊ (m-1) with hl | hl
    · simpa only [i,min_eq_left hl] using (Nat.lt_floor_add_one y).le
    · have he : i+1 = m := by unfold i; omega
      rw [← Nat.cast_one, ← Nat.cast_add, he]
      exact h₀
  refine ⟨i,hi,?_,?_⟩
  · linarith [(le_div_iff₀ hd).mp hu]
  · linarith [(div_le_iff₀ hd).mp hv]

def pAt (P : ℝ) (i : ℕ) := P + i*0.002
def hAt (j : ℕ) : ℝ := -0.5 + j*0.02
def ξAt (k : ℕ) : ℝ := k*0.03

def box (P : ℝ) (i j : ℕ) : Rect :=
  ⟨pAt P i,pAt P (i+1),hAt j,hAt (j+1)⟩

def Active (n k : ℕ) (b : Rect) : Prop :=
  -1.14 ≤ (k:ℝ) - n*b.x₀ ∧ (k:ℝ) - n*b.x₁ ≤ 0.55

def Near (n k : ℕ) (b : Rect) : Prop :=
  -0.75 ≤ (k:ℝ) - n*b.x₀ ∧ (k:ℝ) - n*b.x₁ ≤ 0.15

def Tested (n k : ℕ) (p h : ℝ) : Prop :=
  (k:ℝ) - n*p ∈ Icc (-1.20) 0.61 ∧ h + k - n*p ∈ Icc (-0.70) 0.11

theorem box_cover {P p h : ℝ} {m : ℕ} (hm : 0 < m)
    (hp : p ∈ Icc P (pAt P m)) (hh : |h| ≤ 0.5) :
    ∃ i j : ℕ, i < m ∧ j < 50 ∧ (box P i j).inside p h := by
  obtain ⟨i,hi,hi'⟩ := mesh_cover (by exact hm) (by norm_num : (0:ℝ) < 0.002) hp
  have he : h ∈ Icc (-0.5 : ℝ) (-0.5 + (50:ℕ)*0.02) := by
    norm_num at hh ⊢
    exact abs_le.mp hh
  obtain ⟨j,hj,hj'⟩ := mesh_cover (by norm_num : 0 < (50:ℕ))
    (by norm_num : (0:ℝ) < 0.02) he
  refine ⟨i,j,hi,hj,?_⟩
  simpa only [box,Rect.inside,pAt,hAt,Nat.cast_succ] using And.intro hi' hj'

theorem ξ_cover {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.5) :
    ∃ k : ℕ, k < 50 ∧ x ∈ Icc (ξAt k) (ξAt (k+1)) := by
  have he : x ∈ Icc (0:ℝ) (0 + (50:ℕ)*0.03) := by norm_num at hx ⊢; exact hx
  obtain ⟨k,hk,hk'⟩ := mesh_cover (by norm_num : 0 < (50:ℕ))
    (by norm_num : (0:ℝ) < 0.03) he
  exact ⟨k,hk,by simpa only [ξAt,Nat.cast_succ,zero_add] using hk'⟩

lemma nearest {p z : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hp : p ∈ Icc (0.304 : ℝ) 0.5) (hz : z ∈ Icc (-0.64 : ℝ) 0.05) :
    ∃ k : ℕ, k ≤ n ∧ |n*p+z-k| ≤ 0.5 := by
  let u := n*p+z+0.5
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 0 ≤ u := by
    unfold u
    nlinarith [hp.1,hz.1]
  have hv : u ≤ n := by
    unfold u
    nlinarith [hp.2,hz.2]
  refine ⟨⌊u⌋₊,Nat.floor_le_of_le hv,abs_le.mpr ?_⟩
  have h₁ := Nat.floor_le hu
  have h₂ := Nat.lt_floor_add_one u
  unfold u at *
  constructor <;> linarith

variable {P p h : ℝ} {i j n k : ℕ}

lemma p_width : (box P i j).x₁ = (box P i j).x₀ + 0.002 := by
  simp [box,pAt,add_mul,add_assoc]

lemma h_width : (box P i j).y₁ = (box P i j).y₀ + 0.02 := by
  simp [box,hAt,add_mul,add_assoc]

lemma ξ_width : ξAt (k+1) = ξAt k + 0.03 := by simp [ξAt,add_mul]

theorem active (hi : (box P i j).inside p h) (hh : |h| ≤ 0.5)
    (he : h+k-n*p ∈ Icc (-0.64 : ℝ) 0.05) : Active n k (box P i j) := by
  constructor <;> linarith [he.1,he.2,(abs_le.mp hh).1,(abs_le.mp hh).2,
    mul_le_mul_of_nonneg_left hi.1.1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hi.1.2 (Nat.cast_nonneg (α:=ℝ) n)]

theorem near (hi : (box P i j).inside p h) (hh : |h| ≤ 0.06)
    (he : h+k-n*p ∈ Icc (-0.64 : ℝ) 0.05) : Near n k (box P i j) := by
  constructor <;> linarith [he.1,he.2,(abs_le.mp hh).1,(abs_le.mp hh).2,
    mul_le_mul_of_nonneg_left hi.1.1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hi.1.2 (Nat.cast_nonneg (α:=ℝ) n)]

theorem tested (hn : n ≤ 18) (hi : (box P i j).inside p h) (hh : |h| ≤ 0.5)
    (he : h+k-n*p ∈ Icc (-0.64 : ℝ) 0.05)
    {u v : ℝ} (hv : (box P i j).vertex u v) : Tested n k u v := by
  have hw := p_width (P:=P) (i:=i) (j:=j)
  have hw' := h_width (P:=P) (i:=i) (j:=j)
  have hp : |u-p| ≤ 0.002 := by
    rcases hv.1 with h₁|h₁ <;> rw [abs_le] <;> constructor <;> linarith [hi.1.1,hi.1.2]
  have hy : |v-h| ≤ 0.02 := by
    rcases hv.2 with h₁|h₁ <;> rw [abs_le] <;> constructor <;> linarith [hi.2.1,hi.2.2]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 (Nat.cast_nonneg (α:=ℝ) n)
  have h₃ : (n:ℝ) ≤ 18 := by exact_mod_cast hn
  exact ⟨⟨by linarith [he.1,(abs_le.mp hh).2],by linarith [he.2,(abs_le.mp hh).1]⟩,
    by linarith [he.1,(abs_le.mp hy).1], by linarith [he.2,(abs_le.mp hy).2]⟩

theorem exterior (hi : (box P i j).inside p h) (hh : 0.06 < |h|)
    {u v : ℝ} (hv : (box P i j).vertex u v) : 0.06 ≤ |v| := by
  have hy : hAt j ≤ h ∧ h ≤ hAt (j+1) := hi.2
  have hv' : v = hAt j ∨ v = hAt (j+1) := hv.2
  simp only [hAt,Nat.cast_succ] at hy hv'
  rcases lt_abs.mp hh with h₁|h₁
  · have hj : 28 ≤ j := by
      by_contra! h₂
      have h₃ : (j:ℝ) ≤ 27 := by exact_mod_cast (show j ≤ 27 by omega)
      linarith
    have h₃ : 28 ≤ (j:ℝ) := by exact_mod_cast hj
    exact le_trans (by rcases hv' with hv'|hv' <;> linarith) (le_abs_self v)
  · have hj : j ≤ 21 := by
      by_contra! h₂
      have h₃ : 22 ≤ (j:ℝ) := by exact_mod_cast (show 22 ≤ j by omega)
      linarith
    have h₃ : (j:ℝ) ≤ 21 := by exact_mod_cast hj
    exact le_trans (by rcases hv' with hv'|hv' <;> linarith) (neg_le_abs v)

end Zolotarev.Grid.Generator
