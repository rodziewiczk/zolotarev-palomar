module

public import Proof.SevenMeshValues

@[expose] public section

/-! All tests use a common denominator for the two terms and the
quadratic interpolation error. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

def margin (m : Model) (l r i j : ℕ) :=
  ((curvature m:ℝ)*(point r-point l)^2+2*(time j-time i)^2)/4

variable (m : Model)

lemma unit_split : (unit:ℝ)^m.n = (unit:ℝ)^(m.n-2) * (unit:ℝ)^2 := by
  rw [← pow_add,Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 3) m.lo)]

lemma penalty_identity (hp : point p ∈ band) :
    (baseN m:ℝ)*(1 + quadratic m (point p)) + (↑(m.quad*p*(unit-p)*unit^(m.n-2):ℕ):ℝ) =
    (m.offset:ℝ)*(unit:ℝ)^m.n := by
  have := unit_pos
  rw [baseN,quadratic,output,point]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (p_valid hp).2.le,Nat.cast_pow,unit_split m]
  field_simp
  ring

lemma node_bound (hp : point p ∈ band) (hi : time i ∈ Icc (-3:ℝ) 21) :
    (baseN m:ℝ)*net m (point p) (time i)+bottomN m p i ≤ topN m p i := by
  have hw := mix_bound m hp hi
  have he := (div_le_iff₀ out_pos).mp (floor_ok m (p_valid hp).1 (p_valid hp).2 i)
  have hg := mul_le_mul_of_nonneg_left he (pow_nonneg unit_pos.le m.n)
  have hh : (baseN m:ℝ)*normalAt m (point p) (time i) ≥ (unit:ℝ)^m.n * floorN m p i := by
    rw [baseN,Nat.cast_mul,Nat.cast_pow]
    linarith only [hg]
  rw [net,topN,bottomN,Nat.cast_add,Nat.cast_mul (m.offset+_),Nat.cast_add,Nat.cast_pow]
  linarith only [hw,hh,penalty_identity m hp]

lemma margin_eq (hl : l ≤ r) (hi : i ≤ j) :
    (errN m l r i j:ℝ) = baseN m*margin m l r i j := by
  have := unit_pos
  rw [errN,margin,time,time,point,point,point,point,baseN,output]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub hl,Nat.cast_sub hi,unit_split m]
  field_simp
  ring

def aboveNode (p i e : ℕ) := net m (point p) (time i) + (e:ℝ)/baseN m

lemma charged_node (hp : point p ∈ band) (hi : time i ∈ Icc (-3:ℝ) 21) (e : ℕ) :
    (baseN m:ℝ)*aboveNode m p i e + bottomN m p i ≤ ↑(topN m p i+e:ℕ) := by
  rw [aboveNode,mul_add,mul_div_cancel₀ _ (base_pos m).ne',Nat.cast_add]
  linarith only [node_bound m hp hi]

lemma negative_node_ok (hp : point p ∈ band) (hi : time i ∈ Icc (-3:ℝ) 21)
    (h : negative m p i e = true) : aboveNode m p i e < 0 := by
  rw [negative,decide_eq_true_iff] at h
  have hh : (↑(topN m p i+e:ℕ):ℝ) < bottomN m p i := by exact_mod_cast h
  apply neg_of_mul_neg_right _ (base_pos m).le
  linarith only [charged_node m hp hi e,hh]

end Zolotarev.Seven.Direct.Grid
