module

public import Proof.SevenMeshScale

@[expose] public section

/-!
The three tests are affine in the surplus and selected coordinate.
Their integer form uses t + 3 to avoid signed coordinates. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

variable (q : Tests)

def axis (u t : ℝ) : ℝ := if q.useP then u-3 else t

def Safe (b : Bool) (x t : ℝ) : Prop :=
  q.factor*1000*x < q.height ∧
  q.factor*1000*x < q.leftSlope*(t+3)-(q.leftCost:ℝ) ∧
  q.factor*1000*x < (q.rightCost b:ℝ)-q.rightSlope b*(t+3)

lemma unscale {x y : ℕ} (hp : point p ∈ band) (hi : time i ∈ Icc (-3:ℝ) 21)
    (ht : (topN q.model p i+e)*mulN q + x*chargeN q.model <
      bottomN q.model p i*mulN q + y*chargeN q.model) :
    q.factor*1000*aboveNode q.model p i e*unit + x < y := by
  let m := q.model
  have hh : (↑(topN m p i+e:ℕ):ℝ)*mulN q+x*chargeN m <
      (bottomN m p i:ℝ)*mulN q+y*chargeN m := by exact_mod_cast ht
  have hm : (mulN q:ℝ)=q.factor*1000000*(unit:ℝ) := by
    rw [mulN,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hc : (chargeN m:ℝ)=1000*baseN m := by rw [chargeN,Nat.cast_mul,Nat.cast_ofNat]
  have hv := mul_le_mul_of_nonneg_right (charged_node m hp hi e) (Nat.cast_nonneg (α:=ℝ) (mulN q))
  rw [hm,hc] at hh
  rw [hm] at hv
  apply lt_of_mul_lt_mul_left _ (base_pos m).le
  linarith only [hh,hv]

lemma pass_node_ok (hp : point p ∈ band) (hi : time i ∈ Icc (-3:ℝ) 21)
    (h : pass q p i e b = true) : Safe q b (aboveNode q.model p i e) (axis q (point p) (time i)) := by
  simp only [pass,decide_eq_true_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have ha := unscale q (x := 0) (y := q.height*unit) (e := e) hp hi (by simpa using h₁)
  have hb := unscale q hp hi h₂
  have hc := unscale q hp hi h₃
  rw [Nat.cast_zero,Nat.cast_mul] at ha
  rw [Nat.cast_mul,Nat.cast_mul] at hb hc
  have he : (axis q (point p) (time i)+3)*unit = ((if q.useP then p else i : ℕ):ℝ) := by
    cases hq : q.useP <;> simp [axis,hq,time,point,unit_pos.ne']
  refine ⟨?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_right _ unit_pos.le
  · linarith only [ha]
  · linarith only [hb,congrArg (fun w : ℝ => (q.leftSlope:ℝ)*w) he]
  · linarith only [hc,congrArg (fun w : ℝ => (q.rightSlope b:ℝ)*w) he]

end Zolotarev.Seven.Direct.Grid
