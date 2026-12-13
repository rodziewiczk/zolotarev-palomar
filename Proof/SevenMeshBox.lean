module

public import Proof.SevenMeshBlend

@[expose] public section

/-! Interpretation of the windows and both kinds of leaves. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

variable (q : Tests)

def Located (u t : ℝ) : Prop :=
  0 ≤ net q.model u t →
    (if q.model.n ≤ 4 then 0.31 else 0.34) < u ∧ 1000*u < q.pMax ∧ 0 < q.model.n*u-t ∧ 1000*(q.model.n*u-t) < q.uMax ∧
    ∃ b : Bool, Safe q b (net q.model u t) (axis q u t) ∧ (b = true → (q.pTight:ℝ) < 1000*u ∧ 1000*(q.model.n*u-t) < q.uTight)

lemma window_ok (hw : window q l r i j = true) (hp : u ∈ Icc (point l) (point r))
    (ht : t ∈ Icc (time i) (time j)) :
    (if q.model.n ≤ 4 then 0.31 else 0.34) < u ∧ 1000*u < q.pMax ∧ 0 < q.model.n*u-t ∧ 1000*(q.model.n*u-t) < q.uMax := by
  rw [window,decide_eq_true_iff] at hw
  unfold centre at hw
  obtain ⟨hl,hr⟩ := hp
  obtain ⟨hi,hj⟩ := ht
  rw [point,div_le_iff₀ unit_pos] at hl
  rw [point,le_div_iff₀ unit_pos] at hr
  rw [time,point,sub_le_iff_le_add,div_le_iff₀ unit_pos] at hi
  rw [time,point,le_sub_iff_add_le,le_div_iff₀ unit_pos] at hj
  have ha : (if q.model.n ≤ 4 then 310 else 340 : ℝ)*unit < 1000*l := by
    split_ifs with h <;> simpa [h] using (show (↑(if q.model.n ≤ 4 then 310 else 340 : ℕ):ℝ)*unit < 1000*l by exact_mod_cast hw.1)
  have hb : 1000*(r:ℝ) < q.pMax*unit := by exact_mod_cast hw.2.1
  have hc : (j:ℝ) < 3*unit+q.model.n*l := by exact_mod_cast hw.2.2.1
  have hd : 1000*(3*(unit:ℝ)+q.model.n*r) < 1000*i+q.uMax*unit := by exact_mod_cast hw.2.2.2
  refine ⟨?_,?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_right _ unit_pos.le <;>
    (try split_ifs at ha ⊢) <;> linarith only [hl,hr,hi,hj,ha,hb,hc,hd,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q.model.n),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q.model.n)]

lemma close_ok (hw : inner q l r i = true) (hp : u ∈ Icc (point l) (point r))
    (ht : t ∈ Icc (time i) (time j)) : (q.pTight:ℝ) < 1000*u ∧ 1000*(q.model.n*u-t) < q.uTight := by
  rw [inner,decide_eq_true_iff] at hw
  unfold centre at hw
  obtain ⟨hl,hr⟩ := hp
  obtain ⟨hi,_⟩ := ht
  rw [point,div_le_iff₀ unit_pos] at hl
  rw [point,le_div_iff₀ unit_pos] at hr
  rw [time,point,sub_le_iff_le_add,div_le_iff₀ unit_pos] at hi
  have ha : q.pTight*(unit:ℝ) < 1000*l := by exact_mod_cast hw.1
  have hb : 1000*(3*(unit:ℝ)+q.model.n*r) < 1000*i+q.uTight*unit := by exact_mod_cast hw.2
  constructor <;> apply lt_of_mul_lt_mul_right _ unit_pos.le <;> linarith only [hl,hr,hi,ha,hb,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q.model.n)]

structure Domain (l r i j : ℕ) : Prop where
  left : point l ∈ band
  right : point r ∈ band
  bottom : time i ∈ Icc (-3:ℝ) 21
  top : time j ∈ Icc (-3:ℝ) 21

lemma margin_value (m : Model) (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    (errN m l r i j:ℝ)/baseN m = margin m l r i j := by
  have hl : l ≤ r := by
    have hh := hp.1.trans hp.2
    rw [point,point,div_le_div_iff_of_pos_right unit_pos] at hh
    exact_mod_cast hh
  have hi : i ≤ j := by
    have hh := ht.1.trans ht.2
    rw [time,time,sub_le_sub_iff_right,point,point,div_le_div_iff_of_pos_right unit_pos] at hh
    exact_mod_cast hh
  rw [margin_eq m hl hi,mul_div_cancel_left₀ _ (base_pos m).ne']

def Nearby (u t : ℝ) : Prop :=
  q.model.n ≤ 7 ∨ t-q.model.n*u ∈ Icc (-7:ℝ) 5

lemma not_away (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j))
    (h : Nearby q u t) : away q l r i j ≠ true := by
  intro hf
  rw [away,decide_eq_true_iff] at hf
  rcases h with hn|hn
  · exact (not_lt.mpr hn) hf.1
  obtain ⟨hl,hr⟩ := hp
  obtain ⟨hi,hj⟩ := ht
  rw [point,div_le_iff₀ unit_pos] at hl
  rw [point,le_div_iff₀ unit_pos] at hr
  rw [time,point,sub_le_iff_le_add,div_le_iff₀ unit_pos] at hi
  rw [time,point,le_sub_iff_add_le,le_div_iff₀ unit_pos] at hj
  unfold centre at hf
  rcases hf.2 with he|he
  · have hh : (j:ℝ)+7*unit < 3*(unit:ℝ)+q.model.n*l := by exact_mod_cast he
    linarith only [hh,hj,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q.model.n),
      mul_le_mul_of_nonneg_right hn.1 unit_pos.le]
  · have hh : 3*(unit:ℝ)+q.model.n*r+5*unit < i := by exact_mod_cast he
    linarith only [hh,hi,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q.model.n),
      mul_le_mul_of_nonneg_right hn.2 unit_pos.le]

lemma box_ok (hD : Domain l r i j) (hw : box q l r i j = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    Nearby q u t → Located q u t := by
  intro hdistance hn
  have hm := margin_value q.model hp ht
  unfold margin at hm
  simp only [box,Bool.or_eq_true,Bool.and_eq_true] at hw
  replace hw := hw.resolve_left (not_away q hp ht hdistance)
  rcases hw with ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩|⟨⟨⟨⟨hw,ha⟩,hb⟩,hc⟩,hd⟩
  · have hh : OK q none (net q.model u t) (axis q u t) := by
      apply transfer (q := q) hD.left hD.right hp ht
      intro v hv w ht'
      rw [← hm]
      rcases hv with rfl|rfl <;> rcases ht' with rfl|rfl
      · exact negative_node_ok q.model hD.left hD.bottom ha
      · exact negative_node_ok q.model hD.left hD.top hb
      · exact negative_node_ok q.model hD.right hD.bottom hc
      · exact negative_node_ok q.model hD.right hD.top hd
    exact False.elim ((not_lt.mpr hn) hh)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := window_ok q hw hp ht
    refine ⟨h₁,h₂,h₃,h₄,inner q l r i,?_,fun h => close_ok q h hp ht⟩
    apply transfer (q := q) (mode := some (inner q l r i)) hD.left hD.right hp ht
    intro v hv w ht'
    rw [← hm]
    rcases hv with rfl|rfl <;> rcases ht' with rfl|rfl
    · exact pass_node_ok q hD.left hD.bottom ha
    · exact pass_node_ok q hD.left hD.top hb
    · exact pass_node_ok q hD.right hD.bottom hc
    · exact pass_node_ok q hD.right hD.top hd

end Zolotarev.Seven.Direct.Grid
