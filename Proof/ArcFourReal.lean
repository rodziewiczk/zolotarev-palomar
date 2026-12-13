module

public import Proof.ArcVerify
public import Proof.ArcCover4

@[expose] public section

/-! The nine strips for four observations form one closed interval. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


lemma strip (hl : 2031616 ≤ l) (hr : l ≤ r) (hu : r ≤ 3244032)
    (h : cover box4 20 l r 23920640 32768000 = true) :
    Valid Result4 l r 23920640 32768000 := by
  refine verify (box := box4) (fun {_ _ _ _} hd he {_ _} ha hb => box4_ok hd he ha hb) ?_ h
  have ha := point_mono hl
  have hb := point_mono hr
  have hc := point_mono hu
  norm_num [point,unit] at ha hb hc
  constructor
  · rw [band,point,unit]
    constructor <;> norm_num <;> linarith
  · rw [band,point,unit]
    constructor <;> norm_num <;> linarith
  · norm_num [point,time,unit]
  · norm_num [point,time,unit]

theorem four_real (hp : u ∈ Icc (0.31:ℝ) 0.495) (ht : t ∈ Icc (0.65:ℝ) 2) :
    Result4 u t := by
  have h0 := strip (by decide) (by decide) (by decide) cover4_0
  have h1 := strip (by decide) (by decide) (by decide) cover4_1
  have h2 := strip (by decide) (by decide) (by decide) cover4_2
  have h3 := strip (by decide) (by decide) (by decide) cover4_3
  have h4 := strip (by decide) (by decide) (by decide) cover4_4
  have h5 := strip (by decide) (by decide) (by decide) cover4_5
  have h6 := strip (by decide) (by decide) (by decide) cover4_6
  have h7 := strip (by decide) (by decide) (by decide) cover4_7
  have h8 := strip (by decide) (by decide) (by decide) cover4_8
  have hh := (join_p (join_p (join_p (join_p (join_p (join_p (join_p (join_p h0 h1) h2) h3) h4) h5) h6) h7) h8)
  refine hh u ?_ t ?_
  · norm_num [point,unit] at hp ⊢
    exact hp
  · norm_num [point,time,unit] at ht ⊢
    exact ht

end Zolotarev.Arc
