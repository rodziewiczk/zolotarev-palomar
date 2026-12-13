module

public import Proof.ArcFineReal
public import Proof.ArcExtra3
public import Proof.ArcExtra4

@[expose] public section

/-! Interpretation of the supplementary tests. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}



theorem supplement3 (hp : u ∈ Icc (0.41:ℝ) 0.45) (ht : t ∈ Icc (0.83:ℝ) 1.35) :
    Refined3 u t := by
  have hh : Valid Refined3 2686976 2949120 25100288 28508160 := by
    refine join_p (verify (box := refine3)
      (fun {_ _ _ _} hd he {_ _} ha hb => refine3_ok hd he ha hb) ?_ extra3_0)
      (verify (box := refine3)
      (fun {_ _ _ _} hd he {_ _} ha hb => refine3_ok hd he ha hb) ?_ extra3_1)
    all_goals constructor <;> norm_num [band,point,time,unit]
  refine hh u ?_ t ?_
  · norm_num [point,unit] at hp ⊢
    exact hp
  · norm_num [point,time,unit] at ht ⊢
    exact ht

theorem supplement4 (hp : u ∈ Icc (0.355:ℝ) 0.365) (ht : t ∈ Icc (0.97:ℝ) 1.46) :
    Refined4 u t := by
  have hh : Valid Refined4 2326528 2392064 26017792 29229056 := by
    refine join_p (verify (box := refine4)
      (fun {_ _ _ _} hd he {_ _} ha hb => refine4_ok hd he ha hb) ?_ extra4_0)
      (verify (box := refine4)
      (fun {_ _ _ _} hd he {_ _} ha hb => refine4_ok hd he ha hb) ?_ extra4_1)
    all_goals constructor <;> norm_num [band,point,time,unit]
  refine hh u ?_ t ?_
  · norm_num [point,unit] at hp ⊢
    exact hp
  · norm_num [point,time,unit] at ht ⊢
    exact ht

end Zolotarev.Arc
