module

public import Proof.ArcResults
public import Proof.ArcCover3

@[expose] public section

/-! A recursive split covers both closed subintervals including
the common endpoint. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


variable {P : ℝ → ℝ → Prop} {box : ℕ → ℕ → ℕ → ℕ → Bool}

def Valid (P : ℝ → ℝ → Prop) (l r i j : ℕ) : Prop :=
  ∀ u ∈ Icc (point l) (point r), ∀ t ∈ Icc (time i) (time j), P u t

lemma join_p (a : Valid P l k i j) (b : Valid P k r i j) : Valid P l r i j := by
  intro u hp t ht
  rcases le_total u (point k) with h|h
  · exact a u ⟨hp.1,h⟩ t ht
  · exact b u ⟨h,hp.2⟩ t ht

lemma join_time (a : Valid P l r i k) (b : Valid P l r k j) : Valid P l r i j := by
  intro u hp t ht
  rcases le_total t (time k) with h|h
  · exact a u hp t ⟨ht.1,h⟩
  · exact b u hp t ⟨h,ht.2⟩

lemma verify {n : ℕ} (hbox : ∀ {l r i j : ℕ}, Domain l r i j → box l r i j = true →
    ∀ {u t : ℝ}, u ∈ Icc (point l) (point r) → t ∈ Icc (time i) (time j) → P u t)
    (hD : Domain l r i j) (h : cover box n l r i j = true) : Valid P l r i j := by
  induction n generalizing l r i j with
  | zero => exact fun _ hp _ ht => hbox hD h hp ht
  | succ n ih =>
    rw [cover,Bool.or_eq_true] at h
    rcases h with hw|hw
    · exact fun _ hp _ ht => hbox hD hw hp ht
    split at hw
    · rw [Bool.and_eq_true] at hw
      have hh := mid_in point_mono hD.left hD.right
      have h₁ := ih ⟨hD.left,hh,hD.bottom,hD.top⟩ hw.1
      have h₂ := ih ⟨hh,hD.right,hD.bottom,hD.top⟩ hw.2
      intro u hp t ht
      rcases le_total u (point ((l+r)/2)) with h|h
      · exact h₁ u ⟨hp.1,h⟩ t ht
      · exact h₂ u ⟨h,hp.2⟩ t ht
    · rw [Bool.and_eq_true] at hw
      have hh := mid_in time_mono hD.bottom hD.top
      exact join_time (ih ⟨hD.left,hD.right,hD.bottom,hh⟩ hw.1)
        (ih ⟨hD.left,hD.right,hh,hD.top⟩ hw.2)


theorem three_real (hp : u ∈ Icc (0.325:ℝ) 0.475) (ht : t ∈ Icc (0.45:ℝ) 1.45) :
    Result3 u t := by
  refine verify (box := box3) (fun {_ _ _ _} hd he {_ _} ha hb => box3_ok hd he ha hb) ?_ cover3 u ?_ t ?_
  · constructor <;> norm_num [band,point,time,unit]
  · norm_num [point,unit] at hp ⊢
    exact hp
  · norm_num [point,time,unit] at ht ⊢
    exact ht

end Zolotarev.Arc
