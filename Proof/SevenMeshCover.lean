module

public import Proof.SevenMeshBox
public import Proof.MeshBand0
public import Proof.MeshBand1
public import Proof.MeshBand2
public import Proof.MeshBand3
public import Proof.MeshBand4
public import Proof.MeshBand5
public import Proof.MeshBand6
public import Proof.MeshBand7

@[expose] public section

/-!
Every binary subdivision covers its two closed subintervals.
Combining the eight top-level strips finishes the localization test.
-/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

variable {q : Tests}

def Covers (q : Tests) (l r i j : ℕ) : Prop :=
  ∀ u ∈ Icc (point l) (point r), ∀ t ∈ Icc (time i) (time j), Nearby q u t → Located q u t

lemma join_t (a : Covers q l r i k) (b : Covers q l r k j) : Covers q l r i j := by
  intro u hp t ht
  rcases le_total t (time k) with h|h
  · exact a u hp t ⟨ht.1,h⟩
  · exact b u hp t ⟨h,ht.2⟩

lemma mid_in {f : ℕ → ℝ} (hf : Monotone f) {x y : ℝ} (ha : f i ∈ Icc x y)
    (hb : f j ∈ Icc x y) : f ((i+j)/2) ∈ Icc x y := by
  rcases le_total i j with hh|hh
  · exact ⟨ha.1.trans (hf (by omega)),(hf (by omega)).trans hb.2⟩
  · exact ⟨hb.1.trans (hf (by omega)),(hf (by omega)).trans ha.2⟩

lemma tree_ok {n : ℕ} (hD : Domain l r i j) (h : treeFor q n l r i j = true) :
    Covers q l r i j := by
  induction n generalizing l r i j with
  | zero => exact fun _ hp _ ht => box_ok q hD h hp ht
  | succ n ih =>
    rw [treeFor,Bool.or_eq_true] at h
    rcases h with hw|hw
    · exact fun _ hp _ ht => box_ok q hD hw hp ht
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
      exact join_t (ih ⟨hD.left,hD.right,hD.bottom,hh⟩ hw.1)
        (ih ⟨hD.left,hD.right,hh,hD.top⟩ hw.2)

lemma from_strip {i j depth : ℕ} (hb : i ≤ 157286400) (ht : j ≤ 157286400)
    (hs : treeFor q depth 917504 5636096 i j = true) : Covers q 917504 5636096 i j := by
  have hh (k : ℕ) (hk : k ≤ 157286400) : time k ∈ Icc (-3:ℝ) 21 :=
    ⟨(show -3 ≤ time 0 by norm_num [time,point]).trans (time_mono (Nat.zero_le _)),
      (time_mono hk).trans (by norm_num [time,point,unit])⟩
  apply tree_ok _ hs
  exact ⟨by norm_num [point,band,unit,mem_Icc],by norm_num [point,band,unit,mem_Icc],hh i hb,hh j ht⟩

theorem locate (hp : u ∈ band) (ht : t ∈ Icc (-3:ℝ) 10) : Located sevenTests u t := by
  have h0 := from_strip (q := sevenTests) (by decide) (by decide) strip0
  have h1 := from_strip (q := sevenTests) (by decide) (by decide) strip1
  have h2 := from_strip (q := sevenTests) (by decide) (by decide) strip2
  have h3 := from_strip (q := sevenTests) (by decide) (by decide) strip3
  have h4 := from_strip (q := sevenTests) (by decide) (by decide) strip4
  have h5 := from_strip (q := sevenTests) (by decide) (by decide) strip5
  have h6 := from_strip (q := sevenTests) (by decide) (by decide) strip6
  have h7 := from_strip (q := sevenTests) (by decide) (by decide) strip7
  have hh := (join_t (join_t (join_t (join_t (join_t (join_t (join_t h0 h1) h2) h3) h4) h5) h6) h7)
  apply hh
  · rw [show point 917504 = 0.14 by norm_num [point,unit],
      show point 5636096 = 0.86 by norm_num [point,unit]]
    exact hp
  · rw [show time 0 = -3 by norm_num [time,point],show time 85196800 = 10 by norm_num [time,point,unit]]
    exact ht
  · exact Or.inl (by decide)

end Zolotarev.Seven.Direct.Grid
