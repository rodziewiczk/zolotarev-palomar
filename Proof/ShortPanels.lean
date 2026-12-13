module

public import Proof.ShortCells

@[expose] public section

/-! The grid denominator is a multiple of six, so the changes at
1/2 and 2/3 are exact boundaries between open panels. -/

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


def Panel (N k : ℕ) := Ioo ((k:ℝ)/(↑(6*N:ℕ):ℝ)) (((k+1:ℕ):ℝ)/(↑(6*N:ℕ):ℝ))

lemma endpoints (hn : 0 < N) (hs : s ∈ Panel N k) :
    Dn s (k*M/(6*N)) ∧ Up s ((k+1)*M/(6*N)+1) := by
  have hn' : 0 < (↑(6*N:ℕ):ℝ) := by positivity
  have hi : Dn s (k*M/(6*N)) := by
    apply le_trans _ hs.1.le
    have hh := cast_dn (k*M) (6*N)
    rw [Nat.cast_mul,Nat.cast_mul (m := k)] at hh
    unfold val
    have hm := mp
    field_simp
    linarith
  have hj : Up s ((k+1)*M/(6*N)+1) := by
    refine ⟨le_trans (by positivity) hs.1.le,hs.2.le.trans ?_⟩
    have hh := cast_up ((k+1)*M) (show 0<6*N by omega)
    rw [Nat.cast_mul,Nat.cast_mul (m := (k+1)*M/(6*N)+1),Nat.cast_add (m := (k+1)*M/(6*N)),Nat.cast_one] at hh
    unfold val
    have hm := mp
    rw [Nat.cast_add (m := (k+1)*M/(6*N)),Nat.cast_one]
    field_simp
    linarith
  exact ⟨hi,hj⟩

lemma between (hn : 0 < N) (hs : s ∈ Panel N k) :
    0 < s ∧ ↑k < s*(6*N) ∧ s*(6*N) < ↑k+1 := by
  have hn' : 0 < (↑(6*N:ℕ):ℝ) := by positivity
  have hp : 0 < s := lt_of_le_of_lt (by positivity) hs.1
  obtain ⟨hl,hu⟩ := hs
  rw [div_lt_iff₀ hn'] at hl
  rw [lt_div_iff₀ hn'] at hu
  push_cast at hl hu
  exact ⟨hp,hl,hu⟩

lemma low_panel (hm : Standard μ) (H : ℝ) (three : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hc : three = true → a = 0.06)
    (hn : 0 < N) (hk : k < 4*N) (hs : s ∈ Panel N k) :
    lowValue three a μ H s ≤ val (lowTile three v w d N k) := by
  obtain ⟨hi,hj⟩ := endpoints hn hs
  obtain ⟨hp,hl,hu⟩ := between hn hs
  have hn' : (0:ℝ) < N := by positivity
  have hs' : s ∈ Ioo (0:ℝ) (2/3) := by
    refine ⟨hp,lt_of_mul_lt_mul_right ?_ hn'.le⟩
    linarith only [hu,show (k:ℝ)+1 ≤ 4*N by exact_mod_cast hk]
  refine (low_cell hm H three (decide (k<3*N)) hv hw ha hc hs' hi hj ?_).2
  split_ifs with h
  · have hh : k+1 ≤ 3*N := of_decide_eq_true h
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [hu,show (k:ℝ)+1 ≤ 3*N by exact_mod_cast hh]
  · have hh : 3*N ≤ k := le_of_not_gt (fun H => h (decide_eq_true H))
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [hl,show 3*(N:ℝ) ≤ k by exact_mod_cast hh]

lemma high_panel (hm : Standard μ) (H : ℝ) (three budget : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hn : 0 < N) (hk : k < 2*N) (hs : s ∈ Panel N k) :
    highValue three budget a μ H (1-s) ≤ val (highTile three budget v w d N k) := by
  obtain ⟨hi,hj⟩ := endpoints hn hs
  obtain ⟨hp,_,hu⟩ := between hn hs
  have hn' : (0:ℝ) < N := by positivity
  have hs' : s ∈ half := by
    refine ⟨hp,lt_of_mul_lt_mul_right ?_ hn'.le⟩
    linarith only [hu,hn',show (k:ℝ)+1 ≤ 2*N by exact_mod_cast hk]
  exact (high_cell hm H three budget hv hw ha hs' hi hj).2

end Zolotarev.Short.Grid
