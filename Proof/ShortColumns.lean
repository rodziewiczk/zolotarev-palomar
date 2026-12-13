module

public import Proof.Seven.Certificate

@[expose] public section

/-! Decode the ten short columns of the original power input. -/

namespace Zolotarev.Seven
open Finset

def shortCoeff (b c d : ℤ) (i : ℕ) :=
  if i = 1 then b else if i = 2 then c else if i = 3 then d else 0

def shortCheck (j : ℕ) (b c d : ℤ) : Bool :=
  every (fun i => decide (inputCoeff j i = shortCoeff b c d i)) 417

lemma read_short {j : ℕ} {b c d : ℤ} (he : shortCheck j b c d = true) (p : ℝ) :
    raw p j = (b:ℝ)*p + (c:ℝ)*p^2 + (d:ℝ)*p^3 := by
  have hh := (every_iff _ _).mp he
  rw [raw,← show (∑ i ∈ range 4, (inputCoeff j i:ℝ)*p^i) =
      ∑ i ∈ range 417, (inputCoeff j i:ℝ)*p^i from by
    refine sum_subset (range_mono (by decide)) ?_
    intro i hi hlo
    have hc : inputCoeff j i = shortCoeff b c d i := of_decide_eq_true (hh i (mem_range.mp hi))
    simp only [mem_range] at hlo
    rw [hc]
    simp [shortCoeff,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega]]
  have ha (i : ℕ) (hi : i < 417) : inputCoeff j i = shortCoeff b c d i :=
    of_decide_eq_true (hh i hi)
  norm_num [sum_range_succ,ha 0 (by decide),ha 1 (by decide),ha 2 (by decide),
    ha 3 (by decide),shortCoeff]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

lemma raw4 (p : ℝ) : raw p 4 = (-4622800000000000:ℝ)*p + (4622800000000000:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 4) (b := -4622800000000000) (c := 4622800000000000) (d := 0) (by decide +kernel) p

lemma raw5 (p : ℝ) : raw p 5 = (0:ℝ)*p + (0:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 5) (b := 0) (c := 0) (d := 0) (by decide +kernel) p

lemma raw6 (p : ℝ) : raw p 6 = (32975919117647059:ℝ)*p + (-131588419117647058:ℝ)*p^2 + (98612500000000000:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 6) (b := 32975919117647059) (c := -131588419117647058) (d := 98612500000000000) (by decide +kernel) p

lemma raw7 (p : ℝ) : raw p 7 = (14087500000000000:ℝ)*p + (-14087500000000000:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 7) (b := 14087500000000000) (c := -14087500000000000) (d := 0) (by decide +kernel) p

lemma raw8 (p : ℝ) : raw p 8 = (-60940747549019607:ℝ)*p + (159553247549019608:ℝ)*p^2 + (-98612500000000000:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 8) (b := -60940747549019607) (c := 159553247549019608) (d := -98612500000000000) (by decide +kernel) p

lemma raw9 (p : ℝ) : raw p 9 = (-14087500000000000:ℝ)*p + (14087500000000000:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 9) (b := -14087500000000000) (c := 14087500000000000) (d := 0) (by decide +kernel) p

lemma raw10 (p : ℝ) : raw p 10 = (-46853247549019607:ℝ)*p + (145465747549019608:ℝ)*p^2 + (-98612500000000000:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 10) (b := -46853247549019607) (c := 145465747549019608) (d := -98612500000000000) (by decide +kernel) p

lemma raw11 (p : ℝ) : raw p 11 = (-14087500000000000:ℝ)*p + (14087500000000000:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 11) (b := -14087500000000000) (c := 14087500000000000) (d := 0) (by decide +kernel) p

lemma raw12 (p : ℝ) : raw p 12 = (-47717572549019607:ℝ)*p + (146330072549019608:ℝ)*p^2 + (-98612500000000000:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 12) (b := -47717572549019607) (c := 146330072549019608) (d := -98612500000000000) (by decide +kernel) p

lemma raw13 (p : ℝ) : raw p 13 = (-14087500000000000:ℝ)*p + (14087500000000000:ℝ)*p^2 + (0:ℝ)*p^3 := by
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using
    read_short (j := 13) (b := -14087500000000000) (c := 14087500000000000) (d := 0) (by decide +kernel) p

end Zolotarev.Seven
