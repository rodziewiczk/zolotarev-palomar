module

public import Proof.NineTailRows
public import Proof.SmallComparison
public import Proof.SmallLower
public import Proof.SevenIntegral

@[expose] public section

noncomputable section
namespace Zolotarev.Nine

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

def lowConstant : ℝ := 40367/100000

abbrev Above := Small.Above 6 lowConstant

namespace Tail

open Seven.Smoothing Seven.Grid Seven.FP

lemma sound {l r N : ℕ} {b : ℝ} (hc : test l r N = true) (hl : Dn b l) (hr : Up b r) :
    Quadrature 9 lowConstant b := by
  have hs : √(↑(9:ℕ):ℝ) ≤ (↑(300000:ℕ):ℝ)/100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  simpa only [Nat.cast_ofNat,lowConstant] using check_at_sound hs
    (c := 40367) hc hl hr

lemma cover_next {l r N : ℕ} {b : ℝ} (hc : test l r N = true) (hl : Dn b l)
    (tail : Dn b r → Quadrature 9 lowConstant b) : Quadrature 9 lowConstant b := by
  rcases le_total b (val r) with h|h
  · exact sound hc hl ⟨(nn _).trans hl,h⟩
  · exact tail h

theorem full (b : ℝ) (hb : b ∈ Icc (2.13:ℝ) 7.5) : Quadrature 9 lowConstant b := by
  have h : Dn b 21300000000 := by norm_num [Dn,val,Seven.FP.M]; linarith [hb.1]
  refine cover_next row0 h (fun h => ?_)
  refine cover_next row1 h (fun h => ?_)
  refine cover_next row2 h (fun h => ?_)
  refine cover_next row3 h (fun h => ?_)
  refine cover_next row4 h (fun h => ?_)
  refine cover_next row5 h (fun h => ?_)
  refine cover_next row6 h (fun h => ?_)
  refine cover_next row7 h (fun h => ?_)
  refine cover_next row8 h (fun h => ?_)
  refine cover_next row9 h (fun h => ?_)
  refine cover_next row10 h (fun h => ?_)
  refine cover_next row11 h (fun h => ?_)
  refine cover_next row12 h (fun h => ?_)
  refine cover_next row13 h (fun h => ?_)
  refine cover_next row14 h (fun h => ?_)
  refine cover_next row15 h (fun h => ?_)
  refine cover_next row16 h (fun h => ?_)
  refine cover_next row17 h (fun h => ?_)
  refine cover_next row18 h (fun h => ?_)
  refine cover_next row19 h (fun h => ?_)
  refine cover_next row20 h (fun h => ?_)
  refine cover_next row21 h (fun h => ?_)
  refine cover_next row22 h (fun h => ?_)
  refine cover_next row23 h (fun h => ?_)
  refine cover_next row24 h (fun h => ?_)
  refine cover_next row25 h (fun h => ?_)
  refine cover_next row26 h (fun h => ?_)
  refine cover_next row27 h (fun h => ?_)
  refine cover_next row28 h (fun h => ?_)
  refine cover_next row29 h (fun h => ?_)
  apply sound row30 h
  constructor
  · linarith [hb.1]
  · norm_num [val,Seven.FP.M]
    linarith [hb.2]

end Tail

theorem large_excluded (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (H : ℝ) (ha : Above P H) : ρ P ≤ 2.13 := by
  refine Seven.Smoothing.excludeAt (by decide : 0 < 9) (by norm_num [lowConstant])
    ?_ Tail.full hP (H := H) ?_
  · norm_num [lowConstant]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · have he := closedCDF_normalizedSumLaw_raw P 9 (by decide) H
    rw [Nat.cast_ofNat] at he ⊢
    rw [he]
    simpa only [Above,Small.Above,Seven.Comparison.sampleSize,show (6:ℕ)+3 = 9 from rfl,Nat.cast_ofNat] using! ha

end Zolotarev.Nine
