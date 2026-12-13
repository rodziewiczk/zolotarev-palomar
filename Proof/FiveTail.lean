module

public import Proof.FiveCut
public import Proof.FiveTailRows

@[expose] public section

/-! The common Prawitz bound at five summands. A putative violation of
the binary comparison has a third absolute moment at most 2.13. -/

noncomputable section
namespace Zolotarev.Five

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

def lowConstant : ℝ := 40098/100000

def Above (μ : Measure ℝ) (H : ℝ) : Prop :=
  lowConstant*ρ μ < √5*((iid μ 5).real {x | S x ≤ H}-gaussianCDF (H/√5))

variable {P : ProbabilityMeasure ℝ} {x H : ℝ}

lemma above_of_beats (hP : StandardizedLaw P) (hb : Beats P 5 x) : Above P (x*√5) := by
  have he := closedCDF_normalizedSumLaw_raw P 5 (by decide) (x*√5)
  norm_num only [Nat.cast_ofNat,mul_div_cancel_right₀ _ (show √(5:ℝ) ≠ 0 by positivity)] at he
  rw [Above,mul_div_cancel_right₀ _ (by positivity)]
  have he' : (iid P 5).real {y | S y ≤ x*√5} = closedCDF (normalizedSumLaw P 5) x := he.symm
  rw [he']
  rw [Beats,Nat.cast_ofNat] at hb
  exact (mul_lt_mul_of_pos_right five_lower hP.thirdAbsoluteMoment_pos).trans hb


namespace Tail

open Seven.Smoothing Seven.Grid Seven.FP

lemma sound {l r N : ℕ} {b : ℝ} (hc : test l r N = true) (hl : Dn b l) (hr : Up b r) :
    Quadrature 5 lowConstant b := by
  have hs : √(↑(5:ℕ):ℝ) ≤ (↑(223610:ℕ):ℝ)/100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  simpa only [Nat.cast_ofNat,lowConstant] using check_at_sound hs
    (c := 40098) hc hl hr

lemma cover_next {l r N : ℕ} {b : ℝ} (hc : test l r N = true) (hl : Dn b l)
    (tail : Dn b r → Quadrature 5 lowConstant b) : Quadrature 5 lowConstant b := by
  rcases le_total b (val r) with h|h
  · exact sound hc hl ⟨(nn _).trans hl,h⟩
  · exact tail h

theorem full (b : ℝ) (hb : b ∈ Icc (2.13:ℝ) 5.6) : Quadrature 5 lowConstant b := by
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
  apply sound row18 h
  constructor
  · linarith [hb.1]
  · norm_num [val,Seven.FP.M]
    linarith [hb.2]

end Tail

theorem large_excluded (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (H : ℝ) (ha : Above P H) : ρ P ≤ 2.13 := by
  refine Seven.Smoothing.excludeAt (by decide : 0 < 5) (by norm_num [lowConstant])
    ?_ Tail.full hP (H := H) ?_
  · norm_num [lowConstant]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · have he := closedCDF_normalizedSumLaw_raw P 5 (by decide) H
    rw [Nat.cast_ofNat] at he ⊢
    rw [he]
    exact ha

end Zolotarev.Five
