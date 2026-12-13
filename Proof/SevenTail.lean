module

public import Proof.SevenIntegral
public import Proof.SevenRows

@[expose] public section

/-!
Large moments are excluded for actual standardized laws. No
Berry--Esseen constant bound or external numerical axiom is used.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

namespace Grid
open Smoothing FP

lemma cover_next {l r N : ℕ} {b : ℝ} (hc : check l r N = true) (hl : Dn b l)
    (tail : Dn b r → Quadrature 7 lowConstant b) : Quadrature 7 lowConstant b := by
  rcases le_total b (val r) with h|h
  · exact check_sound hc hl ⟨(nn _).trans hl,h⟩
  · exact tail h

theorem full (b : ℝ) (hb : b ∈ Icc (2.13:ℝ) 6.6) : Quadrature 7 lowConstant b := by
  have h : Dn b 21300000000 := by norm_num [Dn,val,FP.M]; linarith [hb.1]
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
  apply check_sound row28 h
  constructor
  · linarith [hb.1]
  · norm_num [val,FP.M]
    linarith [hb.2]

end Grid

theorem large_excluded (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (H : ℝ) (ha : Above P H) : ρ P ≤ 2.13 :=
  Smoothing.exclude Grid.full hP ha

theorem seven_of_comparison
    (compare : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
      Above P H → ρ P ≤ 2.13 → Wide P → 0 < excess P →
        ∃ J : ℝ, RatesAt P H J ∧ ProjectionData (p P) (-(H*r P)) (surplus P H J)) :
    optimalConstant 7 = CQ 7 :=
  seven_of_projection large_excluded compare

end Zolotarev.Seven
