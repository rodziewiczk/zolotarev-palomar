module

public import Proof.OnePolynomial

@[expose] public section

/-!
For thresholds at least −3/5 a single explicit majorant suffices.
Its contact on the positive half-line is a double root at 2/3.
-/
noncomputable section
namespace Zolotarev.One
open MeasureTheory Set Real BerryEsseen Bridge Phase Match

def Q (y : ℝ) := 0.36*|y|^3 - 0.66*y^2 + 0.4*y + 0.66

lemma pos_high {y : ℝ} (hy : 0.5 ≤ y) : 0.74 ≤ Q y := by
  rw [Q,abs_of_nonneg (by linarith : 0 ≤ y)]
  linarith only [mul_nonneg (sq_nonneg (y-2/3)) (show 0 ≤ 0.36*y-0.18 by linarith)]

lemma pos_low {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.5) : 0.5+0.4*y ≤ Q y := by
  rw [Q,abs_of_nonneg hy]
  have h : 0 ≤ -0.36*y^2+0.48*y+0.24 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hu) h]

lemma global_floor (y : ℝ) : -0.26 ≤ Q y := by
  rcases le_total y 0 with h|h
  · rw [Q,abs_of_nonpos h]
    linarith only [mul_nonneg (sq_nonneg (-y-1.5)) (show 0 ≤ -0.36*y by linarith),
      sq_nonneg (-y-1.5+1/16),sq_nonneg (-y-1.5)]
  rcases le_total 0.5 y with hy|hy
  · linarith [pos_high hy]
  · linarith [pos_low h hy]

lemma gaussian_floor {x : ℝ} (hx : -0.6 ≤ x) : 0.26 ≤ gaussianCDF x := by
  have hh : gaussianCDF 0 = 1/2 := by
    have := gaussianCDF_neg 0
    rw [neg_zero] at this
    linarith
  rcases le_total x 0 with h|h
  · linarith [slope h]
  · have he : gaussianCDF 0 ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr h)
    linarith

lemma step_Q {x : ℝ} (hx : -0.6 ≤ x) (hu : x ≤ 0.4) (y : ℝ) :
    closed (x+y) ≤ Q y + gaussianCDF x := by
  unfold closed
  split
  next h =>
    rcases le_total 0.5 y with hy|hy
    · linarith [gaussian_floor hx,pos_high hy]
    rcases le_total 0 y with hp|hp
    · rcases le_total 0 x with h'|h'
      · linarith [pos_low hp hy,positive_side h' hu]
      · have hh := gaussianCDF_neg 0
        rw [neg_zero] at hh
        linarith [slope h',pos_low hp hy]
    · have h' : 0 ≤ x := by linarith
      have hh : 0.5+0.35*y ≤ Q y := by
        unfold Q
        nlinarith [show -0.4 ≤ y by linarith,show 0 ≤ |y|^3 by positivity]
      linarith [positive_side h' hu]
  next => linarith [global_floor y,gaussian_floor hx]

theorem central {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {x : ℝ} (hx : -0.6 ≤ x) :
    closedCDF P x - gaussianCDF x ≤ 0.36*ρ P := by
  rcases le_total x 0.4 with h|h
  · have he := integrate (x := x) (k := 1) (c := 0.36) (d := -0.66) (e := 0.4)
      (f := 0.66+gaussianCDF x) hP (fun y => by
        have hh := step_Q hx h y
        unfold Q at hh
        linarith only [hh])
    linarith only [he]
  have ha := positive_side (by norm_num : (0:ℝ) ≤ 0.4) le_rfl
  have hb : gaussianCDF 0.4 ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr h)
  have hc : closedCDF P x ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hd : 1 ≤ ρ P := hP.thirdAbsoluteMoment_ge_one
  linarith

end Zolotarev.One
