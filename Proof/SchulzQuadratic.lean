module

public import Proof.SchulzSupport

@[expose] public section

/-! Clearing denominators without dividing by the half-angle. The
displacement can be treated as an unrestricted real variable. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def master (r x m : ℝ) :=
  m*base r x*(d x^2+4*m*x^2*liftTerm r x) +
  reserved r x*(1+(4+2*r)*m*x^2) +
  4*m^2*x^2*d x^2*(d x*turn r x-x) -
  4*m*x*d x^2*((3+r^2)/48) - m*d x^3*centre r +
  ((9*r-1-r^2)/384)*d x^3 - 16*m*x^2*d x*((1-r^2)/768)

def Q (a b c z : ℝ) := a+b*z+c*z^2

lemma Q_pos {a b c : ℝ} (z : ℝ) (ha : 0 < a) (hh : b^2 < 4*a*c) :
    0 < Q a b c z := by
  have hc : 0 < c := pos_of_mul_pos_right
    ((sq_nonneg b).trans_lt hh) (by positivity)
  apply pos_of_mul_pos_right _ hc.le
  unfold Q
  linarith only [sq_nonneg (2*c*z+b),hh]

def row0 (x z : ℝ) :=
  Q 132 (-360) 288 z*(1-x)^8 +
  Q 948 (-2556) 1800 z*x^1*(1-x)^7 +
  Q 2964 (-7170) 4512 z*x^2*(1-x)^6 +
  Q 5256 (-10050) 5952 z*x^3*(1-x)^5 +
  Q 5712 (-7278) 4896 z*x^4*(1-x)^4 +
  Q 3780 (-2406) 3144 z*x^5*(1-x)^3 +
  Q 1392 (-120) 1632 z*x^6*(1-x)^2 +
  Q 216 (84) 432 z*x^7*(1-x)^1

lemma row0_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (z : ℝ) : 0 < row0 x z := by
  have hh := sub_pos.mpr hx.2
  have he := hx.1
  have q0 : 0 < Q 132 (-360) 288 z := Q_pos z (by norm_num) (by norm_num)
  have q1 : 0 < Q 948 (-2556) 1800 z := Q_pos z (by norm_num) (by norm_num)
  have q2 : 0 < Q 2964 (-7170) 4512 z := Q_pos z (by norm_num) (by norm_num)
  have q3 : 0 < Q 5256 (-10050) 5952 z := Q_pos z (by norm_num) (by norm_num)
  have q4 : 0 < Q 5712 (-7278) 4896 z := Q_pos z (by norm_num) (by norm_num)
  have q5 : 0 < Q 3780 (-2406) 3144 z := Q_pos z (by norm_num) (by norm_num)
  have q6 : 0 < Q 1392 (-120) 1632 z := Q_pos z (by norm_num) (by norm_num)
  have q7 : 0 < Q 216 (84) 432 z := Q_pos z (by norm_num) (by norm_num)
  unfold row0
  positivity

def row1 (x z : ℝ) :=
  Q 552 (-1512) 1152 z*(1-x)^8 +
  Q 3876 (-10824) 7656 z*x^1*(1-x)^7 +
  Q 11496 (-30585) 20832 z*x^2*(1-x)^6 +
  Q 18552 (-42963) 30712 z*x^3*(1-x)^5 +
  Q 17520 (-30765) 28560 z*x^4*(1-x)^4 +
  Q 9732 (-9807) 19360 z*x^5*(1-x)^3 +
  Q 3024 (-534) 9632 z*x^6*(1-x)^2 +
  Q 432 (198) 2448 z*x^7*(1-x)^1

lemma row1_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (z : ℝ) : 0 < row1 x z := by
  have hh := sub_pos.mpr hx.2
  have he := hx.1
  have q0 : 0 < Q 552 (-1512) 1152 z := Q_pos z (by norm_num) (by norm_num)
  have q1 : 0 < Q 3876 (-10824) 7656 z := Q_pos z (by norm_num) (by norm_num)
  have q2 : 0 < Q 11496 (-30585) 20832 z := Q_pos z (by norm_num) (by norm_num)
  have q3 : 0 < Q 18552 (-42963) 30712 z := Q_pos z (by norm_num) (by norm_num)
  have q4 : 0 < Q 17520 (-30765) 28560 z := Q_pos z (by norm_num) (by norm_num)
  have q5 : 0 < Q 9732 (-9807) 19360 z := Q_pos z (by norm_num) (by norm_num)
  have q6 : 0 < Q 3024 (-534) 9632 z := Q_pos z (by norm_num) (by norm_num)
  have q7 : 0 < Q 432 (198) 2448 z := Q_pos z (by norm_num) (by norm_num)
  unfold row1
  positivity

def row2 (x z : ℝ) :=
  Q 744 (-1992) 1440 z*(1-x)^8 +
  Q 5100 (-14316) 10184 z*x^1*(1-x)^7 +
  Q 14520 (-40674) 30128 z*x^2*(1-x)^6 +
  Q 21840 (-57462) 48880 z*x^3*(1-x)^5 +
  Q 18288 (-41340) 48288 z*x^4*(1-x)^4 +
  Q 8316 (-13320) 30840 z*x^5*(1-x)^3 +
  Q 1920 (-978) 12928 z*x^6*(1-x)^2 +
  Q 216 (114) 2880 z*x^7*(1-x)^1

lemma row2_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (z : ℝ) : 0 < row2 x z := by
  have hh := sub_pos.mpr hx.2
  have he := hx.1
  have q0 : 0 < Q 744 (-1992) 1440 z := Q_pos z (by norm_num) (by norm_num)
  have q1 : 0 < Q 5100 (-14316) 10184 z := Q_pos z (by norm_num) (by norm_num)
  have q2 : 0 < Q 14520 (-40674) 30128 z := Q_pos z (by norm_num) (by norm_num)
  have q3 : 0 < Q 21840 (-57462) 48880 z := Q_pos z (by norm_num) (by norm_num)
  have q4 : 0 < Q 18288 (-41340) 48288 z := Q_pos z (by norm_num) (by norm_num)
  have q5 : 0 < Q 8316 (-13320) 30840 z := Q_pos z (by norm_num) (by norm_num)
  have q6 : 0 < Q 1920 (-978) 12928 z := Q_pos z (by norm_num) (by norm_num)
  have q7 : 0 < Q 216 (114) 2880 z := Q_pos z (by norm_num) (by norm_num)
  unfold row2
  positivity

def row3 (x z : ℝ) :=
  Q 324 (-840) 576 z*(1-x)^8 +
  Q 2172 (-6036) 4328 z*x^1*(1-x)^7 +
  Q 5988 (-17199) 14000 z*x^2*(1-x)^6 +
  Q 8544 (-24429) 24408 z*x^3*(1-x)^5 +
  Q 6480 (-17733) 23472 z*x^4*(1-x)^4 +
  Q 2364 (-5859) 11360 z*x^5*(1-x)^3 +
  Q 288 (-552) 2048 z*x^6*(1-x)^2

lemma row3_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (z : ℝ) : 0 < row3 x z := by
  have hh := sub_pos.mpr hx.2
  have he := hx.1
  have q0 : 0 < Q 324 (-840) 576 z := Q_pos z (by norm_num) (by norm_num)
  have q1 : 0 < Q 2172 (-6036) 4328 z := Q_pos z (by norm_num) (by norm_num)
  have q2 : 0 < Q 5988 (-17199) 14000 z := Q_pos z (by norm_num) (by norm_num)
  have q3 : 0 < Q 8544 (-24429) 24408 z := Q_pos z (by norm_num) (by norm_num)
  have q4 : 0 < Q 6480 (-17733) 23472 z := Q_pos z (by norm_num) (by norm_num)
  have q5 : 0 < Q 2364 (-5859) 11360 z := Q_pos z (by norm_num) (by norm_num)
  have q6 : 0 < Q 288 (-552) 2048 z := Q_pos z (by norm_num) (by norm_num)
  unfold row3
  positivity

end Zolotarev.Schulz
