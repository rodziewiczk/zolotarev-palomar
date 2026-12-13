module

public import Proof.BoxDouble
public import Proof.PolarSize

@[expose] public section

/-! Horner evaluation in 1−4v reduces the width near symmetry. -/
namespace Zolotarev.Projection
open Real Seven.FP
variable {v : ℝ} {I : Box}

def Box.c4 (I : Box) :=
  ((Box.one.mulN 1).sub ((Box.one.mulN 3).scale I)).divN 48

lemma Enc.c4 (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v) : Enc (c4 v) I.c4 := by
  have he := ((encOne.mulN 1).sub ((encOne.mulN 3).scale h hp)).divN (show 0 < 48 by decide)
  norm_num only [Nat.cast_ofNat] at he
  unfold Zolotarev.Projection.c4
  convert he using 1
  · ring
  · rfl

def Box.c6 (I : Box) :=
  ((Box.one.mulN 2).sub (((Box.one.mulN 15).sub ((Box.one.mulN 15).scale I)).scale I)).divN 1440

lemma Enc.c6 (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v) : Enc (c6 v) I.c6 := by
  have he := ((encOne.mulN 2).sub (((encOne.mulN 15).sub ((encOne.mulN 15).scale h hp)).scale h hp)).divN (show 0 < 1440 by decide)
  norm_num only [Nat.cast_ofNat] at he
  unfold Zolotarev.Projection.c6
  convert he using 1
  · ring
  · rfl

def Box.c8 (I : Box) :=
  ((Box.one.mulN 17).sub (((Box.one.mulN 231).sub (((Box.one.mulN 525).sub ((Box.one.mulN 315).scale I)).scale I)).scale I)).divN 161280

lemma Enc.c8 (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v) : Enc (c8 v) I.c8 := by
  have he := ((encOne.mulN 17).sub (((encOne.mulN 231).sub (((encOne.mulN 525).sub ((encOne.mulN 315).scale h hp)).scale h hp)).scale h hp)).divN (show 0 < 161280 by decide)
  norm_num only [Nat.cast_ofNat] at he
  unfold Zolotarev.Projection.c8
  convert he using 1
  · ring
  · rfl

def Box.d5 (I : Box) :=
  ((Box.one.mulN 2).sub ((Box.one.mulN 3).scale I)).divN 120

lemma Enc.d5 (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v) : Enc (d5 v) I.d5 := by
  have he := ((encOne.mulN 2).sub ((encOne.mulN 3).scale h hp)).divN (show 0 < 120 by decide)
  norm_num only [Nat.cast_ofNat] at he
  unfold Zolotarev.Projection.d5
  convert he using 1
  · ring
  · rfl

def Box.d7 (I : Box) :=
  ((Box.one.mulN 17).sub (((Box.one.mulN 60).sub ((Box.one.mulN 45).scale I)).scale I)).divN 10080

lemma Enc.d7 (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v) : Enc (d7 v) I.d7 := by
  have he := ((encOne.mulN 17).sub (((encOne.mulN 60).sub ((encOne.mulN 45).scale h hp)).scale h hp)).divN (show 0 < 10080 by decide)
  norm_num only [Nat.cast_ofNat] at he
  unfold Zolotarev.Projection.d7
  convert he using 1
  · ring
  · rfl

end Zolotarev.Projection
