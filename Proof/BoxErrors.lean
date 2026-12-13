module

public import Proof.BoxPoint

@[expose] public section

/-! Enclosures for the two coordinates left after subtraction. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {F : Frame}

def Frame.bas (F : Frame) (J A : Box) :=
  ((Box.one.sub F.s).add ((J.scale A).divN 3)).sub (.atN 6250000000)

def Frame.re (F : Frame) (Z : Box) :=
  let U := Box.one.sub F.s
  let t := Z.times F.h.square
  let si := (Box.one.sub (t.times F.l)).trim
  let a := (U.times F.j).times F.h.square
  let b := (F.h.scale (U.times F.D)).mul si
  let c := F.h.scale ((F.l.mulN 2).times F.h.square)
  ((F.k.mulN 2).sub (F.G.mul (U.add (F.h.mulN 2)))).sub (((a.add b).add c).scale F.r)

def Frame.im (F : Frame) (A Z : Box) :=
  let U := Box.one.sub F.s
  let t := Z.times F.h.square
  let co := (Box.one.sub (t.times F.j)).trim
  let si := (Box.one.sub (t.times F.l)).trim
  let a := (F.j.mulN 2).times F.h.square
  let b := co.scale (U.times F.D)
  let c := (F.h.scale U).mul si
  ((((Box.one.mulN 2).add A).divN 24).sub (F.G.mulN 2)).sub (((a.add b).add c).scale F.r)

lemma Point.Valid.signs (hp : Point.Valid P v d X y) :
    0 ≤ 1-P.s ∧ 0 ≤ P.D ∧ 0 < P.r := by
  obtain ⟨a,_,he⟩ := hp.size
  exact ⟨by linarith only [hp.range.2],by linarith only [hp.gap.1,sq_nonneg y],he ▸ exp_pos _⟩

lemma Frame.Holds.bas (h : F.Holds P) (hd : Enc d J) (ha : Enc X A) (hx : 0 ≤ X) :
    Enc (baseline P.s d X) (F.bas J A) := by
  have he : Enc (5/8) (.atN 6250000000) := by
    convert encAt 6250000000 using 1
    norm_num [val,M]
  have hh := ((encOne.sub h.s).add ((hd.scale ha hx).divN (show 0 < 3 by decide))).sub he
  rw [Nat.cast_ofNat] at hh
  exact hh

lemma Frame.Holds.re (h : F.Holds P) (hp : Point.Valid P v d X y) (hz : Enc (y^2) B) :
    Enc (realErr P.s (y^2) P.D P.G P.r P.h P.k P.j P.l) (F.re B) := by
  have u := encOne.sub h.s
  obtain ⟨hu,hd,hr⟩ := hp.signs
  have ht := hz.times h.h.square (sq_nonneg _) (sq_nonneg _)
  have he := hp.taylor.sl.1
  have si := (encOne.sub (ht.times h.l (by positivity) he)).trim hp.taylor.sine
  have a := (u.times h.j hu hp.taylor.cj.1).times h.h.square (mul_nonneg hu hp.taylor.cj.1) (sq_nonneg _)
  have b := (h.h.scale (u.times h.D hu hd) (mul_nonneg hu hd)).mul si
  have c := h.h.scale ((h.l.mulN 2).times h.h.square (by positivity) (sq_nonneg _)) (by positivity)
  have hh := ((h.k.mulN 2).sub (h.G.mul (u.add (h.h.mulN 2)))).sub (((a.add b).add c).scale h.r hr.le)
  norm_num only [Nat.cast_ofNat] at hh
  unfold realErr
  convert hh using 1
  · ring
  · rfl

lemma Frame.Holds.im (h : F.Holds P) (hp : Point.Valid P v d X y) (ha : Enc X A)
    (hz : Enc (y^2) B) :
    Enc (imagErr P.s X (y^2) P.D P.G P.r P.h P.j P.l) (F.im A B) := by
  have u := encOne.sub h.s
  obtain ⟨hu,hd,hr⟩ := hp.signs
  have ht := hz.times h.h.square (sq_nonneg _) (sq_nonneg _)
  have he := hp.taylor.cj.1
  have co := (encOne.sub (ht.times h.j (by positivity) he)).trim hp.taylor.cosine
  have si := (encOne.sub (ht.times h.l (by positivity) hp.taylor.sl.1)).trim hp.taylor.sine
  have a := (h.j.mulN 2).times h.h.square (by positivity) (sq_nonneg _)
  have b := co.scale (u.times h.D hu hd) (mul_nonneg hu hd)
  have c := (h.h.scale u hu).mul si
  have hh := ((((encOne.mulN 2).add ha).divN (show 0 < 24 by decide)).sub (h.G.mulN 2)).sub
    (((a.add b).add c).scale h.r hr.le)
  norm_num only [Nat.cast_ofNat] at hh
  unfold imagErr
  convert hh using 1
  · ring
  · rfl

end Zolotarev.Projection
