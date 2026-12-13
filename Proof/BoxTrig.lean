module

public import Proof.BoxTrim
public import Proof.PolarPoint

@[expose] public section

/-! Sine and cosine coefficients, kernel gap and angular coordinate. -/
namespace Zolotarev.Projection
open Real Seven.FP
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}

def Box.j (I : Box) :=
  let b := (one.divN 2).sub (I.divN 24)
  b.between (b.add (I.square.divN 720)) 5000000000

def Box.lc (I : Box) :=
  let b := (one.divN 6).sub (I.divN 120)
  b.between (b.add (I.square.divN 5040)) 1666666667

def Box.gap (I : Box) :=
  let b := (one.divN 6).add (I.divN 360)
  b.between (b.add ((atN 940000).times I.square)) M

def Box.coord (I : Box) := I.times (pos 1591549000 1591550000)

lemma Enc.j {j l : ℝ} (h : Enc z I) (ht : Trig z j l) : Enc j I.j := by
  have hb := (encOne.divN (show 0 < 2 by decide)).sub (h.divN (show 0 < 24 by decide))
  have hc := hb.add (h.square.divN (show 0 < 720 by decide))
  norm_num only [Nat.cast_ofNat] at hb hc
  exact hb.between hc ht.clo ht.chi ⟨ht.cj.1,by norm_num [val,M];linarith [ht.cj.2]⟩

lemma Enc.lc {j l : ℝ} (h : Enc z I) (ht : Trig z j l) : Enc l I.lc := by
  have hb := (encOne.divN (show 0 < 6 by decide)).sub (h.divN (show 0 < 120 by decide))
  have hc := hb.add (h.square.divN (show 0 < 5040 by decide))
  norm_num only [Nat.cast_ofNat] at hb hc
  exact hb.between hc ht.slo ht.shi ⟨ht.sl.1,by norm_num [val,M];linarith [ht.sl.2]⟩

lemma Enc.gap (h : Enc (y^2) I) (hp : Point.Valid P v d X y) (hy : y^2 ≤ 4) :
    Enc P.D I.gap := by
  have hb := (encOne.divN (show 0 < 6 by decide)).add (h.divN (show 0 < 360 by decide))
  have hh : Enc 0.000094 (.atN 940000) := by
    convert encAt 940000 using 1
    norm_num [val,M]
  have hc := hb.add (hh.times h.square (by norm_num) (sq_nonneg _))
  norm_num only [Nat.cast_ofNat] at hb hc
  have hu := hp.gap.2
  rw [show (y^2)^2 = y^4 by ring] at hc
  refine hb.between hc hp.gap.1 (by linarith only [hu]) ⟨?_,?_⟩
  · linarith only [hp.gap.1,sq_nonneg y]
  · rw [valM]
    linarith only [hu,hy,mul_self_le_mul_self (sq_nonneg y) hy]

lemma Enc.coord (h : Enc y I) (hp : Point.Valid P v d X y) (hy : 0 ≤ y) :
    Enc P.s I.coord := by
  have ht : Enc (1/(2*π)) (.pos 1591549000 1591550000) := by
    apply encPos
    · rw [Dn,le_div_iff₀ (by positivity)]
      norm_num [val,M]
      linarith only [Real.pi_lt_d6]
    · refine ⟨by positivity,?_⟩
      rw [div_le_iff₀ (by positivity)]
      norm_num [val,M]
      linarith only [Real.pi_gt_d6]
  have he : P.s = y*(1/(2*π)) := by rw [← hp.coord];field_simp
  rw [he]
  exact h.times ht hy (by positivity)

end Zolotarev.Projection
