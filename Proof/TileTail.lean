module

public import Proof.TileBox

@[expose] public section

/-! The two elementary terms at the initial variance and index. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}

def tailU (m a : ℕ) :=
  let r := pwr (root (M-dn 28000000000 a)) m
  let b := 2100000000 + (up 6400000000 (40000000000 + 4*(m*a))/24+1)
  up 11500000000 (up (m*root (m*M)) r) + m*up b (decay (2*(m*a)))

lemma Below.upper (h : Up x a) : Below x ⟨a,0⟩ := by
  simpa only [Below,Roof.value,val0,sub_zero] using h.2

lemma tail_bound (m a : ℕ) : Up (tailMax m (val a)) (tailU m a) := by
  have ha : Up (val a) a := ⟨nn _,le_rfl⟩
  have hl : Dn (val a) a := le_rfl
  have ht := ((show Dn 2.8 28000000000 by norm_num [Dn,val,M]).mul hl).sqrtSub.pow m
  have hr : Up (m:ℝ) (m*M) := ⟨by positivity,by rw [val_nat]⟩
  have hh := (show Up 1.15 11500000000 by norm_num [Up,val,M]).mul
    ((hr.sqrt.mulNat m).mul ht)
  have he := (((hl.mulNat m).mulNat 2).decay)
  have hv := (show Up 4 40000000000 by norm_num [Up,val,M]).add ((ha.mulNat m).mulNat 4)
  have hw := ((show Up 0.64 6400000000 by norm_num [Up,val,M]).mul hv).divNat (show 0<24 by decide)
  have hb := (show Up 0.21 2100000000 by norm_num [Up,val,M]).add hw
  have hc := hh.add ((hb.mul he).mulNat m)
  rw [Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat,
    ← mul_assoc (4:ℝ),← neg_mul,← mul_assoc (-2:ℝ)] at hc
  exact hc

def scaleBox := Box.pos 25066000000 25066300000
def optBox := Box.pos 10270400000 10270500000
def peakBox := Box.pos 4188600000 4188700000
def chargeBox (V : Box) := ((Box.atN 423000000).times scaleBox).mul (Box.one.sub (V.mulN 2))

lemma encScale : Enc normalScale scaleBox := by
  have hh : 2.5066 ≤ normalScale := by
    unfold normalScale
    exact le_sqrt_of_sq_le (by linarith only [pi_gt_d6])
  constructor <;> norm_num [scaleBox,Box.pos,val,M] <;> linarith only [hh,normalScale_window.2]

lemma encOpt : Enc optimum optBox := by
  have hh : optimum = (7-2*peak)/6 := by unfold optimum peak;ring
  constructor <;> norm_num [optBox,Box.pos,val,M] <;> linarith only [hh,peak_close.1,peak_close.2]

lemma encPeak : Enc peak peakBox := by
  constructor <;> norm_num [peakBox,Box.pos,val,M] <;> linarith only [peak_close.1,peak_close.2]

lemma encCharge (hv : Enc v V) : Enc (charge v) (chargeBox V) := by
  have hc : Enc 0.0423 (.atN 423000000) := by
    convert encAt 423000000 using 1;norm_num [val,M]
  have he := (hc.times encScale (by norm_num) normalScale_pos.le).mul (encOne.sub (hv.mulN 2))
  rw [Nat.cast_ofNat] at he
  exact he

end Zolotarev.Projection
