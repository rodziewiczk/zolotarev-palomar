module

public import Proof.TileTail

@[expose] public section

/-! Upper rounding for the scalar test after integration. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}

def Roof.mini (R S : Roof) : Roof := ⟨min (R.p+S.q) (S.p+R.q),R.q+S.q⟩
def Roof.mulN (R : Roof) (m : ℕ) : Roof := ⟨m*R.p,m*R.q⟩

lemma Below.mini (h : Below x R) (g : Below y S) : Below (min x y) (R.mini S) := by
  simp only [Below,Roof.value,Roof.mini,valMin,val_add] at *
  rw [le_sub_iff_add_le,le_min_iff]
  constructor <;> linarith only [h,g,min_le_left x y,min_le_right x y]

lemma Below.maxi (h : Below x R) (g : Below y S) : Below (max x y) (R.maxi S) :=
  max_le (h.left _) (g.right _)

lemma Below.mulN (h : Below x R) (m : ℕ) : Below (m*x) (R.mulN m) := by
  simp only [Below,Roof.value,Roof.mulN,val,Nat.cast_mul,mul_div_assoc,← mul_sub] at *
  exact mul_le_mul_of_nonneg_left h (by positivity)

def adjustU (m : ℕ) (I : Box) : Roof :=
  let Z := (I.sub peakBox).square
  let T := ((Box.atN 20500000000).mulN m).times Z
  let H := ((Box.atN 23810000).add ((Box.atN 5450000000).times Z)).mulN m
  ((Box.atN 1400000000).sub T).roof.mini (T.neg.roof.maxi ((Box.atN 743000000).sub H).roof)

lemma adjust_bound (m : ℕ) (h : Enc p I) : Below (adjustMax m (p-peak)) (adjustU m I) := by
  have z := (h.sub encPeak).square
  have ha : Enc 2.05 (.atN 20500000000) := by
    convert encAt 20500000000 using 1;norm_num [val,M]
  have hb : Enc 0.002381 (.atN 23810000) := by
    convert encAt 23810000 using 1;norm_num [val,M]
  have hc : Enc 0.545 (.atN 5450000000) := by
    convert encAt 5450000000 using 1;norm_num [val,M]
  have hd : Enc 0.14 (.atN 1400000000) := by
    convert encAt 1400000000 using 1;norm_num [val,M]
  have he : Enc 0.0743 (.atN 743000000) := by
    convert encAt 743000000 using 1;norm_num [val,M]
  have ht := (ha.mulN m).times z (by positivity) (sq_nonneg _)
  have hh := (hb.add (hc.times z (by norm_num) (sq_nonneg _))).mulN m
  rw [mul_comm (m:ℝ)] at ht
  rw [adjustMax,neg_mul,neg_mul]
  exact (hd.sub ht).roof.mini (ht.neg.roof.maxi (he.sub hh).roof)

def scoreU (mode : Bool) (m : ℕ) (I V : Box) (R : Roof) : Roof :=
  let t : Roof := ⟨tailU m V.pl,0⟩
  let c := chargeBox V
  if mode then R.add ((t.add ((c.roof.add (adjustU m I)).prod scaleBox)).prod V)
  else
    let B := (((optBox.mul (Box.one.sub (V.mulN 2))).sub (.atN 3125000000)).scale scaleBox).neg
    (((R.add B.roof).mulN m).add t).add ((c.add (.atN 1400000000)).scale scaleBox).roof

lemma score_bound (mode : Bool) (m : ℕ) (h : Enc p I) (hv : Enc v V) (hp : 0 ≤ v)
    (hl : Below L R) :
    Below (score mode m p v (tailMax m (val V.pl)) L) (scoreU mode m I V R) := by
  have ht := Below.upper (tail_bound m V.pl)
  have hc := encCharge hv
  cases mode
  · have hd : Enc 0.14 (.atN 1400000000) := by
      convert encAt 1400000000 using 1;norm_num [val,M]
    have hb : Enc (5/16) (.atN 3125000000) := by
      convert encAt 3125000000 using 1;norm_num [val,M]
    have hh := (((encOpt.mul (encOne.sub (hv.mulN 2))).sub hb).scale encScale normalScale_pos.le).neg
    have hu := (hc.add hd).scale encScale normalScale_pos.le
    rw [Nat.cast_ofNat,mul_comm _ normalScale] at hh
    rw [mul_comm _ normalScale] at hu
    simp only [score,Bool.false_eq_true,ite_false,sub_eq_add_neg L]
    exact (((hl.add hh.roof).mulN m).add ht).add hu.roof
  · exact hl.add ((ht.add ((hc.roof.add (adjust_bound m h)).prod encScale normalScale_pos.le)).prod hv hp)

end Zolotarev.Projection
