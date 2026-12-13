module

public import Proof.BoxErrors
public import Proof.BoxCone

@[expose] public section

/-! Separating the Gaussian leading term avoids division by a quantity
that vanishes in the large-sample limit. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {F : Frame}

noncomputable def leading (d X : ℝ) := 3/8+d*X/3

def Frame.correction (F : Frame) (J A Z : Box) : Roof :=
  let c := coneRoof (F.bas J A) (F.re Z) (F.im A Z) Z
  let t := (((F.D.square.times F.r).divN 2).sub F.G).scale F.s
  c.add t.roof

lemma Point.Valid.base (hp : Point.Valid P v d X y) (hd : 0 ≤ d)
    (hx : 0 ≤ X) (hy : y ≤ 2) : 0.04 ≤ baseline P.s d X := by
  have hs : P.s ≤ 1/3 := by
    linarith only [mul_le_mul_of_nonneg_right pi_gt_three.le hp.range.1.le,hp.coord,hy]
  unfold baseline
  linarith only [hs,mul_nonneg hd hx]

lemma Point.Valid.reflect (hp : Point.Valid P v d X y) :
    P.s*√(1+y^2*P.D^2)*P.r ≤ P.s+y^2*((P.D^2*P.r/2-P.G)*P.s) := by
  have hs : 0 ≤ P.s := hp.range.1.le
  have hr := hp.signs.2.2
  have ht : √(1+y^2*P.D^2) ≤ 1+y^2*P.D^2/2 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [sq_nonneg (y^2*P.D^2)]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hs) hr.le
  linarith only [he,congrArg (fun z => z*P.s) hp.radial]

theorem Frame.Holds.correction (h : F.Holds P) (hp : Point.Valid P v d X y)
    (hd : Enc d J) (ha : Enc X A) (hz : Enc (y^2) B)
    (hp' : 0 ≤ d) (hx : 0 ≤ X) (hy : y ≤ 2) :
    P.val d X (y^2) ≤ leading d X+y^2*(F.correction J A B).value := by
  have hc := cone_bound (h.bas hd ha hx) (hp.base hp' hx hy) (h.re hp hz)
    (h.im hp ha hz) hz (sq_nonneg _)
  have he := ((((h.D.square.times h.r (sq_nonneg _) hp.signs.2.2.le).divN
    (show 0 < 2 by decide)).sub h.G).scale h.s hp.range.1.le).roof
  rw [Nat.cast_ofNat] at he
  unfold Below at he
  unfold Point.val profileNorm leading Frame.correction
  dsimp only
  rw [show ∀ R S : Roof, (R.add S).value = R.value+S.value by
    intro R S; simp only [Roof.value,Roof.add,val_add];ring]
  unfold baseline at hc ⊢
  linarith only [hc,hp.reflect,mul_le_mul_of_nonneg_left he (sq_nonneg y)]

end Zolotarev.Projection
