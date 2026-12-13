module

public import Proof.BoxErrors
public import Proof.BoxRoof

@[expose] public section

/-! A direct bound also works to the right of symmetry, where the
real part can change sign. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {F : Frame}

def Frame.direct (F : Frame) (J A Z : Box) : Roof :=
  let a := ((F.bas J A).add ((F.re Z).scale Z)).absU
  let b := (F.im A Z).absU
  let c := root (up a a + up Z.ph (up b b))
  let t := up (up F.s.ph (root (M + up Z.ph (up F.D.absU F.D.absU)))) F.r.ph
  ⟨c+t,0⟩

theorem Frame.Holds.direct (h : F.Holds P) (hp : Point.Valid P v d X y)
    (hd : Enc d J) (ha : Enc X A) (hz : Enc (y^2) B) (hx : 0 ≤ X) :
    Below (P.val d X (y^2)) (F.direct J A B) := by
  have he := ((h.bas hd ha hx).add ((h.re hp hz).scale hz (sq_nonneg _))).magnitude.2.square
  have hi := (h.im hp ha hz).magnitude.2.square
  rw [sq_abs,mul_comm _ (y^2)] at he
  rw [sq_abs] at hi
  have hy := hz.high (sq_nonneg _)
  have hc := (he.add (hy.mul hi)).sqrt
  have hg := h.D.magnitude.2.square
  rw [sq_abs] at hg
  have ht := ((h.s.high hp.range.1.le).mul (one_up.add (hy.mul hg)).sqrt).mul
    (h.r.high hp.signs.2.2.le)
  unfold Below Roof.value
  rw [show (F.direct J A B).q = 0 by rfl,val0,sub_zero]
  exact (hc.add ht).2

end Zolotarev.Projection
