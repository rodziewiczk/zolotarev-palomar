module

public import Proof.BoxBasic

@[expose] public section

/-! Products of signed intervals using the positive and negative parts. -/
namespace Zolotarev.Projection
open Real Seven.FP

namespace Box
def times (I J : Box) := pos (dn I.pl J.pl) (up I.ph J.ph)
def scale (I J : Box) :=
  (pos (dn I.pl J.pl) (up I.ph J.ph)).sub (pos (dn I.nl J.pl) (up I.nh J.ph))
def mul (I J : Box) :=
  (pos (dn I.pl J.pl + dn I.nl J.nl) (up I.ph J.ph + up I.nh J.nh)).sub
  (pos (dn I.pl J.nl + dn I.nl J.pl) (up I.ph J.nh + up I.nh J.ph))
def divN (I : Box) (k : ℕ) :=
  (pos (I.pl/k) (I.ph/k+1)).sub (pos (I.nl/k) (I.nh/k+1))
def square (I : Box) := pos (dn I.absL I.absL) (up I.absU I.absU)
end Box

variable {x y : ℝ} {a b k : ℕ} {I J : Box}
lemma posMinus (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

namespace Enc
theorem times (hx : Enc x I) (hy : Enc y J) (px : 0 ≤ x) (py : 0 ≤ y) :
    Enc (x*y) (I.times J) := encPos ((hx.low px).mul (hy.low py)) ((hx.high px).mul (hy.high py))

theorem parts (hx : Enc x I) :
    Dn (max x 0) I.pl ∧ Up (max x 0) I.ph ∧
    Dn (max (-x) 0) I.nl ∧ Up (max (-x) 0) I.nh := by
  refine ⟨?_,⟨le_max_right _ _,?_⟩,?_,⟨le_max_right _ _,?_⟩⟩ <;>
    simp only [Dn,Box.pl,Box.ph,Box.nl,Box.nh,valSub] <;>
    exact max_le_max (by linarith only [hx.lo,hx.hi]) le_rfl

theorem scale (hx : Enc x I) (hy : Enc y J) (py : 0 ≤ y) :
    Enc (x*y) (I.scale J) := by
  obtain ⟨l,h,n,m⟩ := hx.parts
  rw [← posMinus x,sub_mul]
  exact (encPos (l.mul (hy.low py)) (h.mul (hy.high py))).sub
    (encPos (n.mul (hy.low py)) (m.mul (hy.high py)))

theorem divN (hx : Enc x I) (hk : 0 < k) : Enc (x/k) (I.divN k) := by
  obtain ⟨l,h,n,m⟩ := hx.parts
  rw [← posMinus x,sub_div]
  exact (encPos (l.divNat hk) (h.divNat hk)).sub (encPos (n.divNat hk) (m.divNat hk))

theorem mul (hx : Enc x I) (hy : Enc y J) : Enc (x*y) (I.mul J) := by
  obtain ⟨l,h,n,m⟩ := hx.parts
  obtain ⟨L,H,N,P⟩ := hy.parts
  have he : x*y = (max x 0*max y 0+max (-x) 0*max (-y) 0) -
      (max x 0*max (-y) 0+max (-x) 0*max y 0) := by
    calc
      _ = (max x 0-max (-x) 0)*(max y 0-max (-y) 0) := by rw [posMinus,posMinus]
      _ = _ := by ring
  rw [he]
  exact (encPos ((l.mul L).add (n.mul N)) ((h.mul H).add (m.mul P))).sub
    (encPos ((l.mul N).add (n.mul L)) ((h.mul P).add (m.mul H)))

theorem magnitude (hx : Enc x I) : Dn |x| I.absL ∧ Up |x| I.absU := by
  obtain ⟨l,h,n,m⟩ := hx.parts
  have he : |x| = max x 0 + max (-x) 0 := by
    rcases le_total x 0 with t|t
    · rw [abs_of_nonpos t,max_eq_right t,max_eq_left (neg_nonneg.mpr t),zero_add]
    · rw [abs_of_nonneg t,max_eq_left t,max_eq_right (neg_nonpos.mpr t),add_zero]
  refine ⟨he.symm ▸ l.add n,⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩⟩
  · rw [neg_le]
    exact ((le_max_left _ _).trans m.2).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right _ _)) mp.le)
  · exact ((le_max_left _ _).trans h.2).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left _ _)) mp.le)

theorem square (hx : Enc x I) : Enc (x^2) I.square := by
  rw [← sq_abs]
  exact encPos hx.magnitude.1.square hx.magnitude.2.square
end Enc

end Zolotarev.Projection
