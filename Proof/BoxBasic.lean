module

public import Proof.SevenArithmetic

@[expose] public section

/-! Signed fixed point intervals. One shared translation represents both
endpoints by natural numbers. -/
namespace Zolotarev.Projection
open Real Seven.FP
structure Box where
  l : ℕ
  h : ℕ
  b : ℕ

namespace Box

def pos (a b : ℕ) : Box := ⟨a,b,0⟩
def atN (a : ℕ) := pos a a
def one := atN M
def neg (I : Box) : Box := ⟨I.b+I.l,I.b+I.h,I.l+I.h⟩
def add (I J : Box) : Box := ⟨I.l+J.l,I.h+J.h,I.b+J.b⟩
def sub (I J : Box) : Box := I.add J.neg
def mulN (I : Box) (a : ℕ) : Box := ⟨a*I.l,a*I.h,a*I.b⟩
def pl (I : Box) := I.l-I.b
def ph (I : Box) := I.h-I.b
def nl (I : Box) := I.b-I.h
def nh (I : Box) := I.b-I.l
def absU (I : Box) := max I.ph I.nh
def absL (I : Box) := I.pl+I.nl
def positive (I : Box) := pos I.pl I.ph
def negative (I : Box) := pos I.nl I.nh

end Box

structure Enc (x : ℝ) (I : Box) : Prop where
  lo : val I.l - val I.b ≤ x
  hi : x ≤ val I.h - val I.b

variable {x y : ℝ} {a b k : ℕ} {I J : Box}
lemma val0 : val 0 = 0 := by simp [val]
lemma valM : val M = 1 := le_antisymm one_dn one_up.2
lemma valSub (a b : ℕ) : val (a-b) = max (val a-val b) 0 := by
  have hm := mp
  rcases le_total b a with h|h
  · rw [val, Nat.cast_sub h, sub_div]
    exact (max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right
      (by exact_mod_cast h) hm.le))).symm
  · rw [Nat.sub_eq_zero_of_le h,val0,max_eq_right]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hm.le)

lemma encPos (hl : Dn x a) (hh : Up x b) : Enc x (.pos a b) := by
  constructor <;> simp only [Box.pos,val0,sub_zero]
  · exact hl
  · exact hh.2

lemma encAt (a : ℕ) : Enc (val a) (.atN a) :=
  encPos (le_refl _) ⟨nn _,le_rfl⟩
lemma encOne : Enc 1 .one := encPos one_dn one_up

namespace Enc

theorem neg (hx : Enc x I) : Enc (-x) I.neg := by
  constructor <;> simp only [Box.neg,val_add] <;> linarith only [hx.lo,hx.hi]

theorem add (hx : Enc x I) (hy : Enc y J) : Enc (x+y) (I.add J) := by
  constructor <;> simp only [Box.add,val_add] <;> linarith only [hx.lo,hx.hi,hy.lo,hy.hi]

theorem sub (hx : Enc x I) (hy : Enc y J) : Enc (x-y) (I.sub J) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mulN (hx : Enc x I) (k : ℕ) : Enc (k*x) (I.mulN k) := by
  constructor <;> simp only [Box.mulN,val,Nat.cast_mul,mul_div_assoc,← mul_sub]
  · exact mul_le_mul_of_nonneg_left hx.lo (by positivity)
  · exact mul_le_mul_of_nonneg_left hx.hi (by positivity)

theorem low (hx : Enc x I) (h : 0 ≤ x) : Dn x I.pl := by
  rw [Dn,Box.pl,valSub]
  exact max_le hx.lo h

theorem high (hx : Enc x I) (h : 0 ≤ x) : Up x I.ph := by
  refine ⟨h,?_⟩
  rw [Box.ph,valSub]
  exact hx.hi.trans (le_max_left _ _)

theorem positive (hx : Enc x I) : Enc (max x 0) I.positive := by
  apply encPos
  · rw [Dn,Box.pl,valSub]
    exact max_le_max hx.lo le_rfl
  · refine ⟨le_max_right _ _,?_⟩
    rw [Box.ph,valSub]
    exact max_le_max hx.hi le_rfl

theorem negative (hx : Enc x I) : Enc (max (-x) 0) I.negative := by
  apply encPos
  · rw [Dn,Box.nl,valSub]
    exact max_le_max (by linarith only [hx.hi]) le_rfl
  · refine ⟨le_max_right _ _,?_⟩
    rw [Box.nh,valSub]
    exact max_le_max (by linarith only [hx.lo]) le_rfl
end Enc

end Zolotarev.Projection
