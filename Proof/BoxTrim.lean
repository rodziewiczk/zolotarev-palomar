module

public import Proof.BoxProduct

@[expose] public section

/-! Intersections with a priori ranges for trigonometric remainders. -/
namespace Zolotarev.Projection
open Real Seven.FP
variable {x y : ℝ} {a b k : ℕ} {I J : Box}
def Box.trim (I : Box) : Box := ⟨I.l+M-I.b,min (M+M) (I.h+M-I.b),M⟩
def Box.between (I J : Box) (a : ℕ) := Box.pos I.pl (min a J.ph)
def Box.upto (I : Box) (k : ℕ) := Box.pos I.pl (min k I.ph)

lemma valMin (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le
  · rw [min_eq_right h,min_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le

lemma Enc.trim (h : Enc x I) (hx : |x| ≤ 1) : Enc x I.trim := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  constructor <;> simp only [Box.trim,valMin,valSub,val_add,valM]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith only [h.lo]) (by linarith only [hl])
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith only [hh]) (le_max_of_le_left (by linarith only [h.hi]))

lemma Enc.between {z : ℝ} (h : Enc x I) (g : Enc y J) (hl : x ≤ z) (hu : z ≤ y)
    (hz : Up z a) : Enc z (I.between J a) := by
  apply encPos
  · rw [Dn,Box.pl,valSub]
    exact max_le (h.lo.trans hl) hz.1
  · rw [Up,valMin,Box.ph,valSub]
    exact ⟨hz.1,le_min hz.2 (le_max_of_le_left (hu.trans g.hi))⟩

lemma Enc.upto (h : Enc x I) (hz : Up x k) : Enc x (I.upto k) :=
  h.between h le_rfl le_rfl hz

end Zolotarev.Projection
