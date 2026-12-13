module

public import Proof.TwoCapPoly

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

variable {t k y : ℝ}

def loss (t k y : ℝ) :=
  (y-1)^2*(k*y+d t k) - 2*(1-a t)*max (testPoly t k y - 1) 0

lemma Params.high (h : Params t k) (hy : 0 ≤ y) (ht : 1 ≤ testPoly t k y) :
    (1-a t*(1+y^2)/2)^2 ≤ weight y*loss t k y := by
  obtain ⟨hl,hu⟩ := h.range
  have ha : a t < 1 := by rw [a];linarith
  have he : 0 ≤ emin t k := by linarith [h.e.1]
  have hz : 0 ≤ y-1 := by
    by_contra! h'
    unfold testPoly at ht
    linarith only [ht,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he hy) h'.le,
      mul_le_mul_of_nonneg_right ha.le hy,h']
  have hh := Capped.capped h.range hz
  rw [show 1+(y-1) = y by ring] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ weight y by unfold weight;positivity))
  rw [loss,max_eq_left (sub_nonneg.mpr ht),testPoly]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h.lower hy)
      h.d_mono) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sub_nonneg.mpr ha.le))
    exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.upper hy) hz)) le_rfl

theorem Params.square (h : Params t k) (hy : 0 ≤ y) :
    (cap t k y-a t*(1+y^2)/2)^2 ≤ weight y*loss t k y := by
  unfold cap
  rcases le_total 1 (testPoly t k y) with hh|hh
  · rw [min_eq_left hh]
    exact h.high hy hh
  rw [min_eq_right hh,loss,max_eq_right (sub_nonpos.mpr hh),mul_zero,sub_zero]
  exact h.low hy

lemma Params.linear (h : Params t k) (hy : 0 ≤ y) (v : ℝ) :
    2*v*(cap t k y-a t*(1+y^2)/2)-v^2*weight y ≤ loss t k y := by
  have hw : 0 < weight y := by unfold weight; positivity
  apply le_of_mul_le_mul_left _ hw
  linarith only [h.square hy,sq_nonneg (cap t k y-a t*(1+y^2)/2 - v*weight y)]

end Zolotarev.Two
