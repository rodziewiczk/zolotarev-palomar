module

public import Proof.TwoParameters

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

variable {t k y : ℝ}

lemma Params.k_lower (h : Params t k) : 1/4 ≤ k := by
  apply le_trans _ h.lower
  unfold kmin
  nlinarith

lemma Params.d_mono (h : Params t k) : d t (kmin t) ≤ d t k := by
  have hc : 0 ≤ cterm t := by
    obtain ⟨hl,hu⟩ := h.range
    unfold cterm
    linarith only [pow_le_pow_left₀ hl hu 2,pow_le_pow_left₀ hl hu 3,pow_nonneg hl 4]
  unfold d
  linarith only [mul_le_mul_of_nonneg_right h.lower hc]

lemma Params.d_lower (h : Params t k) : 3*(a t)^2/8 ≤ d t k := by
  refine le_trans ?_ h.d_mono
  obtain ⟨hl,hu⟩ := h.range
  unfold d kmin cterm a
  linarith only [hu,pow_nonneg hl 6,
    mul_le_mul_of_nonneg_right hu hl,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 4)]

lemma Params.low (h : Params t k) (hy : 0 ≤ y) :
    (testPoly t k y - a t*(1+y^2)/2)^2 ≤ weight y*((y-1)^2*(k*y+d t k)) := by
  have he : a t/2 - emin t k ∈ Icc (0:ℝ) (1/4) := by
    rw [a]
    constructor <;> linarith [h.e.1,h.e.2,h.range.1]
  have ha : 0 ≤ a t := by rw [a];linarith [h.range.1]
  have hs : (a t/2-(a t/2-emin t k)*y)^2 ≤ a t^2/4 + y^2/16 := by
    linarith only [mul_nonneg ha (mul_nonneg he.1 hy),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.1 he.2 2) (sq_nonneg y)]
  have hw : a t^2/4 + y^2/16 ≤ weight y * (k*y+d t k) := by
    have hu : 0 ≤ weight y := by unfold weight;positivity
    have hl := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h.k_lower hy)
      h.d_lower) hu
    unfold weight at *
    linarith only [hl,sq_nonneg (a t*y),mul_nonneg hy (sq_nonneg (y-3/8)),hy]
  have hh := mul_le_mul_of_nonneg_left (hs.trans hw) (sq_nonneg (y-1))
  unfold testPoly
  linarith only [hh]

end Zolotarev.Two
