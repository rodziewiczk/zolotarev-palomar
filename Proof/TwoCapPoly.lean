module

public import Proof.TwoCapBase

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

namespace Capped
variable {t : ℝ}

def A (t : ℝ) := kmin t+d t (kmin t)-2*(1-a t)*emax t

lemma coef0 (h : t ∈ Icc (0:ℝ) 0.27) : 0.133 ≤ (1-a t)^2 := by
  obtain ⟨hl,hu⟩ := h
  unfold a
  linarith only [hl,hu,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 1),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 1) (sub_nonneg.mpr hu)]

lemma coef1 (h : t ∈ Icc (0:ℝ) 0.27) : 0.014 ≤ 4*(1-a t)^2/3-2*(1-a t)*emax t := by
  obtain ⟨hl,hu⟩ := h
  unfold emax a
  linarith only [hl,hu,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 1),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 1) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 3) (sub_nonneg.mpr hu)]

lemma coef2 (h : t ∈ Icc (0:ℝ) 0.27) : -0.228 ≤ A t-a t*(1-a t)/3-4*(1-a t)*emax t/3+2*(1-a t)^2/3-(a t)^2 := by
  obtain ⟨hl,hu⟩ := h
  unfold A d kmin cterm emax a
  linarith only [hl,hu,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 1),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 1) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 3) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 4),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 4) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 5),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 5) (sub_nonneg.mpr hu)]

lemma coef3 (h : t ∈ Icc (0:ℝ) 0.27) : -0.154 ≤ kmin t+2*A t/3-2*(1-a t)*(a t+emax t)/3-(a t)^2 := by
  obtain ⟨hl,hu⟩ := h
  unfold A d kmin cterm emax a
  linarith only [hl,hu,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 1),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 1) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 3) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 4),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 4) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 5),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 5) (sub_nonneg.mpr hu)]

lemma coef4 (h : t ∈ Icc (0:ℝ) 0.27) : 0.175 ≤ 2*kmin t/3+A t/3-(a t)^2/4 := by
  obtain ⟨hl,hu⟩ := h
  unfold A d kmin cterm emax a
  linarith only [hl,hu,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 1),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 1) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 3) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 4),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 4) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 5),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 5) (sub_nonneg.mpr hu)]

lemma coef5 (h : t ∈ Icc (0:ℝ) 0.27) : 0.083 ≤ kmin t/3 := by
  obtain ⟨hl,hu⟩ := h
  unfold kmin
  nlinarith

lemma fifth {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 0.133 + 0.014*z - 0.228*z^2 - 0.154*z^3 + 0.175*z^4 + 0.083*z^5 := by
  linarith only [sq_nonneg (z-0.9),mul_nonneg hz (sq_nonneg (z-0.9)),
    mul_nonneg (sq_nonneg z) (sq_nonneg (z-0.9)),
    mul_nonneg (pow_nonneg hz 3) (sq_nonneg (z-0.9)),
    mul_nonneg (sq_nonneg z) (sq_nonneg (z-1)),sq_nonneg z]

lemma capped {z : ℝ} (h : t ∈ Icc (0:ℝ) 0.27) (hz : 0 ≤ z) :
    (1-a t*(1+(1+z)^2)/2)^2 ≤ weight (1+z) *
      (z^2*(kmin t*(1+z)+d t (kmin t)) -
      2*(1-a t)*(a t*(1+z)+emax t*(1+z)*z-1)) := by
  have hc := coef0 h
  have h1 := mul_le_mul_of_nonneg_right (coef1 h) (pow_nonneg hz 1)
  have h2 := mul_le_mul_of_nonneg_right (coef2 h) (pow_nonneg hz 2)
  have h3 := mul_le_mul_of_nonneg_right (coef3 h) (pow_nonneg hz 3)
  have h4 := mul_le_mul_of_nonneg_right (coef4 h) (pow_nonneg hz 4)
  have h5 := mul_le_mul_of_nonneg_right (coef5 h) (pow_nonneg hz 5)
  unfold A at h2 h3 h4
  unfold weight
  linarith only [fifth hz,hc,h1,h2,h3,h4,h5]

end Capped

end Zolotarev.Two
