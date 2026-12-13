module

public import Proof.UniformDecay

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

def cosine (s : ℝ) := 2*(1-cos (2*π*s))
def ray (s : ℝ) := (2*π*s)^2*(1-1.023*(2*π*s)/5)
def freq (a s : ℝ) :=
  a^3/12 * (2*π)^3 * (s*‖prawitzKernelK2 s‖) * s^2 *
    (damping a (18/19) (ray s) + damping a (18/19) (cosine s))
def move (a s : ℝ) :=
  a^3 * ‖prawitzKernelK2 (1-s)‖ * aProfile s * damping a (17/19) (aProfile s) +
    a * ‖slopeK s‖ * damping a 1 (cosine s)
def boundary (a : ℝ) := a * 0.2965 * damping a 1 4

lemma cosine_nn (s : ℝ) : 0 ≤ cosine s := by unfold cosine;linarith [cos_le_one (2*π*s)]

lemma ray_nn (hs : s ∈ half) : 0 ≤ ray s := by
  have hp := hs.1
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (factor_nonneg (by positivity)
    (by nlinarith [hs.2,pi_pos]) (show (2:ℝ) ≤ 2 by norm_num)).1)

lemma freq_bound (hn : 19 ≤ sampleSize d) (hd : D ∈ Icc (2:ℝ) 3) (hs : s ∈ half) :
    √(sampleSize d) * vDensity d D false s ≤ freq (√(sampleSize d)/D) s := by
  have hp : 0 < D := by linarith [hd.1]
  have hx := hs.1
  have h₁ := root_power hd (ray_nn hs) (rate_v hn)
  have h₂ := root_power hd (cosine_nn s) (rate_v hn)
  have he : radial D (2*π*s) false = 1-ray s/D^2 := by
    simp only [radial, Bool.false_eq_true, ite_false, ray]
    ring
  rw [vDensity,he,← mul_assoc,freq]
  have he' : √(sampleSize d) *
      (sampleSize d/12 * ‖prawitzKernelK2 s‖ * (2*π/D*s)^3) =
      (√(sampleSize d)/D)^3/12 * (2*π)^3 * (s*‖prawitzKernelK2 s‖) * s^2 := by
    rw [div_pow,pow_succ (√(sampleSize d)) 2,sq_sqrt (by positivity)]
    ring
  rw [he']
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

lemma move_bound (hn : 19 ≤ sampleSize d) (hd : D ∈ Icc (2:ℝ) 3) (hs : s ∈ half) :
    √(sampleSize d) * body d D s ≤ move (√(sampleSize d)/D) s := by
  have hp : 0 < D := by linarith [hd.1]
  have hx := a_nonneg hs
  have h₁ := root_power hd hx (rate_a hn)
  have h₂ := root_power hd (cosine_nn s) (show (1:ℝ) * sampleSize d ≤ sampleSize d by simp)
  rw [body,move,mul_add,aRate,jDensity]
  apply add_le_add
  · rw [← mul_assoc]
    have he : √(sampleSize d) *
        (‖prawitzKernelK2 (1-s)‖ * (sampleSize d*aProfile s / D^3)) =
        (√(sampleSize d)/D)^3 * ‖prawitzKernelK2 (1-s)‖ * aProfile s := by
      rw [div_pow,pow_succ (√(sampleSize d)) 2,sq_sqrt (by positivity)]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · rw [← mul_div_assoc,← mul_assoc, mul_div_right_comm]
    convert mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ √(sampleSize d)/D * ‖slopeK s‖ by positivity) using 1
    unfold P chord cosine
    ring

lemma edge_bound (d : ℕ) (hd : D ∈ Icc (2:ℝ) 3) :
    √(sampleSize d) * endpoint d D ≤ boundary (√(sampleSize d)/D) := by
  have hp : 0 < D := by linarith [hd.1]
  have h₁ : 1/2 * ‖prawitzKernelK2 (1/2)‖ ≤ 0.2965 := by
    have := half_K.2
    norm_num [Seven.FP.val,Seven.FP.M] at this
    linarith
  have h₂ := root_power hd (show (0:ℝ) ≤ 4 by norm_num)
    (show (1:ℝ) * sampleSize d ≤ sampleSize d by simp)
  rw [endpoint, boundary, P,chord,show 2*π*(1/2) = π by ring,Real.cos_pi,
    show (2:ℝ)*(1- -1) = 4 by norm_num]
  rw [mul_assoc (√(sampleSize d)/D)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by positivity))
  exact le_of_eq (by ring)

end Zolotarev.Uniform
