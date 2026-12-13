module

public import Proof.SevenModuli

@[expose] public section

/-!
Scalar costs in the two bands. The phase of the kernel disappears
from both error estimates before integrating.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

/-- Index the sample by n - 3. Both parities use the same comparison. -/
def sampleSize (k : ℕ) : ℕ := k+3

def sampleIntegral (μ : Measure ℝ) (H D : ℝ) :=
  1/2 + ∫ s in Ioo (0:ℝ) 1, Fourier.amplitude μ (sampleSize k) (2*π/D) H s

def vDensity (D : ℝ) (tight : Bool) (s : ℝ) :=
  (sampleSize k:ℝ)/12 * ‖prawitzKernelK2 s‖ * (2*π/D*s)^3 *
    ((√(radial D (2*π*s) tight)) ^ (k+2) + (√(chord D (2*π*s))) ^ (k+2))

def aProfile (s : ℝ) : ℝ :=
  if s ≤ 0.36 then 2*(1-cos (2*π*s))
  else (2*π*(1-s))^2*(1-(2*π*(1-s))/5)

def aDensity (D s : ℝ) := ‖prawitzKernelK2 (1-s)‖ * (√(1 - aProfile s / D^2))^(sampleSize k)

def amp (μ : Measure ℝ) (H D : ℝ) := Fourier.amplitude μ (sampleSize k) (2*π/D) H

lemma norm_K (A H s : ℝ) : ‖Fourier.K A H s‖ = ‖prawitzKernelK2 s‖ := by
  have he : -Complex.I*(A:ℂ)*(s:ℂ)*(H:ℂ) = ((-(A*s*H):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [Fourier.K,norm_mul,he,Complex.norm_exp_ofReal_mul_I,mul_one]
  rfl

lemma low_loss (hm : Standard μ) {tight : Bool} (hd : zone μ D tight) (H : ℝ)
    (hs : s ∈ Ioo (0:ℝ) (1/2)) :
    amp k μ H D s - amp k (binary μ) H D s ≤ excess μ * vDensity k D tight s := by
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((two_period hm).trans hd.1)
  let t := 2*π/D*s
  have ht : 0 < t := by unfold t; have := hs.1; positivity
  have he : t*D = 2*π*s := by unfold t; field_simp
  have hy : t*D ≤ 2*π := by rw [he]; nlinarith [hs.2,pi_pos]
  have hr := radial_cap hm hd ht hy
  have hb := binary_cap hm hd.1 ht.le hy
  rw [he] at hr hb
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (Real.le_sqrt_of_sq_le hr) (k+2)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (Real.le_sqrt_of_sq_le hb) (k+2)
  have hh := hm.charFun_bound t
  rw [abs_of_pos ht] at hh
  have hu := power_gap (charFun μ t) (charFun (binary μ) t) (sampleSize k)
  rw [show sampleSize k - 1 = k+2 from rfl] at hu
  have hv := hu.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : (0:ℝ) ≤ (sampleSize k:ℝ)/2))
    hh (norm_nonneg _) (by positivity))
  unfold amp Fourier.amplitude
  rw [← Complex.sub_re,← mul_sub]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_K]
  apply (mul_le_mul_of_nonneg_left hv (norm_nonneg (prawitzKernelK2 s))).trans
  unfold vDensity t
  exact le_of_eq (by ring)

lemma high_loss (hm : Standard μ) (hv : Valid μ lam) (H : ℝ)
    (hs : s ∈ Ioo (0:ℝ) (1/2)) :
    amp k μ H (costScale μ lam) (1-s) ≤ aDensity k (costScale μ lam) s := by
  let D := costScale μ lam
  have hD : 0 < D := Phase.scale_pos hm hv.lam_nn
  let t := 2*π/D*(1-s)
  have ht : 0 ≤ t := by
    have hu : 0 ≤ 1-s := by linarith [hs.2]
    unfold t
    positivity
  have he : t*D = 2*π*(1-s) := by unfold t; field_simp
  have h₀ : ‖charFun μ t‖ ≤ √(1 - aProfile s / D^2) := by
    obtain ⟨_,h₁,h₂⟩ := Valid.bands hm hv ht
    change π ≤ t*D → ‖charFun μ t‖^2 ≤ 1-t^2*(1-t*D/5) at h₁
    change t*D ∈ Icc (1.28*π) (2*π) → ‖charFun μ t‖ ≤ √(1-2*(1-cos (t*D))/D^2) at h₂
    rw [he] at h₁ h₂
    unfold aProfile
    split
    next h =>
      have hh := h₂ ⟨by nlinarith [pi_pos],by nlinarith [hs.1,pi_pos]⟩
      rw [show 2*π*(1-s) = 2*π-2*π*s by ring,Real.cos_two_pi_sub] at hh
      exact hh
    next h =>
      apply Real.le_sqrt_of_sq_le
      convert h₁ (by nlinarith [hs.2,pi_pos]) using 1
      unfold t
      field_simp
  unfold amp Fourier.amplitude
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_pow,norm_K]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ (sampleSize k)) (norm_nonneg _)

end Zolotarev.Seven.Comparison
