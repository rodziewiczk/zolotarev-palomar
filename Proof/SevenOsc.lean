module

public import Proof.SevenSlope

@[expose] public section

/-!
The binary characteristic function is a sum of two exponentials.
Its phase-shifted seventh power is smooth even for arbitrary thresholds.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

def osc (μ : Measure ℝ) (H t : ℝ) : ℂ :=
  Complex.exp (-Complex.I*((2*π*t:ℝ):ℂ)*(H:ℂ)) * charFun (binary μ) (2*π*t)^(sampleSize k)

lemma osc_zero (μ : Measure ℝ) [IsProbabilityMeasure (binary μ)] (H : ℝ) :
    osc k μ H 0 = 1 := by simp [osc]

lemma osc_norm (μ : Measure ℝ) (H t : ℝ) :
    ‖osc k μ H t‖ = ‖charFun (binary μ) (2*π*t)‖^(sampleSize k) := by
  have he : -Complex.I*((2*π*t:ℝ):ℂ)*(H:ℂ) = ((-(2*π*t*H):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [osc,norm_mul,he,Complex.norm_exp_ofReal_mul_I,one_mul,norm_pow]

lemma osc_smooth (hm : Standard μ) (H : ℝ) : ContDiff ℝ 1 (osc k μ H) := by
  have he (t : ℝ) : charFun (binary μ) (2*π*t) =
      p μ • wave (2*π*t) (a μ) + q μ • wave (2*π*t) (-b μ) := by
    rw [charFun_apply_real]
    exact hm.binary_integral _
  unfold osc
  simp_rw [he]
  unfold wave
  have co : ContDiff ℝ 1 (fun t : ℝ => ((2*π*t:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 2*π*t))
  fun_prop

lemma osc_deriv (hm : Standard μ) (H t : ℝ) :
    HasDerivAt (osc k μ H) (deriv (osc k μ H) t) t :=
  ((osc_smooth k hm H).differentiable (by norm_num) t).hasDerivAt

lemma amp_eq (μ : Measure ℝ) (H D s : ℝ) :
    amp k (binary μ) H D s = (prawitzKernelK2 s * osc k μ H (s/D)).re := by
  rw [amp,Fourier.amplitude,Fourier.K,prawitzKernelK2,osc]
  rw [show 2*π*(s/D) = 2*π/D*s by ring]
  push_cast
  ring_nf

lemma re_deriv {f : ℝ → ℂ} {a : ℂ} (h : HasDerivAt f a s) :
    HasDerivAt (fun x => (f x).re) a.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h

def rawSlope (μ : Measure ℝ) (H D s : ℝ) :=
  -(weighted s * deriv (osc k μ H) (s/D)).re / D^2

lemma amp_deriv (hm : Standard μ) (H s : ℝ) (hd : 0 < D) :
    HasDerivAt (fun z => amp k (binary μ) H z s) (rawSlope k μ H D s) D := by
  have he : HasDerivAt (fun z : ℝ => s/z) (-s/D^2) D := by
    convert (hasDerivAt_const D s).div (hasDerivAt_id' D) hd.ne' using 1
    simp
  have hg := re_deriv (((osc_deriv k hm H _).scomp D he).const_mul (prawitzKernelK2 s))
  simp_rw [amp_eq]
  convert hg using 1
  · rfl
  unfold rawSlope weighted
  rw [Complex.real_smul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end Zolotarev.Seven.Comparison
