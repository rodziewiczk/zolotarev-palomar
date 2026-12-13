module

public import Proof.ProjectPeak
public import Proof.UniformLower

@[expose] public section

/-! Subtract the pole and a Gaussian polynomial before taking the norm.
The norm no longer has the threshold as an argument. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology
open Seven.Comparison
open Seven.Direct (phaseAt gen angle phase_norm)
open Zolotarev.Uniform (integrand reflected lowerHalf surplus)
variable {n : ℕ} {p v z w u s : ℝ}

def stepSize (w : ℝ) := w/(2*π)

def kernel (n : ℕ) (p s : ℝ) :=
  prawitzKernelK2 s*(phaseAt s p*gen s p)^n

def upper (n : ℕ) (v s : ℝ) := ‖prawitzKernelK2 (1-s)‖ * (√(1 - v*aProfile s))^n

def approx (w u : ℝ) : ℂ :=
  ↑(5/8*exp (-u^2/2) : ℝ) +
    ↑((2/(w*u)-w*(2*u+u^3)/24)*exp (-u^2/2) : ℝ)*Complex.I

def envelope (n : ℕ) (p v w u : ℝ) :=
  (‖half.indicator (kernel n p) (stepSize w*u) - approx w u‖ +
    half.indicator (upper n v) (stepSize w*u))/(2*π)

def scalar (n : ℕ) (p v z s : ℝ) :=
  integrand n p (n*p+z) s + upper n v s

def signed (n : ℕ) (p v w z u : ℝ) :=
  half.indicator (scalar n p v z) (stepSize w*u)/(2*π) -
    (1/w*(1/π))*(sin (u*(z*w))/u * exp (-u^2/2))

lemma kernel_eq (n : ℕ) (p z s : ℝ) :
    (kernel n p s * phaseAt s z).re = integrand n p (n*p+z) s := by
  have he : phaseAt s p^n * phaseAt s z = phaseAt s (n*p+z : ℝ) := by
    rw [phaseAt,phaseAt,phaseAt,← Complex.exp_nat_mul,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [kernel,mul_pow,integrand,← he]
  congr 1
  ring

lemma scalar_eq (n : ℕ) (p v z s : ℝ) :
    half.indicator (scalar n p v z) s =
      (half.indicator (kernel n p) s * phaseAt s z).re + half.indicator (upper n v) s := by
  by_cases hs : s ∈ half
  · simp only [indicator_of_mem hs,scalar,kernel_eq]
  · simp [indicator_of_notMem hs]

lemma approx_eq (w z u : ℝ) :
    (approx w u * phaseAt (stepSize w*u) z).re =
      2*π*(plane w (z*w) u+(1/w*(1/π))*(sin (u*(z*w))/u * exp (-u^2/2))) := by
  have he : phaseAt (stepSize w*u) z = Complex.exp (↑(-(u*(z*w)))*Complex.I) := by
    rw [phaseAt,angle,stepSize]
    congr 1
    rw [show 2*π*(w/(2*π)*u) = w*u by field_simp]
    push_cast
    ring
  rw [he,approx]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  unfold plane oddWave wave0
  rw [mul_add (2*π),mul_div_cancel₀ _ (show (2:ℝ)*π ≠ 0 by positivity)]
  by_cases hw : w = 0
  · simp [hw]
  by_cases hu : u = 0
  · simp [hu]
  field_simp
  ring

lemma signed_le (n : ℕ) (p v w z u : ℝ) :
    signed n p v w z u ≤ envelope n p v w u + plane w (z*w) u := by
  let s := stepSize w*u
  have he := Complex.re_le_norm ((half.indicator (kernel n p) s-approx w u)*phaseAt s z)
  rw [norm_mul,phase_norm,mul_one,sub_mul,Complex.sub_re,approx_eq] at he
  rw [signed,envelope,scalar_eq]
  dsimp only [s] at he
  rw [sub_le_iff_le_add,add_assoc,div_add' _ _ _ (by positivity : 2*π ≠ (0:ℝ))]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith only [he]

end Zolotarev.Projection
