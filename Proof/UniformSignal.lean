module

public import Proof.SevenActualSignal

@[expose] public section

/-! The reference integral written without a restriction on the
Bernoulli sample size. The threshold t is in lattice units. -/
noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

open Seven.Direct (phaseAt gen flat angle gen_eq matched_char flat_int)
variable (n : ℕ)

def integrand (p t s : ℝ) :=
  (prawitzKernelK2 s*phaseAt s t*gen s p^n).re

def weight (p : ℝ) (j : ℕ) := p^j*(1-p)^(n-j)*↑(Nat.choose n j)

lemma weight_sum (p : ℝ) : ∑ j ∈ Finset.range (n+1), weight n p j = 1 := by
  simpa only [weight,show p+(1-p)=1 by ring,one_pow] using (add_pow p (1-p) n).symm

lemma signal_eq (p t s : ℝ) :
    integrand n p t s = ∑ j ∈ Finset.range (n+1), weight n p j*flat (t-j) s := by
  rw [integrand,gen_eq,add_pow,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : phaseAt s t * Complex.exp (angle s)^j =
      Complex.exp (↑(-(π*(t-j)*(2*s))) * Complex.I) := by
    rw [phaseAt,← Complex.exp_nat_mul,← Complex.exp_add]
    unfold angle
    congr 1
    push_cast
    ring
  rw [flat,← he,← Complex.re_ofReal_mul]
  congr 1
  unfold weight
  push_cast
  rw [mul_pow]
  ring

lemma signal_int (p t : ℝ) : IntegrableOn (integrand n p t) half := by
  rw [show integrand n p t = fun s => ∑ j ∈ Finset.range (n+1), weight n p j*flat (t-j) s by
    ext s; exact signal_eq n _ _ _]
  exact integrable_finsetSum _ (fun j _ => (flat_int _).const_mul _)

def lowerHalf (p t : ℝ) := 1/2 + ∫ s in half, integrand n p t s

theorem kernel_sum (p t : ℝ) :
    lowerHalf n p t = ∑ j ∈ Finset.range (n+1),
      weight n p j*(1/2 + ∫ s in half, flat (t-j) s) := by
  unfold lowerHalf
  simp_rw [signal_eq n]
  rw [integral_finsetSum _ (fun j _ => (flat_int _).const_mul _)]
  simp_rw [integral_const_mul,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,weight_sum,one_mul]


variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma matched (hm : Standard μ) (H : ℝ) (s : ℝ) :
    amp d (binary μ) H (period μ) s =
    integrand (sampleSize d) (p μ) (sampleSize d*p μ+H*r μ) s := by
  have hr := hm.r_pos
  have hd : 2*π/period μ = 2*π*r μ := by unfold period; field_simp
  have he : Complex.exp (-Complex.I * (↑(2*π/period μ):ℂ) * (s:ℂ) * (H:ℂ)) *
      phaseAt s (p μ)^(sampleSize d) = phaseAt s ((sampleSize d*p μ+H*r μ : ℝ):ℂ) := by
    rw [hd,phaseAt,← Complex.exp_nat_mul,← Complex.exp_add,phaseAt]
    unfold angle
    congr 1
    push_cast
    ring
  rw [amp,Fourier.amplitude,matched_char hm,mul_pow,Fourier.K,integrand,← he,prawitzKernelK2]
  simp only [mul_assoc]

theorem matched_lower (hm : Standard μ) (H : ℝ) :
    lowerHalf (sampleSize d) (p μ) (sampleSize d*p μ+H*r μ) =
    1/2+binaryLow d μ H (period μ) := by
  rw [lowerHalf,binaryLow]
  simp_rw [matched hm]

end Zolotarev.Uniform
