module

public import Proof.SevenSignalChords

@[expose] public section

/-!
The signal at a fixed threshold is a mixture of eight translates.
This gives integrability without differentiating an improper integral.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

variable (m : Model)

def mass (p : ℝ) (j : ℕ) := p^j*(1-p)^(m.n-j)*↑(Nat.choose m.n j)

lemma mass_nonneg {p : ℝ} (hp : p ∈ band) (j : ℕ) : 0 ≤ mass m p j := by
  have ha : 0 ≤ p := by linarith [hp.1]
  have hb : 0 ≤ 1-p := by linarith [hp.2]
  unfold mass
  positivity

lemma mass_sum (p : ℝ) : ∑ j ∈ Finset.range (m.n+1), mass m p j = 1 := by
  simpa only [mass,show p+(1-p)=1 by ring,one_pow] using (add_pow p (1-p) m.n).symm

lemma flat_int (x : ℝ) : IntegrableOn (flat x) half := by
  have h := (integrableOn_prawitzKernelK_mul_exp_sub_one (-x)).mono_set
    (show half ⊆ Ioo (0:ℝ) 1 from Ioo_subset_Ioo le_rfl (by norm_num))
  have hi := (Complex.reCLM.integrable_comp h).const_mul (2:ℝ)
  have he := hi.add (continuous_int (by fun_prop : Continuous (fun s : ℝ => 1-s)))
  refine IntegrableOn.congr_fun he ?_ measurableSet_Ioo
  intro s _
  have hx : ↑(-(π*x*(2*s))) * Complex.I = 2*π*Complex.I*(s:ℂ)*↑(-x) := by
    push_cast
    ring
  change 2*(prawitzKernelK s * (Complex.exp (2*π*Complex.I*(s:ℂ)*↑(-x))-1)).re+(1-s) = _
  rw [flat,hx,show (1-s)=(prawitzKernelK2 s).re by rw [prawitzKernelK2_re]]
  rw [prawitzKernelK2,mul_assoc]
  simp only [mul_sub,mul_one,Complex.sub_re,Complex.mul_re,Complex.mul_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring

lemma signal_eq (p t s : ℝ) :
    signal m p t s = ∑ j ∈ Finset.range (m.n+1), mass m p j*flat (t-j) s := by
  rw [signal,gen_eq,add_pow,Finset.mul_sum,Complex.re_sum]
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
  unfold mass
  push_cast
  rw [mul_pow]
  ring

lemma signal_int (p t : ℝ) : IntegrableOn (signal m p t) half := by
  rw [show signal m p t = fun s => ∑ j ∈ Finset.range (m.n+1), mass m p j*flat (t-j) s by
    ext s; exact signal_eq m _ _ _]
  exact integrable_finsetSum _ (fun j _ => (flat_int _).const_mul _)

def kernelAt (p t : ℝ) := 1/2 + ∫ s in half, signal m p t s

theorem kernel_sum (p t : ℝ) :
    kernelAt m p t = ∑ j ∈ Finset.range (m.n+1),
      mass m p j*(1/2 + ∫ s in half, flat (t-j) s) := by
  unfold kernelAt
  simp_rw [signal_eq m]
  rw [integral_finsetSum _ (fun j _ => (flat_int _).const_mul _)]
  simp_rw [integral_const_mul,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,mass_sum,one_mul]

end Zolotarev.Seven.Direct
