module

public import Proof.SevenChord

@[expose] public section

/-!
Quadratic error under changes of argument of the Gaussian CDF.
The exponential absorbs the third power of the standardized argument.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

def phi (x : ℝ) := exp (-(x^2/2))/normalScale

lemma phi_pos (x : ℝ) : 0 < phi x := div_pos (exp_pos _) normalScale_pos

lemma gauss_diff (x : ℝ) : HasDerivAt gaussianCDF (phi x) x := by
  convert hasDerivAt_gaussianCDF x using 1
  simp only [ProbabilityTheory.gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,normalScale]
  rw [div_eq_mul_inv,mul_comm,neg_div]

lemma phi_diff (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  have he : HasDerivAt (fun z : ℝ => -(z^2/2)) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).neg using 1
    norm_num
  convert he.exp.div_const normalScale using 1
  · rfl
  · unfold phi; ring

lemma phi_caps (x : ℝ) :
    phi x ≤ 0.4 ∧ |x| *phi x ≤ 0.4 ∧ |x|^3*phi x ≤ 3.2 := by
  have h0 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x^2/2)
  have he : 1 ≤ exp (x^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  have h₁ : |x| ≤ exp (x^2/2) := by
    nlinarith only [h0,sq_nonneg (|x|-1),sq_abs x,sq_nonneg (x^2/2)]
  have h₃ : |x|^3 ≤ 8*exp (x^2/2) := by
    rw [show |x|^3 = |x| *x^2 by rw [← sq_abs x]; ring_nf]
    nlinarith only [h0,sq_nonneg (x^2-|x|),sq_abs x,sq_nonneg x]
  have hs := mul_le_mul_of_nonneg_left normalScale_window.1 (exp_pos (x^2/2)).le
  have := normalScale_pos
  rw [phi,exp_neg]
  constructor
  · field_simp
    linarith only [hs,he]
  constructor
  · field_simp
    linarith only [hs,h₁]
  · field_simp
    linarith only [hs,h₃]

lemma varied_phi {D : Set ℝ} {f g h : ℝ → ℝ} {c : ℝ} (hD : Convex ℝ D)
    (hc : 0 ≤ c) (hf : ∀ u ∈ D, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ D, HasDerivAt g (h u) u)
    (hu : ∀ u ∈ D, (h u - f u*(g u)^2)*phi (f u) ≤ 2*c) :
    Chord D (fun u => -gaussianCDF (f u)) c := by
  refine chord_deriv hD hc (g := fun u => -(phi (f u)*g u))
    (h := fun u => -((h u - f u*(g u)^2)*phi (f u))) ?_ ?_ ?_
  · intro u ht
    exact ((gauss_diff _).comp u (hf u ht)).neg
  · intro u ht
    convert (((phi_diff _).comp u (hf u ht)).fun_mul (hg u ht)).neg using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  · intro u ht
    linarith only [hu u ht]

end Zolotarev.Seven.Direct
