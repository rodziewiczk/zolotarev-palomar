module

public import Proof.SevenTaylorTrig

@[expose] public section

/-!
A single approximation works for every argument of the translated
half-band kernel. Both singular terms are estimated before integration.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

def flat (x s : ℝ) :=
  (prawitzKernelK2 s * Complex.exp (↑(-(π*x*(2*s))) * Complex.I)).re

def reciprocal := (0.63661977237:ℝ)

def model (x s : ℝ) :=
  (1-s)*C 56 (beta*x*(2*s)) +
    (reciprocal/(2*s)-(1-s)*reg (2*s))*Sine 56 (beta*x*(2*s))

lemma flat_eq (x : ℝ) (hs : s ∈ half) :
    flat x s = (1-s)*cos (π*x*(2*s)) +
      ((2/π)/(2*s)-(1-s)*cotGap s)*sin (π*x*(2*s)) := by
  have he : prawitzCotReal s = (2/π)/(2*s)-(1-s)*cotGap s := by
    have := hs.1
    unfold prawitzCotReal cotGap
    field_simp
    ring
  rw [flat,Complex.mul_re,prawitzKernelK2_re,prawitzKernelK2_im,he,
    Complex.exp_ofReal_mul_I,cos_neg,sin_neg]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  ring

lemma recip_approx : |2/π-reciprocal| ≤ 0.00000000002 := by
  rw [reciprocal,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma pole_error (hr : r ∈ Ioo (0:ℝ) 1) (hx : |x| ≤ 10) :
    (2/π)/r*sin (π*x*r) - reciprocal/r*Sine 56 (beta*x*r) ≤ 0.00000002 := by
  have h₁ := (phase_approx hr hx).2
  have h₂ : |sin (π*x*r)| ≤ 32*r := by
    apply Real.abs_sin_le_abs.trans
    rw [abs_mul,abs_mul,abs_of_pos hr.1,abs_of_pos pi_pos]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul pi_lt_d2.le hx (abs_nonneg _) (by norm_num)).trans (by norm_num)) hr.1.le
  have he := (le_abs_self ((2/π-reciprocal)*sin (π*x*r))).trans
    ((abs_mul _ _).le.trans (mul_le_mul recip_approx h₂ (abs_nonneg _) (by norm_num)))
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (by norm_num [reciprocal] : 0 ≤ reciprocal)
  rw [div_mul_eq_mul_div reciprocal,div_mul_eq_mul_div (2/π),← sub_div,div_le_iff₀ hr.1]
  unfold reciprocal at *
  linarith only [he,hh,hr.1]

lemma gap_error (hs : s ∈ half) (hx : |x| ≤ 10) :
    (1-s) * (reg (2*s)*Sine 56 (beta*x*(2*s))-cotGap s*sin (π*x*(2*s))) ≤ 0.0000015 := by
  have ht : 2*s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have h₁ := cot_error ht
  rw [show tau*(2*s)=π*s by unfold tau; ring] at h₁
  change |cotGap s-reg (2*s)| ≤ _ at h₁
  have hh := (le_abs_self ((reg (2*s)-cotGap s)*sin (π*x*(2*s)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul (by rwa [abs_sub_comm] : |reg (2*s)-cotGap s| ≤ 0.0000014)
      (abs_sin_le_one _) (abs_nonneg _) (by norm_num)))
  have he := mul_le_mul (reg_range ht).2 (phase_approx ht hx).2 (abs_nonneg _) (by norm_num)
  have he' := mul_le_mul_of_nonneg_left (neg_le_abs (sin (π*x*(2*s))-Sine 56 (beta*x*(2*s))))
    (reg_range ht).1
  apply le_trans (b := (1-s)*0.0000015)
  · apply mul_le_mul_of_nonneg_left _ (by linarith [hs.2])
    linarith only [hh,he,he',hs.2]
  · linarith only [hs.1]


theorem flat_upper (hs : s ∈ half) (hx : |x| ≤ 10) :
    flat x s ≤ model x s + 0.000002 := by
  have ht : 2*s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (phase_approx ht hx).1).2
    (by linarith [hs.2] : 0 ≤ 1-s)
  rw [flat_eq x hs,model]
  linarith only [h₁,pole_error ht hx,gap_error hs hx,hs.2,sq_nonneg s]

end Zolotarev.Seven.Direct
