module

public import Proof.ArcMoments
public import Proof.SevenKPrice

@[expose] public section

/-! The reflected kernel has no singular term on the added arc.
The same Riccati approximation as on the first half suffices. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

def approx (x s : ℝ) :=
  (1-s) * (C 56 (beta*x*(2*s)) + reg (2*(1-s))*Sine 56 (beta*x*(2*s)))

variable {full : Bool}

lemma reflected (hs : s ∈ arc full) (x : ℝ) :
    flat x s = (1-s)*(cos (π*x*(2*s)) + cotGap (1-s)*sin (π*x*(2*s))) := by
  have hh : 1-s ≠ 0 := by linarith [hs.2,(limits full).2]
  have hi : (prawitzKernelK2 s).im = (1-s)*cotGap (1-s) := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal cotGap
    have harg : π*s=π-π*(1-s) := by ring
    rw [harg,Real.cos_pi_sub,Real.sin_pi_sub]
    field_simp [Real.pi_pos.ne',hh]
    ring
  rw [flat,Complex.mul_re,prawitzKernelK2_re,hi,
    Complex.exp_ofReal_mul_I,cos_neg,sin_neg]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  ring

lemma flat_bound (hs : s ∈ arc full) (hx : |x| ≤ 5) :
    flat x s ≤ approx x s + 0.000001 := by
  have hu : s ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [hs.1],lt_of_lt_of_le hs.2 (limits full).2⟩
  have ht : 2*(1-s) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hs.1]⟩
  have hc := cot_error ht
  rw [show tau*(2*(1-s))=π*(1-s) by unfold tau; ring] at hc
  change |cotGap (1-s)-reg (2*(1-s))| ≤ 0.0000014 at hc
  have h₂ : |2*x| ≤ 10 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  obtain ⟨ha,hb⟩ := phase_approx hu h₂
  rw [show π*(2*x)*s=π*x*(2*s) by ring,show beta*(2*x)*s=beta*x*(2*s) by ring] at ha hb
  have h₁ := (le_abs_self ((cotGap (1-s)-reg (2*(1-s)))*sin (π*x*(2*s)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul hc (abs_sin_le_one _) (abs_nonneg _) (by norm_num)))
  obtain ⟨hl,hr⟩ := reg_range ht
  have h₃ := mul_le_mul hr hb (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (sin (π*x*(2*s))-Sine 56 (beta*x*(2*s)))) hl
  have h : (cos (π*x*(2*s)) + cotGap (1-s)*sin (π*x*(2*s))) -
      (C 56 (beta*x*(2*s))+reg (2*(1-s))*Sine 56 (beta*x*(2*s))) ≤ 0.000002 := by
    linarith only [h₁,h₃,h₄,(abs_le.mp ha).2,hu.2]
  rw [reflected hs,approx]
  linarith only [hs.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.2.le)]

end Zolotarev.Arc
