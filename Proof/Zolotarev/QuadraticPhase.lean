module

public import Proof.Zolotarev.Scale

@[expose] public section

/-!
Quadratic loss on a frequency band. An algebraic proof of the reverse
triangle inequality avoids choosing a measurable square root of the kernel.
-/

noncomputable section
namespace Zolotarev.Band

open MeasureTheory

def loss (k z : ℂ) := ‖k‖*‖z‖^2 - (k*z^2).re

lemma loss_nonneg (k z : ℂ) : 0 ≤ loss k z := by
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_pow]

lemma loss_le (k z : ℂ) : loss k z ≤ 2*‖k‖*‖z‖^2 := by
  have hh := (abs_le.mp (Complex.abs_re_le_norm (k*z^2))).1
  rw [norm_mul,norm_pow] at hh
  unfold loss
  linarith

lemma loss_id (k f g : ℂ) (u v : ℝ) :
    (u+v)*(u*loss k g + v*loss k (g-f)) - u*v*loss k f =
      loss k (((u+v:ℝ):ℂ)*g - (v:ℂ)*f) := by
  simp only [loss,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [
    Complex.ofReal_add,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,sq]
  ring

lemma loss_dual (k f g : ℂ) (u v : ℝ) :
    u*v*loss k f ≤ (u+v)*(u*loss k g + v*loss k (g-f)) := by
  rw [← sub_nonneg,loss_id]
  exact loss_nonneg _ _

lemma loss_triangle {X Y b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : 0 ≤ b)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u*v*X ≤ (u+v)*(u*Y + v*b^2)) :
    (max (Real.sqrt X - b) 0)^2 ≤ Y := by
  have hs := Real.sq_sqrt hX
  rcases le_total (Real.sqrt X) b with hl|hl
  · simpa [max_eq_right (sub_nonpos.mpr hl)] using hY
  rw [max_eq_left (sub_nonneg.mpr hl)]
  rcases hb.eq_or_lt with he|he
  · subst b
    rw [sub_zero,hs]
    by_contra! hh
    have hu := sub_pos.mpr hh
    have hc := h (X-Y) (Y+1) hu.le (by positivity)
    nlinarith
  · apply le_of_mul_le_mul_left _ (mul_pos he (he.trans_le hl))
    have hc := h b (Real.sqrt X-b) hb (sub_nonneg.mpr hl)
    linear_combination hc + b*(Real.sqrt X-b) * hs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrated_loss {K F G : Ω → ℂ} {W : Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : Integrable (fun s => loss (K s) (F s)) μ)
    (hj : Integrable (fun s => loss (K s) (G s)) μ)
    (hw : Integrable W μ)
    (he : ∀ᵐ s ∂μ, loss (K s) (G s - F s) ≤ W s)
    (hu : a * (∫ s, W s ∂μ) ≤ b^2) :
    (max (Real.sqrt (a * ∫ s, loss (K s) (F s) ∂μ) - b) 0)^2 ≤
      a * ∫ s, loss (K s) (G s) ∂μ := by
  refine loss_triangle (mul_nonneg ha (integral_nonneg (fun _ => loss_nonneg _ _)))
    (mul_nonneg ha (integral_nonneg (fun _ => loss_nonneg _ _))) hb ?_
  intro u v hu' hv'
  have hc := integral_mono_ae (hi.const_mul (u*v))
    (((hj.const_mul u).add (hw.const_mul v)).const_mul (u+v)) (by
      filter_upwards [he] with s hs
      exact (loss_dual (K s) (F s) (G s) u v).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left hs hv') _) (add_nonneg hu' hv')))
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul,integral_const_mul,integral_add (hj.const_mul _) (hw.const_mul _),
    integral_const_mul,integral_const_mul] at hc
  linear_combination a * hc + (u+v)*v * hu

end Zolotarev.Band
