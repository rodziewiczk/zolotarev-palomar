module

public import Proof.DriftRatio
public import Proof.DriftScore

@[expose] public section

/-! A single affine minorant for the derivative on the entire segment. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {x t n : ℝ}
namespace Near
variable (h : b.Near)
include h

lemma tilt_le (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30) :
    b.tilt (t/n) ≤ b.a := by
  obtain ⟨hy,_,hv⟩ := h.move hn ht
  have := b.vpos
  have := b.T_pos (h.inside hn ht)
  apply (div_le_div_of_nonneg_right (sub_le_self b.d (by linarith [hy.1] : 0 ≤ 2*(t/n)))
    (show 0 ≤ 2*b.T (t/n) by positivity)).trans
  exact div_le_div_of_nonneg_left b.dnn (by positivity) (by linarith)

lemma weight_near (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30) :
    1-0.32/n ≤ b.W n (t/n) := by
  have hn' : 0 < n := by linarith
  apply le_trans _ (b.W_ge (h.inside hn ht) hn'.le (h.move hn ht).2.2)
  have he : b.a*t ≤ 0.126 := by nlinarith only [ht.2,ht.1,h.tilt_base.2]
  have hv := b.vpos
  have hh : t^2/(2*b.v) ≤ 0.19 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [ht.1,ht.2,h.variance]
  have hh' : b.a*t+t^2/(2*b.v) ≤ 0.32 := by linarith
  have hd := div_le_div_of_nonneg_right hh' hn'.le
  rw [show n*(t/n)^2/(2*b.v) = (t^2/(2*b.v))/n by field_simp]
  linear_combination hd

lemma speed_lower {s : ℝ} (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30)
    (hs : s ≤ -b.A/n+0.07/n^3) :
    (b.A-t/b.p)/n-0.24/n^2 ≤ b.speed n s t := by
  have hn' : 0 < n := by linarith
  have hw := b.W_pos (h.inside hn ht) n
  have hu := b.W_le (h.inside hn ht) hn'.le (h.move hn ht).2.2
  have hd := h.weight_near hn ht
  have ha := h.ratio_bound hn ht hs
  have he : b.a + 1/(2*b.v) = 1/b.p := by
    have := b.pos
    have := b.qpos
    rw [a,d,v]
    field_simp
    linarith only [b.sum]
  have hl : (b.A-t/b.p)/n-0.15/n^2 ≤ 1-t/n*b.tilt (t/n)-exp (s+b.changeLog n (t/n)) := by
    have hc := mul_le_mul_of_nonneg_left (h.tilt_le hn ht) (h.move hn ht).1.1
    rw [div_eq_mul_one_div t b.p,← he]
    linear_combination ha + hc
  have hc : (b.A-t/b.p)/n-0.15/n^2 ≤ 0.27/n := by
    have hi : b.A-t/b.p ≤ 0.27 := by linarith [h.coeff.2,div_nonneg ht.1 b.pos.le]
    exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right hi hn'.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hw.le)
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-b.W n (t/n) ≤ 0.32/n by linarith)
    (show 0 ≤ 0.27/n by positivity)
  have h₃ : 0.32/n*(0.27/n) ≤ 0.09/n^2 := by field_simp;norm_num
  linear_combination h₁.trans (h₂.trans h₃)

end Near
end Bias
end Zolotarev.Beta
