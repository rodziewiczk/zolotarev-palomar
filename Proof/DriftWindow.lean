module

public import Proof.DriftWeight

@[expose] public section

/-! A single window around the Esseen parameter. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {x t n : ℝ}

def Near (b : Bias) := b.p ∈ Icc (0.4:ℝ) 0.425

namespace Near
variable (h : b.Near)
include h

lemma skew : b.d ∈ Icc (0.15:ℝ) 0.20 := by
  unfold d
  constructor <;> linarith only [h.1,h.2,b.sum]

lemma variance : 0.24 ≤ b.v := by
  nlinarith only [b.decomp,h.skew.1,h.skew.2]

lemma tilt_base : b.a ∈ Icc (0:ℝ) 0.42 := by
  have := b.vpos
  rw [a,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [h.skew.1,h.skew.2,h.variance]

lemma shape : b.main ∈ Icc (0.525:ℝ) 0.534 := by
  unfold main
  constructor <;> linarith only [h.skew.1,h.skew.2]

lemma coeff : b.A ∈ Icc (0.25:ℝ) 0.265 := by
  have := b.vpos
  have hu : b.v ≤ 1/4 := by linarith only [b.decomp,sq_nonneg b.d]
  unfold A
  constructor <;> field_simp <;> linarith only [hu,h.variance]

lemma loss_range : b.loss ∈ Icc (0.02:ℝ) 0.028 := by
  have := b.vpos
  have hd := b.dnn
  rw [loss_eq]
  have hu : 2*b.d^2/(9*b.v) ≤ 0.04 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h.skew.1,h.skew.2,h.variance]
  constructor
  · nlinarith only [h.skew.1,mul_nonneg hd (show 0 ≤ 2*b.d^2/(9*b.v) by positivity)]
  · nlinarith only [h.skew.2,mul_le_mul_of_nonneg_left hu hd]

lemma L_range : b.L ∈ Icc (0:ℝ) 0.17 := by
  unfold L
  have ha := h.coeff
  have hb := h.shape
  constructor
  · nlinarith only [h.loss_range.1,ha.1,hb.1]
  · nlinarith only [h.loss_range.2,ha.1,ha.2,hb.1,hb.2]

lemma move (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30) :
    t/n ∈ Ico (0:ℝ) b.q ∧ 2*(t/n) ≤ b.d ∧ b.v ≤ b.T (t/n) := by
  have hn' : 0 < n := by linarith
  have hl := div_nonneg ht.1 hn'.le
  have hu : t/n ≤ 0.007 := (div_le_iff₀ hn').mpr (by linarith only [ht.2,hn])
  have hd : 2*(t/n) ≤ b.d := by linarith only [hu,h.skew.1]
  refine ⟨⟨hl,by linarith [b.sum,h.2]⟩,hd,?_⟩
  rw [b.T_eq]
  nlinarith only [mul_le_mul_of_nonneg_right hd hl,sq_nonneg (t/n)]

lemma inside (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30) : t/n ∈ b.I :=
  b.right_mem (h.move hn ht).1.1 (h.move hn ht).1.2

end Near
end Bias
end Zolotarev.Beta
