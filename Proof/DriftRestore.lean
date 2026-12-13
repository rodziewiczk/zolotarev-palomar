module

public import Proof.DriftGain

@[expose] public section

/-! A lower bound in the scale of the moved jump. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {x t n : ℝ}
namespace Near
variable (h : b.Near)
include h

lemma restore (hn : 48 ≤ n) :
    b.main-0.141/n ≤
      √(b.T (0.30/n))/√b.v * (b.main-b.K/n-0.072/n^2) := by
  let y := b.main-b.K/n-0.072/n^2
  have hn' : 0 < n := by linarith
  have hl : b.main-0.212/n ≤ y := by
    have hu : 0.072/n^2 ≤ 0.002/n := by field_simp;linarith
    unfold y
    linear_combination div_le_div_of_nonneg_right h.K_range.2 hn'.le + hu
  have hy : 0 ≤ y := by
    have ha : 0.212/n ≤ 0.01 := (div_le_iff₀ hn').mpr (by linarith)
    linarith only [hl,h.shape.1,ha]
  have hu : y ≤ 0.534 := by
    have := h.K_range.1
    unfold y
    linarith only [h.shape.2,div_nonneg this hn'.le,show 0 ≤ 0.072/n^2 by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.scale hn) hy)
  have hc : 0.30*b.a/n*(b.main-y) ≤ 0.027/n^2 := by
    have ha := h.tilt_base.1
    have hh := mul_le_mul_of_nonneg_left (show b.main-y ≤ 0.212/n by linarith only [hl])
      (show 0 ≤ 0.30*b.a/n by positivity)
    apply hh.trans
    field_simp
    linarith only [h.tilt_base.2]
  have hd : 0.20/n^2*y ≤ 0.107/n^2 := by field_simp;linarith only [hu]
  have he : 0.206/n^2 ≤ 0.005/n := by field_simp;linarith
  have hk := div_le_div_of_nonneg_right h.J_bound hn'.le
  unfold J at hk
  unfold y at *
  linear_combination hc + hd + he + hk

lemma displaced {N k : ℕ} (hn : 48 ≤ (N:ℝ)) (hk : k < N) (hp : (N:ℝ)*b.p = k) :
    b.main-0.141/N ≤ Bridge.normalScale * Bridge.CQ N * (1-2*b.T (0.30/N)) := by
  refine (h.restore hn).trans ((mul_le_mul_of_nonneg_left (h.G_lower hn hk hp)
    (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).trans ?_)
  exact b.G_test hk hp (h.inside hn (by constructor <;> norm_num))

end Near
end Bias
end Zolotarev.Beta
