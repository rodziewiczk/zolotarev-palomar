module

public import Proof.BetaHit

@[expose] public section

/-! The two-sided estimate uses neither an asymptotic expansion nor
derivatives of the inverse branches. It holds for every 0 < p ≤ 1/2. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

lemma left_of_lower (hy : y ∈ Ico 0 b.q) (hx : x ∈ Ioo 0 b.p)
    (he : b.D (-x) = b.D y) : x ≤ other (fun _ => b.m) y := by
  by_contra! h
  let m₀ : ℝ → ℝ := fun _ => b.m
  have hi {u : ℝ} (hu : u ∈ Icc 0 y) : u ∈ Ico 0 b.q :=
    ⟨hu.1,hu.2.trans_lt hy.2⟩
  have ht (u : ℝ) (hu : u ∈ Icc 0 y) : other m₀ u < b.p := by
    refine lt_of_le_of_lt ?_ (h.trans hx.2)
    rw [other,other,div_le_div_iff₀ (denom hu.1 (m := m₀) b.m_nn) (denom hy.1 (m := m₀) b.m_nn)]
    unfold m₀
    linarith only [hu.2]
  have hc (u : ℝ) : HasDerivAt m₀ (0*(u/b.T u)) u := by
    rw [zero_mul];exact hasDerivAt_const _ _
  have hd (u : ℝ) (hu : u ∈ Icc 0 y) :=
    b.deriv_difference (hi hu) (m := m₀) b.m_nn (hc u) (ht u hu)
  have hn (u : ℝ) (hu : u ∈ Icc 0 y) : -(other m₀ u) ∈ Ioc (-b.p) 0 :=
    ⟨neg_lt_neg (ht u hu),neg_nonpos.mpr (div_nonneg hu.1 (denom hu.1 (m := m₀) b.m_nn).le)⟩
  have hm : AntitoneOn (b.difference m₀) (Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht'
    have hu := interior_subset ht'
    have hv := denom hu.1 (m := m₀) b.m_nn
    have hp := b.T_pos (b.right_mem hu.1 (hi hu).2)
    have hq := b.T_pos (show -(other m₀ t) ∈ b.I from
      ⟨(hn t hu).1,(hn t hu).2.trans_lt b.qpos⟩)
    rw [(hd t hu).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (b.lower_sign t)) (by positivity)
  have hh := hm (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1) hy.1
  rw [difference_zero,difference,← he] at hh
  exact (b.left_mono ⟨neg_lt_neg hx.2,neg_nonpos.mpr hx.1.le⟩
    (hn y (right_mem_Icc.mpr hy.1)) (neg_lt_neg h)).not_ge (sub_nonpos.mp hh)

theorem branches (hy : y ∈ Ioo 0 b.q) (hx : x ∈ Ioo 0 b.p)
    (he : b.D (-x) = b.D y) :
    1/x-1/y ∈ Icc b.m (b.m+b.slope*b.D y) := by
  have hi : y ∈ Ico 0 b.q := ⟨hy.1.le,hy.2⟩
  have hl := b.left_of_lower hi hx he
  have hu := b.left_of_upper hi hx he
  rw [other,le_div_iff₀ (denom hy.1.le (m := fun _ => b.m) b.m_nn)] at hl
  rw [other,div_le_iff₀ (denom hy.1.le (b.trial_nn hi)),trial] at hu
  have hp := hy.1
  have hq := hx.1
  rw [mem_Icc]
  constructor <;> field_simp <;> linarith

end Bias
end Zolotarev.Beta
