module

public import Proof.BetaPair

@[expose] public section

/-! Compare until the first time the trial point reaches the other
branch. All differentiations then stay inside the open support. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

lemma first_hit {f : ℝ → ℝ} (hy : 0 ≤ y) (hf : ContinuousOn f (Icc 0 y))
    (h₀ : f 0 < x) (h₁ : x < f y) :
    ∃ z ∈ Ioo (0:ℝ) y, f z = x ∧ ∀ t ∈ Icc 0 z, f t ≤ x := by
  let S := Icc 0 y ∩ f ⁻¹' ({x} : Set ℝ)
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hy hf ⟨h₀,h₁⟩
  obtain ⟨z,⟨hz,hx⟩,hl⟩ := hc.exists_isLeast ⟨u,⟨hu.1.le,hu.2.le⟩,he⟩
  change f z = x at hx
  have hm : 0 < z := hz.1.lt_of_ne (by intro h;rw [← h] at hx;linarith)
  have hh : z < y := hz.2.lt_of_ne (by intro h;rw [h] at hx;linarith)
  refine ⟨z,⟨hm,hh⟩,hx,?_⟩
  intro t ht
  by_contra! h
  have hi := ht.2.trans hh.le
  obtain ⟨v,hv,he'⟩ := intermediate_value_Ioo ht.1
    (hf.mono (Icc_subset_Icc le_rfl hi)) ⟨h₀,h⟩
  have : z ≤ v := hl ⟨⟨hv.1.le,hv.2.le.trans hi⟩,he'⟩
  exact (not_lt.mpr this) (hv.2.trans_le ht.2)

lemma left_of_upper (hy : y ∈ Ico 0 b.q) (hx : x ∈ Ioo 0 b.p)
    (he : b.D (-x) = b.D y) : other b.trial y ≤ x := by
  by_contra! h
  have hc : ContinuousOn (other b.trial) (Icc 0 y) := by
    intro z hz
    have hu : z ∈ Ico 0 b.q := ⟨hz.1,hz.2.trans_lt hy.2⟩
    exact (b.deriv_other hu (b.trial_nn hu) (b.trial_deriv hu)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,h₁,h₂⟩ := first_hit hy.1 hc ((other_zero b.trial).trans_lt hx.1) h
  have hi {u : ℝ} (hu : u ∈ Icc 0 z) : u ∈ Ico 0 b.q :=
    ⟨hu.1,hu.2.trans_lt (hz.2.trans hy.2)⟩
  have hd (u : ℝ) (hu : u ∈ Icc 0 z) :=
    b.deriv_difference (hi hu) (b.trial_nn (hi hu)) (b.trial_deriv (hi hu))
      ((h₂ u hu).trans_lt hx.2)
  have hm : MonotoneOn (b.difference b.trial) (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu := interior_subset ht
    have hn := hi hu
    have hv := denom hn.1 (b.trial_nn hn)
    have hw : 0 ≤ other b.trial t := div_nonneg hu.1 hv.le
    have hp := b.T_pos (b.right_mem hn.1 hn.2)
    have hq := b.T_pos (show -(other b.trial t) ∈ b.I from
      ⟨neg_lt_neg ((h₂ t hu).trans_lt hx.2),by linarith [b.qpos]⟩)
    rw [(hd t hu).deriv]
    exact div_nonneg (mul_nonneg (sq_nonneg t) (b.upper_sign hn)) (by positivity)
  have hh := hm (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le) hz.1.le
  rw [difference_zero,difference,h₁,he] at hh
  exact (b.right_mono (hi (right_mem_Icc.mpr hz.1.le)) hy hz.2).not_ge (sub_nonneg.mp hh)

end Bias
end Zolotarev.Beta
