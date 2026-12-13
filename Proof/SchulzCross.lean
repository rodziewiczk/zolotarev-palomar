module

public import Proof.SchulzLinear

@[expose] public section

/-! A one-sided maximum principle on an open interval. Only an upper
bound tending to zero is needed at the singular endpoint. -/
noncomputable section
namespace Zolotarev.Schulz
open Filter Set
open scoped Topology

lemma no_increase {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hs : ∀ x ∈ Ioo a b, 0 < f x → deriv f x ≤ 0)
    (hb : 0 < f b) : f b ≤ f a := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb h)
  have ha := (max_lt_iff.mp hc).2
  have hp := (max_lt_iff.mp hc).1
  have hf : ContinuousOn f (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let S := Icc a b ∩ f ⁻¹' ({c} : Set ℝ)
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hab.le hf ⟨ha,hc'⟩
  obtain ⟨z,⟨hz,hz'⟩,hl⟩ := hk.exists_isGreatest ⟨u,⟨hu.1.le,hu.2.le⟩,hu'⟩
  change f z = c at hz'
  have ht : z ≤ b := hz.2
  have hm : AntitoneOn f (Icc z b) := by
    have hu := Icc_subset_Icc hz.1 (le_refl b)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.mono hu)
    · exact fun x hx => (hd x (hu (interior_subset hx))).differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    apply hs x ⟨hz.1.trans_lt hx.1,hx.2⟩
    by_contra! hg
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hx.2.le
      (hf.mono (Icc_subset_Icc (hz.1.trans hx.1.le) le_rfl)) ⟨hg.trans_lt hp,hc'⟩
    exact (hx.1.trans hy.1).not_ge (hl ⟨⟨hz.1.trans (hx.1.trans hy.1).le,hy.2.le⟩,hy'⟩)
  have hi := hm ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  linarith only [hi,hz',hc']

lemma open_bound {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hs : ∀ x ∈ Ioo a b, 0 < f x → deriv f x ≤ 0)
    (hu : ∀ x ∈ Ioo a b, f x ≤ g x)
    (hg : ContinuousAt g a) (he : g a = 0)
    {p : ℝ} (hp : p ∈ Ioo a b) : f p ≤ 0 := by
  by_contra! h
  have ht : Tendsto g (𝓝[>] a) (𝓝 0) := he ▸ hg.continuousWithinAt
  have ha : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have hb : ∀ᶠ x in 𝓝[>] a, x < p := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp.1)
  have hc : ∀ᶠ x in 𝓝[>] a, g x < f p := ht.eventually (gt_mem_nhds h)
  obtain ⟨x,hx,hx',hg'⟩ := (ha.and (hb.and hc)).exists
  have hh : Icc x p ⊆ Ioo a b := fun y hy =>
    ⟨lt_of_lt_of_le hx hy.1,hy.2.trans_lt hp.2⟩
  have hi := no_increase hx' (fun y hy => hd y (hh hy))
    (fun y hy => hs y (hh (Ioo_subset_Icc_self hy))) h
  exact hg'.not_ge (hi.trans (hu x (hh (left_mem_Icc.mpr hx'.le))))

end Zolotarev.Schulz
