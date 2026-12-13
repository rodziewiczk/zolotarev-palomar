module

public import Proof.SchulzRate

@[expose] public section

/-! Compare the squared likelihood and variance coordinates using
only first derivatives. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma by_rate {f : ℝ → ℝ} (hp : p ∈ Ico j.s 1)
    (h₀ : 0 ≤ f j.s)
    (hc : ∀ q ∈ Icc j.s p, ContinuousAt f q)
    (hd : ∀ q ∈ Ioo j.s p, ∃ d : ℝ, HasDerivAt f d q ∧ 0 ≤ d) :
    0 ≤ f p := by
  have he : MonotoneOn f (Icc j.s p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun q hq => (hc q hq).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      intro q hq
      obtain ⟨_,ha,_⟩ := hd q hq
      exact ha.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro q hq
    obtain ⟨_,ha,hb⟩ := hd q hq
    rwa [ha.deriv]
  exact h₀.trans (he ⟨le_rfl,hp.1⟩ ⟨hp.1,le_rfl⟩ hp.1)

lemma t2_cont (hp : p ∈ Ico j.s 1) : ContinuousAt (fun x => j.t x^2) p :=
  (j.t_cont (j.inside hp)).pow 2

lemma t2_le {f : ℝ → ℝ} (hp : p ∈ Ico j.s 1) (h₀ : f 0 = 0)
    (hc : Continuous f)
    (hd : ∀ q ∈ Ioo j.s 1, ∃ d : ℝ, HasDerivAt f d (j.Y q) ∧
      2*j.Y q ≤ d*j.C q*j.scale q) :
    j.t p^2 ≤ f (j.Y p) := by
  apply sub_nonneg.mp
  apply j.by_rate (f := fun q => f (j.Y q)-j.t q^2) hp
  · simp [j.Y_zero,j.t_zero,h₀]
  · intro q hq
    have hh : q ∈ Ico j.s 1 := ⟨hq.1,hq.2.trans_lt hp.2⟩
    exact (hc.continuousAt.comp (j.Y_deriv hh).continuousAt).sub (j.t2_cont hh)
  intro q hq
  have hh : q ∈ Ioo j.s 1 := ⟨hq.1,hq.2.trans hp.2⟩
  have hi := Ioo_subset_Ico_self hh
  obtain ⟨d,hf,hs⟩ := hd q hh
  refine ⟨_,(hf.comp q (j.Y_deriv hi)).sub (j.t2_deriv hh),sub_nonneg.mpr ?_⟩
  have hv := j.scale_pos hi
  have hx := (j.inside hi).1
  have hw := sub_pos.mpr hi.2
  field_simp
  linarith only [hs]

lemma slope_upper (hp : p ∈ Ico j.s 1) {u : ℝ} (hu : skew p*j.Y p/2 ≤ u*j.C p) :
    1 ≤ (1+u)*j.C p*j.scale p := by
  linarith only [j.inverse_scale hp,mul_le_mul_of_nonneg_right hu (j.scale_pos hp).le]

theorem t_le_Y (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) : j.t p ≤ j.Y p := by
  apply le_of_sq_le_sq _ (j.Ynn hp)
  apply j.t2_le (f := fun y => y^2) hp (by norm_num) (by fun_prop)
  intro q hq
  have hi := Ioo_subset_Ico_self hq
  have hs := j.slope_upper hi (u := 0) (by
    linarith only [mul_nonpos_of_nonpos_of_nonneg ((j.skew_le hi).trans hr) (j.Ynn hi)])
  refine ⟨_,(hasDerivAt_id' (j.Y q)).pow 2,?_⟩
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hs (j.Ynn hi)]

end Jump
end Zolotarev.Schulz
