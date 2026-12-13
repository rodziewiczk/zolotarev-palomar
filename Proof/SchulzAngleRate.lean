module

public import Proof.SchulzAngle

@[expose] public section

/-! The half-angle Jacobian and the likelihood derivative. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma X_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt j.X (d (j.X p)/(4*(p*(1-p)))) p := by
  have hc := j.C_pos hp
  have h₁ := (j.inside hp).1
  have h₂ := sub_pos.mpr hp.2
  convert (j.Y_deriv hp).div (((j.C_deriv hp).add_const 1).const_mul 2)
    (by change 2*(j.C p+1) ≠ 0;positivity) using 1
  · rfl
  · field_simp
    linarith only [j.C_sq hp,congrArg (fun z => z*(j.C p+1)) (j.d_shape hp)]

lemma X_mono : StrictMonoOn j.X (Ico j.s 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun p hp => (j.X_deriv hp).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  intro p hp
  have hi := Ioo_subset_Ico_self hp
  rw [(j.X_deriv hi).deriv]
  exact div_pos (dp (j.X_mem hi)) (mul_pos (by norm_num) (j.pq_pos hi))

lemma arc_rate (hp : p ∈ Ioo j.s 1) :
    HasDerivAt (fun q => j.t q^2)
      (8*j.X p/(arc j.r (j.X p)*(p*(1-p)))) p := by
  have hi := Ioo_subset_Ico_self hp
  have hs := j.scale_pos hi
  have hd := dp (j.X_mem hi)
  have he := (j.inside hi).1
  have hf := sub_pos.mpr hi.2
  convert j.t2_deriv hp using 1
  rw [← j.scale_shape hi]
  field_simp
  linarith only [j.Y_shape hi]

lemma arc_lower {f : ℝ → ℝ} (hp : p ∈ Ico j.s 1)
    (h₀ : f 0 = 0) (hc : Continuous f)
    (hd : ∀ x ∈ Ioo (0:ℝ) (j.X p), ∃ g : ℝ, HasDerivAt f g x ∧
      g*d x*arc j.r x ≤ 32*x) :
    f (j.X p) ≤ j.t p^2 := by
  apply sub_nonneg.mp
  apply j.by_rate (f := fun q => j.t q^2-f (j.X q)) hp
  · simp [j.X_zero,j.t_zero,h₀]
  · intro q hq
    have hi : q ∈ Ico j.s 1 := ⟨hq.1,hq.2.trans_lt hp.2⟩
    exact (j.t2_cont hi).sub (hc.continuousAt.comp (j.X_deriv hi).continuousAt)
  intro q hq
  have hh : q ∈ Ioo j.s 1 := ⟨hq.1,hq.2.trans hp.2⟩
  have hi := Ioo_subset_Ico_self hh
  obtain ⟨g,hg,he⟩ := hd (j.X q) ⟨j.Xp hh,j.X_mono hi hp hq.2⟩
  refine ⟨_,(j.arc_rate hh).sub (hg.comp q (j.X_deriv hi)),sub_nonneg.mpr ?_⟩
  have ha := arc_pos (j.X_mem hi) j.r_bounds.2.le
  have h₁ := (j.inside hi).1
  have h₂ := sub_pos.mpr hi.2
  field_simp
  linarith only [he]

end Jump
end Zolotarev.Schulz
