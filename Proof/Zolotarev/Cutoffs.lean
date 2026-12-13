module

public import Proof.Zolotarev.Scale

@[expose] public section

/-!
Verification of the three scales used in the phase localization.
The cutoff may depend on the law. Each band estimate only sees the
resulting bound on its scale.
-/

noncomputable section
namespace Zolotarev.Frequency

open MeasureTheory Match Phase Set
open scoped Real

structure Valid (μ : Measure ℝ) (lam : ℝ) : Prop where
  lam_lt : lam < 1
  lam_nn : 0 ≤ lam
  binary_le : B μ ≤ cutoff μ lam
  sides : 2*max (p μ) (q μ)/m μ ≤ cutoff μ lam
  length : 5*costScale μ lam ≤ π * cutoff μ lam

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma bounds_valid {lam A P D : ℝ} (hlam : lam ∈ Ico (0:ℝ) 1)
    (hA : 0 < A) (ha : A ≤ m μ) (hp : max (p μ) (q μ) ≤ P) (hd : costScale μ lam ≤ D)
    (hs : (1-lam)*P ≤ A^2) (hz : 5*D*(1-lam) ≤ 3.14*2*A) : Valid μ lam := by
  have hm' := hm.m_pos
  have hl := sub_pos.mpr hlam.2
  have hD := scale_pos hm hlam.1
  have hc : 0 < cutoff μ lam := by unfold cutoff; positivity
  have hh : 5*costScale μ lam ≤ π * cutoff μ lam := by
    refine le_trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 5))
      (le_trans ?_ (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hc.le))
    unfold cutoff
    field_simp
    linarith
  refine ⟨hlam.2,hlam.1,?_,?_,hh⟩
  · have h₁ : B μ ≤ period μ := by linarith [binary_period hm,hm.r_pos]
    have h₂ : period μ ≤ costScale μ lam :=
      le_add_of_nonneg_right (mul_nonneg hlam.1 hm.excess_nonneg)
    have h₃ : π * cutoff μ lam ≤ 5 * cutoff μ lam :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hc.le
    linarith
  · have hu := (mul_le_mul_of_nonneg_left hp hl.le).trans (hs.trans
      (pow_le_pow_left₀ hA.le ha 2))
    unfold cutoff
    field_simp
    linarith

include hm in
theorem first_scale (hp : p μ ∈ Icc (0.14:ℝ) 0.86) (hρ : ρ μ ≤ 2.13) :
    Valid μ 0.94 ∧ costScale μ 0.94 ≤ 3.13 := by
  have hd : costScale μ 0.94 ≤ 3.13 := by
    have hh := hm.excess_nonneg
    unfold costScale excess at *
    linarith [binary_period hm,radius_le hm]
  have ha : 0.234 ≤ m μ := by
    have hh : 1/2 ≤ B μ*r μ := by
      rw [binary_identity hm]
      nlinarith [congrArg (fun x : ℝ => x^2) hm.p_add_q,sq_nonneg (p μ-q μ)]
    linarith [third_lower hm,mul_le_mul_of_nonneg_left hρ hm.m_pos.le]
  have hq : max (p μ) (q μ) ≤ 0.86 :=
    max_le hp.2 (by linarith [hm.p_add_q,hp.1])
  exact ⟨bounds_valid hm (by norm_num) (by norm_num) ha hq hd (by norm_num) (by norm_num),hd⟩

include hm in
lemma free_region (hp : p μ ∈ Icc (0.34:ℝ) 0.48) :
    0.4736 ≤ r μ ∧ period μ ≤ 2.112 ∧ max (p μ) (q μ) ≤ 0.66 := by
  have he : 0.34*0.66 ≤ r μ^2 := by
    rw [hm.r_sq,show q μ = 1-p μ by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hl : 0.4736 ≤ r μ := by nlinarith [hm.r_pos]
  refine ⟨hl,?_,max_le (by linarith [hp.2]) (by linarith [hm.p_add_q,hp.1])⟩
  rw [period,div_le_iff₀ hm.r_pos]
  linarith

include hm in
theorem second_scale (hp : p μ ∈ Icc (0.34:ℝ) 0.48) (hδ : excess μ ≤ 0.15) :
    Valid μ 0.77 ∧ costScale μ 0.77 ≤ 2.23 := by
  obtain ⟨hr,hl,hq⟩ := free_region hm hp
  have hd : costScale μ 0.77 ≤ 2.23 := by unfold costScale; linarith
  have ha : 0.411 ≤ m μ := by
    refine le_trans ?_ (mean_lower hm)
    rw [le_div_iff₀ (by linarith [hm.excess_nonneg] : 0 < 1+excess μ)]
    linarith
  exact ⟨bounds_valid hm (by norm_num) (by norm_num) ha hq hd (by norm_num) (by norm_num),hd⟩

include hm in
theorem final_scale (hp : p μ ∈ Icc (0.34:ℝ) 0.48) (hδ : excess μ ≤ 0.06) :
    Valid μ 0.74 ∧ costScale μ 0.74 ≤ period μ + 0.045 := by
  obtain ⟨hr,hl,hq⟩ := free_region hm hp
  have hd : costScale μ 0.74 ≤ 2.157 := by unfold costScale; linarith
  have ha : 0.4467 ≤ m μ := by
    refine le_trans ?_ (mean_lower hm)
    rw [le_div_iff₀ (by linarith [hm.excess_nonneg] : 0 < 1+excess μ)]
    linarith
  refine ⟨bounds_valid hm (by norm_num) (by norm_num) ha hq hd (by norm_num) (by norm_num),?_⟩
  unfold costScale
  linarith

include hm in
theorem Valid.bands {lam t : ℝ} (h : Valid μ lam) (ht : 0 ≤ t) :
    (t * costScale μ lam ≤ π →
      ‖charFun μ t‖ ≤ Real.sqrt (1 - 2*(1 - Real.cos (t*costScale μ lam))/(costScale μ lam)^2)
        + excess μ*t^3/6) ∧
    (π ≤ t * costScale μ lam →
      ‖charFun μ t‖^2 ≤ 1 - t^2*(1-t*costScale μ lam/5)) ∧
    (t * costScale μ lam ∈ Icc (1.28*π) (2*π) →
      ‖charFun μ t‖ ≤ Real.sqrt (1 - 2*(1 - Real.cos (t*costScale μ lam))/(costScale μ lam)^2)) := by
  have he : period μ + (1-2*m μ/cutoff μ lam)*excess μ ≤ costScale μ lam := by
    rw [cutoff_identity hm h.lam_lt]
    exact le_rfl
  have hz (x : ℝ) (hx : x*π ≤ t * costScale μ lam) : 5*x ≤ t * cutoff μ lam := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith [mul_le_mul_of_nonneg_left h.length ht]
  refine ⟨fun h₀ => low hm ht (by linarith [Real.pi_pos])
    (le_add_of_nonneg_right (mul_nonneg h.lam_nn hm.excess_nonneg)),?_,?_⟩
  · intro h₀
    exact linear_bound hm h.binary_le h.sides he ht (by linarith [hz 1 (by linarith)])
  · intro h₀
    exact high hm h.binary_le h.sides he ht ⟨by linarith [h₀.1,Real.pi_gt_d2],h₀.2⟩
      (by linarith [hz _ h₀.1,Real.pi_lt_d2])

end Zolotarev.Frequency
