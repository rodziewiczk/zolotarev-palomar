module

public import Proof.ThreeFirst
public import Proof.FourFirst

@[expose] public section

/-! The sloping side in the four-summand test pays for the smaller
mean when the negative second moment falls below 0.324. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

def Side (μ : Measure ℝ) :=
  p μ ∈ Icc (0.31:ℝ) 0.495 ∧ excess μ ≤ 0.11 ∧
  (p μ ≤ 0.324 → excess μ ≤ 0.09)

omit [IsProbabilityMeasure μ] in
lemma side_three (h : Three.FirstWindow μ H) : Side μ := by
  obtain ⟨hp,_,he⟩ := h
  exact ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,by linarith,fun _ => by linarith⟩

omit [IsProbabilityMeasure μ] in
lemma side_four (h : Four.FirstWindow μ H) : Side μ :=
  ⟨h.1,h.2.2⟩

variable (hm : Standard μ)

include hm in
lemma cutoff_short (h : Side μ) :
    B μ ≤ cutoff μ 0.74 ∧ 2*max (p μ) (q μ)/m μ ≤ cutoff μ 0.74 ∧
      3/2 ≤ r μ * cutoff μ 0.74 := by
  obtain ⟨hp,hd,hs⟩ := h
  rcases le_total 0.324 (p μ) with he|he
  · have hv : 0.324*0.676 ≤ r μ^2 := by
      rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
      nlinarith [hp.2]
    have hu : max (p μ) (q μ) ≤ 0.676 :=
      max_le (by linarith [hp.2]) (by linarith [hm.p_add_q])
    have hn := hm.excess_nonneg
    refine cutoff_criterion hm (by norm_num) (by norm_num) ?_ (by linarith)
    apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1-0.74)).trans
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+excess μ by positivity)
      (show 1+excess μ ≤ 1.11 by linarith) 2]
  · have hv : 0.31*0.69 ≤ r μ^2 := by
      rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
      nlinarith [hp.1]
    have hu : max (p μ) (q μ) ≤ 0.69 :=
      max_le (by linarith [hp.2]) (by linarith [hm.p_add_q,hp.1])
    have hn := hm.excess_nonneg
    have hh := hs he
    refine cutoff_criterion hm (by norm_num) (by norm_num) ?_ (by linarith)
    apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1-0.74)).trans
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+excess μ by positivity)
      (show 1+excess μ ≤ 1.09 by linarith) 2]

include hm in
theorem high_short (h : Side μ)
    {y : ℝ} (hy : y ∈ Icc (4*π/3) (2*π)) :
    ‖charFun μ (y*r μ)‖^2 ≤ ‖charFun (binary μ) (y*r μ)‖^2 +
      excess μ * (2*0.74*r μ^3*(2-2*Real.cos y-y*Real.sin y)) := by
  obtain ⟨hb,hR,hr⟩ := cutoff_short hm h
  have hv := hm.r_pos
  have h₀ : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hh : 2*π ≤ y*r μ*cutoff μ 0.74 := by
    linarith [mul_le_mul_of_nonneg_left hr h₀.le,hy.1]
  have he := tangent_bound hm hb hR (le_refl _) (by positivity)
    (show y ∈ Icc (4:ℝ) (2*π) from ⟨by linarith [hy.1,Real.pi_gt_d2],hy.2⟩) hh
  rw [cutoff_identity hm (by norm_num)] at he
  rw [binary_square hm,show y*r μ*period μ = y by unfold period; field_simp]
  apply he.trans
  unfold kernel tilt period
  exact le_of_eq (by field_simp; ring)

include hm in
theorem estimates (h : Side μ) :
    Estimates lower upper (F μ) (G μ) (T μ) (L μ) (excess μ) := by
  have hr := hm.r_pos
  have hh (s : ℝ) (hs : 0 ≤ s) : ‖G μ s-F μ s‖ ≤ excess μ*T μ s := by
    have hc := hm.charFun_bound (y s*r μ)
    rw [abs_of_nonneg (show 0 ≤ y s*r μ by unfold y; positivity)] at hc
    exact hc.trans (le_of_eq (by unfold T; ring))
  constructor
  · unfold lower lowInterval
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hx : 0 ≤ s := hs.1
    exact ⟨by unfold T y; positivity,hh s hx⟩
  · unfold upper highInterval
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hy : y s ∈ Set.Icc (4*π/3) (2*π) := by
      unfold y
      constructor <;> nlinarith [hs.1,hs.2,Real.pi_pos]
    have hs' : 0 ≤ s := by linarith [hs.1]
    have h₀ : 0 ≤ y s := by unfold y; positivity
    have h₁ := sine_sign (x := y s) ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
    refine ⟨?_,hh s hs',high_short hm h hy⟩
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (le_trans (mul_nonpos_of_nonneg_of_nonpos h₀ h₁)
        (by linarith [Real.cos_le_one (y s)])))

end Zolotarev.Short
