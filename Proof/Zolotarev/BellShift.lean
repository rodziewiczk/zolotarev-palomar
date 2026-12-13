module

public import Proof.Zolotarev.BellRemainder

@[expose] public section

/-!
Averaging the Taylor error over any centered, square-integrable
shift with the indicated variance bound.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ}

lemma Bell.continuous (hf : Bell F) : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt

lemma Bell.cont_error (hf : Bell F) (r v : ℝ) :
    Continuous (fun z : ℝ × ℝ => bellError F r v z.1 z.2) := by
  have hh := hf.continuous
  unfold bellError remain smooth gradient curve damping
  fun_prop

lemma Bell.int_error (hf : Bell F) (ha : Measurable a) (hv : 0 < v) (r u : ℝ) :
    Integrable (fun ω => bellError F r v (a ω) u) μ :=
  (integrable_const (|u|^3/6)).mono' (((hf.cont_error r v).measurable.comp
    (ha.prodMk measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs]
      exact hf.error_abs hv r _ _))

lemma mean_bellLoss (ha : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0) (m r u : ℝ) :
    Integrable (fun ω => bellLoss m r (a ω) u) μ ∧
    (∫ ω, bellLoss m r (a ω) u ∂μ) =
      -u^3/6+(u^3/6)*(3/(2*m^2))*((∫ ω, a ω^2 ∂μ)+r^2+r*u/2+u^2/10) := by
  have he (ω : Ω) : bellLoss m r (a ω) u =
      -u^3/6+(u^3/6)*(3/(2*m^2))*
        (a ω^2+(-2*r-u/2)*a ω+(r^2+r*u/2+u^2/10)) := by
    unfold bellLoss
    ring
  have hi := (ha.integrable (by norm_num)).const_mul (-2*r-u/2)
  have hj : Integrable (fun ω => a ω^2+(-2*r-u/2)*a ω) μ := ha.integrable_sq.add hi
  have hk : Integrable (fun ω => a ω^2+(-2*r-u/2)*a ω+(r^2+r*u/2+u^2/10)) μ :=
    hj.add (integrable_const _)
  simp_rw [he]
  refine ⟨(integrable_const _).add (hk.const_mul _),?_⟩
  rw [integral_add (integrable_const _) (hk.const_mul _),integral_const_mul,
    integral_add hj (integrable_const _),integral_add ha.integrable_sq hi,
    integral_const_mul,hc,integral_const,probReal_univ,one_smul,integral_const,probReal_univ,one_smul]
  ring

theorem Bell.negative_error (hf : Bell F) (ha : Measurable a) (hi : MemLp a 2 μ)
    (hc : (∫ ω, a ω ∂μ)=0) (hs : (∫ ω, a ω^2 ∂μ) ≤ S)
    (hm : 0 < m) (hv : m^2 ≤ v) (hr : r ∈ Icc (-R) (max 0 (R-1))) (hR : 2/5 ≤ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hgain : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)) :
    (∫ ω, bellError F r v (a ω) (-u) ∂μ) ≤ -(2/5)*(u^3/6) := by
  obtain ⟨hj,he⟩ := mean_bellLoss hi hc m r u
  have hb := integral_mono (hf.int_error ha (lt_of_lt_of_le (by positivity) hv) r (-u))
    hj (fun ω => hf.error_neg hm hv hu.1 r (a ω))
  rw [he] at hb
  have hw : (∫ ω, a ω^2 ∂μ)+r^2+r*u/2+u^2/10 ≤ R^2+S := by
    linarith [shift_loss hr hR hu]
  have hu' := hu.1
  refine hb.trans ?_
  linear_combination
    mul_le_mul_of_nonneg_left hw (show 0 ≤ (u^3/6)*(3/(2*m^2)) by positivity) +
    mul_le_mul_of_nonneg_right hgain (show 0 ≤ u^3/6 by positivity)

end Zolotarev.Cut
