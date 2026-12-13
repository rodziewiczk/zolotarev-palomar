module

public import Proof.Zolotarev.Rounding

@[expose] public section

/-!
Preservation of the deterministic variance by independent rounding,
and a bound on the number of switches from the randomized reference.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory MeasureTheory.Measure Set

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η γ : ℝ} {k : ℕ}

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

omit [IsProbabilityMeasure μ] in
lemma measW (j : ℕ) : Measurable (W U j) :=
  Finset.measurable_fun_sum _ (fun i _ => (measurable_pick _ _).comp (h.meas i))

omit [IsProbabilityMeasure μ] in
lemma measL (η t : ℝ) : Measurable (fun ω => (L U η t ω:ℝ)) := by
  simp_rw [L_sum]
  exact Finset.measurable_fun_sum _ (fun i _ => h.measI η t i)

lemma mean_W (j : ℕ) : (∫ ω, W U j ω ∂μ) = 0 := by
  unfold W
  rw [integral_finsetSum _ (fun i _ => (h.lp_pick _ i).integrable (by norm_num))]
  exact Finset.sum_eq_zero (fun i _ => h.mean_pick _ i)

lemma sq_W (hk : k ≤ n) : (∫ ω, W U k ω ^ 2 ∂μ) = n*s₀ + k*(s₁-s₀) := by
  induction k with
  | zero => simp [h.sq_start]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hc : Integrable (fun ω => A U i ω * jump (U i ω)) μ :=
      h.int_mul i measurable_id measurable_jump ((h.lp_A i).integrable (by norm_num)) (h.int_jump i)
    have hz : (∫ ω, A U i ω * jump (U i ω) ∂μ) = 0 :=
      (h.factor i measurable_id measurable_jump).trans (by rw [h.mean_jump,mul_zero])
    have he (ω : Ω) : W U (k+1) ω ^ 2 - W U k ω ^ 2 =
        swing (U i ω) + 2*(A U i ω * jump (U i ω)) := by
      change W U (i.val+1) ω ^ 2 - W U i.val ω ^ 2 = _
      rw [W_right,W_left]
      unfold swing jump
      ring
    have hh := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall he)
    rw [integral_sub (h.lp_W _).integrable_sq (h.lp_W _).integrable_sq,
      integral_add (h.int_swing i) (hc.const_mul _),integral_const_mul,
      hz,h.mean_swing,ih (by omega)] at hh
    push_cast
    linarith

theorem rounded_center (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    (∫ z, W U z.1 z.2 ∂(rounded k γ).prod μ) = 0 := by
  rw [rounded_product k hγ (f := fun z => W U z.1 z.2) h.measW
    (fun j => (h.lp_W j).integrable (by norm_num)),mix]
  simp [h.mean_W]

theorem rounded_variance (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1) {p : ℝ}
    (hp : (k:ℝ)+γ=n*p) :
    (∫ z, W U z.1 z.2 ^ 2 ∂(rounded k γ).prod μ) = n*((1-p)*s₀+p*s₁) := by
  rw [rounded_product k hγ (f := fun z => W U z.1 z.2 ^ 2)
    (fun j => (h.measW j).pow_const _) (fun j => (h.lp_W j).integrable_sq),
    mix,h.sq_W hk.le,h.sq_W hk]
  push_cast
  linear_combination (s₁-s₀) * hp

theorem switch_count (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hk : k < n)
    (hγ : γ ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (∫ z, ∑ i, |diff U η t z.1 i z.2| ∂(rounded k γ).prod μ) =
    ∫ ω, |(L U η t ω:ℝ)-(k+γ)| ∂μ := by
  let _ := prob_rounded k hγ
  rw [← rounded_distance k hγ (f := L U η t) (h.measL η t) (h.int_L η t)]
  have he : ∀ᵐ j ∂rounded k γ, j ≤ n := by
    simp only [rounded,ae_add_measure_iff]
    exact ⟨ae_smul_measure (by simpa using hk.le) _,ae_smul_measure (by simpa using hk) _⟩
  apply integral_congr_ae
  filter_upwards [quasiMeasurePreserving_fst.ae he,quasiMeasurePreserving_snd.ae ho] with z hj hz
  exact sum_abs_diff hz hj t

theorem mean_switch_count (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hk : k < n)
    (hγ : γ ∈ Icc (0:ℝ) 1) {t p V R : ℝ} (hp : (k:ℝ)+γ=n*p)
    (ht : t+1/2-η ∈ Icc (0:ℝ) n) (hv : varianceAt U μ η t ≤ V)
    (hR : 0 < R) (hz : |t+1/2-η-n*p| ≤ R) :
    (∫ z, ∑ i, |diff U η t z.1 i z.2| ∂(rounded k γ).prod μ) ≤
      Real.sqrt (1/4+V) + Real.sqrt (V+R^2) := by
  rw [h.switch_count ho hk hγ,hp]
  exact h.mean_distance ho ht hv hR hz

end Hyp
end Zolotarev.Cut
