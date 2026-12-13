module

public import Proof.Zolotarev.Slices

@[expose] public section

/-!
Overshoot estimate by interval packing. The arbitrary finite tail bound
vanishes by the Archimedean property, for unbounded column laws as well.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η x d a b K : ℝ} {M : ℕ}
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

lemma int_step (η t : ℝ) (i : Fin n) : Integrable (excessStep U η t i) μ := by
  have hd : Integrable (D U η i) μ :=
    (integrable_const _).add ((h.lp_A i).integrable (by norm_num))
  exact h.int_I_mul η t i (((h.int1 i).sub (integrable_const _)).sub
    ((integrable_const _).sub hd)).pos_part

lemma int_overshoot (η t : ℝ) : Integrable (overshoot U η t) μ :=
  integrable_finsetSum Finset.univ (fun i _ => h.int_step η t i)

lemma int_slice (η t d x : ℝ) (i : Fin n) (j : ℕ) :
    Integrable (slice U η t d x i j) μ :=
  h.int_window_mul η (cell t d j) d i (((h.int1 i).sub (integrable_const _)).pos_part)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
lemma slice_mean (hν : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν)
    (η t d x : ℝ) (i : Fin n) (j : ℕ) :
    (∫ ω, slice U η t d x i j ω ∂μ) =
      (∫ ω, window (cell t d j) d (D U η i ω) ∂μ) * ∫ u, slope x j u ∂ν := by
  unfold slice
  rw [← integral_preserved (hν i) (measurable_slope x j)]
  exact h.factor_D η i (measurable_window _ _) ((measurable_slope x j).comp measurable_snd)

omit [IsProbabilityMeasure ν] in
theorem finite_step_mean (hν : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν)
    (hx : 0 < x) (hη : x ≤ η) (hd : 2*x ≤ d) (hM : 0 < M) (t : ℝ) (i : Fin n) :
    (∫ ω, excessStep U η t i ω ∂μ) ≤
      ∑ j ∈ Finset.range M, (∫ ω, window (cell t d j) d (D U η i ω) ∂μ) *
        (∫ u, slope x j u ∂ν) + s₁/(4*(M*d)) := by
  have hi := fun j (_ : j ∈ Finset.range M) => h.int_slice η t d x i j
  have hg := integrable_finsetSum (Finset.range M) hi
  have hv := (h.lp1 i).integrable_sq.div_const (4*(M*d))
  have he := integral_mono (h.int_step η t i) (hg.add hv)
    (fun ω => finite_slices hx hη hd hM t i ω)
  simp only [Pi.add_apply] at he
  rw [integral_add hg hv,integral_finsetSum _ hi,integral_div,h.sq1] at he
  simpa only [h.slice_mean hν] using he

theorem finite_overshoot (hν : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν)
    (hi : Integrable (fun u => u^2) ν) (hx : 0 < x) (hη : x ≤ η) (hd : 2*x ≤ d)
    (hK : 0 < K) (hp : ∀ z, ∑ i, (∫ ω, window z d (D U η i ω) ∂μ) ≤ K)
    (hM : 0 < M) (t : ℝ) :
    (∫ ω, overshoot U η t ω ∂μ) ≤ K * (∫ u, staircase x u ∂ν) + n*(s₁/(4*(M*d))) := by
  unfold overshoot
  rw [integral_finsetSum _ (fun i _ => h.int_step η t i)]
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h.finite_step_mean hν hx hη hd hM t i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_comm] at he
  refine he.trans (add_le_add_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (partial_mean_le hx hi M) hK.le)) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hp _) (integral_nonneg (fun _ => slope_nonneg _ _ _))

theorem overshoot_bound (hν : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν)
    (hi : Integrable (fun u => u^2) ν) (hx : 0 < x) (hη : x ≤ η) (hd : 2*x ≤ d)
    (hK : 0 < K) (hp : ∀ z, ∑ i, (∫ ω, window z d (D U η i ω) ∂μ) ≤ K)
    (t : ℝ) : (∫ ω, overshoot U η t ω ∂μ) ≤ K * (∫ u, staircase x u ∂ν) := by
  by_contra! hbad
  let ε := (∫ ω, overshoot U η t ω ∂μ) - K * (∫ u, staircase x u ∂ν)
  have he : 0 < ε := sub_pos.mpr hbad
  have hd' : 0 < d := by linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max (0:ℝ) (n*s₁/(4*d*ε)))
  have hM' : (0:ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hh : n*(s₁/(4*(M*d))) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hb := (div_lt_iff₀ (show 0 < 4*d*ε by positivity)).mp
      (lt_of_le_of_lt (le_max_right _ _) hM)
    linarith
  have hu := h.finite_overshoot hν hi hx hη hd hK hp (show 0 < M by exact_mod_cast hM') t
  unfold ε at hh
  linarith

theorem overshoot_packed (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (hν : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν)
    (hi : Integrable (fun u => u^2) ν) (hx : 0 < x) (hη : x ≤ η) (hd : 2*x ≤ d)
    (ha : a+b=1-d) (hK : 0 < K) (hs : ∀ i, 1 ≤ K*(∫ ω, safe a b (U i ω) ∂μ))
    (t : ℝ) : (∫ ω, overshoot U η t ω ∂μ) ≤ K * (∫ u, staircase x u ∂ν) :=
  h.overshoot_bound hν hi hx hη hd hK (h.packing ho ha hK hs) t

end Hyp
end Zolotarev.Cut
