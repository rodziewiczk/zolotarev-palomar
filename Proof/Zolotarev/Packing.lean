module

public import Proof.Zolotarev.Displacement
public import Proof.Zolotarev.Product

@[expose] public section

/-!
Interval packing for omitted switches. Any coupling whose designated
two-sided event has probability at least 1/K suffices.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {n : ℕ} {Ω : Type*} {U : Columns n Ω} {η x d a b K : ℝ} {ω : Ω}

def window (x d u : ℝ) : ℝ := if u ∈ Ioc x (x+d) then 1 else 0

def safe (a b : ℝ) (u : ℝ × ℝ) : ℝ := if u.1 ≤ a ∧ -b ≤ u.2 then 1 else 0

lemma measurable_window (x d : ℝ) : Measurable (window x d) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

lemma measurable_safe (a b : ℝ) : Measurable (safe a b) :=
  Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const

lemma window_bound (x d u : ℝ) : ‖window x d u‖ ≤ 1 := by
  unfold window
  split <;> simp

lemma window_nonneg (x d u : ℝ) : 0 ≤ window x d u := by
  unfold window
  split <;> simp

lemma protected_window (hd : a+b=1-d) (i : Fin n)
    (hi : window x d (D U η i ω) * safe a b (U i ω) ≠ 0) :
    T U i.val ω ≤ x+d-η+a ∧ x+d-η+a < T U (i.val+1) ω := by
  have hw : D U η i ω ∈ Ioc x (x+d) := by
    by_contra hn
    simp [window,hn] at hi
  have hs : (U i ω).1 ≤ a ∧ -b ≤ (U i ω).2 := by
    by_contra hn
    simp [safe,hn] at hi
  unfold T
  rw [W_left,W_right]
  unfold D at hw
  push_cast
  constructor <;> linarith [hw.1,hw.2,hs.1,hs.2]

theorem disjoint_windows (ho : Ordered U η ω) (hd : a+b=1-d) (x : ℝ) :
    ∑ i, window x d (D U η i ω) * safe a b (U i ω) ≤ 1 := by
  by_cases hh : ∃ i, window x d (D U η i ω) * safe a b (U i ω) ≠ 0
  · obtain ⟨i,hi⟩ := hh
    rw [Finset.sum_eq_single i]
    · unfold window safe
      split_ifs <;> norm_num
    · intro j _ hj
      by_contra hn
      have ha := protected_window hd i hi
      have hb := protected_window hd j hn
      rcases lt_or_gt_of_ne hj with hl|hl
      · exact not_lt_of_ge (T_mono ho hl) (ha.1.trans_lt hb.2)
      · exact not_lt_of_ge (T_mono ho hl) (hb.1.trans_lt ha.2)
    · simp
  · push Not at hh
    simp [hh]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s₀ s₁ : ℝ}

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

omit [IsProbabilityMeasure μ] in
lemma factor_D (η : ℝ) (i : Fin n) {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ ω, f (D U η i ω) * g (U i ω) ∂μ) =
      (∫ ω, f (D U η i ω) ∂μ) * ∫ ω, g (U i ω) ∂μ :=
  ((h.independent_D η i).comp hf hg).integral_mul_eq_mul_integral
    (hf.comp (h.measD η i)).aestronglyMeasurable (hg.comp (h.meas i)).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
lemma int_window_mul (η x d : ℝ) (i : Fin n) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω => window x d (D U η i ω) * f ω) μ :=
  hf.bdd_mul ((measurable_window x d).comp (h.measD η i)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => window_bound _ _ _))

lemma int_safe (a b : ℝ) (i : Fin n) : Integrable (fun ω => safe a b (U i ω)) μ := by
  refine (integrable_const 1).mono' ((measurable_safe a b).comp
    (h.meas i)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ω => by unfold safe; split <;> simp)

theorem packing (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hd : a+b=1-d) (hK : 0 < K)
    (hs : ∀ i, 1 ≤ K*(∫ ω, safe a b (U i ω) ∂μ)) (x : ℝ) :
    ∑ i, (∫ ω, window x d (D U η i ω) ∂μ) ≤ K := by
  have hi (i : Fin n) := h.int_window_mul η x d i (h.int_safe a b i)
  have he : (∫ ω, ∑ i, window x d (D U η i ω) * safe a b (U i ω) ∂μ) ≤ 1 := by
    simpa using integral_mono_ae (integrable_finsetSum Finset.univ (fun i _ => hi i))
      (integrable_const 1) (ho.mono fun ω hω => disjoint_windows hω hd x)
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  have hu := mul_le_mul_of_nonneg_left he hK.le
  rw [mul_one,Finset.mul_sum] at hu
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro i _
  rw [h.factor_D η i (measurable_window x d) (measurable_safe a b),mul_left_comm]
  exact le_mul_of_one_le_right (integral_nonneg (fun _ => window_nonneg _ _ _)) (hs i)

end Hyp
end Zolotarev.Cut
