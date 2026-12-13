module

public import Proof.Zolotarev.Path

@[expose] public section

/-!
Arbitrary independent columns on a probability space.
Independence is imposed only between columns, not within a column.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory ProbabilityTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Columns n Ω} {s₀ s₁ : ℝ}

structure Hyp (μ : Measure Ω) (U : Columns n Ω) (s₀ s₁ : ℝ) : Prop where
  indep : iIndepFun U μ
  meas : ∀ i, Measurable (U i)
  lp0 : ∀ i, MemLp (fun ω => (U i ω).1) 2 μ
  lp1 : ∀ i, MemLp (fun ω => (U i ω).2) 2 μ
  mean0 : ∀ i, ∫ ω, (U i ω).1 ∂μ = 0
  mean1 : ∀ i, ∫ ω, (U i ω).2 ∂μ = 0
  sq0 : ∀ i, ∫ ω, (U i ω).1 ^ 2 ∂μ = s₀
  sq1 : ∀ i, ∫ ω, (U i ω).2 ^ 2 ∂μ = s₁

lemma measurable_pick (j : ℕ) (i : Fin n) : Measurable (pick j i) := by
  unfold pick
  by_cases h : i.val < j
  · simpa [h] using (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  · simpa [h] using (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))

lemma measurable_gate (η t : ℝ) (i : Fin n) : Measurable (gate η t i) :=
  Measurable.ite (measurableSet_le (measurable_const.add measurable_id)
    measurable_const) measurable_const measurable_const

lemma independent_omission (h : iIndepFun U μ) (hm : ∀ i, Measurable (U i)) (i : Fin n) :
    IndepFun (A U i) (U i) μ := by
  let S := Finset.univ.erase i
  let G : (S → ℝ × ℝ) → ℝ := fun x => ∑ k : S, pick i.val k.val (x k)
  let H : (({i} : Finset (Fin n)) → ℝ × ℝ) → ℝ × ℝ := fun x => x ⟨i, by simp⟩
  have hd : Disjoint S {i} := by simp [S]
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun k _ =>
    (measurable_pick _ _).comp (measurable_pi_apply k))
  have hH : Measurable H := measurable_pi_apply _
  have e : A U i = G ∘ (fun (ω : Ω) (k : S) => U k.val ω) := by
    funext ω
    exact Finset.sum_subtype S (fun k => Iff.rfl) (fun k => pick i.val k (U k ω))
  rw [e]
  exact (h.indepFun_finset S {i} hd hm).comp hG hH

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

lemma measA (i : Fin n) : Measurable (A U i) := by
  exact Finset.measurable_fun_sum _ (fun k _ => (measurable_pick _ _).comp (h.meas k))

lemma measI (η t : ℝ) (i : Fin n) : Measurable (I U η t i) :=
  (measurable_gate _ _ _).comp (h.measA i)

lemma measD (η : ℝ) (i : Fin n) : Measurable (D U η i) :=
  measurable_const.add (h.measA i)

lemma independent_A (i : Fin n) : IndepFun (A U i) (U i) μ :=
  independent_omission h.indep h.meas i

lemma independent_D (η : ℝ) (i : Fin n) : IndepFun (D U η i) (U i) μ :=
  (h.independent_A i).comp (measurable_const.add measurable_id) measurable_id

lemma lp_pick (j : ℕ) (i : Fin n) : MemLp (fun ω => pick j i (U i ω)) 2 μ := by
  by_cases hji : i.val < j
  · simpa [pick,hji] using h.lp1 i
  · simpa [pick,hji] using h.lp0 i

lemma lp_A (i : Fin n) : MemLp (A U i) 2 μ :=
  memLp_finsetSum _ (fun k _ => h.lp_pick _ k)

lemma lp_W (j : ℕ) : MemLp (W U j) 2 μ :=
  memLp_finsetSum _ (fun k _ => h.lp_pick _ k)

lemma factor (i : Fin n) {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ ω, f (A U i ω) * g (U i ω) ∂μ) =
      (∫ ω, f (A U i ω) ∂μ) * ∫ ω, g (U i ω) ∂μ :=
  ((h.independent_A i).comp hf hg).integral_mul_eq_mul_integral
    (hf.comp (h.measA i)).aestronglyMeasurable (hg.comp (h.meas i)).aestronglyMeasurable

lemma int_mul (i : Fin n) {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun ω => f (A U i ω)) μ)
    (hj : Integrable (fun ω => g (U i ω)) μ) :
    Integrable (fun ω => f (A U i ω) * g (U i ω)) μ :=
  ((h.independent_A i).comp hf hg).integrable_mul hi hj

end Hyp
end Zolotarev.Cut
