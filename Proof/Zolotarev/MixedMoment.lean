module

public import Proof.Zolotarev.Displacement

@[expose] public section

/-!
The mixed stopped moment and the displacement square estimate. The
fixed reference index need not be a nearest integer for either identity.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η : ℝ} {k : ℕ}

def middle (U : Columns n Ω) (η t : ℝ) (k : ℕ) (ω : Ω) :=
  ∑ i, diff U η t k i ω * A U i ω

def mixed (U : Columns n Ω) (η t : ℝ) (ω : Ω) :=
  (L U η t ω:ℝ) * stopped U η t ω

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

omit [IsProbabilityMeasure μ] in
lemma mean_pick (j : ℕ) (i : Fin n) : (∫ ω, pick j i (U i ω) ∂μ) = 0 := by
  by_cases hh : i.val < j
  · simpa only [pick,ite_eq_left hh] using h.mean1 i
  · simpa only [pick,ite_eq_right hh] using h.mean0 i

lemma mean_A (i : Fin n) : (∫ ω, A U i ω ∂μ) = 0 := by
  unfold A
  rw [integral_finsetSum _ (fun j _ => (h.lp_pick _ j).integrable (by norm_num))]
  exact Finset.sum_eq_zero (fun j _ => h.mean_pick _ j)

lemma int_diffA (η t : ℝ) (k : ℕ) (i : Fin n) :
    Integrable (fun ω => diff U η t k i ω * A U i ω) μ := by
  simp only [diff,sub_mul]
  exact (h.int_IA η t i).sub (((h.lp_A i).integrable (by norm_num)).const_mul _)

lemma int_middle (η t : ℝ) (k : ℕ) : Integrable (middle U η t k) μ :=
  integrable_finsetSum Finset.univ (fun i _ => h.int_diffA η t k i)

lemma mean_middle (η t : ℝ) (k : ℕ) :
    (∫ ω, middle U η t k ω ∂μ) = ∑ i, ∫ ω, I U η t i ω * A U i ω ∂μ := by
  unfold middle
  rw [integral_finsetSum _ (fun i _ => h.int_diffA η t k i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diff,sub_mul]
  rw [integral_sub (h.int_IA η t i) (((h.lp_A i).integrable (by norm_num)).const_mul _),
    integral_const_mul,h.mean_A,mul_zero,sub_zero]

lemma int_mixed (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    Integrable (mixed U η t) μ :=
  (h.int_stopped ho t).bdd_mul (h.int_L η t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => (show ‖(L U η t ω:ℝ)‖ ≤ (n:ℝ) by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast L_le U η t ω)))

theorem mixed_identity (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) (k : ℕ) :
    (∫ ω, middle U η t k ω ∂μ) = ∫ ω, mixed U η t ω ∂μ := by
  let f (i : Fin n) (ω : Ω) :=
    I U η t i ω * A U i ω + I U η t i ω * (U i ω).2 +
      i.val * (I U η t i ω * jump (U i ω))
  have hi (i : Fin n) : Integrable (f i) μ :=
    ((h.int_IA η t i).add (h.int_I_mul η t i (h.int1 i))).add
      ((h.int_I_mul η t i (h.int_jump i)).const_mul _)
  have he : mixed U η t =ᵐ[μ] fun ω => ∑ i, f i ω := by
    filter_upwards [ho] with ω hω
    have hh := telescope hω t (fun j => (j:ℝ) * W U j ω)
    rw [Nat.cast_zero,zero_mul,zero_add] at hh
    refine hh.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [W_left,W_right]
    unfold f jump
    push_cast
    ring
  rw [h.mean_middle,integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (∫ ω, I U η t i ω * (U i ω).2 ∂μ) = 0 :=
    (h.factor i (measurable_gate η t i) measurable_snd).trans
      (by rw [h.mean1,mul_zero])
  have hj : Integrable (fun ω => I U η t i ω * A U i ω + I U η t i ω * (U i ω).2) μ :=
    (h.int_IA η t i).add (h.int_I_mul η t i (h.int1 i))
  unfold f
  rw [integral_add hj ((h.int_I_mul η t i (h.int_jump i)).const_mul _),
    integral_add (h.int_IA η t i) (h.int_I_mul η t i (h.int1 i)),
    integral_const_mul,h.mean_I_jump,hh,mul_zero,add_zero,add_zero]

end Hyp
end Zolotarev.Cut
