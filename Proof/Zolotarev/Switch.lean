module

public import Proof.Zolotarev.Omission

@[expose] public section

/-! First and second moments of the noise at the random cut. -/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory ProbabilityTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Columns n Ω} {s₀ s₁ : ℝ} {η t : ℝ}

def jump (x : ℝ × ℝ) : ℝ := x.2 - x.1

def swing (x : ℝ × ℝ) : ℝ := x.2 ^ 2 - x.1 ^ 2

lemma measurable_jump : Measurable jump := measurable_snd.sub measurable_fst
lemma measurable_swing : Measurable swing := (measurable_snd.pow_const 2).sub
  (measurable_fst.pow_const 2)

omit [MeasurableSpace Ω] in
lemma I_bound (U : Columns n Ω) (η t : ℝ) (i : Fin n) (ω : Ω) :
    ‖I U η t i ω‖ ≤ 1 := by
  unfold I gate
  split <;> simp

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

lemma sq_start : (∫ ω, W U 0 ω ^ 2 ∂μ) = n * s₀ := by
  have hp (i j : Fin n) : Integrable (fun ω => (U i ω).1 * (U j ω).1) μ :=
    (h.lp0 i).integrable_mul (h.lp0 j)
  have he (i j : Fin n) : (∫ ω, (U i ω).1 * (U j ω).1 ∂μ) =
      if i = j then s₀ else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [← sq, h.sq0, ite_true]
    · have hxy : IndepFun (fun ω => (U i ω).1) (fun ω => (U j ω).1) μ :=
        (h.indep.indepFun hij).comp measurable_fst measurable_fst
      have hh := hxy.integral_mul_eq_mul_integral (h.lp0 i).aestronglyMeasurable
        (h.lp0 j).aestronglyMeasurable
      simpa only [Pi.mul_apply, h.mean0, zero_mul, ite_eq_right hij] using hh
  have ha (j : Fin n) : Integrable (fun ω => ∑ i, (U i ω).1 * (U j ω).1) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hp i j)
  have hc (j : Fin n) : (∫ ω, ∑ i, (U i ω).1 * (U j ω).1 ∂μ) = s₀ := by
    rw [integral_finsetSum _ (fun i _ => hp i j)]
    simp [he]
  simp only [W, pick, Nat.not_lt_zero, ite_false, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => ha i)]
  simp [hc]

lemma int_swing (i : Fin n) : Integrable (fun ω => swing (U i ω)) μ :=
  (h.lp1 i).integrable_sq.sub (h.lp0 i).integrable_sq

lemma mean_swing (i : Fin n) : (∫ ω, swing (U i ω) ∂μ) = s₁ - s₀ := by
  unfold swing
  rw [integral_sub (h.lp1 i).integrable_sq (h.lp0 i).integrable_sq, h.sq1, h.sq0]

variable [IsProbabilityMeasure μ]

lemma int0 (i : Fin n) : Integrable (fun ω => (U i ω).1) μ :=
  (h.lp0 i).integrable (by norm_num)

lemma int1 (i : Fin n) : Integrable (fun ω => (U i ω).2) μ :=
  (h.lp1 i).integrable (by norm_num)

lemma int_jump (i : Fin n) : Integrable (fun ω => jump (U i ω)) μ :=
  (h.int1 i).sub (h.int0 i)

lemma mean_jump (i : Fin n) : (∫ ω, jump (U i ω) ∂μ) = 0 := by
  unfold jump
  rw [integral_sub (h.int1 i) (h.int0 i), h.mean1, h.mean0, sub_self]

lemma int_I (η t : ℝ) (i : Fin n) : Integrable (I U η t i) μ := by
  exact (MemLp.of_bound (h.measI η t i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (I_bound U η t i)) (p := 1)).integrable le_rfl

omit [IsProbabilityMeasure μ] in
lemma int_I_mul (η t : ℝ) (i : Fin n) {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun ω => I U η t i ω * g ω) μ :=
  hg.bdd_mul (h.measI η t i).aestronglyMeasurable
    (Filter.Eventually.of_forall (I_bound U η t i))

lemma int_L (η t : ℝ) : Integrable (fun ω => (L U η t ω : ℝ)) μ := by
  simp_rw [L_sum]
  exact integrable_finsetSum Finset.univ (fun i _ => h.int_I η t i)

lemma mean_L (η t : ℝ) : (∫ ω, (L U η t ω : ℝ) ∂μ) =
    ∑ i, ∫ ω, I U η t i ω ∂μ := by
  simp_rw [L_sum]
  exact integral_finsetSum _ (fun i _ => h.int_I η t i)

lemma mean_I_jump (η t : ℝ) (i : Fin n) :
    (∫ ω, I U η t i ω * jump (U i ω) ∂μ) = 0 := by
  unfold I
  rw [h.factor i (measurable_gate η t i) measurable_jump, h.mean_jump, mul_zero]

lemma int_stopped (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    Integrable (stopped U η t) μ := by
  have hi (i : Fin n) : Integrable (fun ω => (U i ω).1 + I U η t i ω * jump (U i ω)) μ :=
    (h.int0 i).add (h.int_I_mul η t i (h.int_jump i))
  refine (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr ?_
  exact ho.mono fun ω hω => (stopped_formula hω t).symm

/-- The selected sum stays centered even though the cut is random. -/
theorem mean_stopped (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    (∫ ω, stopped U η t ω ∂μ) = 0 := by
  have hi (i : Fin n) : Integrable (fun ω => (U i ω).1 + I U η t i ω * jump (U i ω)) μ :=
    (h.int0 i).add (h.int_I_mul η t i (h.int_jump i))
  rw [integral_congr_ae (g := fun ω => ∑ i, ((U i ω).1 + I U η t i ω * jump (U i ω)))
    (ho.mono fun ω hω => stopped_formula hω t), integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_add (h.int0 i) (h.int_I_mul η t i (h.int_jump i)), h.mean0,
    h.mean_I_jump, zero_add]

lemma int_IA (η t : ℝ) (i : Fin n) :
    Integrable (fun ω => I U η t i ω * A U i ω) μ :=
  h.int_I_mul η t i ((h.lp_A i).integrable (by norm_num))

lemma int_cross (η t : ℝ) (i : Fin n) :
    Integrable (fun ω => I U η t i ω * A U i ω * jump (U i ω)) μ :=
  h.int_mul i ((measurable_gate η t i).mul measurable_id) measurable_jump
    (h.int_IA η t i) (h.int_jump i)

lemma mean_cross (η t : ℝ) (i : Fin n) :
    (∫ ω, I U η t i ω * A U i ω * jump (U i ω) ∂μ) = 0 := by
  exact (h.factor i ((measurable_gate η t i).mul measurable_id) measurable_jump).trans
    (by rw [h.mean_jump, mul_zero])

lemma int_sqInc (η t : ℝ) (i : Fin n) : Integrable (sqInc U η t i) μ :=
  (h.int_I_mul η t i (h.int_swing i)).add ((h.int_cross η t i).const_mul 2)

lemma mean_sqInc (η t : ℝ) (i : Fin n) :
    (∫ ω, sqInc U η t i ω ∂μ) = (∫ ω, I U η t i ω ∂μ) * (s₁ - s₀) := by
  change (∫ ω, I U η t i ω * swing (U i ω) +
    2 * (I U η t i ω * A U i ω * jump (U i ω)) ∂μ) = _
  rw [integral_add (h.int_I_mul η t i (h.int_swing i)) ((h.int_cross η t i).const_mul 2),
    integral_const_mul, h.mean_cross, mul_zero, add_zero]
  unfold I
  rw [h.factor i (measurable_gate η t i) measurable_swing, h.mean_swing]

lemma int_stopped_sq (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    Integrable (fun ω => stopped U η t ω ^ 2) μ := by
  refine ((h.lp_W 0).integrable_sq.add (integrable_finsetSum Finset.univ
    (fun i _ => h.int_sqInc η t i))).congr ?_
  exact ho.mono fun ω hω => (stopped_sq_formula hω t).symm

/-- Exact second moment with a correction for the displacement of the cut. -/
theorem second_stopped (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t p : ℝ) :
    (∫ ω, stopped U η t ω ^ 2 ∂μ) = n * ((1-p) * s₀ + p * s₁) +
      (s₁ - s₀) * ((∫ ω, (L U η t ω : ℝ) ∂μ) - n * p) := by
  rw [integral_congr_ae (g := fun ω => W U 0 ω ^ 2 + ∑ i, sqInc U η t i ω)
    (ho.mono fun ω hω => stopped_sq_formula hω t)]
  rw [integral_add (h.lp_W 0).integrable_sq (integrable_finsetSum Finset.univ
      (fun i _ => h.int_sqInc η t i)), h.sq_start,
    integral_finsetSum _ (fun i _ => h.int_sqInc η t i), h.mean_L]
  simp_rw [h.mean_sqInc, ← Finset.sum_mul]
  ring

end Hyp
end Zolotarev.Cut
