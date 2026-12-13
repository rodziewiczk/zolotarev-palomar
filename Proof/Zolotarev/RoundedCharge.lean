module

public import Proof.Zolotarev.SwitchSign

@[expose] public section

/-!
Sharp positive part and controlled damping loss after averaging over
the independent rounded index. The undamped charge is a mixed moment.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η γ : ℝ} {k : ℕ}


def charge (U : Columns n Ω) (μ : Measure Ω) (η t r v : ℝ) (k : ℕ) (γ : ℝ) :=
  ∫ z, bill U η t r v z.1 z.2 ∂(rounded k γ).prod μ

lemma cubic_max {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : d+c ≤ 9/10) :
    d*c ≤ 1/4 ∧ d*c^3 ≤ 7/100 := by
  constructor
  · nlinarith [sq_nonneg (d-c),pow_le_pow_left₀ (add_nonneg hd hc) hu 2]
  · have hh := pow_le_pow_left₀ (add_nonneg hd hc) hu 4
    have hs : (27/256 : ℝ)*(9/10)^4 ≤ 7/100 := by norm_num
    linear_combination
      (27/256 : ℝ)*hh + (1/256 : ℝ)*
        mul_nonneg (sq_nonneg (c-3*d)) (show 0 ≤ 27*c^2+14*c*d+3*d^2 by positivity)
      + hs

lemma average_allowance (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (1/10:ℝ) (9/10)) :
    mix k γ (allowance k γ η) ≤ 1/4 ∧
    mix k γ (fun j => (allowance k γ η j)^3) ≤ 7/100 := by
  simp only [mix,allowance,ite_true,Nat.succ_ne_self,ite_false]
  rcases le_total γ η with h|h
  · simp only [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      zero_pow (show 3 ≠ 0 by decide),mul_zero,zero_add]
    exact cubic_max hγ.1 (sub_nonneg.mpr h) (by linarith [hη.2])
  · simp only [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      zero_pow (show 3 ≠ 0 by decide),mul_zero,add_zero]
    exact cubic_max (sub_nonneg.mpr hγ.2) (sub_nonneg.mpr h) (by linarith [hη.1])

variable {t r v m : ℝ}

lemma measurable_damping (v : ℝ) : Measurable (damping v) :=
  Real.measurable_exp.comp (((measurable_id.pow_const 2).div_const _).neg)

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

omit [IsProbabilityMeasure μ] in
lemma measBill (η t r v : ℝ) (j : ℕ) : Measurable (bill U η t r v j) :=
  Finset.measurable_fun_sum _ (fun i _ =>
    (((h.measI η t i).sub measurable_const).mul ((h.measA i).sub measurable_const)).mul
      ((measurable_damping v).comp ((h.measA i).sub measurable_const)))

lemma int_bill (η t r : ℝ) (hv : 0 < v) (j : ℕ) : Integrable (bill U η t r v j) μ := by
  unfold bill
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun ω => diff U η t j i ω) μ :=
    (h.int_I η t i).sub (integrable_const _)
  have hj : Integrable (fun ω => diff U η t j i ω * (A U i ω-r)) μ := by
    simp only [mul_sub]
    exact (h.int_diffA η t j i).sub (hi.mul_const _)
  simp_rw [mul_comm (diff U η t j i _ * _)]
  exact hj.bdd_mul ((measurable_damping v).comp ((h.measA i).sub measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => (show ‖damping v (A U i ω-r)‖ ≤ 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (damping_mem hv _).1]
      exact (damping_mem hv _).2)))

lemma fixed_bill (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hk : k < n)
    (hγ : γ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) 1) (ht : t = (k:ℝ)+γ+r)
    (hm : 0 < m) (hv : m^2 ≤ v) {j : ℕ} (hj : j = k ∨ j = k+1) :
    (∫ ω, mixed U η t ω ∂μ) - r*((∫ ω, (L U η t ω:ℝ) ∂μ) - j) -
       (allowance k γ η j)^3/(2*m^2) ≤ (∫ ω, bill U η t r v j ω ∂μ) ∧
    (∫ ω, bill U η t r v j ω ∂μ) ≤ allowance k γ η j := by
  have hb := h.int_bill η t r (lt_of_lt_of_le (by positivity) hv) j
  have hh (ω : Ω) := bill_sandwich (U := U) hk hγ hη ht hj hm hv ω
  constructor
  · have hi := h.int_middle η t j
    have hj' : Integrable (fun ω => (L U η t ω:ℝ)-j) μ := (h.int_L η t).sub (integrable_const _)
    have hw : Integrable (fun ω => middle U η t j ω - r*((L U η t ω:ℝ)-j)) μ :=
      hi.sub (hj'.const_mul _)
    have he := integral_mono_ae (hw.sub (integrable_const ((allowance k γ η j)^3/(2*m^2)))) hb
      (ho.mono fun ω hω => by
        have hx := (hh ω).1
        rw [sum_diff hω (show j ≤ n by omega)] at hx
        exact hx)
    simp only [Pi.sub_apply] at he
    rw [integral_sub hw (integrable_const _),integral_sub hi (hj'.const_mul _),
      integral_const_mul,integral_sub (h.int_L η t) (integrable_const _),h.mixed_identity ho] at he
    simpa using he
  · simpa using integral_mono hb (integrable_const (allowance k γ η j)) (fun ω => (hh ω).2)

theorem charge_bounds (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hk : k < n)
    (hγ : γ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (1/10:ℝ) (9/10)) (ht : t = (k:ℝ)+γ+r)
    (hm : 0 < m) (hv : m^2 ≤ v) :
    (∫ ω, mixed U η t ω ∂μ) - r*((∫ ω, (L U η t ω:ℝ) ∂μ) - (k+γ)) -
       (7/200)/m^2 ≤ charge U μ η t r v k γ ∧
    charge U μ η t r v k γ ≤ 1/4 := by
  have he : η ∈ Icc (0:ℝ) 1 := ⟨by linarith [hη.1],by linarith [hη.2]⟩
  have h₀ := h.fixed_bill ho hk hγ he ht hm hv (Or.inl rfl)
  have h₁ := h.fixed_bill ho hk hγ he ht hm hv (Or.inr rfl)
  have hp := average_allowance k hγ hη
  unfold charge
  rw [rounded_product k hγ (f := fun z => bill U η t r v z.1 z.2)
    (h.measBill η t r v) (h.int_bill η t r (lt_of_lt_of_le (by positivity) hv))]
  unfold mix at hp ⊢
  constructor
  · have hh := add_le_add (mul_le_mul_of_nonneg_left h₀.1 (sub_nonneg.mpr hγ.2))
      (mul_le_mul_of_nonneg_left h₁.1 hγ.1)
    have hg := div_le_div_of_nonneg_right hp.2 (show 0 ≤ 2*m^2 by positivity)
    push_cast at hh
    linear_combination hh + hg
  · exact (add_le_add (mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hγ.2))
      (mul_le_mul_of_nonneg_left h₁.2 hγ.1)).trans hp.1

end Hyp
end Zolotarev.Cut
