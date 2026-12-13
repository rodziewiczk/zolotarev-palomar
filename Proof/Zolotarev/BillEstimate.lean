module

public import Proof.Zolotarev.RoundedCharge

@[expose] public section

/-!
The two-sided quadratic charge in the randomized switch.
The lower side uses the exact mixed moment, the stopped variance,
and the square estimate at a nearest deterministic index.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η γ : ℝ} {k : ℕ}


def c₀ (V R E m : ℝ) :=
  V + Real.sqrt (1/4+V)*Real.sqrt (V+R^2) + R*(R+E-1/2) + (7/200)/m^2

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

lemma correlate (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t r : ℝ) :
    (∫ ω, errorTerm U η t ω * (stopped U η t ω-r) ∂μ) =
      (∫ ω, mixed U η t ω ∂μ) - r*(∫ ω, (L U η t ω:ℝ) ∂μ) +
      (t+1/2-η)*r + varianceAt U μ η t := by
  let z := t+1/2-η
  have he (ω : Ω) : errorTerm U η t ω * (stopped U η t ω-r) =
      mixed U η t ω + stopped U η t ω^2 +
      ((z*r-r*(L U η t ω:ℝ))-(z+r)*stopped U η t ω) := by
    unfold errorTerm mixed z
    ring
  have hi : Integrable (fun ω => mixed U η t ω + stopped U η t ω^2) μ :=
    (h.int_mixed ho t).add (h.int_stopped_sq ho t)
  have hj : Integrable (fun ω => z*r-r*(L U η t ω:ℝ)) μ :=
    (integrable_const _).sub ((h.int_L η t).const_mul _)
  have hw := (h.int_stopped ho t).const_mul (z+r)
  have hk : Integrable (fun ω => (z*r-r*(L U η t ω:ℝ))-(z+r)*stopped U η t ω) μ :=
    hj.sub hw
  simp_rw [he]
  rw [integral_add hi hk,integral_add (h.int_mixed ho t) (h.int_stopped_sq ho t),
    integral_sub hj hw,integral_sub (integrable_const _) ((h.int_L η t).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    h.mean_stopped ho]
  unfold z varianceAt
  ring

lemma correlate_bound (ho : ∀ᵐ ω ∂μ, Ordered U η ω) {t r V R : ℝ}
    (ht : t+1/2-η ∈ Icc (0:ℝ) n) (hv : varianceAt U μ η t ≤ V)
    (hR : 0 < R) (hr : r ∈ Icc (-R) (max 0 (R-1))) :
    -(∫ ω, errorTerm U η t ω * (stopped U η t ω-r) ∂μ) ≤
      Real.sqrt (1/4+V)*Real.sqrt (V+R^2) := by
  have h₀ : 0 ≤ V := (integral_nonneg (fun _ => sq_nonneg _)).trans hv
  have hi := h.lp_error ho t
  have hj : MemLp (fun ω => stopped U η t ω-r) 2 μ :=
    (h.lp_stopped ho t).sub (memLp_const r)
  have hw : (∫ ω, (stopped U η t ω-r)^2 ∂μ) ≤ V+R^2 := by
    rw [h.shifted_square ho]
    have hh : r ≤ R := hr.2.trans (max_le hR.le (by linarith))
    exact add_le_add hv (by nlinarith [hr.1])
  have he := Phase.square_expectation (hi.integrable_mul hj)
    hi.integrable_sq hj.integrable_sq (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun ω => by simp [mul_pow]) (by positivity) hw
  rw [← Real.sqrt_mul (by positivity),mul_comm]
  apply Real.le_sqrt_of_sq_le
  rw [neg_sq]
  exact he.trans (mul_le_mul_of_nonneg_left
    ((h.error_square ho ht).trans (add_le_add_right hv _)) (by positivity))

theorem quadratic_charge (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hk : k < n)
    (hγ : γ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (1/10:ℝ) (9/10)) {t r v m V R E : ℝ}
    (ht : t = (k:ℝ)+γ+r) (hz : t+1/2-η ∈ Icc (0:ℝ) n) (hm : 0 < m) (hv : m^2 ≤ v)
    (hV : varianceAt U μ η t ≤ V) (hR : 0 < R) (hr : r ∈ Icc (-R) (max 0 (R-1)))
    (hE : η ≤ E) (h₀ : 1/2 ≤ R+E) :
    charge U μ η t r v k γ ∈ Icc (-c₀ V R E m) (1/4) := by
  have hh := h.charge_bounds ho hk hγ hη ht hm hv
  refine ⟨?_,hh.2⟩
  have hc := h.correlate_bound ho hz hV hR hr
  rw [h.correlate ho] at hc
  have he : r*(t+1/2-η-(k+γ)) ≤ R*(R+E-1/2) := by
    by_cases hs : 0 < r
    · have hh : r ≤ R-1 := (le_max_iff.mp hr.2).resolve_left hs.not_ge
      rw [show t+1/2-η-(k+γ) = r+1/2-η by rw [ht]; ring]
      have h₁ : r+1/2-η ≤ R+E-1/2 := by linarith [hη.1]
      exact (mul_le_mul_of_nonneg_left h₁ hs.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hr : r ∈ Icc (-R) 0 := ⟨hr.1,le_of_not_gt hs⟩
    calc
      _ = (-r)*(-r+η-1/2) := by rw [ht]; ring
      _ ≤ (-r)*(R+E-1/2) := by gcongr <;> linarith [hr.1,hr.2]
      _ ≤ _ := by gcongr; linarith [hr.1]
  unfold c₀
  linarith [hh.1]

end Hyp
end Zolotarev.Cut
