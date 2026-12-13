module

public import Proof.Zolotarev.BellWeighted
public import Proof.Zolotarev.BillEstimate

@[expose] public section

/-!
Applying the weighted comparison to each of two noises in an omitted
column. No independence inside the column is used.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]


def vote (η t : ℝ) (j : ℕ) (i : Fin n) (x : ℝ) := gate η t i x - fixed j i

def payment (U : Columns n Ω) (η t r v : ℝ) (j : ℕ) (i : Fin n) (ω : Ω) :=
  diff U η t j i ω * curve r v (A U i ω)

def increment (F : ℝ → ℝ) (U : Columns n Ω) (η t r v : ℝ) (j : ℕ) (i : Fin n) (ω : Ω) :=
  diff U η t j i ω * (smooth F r v (W U (i.val+1) ω)-smooth F r v (W U i.val ω))

lemma vote_measurable (η t : ℝ) (j : ℕ) (i : Fin n) : Measurable (vote η t j i) :=
  (measurable_gate _ _ _).sub measurable_const

lemma vote_bound (η t : ℝ) (j : ℕ) (i : Fin n) (x : ℝ) : ‖vote η t j i x‖ ≤ 1 := by
  unfold vote gate fixed
  split_ifs <;> simp

namespace Hyp
variable (h : Hyp μ U s₀ s₁)
include h

lemma int_payment (η t r : ℝ) (hv : 0 < v) (j : ℕ) (i : Fin n) :
    Integrable (payment U η t r v j i) μ :=
  int_weight (h.measA i) (vote_measurable η t j i) (vote_bound _ _ _ _)
    (int_curve ((h.lp_A i).integrable (by norm_num)) hv r)

lemma int_diff (η t : ℝ) (j : ℕ) (i : Fin n) :
    Integrable (diff U η t j i) μ := (h.int_I η t i).sub (integrable_const _)

lemma int_inc (hf : Bell F) (η t r : ℝ) (hv : 0 < v) (j : ℕ) (i : Fin n) :
    Integrable (increment F U η t r v j i) μ :=
  int_weight (h.measA i) (vote_measurable η t j i) (vote_bound _ _ _ _)
    ((hf.int_smooth ((h.lp_W (i.val+1)).integrable (by norm_num)) hv r).sub
      (hf.int_smooth ((h.lp_W i.val).integrable (by norm_num)) hv r))

theorem step_bound (hf : Bell F) (h₀ : Noise ν₀) (h₁ : Noise ν₁)
    (η t r : ℝ) (hv : 0 < v) (j : ℕ) (i : Fin n)
    (hl : MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : MeasurePreserving (fun ω => (U i ω).2) μ ν₁) :
    (∫ ω, increment F U η t r v j i ω ∂μ) ≤
      (∫ ω, payment U η t r v j i ω ∂μ)*(second ν₁-second ν₀)/2+
      (∫ ω, |diff U η t j i ω| ∂μ)*(cube ν₀+cube ν₁)/6 := by
  let e := vote η t j i
  have he := vote_measurable η t j i
  have hn := vote_bound η t j i
  have hm : Measurable (fun x => -e x) := he.neg
  have hb (x : ℝ) : ‖-e x‖ ≤ 1 := by rw [norm_neg]; exact hn x
  have ha := (h.lp_A i).integrable (by norm_num)
  have hc := h.measA i
  have hp := hf.weighted ha hc h₁ hu ((h.independent_A i).comp measurable_id measurable_snd)
    he hn hv r
  have hq := hf.weighted ha hc h₀ hl ((h.independent_A i).comp measurable_id measurable_fst)
    hm hb hv r
  have hi := int_delta hf ha hc (h.int1 i) he hn hv r
  have hj := int_delta hf ha hc (h.int0 i) hm hb hv r
  have hh := add_le_add hp hq
  rw [← integral_add hi hj] at hh
  have hw (ω : Ω) :
      vote η t j i (A U i ω)*(smooth F r v (A U i ω+(U i ω).2)-smooth F r v (A U i ω))+
      -e (A U i ω)*(smooth F r v (A U i ω+(U i ω).1)-smooth F r v (A U i ω)) =
      increment F U η t r v j i ω := by
    rw [increment,W_right,W_left]
    unfold e vote diff I
    ring
  simp_rw [hw,neg_mul,integral_neg,abs_neg] at hh
  change _ ≤ (∫ ω, vote η t j i (A U i ω)*curve r v (A U i ω) ∂μ)*
    (second ν₁-second ν₀)/2+(∫ ω, |vote η t j i (A U i ω)| ∂μ)*(cube ν₀+cube ν₁)/6
  unfold e at hh
  linarith

end Hyp
end Zolotarev.Cut
