module

public import Proof.Zolotarev.BellStep

@[expose] public section

/-!
Taylor comparison from a fixed or independently rounded reference to
the stopped cut. Only first and second moments of the reference count
and the already controlled quadratic charge enter the error.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]


def fixedSmooth (F : ℝ → ℝ) (U : Columns n Ω) (r v : ℝ) (j : ℕ) (μ : Measure Ω) :=
  ∫ ω, smooth F r v (W U j ω) ∂μ

def reference (F : ℝ → ℝ) (U : Columns n Ω) (r v : ℝ) (k : ℕ) (γ : ℝ) (μ : Measure Ω) :=
  ∫ z, smooth F r v (W U z.1 z.2) ∂(rounded k γ).prod μ

def selected (F : ℝ → ℝ) (U : Columns n Ω) (η t r v : ℝ) (μ : Measure Ω) :=
  ∫ ω, smooth F r v (stopped U η t ω) ∂μ

namespace Hyp
variable (h : Hyp μ U s₀ s₁)
include h

theorem fixed_taylor (hf : Bell F) (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (h₀ : Noise ν₀) (h₁ : Noise ν₁)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁)
    (t r : ℝ) (hv : 0 < v) (hk : k ≤ n) :
    selected F U η t r v μ - fixedSmooth F U r v k μ ≤
      (∫ ω, bill U η t r v k ω ∂μ)*(second ν₁-second ν₀)/2+
      (∫ ω, |(L U η t ω:ℝ)-k| ∂μ)*(cube ν₀+cube ν₁)/6 := by
  have hw := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h.step_bound hf h₀ h₁ η t r hv k i (hl i) (hu i))
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
    ← Finset.sum_mul,← Finset.sum_mul,
    ← integral_finsetSum _ (fun i _ => h.int_inc hf η t r hv k i),
    ← integral_finsetSum _ (fun i _ => h.int_payment η t r hv k i),
    ← integral_finsetSum _ (fun i _ => (h.int_diff η t k i).abs)] at hw
  have he : (fun ω => ∑ i, increment F U η t r v k i ω) =ᵐ[μ]
      fun ω => smooth F r v (stopped U η t ω)-smooth F r v (W U k ω) :=
    ho.mono fun ω hω => displacement hω hk t (fun j => smooth F r v (W U j ω))
  have hi : (fun ω => ∑ i, |diff U η t k i ω|) =ᵐ[μ] fun ω => |(L U η t ω:ℝ)-k| :=
    ho.mono fun _ hω => sum_abs_diff hω hk t
  have hj (ω : Ω) : ∑ i, payment U η t r v k i ω = bill U η t r v k ω := by
    simp only [bill,payment,curve,mul_assoc]
  rw [integral_congr_ae he,integral_congr_ae hi,integral_sub
    (hf.int_smooth (h.int_stopped ho t) hv r)
    (hf.int_smooth ((h.lp_W k).integrable (by norm_num)) hv r)] at hw
  simp_rw [hj] at hw
  exact hw

lemma reference_eq (hf : Bell F) (r : ℝ) (hv : 0 < v) (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    reference F U r v k γ μ = mix k γ (fun j => fixedSmooth F U r v j μ) :=
  rounded_product k hγ (fun j => (hf.cont_smooth _ _).measurable.comp (h.measW j))
    (fun j => hf.int_smooth ((h.lp_W j).integrable (by norm_num)) hv r)

lemma mean_round_dev (η t : ℝ) (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    mix k γ (fun j => ∫ ω, |(L U η t ω:ℝ)-j| ∂μ) =
      ∫ ω, |(L U η t ω:ℝ)-(k+γ)| ∂μ := by
  have hh := rounded_distance k hγ (f := L U η t) (h.measL η t) (h.int_L η t)
  rw [rounded_product k hγ
    (f := fun z => |(L U η t z.2:ℝ)-z.1|)
    (fun j => continuous_abs.measurable.comp ((h.measL η t).sub (show Measurable (fun _ : Ω => (j:ℝ)) from measurable_const)))
    (fun j => ((h.int_L η t).sub (integrable_const (j:ℝ))).abs)] at hh
  exact hh

theorem rounded_taylor (hf : Bell F) (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (h₀ : Noise ν₀) (h₁ : Noise ν₁)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁)
    (t r : ℝ) (hv : 0 < v) (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1) :
    selected F U η t r v μ - reference F U r v k γ μ ≤
      charge U μ η t r v k γ*(second ν₁-second ν₀)/2+
      (∫ ω, |(L U η t ω:ℝ)-(k+γ)| ∂μ)*(cube ν₀+cube ν₁)/6 := by
  have hh {j : ℕ} (hj : j ≤ n) := h.fixed_taylor hf ho h₀ h₁ hl hu t r hv hj
  have he := add_le_add (mul_le_mul_of_nonneg_left (hh hk.le) (sub_nonneg.mpr hγ.2))
    (mul_le_mul_of_nonneg_left (hh (show k+1 ≤ n from hk)) hγ.1)
  unfold charge
  rw [h.reference_eq hf r hv k hγ,← h.mean_round_dev η t k hγ,
    rounded_product k hγ (f := fun z => bill U η t r v z.1 z.2)
      (h.measBill η t r v) (h.int_bill η t r hv)]
  unfold mix
  linarith

end Hyp
end Zolotarev.Cut
