module

public import Proof.Zolotarev.Switch

@[expose] public section

/-!
Product instantiation, valid for any coupling of the two centered noise
laws, for instance their product. Only two finite moments are used.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory ProbabilityTheory

abbrev Sample (n : ℕ) := Fin n → ℝ × ℝ

def coord (n : ℕ) : Columns n (Sample n) := fun i ω => ω i

def sampleLaw (n : ℕ) (γ : Measure (ℝ × ℝ)) : Measure (Sample n) :=
  Measure.pi (fun _ : Fin n => γ)

instance sampleProb (n : ℕ) (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (sampleLaw n γ) := by
  unfold sampleLaw
  infer_instance

def second (ν : Measure ℝ) : ℝ := ∫ x, x ^ 2 ∂ν

lemma integral_preserved {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {Y : Ω → ℝ} (h : MeasurePreserving Y μ ν)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, g (Y ω) ∂μ) = ∫ x, g x ∂ν := by
  have hh := integral_map (f := g) h.aemeasurable hg.aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

variable {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ]
  {ν₀ ν₁ : Measure ℝ} {η : ℝ}

theorem sample_hyp (n : ℕ) (h₀ : MeasurePreserving Prod.fst γ ν₀)
    (h₁ : MeasurePreserving Prod.snd γ ν₁)
    (hi₀ : Integrable (fun x => x ^ 2) ν₀) (hi₁ : Integrable (fun x => x ^ 2) ν₁)
    (hm₀ : (∫ x, x ∂ν₀) = 0) (hm₁ : (∫ x, x ∂ν₁) = 0) :
    Hyp (sampleLaw n γ) (coord n) (second ν₀) (second ν₁) := by
  have hc (i : Fin n) : MeasurePreserving (coord n i) (sampleLaw n γ) γ :=
    measurePreserving_eval (fun _ : Fin n => γ) i
  have hf (i : Fin n) := h₀.comp (hc i)
  have hg (i : Fin n) := h₁.comp (hc i)
  refine ⟨?_, fun i => (hc i).measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · exact fun i => ((memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).mpr hi₀).comp_measurePreserving (hf i)
  · exact fun i => ((memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).mpr hi₁).comp_measurePreserving (hg i)
  · exact fun i => (integral_preserved (hf i) measurable_id).trans hm₀
  · exact fun i => (integral_preserved (hg i) measurable_id).trans hm₁
  · exact fun i => integral_preserved (hf i) (measurable_id.pow_const 2)
  · exact fun i => integral_preserved (hg i) (measurable_id.pow_const 2)

theorem sample_ordered (n : ℕ) (h₀ : MeasurePreserving Prod.fst γ ν₀)
    (h₁ : MeasurePreserving Prod.snd γ ν₁)
    (ho₀ : ∀ᵐ x ∂ν₀, x ≤ η) (ho₁ : ∀ᵐ x ∂ν₁, η ≤ 1 + x) :
    ∀ᵐ ω ∂sampleLaw n γ, Ordered (coord n) η ω := by
  apply ae_all_iff.mpr
  intro i
  have he : MeasurePreserving (coord n i) (sampleLaw n γ) γ :=
    measurePreserving_eval (fun _ : Fin n => γ) i
  exact ((h₀.comp he).quasiMeasurePreserving.ae ho₀).and
    ((h₁.comp he).quasiMeasurePreserving.ae ho₁)

def productLaw (n : ℕ) (ν₀ ν₁ : Measure ℝ) := sampleLaw n (ν₀.prod ν₁)

/-- The cut identities on the concrete product of n copies of the product
of the two noise laws. There are no independence or cut identities in the
hypotheses. -/
theorem product_moments [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hi₀ : Integrable (fun x => x ^ 2) ν₀) (hi₁ : Integrable (fun x => x ^ 2) ν₁)
    (hm₀ : (∫ x, x ∂ν₀) = 0) (hm₁ : (∫ x, x ∂ν₁) = 0)
    (ho₀ : ∀ᵐ x ∂ν₀, x ≤ η) (ho₁ : ∀ᵐ x ∂ν₁, η ≤ 1 + x)
    (n : ℕ) (t p : ℝ) :
    (∫ ω, stopped (coord n) η t ω ∂productLaw n ν₀ ν₁) = 0 ∧
    (∫ ω, stopped (coord n) η t ω ^ 2 ∂productLaw n ν₀ ν₁) =
      n * ((1-p) * second ν₀ + p * second ν₁) +
      (second ν₁ - second ν₀) *
        ((∫ ω, (L (coord n) η t ω : ℝ) ∂productLaw n ν₀ ν₁) - n * p) := by
  have h := sample_hyp n (γ := ν₀.prod ν₁)
    measurePreserving_fst measurePreserving_snd hi₀ hi₁ hm₀ hm₁
  have ho := sample_ordered n (γ := ν₀.prod ν₁)
    measurePreserving_fst measurePreserving_snd ho₀ ho₁
  exact ⟨h.mean_stopped ho t, h.second_stopped ho t p⟩

end Zolotarev.Cut
