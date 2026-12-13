module

public import Proof.Zolotarev.SafeMass

@[expose] public section

/-!
A coupling tailored to one pair of events. Both marginals place at
least mass c on their designated sets. Take a submeasure of mass c
inside each set and couple the two submeasures, then couple the
remainders. The construction permits atoms at either endpoint.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {c : ENNReal} {μ : Measure α} {ν : Measure β} {S : Set α} {T : Set β}

lemma mass_part [IsFiniteMeasure μ] (hc : 0 < c) (hs : MeasurableSet S) (hm : c ≤ μ S) :
    ∃ ξ : Measure α, ξ ≤ μ ∧ ξ univ = c ∧ ξ S = c := by
  have hn := (hc.trans_le hm).ne'
  have hf := measure_ne_top μ S
  have hu : c/μ S ≤ 1 := (ENNReal.div_le_iff hn hf).mpr (by simpa)
  refine ⟨(c/μ S) • μ.restrict S,?_,?_,?_⟩
  · intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact (mul_le_of_le_one_left (by simp) hu).trans (Measure.restrict_le_self s)
  · rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.div_mul_cancel hn hf]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,inter_self,ENNReal.div_mul_cancel hn hf]

def paired (c : ENNReal) (ξ : Measure α) (ζ : Measure β) :=
  c⁻¹ • ξ.prod ζ

lemma paired_fst [IsFiniteMeasure ν] (hc : 0 < c) (hν : ν univ = c) (μ : Measure α) :
    (paired c μ ν).map Prod.fst = μ := by
  have hf : c ≠ ⊤ := hν ▸ measure_ne_top ν univ
  rw [paired,Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,
    hν,smul_smul,ENNReal.inv_mul_cancel hc.ne' hf,one_smul]

lemma paired_snd [IsFiniteMeasure μ] (hc : 0 < c)
    (hμ : μ univ = c) (ν : Measure β) [IsFiniteMeasure ν] :
    (paired c μ ν).map Prod.snd = ν := by
  have hf : c ≠ ⊤ := hμ ▸ measure_ne_top μ univ
  rw [paired,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,
    hμ,smul_smul,ENNReal.inv_mul_cancel hc.ne' hf,one_smul]

theorem couple_events [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : c ∈ Ioo (0:ENNReal) 1) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hm : c ≤ μ S) (hn : c ≤ ν T) :
    ∃ γ : Measure (α × β), IsProbabilityMeasure γ ∧ MeasurePreserving Prod.fst γ μ ∧
      MeasurePreserving Prod.snd γ ν ∧ c ≤ γ (S ×ˢ T) := by
  obtain ⟨ξ,hξ,hξ₁,hξ₂⟩ := mass_part hc.1 hs hm
  obtain ⟨ζ,hζ,hζ₁,hζ₂⟩ := mass_part hc.1 ht hn
  have hf : c < ⊤ := hc.2.trans (by simp)
  have hc' : 0 < 1-c := tsub_pos_of_lt hc.2
  let _ : IsFiniteMeasure ξ := ⟨by rw [hξ₁]; exact hf⟩
  let _ : IsFiniteMeasure ζ := ⟨by rw [hζ₁]; exact hf⟩
  have hu : (μ-ξ) univ = 1-c := by rw [Measure.sub_apply MeasurableSet.univ hξ,hξ₁,measure_univ]
  have hv : (ν-ζ) univ = 1-c := by rw [Measure.sub_apply MeasurableSet.univ hζ,hζ₁,measure_univ]
  let γ := paired (1-c) (μ-ξ) (ν-ζ) + paired c ξ ζ
  have ha : γ.map Prod.fst = μ := by
    unfold γ
    rw [Measure.map_add _ _ measurable_fst,
      paired_fst hc' hv,paired_fst hc.1 hζ₁,Measure.sub_add_cancel_of_le hξ]
  have hb : γ.map Prod.snd = ν := by
    unfold γ
    rw [Measure.map_add _ _ measurable_snd,
      paired_snd hc' hu,paired_snd hc.1 hξ₁,Measure.sub_add_cancel_of_le hζ]
  refine ⟨γ,?_,⟨measurable_fst,ha⟩,⟨measurable_snd,hb⟩,?_⟩
  · constructor
    have hu' := congrArg (fun ξ : Measure α => ξ univ) ha
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hu'
  · unfold γ
    rw [Measure.add_apply]
    apply le_add_left
    rw [paired,Measure.smul_apply,smul_eq_mul,Measure.prod_prod,hξ₂,hζ₂,
      ← mul_assoc,ENNReal.inv_mul_cancel hc.1.ne' hf.ne,one_mul]

end Zolotarev.Cut
