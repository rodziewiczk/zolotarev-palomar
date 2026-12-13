module

public import Proof.Zolotarev.PackedComparison

@[expose] public section

/-!
For each fixed count only one coordinate from each pair is used.
Consequently the weighted CDF does not depend on the coupling.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {μ ν : Measure ℝ} {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ]

lemma map_pick (hl : MeasurePreserving Prod.fst γ μ)
    (hu : MeasurePreserving Prod.snd γ ν) (n j : ℕ) :
    (sampleLaw n γ).map (fun ω i => pick j i (ω i)) =
      Measure.pi (choose j μ ν : Fin n → Measure ℝ) := by
  rw [sampleLaw,Measure.pi_map_pi (μ := fun _ : Fin n => γ)
    (f := pick j) (fun i => (measurable_pick j i).aemeasurable)]
  congr 1
  funext i
  by_cases h : i.val < j
  · rw [show pick j i = Prod.snd by funext x; simp [pick,h],choose,ite_eq_left h,hu.map_eq]
  · rw [show pick j i = Prod.fst by funext x; simp [pick,h],choose,ite_eq_right h,hl.map_eq]

@[fun_prop] lemma measurable_position (n j : ℕ) : Measurable (T (coord n) j) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pick j i).comp (measurable_pi_apply i))

lemma map_position (hl : MeasurePreserving Prod.fst γ μ)
    (hu : MeasurePreserving Prod.snd γ ν) (n j : ℕ) :
    (sampleLaw n γ).map (T (coord n) j) =
      (Measure.pi (choose j μ ν : Fin n → Measure ℝ)).map
        (fun x => (j:ℝ) + ∑ i, x i) := by
  rw [← map_pick hl hu n j,Measure.map_map]
  · rfl
  · fun_prop
  · exact Measurable.of_eval fun i => (measurable_pick j i).comp (measurable_pi_apply i)

lemma position_event [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl : MeasurePreserving Prod.fst γ μ) (hu : MeasurePreserving Prod.snd γ ν)
    (n j : ℕ) (t : ℝ) :
    (sampleLaw n γ).real {ω | T (coord n) j ω ≤ t} =
      (sampleLaw n (μ.prod ν)).real {ω | T (coord n) j ω ≤ t} := by
  have he := (map_position hl hu n j).trans
    (map_position (γ := μ.prod ν) measurePreserving_fst measurePreserving_snd n j).symm
  have hv := congrArg (fun m : Measure ℝ => m.real (Iic t)) he
  simp only [map_measureReal_apply (measurable_position _ _) measurableSet_Iic] at hv
  exact hv

lemma switched_integral (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (∫ ω, switched (coord n) a t ω ∂sampleLaw n γ) =
      ∑ j ∈ Finset.range (n+1), a j * (sampleLaw n γ).real {ω | T (coord n) j ω ≤ t} := by
  let A (j : ℕ) := {ω | T (coord n) j ω ≤ t}
  have hm (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_le (measurable_position _ _) measurable_const
  have he (ω : Sample n) : switched (coord n) a t ω =
      ∑ j ∈ Finset.range (n+1), (A j).indicator (fun _ => a j) ω := by
    simp [switched,tally,A,Set.indicator]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hm j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (hm j),smul_eq_mul,mul_comm]

end Zolotarev.Cut
