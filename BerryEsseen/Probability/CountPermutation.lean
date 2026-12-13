module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FunProp

/-!
# The selected-component sum law depends only on the count

Equal-cardinality subsets are related by a permutation of the finite index
set. Relabeling coordinates transports the selected product measures, and
leaves their sum unchanged. This proves equality of actual pushforward laws,
without a conditioning or mixture identity as a premise.

The component measures need only be sigma-finite. In particular, the result
applies to the finite or probability measures used in the mixture expansion.
-/

public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- Relabeling which coordinates use the second component does not change the
sum law when the number of such coordinates is unchanged. -/
theorem selected_sum_law_eq_of_card_eq {n : ℕ}
    (S T : Finset (Fin n)) (hcard : S.card = T.card)
    (ν₀ ν₁ : Measure ℝ) [SigmaFinite ν₀] [SigmaFinite ν₁] :
    (Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
        (fun x : Fin n → ℝ => ∑ i, x i) =
      (Measure.pi (fun i : Fin n => if i ∈ T then ν₁ else ν₀)).map
        (fun x : Fin n → ℝ => ∑ i, x i) := by
  classical
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S T hcard
  have hmem (i : Fin n) : e i ∈ T ↔ i ∈ S := by
    rw [← he]
    simp
  let M : Fin n → Measure ℝ := fun i => if i ∈ T then ν₁ else ν₀
  let (i : Fin n) : SigmaFinite (M i) := by
    dsimp [M]
    split_ifs <;> infer_instance
  have hprod :
      (Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e) =
        Measure.pi (fun i : Fin n => if i ∈ T then ν₁ else ν₀) := by
    simpa only [M, hmem] using Measure.pi_map_piCongrLeft e M
  have hsum (x : Fin n → ℝ) :
      (∑ i, MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x i) = ∑ i, x i := by
    simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using
      (Equiv.sum_comp e
        (fun i => MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x i)).symm
  have hsum_meas : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by
    fun_prop
  have hcomp : (fun x : Fin n → ℝ => ∑ i, x i) ∘
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e =
        (fun x : Fin n → ℝ => ∑ i, x i) := funext hsum
  calc
    (Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
        (fun x : Fin n → ℝ => ∑ i, x i) =
      (Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
        ((fun x : Fin n → ℝ => ∑ i, x i) ∘
          MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e) := by rw [hcomp]
    _ = ((Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e)).map
          (fun x : Fin n → ℝ => ∑ i, x i) :=
      (Measure.map_map hsum_meas (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e).measurable).symm
    _ = (Measure.pi (fun i : Fin n => if i ∈ T then ν₁ else ν₀)).map
          (fun x : Fin n → ℝ => ∑ i, x i) := by rw [hprod]

/-- The canonical initial segment contains exactly `k` coordinates for `k ≤ n`.
This includes the empty and full initial segments. -/
theorem card_prefix_component_set {n k : ℕ} (hkn : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)).card = k := by
  classical
  calc
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      apply Finset.card_bij
        (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      · intro i hi
        exact Finset.mem_univ _
      · intro i hi j hj hij
        exact Fin.ext (congrArg (fun x : Fin k => x.val) hij)
      · intro j _
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact j.isLt
    _ = k := by simp

/-- Every selected-component sum law agrees with the canonical arrangement
whose first `S.card` coordinates use the second component. -/
theorem selected_sum_law_eq_prefix {n : ℕ} (S : Finset (Fin n))
    (ν₀ ν₁ : Measure ℝ) [SigmaFinite ν₀] [SigmaFinite ν₁] :
    (Measure.pi (fun i : Fin n => if i ∈ S then ν₁ else ν₀)).map
        (fun x : Fin n → ℝ => ∑ i, x i) =
      (Measure.pi (fun i : Fin n => if i.val < S.card then ν₁ else ν₀)).map
        (fun x : Fin n → ℝ => ∑ i, x i) := by
  classical
  have hcard : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hprefix := card_prefix_component_set hcard
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    selected_sum_law_eq_of_card_eq S
      ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < S.card))
      hprefix.symm ν₀ ν₁

end BerryEsseen.Mixture
