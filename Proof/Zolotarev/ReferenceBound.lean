module

public import Proof.Zolotarev.ReferenceLaw

@[expose] public section

/-!
Comparison between the rounded reference and the Gaussian with
deterministic added variance. Replacing the mixed column first
leaves a sum of independent single-law columns.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]

variable {c₀ c₁ p : ℝ}

theorem Hyp.reference_bound (h : Hyp μ U s₀ s₁) (hr : Recovery F r v m R S)
    (h₀ : Price ν₀ c₀) (h₁ : Price ν₁ c₁)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁)
    (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1) (hp : (k:ℝ)+γ=n*p)
    (hs : n*variance ν₀ ν₁ p ≤ S) :
    reference F U r v k γ μ ≤ heat F r v (v+n*variance ν₀ ν₁ p) 0 +
      n*avg p (paid m (second ν₀) c₀) (paid m (second ν₁) c₁) := by
  let i : Fin n := ⟨k,hk⟩
  let L := Finset.univ.erase i
  let a := A U i
  let t := avg γ (second ν₀) (second ν₁)
  let law := choose (n := n) k ν₀ ν₁
  let costs := choose (n := n) k c₀ c₁
  have hn : 0 ≤ t := avg_nonneg hγ
    (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  have he : t+(∑ j ∈ L, second (law j)) = n*variance ν₀ ν₁ p :=
    count_reference ν₀ ν₁ c₀ c₁ (fun ξ _ => second ξ) i hp
  have hc : avg γ (paid m (second ν₀) c₀) (paid m (second ν₁) c₁) +
      (∑ j ∈ L, paid m (second (law j)) (costs j)) =
      n*avg p (paid m (second ν₀) c₀) (paid m (second ν₁) c₁) :=
    count_reference ν₀ ν₁ c₀ c₁ (fun ξ c => paid m (second ξ) c) i hp
  have hd : Chain μ (picked U k) law costs := picked_chain h h₀ h₁ hl hu k
  have ha : (∫ ω, a ω^2 ∂μ) = ∑ j ∈ L, second (law j) := hd.variance_sum L
  have hi := hr.replace_pair (h.measA i) (h.lp_A i) (h.mean_A i)
    (w := v) (by change (∫ ω, a ω^2 ∂μ)+(v-v) ≤ S; linarith)
    h₀ h₁ (hl i) (hu i) ((h.independent_A i).comp measurable_id measurable_fst)
      ((h.independent_A i).comp measurable_id measurable_snd) le_rfl hγ
  have hw : reference F U r v k γ μ ≤ revenue F r v (v+t) μ a +
      avg γ (paid m (second ν₀) c₀) (paid m (second ν₁) c₁) := by
    rw [h.reference_eq hr.bell r hr.vpos k hγ]
    change avg γ (fixedSmooth F U r v i.val μ) (fixedSmooth F U r v (i.val+1) μ) ≤ _
    unfold fixedSmooth
    simp_rw [W_left U i,W_right U i]
    exact hi
  have hj : revenue F r v (v+t) μ a ≤ heat F r v (v+t+∑ j ∈ L, second (law j)) 0 +
      ∑ j ∈ L, paid m (second (law j)) (costs j) :=
    hd.replace hr L (le_add_of_nonneg_right hn) (by linarith)
  rw [add_assoc v,he] at hj
  rw [← hc]
  linarith

end Zolotarev.Cut
