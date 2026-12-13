module

public import Proof.Zolotarev.MixReplace

@[expose] public section

/-! Gaussian replacement on any finite collection of independent noises. -/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {ι : Type*} {Y : ι → Ω → ℝ} {νs : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (νs i)] {c : ι → ℝ} {w : ℝ} {L : Finset ι}

def partialSum (Y : ι → Ω → ℝ) (L : Finset ι) (ω : Ω) := ∑ i ∈ L, Y i ω

structure Chain (μ : Measure Ω) (Y : ι → Ω → ℝ) (νs : ι → Measure ℝ) (c : ι → ℝ) : Prop where
  indep : iIndepFun Y μ
  laws : ∀ i, MeasurePreserving (Y i) μ (νs i)
  prices : ∀ i, Price (νs i) (c i)

namespace Chain
variable (h : Chain μ Y νs c)
include h

omit [∀ i, IsProbabilityMeasure (νs i)] [IsProbabilityMeasure μ] in
lemma meas (L : Finset ι) : Measurable (partialSum Y L) :=
  Finset.measurable_fun_sum L (fun i _ => (h.laws i).measurable)

omit [IsProbabilityMeasure μ] in
lemma lp (i : ι) : MemLp (Y i) 2 μ :=
  (memLp_two_iff_integrable_sq (h.laws i).measurable.aestronglyMeasurable).mpr
    ((h.laws i).integrable_comp_of_integrable (h.prices i).noise.int_sq)

omit [IsProbabilityMeasure μ] in
lemma lp_sum (L : Finset ι) : MemLp (partialSum Y L) 2 μ :=
  memLp_finsetSum _ (fun i _ => h.lp i)

lemma centered (L : Finset ι) : (∫ ω, partialSum Y L ω ∂μ)=0 := by
  unfold partialSum
  rw [integral_finsetSum L (fun i _ => (h.lp i).integrable (by norm_num))]
  exact Finset.sum_eq_zero (fun i _ => (noise_moment (h.prices i).noise (h.laws i)).1)

omit [∀ i, IsProbabilityMeasure (νs i)] [IsProbabilityMeasure μ] in
lemma separate {i : ι} (hi : i ∉ L) : IndepFun (partialSum Y L) (Y i) μ := by
  rw [show partialSum Y L = ∑ j ∈ L, Y j by funext ω; simp [partialSum]]
  exact h.indep.indepFun_finsetSum_of_notMem (fun i => (h.laws i).measurable) hi

omit h [IsProbabilityMeasure μ] [MeasurableSpace Ω] [∀ i, IsProbabilityMeasure (νs i)] in
lemma insert_eq [DecidableEq ι] {i : ι} (hi : i ∉ L) :
    partialSum Y (insert i L) = fun ω => partialSum Y L ω+Y i ω := by
  funext ω
  simp [partialSum,hi,add_comm]

lemma variance_sum (L : Finset ι) :
    (∫ ω, partialSum Y L ω^2 ∂μ) = ∑ i ∈ L, second (νs i) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i L hi ih =>
    have ha := h.lp_sum L
    have hb := h.lp i
    have hc : Integrable (fun ω => partialSum Y L ω*Y i ω) μ := ha.integrable_mul hb
    have he := (h.separate hi).integral_fun_mul_eq_mul_integral
      ha.aestronglyMeasurable hb.aestronglyMeasurable
    rw [h.centered,zero_mul] at he
    have hx (ω : Ω) : (partialSum Y L ω+Y i ω)^2 =
        partialSum Y L ω^2+Y i ω^2+2*(partialSum Y L ω*Y i ω) := by ring
    have hh : Integrable (fun ω => partialSum Y L ω^2+Y i ω^2) μ :=
      ha.integrable_sq.add hb.integrable_sq
    rw [insert_eq hi,Finset.sum_insert hi]
    simp_rw [hx]
    rw [integral_add hh (hc.const_mul _),integral_add ha.integrable_sq hb.integrable_sq,
      integral_const_mul,he,ih,(noise_moment (h.prices i).noise (h.laws i)).2.1]
    ring

theorem replace (hr : Recovery F r v m R S) (L : Finset ι) (hw : v ≤ w)
    (hs : (∑ i ∈ L, second (νs i))+(w-v) ≤ S) :
    revenue F r v w μ (partialSum Y L) ≤ heat F r v (w+∑ i ∈ L, second (νs i)) 0 +
      ∑ i ∈ L, paid m (second (νs i)) (c i) := by
  classical
  induction L using Finset.induction_on generalizing w with
  | empty => simp [partialSum,revenue]
  | @insert i L hi ih =>
    have hn : 0 ≤ second (νs i) := integral_nonneg (fun _ => sq_nonneg _)
    rw [Finset.sum_insert hi] at hs
    have he := hr.replace (h.meas L) (h.lp_sum L) (h.centered L)
      (by rw [h.variance_sum]; linarith) (h.prices i) (h.laws i) (h.separate hi) hw
    have hh := ih (w := w+second (νs i)) (by linarith) (by linarith)
    rw [insert_eq hi,Finset.sum_insert hi,Finset.sum_insert hi,← add_assoc w]
    linarith

end Chain
end Zolotarev.Cut
