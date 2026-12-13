module

public import Proof.Zolotarev.CutWindow

@[expose] public section

/-!
Strict comparison for two groups of observations. The data given to
the comparison consist of marginal laws, a binary bound and scalar
inequalities. The coupling and the random threshold are internal.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

structure Groups (μ ν : Measure ℝ) (p y ρ : ℝ) : Prop where
  low : Noise μ
  high : Noise ν
  left : ∀ᵐ u ∂μ, u ≤ p-y
  right : ∀ᵐ u ∂ν, p-y ≤ 1+u
  nonbinary : 0 < variance μ ν p
  third : massThird μ ν p = scales (p*(1-p)+variance μ ν p)*ρ

structure LocalBounds (s : Rates) (n : ℕ) (μ ν : Measure ℝ)
    (p y r u τ N V R E m S : ℝ) : Prop where
  admissible : s.Admissible
  size : 3 ≤ n
  base : 0 < N
  count : N ≤ n
  lower : 1/3 ≤ s.l
  upper : u ≤ 2/3
  prob : p ∈ Icc s.l u
  width : y < s.l
  cut : p-y ∈ Icc (1/10:ℝ) E
  top : E ≤ 1/2
  radius : R ∈ Icc (2/5:ℝ) (n/3)
  offset : 1/2 ≤ R+E
  position : r ∈ Icc (-R) (max 0 (R-1))
  positive : 0 < m
  floor : m^2 ≤ n*(p*(1-p))
  gain : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)
  fraction : τ ∈ Ioo (0:ℝ) 1
  relative : variance μ ν p ≤ p*(1-p)*(τ/(1-τ))
  overall : n*variance μ ν p ≤ S
  lowVar : n*second μ ≤ V
  highVar : n*second ν ≤ V
  scale : s.A ≤ 99/100*scales (1-τ)
  growth : (1-2*(p*(1-p)))*(3/2+3*(variance μ ν p/(p*(1-p)))/8) ≤ s.B
  price : (1-p)*fee τ ≤ s.J
  cover : s.Cover n p m (distanceCap V R) μ ν
  check : s.Check (c₀ V R E m/(2*N*(1-u))) (1/(8*N*s.l)) (second μ) (second ν) p y

variable {F : ℝ → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {γ : Measure (ℝ × ℝ)} {s : Rates} {n : ℕ} {a : ℕ → ℝ}
  {p y r ρ H u τ N V R E m S : ℝ}

namespace LocalBounds

variable (b : LocalBounds s n μ ν p y r u τ N V R E m S)
include b

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma prob_open : p ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [b.lower,b.prob.1],by linarith [b.upper,b.prob.2]⟩

lemma gaussian (g : Groups μ ν p y ρ) (h : Packed γ μ ν τ) (hf : Bell F) :
    ∃ z ∈ Icc (-c₀ V R E m) (1/4:ℝ),
    (selected F (coord n) (p-y) (n*p+r) r (n*(p*(1-p))) (sampleLaw n γ) -
      heat F r (n*(p*(1-p))) (n*(p*(1-p))+n*variance μ ν p) 0)/n ≤
      s.expectedCost μ ν p + (second ν-second μ)*z/(2*n) := by
  let := h.prob
  have hn : 0 < (n:ℝ) := b.base.trans_le b.count
  obtain ⟨k,hk,d,hd,he⟩ := round_np b.prob_open hn
  have hc : Recovery F r (n*(p*(1-p))) m R S :=
    ⟨hf,b.radius.1,b.position,b.positive,b.floor,b.gain⟩
  have ho := h.ordered g.left g.right n
  have hη : p-y ∈ Icc (1/10:ℝ) (1/2) := ⟨b.cut.1,b.cut.2.trans b.top⟩
  obtain ⟨hz,hr⟩ := cut_window b.size ⟨b.lower.trans b.prob.1,b.prob.2.trans b.upper⟩
    hη b.radius b.position
  have hd' (i : Fin n) : MeasurePreserving (coord n i) (sampleLaw n γ) γ :=
    measurePreserving_eval (fun _ : Fin n => γ) i
  exact (h.moments n).gaussian_bound hc ho g.low g.high
    (g.right.mono fun _ hw => by linarith [hη.1])
    (fun i => h.left.comp (hd' i)) (fun i => h.right.comp (hd' i))
    hk hd he (Ioo_subset_Icc_self b.prob_open) b.overall ⟨hη.1,by linarith [hη.2]⟩
    rfl hz ((h.moments n).stopped_le ho b.lowVar b.highVar _) b.cut.2 b.offset hr b.cover

theorem strict (g : Groups μ ν p y ρ) (h : Packed γ μ ν τ) (hf : Bell F)
    (ha : ∀ j ≤ n, 0 ≤ a j) (hb : BinaryBound F n p H a) (hH : 99/100 ≤ H) :
    √n*((∫ ω, switched (coord n) a (n*p+r) ω ∂sampleLaw n γ) -
      F (r/√(n*(p*(1-p)+variance μ ν p)))) < H*ρ := by
  let := h.prob
  have hn : 0 < (n:ℝ) := b.base.trans_le b.count
  have hp := b.prob_open
  have hv := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hc : 0 < scales (p*(1-p)) := pow_pos (sqrt_pos_of_pos hv) _
  have hx : 0 < clipped (s.l-y) := lt_min (sub_pos.mpr b.width) (by norm_num)
  have hi := h.overshoot_le g.left g.right n (n*p+r) (clipped (s.l-y)) hx
    ((min_le_left _ _).trans (sub_le_sub_right b.prob.1 y)) (min_le_right _ _)
  have hs : p*(1-p)*(∫ ω, overshoot (coord n) (p-y) (n*p+r) ω ∂sampleLaw n γ) ≤
      s.stairCost ν p y (fee τ) := by
    rw [Rates.stairCost,mul_assoc (p*(1-p))]
    exact mul_le_mul_of_nonneg_left hi hv.le
  obtain ⟨z,hz,hg⟩ := b.gaussian g h hf
  have hV : 0 ≤ V := (mul_nonneg hn.le
    (show 0 ≤ second μ from integral_nonneg (fun _ => sq_nonneg _))).trans b.lowVar
  have hq := Rates.comparison b.admissible g.low g.high b.prob (by linarith [b.lower])
    (by linarith [b.upper]) b.width g.left g.right g.nonbinary b.fraction b.relative
    g.third b.scale b.growth hH (zero_le_one.trans (fee_pos b.fraction).le)
    b.price b.base b.count (cap_nonneg hV (by linarith [b.radius.1]) b.offset m) hz b.check
  have he := (h.moments n).cdf hb hf ha (h.ordered g.left g.right n) hn
    (mul_pos hn hv) (show (n:ℝ)*p+r=n*p+r from rfl) (n*(p*(1-p))+n*variance μ ν p)
  rw [mul_add (n:ℝ)]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [hs,hg,hq,he]

theorem exists_strict (g : Groups μ ν p y ρ) (hf : Bell F)
    (ha : ∀ j ≤ n, 0 ≤ a j) (hb : BinaryBound F n p H a) (hH : 99/100 ≤ H) :
    ∃ γ : Measure (ℝ × ℝ), Packed γ μ ν τ ∧
    √n*((∫ ω, switched (coord n) a (n*p+r) ω ∂sampleLaw n γ) -
      F (r/√(n*(p*(1-p)+variance μ ν p)))) < H*ρ := by
  obtain ⟨γ,h⟩ := packed_model b.prob_open b.fraction g.low.int_sq g.high.int_sq
    g.low.center g.high.center b.relative
  exact ⟨γ,h,b.strict g h hf ha hb hH⟩

end LocalBounds
end Zolotarev.Cut
