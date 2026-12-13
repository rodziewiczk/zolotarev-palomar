module

public import Proof.Zolotarev.BellReplace

@[expose] public section

/-!
One replacement or a mixture of two possible replacements. For a
mixture the variance correction is averaged before applying the heat
estimate, avoiding any error from a change of reference variance.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {w c : ℝ}

structure Recovery (F : ℝ → ℝ) (r v m R S : ℝ) : Prop where
  bell : Bell F
  radius : 2/5 ≤ R
  position : r ∈ Icc (-R) (max 0 (R-1))
  positive : 0 < m
  floor : m^2 ≤ v
  gain : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)

structure Price (ν : Measure ℝ) (c : ℝ) : Prop where
  noise : Noise ν
  choice : c = cube ν/6 ∨ (c = reduced ν ∧ ∀ᵐ u ∂ν, -1 ≤ u)

def paid (m s c : ℝ) := c+s^2/(5*m)

def revenue (F : ℝ → ℝ) (r v w : ℝ) (μ : Measure Ω) (a : Ω → ℝ) :=
  ∫ ω, heat F r v w (a ω) ∂μ

def vcharge (v w r : ℝ) (μ : Measure Ω) (a : Ω → ℝ) (s : ℝ) :=
  attenuate v w*(∫ ω, curve r w (a ω) ∂μ)*s/2

namespace Recovery
variable (h : Recovery F r v m R S)
include h

lemma vpos : 0 < v := lt_of_lt_of_le (pow_pos h.positive _) h.floor

lemma error_bound (ha : Measurable a) (hi : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0)
    (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (hν : Price ν c) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ) (hw : v ≤ w) :
    attenuate v w*(∫ ω, bellError F r w (a ω) (b ω) ∂μ) ≤ c := by
  rcases hν.choice with he|⟨he,hl⟩
  · rw [he,cube,← integral_div]
    exact h.bell.independent_error ha hν.noise hb hab (h.vpos.trans_le hw)
      (hν.noise.third.div_const _) (Filter.Eventually.of_forall
        (fun _ => h.bell.absolute_mean ha h.vpos hw r _))
  · rw [he]
    exact h.bell.upper_error ha hi hc hs hν.noise hb hab h.positive h.floor hw
      h.position h.radius hl h.gain

lemma add_noise (ha : Measurable a) (hi : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0)
    (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (hν : Price ν c) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ) (hw : v ≤ w) :
    revenue F r v w μ (fun ω => a ω+b ω) ≤
      revenue F r v w μ a + vcharge v w r μ a (second ν) + c := by
  have hh := h.bell.taylor_heat (hi.integrable (by norm_num)) hν.noise hb hab
    (h.vpos.trans_le hw) r v
  unfold revenue vcharge
  rw [hh]
  exact add_le_add_right (h.error_bound ha hi hc hs hν hb hab hw) _

lemma add_variance (hi : MemLp a 2 μ) (hw : v ≤ w) {s : ℝ} (hs : 0 ≤ s) :
    revenue F r v w μ a + vcharge v w r μ a s ≤
      revenue F r v (w+s) μ a + s^2/(5*m) :=
  h.bell.mean_heat_change (hi.integrable (by norm_num)) h.positive h.floor hw hs r

theorem replace (ha : Measurable a) (hi : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0)
    (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (hν : Price ν c) (hb : MeasurePreserving b μ ν) (hab : IndepFun a b μ) (hw : v ≤ w) :
    revenue F r v w μ (fun ω => a ω+b ω) ≤
      revenue F r v (w+second ν) μ a + paid m (second ν) c := by
  have hh := h.add_noise ha hi hc hs hν hb hab hw
  have he := h.add_variance hi hw (show 0 ≤ second ν from integral_nonneg (fun _ => sq_nonneg _))
  unfold paid
  linarith

end Recovery
end Zolotarev.Cut
