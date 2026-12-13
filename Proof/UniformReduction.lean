module

public import Proof.UniformComparison
public import Proof.UniformCut

@[expose] public section

/-! No optimization over unrestricted laws remains in the hypotheses.
The reference integral in Small.room depends on the matched Bernoulli
law only. The lower bound c may be any test value for CQ(n). -/
noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

open Bridge Zolotarev.Small

def Localized (p z u : ℝ) : Prop :=
  p ∈ Icc (0.376:ℝ) 0.46 ∧ z ∈ Icc (-0.54:ℝ) 0 ∧ u ≤ 0.023

def ReferenceBound (d : ℕ) (c : ℝ) : Prop :=
  ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → B P < 2 →
    ∀ H : ℝ, 0 < room d c P H →
    Localized (p P) (H*r P) (sampleSize d * room d c P H)

theorem of_reference {c : ℝ} (hn : 19 ≤ sampleSize d)
    (hc : 0.4075 ≤ c) (hl : c ≤ CQ (sampleSize d)) (h : ReferenceBound d c) :
    optimalConstant (sampleSize d) = CQ (sampleSize d) := by
  apply equality_of_window hn (by linarith)
  intro P hP x hx
  have hm := standard_iff.mp hP
  have ha := above_raw hP hl hx
  have hr := Span.third_moment hn (hc.trans hl) hP hx
  have hs := broad hn hm ha hc hr.le
  have he := hx.excess_pos hP
  have hb : B P < 2 := by unfold excess at he;linarith
  obtain ⟨hp,hz,hu⟩ := h P hP hb _ (lt_of_lt_of_le (mul_pos (by norm_num) he) hs)
  have hi := budget hn hm ha hc hr.le ⟨by linarith [hp.1],by linarith [hp.2]⟩ hu
  refine ⟨hp,hz,?_⟩
  have hn' : (19:ℝ) ≤ sampleSize d := by exact_mod_cast hn
  linarith only [hi,mul_le_mul_of_nonneg_right hn' he.le,he]

theorem for_size {c : ℝ} (hn : 19 ≤ n)
    (hc : 0.4075 ≤ c) (hl : c ≤ CQ n) (h : ReferenceBound (n-3) c) :
    optimalConstant n = CQ n := by
  have he : sampleSize (n-3) = n := by unfold sampleSize; omega
  have hu := of_reference (d := n-3) (by rwa [he]) hc (by rwa [he]) h
  rwa [he] at hu

end Zolotarev.Uniform
