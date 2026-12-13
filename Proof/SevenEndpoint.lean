module

public import Proof.SevenLower
public import Proof.BerryBridge
public import BerryEsseen.Targets

@[expose] public section

/-!
Interface between localization and the two-point theorem. A positive
closed-CDF error is enough, even for laws with atoms. A law with zero
moment excess is identified by its characteristic function.
-/

noncomputable section
namespace Zolotarev.Bridge

open MeasureTheory Set Real BerryEsseen Cut

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {x : ℝ}

theorem zero_excess (hP : StandardizedLaw P) (he : Match.excess P = 0) :
    ∃ (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1), P = standardizedBernoulli p hp := by
  have hm := standard_iff.mp hP
  have hp : Match.p P ∈ Ioo (0:ℝ) 1 := ⟨hm.p_pos,by linarith [hm.q_pos,hm.p_add_q]⟩
  have hq : 1-Match.p P = Match.q P := by linarith [hm.p_add_q]
  refine ⟨_,hp,Subtype.ext ?_⟩
  change (P : Measure ℝ) = (standardizedBernoulli _ _ : Measure ℝ)
  rw [standardizedBernoulli_coe,hq,add_comm,neg_div]
  change (P : Measure ℝ) = Match.binary P
  let := hm.binary_prob
  apply Measure.ext_of_charFun
  funext t
  have hz := hm.charFun_bound t
  rw [he,zero_mul,zero_div] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

def Beats (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : Prop :=
  CQ n*thirdAbsoluteMoment P < √n*(closedCDF (normalizedSumLaw P n) x - gaussianCDF x)

lemma Beats.excess_pos (hb : Beats P n x) (hP : StandardizedLaw P) : 0 < Match.excess P := by
  rcases ((standard_iff.mp hP).excess_nonneg).eq_or_lt with he|he
  · obtain ⟨p,hp,rfl⟩ := zero_excess hP he.symm
    rw [Beats,thirdAbsoluteMoment_standardizedBernoulli] at hb
    exact (hb.not_ge (binary_error hp n x)).elim
  · exact he

theorem equality_of_no_beats (hn : 0 < n)
    (h : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ, ¬ Beats P n x) :
    optimalConstant n = CQ n := by
  refine le_antisymm ((fixedIndexUpperBound_iff_optimalConstant_le n hn (CQ n)).mp ?_) (CQ_le n)
  intro P hP x
  have ha := le_of_not_gt (h P hP x)
  have hb := le_of_not_gt (h (reflectedLaw P) hP.reflected (-x))
  rw [gaussianCDF_neg,thirdAbsoluteMoment_reflectedLaw] at hb
  have hs := sqrt_pos_of_pos (show (0:ℝ) < n by exact_mod_cast hn)
  have hc := mul_le_mul_of_nonneg_left (one_sub_closedCDF_le_reflectedSum_neg P n x) hs.le
  rw [cdfError,abs_le]
  exact ⟨by rw [neg_le,le_div_iff₀ hs]; linarith only [hb,hc],
    by rw [le_div_iff₀ hs]; linarith only [ha]⟩

/-- The witness involves only the law, the threshold and scalar estimates. -/
def HasCut (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ (μ ν : ProbabilityMeasure ℝ) (s : Rates) (p y r u τ N V R E m S : ℝ),
    Groups μ ν p y (thirdAbsoluteMoment P) ∧
    Rescaled P μ ν p (p*(1-p)+variance μ ν p) ∧
    LocalBounds s n μ ν p y r u τ N V R E m S ∧
    x = r/√(n*(p*(1-p)+variance μ ν p))

theorem HasCut.strict (hc : HasCut P n x) (hH : 99/100 ≤ normalScale * CQ n) :
    √n*(closedCDF (normalizedSumLaw P n) x - gaussianCDF x) < CQ n*thirdAbsoluteMoment P := by
  obtain ⟨μ,ν,s,p,y,r,u,τ,N,V,R,E,m,S,g,hr,b,rfl⟩ := hc
  have hn : 0 < n := by have := b.size; omega
  exact closed_strict b g hr normalScale_pos normal_bell (binary_bound b.prob_open hn) hH

def SevenWindow (P : ProbabilityMeasure ℝ) (x : ℝ) : Prop :=
  Match.p P ∈ Icc (42/100:ℝ) (471/1000) ∧
  x*√7*Match.r P ∈ Icc (-(55/100):ℝ) 0 ∧
  7*Match.excess P ≤ 11/100

theorem seven_of_localization
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      Beats P 7 x → 0 < Match.excess P → SevenWindow P x)
    (splitLaw : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      0 < Match.excess P → SevenWindow P x → HasCut P 7 x) :
    optimalConstant 7 = CQ 7 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  have he := hb.excess_pos hP
  have hc := splitLaw P hP x he (locate P hP x hb he)
  exact hb.not_ge (hc.strict seven_scale).le

end Zolotarev.Bridge
