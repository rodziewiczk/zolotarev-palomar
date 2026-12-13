module

public import Proof.FamilyCut
public import Proof.FamilyModels
public import Proof.SmallComparison
public import Proof.SevenThreshold
public import Proof.SevenMeshCover

@[expose] public section

/-! Common localization theorem. The shift and two affine prices enter
linearly, so the numerical work concerns only the vertices of each box. -/

noncomputable section
namespace Zolotarev.Family

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Seven.Comparison (sampleSize A)
open Grid (familyTests)

variable {m : Model} {k d : ℕ} {u t X c H : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma unpack {b : Bool} (hk : √(m.n) ≤ k/1000) (hx : 0 ≤ X)
    (hs : Grid.Safe (familyTests m k) b X (Grid.axis (familyTests m k) u t)) :
    √(m.n)*X < 0.001927 ∧
    √(m.n)*X < 0.146*(0.68*(u-0.378)) ∧ √(m.n)*X < 0.146*(0.299*(0.475-u)) := by
  have hn : (0:ℝ) < m.n := by linarith [(size_bounds m).1]
  have hv := mul_le_mul_of_nonneg_right hk hx
  norm_num [Grid.Safe,Grid.axis,familyTests] at hs
  obtain ⟨hl,ha,hb⟩ := hs
  refine ⟨?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_left _ hn.le <;>
    linarith only [hl,ha,hb,hn,mul_le_mul_of_nonneg_left hv hn.le]

def Strip (m : Model) (k : ℕ) :=
  Grid.Covers (familyTests m k) 917504 5636096 0 ((m.n+4)*Grid.unit)

lemma on_strip (h : Strip m k) (hp : u ∈ band) (ht : t ∈ Icc (-3:ℝ) (m.n+1))
    (hw : t-m.n*u ∈ Icc (-7:ℝ) 5) : Grid.Located (familyTests m k) u t := by
  apply h
  · norm_num [Grid.point,Grid.unit]
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · rw [show Grid.time 0 = -3 by norm_num [Grid.time,Grid.point],
      show Grid.time ((m.n+4)*Grid.unit) = m.n+1 by
        norm_num [Grid.time,Grid.point,Grid.unit]; ring]
    exact ht
  · exact Or.inr hw

def Allowance (m : Model) (d : ℕ) (c : ℝ) :=
  ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], Standard μ → Seven.Wide μ →
    A d (period μ) + quadratic m (p μ) ≤ c*B μ/√(m.n)

theorem locate (hn₀ : 8 ≤ m.n) (he : m.n = sampleSize d) (hk : √(m.n) ≤ k/1000)
    (hc : 0.40367 ≤ c) (h : Small.Prices d) (ha : Allowance m d c) (hs : Strip m k)
    (hm : Standard μ) (hr : ρ μ ≤ 2.13) (hb : Small.Above d c μ H) : Window μ H := by
  have hp := Seven.wide_range hm hr
  have hn : (0:ℝ) < m.n := by linarith [(size_bounds m).1]
  have hU := actual_at m d he hm H (ha hm hp)
  have hz : Small.room d c μ H ≤ √(m.n)*net m (p μ) (position m μ H) := by
    apply le_of_mul_le_mul_left _ hn
    rw [Small.room,← he,← mul_assoc]
    exact hU
  have hu : 0 ≤ Small.room d c μ H :=
    (mul_nonneg (by norm_num) hm.excess_nonneg).trans (Small.start hm hb hc hr h)
  have hv := nonneg_of_mul_nonneg_right (hu.trans hz) (by positivity)
  have h₀ : 0.4*ρ μ < √(m.n)*((iid μ m.n).real {x | S x ≤ H}-gaussianCDF (H/√(m.n))) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by linarith : 0.4 ≤ c)
      (by linarith [rho_min hm] : 0 ≤ ρ μ)).trans_lt hb
  obtain ⟨ht,hw⟩ := position_range m hm h₀
  obtain ⟨hl,hp',hx,hy,b,ha',_⟩ :=
    on_strip hs (u := p μ) ⟨by linarith [hp.1],by linarith [hp.2]⟩ ht
      (by rw [position,add_sub_cancel_left]; exact hw) hv
  obtain ⟨s₁,s₂,s₃⟩ := unpack hk hv ha'
  norm_num [familyTests,position] at hp' hx hy
  have hl' : 0.34 < p μ := by
    simpa [familyTests,show ¬m.n ≤ 4 by omega] using hl
  have hf := Small.final_rate hm hb hc hr h ⟨hl'.le,by linarith only [hp']⟩
    (by linarith only [hz,s₁])
  exact ⟨⟨by linarith only [hu,hz,s₂],by linarith only [hp']⟩,
    ⟨by linarith only [hy],by linarith only [hx]⟩,by linarith only [hf,hz,s₁],
    by linarith only [hf,hz,s₂],by linarith only [hf,hz,s₃]⟩

theorem finish (he : m.n = sampleSize d) (hn : 8 ≤ m.n) (hk : √(m.n) ≤ k/1000)
    (hc : 0.40367 ≤ c) (hl : c < CQ m.n)
    (ht : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ, Small.Above d c P H → ρ P ≤ 2.13)
    (h : Small.Prices d) (ha : Allowance m d c) (hs : Strip m k) :
    optimalConstant m.n = CQ m.n := by
  apply equality hn (by linarith)
  intro P hP x hb
  have h' : Small.Above d c P (x*√(m.n)) := by
    rw [he] at hb hl ⊢
    exact Small.above_raw hP hl.le hb
  exact locate hn he hk hc h ha hs (standard_iff.mp hP) (ht P hP _ h') h'

end Zolotarev.Family
