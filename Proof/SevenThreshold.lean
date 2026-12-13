module

public import Proof.SevenActualSignal

@[expose] public section

/-! Bounds for the binomial shift and for its distance from the mean. -/

noncomputable section
namespace Zolotarev.Seven.Direct

open Frequency MeasureTheory ProbabilityTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y t : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

lemma rho_min (hm : Standard μ) : 1 ≤ ρ μ := by
  have hh : 1 ≤ B μ := by
    apply le_of_mul_le_mul_right _ hm.r_pos
    rw [binary_identity hm]
    nlinarith [radius_le hm,sq_nonneg (p μ-q μ),congrArg (fun w : ℝ => w^2) hm.p_add_q]
  exact hh.trans (sub_nonneg.mp hm.excess_nonneg)

theorem initial_range (m : Model) (hm : Standard μ)
    (ha : 0.395*ρ μ < √(m.n)*((iid μ m.n).real {x | S x ≤ H}-gaussianCDF (H/√(m.n)))) :
    position m μ H ∈ Icc (-3:ℝ) (m.n+1) ∧ H*r μ ∈ Icc (-7:ℝ) 5 := by
  obtain ⟨hl,hu⟩ := size_bounds m
  have hh : √(m.n:ℝ) ≤ 4.25 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hn : (0:ℝ) < m.n := by linarith
  have hs := Real.sqrt_pos_of_pos hn
  have he : 0.0925 < (iid μ m.n).real {x | S x ≤ H} - gaussianCDF (H/√(m.n)) := by
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [ha,hh,rho_min hm]
  have h₂ : H ≤ 2*√(m.n:ℝ) := by
    by_contra! h
    have hc := upper_tail (show 2 ≤ H/√(m.n:ℝ) by rw [le_div_iff₀ hs]; linarith)
    have hv : (iid μ m.n).real {x | S x ≤ H} ≤ 1 := measureReal_le_one
    linarith only [he,hc,hv]
  have h₁ : H^2 ≤ 10.82*m.n := by
    rcases le_total 0 H with hp|hp
    · nlinarith [sq_sqrt hn.le]
    · have hf := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => sq_nonneg (S x)) (iid_memLp hm m.n).integrable_sq (H^2)
      rw [second_S hm] at hf
      have ht : (iid μ m.n).real {x | S x ≤ H} ≤ (iid μ m.n).real {x | H^2 ≤ S x^2} := by
        refine measureReal_mono ?_
        intro x hx
        change S x ≤ H at hx
        change H^2 ≤ S x^2
        nlinarith
      have hc : 0.0925 ≤ (iid μ m.n).real {x | H^2 ≤ S x^2} := by
        linarith only [he,ht,cdf_nonneg (H/√(m.n))]
      linarith only [hf,mul_le_mul_of_nonneg_left hc (sq_nonneg H),hn]
  have hr := radius_le hm
  have hr' := hm.r_pos
  have hp := hm.p_pos
  have hq := hm.q_pos
  have hg : (H*r μ)^2 ≤ 10.82*(m.n*p μ) := by
    rw [mul_pow,← mul_assoc]
    have ht : r μ ^ 2 ≤ p μ := by
      rw [hm.r_sq]
      nlinarith [hm.p_add_q]
    exact mul_le_mul h₁ ht (sq_nonneg _) (by positivity)
  have hk : (√(m.n:ℝ)*r μ)^2 ≤ m.n*q μ := by
    rw [mul_pow,sq_sqrt hn.le,hm.r_sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hm.p_add_q]) hn.le
  rw [position]
  have hT := mul_le_mul_of_nonneg_right h₂ hr'.le
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have hh' : H*r μ ≥ -(m.n*p μ+3) := by
      nlinarith [sq_nonneg (m.n*p μ-3),mul_pos hn hp]
    linarith
  · linarith only [hT,hk,sq_nonneg (√(m.n:ℝ)*r μ-1),
      congrArg (fun z : ℝ => m.n*z) hm.p_add_q]
  · have hx : -14 ≤ H := by nlinarith
    linarith only [hr,mul_le_mul_of_nonneg_right hx hr'.le]
  · linarith only [hT,mul_le_mul hh hr hr'.le (by norm_num)]

theorem position_range (m : Model) (hm : Standard μ)
    (ha : 0.4*ρ μ < √(m.n)*((iid μ m.n).real {x | S x ≤ H}-gaussianCDF (H/√(m.n)))) :
    position m μ H ∈ Icc (-3:ℝ) (m.n+1) ∧ H*r μ ∈ Icc (-7:ℝ) 5 :=
  initial_range m hm (by linarith only [rho_min hm,ha])

theorem within_at (m : Model) (hm : Standard μ) (_hp : Wide μ)
    (ha : 0.4*ρ μ < √(m.n)*((iid μ m.n).real {x | S x ≤ H}-gaussianCDF (H/√(m.n))))
    (hm₇ : m.n ≤ 7 := by decide) :
    position m μ H ∈ Icc (-3:ℝ) 10 := by
  have ht := (position_range m hm ha).1
  have h : (m.n:ℝ) ≤ 7 := by exact_mod_cast hm₇
  exact ⟨ht.1,by linarith [ht.2]⟩

theorem within (hm : Standard μ) (ha : Above μ H) (hp : Wide μ) :
    location μ H ∈ Icc (-3:ℝ) 10 := by
  have h : 0.4*ρ μ < √7*((iid μ 7).real {x | S x ≤ H}-gaussianCDF (H/√7)) := by
    rw [Above,lowConstant] at ha
    linarith only [ha,rho_min hm]
  have hh := within_at atSeven hm hp (H := H)
    (by simpa only [show atSeven.n = 7 from rfl,Nat.cast_ofNat] using! h)
  simpa only [position,location,show atSeven.n = 7 from rfl,Nat.cast_ofNat] using hh

end Zolotarev.Seven.Direct
