module

public import Proof.Zolotarev.CentralRates

@[expose] public section

/-! No rate in the central limit theorem is required for the local step.
Both signs of a sufficiently small standardized displacement are allowed. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.Central

open Set Real MeasureTheory

variable {μ ν : Measure ℝ} {w x p : ℝ} {n : ℕ}

theorem select (hn : 100 ≤ n) (hp : p ∈ Icc (0.41:ℝ) 0.44)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hs : variance μ ν p ≤ 0.025*w) (hx : |x| ≤ 0.04) :
    ∃ d : LocalRow, d.Safe n (0.49*√n) ∧ d.Fits n μ ν p (√w/4) (x*√n*√w) := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hroot : 10 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hw₀ : 0.2419 ≤ w := by nlinarith [hp.1,hp.2]
  have hw₁ : w ≤ 0.257 := by nlinarith [sq_nonneg (p-1/2)]
  have hw₂ : √w ≤ 0.508 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hy : √w/4 ∈ Icc a 0.127 := by
    have hh : 0.4916 ≤ √w := Real.le_sqrt_of_sq_le (by linarith)
    unfold a
    constructor <;> linarith
  have hz : |x*√(n:ℝ)*√w| ≤ 0.025*√n := by
    rw [mul_right_comm,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg w),
      abs_of_nonneg (sqrt_nonneg (n:ℝ))]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hx hw₂ (sqrt_nonneg _) (by norm_num)).trans (by norm_num)) (by positivity)
  have hr : x*√(n:ℝ)*√w ∈ Icc (-(0.125*√n)) (max 0 (0.125*√n-1)) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    exact ⟨by linarith,le_max_of_le_right (by linarith)⟩
  have hrel : variance μ ν p ≤ p*(1-p)*(0.025/(1-0.025)) := by linarith
  have hcost (z : ℝ) (h : 0.41*z ≤ variance μ ν p) :
      n*z ≤ 0.016*√(n:ℝ)^2 := by
    rw [he,mul_comm (0.016:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hl : 0 ≤ second μ := integral_nonneg (fun _ => sq_nonneg _)
  have hu : 0 ≤ second ν := integral_nonneg (fun _ => sq_nonneg _)
  have h₀ := hcost (second μ) (by
    unfold variance
    nlinarith [hp.1,hp.2])
  have h₁ := hcost (second ν) (by
    unfold variance
    nlinarith [hp.1,hp.2])
  have h₂ := hcost (variance μ ν p) (by linarith)
  rcases le_total (second μ) (second ν) with h|h
  · exact ⟨row √n true,safe hn hroot he true,hp,hy,hr,hrel,h₂,h₀,h₁,
      fun hg => (hg.not_ge h).elim,fun _ => rfl⟩
  · exact ⟨row √n false,safe hn hroot he false,hp,hy,hr,hrel,h₂,h₀,h₁,
      fun _ => rfl,fun hg => (hg.not_ge h).elim⟩

end Zolotarev.Cut.LocalRow.Central
