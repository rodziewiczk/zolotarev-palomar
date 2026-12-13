module

public import Proof.Zolotarev.SineFloor
public import Proof.Zolotarev.IntegerGrid
public import Proof.Zolotarev.Mesh

@[expose] public section

/-!
The three stages and rectangular tests of phase_check.py. The phase
test is required in addition to the two coarse tests, not in place of
one of them. The 93 reciprocal-scale bands are indexed from 163 to 255.
-/

noncomputable section
namespace Zolotarev.Grid.PhaseCheck

open Set MeasureTheory Match Phase Frequency
open scoped Real

abbrev Bin := Fin 93

def lo (j : Bin) : ℝ := 512 / ((j.val:ℝ) + 164)
def hi (j : Bin) : ℝ := 512 / ((j.val:ℝ) + 163)

theorem bins {D : ℝ} (hd : D ∈ Icc (2:ℝ) 3.13) : ∃ j, D ∈ Icc (lo j) (hi j) := by
  have hp : 0 < D := by linarith [hd.1]
  have hx : 512 / D ∈ Icc (163:ℝ) (163 + (93:ℕ)*1) := by
    constructor
    · rw [le_div_iff₀ hp]
      linarith [hd.2]
    · rw [div_le_iff₀ hp]
      norm_num
      linarith [hd.1]
  obtain ⟨i,hi,hx₀,hx₁⟩ := Generator.mesh_cover (by decide) (by norm_num) hx
  refine ⟨⟨i,hi⟩,?_⟩
  rw [le_div_iff₀ hp] at hx₀
  rw [div_le_iff₀ hp] at hx₁
  constructor
  · rw [lo,div_le_iff₀ (by positivity)]
    linarith
  · rw [PhaseCheck.hi,le_div_iff₀ (by positivity)]
    linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
theorem scale_bin {lam : ℝ} (hv : Valid μ lam) (hd : costScale μ lam ≤ 3.13) :
    ∃ j, costScale μ lam ∈ Icc (lo j) (hi j) := by
  have he : 2 ≤ period μ := by
    rw [period,le_div_iff₀ hm.r_pos]
    linarith [radius_le hm]
  exact bins ⟨he.trans (le_add_of_nonneg_right (mul_nonneg hv.lam_nn hm.excess_nonneg)),hd⟩

def periodAt (p : ℝ) := 1 / Real.sqrt (p*(1-p))

include hm in
lemma period_left {x : ℝ} (hx : 0 < x) (h : x ≤ p μ) (hp : p μ ≤ 0.48) :
    period μ ≤ periodAt x := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hx (by linarith)))
  apply Real.sqrt_le_sqrt
  rw [show q μ = 1-p μ by linarith [hm.p_add_q]]
  nlinarith

structure Window where
  pl : ℝ
  pr : ℝ
  zl : ℝ
  zr : ℝ
  x : ℝ

def target (n : ℕ) : Window :=
  if n = 3 then ⟨0.386,0.470,-0.41,-0.16,0.126⟩
  else if n = 5 ∨ n = 7 then ⟨0.420,0.470,-0.55,0,0.100⟩
  else if n = 6 ∨ n = 8 then ⟨0.380,0.450,-0.55,0,0.070⟩
  else ⟨0.370,0.460,-0.55,0,0.190⟩

lemma target_pos (n : ℕ) : 0 < (target n).x := by
  unfold target
  split_ifs <;> norm_num

structure Row where
  n : ℕ
  height : ℝ
  c : ℝ
  fee94 : Bin → ℝ
  fee77 : Bin → ℝ
  fee74 : Bin → ℝ

namespace Row

variable (d : Row)

def start : Rect :=
  ⟨0.14,0.86,0.14*d.n-d.height/2,0.86*d.n+d.height/2⟩

def discarded (b : Rect) :=
  d.height/2 < b.y₀ - d.n*b.x₁ ∨ b.y₁ - d.n*b.x₀ < -d.height/2

def free (b : Rect) :=
  0.34 ≤ b.x₀ ∧ b.x₁ ≤ 0.48 ∧
  -0.585 < b.y₀ - d.n*b.x₁ ∧ b.y₁ - d.n*b.x₀ < 0.045

def inside (b : Rect) :=
  (target d.n).pl ≤ b.x₀ ∧ b.x₁ ≤ (target d.n).pr ∧
  (target d.n).zl ≤ b.y₀ - d.n*b.x₁ ∧ b.y₁ - d.n*b.x₀ ≤ (target d.n).zr

def goal (p z δ : ℝ) :=
  p ∈ Icc (target d.n).pl (target d.n).pr ∧
  z ∈ Icc (target d.n).zl (target d.n).zr ∧ d.n*δ < (target d.n).x

def penalty (fee : Bin → ℝ) (lam l a D pen : ℝ) :=
  ∀ j, lo j ≤ D → fee j < d.c ∧ pen ≤ max a ((lo j-l)/lam)*(d.c-fee j)

def coarse (b : Rect) (pen : ℝ) :=
  ∃ l, periodAt b.x₀ ≤ l ∧
    d.penalty d.fee94 0.94 l 0.15 3.13 pen ∧
    d.penalty d.fee77 0.77 l 0.06 2.23 pen

def phaseTest (b : Rect) (corr : ℝ) :=
  ∃ a B C y l x₀ π₀ i, 0 ≤ a ∧ 0 < B ∧ 0 < C ∧
    periodAt b.x₀ ≤ l ∧ (∀ j, lo j ≤ l+0.045 → a ≤ d.c-d.fee74 j) ∧
    bUpper d.n ≤ B ∧ C ≤ cLower d.n ∧ 0 ≤ π₀ ∧ π₀ ≤ π ∧
    y ≤ 2*sin7 (π₀ * clearance i b.y₀ b.y₁) ∧
    (x₀ = 0 ∨ (x₀ = (target d.n).x ∧ d.inside b)) ∧
    d.n*corr ≤ a*x₀ + price a B C (max (y-B*x₀) 0)

def leaf (U : ℝ → ℝ → ℝ) (b : Rect) :=
  d.discarded b ∨ Localization.Row.test b U 0 ∨
    (d.free b ∧ ∃ pen corr, Localization.Row.test b U pen ∧
      Localization.Row.test b U corr ∧ d.coarse b pen ∧ d.phaseTest b corr)

def comparison (μ : Measure ℝ) (H value : ℝ) : Prop :=
  (∀ j, Valid μ 0.94 → costScale μ 0.94 ∈ Icc (lo j) (hi j) →
    d.fee94 j < d.c ∧ (d.c-d.fee94 j)*excess μ ≤ value) ∧
  (∀ j, Valid μ 0.77 → costScale μ 0.77 ∈ Icc (lo j) (hi j) →
    (d.c-d.fee77 j)*excess μ ≤ value) ∧
  (∀ j, Valid μ 0.74 → excess μ ≤ 0.06 → costScale μ 0.74 ∈ Icc (lo j) (hi j) →
    (d.c-d.fee74 j)*(d.n*excess μ) +
      d.n * Real.sqrt d.n * ((∫ x, majorant ((H-S x) / costScale μ 0.74) ∂iid μ d.n) -
        (iid μ d.n).real {x | S x ≤ H}) ≤ d.n*value)

end Row
end Zolotarev.Grid.PhaseCheck
