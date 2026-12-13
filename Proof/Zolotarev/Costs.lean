module

public import Proof.Zolotarev.Integrated
public import Proof.Zolotarev.Mesh

@[expose] public section

/-! Composition of the five derivative budgets for the generator test. -/

noncomputable section
namespace Zolotarev.Grid.Generator

open Set

structure Cost where
  Lp : ℝ
  Lh : ℝ
  Jp : ℝ
  Jh : ℝ
  Jξ : ℝ

namespace Cost

def valid (w : Cost) : Prop :=
  0 ≤ w.Lp ∧ 0 ≤ w.Lh ∧ 0 ≤ w.Jp ∧ 0 ≤ w.Jh ∧ 0 ≤ w.Jξ

def E₀ (w : Cost) : ℝ := (w.Lp * 0.002^2 + w.Lh * 0.02^2) / 8

def E (w : Cost) (Δ : ℝ) : ℝ :=
  w.E₀ + Δ * (w.Jξ * 0.03^2/8 + w.Jp * 0.002^2/8 + w.Jh * 0.02^2/8)

lemma baseline (w : Cost) (P : ℝ) (i j : ℕ) :
    (box P i j).error w.Lp w.Lh = w.E₀ := by
  unfold Rect.error Error E₀
  rw [h_width,p_width]
  ring

lemma combined (w : Cost) (P Δ : ℝ) (i j k : ℕ) :
    (box P i j).error (w.Lp + Δ * w.Jp) (w.Lh + Δ * w.Jh) +
      Error (ξAt k) (ξAt (k+1)) (Δ * w.Jξ) = w.E Δ := by
  unfold Rect.error Error E E₀
  rw [h_width,p_width,ξ_width]
  ring

end Cost

def endpoint (F J : ℝ → ℝ → ℝ) (Δ : ℝ) (u v : ℝ) := F u v + Δ * J u v

lemma merge {b : Rect} {w : Cost} {F J : ℝ → ℝ → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hF : b.bounds w.Lp w.Lh F) (hJ : b.bounds w.Jp w.Jh J) :
    b.bounds (w.Lp + Δ*w.Jp) (w.Lh + Δ*w.Jh) (endpoint F J Δ) :=
  ⟨fun y hy => (hF.1 y hy).add ((hJ.1 y hy).scale hΔ),
   fun x hx => (hF.2 x hx).add ((hJ.2 x hx).scale hΔ)⟩

lemma add_base_weighted {l r R a Δ B : ℝ} {J : ℝ → ℝ} (hΔ : 0 ≤ Δ)
    (hj : Curvature l r ((l+a)*R) (fun x => (x+a)*J x)) :
    Curvature l r ((l+a)*(Δ*R)) (fun x => (x+a)*(B+Δ*J x)) := by
  have he (x : ℝ) : (x+a)*(B+Δ*J x) = B*x + B*a + Δ*((x+a)*J x) := by ring
  simp_rw [he]
  rw [show (l+a)*(Δ*R) = Δ*((l+a)*R) by ring]
  exact (hj.scale hΔ).affine_add B (B*a)

/-- A box test at the upper excess endpoint. Here F is the baseline
after subtraction of the binary charge, and J is the slope after
subtraction of the per-unit moment charge. -/
theorem box_test {w : Cost} {P p h ξ Δ C : ℝ} {i j k : ℕ}
    {F : ℝ → ℝ → ℝ} {J : ℝ → ℝ → ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    (hw : w.valid) (hΔ : 0 ≤ Δ)
    (hp : (box P i j).inside p h) (hx : ξ ∈ Icc (ξAt k) (ξAt (k+1)))
    (hF : (box P i j).bounds w.Lp w.Lh F)
    (hJ : (box P i j).bounds w.Jp w.Jh (fun u v => J u v ξ))
    (ha : ∀ u v, (box P i j).vertex u v → 0 < ξAt k + a u v)
    (hξ : ∀ u v, (box P i j).vertex u v →
      Curvature (ξAt k) (ξAt (k+1)) ((ξAt k + a u v) * w.Jξ)
        (fun x => (x + a u v) * J u v x))
    (hv : ∀ u v, (box P i j).vertex u v → ∀ x, x = ξAt k ∨ x = ξAt (k+1) →
      F u v + Δ * J u v x + w.E Δ < C) :
    F p h + Δ * J p h ξ < C := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hw
  refine weighted_box (F := fun u v x => F u v + Δ * J u v x) hp hx
    (add_nonneg h₁ (mul_nonneg hΔ h₃)) (add_nonneg h₂ (mul_nonneg hΔ h₄))
    (mul_nonneg hΔ h₅) (merge (w := w) hΔ hF hJ) ha
    (fun u v huv => add_base_weighted hΔ (hξ _ _ huv)) ?_
  intro u v huv x hx'
  rw [w.combined]
  exact hv u v huv x hx'

/-- The factor 36 used by the numerical test follows already from
the product rule. The normalized numerator is ξ times a bounded
curve plus a term independent of ξ. -/
lemma numerator_bound {l r x a y : ℝ} (hl : 0 ≤ l) (hr : r ≤ l+0.03)
    (hx : x ∈ Icc l r) (ha : 1/8 ≤ a) (hy : |y| ≤ 44/7)
    {G H : ℂ} (hg : ‖G‖ ≤ |y|/4) (hh : ‖H‖ ≤ y^2/10) :
    ‖(x : ℂ)*H + 2*G‖ ≤ (l+a)*36 := by
  have hx' := hl.trans hx.1
  have h₁ : ‖H‖ ≤ 4 := by nlinarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx']
  norm_num
  linarith [mul_le_mul_of_nonneg_left h₁ hx',hx.2]

end Zolotarev.Grid.Generator
