module

public import Proof.Zolotarev.Interpolation

@[expose] public section

/-! A one-sided test near a stationary jump with a cubic error bound. -/

noncomputable section
namespace Zolotarev.Grid

open Set

variable {F G H J : ℝ → ℝ} {M d x : ℝ}

private lemma integrate_nonpos (hx : 0 ≤ x)
    (hd : ∀ y ∈ Icc 0 x, HasDerivAt F (G y) y)
    (hn : ∀ y ∈ Icc 0 x, G y ≤ 0) : F x ≤ F 0 := by
  have hc : ContinuousOn F (Icc 0 x) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hc
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hn y (interior_subset hy))
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

private lemma stationary_right (hx : x ∈ Icc 0 d)
    (d₁ : ∀ y ∈ Icc 0 d, HasDerivAt F (G y) y)
    (d₂ : ∀ y ∈ Icc 0 d, HasDerivAt G (H y) y)
    (d₃ : ∀ y ∈ Icc 0 d, HasDerivAt H (J y) y)
    (hb : ∀ y ∈ Icc 0 d, J y ≤ M) (hg : G 0 = 0) :
    F x ≤ F 0 + H 0 * x^2 / 2 + M * x^3 / 6 := by
  have hH (u : ℝ) (hu : u ∈ Icc 0 d) : H u ≤ H 0 + M*u := by
    have hh := integrate_nonpos (F := fun y => H y - M*y) (G := fun y => J y - M)
      hu.1 (fun y hy => by
        simpa using! (d₃ y ⟨hy.1,hy.2.trans hu.2⟩).sub ((hasDerivAt_id' y).const_mul M))
      (fun y hy => sub_nonpos.mpr (hb y ⟨hy.1,hy.2.trans hu.2⟩))
    linarith
  have hG (u : ℝ) (hu : u ∈ Icc 0 d) : G u ≤ H 0 * u + M/2 * u^2 := by
    have hh := integrate_nonpos (F := fun y => G y - H 0*y - M/2*y^2)
      (G := fun y => H y - H 0 - M*y) hu.1 (fun y hy => by
        convert ((d₂ y ⟨hy.1,hy.2.trans hu.2⟩).sub ((hasDerivAt_id' y).const_mul (H 0))).sub
          (((hasDerivAt_id' y).pow 2).const_mul (M/2)) using 1
        ring) (fun y hy => by linarith [hH y ⟨hy.1,hy.2.trans hu.2⟩])
    linarith
  have hh := integrate_nonpos (F := fun y => F y - H 0/2*y^2 - M/6*y^3)
    (G := fun y => G y - H 0*y - M/2*y^2) hx.1 (fun y hy => by
      convert ((d₁ y ⟨hy.1,hy.2.trans hx.2⟩).sub
        (((hasDerivAt_id' y).pow 2).const_mul (H 0/2))).sub
        (((hasDerivAt_id' y).pow 3).const_mul (M/6)) using 1
      ring) (fun y hy => by linarith [hG y ⟨hy.1,hy.2.trans hx.2⟩])
  linarith

theorem stationary_upper (hx : |x| ≤ d)
    (d₁ : ∀ y ∈ Icc (-d) d, HasDerivAt F (G y) y)
    (d₂ : ∀ y ∈ Icc (-d) d, HasDerivAt G (H y) y)
    (d₃ : ∀ y ∈ Icc (-d) d, HasDerivAt H (J y) y)
    (hb : ∀ y ∈ Icc (-d) d, |J y| ≤ M) (hg : G 0 = 0)
    (ht : H 0 + M*d/3 ≤ 0) : F x ≤ F 0 := by
  have hd := (abs_nonneg x).trans hx
  have hM := (abs_nonneg (J 0)).trans (hb 0 ⟨by linarith,hd⟩)
  have he : F x ≤ F 0 + H 0 * |x| ^ 2 / 2 + M * |x| ^ 3 / 6 := by
    rcases le_total 0 x with hx' | hx'
    · have hsub : Icc 0 d ⊆ Icc (-d) d := Icc_subset_Icc_left (by linarith)
      rw [abs_of_nonneg hx'] at hx ⊢
      exact stationary_right ⟨hx',hx⟩ (fun y hy => d₁ y (hsub hy))
        (fun y hy => d₂ y (hsub hy)) (fun y hy => d₃ y (hsub hy))
        (fun y hy => (le_abs_self _).trans (hb y (hsub hy))) hg
    · have hn (y : ℝ) (hy : y ∈ Icc 0 d) : -y ∈ Icc (-d) d :=
        ⟨neg_le_neg hy.2,by linarith [hy.1]⟩
      rw [abs_of_nonpos hx'] at hx ⊢
      have hh := stationary_right (F := fun y => F (-y)) (G := fun y => -G (-y))
        (H := fun y => H (-y)) (J := fun y => -J (-y))
        (show -x ∈ Icc 0 d from ⟨neg_nonneg.mpr hx',hx⟩)
        (fun y hy => by
          simpa [Function.comp_def] using! (d₁ (-y) (hn y hy)).comp y (hasDerivAt_id' y).neg)
        (fun y hy => by
          simpa [Function.comp_def] using! ((d₂ (-y) (hn y hy)).comp y (hasDerivAt_id' y).neg).neg)
        (fun y hy => by
          simpa [Function.comp_def] using! (d₃ (-y) (hn y hy)).comp y (hasDerivAt_id' y).neg)
        (fun y hy => (neg_le_abs _).trans (hb _ (hn y hy))) (by simp [hg])
      simpa only [neg_neg,neg_zero] using hh
  have hm : H 0 + M * |x| / 3 ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hx hM]
  linear_combination he + |x|^2 / 2 * hm

theorem generator_near (hx : |x| ≤ 0.06)
    (d₁ : ∀ y ∈ Icc (-0.06) 0.06, HasDerivAt F (G y) y)
    (d₂ : ∀ y ∈ Icc (-0.06) 0.06, HasDerivAt G (H y) y)
    (d₃ : ∀ y ∈ Icc (-0.06) 0.06, HasDerivAt H (J y) y)
    (hb : ∀ y ∈ Icc (-0.06) 0.06, |J y| ≤ M) (hg : G 0 = 0)
    (ht : H 0 + M/50 < 0) : F x ≤ F 0 :=
  stationary_upper hx d₁ d₂ d₃ hb hg (by linarith)

end Zolotarev.Grid
