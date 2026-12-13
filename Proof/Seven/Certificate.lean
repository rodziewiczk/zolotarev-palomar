module

public import Proof.Seven.Estimates

@[expose] public section

namespace Zolotarev.Seven
noncomputable section

/-- A quadratic test in the original power basis, with a rounding reserve
of three parts in a trillion times 1+h² after division by the scale. -/
def viable (p u γ : ℝ) (j : ℕ) : Prop :=
  allowance (u-1/3) ≤ score (raw p) (rate*γ*denom) j (u-1/3)

/-- The polynomial localization for n=7. No covering, coefficient or
finite arithmetic hypotheses remain. The analytic input uses only the
four principal approximating polynomials and the five price corrections. -/
theorem certificate (p u γ : ℝ) (hp : p ∈ Set.Icc (14/100:ℝ) (86/100))
    (hg : γ^2 * denom ≤ raw p 0 - 10000) :
    raw p 1 + rate*γ*denom ≤ 10000 ∧
    (viable p u γ 0 →
      (34/100 < p ∧ p < 471/1000) ∧ (0 < u ∧ u < 57/100) ∧
      ¬viable p u γ 1 ∧ ¬viable p u γ 2 ∧ ¬viable p u γ 3 ∧
      (viable p u γ 4 → 42/100 < p ∧ u < 55/100) ∧ ¬viable p u γ 5) := by
  obtain ⟨c,hc,t,ht,he,hl,hr⟩ := covered hp
  have hw := box_valid _ hc
  have hb := endpoints _ hc
  have herr : ∀ i < 14, |raw p i - ctrl c t i| ≤ 10000 := by
    rw [he]
    exact fun _ hi => enclosure (all_linked _ hc) hb.1 hb.2 ht hi
  have hr0 := (abs_le.mp (herr 0 (by decide))).2
  have hf := fee hw ht (γ := γ) (by linarith only [hg,hr0])
  have hexc {j : ℕ} (hj : Test c.mode (u-1/3) j) : ¬ viable p u γ j := by
    have hh := control_test hw ht hj
    have hi : j ≤ 5 := by cases hj <;> decide
    have hs := score_error herr hf hi (u-1/3)
    unfold viable
    linarith only [hh,hs]
  constructor
  · have h₁ := (abs_le.mp (herr 1 (by decide))).2
    linarith only [h₁,hf,(radius_control hw ht).2]
  intro hv
  have hm : c.mode ≠ 0 := fun h => hexc (.dead h) hv
  have hd := hw
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hd
  obtain ⟨⟨hs,hb'⟩,hm'⟩ := hd.1.2.resolve_left hm
  have hs' : (5440:ℝ) < c.left := by exact_mod_cast hs
  have hb'' : (c.right:ℝ) < 7536 := by exact_mod_cast hb'
  refine ⟨⟨by linarith only [hs',hl],by linarith only [hb'',hr]⟩,
    ⟨?_,?_⟩,hexc (.cap hm),hexc (.prev hm),hexc (.next hm),?_,hexc (.budget hm)⟩
  · exact lt_of_not_ge (fun h => hexc (.low hm (by linarith only [h])) hv)
  · exact lt_of_not_ge (fun h => hexc (.high hm (by linarith only [h])) hv)
  · intro h4
    have hm2 : c.mode = 2 := by
      by_contra ht'
      exact hexc (.left hm ht') h4
    have hh := (hm'.resolve_left (by omega)).2
    have hh' : (6720:ℝ) < c.left := by exact_mod_cast hh
    exact ⟨by linarith only [hh',hl],
      lt_of_not_ge (fun h => hexc (.right hm (by linarith only [h])) h4)⟩

end
end Zolotarev.Seven
