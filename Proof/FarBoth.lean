module

public import Proof.FarCone
public import Proof.BoxBound

@[expose] public section

/-! No panel is needed beyond 12. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y X d Y R : ℝ} {P : Point}
variable {n : ℕ} {u p w : ℝ} {mode : Bool} {J W : Box}

lemma Far.direct (h : Far P v d X y R) (hx : 144 ≤ X) :
    P.val d X (y^2) ≤ 648*X^5*R^2 := by
  have hx' : 0 < X := by linarith
  have ht : |baseline P.s d X| ≤ 2*X := by
    have hh := aMul h.d1 (le_of_eq (abs_of_pos hx'))
    have hl := abs_le.mp hh
    unfold baseline
    rw [abs_le]
    constructor <;> linarith only [hl.1,hl.2,h.hp.range.1,h.hp.range.2,hx]
  have hz : y^2 ≤ 4 := by nlinarith only [h.y0,h.y2]
  have he : X ≤ X^4*R^2 := by
    have hd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.x (n := 3)) (one_le_pow₀ h.R1 (n := 2))
    linarith only [mul_le_mul_of_nonneg_left hd hx'.le]
  have hh := h.price (by linarith : 0.04 ≤ 2*X) ht
  linarith only [hh,h.hp.range.2,hx,he,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ X^4*R^2 by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ X^4*R^2 by positivity)]

lemma Window.far (h : Window n p v w mode J W) (hu : 12 < u) :
    need mode n p v w u ≤ 648*u^10*exp (-u^2/3) := by
  have hu' : 0 < u := by linarith
  unfold need
  split
  case isFalse => positivity
  case isTrue hy =>
    have hh := h.variance.1
    have hw : 0 < w := h.width_eq.symm ▸ width_pos h.size (by linarith)
    obtain ⟨P,hP,hE⟩ := point h.size h.identity h.variance h.width_eq hu' hy
    have hd : |1-2*p| ≤ 1 := by rw [abs_le];constructor <;> nlinarith only [h.identity,hh]
    have hx : 144 ≤ u^2 := by nlinarith
    have hf := hP.far h.variance hd (by linarith) ⟨mul_pos hw hu',hy⟩
    have he : exp (-u^2/3) = exp (-u^2/2)*exp (u^2/12)^2 := by
      rw [sq (exp _),← exp_add,← exp_add]
      ring_nf
    rw [hE,mul_div_cancel₀ _ (show (2:ℝ)*π ≠ 0 by positivity),he]
    cases mode
    · simp only [leadWave,weight,Bool.false_eq_true,ite_false,sub_zero,div_one]
      linarith only [mul_le_mul_of_nonneg_left (hf.direct hx) (exp_pos (-u^2/2)).le]
    · simp only [leadWave,weight,ite_true]
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (hf.central (h.side rfl)) (exp_pos (-u^2/2)).le]

end Zolotarev.Projection
