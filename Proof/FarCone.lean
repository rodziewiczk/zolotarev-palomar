module

public import Proof.FarErrors

@[expose] public section

/-! A common polynomial estimate for both modes. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y X d Y R : ℝ} {P : Point}

lemma crude_cone {A a b L : ℝ} (hA : 0.04 ≤ A) (hl : |L| ≤ A) (hy : 0 ≤ Y) :
    √((L+Y*a)^2+Y*b^2) ≤ A+Y*(|a|+13*b^2) := by
  have hp : 0 ≤ A := by linarith
  have ht := aAdd hl (aMul (le_of_eq (abs_of_nonneg hy)) (le_refl |a|))
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  have he : b^2 ≤ 26*A*b^2 := by
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg b),sq_nonneg b]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hh : 0 ≤ Y^2*b^2*|a| := by positivity
  linarith only [hs,mul_le_mul_of_nonneg_left he hy,hh,sq_nonneg (Y*b^2)]

lemma Far.price (h : Far P v d X y R) {A : ℝ}
    (hA : 0.04 ≤ A) (hl : |baseline P.s d X| ≤ A) :
    P.val d X (y^2) ≤ A+P.s+y^2*(648*X^4*R^2) := by
  let a := realErr P.s (y^2) P.D P.G P.r P.h P.k P.j P.l
  let b := imagErr P.s X (y^2) P.D P.G P.r P.h P.j P.l
  have hx : 0 ≤ X := by linarith [h.x]
  have hr : 0 ≤ R := by linarith [h.R1]
  have hs : |P.s| ≤ 1 := by rw [abs_of_pos h.hp.range.1];linarith only [h.hp.range.2]
  have hd := aMul (aMul h.D h.D) h.r
  rw [← sq] at hd
  have ht : |P.D^2*P.r/2| ≤ R := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hg := le_trans (le_abs_self _) (aMul (aSub ht h.G) hs)
  have hc : (P.D^2*P.r/2-P.G)*P.s ≤ 2*X^3*R := by
    linarith only [hg,mul_le_mul_of_nonneg_right h.x hr,
      mul_le_mul_of_nonneg_right h.x (mul_nonneg hx hr),
      mul_le_mul_of_nonneg_right h.x (mul_nonneg (sq_nonneg X) hr)]
  have he := pow_le_pow_left₀ (abs_nonneg _) h.imag 2
  rw [sq_abs] at he
  have hk : X^3*R ≤ X^4*R^2 := by
    have hh : 1 ≤ X*R := one_le_mul_of_one_le_of_one_le h.x h.R1
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ X^3*R by positivity)]
  have hb : |a|+13*b^2+(P.D^2*P.r/2-P.G)*P.s ≤ 648*X^4*R^2 := by
    unfold a b
    linarith only [hc,he,h.real,hk]
  have hh := crude_cone (a := a) (b := b) hA hl (sq_nonneg y)
  unfold a b at hh hb
  unfold Point.val profileNorm
  linarith only [h.hp.reflect,hh,mul_le_mul_of_nonneg_left hb (sq_nonneg y)]

theorem Far.central (h : Far P v d X y R) (hd : 0 ≤ d) :
    P.val d X (y^2) ≤ leading d X+y^2*(648*X^4*R^2) := by
  have ha := h.hp.base hd (by linarith [h.x]) h.y2
  have he := h.price ha (abs_of_nonneg (by linarith)).le
  unfold leading
  unfold baseline at he
  linarith only [he]

end Zolotarev.Projection
