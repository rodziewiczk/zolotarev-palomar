module

public import Proof.FarSize

@[expose] public section

/-! Polynomial growth of the two error coordinates. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y X d Y R : ℝ} {P : Point}

variable {a b c e : ℝ}
lemma aMul (ha : |a| ≤ c) (hb : |b| ≤ e) : |a*b| ≤ c*e := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma aAdd (ha : |a| ≤ c) (hb : |b| ≤ e) : |a+b| ≤ c+e :=
  (abs_add_le a b).trans (add_le_add ha hb)

lemma aSub (ha : |a| ≤ c) (hb : |b| ≤ e) : |a-b| ≤ c+e :=
  (abs_sub a b).trans (add_le_add ha hb)

lemma Far.s (h : Far P v d X y R) : |1-P.s| ≤ 1 :=
  by rw [abs_of_nonneg h.hp.signs.1];linarith only [h.hp.range.1]

lemma Far.r (h : Far P v d X y R) : |P.r| ≤ R :=
  by rw [abs_of_pos h.hp.signs.2.2];exact h.damp

lemma Far.j (h : Far P v d X y R) : |P.j| ≤ 1 :=
  by rw [abs_of_nonneg h.hp.taylor.cj.1];linarith only [h.hp.taylor.cj.2]

lemma Far.l (h : Far P v d X y R) : |P.l| ≤ 1 :=
  by rw [abs_of_nonneg h.hp.taylor.sl.1];linarith only [h.hp.taylor.sl.2]

lemma aTwo : |(2:ℝ)| ≤ 2 := by norm_num

lemma Far.pow (h : Far P v d X y R) (k : ℕ) : |P.h^k| ≤ X^k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h.h _

lemma Far.real (h : Far P v d X y R) :
    |realErr P.s (y^2) P.D P.G P.r P.h P.k P.j P.l| ≤ 9*X^3*R := by
  have ha := aMul (aMul h.s h.j) (h.pow 2)
  have hb := aMul (aMul (aMul h.s h.D) h.h) h.hp.taylor.sine
  have hc := aMul (aMul aTwo h.l) (h.pow 3)
  have hu := aSub (aMul aTwo h.k) (aMul h.G (aAdd h.s (aMul aTwo h.h)))
  apply (aSub hu (aMul h.r (aAdd (aAdd ha hb) hc))).trans
  have hx : 0 ≤ X := by linarith [h.x]
  have hr : 0 ≤ R := by linarith [h.R1]
  linarith only [mul_le_mul_of_nonneg_left h.R1 hx,
    mul_le_mul_of_nonneg_right h.x (mul_nonneg hx hr),
    mul_le_mul_of_nonneg_right h.x (mul_nonneg (sq_nonneg X) hr)]

lemma Far.imag (h : Far P v d X y R) :
    |imagErr P.s X (y^2) P.D P.G P.r P.h P.j P.l| ≤ 7*X^2*R := by
  have ha := aMul (aMul aTwo h.j) (h.pow 2)
  have hb := aMul (aMul h.s h.D) h.hp.taylor.cosine
  have hc := aMul (aMul h.s h.h) h.hp.taylor.sine
  have hx : 0 ≤ X := by linarith [h.x]
  have hr : 0 ≤ R := by linarith [h.R1]
  have ht : |(2+X)/24| ≤ X := by rw [abs_of_nonneg (by positivity)];linarith only [h.x]
  apply (aSub (aSub ht (aMul aTwo h.G)) (aMul h.r (aAdd (aAdd ha hb) hc))).trans
  linarith only [mul_le_mul_of_nonneg_left h.R1 hx,
    mul_le_mul_of_nonneg_right h.x hr,
    mul_le_mul_of_nonneg_right h.x (mul_nonneg hx hr)]

end Zolotarev.Projection
