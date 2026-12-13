module

public import Proof.SevenRates
public import Proof.Zolotarev.ProjectionBound

@[expose] public section

/-!
Interface to the first two Hermite functions. The first four columns are
the only polynomial estimates still needed. The derivative is expressed
in the displacement coordinate, before normalization by the square root
of the binomial variance.
-/

noncomputable section
namespace Zolotarev.Seven

open Real Set NormalProjection
open scoped RealInnerProductSpace

def time7 (p : ℝ) := 7*p*(1-p)

structure Approx (p A B T γ : ℝ) : Prop where
  radius : γ^2 * denom ≤ raw p 0 - 10000
  constant : rate*factor p*(A-T) + 10^10 ≤ raw p 2
  slope : |rate*factor p*B - raw p 3| ≤ 10^10
  curve : 10^10 - rate*denom*T ≤ raw p 1

variable {p A B T γ U u : ℝ}

lemma rate_bounds : 7*√7 ≤ rate ∧ 0 < rate := by
  have he : √7 ≤ (1852025917745220:ℝ)/700000000000000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [rate]
  constructor <;> linarith

lemma Approx.curvature (h : Approx p A B T γ) (hp : p ∈ Icc (14/100:ℝ) (86/100)) :
    γ ≤ T := by
  have hc := (certificate p 0 γ hp h.radius).1
  apply le_of_mul_le_mul_left _ (mul_pos rate_bounds.2 (by norm_num [denom] : (0:ℝ) < denom))
  linarith only [hc,h.curve]

lemma Approx.transfer (h : Approx p A B T γ) {z : ℝ}
    (hu : factor p*U ≤ rate*factor p*(A-T+B*z)-rate*denom*(T-γ)*z^2) :
    allowance z + factor p*U ≤ score (raw p) (rate*γ*denom) 0 z := by
  have hs : (rate*factor p*B-raw p 3)*z ≤ 10^10*|z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h.slope (abs_nonneg _))
  have hz : 2*|z| ≤ 1+z^2 := by nlinarith [sq_abs z,sq_nonneg (|z|-1)]
  rw [score,allowance,show part (raw p) 0 z = 0 by simp [part]]
  linarith only [hu,h.constant,hs,hz,mul_le_mul_of_nonneg_right h.curve (sq_nonneg z),sq_nonneg z]

lemma factor_pos (hp : p ∈ Icc (14/100:ℝ) (86/100)) : 0 < factor p :=
  mul_pos (mul_pos (mul_pos (by norm_num) (by linarith [hp.1]))
    (by linarith [hp.2])) (by norm_num [denom])

theorem Approx.polynomial (h : Approx p A B T γ) (hp : p ∈ Icc (14/100:ℝ) (86/100))
    {L : ℝ} (hL : 0 ≤ L) (hU : U ≤ 7*√7*L)
    (hq : 2*time7 p*L ≤ 2*time7 p*(A-T+B*(u-1/3))-(T-γ)*(u-1/3)^2) :
    Envelope p u γ U := by
  have hd : 0 < denom := by norm_num [denom]
  have hl := hU.trans (mul_le_mul_of_nonneg_right rate_bounds.1 hL)
  have he := mul_le_mul_of_nonneg_left hq (mul_pos rate_bounds.2 hd).le
  apply h.transfer
  have hx := mul_le_mul_of_nonneg_left hl (factor_pos hp).le
  unfold factor time7 at *
  linarith only [he,hx]


theorem Approx.projected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ f g : E} (h : Approx p A B T γ) (hp : p ∈ Icc (14/100:ℝ) (86/100))
    (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g ((u-1/3)/√(time7 p)))
    (ha : ⟪f,e₀⟫=A) (hb : ⟪f,e₁⟫=√(time7 p)*B)
    (hγ : 0 ≤ γ) (hf : 2*(‖f‖^2-A^2-(√(time7 p)*B)^2) ≤ γ^2)
    (hU : U ≤ 7*√7*(⟪f,g⟫-T)) (hu : 0 ≤ U) :
    Envelope p u γ U := by
  have ht : 0 < time7 p := mul_pos (mul_pos (by norm_num) (by linarith [hp.1]))
    (by linarith [hp.2])
  have hs := sqrt_pos_of_pos ht
  have hl := nonneg_of_mul_nonneg_right (hu.trans hU) (by positivity : 0 < 7*√7)
  have hc := projected_bound he hg ha hb hγ hf (h.curvature hp) hl
  have hd := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*time7 p)
  apply h.polynomial hp hl hU
  rw [show √(time7 p)*B*((u-1/3)/√(time7 p)) = B*(u-1/3) by field_simp,
    div_pow,sq_sqrt ht.le] at hd
  refine hd.trans_eq ?_
  field_simp

end Zolotarev.Seven
