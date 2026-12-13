module

public import Proof.BoxCentral

@[expose] public section

/-! Uniform coarse estimates used only past twelve standard frequencies. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y X d Y R : ℝ} {P : Point}

structure Far (P : Point) (v d X y R : ℝ) : Prop where
  hp : P.Valid v d X y
  x : 1 ≤ X
  y0 : 0 < y
  y2 : y ≤ 2
  d1 : |d| ≤ 1
  R1 : 1 ≤ R
  D : |P.D| ≤ 1
  damp : P.r ≤ R
  G : |P.G| ≤ X*R
  k : |P.k| ≤ X
  h : |P.h| ≤ X

lemma Point.Valid.far (hp : Point.Valid P v d X y)
    (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hd : |d| ≤ 1)
    (hx : 1 ≤ X) (hy : y ∈ Ioc (0:ℝ) 2) :
    Far P v d X y (exp (X/12)) := by
  have hx' : 0 < X := by linarith
  have hz : y^2 ∈ Icc (0:ℝ) 4 := ⟨sq_nonneg _,by nlinarith only [hy.1,hy.2]⟩
  have hy' : 0 < y^2 := pow_pos hy.1 _
  obtain ⟨a,ha,hr⟩ := hp.size
  obtain ⟨b,hb,hk⟩ := hp.skew
  have hu := log_high hv hz ha.2
  have hl := log_low hv hz ha.1
  have hm : 1 ≤ exp (X/12) := one_le_exp (by positivity)
  have he : P.r ≤ exp (X/12) := by
    rw [hr,exp_le_exp]
    have hn := mul_le_mul_of_nonneg_left hl hz.1
    have hg : -(y^2*logPoly v a (y^2)) ≤ 1/12 := by linarith only [hn,hz.2]
    linarith only [mul_le_mul_of_nonneg_right hg hx'.le]
  have hw : |P.k| ≤ 0.04*X := by
    rw [hk,abs_mul,abs_mul,abs_of_pos hx']
    have hf : |argPoly v b (y^2)| ≤ 0.04 := abs_le.mpr ⟨arg_low hv hz hb.1,arg_high hv hz hb.2⟩
    rw [mul_comm (0.04:ℝ)]
    exact mul_le_mul (mul_le_of_le_one_left hx'.le hd) hf (abs_nonneg _) hx'.le
  refine ⟨hp,hx,hy.1,hy.2,hd,hm,?_,he,?_,by linarith,?_⟩
  · rw [abs_of_nonneg hp.signs.2.1]
    linarith only [hp.gap.2,hz.2,mul_self_le_mul_self hz.1 hz.2]
  · have eq := hp.radial
    rw [hr] at eq
    let t := y^2*X*logPoly v a (y^2)
    have h₁ := add_one_le_exp (-t)
    have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h₂
    have hs : -(y^2*X) ≤ t := by
      unfold t
      linarith only [mul_le_mul_of_nonneg_left (show -1 ≤ logPoly v a (y^2) by linarith)
        (show 0 ≤ y^2*X by positivity)]
    have ht : t ≤ y^2*X := mul_le_of_le_one_right (by positivity) (by linarith)
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hy'
      have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ y^2*X by positivity)
      rw [hr] at hw
      linarith only [h₂,eq,mul_le_mul_of_nonneg_right hs (exp_pos (-t)).le,hw]
    · apply le_of_mul_le_mul_left _ hy'
      linarith only [eq,h₁,ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ y^2*X by positivity)]
  · rw [hp.phase]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_mul,abs_of_pos hx',abs_of_pos (by norm_num : (0:ℝ) < 6),abs_mul,abs_of_pos hy']
    linarith only [mul_le_mul_of_nonneg_right hd hx'.le,
      mul_le_mul hz.2 hw (abs_nonneg _) (by norm_num),hx]

end Zolotarev.Projection
