module

public import Proof.PolarData

@[expose] public section

/-! Separating the phase from the modulus of one centered trial. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Direct (phaseAt gen gen_eq angle)

def turn (y : ℝ) := Complex.exp (↑y*Complex.I)

lemma turns (x y : ℝ) : turn x*turn y = turn (x+y) := by
  rw [turn,turn,turn,← Complex.exp_add,Complex.ofReal_add,add_mul]

lemma power_turn (x : ℝ) (n : ℕ) : turn x^n = turn (n*x) := by
  rw [turn,turn,← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma half_turn (he : v = p*(1-p)) (hy : y ∈ Icc (0:ℝ) 2) :
    (↑p:ℂ)*turn (y/2)+(1-p:ℂ)*turn (-(y/2)) =
      ↑(√(factor v y))*turn (-arctan ((1-2*p)*tan (y/2))) := by
  have hc := half_angle hy
  have he' : (1+((1-2*p)*tan (y/2))^2)*cos (y/2)^2 = factor v y := by
    rw [factor_eq he,tan_eq_sin_div_cos]
    field_simp
  have hu : √(factor v y) = √(1+((1-2*p)*tan (y/2))^2)*cos (y/2) := by
    rw [← he',sqrt_mul (by positivity),sqrt_sq hc.le]
  have hs : 0 < √(1+((1-2*p)*tan (y/2))^2) := by positivity
  apply Complex.ext <;>
    simp only [turn,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,cos_arctan,sin_arctan,zero_mul,
      add_zero,sub_zero,hu]
  · field_simp
    ring
  · rw [show (1-2*p)*tan (y/2) / √(1+((1-2*p)*tan (y/2))^2) =
        (1-2*p)*sin (y/2)/cos (y/2) / √(1+((1-2*p)*tan (y/2))^2) by
        rw [tan_eq_sin_div_cos,← mul_div_assoc]]
    field_simp
    ring

lemma one_turn (he : v = p*(1-p)) {s : ℝ} (hs : 2*π*s = y) (hy : y ∈ Icc (0:ℝ) 2) :
    phaseAt s p * gen s p = ↑(√(factor v y))*turn (-phase (1-2*p) y) := by
  have ha : phaseAt s p = turn (-(y*p)) := by
    rw [phaseAt,angle,hs,turn]
    push_cast
    ring_nf
  rw [ha,gen_eq,angle,hs]
  change turn (-(y*p))*((p:ℂ)*turn y+(1-p:ℂ)) = _
  calc
    _ = ((p:ℂ)*turn (y/2)+(1-p:ℂ)*turn (-(y/2)))*turn ((1-2*p)*y/2) := by
      rw [mul_add,mul_left_comm,turns,add_mul,mul_assoc,mul_assoc,turns,turns]
      rw [show y/2+(1-2*p)*y/2 = -(y*p)+y by ring,
        show -(y/2)+(1-2*p)*y/2 = -(y*p) by ring,mul_comm (turn (-(y*p)))]
    _ = _ := by
      rw [half_turn he hy,mul_assoc,turns,phase,neg_sub]
      congr 2
      ring

end Zolotarev.Projection
