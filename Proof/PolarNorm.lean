module

public import Proof.PolarTerms
public import Proof.PolarKernel
public import Proof.PolarTrig

@[expose] public section

/-! The projected norm has a regular expression in X=u² and Y=y². -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

def profileNorm (s d X Y D G r h k j l : ℝ) :=
  √((baseline s d X+Y*realErr s Y D G r h k j l)^2+Y*imagErr s X Y D G r h j l^2)
  +s*√(1+Y*D^2)*r

lemma projected_norm {r h : ℝ} (K : ℂ) (w u : ℝ) :
    ‖K * (↑(exp (-u^2/2)*r : ℝ)*turn (-(w*u*h))) - approx w u‖ =
      exp (-u^2/2) * √(((K * (↑r*turn (-(w*u*h)))).re - 5/8)^2 +
      ((K * (↑r*turn (-(w*u*h)))).im - (2/(w*u)-w*u*(2+u^2)/24))^2) := by
  let c := K*(↑r*turn (-(w*u*h)))
  let R := exp (-u^2/2)
  let A := 2/(w*u)-w*u*(2+u^2)/24
  have he : K * (↑(R*r : ℝ)*turn (-(w*u*h))) - approx w u =
      ↑R*(c-((5/8:ℂ)+↑A*Complex.I)) := by
    unfold c A approx R
    push_cast
    ring_nf
  change ‖K * (↑(R*r : ℝ)*turn (-(w*u*h))) - approx w u‖ = R*√((c.re-5/8)^2+(c.im-A)^2)
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < R from exp_pos _),
    Complex.norm_def,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,sq]

lemma local_formula {d G r h k j l : ℝ}
    (hy : 0 < y) (hy' : y ≤ 2) (he : y = w*u) (ha : 2*π*s = y) (hs : s ∈ half)
    (hr : 1-r = y^2*G) (hh : h = d*u^2/6+y^2*k)
    (hc : cos (y*h) = 1-y^2*h^2*j) (ht : sin (y*h) = y*h*(1-y^2*h^2*l))
    (hm : √(factor v y)^n = exp (-u^2/2)*r)
    (hk : kernel n p s = prawitzKernelK2 s * (↑(exp (-u^2/2)*r : ℝ)*turn (-(y*h)))) :
    envelope n p v w u =
      exp (-u^2/2)*profileNorm s d (u^2) (y^2) (gapCoef s) G r h k j l/(2*π) := by
  have he' : stepSize w*u = s := by
    unfold stepSize
    field_simp
    linarith only [he,ha]
  obtain ⟨hl,hu⟩ := low_parts hs ha
  have ht₁ := turn_re _ hl hu hy hr hh hc ht
  have ht₂ := turn_im (X := u^2) _ hl hu hy hr hc ht
  rw [envelope,he',indicator_of_mem hs,indicator_of_mem hs,reflected_eq hs ha hy',hm,hk]
  subst y
  rw [projected_norm,ht₁,ht₂,mul_pow,profileNorm]
  ring_nf

end Zolotarev.Projection
