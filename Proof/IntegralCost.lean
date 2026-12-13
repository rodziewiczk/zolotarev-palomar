module

public import Proof.IntegralJoin
public import Proof.ProjectRange
public import Proof.TailMaximum

@[expose] public section

/-! Compact criteria for the two ways of integrating the projected norm. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory Central BerryEsseen Bridge
variable {n : ℕ} {u p v w d L : ℝ} {mode : Bool} {J W : Box}
open Zolotarev.Uniform (target)
variable {m : ℕ} {a b t q : ℝ}

def charge (v : ℝ) := 0.0423*normalScale*(1-2*v)
def adjustment (n : ℕ) (p : ℝ) := penalty n p - 2*optimum*n*(p-peak)^2

lemma norm_amount (mode : Bool) (n : ℕ) (p v w L : ℝ) :
    normalScale*amount mode n p v w L =
      anchor mode (1-2*p)+(weight mode w*L+tailPrice n v)/normalScale := by
  rw [amount,← scale_sq]
  have hs := normalScale_pos
  field_simp
  ring

lemma cost_eq (hn : 19 ≤ n) (mode : Bool) :
    cost n v (amount mode n p v w L) =
      charge v + n*(anchor mode (1-2*p)+5/16-optimum*(1-2*v)) +
        n*(weight mode w*L+tailPrice n v)/normalScale := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [cost,mul_sub,norm_amount,target,charge,optimum_eq]
  have hs := normalScale_pos
  field_simp
  ring

lemma cost_central (hn : 19 ≤ n) (hv : 0.13 ≤ v) (he : v = p*(1-p))
    (hw : w = width n v) :
    v*normalScale*(cost n v (amount true n p v w L)+penalty n p) =
      L+v*(n*tailPrice n v)+v*normalScale*(charge v + adjustment n p) := by
  have hv' : 0 < v := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : anchor true (1-2*p)+5/16-optimum*(1-2*v) = -2*optimum*(p-peak)^2 := by
    have hg := deficit p
    rw [shape_zero] at hg
    rw [anchor,ite_eq_left rfl,he]
    linarith only [hg]
  rw [cost_eq hn,hh,weight,ite_eq_left rfl,hw,width,div_pow,sq_sqrt (by positivity),adjustment]
  have hs := normalScale_pos
  field_simp
  ring

lemma cost_direct (hn : 19 ≤ n) :
    normalScale*(cost n v (amount false n p v w L)+penalty n p) =
      n*(L-normalScale*(optimum*(1-2*v)-5/16))+
      n*tailPrice n v + normalScale*(charge v+penalty n p) := by
  rw [cost_eq hn,anchor,weight,ite_eq_right (by decide),ite_eq_right (by decide)]
  have hs := normalScale_pos
  field_simp
  ring

end Zolotarev.Projection
