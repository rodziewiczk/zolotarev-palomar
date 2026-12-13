module

public import Proof.BetaChange
public import Proof.BetaMoment

@[expose] public section

/-! Bounds on the signed imbalance of the two incomplete beta integrals. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function
namespace Bias
variable (b : Bias) {x y s n : ℝ}


def main := 1/2+b.d/6
def loss := b.v*b.slope/2

lemma main_eq : 2*b.q-b.v*b.m = 2*b.main := by
  unfold main
  have h := b.m_eq
  unfold d at *
  linarith only [h,b.sum]

lemma loss_eq : b.loss = 2*b.d/15*(1+2*b.d^2/(9*b.v)) := by
  rw [loss,slope,F_eq,m]
  have := b.vpos
  field_simp
  ring

theorem imbalance (hn : 0 < n) (hi : IntegrableOn (b.density n) b.I) :
    n/2*((∫ t in Ioo 0 b.q, b.density n t) - (∫ t in Ioo (-b.p) 0, b.density n t))
      ∈ Icc (b.main-b.loss/n) b.main := by
  obtain ⟨hit,he⟩ := b.difference_integral hi
  rw [← he]
  obtain ⟨hl,el⟩ := affine_exp hn (2*b.main) (2*b.loss)
  obtain ⟨hu,eu⟩ := affine_exp hn (2*b.main) 0
  have hlo := setIntegral_mono_on hl hit measurableSet_Ioi (by
    intro s hs
    obtain ⟨z,hz,h⟩ := b.diff_eq hs n
    rw [h,← b.main_eq,loss]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [mul_le_mul_of_nonneg_left hz.2 b.vpos.le]) (exp_pos _).le)
  have hup := setIntegral_mono_on hit hu measurableSet_Ioi (by
    intro s hs
    obtain ⟨z,hz,h⟩ := b.diff_eq hs n
    rw [h,← b.main_eq]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [mul_le_mul_of_nonneg_left hz.1 b.vpos.le]) (exp_pos _).le)
  rw [el] at hlo
  rw [eu] at hup
  constructor
  · convert mul_le_mul_of_nonneg_left hlo (show 0 ≤ n/2 by positivity) using 1
    field_simp
  · convert mul_le_mul_of_nonneg_left hup (show 0 ≤ n/2 by positivity) using 1
    field_simp
    ring

end Bias
end Zolotarev.Beta
