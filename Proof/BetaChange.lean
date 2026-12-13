module

public import Proof.BetaRange
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! Transform each of the two incomplete beta integrals by its
relative entropy. The inverse is used only through the change of
variables theorem applied to the forward map. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function
namespace Bias
variable (b : Bias) {x y s n : ℝ}

def density (n t : ℝ) := exp (-(n*b.D t))*b.q/(b.q-t)
def transformed (n : ℝ) (U : Set ℝ) (s : ℝ) :=
  let t := invFunOn b.D U s
  exp (-(n*s)) * (b.q*(b.p+t)/|t|)

def diff (n s : ℝ) :=
  b.transformed n (Ioo 0 b.q) s - b.transformed n (Ioo (-b.p) 0) s

lemma change {U : Set ℝ} (hU : MeasurableSet U) (hu : U ⊆ b.I)
    (hz : 0 ∉ U) (hj : InjOn b.D U) (hs : b.D '' U = Ioi 0)
    (hi : IntegrableOn (b.density n) U) :
    IntegrableOn (b.transformed n U) (Ioi 0) ∧
    (∫ s in Ioi 0, b.transformed n U s) = ∫ t in U, b.density n t := by
  have hd : ∀ t ∈ U, HasDerivWithinAt b.D ((fun t => t/b.T t) t) U t :=
    fun t ht => (b.deriv_D (hu ht)).hasDerivWithinAt
  have he : EqOn (b.density n) (fun t => |t/b.T t| • b.transformed n U (b.D t)) U := by
    intro t ht
    have hc := b.T_pos (hu ht)
    have ht' : t ≠ 0 := by intro h; exact hz (h ▸ ht)
    have hp : 0 < b.p+t := by linarith [(hu ht).1]
    have hq : 0 < b.q-t := by linarith [(hu ht).2]
    have hh := abs_pos.mpr ht'
    change b.density n t = |t/b.T t| * b.transformed n U (b.D t)
    rw [abs_div,abs_of_pos hc,density,transformed,hj.leftInvOn_invFunOn ht,T]
    field_simp
  rw [← hs,integrableOn_image_iff_integrableOn_abs_deriv_smul hU hd hj,
    integral_image_eq_integral_abs_deriv_smul hU hd hj]
  exact ⟨hi.congr_fun he hU,setIntegral_congr_fun hU he.symm⟩

theorem difference_integral (hi : IntegrableOn (b.density n) b.I) :
    IntegrableOn (b.diff n) (Ioi 0) ∧
    (∫ s in Ioi 0, b.diff n s) =
      (∫ t in Ioo 0 b.q, b.density n t) - (∫ t in Ioo (-b.p) 0, b.density n t) := by
  have hr : Ioo 0 b.q ⊆ b.I := Ioo_subset_Ioo b.center.1.le le_rfl
  have hl : Ioo (-b.p) 0 ⊆ b.I := Ioo_subset_Ioo le_rfl b.qpos.le
  obtain ⟨hi₁,h₁⟩ := b.change measurableSet_Ioo hr (by simp)
    (b.right_mono.injOn.mono Ioo_subset_Ico_self) b.image_right (hi.mono_set hr)
  obtain ⟨hi₂,h₂⟩ := b.change measurableSet_Ioo hl (by simp)
    (b.left_mono.injOn.mono Ioo_subset_Ioc_self) b.image_left (hi.mono_set hl)
  exact ⟨hi₁.sub hi₂,by unfold diff;rw [integral_sub hi₁ hi₂,h₁,h₂]⟩

lemma diff_eq (hs : 0 < s) (n : ℝ) :
    ∃ z ∈ Icc b.m (b.m+b.slope*s), b.diff n s = exp (-(n*s))*(2*b.q-b.v*z) := by
  let y := invFunOn b.D (Ioo 0 b.q) s
  let x := invFunOn b.D (Ioo (-b.p) 0) s
  have hr : y ∈ Ioo 0 b.q ∧ b.D y = s := invFunOn_pos
    (show s ∈ b.D '' Ioo 0 b.q by rw [b.image_right]; exact hs)
  have hl : x ∈ Ioo (-b.p) 0 ∧ b.D x = s := invFunOn_pos
    (show s ∈ b.D '' Ioo (-b.p) 0 by rw [b.image_left];exact hs)
  have hx : -x ∈ Ioo 0 b.p := ⟨neg_pos.mpr hl.1.2,by linarith [hl.1.1]⟩
  have hb := b.branches hr.1 hx (by rw [neg_neg,hl.2,hr.2])
  rw [hr.2] at hb
  refine ⟨_,hb,?_⟩
  change exp (-(n*s))*(b.q*(b.p+y)/|y|) - exp (-(n*s))*(b.q*(b.p+x)/|x|) = _
  rw [abs_of_pos hr.1.1,abs_of_neg hl.1.2,v]
  have hp := hr.1.1
  have hq := hl.1.2.ne
  field_simp
  ring

end Bias
end Zolotarev.Beta
