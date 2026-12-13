module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Bernoulli relative entropy in coordinates measured from the mean. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real


structure Bias where
  p : ℝ
  q : ℝ
  pos : 0 < p
  order : p ≤ q
  sum : p+q = 1

namespace Bias
variable (b : Bias) {x y : ℝ}

def v := b.p*b.q
def d := b.q-b.p
def T (y : ℝ) := (b.p+y)*(b.q-y)
def D (y : ℝ) := -b.p*log ((b.p+y)/b.p) - b.q*log ((b.q-y)/b.q)
def I := Ioo (-b.p) b.q

lemma qpos : 0 < b.q := b.pos.trans_le b.order
lemma vpos : 0 < b.v := mul_pos b.pos b.qpos
lemma dnn : 0 ≤ b.d := sub_nonneg.mpr b.order
lemma center : 0 ∈ b.I := ⟨neg_neg_of_pos b.pos,b.qpos⟩
lemma decomp : b.d^2+4*b.v = 1 := by
  unfold d v
  linarith only [congrArg (fun z : ℝ => z^2) b.sum]

lemma T_eq (x : ℝ) : b.T x = b.v+b.d*x-x^2 := by unfold T v d;ring

lemma T_pos (hx : x ∈ b.I) : 0 < b.T x :=
  mul_pos (by linarith [hx.1]) (by linarith [hx.2])

lemma T_cap (x : ℝ) : b.T x ≤ 1/4 := by
  unfold T
  nlinarith only [sq_nonneg ((b.p+x)-(b.q-x)),congrArg (fun z : ℝ => z^2) b.sum]

lemma at_zero : b.D 0 = 0 := by
  simp [D,b.pos.ne',b.qpos.ne']

lemma deriv_D (hx : x ∈ b.I) : HasDerivAt b.D (x/b.T x) x := by
  have hp := b.pos
  have hq := b.qpos
  have he : 0 < b.p+x := by linarith [hx.1]
  have hf : 0 < b.q-x := by linarith [hx.2]
  have h₁ := (((hasDerivAt_id' x).const_add b.p).div_const b.p).log (by dsimp;positivity)
  have h₂ := (((hasDerivAt_id' x).const_sub b.q).div_const b.q).log (by dsimp;positivity)
  unfold D T
  convert (h₁.const_mul (-b.p)).sub (h₂.const_mul b.q) using 1
  field_simp
  linarith only [congrArg (fun z : ℝ => x*z) b.sum]

lemma right_mem (hx : 0 ≤ x) (hu : x < b.q) : x ∈ b.I :=
  ⟨b.center.1.trans_le hx,hu⟩

lemma right_mono : StrictMonoOn b.D (Ico 0 b.q) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    exact (b.deriv_D (b.right_mem hx.1 hx.2)).continuousAt.continuousWithinAt
  rw [interior_Ico]
  intro x hx
  have hi := b.right_mem hx.1.le hx.2
  rw [(b.deriv_D hi).deriv]
  exact div_pos hx.1 (b.T_pos hi)

lemma left_mono : StrictAntiOn b.D (Ioc (-b.p) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    exact (b.deriv_D ⟨hx.1,hx.2.trans_lt b.qpos⟩).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro x hx
  have hi : x ∈ b.I := ⟨hx.1,hx.2.trans b.qpos⟩
  rw [(b.deriv_D hi).deriv]
  exact div_neg_of_neg_of_pos hx.2 (b.T_pos hi)

lemma right_nn (hx : 0 ≤ x) (hu : x < b.q) : 0 ≤ b.D x := by
  rw [← b.at_zero]
  exact b.right_mono.monotoneOn ⟨le_rfl,b.qpos⟩ ⟨hx,hu⟩ hx

end Bias
end Zolotarev.Beta
