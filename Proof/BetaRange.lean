module

public import Proof.BetaBranches

@[expose] public section

/-! Explicit test points show that each open branch covers (0,∞).
No asymptotic estimate at a logarithmic singularity is required. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

lemma endpoint_test {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : 0 < s) (h : p+q = 1) :
    ∃ t ∈ Ioo (0:ℝ) q, s < -p*log ((p+t)/p)-q*log ((q-t)/q) := by
  let t := q*(1-exp (-((s+1)/q)))
  have ht : 0 < t := mul_pos hq (sub_pos.mpr (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))))
  have hu : t < q := mul_lt_of_lt_one_right hq (by linarith [exp_pos (-((s+1)/q))])
  have he : (q-t)/q = exp (-((s+1)/q)) := by unfold t;field_simp;ring
  have hi := log_le_sub_one_of_pos (show 0 < (p+t)/p by positivity)
  have hh : p*log ((p+t)/p) ≤ t := by
    apply (mul_le_mul_of_nonneg_left hi hp.le).trans
    exact le_of_eq (by field_simp;ring)
  refine ⟨t,⟨ht,hu⟩,?_⟩
  rw [he,log_exp,mul_neg,mul_div_cancel₀ _ hq.ne']
  linarith

lemma image_right : b.D '' Ioo 0 b.q = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact b.at_zero.symm.trans_lt (b.right_mono ⟨le_rfl,b.qpos⟩ ⟨ht.1.le,ht.2⟩ ht.1)
  intro hs
  obtain ⟨t,ht,h⟩ := endpoint_test b.pos b.qpos hs b.sum
  have hc : ContinuousOn b.D (Icc 0 t) := fun x hx =>
    (b.deriv_D (b.right_mem hx.1 (hx.2.trans_lt ht.2))).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo ht.1.le hc ⟨b.at_zero.trans_lt hs,h⟩
  exact ⟨x,⟨hx.1,hx.2.trans ht.2⟩,he⟩

lemma image_left : b.D '' Ioo (-b.p) 0 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact b.at_zero.symm.trans_lt (b.left_mono ⟨ht.1,ht.2.le⟩ ⟨b.center.1,le_rfl⟩ ht.2)
  intro hs
  obtain ⟨t,ht,h⟩ := endpoint_test b.qpos b.pos hs (by linarith [b.sum])
  have hh : s < b.D (-t) := by
    rw [D,sub_neg_eq_add,← sub_eq_add_neg]
    linarith
  have hc : ContinuousOn b.D (Icc (-t) 0) := fun x hx =>
    (b.deriv_D ⟨(neg_lt_neg ht.2).trans_le hx.1,hx.2.trans_lt b.qpos⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo' (neg_nonpos.mpr ht.1.le) hc
    ⟨b.at_zero.trans_lt hs,hh⟩
  exact ⟨x,⟨(neg_lt_neg ht.2).trans hx.1,hx.2⟩,he⟩

end Bias
end Zolotarev.Beta
