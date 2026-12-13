module

public import Proof.SchulzUpper

@[expose] public section

/-! A logarithmic lower bound on the likelihood ratio. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma log_distance {b : ℝ}
    (hs : ∀ q ∈ Ico j.s 1, j.scale q ≤ b*j.C q) (hp : p ∈ Ico j.s 1) :
    8*log (j.C p) ≤ b*j.t p^2 := by
  apply sub_nonneg.mp
  apply j.by_rate (f := fun q => b*j.t q^2-8*log (j.C q)) hp
  · simp [j.C_one,j.t_zero]
  · intro q hq
    have hh : q ∈ Ico j.s 1 := ⟨hq.1,hq.2.trans_lt hp.2⟩
    exact ((j.t2_cont hh).const_mul b).sub
      (((j.C_deriv hh).log (j.C_pos hh).ne').continuousAt.const_mul 8)
  intro q hq
  have hh : q ∈ Ioo j.s 1 := ⟨hq.1,hq.2.trans hp.2⟩
  have hi := Ioo_subset_Ico_self hh
  refine ⟨_,((j.t2_deriv hh).const_mul b).sub
    (((j.C_deriv hi).log (j.C_pos hi).ne').const_mul 8),sub_nonneg.mpr ?_⟩
  have h₁ := j.C_pos hi
  have h₂ := j.scale_pos hi
  have h₃ := (j.inside hi).1
  have h₄ := sub_pos.mpr hi.2
  have h₅ := j.Yp hh
  field_simp
  linarith only [hs q hi]

lemma exp_line {a z u : ℝ} (ha : 1 ≤ a) (hu : 0 < u) (hz : a*log u ≤ z) :
    1+a*(u-1) ≤ exp z := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (z-log u)) hu.le
  rw [exp_sub,exp_log hu,div_mul_cancel₀ _ hu.ne'] at he
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at hh
  have hi := mul_le_mul_of_nonneg_right hh hu.le
  rw [sub_mul,inv_mul_cancel₀ hu.ne'] at hi
  linarith only [he,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hz hu.le]

def cost (p : ℝ) := j.m*j.t p^2/2

lemma growth {b : ℝ} (hb : 0 < b) (hm : b ≤ 2*j.m)
    (hs : ∀ q ∈ Ico j.s 1, j.scale q ≤ b*j.C q) (hp : p ∈ Ico j.s 1) :
    1+j.m*j.Y p^2/(2*b) ≤ exp (j.cost p) := by
  have he := j.log_distance hs hp
  have hh : 2*j.m/b*log (j.C p^2) ≤ j.cost p := by
    rw [log_pow,cost]
    norm_num
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he j.mp.le]
  have hi := exp_line ((one_le_div hb).mpr hm) (pow_pos (j.C_pos hp) 2) hh
  rw [j.C_sq hp] at hi
  exact le_trans (le_of_eq (by ring)) hi

lemma positive_growth (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    1+j.Y p^2/4 ≤ exp (j.cost p) := by
  have hs : ∀ q ∈ Ico j.s 1, j.scale q ≤ 1*j.C q := by
    intro q hq
    rw [C];linarith only [mul_nonneg hr (j.Ynn hq)]
  have he := j.growth (by norm_num : (0:ℝ) < 1) (by linarith only [j.mf]) hs hp
  linarith only [he,mul_le_mul_of_nonneg_right j.mf (sq_nonneg (j.Y p))]

lemma negative_growth (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) :
    1+j.m*j.Y p^2/(2*(1-j.r)) ≤ exp (j.cost p) := by
  refine j.growth (by linarith only [hr]) j.ml ?_ hp
  intro q hq
  have he := mul_le_mul_of_nonpos_left (j.C_half hq).le hr
  unfold C at he ⊢
  linarith only [he]

end Jump
end Zolotarev.Schulz
