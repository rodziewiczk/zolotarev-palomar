module

public import Proof.Seven.Cover

@[expose] public section

namespace Zolotarev.Seven
open Finset
noncomputable section

def denom : ℝ := 10000000000000000
def rate : ℝ := 1852025917745220 / 100000000000000
def allowance (h : ℝ) : ℝ := 30000 * (1+h^2)

theorem weighted_upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i < 417, f i ≤ a) : ∑ i ∈ range 417, weight t i * f i ≤ a := by
  calc
    _ ≤ ∑ i ∈ range 417, weight t i * a := by
      exact sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (weight_nonneg ht i))
    _ = a := by rw [← sum_mul,partition,one_mul]

lemma radius_control {c : Cell} {t : ℝ} (hc : valid c = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ctrl c t 0 * denom ≤ (c.radius:ℝ)^2 ∧ ctrl c t 1 + c.charge ≤ 0 := by
  have hh := (every_iff _ _).mp ((Bool.and_eq_true _ _).mp hc).2
  constructor
  · rw [ctrl,sum_mul]
    simp_rw [mul_assoc]
    apply weighted_upper ht
    intro i hi
    have H := hh i hi
    simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at H
    rw [denom,pow_two]
    exact_mod_cast H.1.2
  · rw [← le_neg_iff_add_nonpos_right]
    apply weighted_upper ht
    intro i hi
    have H := hh i hi
    simp only [entry,Bool.and_eq_true,decide_eq_true_eq,Cell.k] at H
    have H' : 0 < - c.get 1 i - (c.charge:ℤ) := of_decide_eq_true H.1.1
    exact_mod_cast (show c.get 1 i ≤ -(c.charge:ℤ) by omega)

theorem fee {c : Cell} {t γ : ℝ} (hc : valid c = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : γ^2 * denom ≤ ctrl c t 0) : rate*γ*denom ≤ c.charge := by
  have hv := (radius_control hc ht).1
  have hd : 0 < denom := by unfold denom; norm_num
  have hh : γ*denom ≤ c.radius := by
    have h₁ := (mul_le_mul_of_nonneg_right hw hd.le).trans hv
    have h₂ : (γ*denom)^2 ≤ (c.radius:ℝ)^2 := by linarith only [h₁]
    exact le_of_sq_le_sq h₂ (by positivity)
  have he := hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at he
  have hq : (1852025917745220:ℝ)*c.radius ≤ 100000000000000*c.charge :=
    by exact_mod_cast he.1.1.2
  calc
    _ = rate*(γ*denom) := by rw [mul_assoc]
    _ ≤ rate*c.radius := mul_le_mul_of_nonneg_left hh (by unfold rate; norm_num)
    _ ≤ c.charge := by unfold rate; linarith only [hq]

theorem score_error {a b : ℕ → ℝ} (hd : ∀ i < 14, |a i - b i| ≤ 10000)
    {r s : ℝ} (hrs : r ≤ s) {j : ℕ} (hj : j ≤ 5) (h : ℝ) :
    score a r j h ≤ score b s j h + allowance h := by
  have h0 := (abs_le.mp (hd 1 (by decide))).2
  have h1 := (abs_le.mp (hd 2 (by decide))).2
  have h2 := (abs_le.mp (hd (2*j+2) (by omega))).2
  have mul_bound (i : ℕ) (hi : i < 14) :
      a i * h - b i * h ≤ 5000*(1+h^2) := by
    have hm := mul_le_mul_of_nonneg_right (hd i hi) (abs_nonneg h)
    rw [← abs_mul] at hm
    have hn := (le_abs_self _).trans hm
    rcases le_total 0 h with ht | ht
    · rw [abs_of_nonneg ht] at hn
      linarith only [hn,sq_nonneg (h-1)]
    · rw [abs_of_nonpos ht] at hn
      linarith only [hn,sq_nonneg (h+1)]
  have he := mul_le_mul_of_nonneg_right (show (a 1+r)-(b 1+s) ≤ 10000 by
    linarith only [h0,hrs]) (sq_nonneg h)
  have hv := mul_bound 3 (by decide)
  have hu := mul_bound (2*j+3) (by omega)
  unfold score allowance part
  split <;> linarith only [h1,h2,he,hv,hu,sq_nonneg h]

end
end Zolotarev.Seven
