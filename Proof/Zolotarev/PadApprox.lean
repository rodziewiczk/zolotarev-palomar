module

public import Proof.Zolotarev.PadPolynomial

@[expose] public section

/-!
A concrete uniform approximation verified by the Lean kernel.
The polynomial on the left is the degree-26 truncation of the
integrated Gaussian density, in the squared argument.
-/

noncomputable section
namespace Zolotarev.Pade

open Bernstein PadBench Finset Set

def integratedTaylor (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range (n+1), ((-1:ℝ)^j / (j.factorial * (2*(j:ℝ)+1))) * x^j

def rational (x : ℝ) := value num x / value den x

lemma val_series (x : ℝ) : value series x = common * integratedTaylor 26 x := by
  rw [val_sum series (n := 26) _ (by simp [series]),integratedTaylor,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : j < 27 := mem_range.mp hj
  have he := List.all_eq_true.mp exactTerms j (List.mem_range.mpr hh)
  rw [exactAt,beq_iff_eq,divisor,fact_ok] at he
  have he' : (coeff j:ℝ) * (j.factorial * (2*(j:ℝ)+1)) = (-1:ℝ)^j * common := by
    exact_mod_cast he
  unfold atIdx series
  rw [List.getElem?_map,List.getElem?_range hh,Option.map_some,Option.getD_some]
  have hd : 0 < (j.factorial:ℝ) * (2*(j:ℝ)+1) := by positivity
  field_simp
  linear_combination x^j * he'

lemma den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < value den x := by
  simp only [den,value]
  positivity

lemma val_raw (s : ℤ) (x : ℝ) : value (raw s) x =
    (common:ℝ) * ((s:ℝ)*10^8*(value den x*integratedTaylor 26 x - value num x) -
      3 * value den x) := by
  unfold raw diff
  rw [val_add,val_scale,val_scale,val_add,val_mul,val_scale,val_series]
  push_cast
  ring

theorem error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    |integratedTaylor 26 x - rational x| < 3/(10:ℝ)^8 := by
  have hu := raw_negative degree.1 pack_eq.1 residual.1 hx
  have hl := raw_negative degree.2 pack_eq.2 residual.2 hx
  rw [val_raw] at hu hl
  have hc : (0:ℝ) < common := by unfold common; norm_num
  have hu' := neg_of_mul_neg_right hu hc.le
  have hl' := neg_of_mul_neg_right hl hc.le
  push_cast at hu' hl'
  have hd := den_pos hx.1
  unfold rational
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

end Zolotarev.Pade
