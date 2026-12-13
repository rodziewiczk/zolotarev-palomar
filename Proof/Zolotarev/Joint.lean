module

public import Proof.Zolotarev.FourModel

@[expose] public section

/-!
A convex test in two scores. Splitting a fraction of the linear cost
leaves the unconstrained minimization already proved for the phase.
-/

noncomputable section
namespace Zolotarev.Joint

open Phase

def test (L τ U V : ℝ) := V - L + (max (U-L-τ) 0)^2/(4*τ)

def floor (a r x₀ : ℝ) := a*(1-r)*x₀
def threshold (a r B : ℝ) := (a*r/(2*B))^2

lemma threshold_pos {a r B : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 < B) :
    0 < threshold a r B := by unfold threshold; positivity

theorem joint {a B r U V x₀ x : ℝ}
    (ha : 0 < a) (hb : 0 < B) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hV : V ≤ U)
    (hx : x₀ ≤ x) (h₀ : 0 ≤ x₀)
    (hc : a*x + (max (Real.sqrt (U-V) - B*x) 0)^2 ≤ U) :
    0 ≤ test (floor a r x₀) (threshold a r B) U V := by
  let L := floor a r x₀
  let q := a*r/(2*B)
  let w := Real.sqrt (U-V)
  have he : w^2 = U-V := Real.sq_sqrt (sub_nonneg.mpr hV)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hr' := hr.1
  have hq : 0 < q := by unfold q; positivity
  have ht := minimize (y := w) (h₀.trans hx) (mul_pos ha hr').le hb
    (by norm_num : (0:ℝ) < 1)
  rw [mul_zero,mul_zero,sub_zero,max_eq_left hw,zero_add,one_mul] at ht
  have hp : price (a*r) B 1 w ≤ U-L := by
    unfold L floor
    unfold w at *
    linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le (sub_nonneg.mpr hr.2))]
  change 0 ≤ V-L+(max (U-L-q^2) 0)^2/(4*q^2)
  unfold price at hp
  split at hp
  · exact add_nonneg (by linarith) (by positivity)
  next h =>
    have hh : q < w := (div_lt_iff₀ (by positivity : 0 < 2*B)).mpr (by linarith)
    have h₁ : 2*q*w - q^2 ≤ U-L := by
      convert hp using 1
      unfold q
      field_simp
      ring
    have hu : 0 ≤ U-L-q^2 := by nlinarith
    have hv := pow_le_pow_left₀ (show 0 ≤ 2*q*w by positivity)
      (show 2*q*w ≤ U-L+q^2 by linarith) 2
    rw [max_eq_left hu,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linear_combination hv - 4*q^2 * he

lemma monotone {L τ U V U' V' : ℝ} (ht : 0 < τ) (hu : U ≤ U') (hv : V ≤ V') :
    test L τ U V ≤ test L τ U' V' := by
  apply add_le_add (sub_le_sub_right hv L)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith) le_rfl) 2) (by positivity)

lemma support {L τ U V : ℝ} (ht : 0 < τ) (x : ℝ) (hx : 0 ≤ x) :
    V-L+(2*x*(U-L-τ)-x^2)/(4*τ) ≤ test L τ U V := by
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := le_max_left (U-L-τ) 0
  linarith [sq_nonneg (max (U-L-τ) 0 - x),mul_le_mul_of_nonneg_left hh hx]

lemma contact (L τ U V : ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ test L τ U V = V-L+(2*x*(U-L-τ)-x^2)/(4*τ) := by
  refine ⟨max (U-L-τ) 0,le_max_right _ _,?_⟩
  unfold test
  rcases le_total (U-L-τ) 0 with h|h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

end Zolotarev.Joint
