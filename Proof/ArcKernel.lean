module

public import Proof.ArcUpper
public import Proof.ArcNat

@[expose] public section

/-! The coefficients of the regular cotangent correction have already
been checked by the differential equation on the first half. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

def coeff : ℕ → ℕ
  | 0 => 523598775596
  | 1 => 86128546333
  | 2 => 20239397141
  | 3 => 4993871077
  | 4 => 1244634645
  | 5 => 310925994
  | 6 => 77717134
  | 7 => 19428390
  | 8 => 4857041
  | 9 => 1214256
  | 10 => 303563
  | 11 => 75890
  | _ => 0

def even (full : Bool) (k : ℕ) := moment full 1 k / 2
def odd (full : Bool) (k : ℕ) :=
  (∑ i ∈ Finset.range 12, (coeff i:ℝ)*moment full (2*i+2) k)/(2*10^12)

def oddBase (k : ℕ) (s : ℝ) :=
  (1-s)*reg (2*(1-s))*(2*s)^k

lemma odd_eq (k : ℕ) (s : ℝ) :
    oddBase k s = (∑ i ∈ Finset.range 12,
      (coeff i:ℝ)*mixed (2*i+2) k s)/(2*10^12) := by
  let z := 2*(1-s)
  have he (r : ℝ) : r * reg r =
      (∑ i ∈ Finset.range 12, (coeff i:ℝ)*r^(2*i+2))/10^12 := by
    norm_num [reg,Finset.sum_range_succ,coeff]
    ring
  have hh := congrArg (fun r : ℝ => r*(2*s)^k/2) (he z)
  simp only [mixed]
  simp only [← mul_assoc,← Finset.sum_mul]
  change (1-s)*reg z*(2*s)^k = _
  unfold z at hh ⊢
  linarith only [hh]

variable (full : Bool)

lemma integrated_odd (k : ℕ) : (∫ s in arc full, oddBase k s) = odd full k := by
  simp_rw [odd_eq]
  rw [integral_div,integral_finsetSum]
  · simp_rw [integral_const_mul]
    rfl
  · intro i _
    exact (mixed_int full _ _).const_mul _

lemma integrated_even (k : ℕ) :
    (∫ s in arc full, (1-s)*(2*s)^k) = even full k := by
  rw [even,moment,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change (1-s)*(2*s)^k = mixed 1 k s / 2
  rw [mixed,pow_one]
  ring

def part (k : ℕ) (x s : ℝ) :=
  cs k (beta*x)*((1-s)*(2*s)^(2*k)) + sn k (beta*x)*oddBase (2*k+1) s

def poly (full : Bool) (x : ℝ) :=
  ∑ k ∈ Finset.range 56,
    (cs k (beta*x)*even full (2*k)+sn k (beta*x)*odd full (2*k+1))

lemma expansion (x s : ℝ) : approx x s = ∑ k ∈ Finset.range 56, part k x s := by
  rw [approx,C,Sine,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold part oddBase cs sn
  rw [mul_pow (beta*x),mul_pow (beta*x)]
  ring

lemma integral_poly (x : ℝ) : (∫ s in arc full, approx x s) = poly full x := by
  simp_rw [expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    unfold part
    rw [integral_add,integral_const_mul,integral_const_mul,integrated_even,integrated_odd]
    · exact integrable_arc full (by fun_prop)
    · exact integrable_arc full (by unfold oddBase reg; fun_prop)
  · intro k _
    exact integrable_arc full (by unfold part oddBase reg; fun_prop)

end Zolotarev.Arc
