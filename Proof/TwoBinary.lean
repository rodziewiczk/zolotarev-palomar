module

public import Proof.TwoThreshold

@[expose] public section

/-! The reference is the middle jump of the Bernoulli sum. -/
noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

def R (b : ℝ) := √(1+b^2)
def u (b : ℝ) := b / R b
def atom (b : ℝ) := (1+u b)/2
def third (b : ℝ) := 2*R b - 1/R b
def cost := min (CQ 2/√2) 0.252

lemma radius (b : ℝ) : (R b)^2 = 1+b^2 := sq_sqrt (by positivity)
lemma rpos (b : ℝ) : 0 < R b := by unfold R;positivity
lemma rmin (b : ℝ) : 1 ≤ R b := by nlinarith [radius b,rpos b,sq_nonneg b]
lemma third_min (b : ℝ) : 1 ≤ third b := by
  rw [third]
  linarith [rmin b,one_div_le_one_div_of_le zero_lt_one (rmin b)]

lemma atom_ok (b : ℝ) : atom b ∈ Ioo (0:ℝ) 1 := by
  have hp := rpos b
  have h : |b| < R b := by nlinarith [radius b,sq_abs b,abs_nonneg b]
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hi : -1 < u b := (lt_div_iff₀ hp).mpr (by linarith)
  have he : u b < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  rw [atom]
  constructor <;> linarith

lemma atom_product (b : ℝ) : atom b * (1-atom b) = (1/(2*R b))^2 := by
  have hr := rpos b
  unfold atom u
  field_simp
  linarith only [radius b]

lemma third_eq (b : ℝ) : binaryThird (atom b) = third b := by
  have hr := rpos b
  rw [binaryThird,show 2*atom b*(1-atom b) = 2*(atom b*(1-atom b)) by ring,
    atom_product,sqrt_sq (by positivity),third]
  field_simp

lemma jump (b : ℝ) : bernoulliSumAtom (atom b) 2 1 = -(√2*b) := by
  have hr := rpos b
  rw [bernoulliSumAtom,Nat.cast_one,Nat.cast_ofNat,atom_product,
    sqrt_mul (by norm_num),sqrt_sq (by positivity)]
  unfold atom u
  field_simp
  linarith only [congrArg (fun z : ℝ => z*b) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem reference (b : ℝ) : G b - atom b^2 ≤ CQ 2/√2 * third b := by
  have h := binary_error (atom_ok b) 2 (bernoulliSumAtom (atom b) 2 1)
  rw [closedCDF_standardizedBernoulli_sum _ _ _ (by decide) _ (by decide),
    third_eq,jump,normal_eq,Nat.cast_ofNat] at h
  norm_num [Finset.sum_range_succ,bernoulliSumMass,Nat.choose] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h]

end Zolotarev.Two
