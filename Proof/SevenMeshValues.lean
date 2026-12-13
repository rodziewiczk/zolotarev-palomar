module

public import Proof.SevenNet
public import Proof.SevenMesh

@[expose] public section

/-! Interpretation of the integer comparisons at individual vertices. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

lemma point_mono : Monotone point :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

lemma time_mono : Monotone time :=
  fun _ _ h => sub_le_sub (point_mono h) le_rfl

lemma p_valid (hp : point p ∈ band) : 0 < p ∧ p < unit := by
  have he : 0 < (p:ℝ) ∧ (p:ℝ) < unit := by
    have hl := hp.1
    have hr := hp.2
    rw [point,le_div_iff₀ unit_pos] at hl
    rw [point,div_le_iff₀ unit_pos] at hr
    constructor <;> linarith only [hl,hr,unit_pos]
  exact_mod_cast he

variable (m : Model)

lemma mass_eq (hp : point p ∈ band) (k : ℕ) :
    (massN m p k:ℝ) = (unit:ℝ)^m.n * mass m (point p) k := by
  by_cases hk : k ≤ m.n
  · rw [massN,mass,point,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_sub (p_valid hp).2.le]
    have := unit_pos
    rw [show (1:ℝ)-p/unit = ((unit:ℝ)-p)/unit by field_simp,div_pow,div_pow]
    have he : (unit:ℝ)^k * (unit:ℝ)^(m.n-k) = (unit:ℝ)^m.n := by
      rw [← pow_add,Nat.add_sub_of_le hk]
    field_simp
    rw [← he]
    ring
  · simp [mass,massN,Nat.choose_eq_zero_of_lt (by omega : m.n < k)]

lemma base_pos : 0 < (baseN m:ℝ) := by
  rw [baseN,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos (pow_pos unit_pos _) out_pos

lemma mix_bound (hp : point p ∈ band) (_hi : time i ∈ Icc (-3:ℝ) 21) :
    (baseN m:ℝ)*(1+kernelAt m (point p) (time i)) ≤ mixN m p i := by
  rw [kernel_sum,mixN,cast_tiles]
  nth_rw 1 [← mass_sum m (point p)]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Nat.cast_mul,mass_eq m hp,baseN,Nat.cast_mul,Nat.cast_pow]
  have hh := mul_le_mul_of_nonneg_left (upper_wave i k)
    (mul_nonneg (pow_nonneg unit_pos.le m.n) (mass_nonneg m hp k))
  linarith only [hh]

end Zolotarev.Seven.Direct.Grid
