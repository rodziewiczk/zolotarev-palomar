module

public import Proof.Zolotarev.Staircase

@[expose] public section

/-!
A finite partition bound with explicit tail. Half-open windows and
weak inequalities in the good event allow zero marginal variances.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {n : ℕ} {Ω : Type*} {U : Columns n Ω} {η x d t : ℝ} {M : ℕ}

def cell (t d : ℝ) (j : ℕ) := t-(j+1)*d

def slice (U : Columns n Ω) (η t d x : ℝ) (i : Fin n) (j : ℕ) (ω : Ω) :=
  window (cell t d j) d (D U η i ω) * slope x j (U i ω).2

lemma slope_nonneg (x : ℝ) (j : ℕ) (u : ℝ) : 0 ≤ slope x j u := le_max_right _ _

lemma slice_nonneg (U : Columns n Ω) (η t d x : ℝ) (i : Fin n) (j : ℕ) (ω : Ω) :
    0 ≤ slice U η t d x i j ω :=
  mul_nonneg (window_nonneg _ _ _) (slope_nonneg _ _ _)

lemma in_cell {z : ℝ} (hd : 0 < d) (hz : z ≤ t) (hm : t-z < M*d) :
    ∃ j ∈ Finset.range M, z ∈ Ioc (cell t d j) (cell t d j+d) := by
  let j := ⌊(t-z)/d⌋₊
  have hl : (j:ℝ) ≤ (t-z)/d := Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) hd.le)
  have hu : (t-z)/d < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (j:ℝ) < M := hl.trans_lt ((div_lt_iff₀ hd).mpr hm)
  refine ⟨j,Finset.mem_range.mpr (by exact_mod_cast hj),?_⟩
  unfold cell
  constructor <;> linarith [(le_div_iff₀ hd).mp hl,(div_lt_iff₀ hd).mp hu]

theorem finite_slices (hx : 0 < x) (hη : x ≤ η) (hd : 2*x ≤ d) (hM : 0 < M)
    (t : ℝ) (i : Fin n) (ω : Ω) :
    excessStep U η t i ω ≤
      ∑ j ∈ Finset.range M, slice U η t d x i j ω + (U i ω).2^2/(4*(M*d)) := by
  have hd' : 0 < d := by linarith
  have hn := Finset.sum_nonneg (s := Finset.range M)
    (fun j _ => slice_nonneg U η t d x i j ω)
  have hp : 0 ≤ (U i ω).2^2/(4*(M*d)) := by positivity
  change (if D U η i ω ≤ t then (1:ℝ) else 0)*_ ≤ _
  split
  next hz =>
    rw [one_mul]
    rcases lt_or_ge (t-D U η i ω) (M*d) with hm|hm
    · obtain ⟨j,hj,hc⟩ := in_cell hd' hz hm
      have hh := Finset.single_le_sum (f := fun j => slice U η t d x i j ω)
        (fun j _ => slice_nonneg U η t d x i j ω) hj
      refine le_trans ?_ (hh.trans (le_add_of_nonneg_right hp))
      rw [slice,window,ite_eq_left hc,one_mul,slope]
      apply max_le_max _ le_rfl
      unfold cell at hc
      linarith [hc.2,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) j)]
    · refine le_add_of_nonneg_of_le hn (max_le ?_ hp)
      rw [le_div_iff₀ (by positivity)]
      have he : (U i ω).2-η-(t-D U η i ω) ≤ (U i ω).2-M*d := by linarith
      refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
      nlinarith [sq_nonneg ((U i ω).2-2*(M*d))]
  next => rw [zero_mul]; exact add_nonneg hn hp

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma integrable_slope (hi : Integrable (fun u => u^2) ν) (x : ℝ) (j : ℕ) :
    Integrable (slope x j) ν := by
  have hh : MemLp (fun u => u) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
  exact ((hh.integrable (by norm_num)).sub (integrable_const _)).pos_part

theorem partial_mean_le (hx : 0 < x) (hi : Integrable (fun u => u^2) ν) (M : ℕ) :
    ∑ j ∈ Finset.range M, (∫ u, slope x j u ∂ν) ≤ ∫ u, staircase x u ∂ν := by
  have hh := fun j (_ : j ∈ Finset.range M) => integrable_slope hi x j
  rw [← integral_finsetSum _ hh]
  exact integral_mono (integrable_finsetSum _ hh) (integrable_staircase hx hi)
    (fun u => partial_le_staircase hx u M)

end Zolotarev.Cut
