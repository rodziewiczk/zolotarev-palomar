module

public import Proof.SchulzCompact

@[expose] public section

/-! A threshold cuts the ordered finite support into an initial
segment and its complement. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

lemma atom_cut (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    ∃ k ≤ n+1, (∀ i ≤ n, bernoulliSumAtom p n i ≤ x ↔ i < k) ∧
      closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x = partialMass n k p := by
  classical
  have he : ∃ k : ℕ, n < k ∨ x < bernoulliSumAtom p n k :=
    ⟨n+1,Or.inl (Nat.lt_succ_self n)⟩
  let k := Nat.find he
  have hk : k ≤ n+1 := Nat.find_min' he (Or.inl (Nat.lt_succ_self n))
  have hi (i : ℕ) (h : i ≤ n) : bernoulliSumAtom p n i ≤ x ↔ i < k := by
    constructor
    · intro ha
      by_contra! hki
      have hh := (bernoulliSumAtom_le_iff p hp n hn k i).mpr hki
      rcases Nat.find_spec he with h₁|h₁
      · exact h₁.not_ge (hki.trans h)
      · exact h₁.not_ge (hh.trans ha)
    intro ha
    exact le_of_not_gt (fun h' => Nat.find_min he ha (Or.inr h'))
  refine ⟨k,hk,hi,?_⟩
  rw [closedCDF,normalizedSumLaw_standardizedBernoulli p hp n hn,Mixture.real_finset_sum,
    partialMass]
  simp only [measureReal_nnreal_smul_apply,Measure.dirac_real_apply,Set.indicator_apply,
    Pi.one_apply,Set.mem_Iic,bernoulliSumMass_eq_weight p hp,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  have hg : (Finset.range (n+1)).filter (fun i => bernoulliSumAtom p n i ≤ x) =
      Finset.range k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    by_cases h : i ≤ n
    · rw [hi i h];omega
    · omega
  rw [hg]

def Bounds (n : ℕ) (c : ℝ) :=
  ∀ k ≤ n, ∀ p ∈ Icc (0:ℝ) 1, Z n k p ≤ c

lemma pointwise {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hb : Bounds n c)
    (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    σ n p/b p*cdfError (standardizedBernoulli p hp) n x ≤ c := by
  obtain ⟨k,hk,hi,he⟩ := atom_cut hn hp x
  have hs := (div_pos (σpos hn hp) (b_pos p)).le
  rw [cdfError,he,← abs_of_nonneg hs,← abs_mul,abs_le]
  constructor
  · rcases le_or_gt k n with h|h
    · have ht := hb (n-k) (Nat.sub_le n k) (1-p) (Ioo_subset_Icc_self (flip_mem hp))
      rw [Z_flip h] at ht
      have hx : x < bernoulliSumAtom p n k := lt_of_not_ge (fun hg => (lt_irrefl k) ((hi k h).mp hg))
      linarith only [ht,mul_le_mul_of_nonneg_left (cdf_mono hx.le) hs]
    · rw [show k = n+1 by omega,partialMass,sum_bernoulliSumMass]
      exact (neg_nonpos.mpr hc).trans (mul_nonneg hs (sub_nonneg.mpr (gauss_range x).2))
  cases k with
  | zero =>
    simp only [partialMass,Finset.range_zero,Finset.sum_empty,zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.mpr (gauss_range x).1)).trans hc
  | succ k =>
    have h : k ≤ n := by omega
    have ht := hb k h p (Ioo_subset_Icc_self hp)
    unfold Z at ht
    have hx := (hi k h).mpr (Nat.lt_succ_self k)
    linarith only [ht,mul_le_mul_of_nonneg_left (cdf_mono hx) hs]

end Zolotarev.Schulz
