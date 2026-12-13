module

public import Proof.SchulzScore

@[expose] public section

/-! The last jump and the first jump for at least two trials. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

lemma atom_last (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) :
    bernoulliSumAtom p n n = σ n p/p := by
  change ((n:ℝ)-n*p)/σ n p = _
  rw [div_eq_div_iff (σpos hn hp).ne' hp.1.ne',← sq,σsq hn hp]
  ring

lemma atom_zero (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) :
    bernoulliSumAtom p n 0 = -(σ n p/(1-p)) := by
  change ((0:ℕ)-n*p : ℝ)/σ n p = _
  rw [Nat.cast_zero,zero_sub,neg_div,neg_inj,
    div_eq_div_iff (σpos hn hp).ne' (sub_pos.mpr hp.2).ne',← sq,σsq hn hp]
  ring

lemma Z_last (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) : Z n n p < esseenConstant := by
  rw [Z,partialMass,sum_bernoulliSumMass,atom_last hn hp,← gaussianCDF_neg]
  exact edge_le (outer_tail (div_pos (σpos hn hp) hp.1).le) hp.1 rfl
    (mul_div_cancel₀ _ hp.1.ne').symm

lemma Z_zero (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) :
    Z n 0 p = σ n p/b p*((1-p)^n-tail (σ n p/(1-p))) := by
  rw [Z,atom_zero hn hp]
  simp [partialMass,bernoulliSumMass,tail]

lemma Z_first (hn : 2 ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) : Z n 0 p < esseenConstant := by
  have hn' : 0 < n := by omega
  have hq := sub_pos.mpr hp.2
  have he : (σ n p/(1-p))^2 = n*(p/(1-p)) := by
    rw [div_pow,σsq hn' hp]
    field_simp
  rw [Z_zero hn' hp]
  exact edge_le (first_tail hp hn he (div_pos (σpos hn' hp) hq).le)
    hq (b_flip p) (mul_div_cancel₀ _ hq.ne').symm

end Zolotarev.Schulz
