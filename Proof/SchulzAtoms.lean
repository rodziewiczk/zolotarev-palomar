module

public import Proof.SchulzOne

@[expose] public section

/-! Return to the exact atoms and exchange the two sides by reflection. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma scale_σ (hp : p ∈ Ico j.s 1) : j.scale p*σ j.n p = √j.m := by
  have hh := j.scale_var hp
  have he := mul_pos (j.scale_pos hp) (σpos j.nn (j.inside hp))
  symm
  apply (sqrt_eq_iff_eq_sq j.mp.le he.le).mpr
  rw [mul_pow,σsq j.nn (j.inside hp),m]
  linear_combination -(j.n:ℝ)*hh

lemma atom_eq (hp : p ∈ Ico j.s 1) :
    bernoulliSumAtom p j.n j.k = -√j.m*j.Y p := by
  change ((j.k:ℝ)-j.n*p)/σ j.n p = _
  rw [div_eq_iff (σpos j.nn (j.inside hp)).ne',← j.scale_σ hp,← j.mean]
  have hg := congrArg (fun z => z*(j.scale p*j.Y p)) (σsq j.nn (j.inside hp))
  linarith only [hg,congrArg (fun z => (j.n:ℝ)*z) (j.Y_scale hp)]

lemma Z_of_unit (hp : p ∈ Ico j.s 1) {u : ℝ} (hu : j.unit*u < j.a p) :
    σ j.n p/b p*u < esseenConstant := by
  rw [unit,← j.scale_σ hp,a,weight,← b_skew] at hu
  have hh : (normalScale*j.scale p)*(σ j.n p*u) <
      normalScale*j.scale p*(esseenConstant*b p) := by
    linarith only [hu,congrArg (fun z => z*j.scale p*b p) κscale]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (b_pos p)]
  exact lt_of_mul_lt_mul_left hh (mul_pos normalScale_pos (j.scale_pos hp)).le

lemma Z_both (hp : p ∈ Ico j.s 1) :
    Z j.n j.k p < esseenConstant ∧ Z j.n (j.n-j.k) (1-p) < esseenConstant := by
  obtain ⟨hu,hv⟩ := j.interior_strict hp
  rw [U,H] at hu
  rw [V,H] at hv
  rw [Z_flip j.interior.le,Z,j.atom_eq hp]
  constructor
  · apply j.Z_of_unit hp
    rw [mul_sub]
    exact hu
  apply j.Z_of_unit hp
  rw [mul_sub]
  unfold cdf mass at hv
  rw [Finset.sum_range_succ,add_sub_cancel_right] at hv
  exact hv

lemma Z_interior (hp : p ∈ Ioo (0:ℝ) 1) : Z j.n j.k p < esseenConstant := by
  rcases le_total j.s p with h|h
  · exact (j.Z_both ⟨h,hp.2⟩).1
  have hh : 1-p ∈ Ico j.flip.s 1 := by
    rw [show j.flip.s = 1-j.s from j.comp.symm]
    exact ⟨sub_le_sub_left h _,(flip_mem hp).2⟩
  have he := (j.flip.Z_both hh).2
  change Z j.n (j.n-(j.n-j.k)) (1-(1-p)) < _ at he
  rwa [Nat.sub_sub_self j.interior.le,sub_sub_cancel] at he

end Jump

theorem Z_strict {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : Z n k p < esseenConstant := by
  rcases hk.eq_or_lt with he|h
  · subst k;exact Z_last hn hp
  by_cases hk₀ : k = 0
  · subst k
    by_cases h₁ : n = 1
    · subst n;exact Z_one hp
    exact Z_first (by omega) hp
  have hm : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : (k:ℝ)/n < 1 := (div_lt_one hm).mpr (by exact_mod_cast h)
  let j : Jump := ⟨n,k,k/n,1-k/n,div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk₀) hm,
    sub_pos.mpr ht,by ring,mul_div_cancel₀ _ hm.ne',h⟩
  exact j.Z_interior hp

end Zolotarev.Schulz
