module

public import Proof.SchulzAtoms

@[expose] public section

/-! Compactness is needed for strictness of the supremum. The only
potential discontinuity is the standardized normal term at the endpoints. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

lemma gauss_range (x : ℝ) : gaussianCDF x ∈ Icc (0:ℝ) 1 := by
  have he := tail_nn x
  rw [tail,gaussianCDF_neg] at he
  exact ⟨measureReal_nonneg,by linarith only [he]⟩

lemma scaled_cont (n k : ℕ) (p : ℝ) :
    ContinuousAt (fun q => σ n q*gaussianCDF (bernoulliSumAtom q n k)) p := by
  have hs : Continuous (σ n) := by unfold σ;fun_prop
  by_cases h : σ n p = 0
  · rw [ContinuousAt]
    simp only [h,zero_mul]
    have he := hs.continuousAt (x := p) |>.tendsto
    rw [h] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
    · exact fun q => mul_nonneg (sqrt_nonneg _) (gauss_range _).1
    exact fun q => mul_le_of_le_one_right (sqrt_nonneg _) (gauss_range _).2
  have ha : ContinuousAt (fun q => bernoulliSumAtom q n k) p :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div hs.continuousAt h
  exact hs.continuousAt.mul ((hasDerivAt_gaussianCDF _).continuousAt.comp ha)

lemma Z_cont (n k : ℕ) : Continuous (Z n k) := by
  have hs : Continuous (σ n) := by unfold σ;fun_prop
  have hu : Continuous (partialMass n (k+1)) := by
    unfold partialMass bernoulliSumMass
    fun_prop
  have hb : Continuous b := by unfold b;fun_prop
  have he : Z n k = fun p => (σ n p*partialMass n (k+1) p-
      σ n p*gaussianCDF (bernoulliSumAtom p n k))/b p := by
    funext p;unfold Z;ring
  rw [he]
  exact ((hs.mul hu).sub (continuous_iff_continuousAt.mpr (scaled_cont n k))).div hb
    (fun p => (b_pos p).ne')

lemma Z_closed (hn : 0 < n) (hk : k ≤ n) (hp : p ∈ Icc (0:ℝ) 1) : Z n k p < esseenConstant := by
  rcases hp.1.eq_or_lt with he|hl
  · subst p;simpa [Z,σ] using esseen_pos
  rcases hp.2.eq_or_lt with he|hu
  · subst p;simpa [Z,σ] using esseen_pos
  exact Z_strict hn hk ⟨hl,hu⟩

theorem uniform_jumps (hn : 0 < n) :
    ∃ c : ℝ, 0 ≤ c ∧ c < esseenConstant ∧ ∀ k ≤ n, ∀ p ∈ Icc (0:ℝ) 1, Z n k p ≤ c := by
  have he (k : ℕ) := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (Z_cont n k).continuousOn
  choose q hq hmax using he
  obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image (Finset.range (n+1)) (fun k => Z n k (q k))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨max 0 (Z n k (q k)),le_max_left _ _,max_lt esseen_pos
    (Z_closed hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (hq k)),?_⟩
  intro i hi p hp
  exact ((hmax i hp).trans (hk' i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))).trans
    (le_max_right _ _)

end Zolotarev.Schulz
