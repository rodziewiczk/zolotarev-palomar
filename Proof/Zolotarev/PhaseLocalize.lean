module

public import Proof.Zolotarev.PhaseRows

@[expose] public section

/-!
Logical implication of the three tests. The numerical cover and the
analytic comparison on the bands remain separate hypotheses.
-/

noncomputable section
namespace Zolotarev.Grid.PhaseCheck.Row

open Set MeasureTheory Match Phase Frequency

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)
  {d : Row} {b : Rect} {p₀ z δ l pen value H corr : ℝ}

lemma coordinates (d : Row) (hi : b.inside p₀ (d.n*p₀+z)) :
    z ∈ Icc (b.y₀ - d.n*b.x₁) (b.y₁ - d.n*b.x₀) := by
  constructor
  · linarith [hi.2.1,mul_le_mul_of_nonneg_left hi.1.2 (Nat.cast_nonneg (α := ℝ) d.n)]
  · linarith [hi.2.2,mul_le_mul_of_nonneg_left hi.1.1 (Nat.cast_nonneg (α := ℝ) d.n)]

lemma free_bounds (hf : d.free b) (hi : b.inside p₀ (d.n*p₀+z)) :
    p₀ ∈ Icc (0.34:ℝ) 0.48 ∧ z ∈ Icc (-0.585:ℝ) 0.045 := by
  have hc := d.coordinates hi
  exact ⟨⟨hf.1.trans hi.1.1,hi.1.2.trans hf.2.1⟩,
    hf.2.2.1.le.trans hc.1,hc.2.trans hf.2.2.2.le⟩

lemma inside_goal (hf : d.inside b) (hi : b.inside p₀ (d.n*p₀+z))
    (hx : d.n*δ < (target d.n).x) : d.goal p₀ z δ := by
  have hc := d.coordinates hi
  exact ⟨⟨hf.1.trans hi.1.1,hi.1.2.trans hf.2.1⟩,
    ⟨hf.2.2.1.trans hc.1,hc.2.trans hf.2.2.2⟩,hx⟩

omit [IsProbabilityMeasure μ] in
lemma drop {fee : Bin → ℝ} {a D lam : ℝ} {j : Bin} (hlam : 0 < lam)
    (ht : d.penalty fee lam l a D pen) (hl : period μ ≤ l)
    (hD : costScale μ lam ≤ D) (hs : lo j ≤ costScale μ lam)
    (hval : (d.c-fee j)*excess μ ≤ value) (hv : value < pen) :
    excess μ < a := by
  obtain ⟨hp,hq⟩ := ht j (hs.trans hD)
  by_contra! h
  have hh : max a ((lo j-l)/lam) ≤ excess μ := by
    refine max_le h ((div_le_iff₀ hlam).mpr ?_)
    unfold costScale at hs
    linarith
  linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hp.le)]

include hm in
lemma coarse_stage (hc : d.comparison μ H value) (hf : d.free b)
    (hi : b.inside (p μ) (d.n*p μ+H*r μ))
    (hρ : ρ μ ≤ 2.13) (hco : d.coarse b pen) (hv : value < pen) :
    excess μ < 0.06 := by
  obtain ⟨l,hl,h94,h77⟩ := hco
  have hp := (free_bounds hf hi).1
  have hl' := (period_left hm (by linarith [hf.1]) hi.1.1 hp.2).trans hl
  obtain ⟨h₁,h₁'⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hρ
  obtain ⟨j,hj⟩ := scale_bin hm h₁ h₁'
  have hu := drop (by norm_num) h94 hl' h₁' hj.1 (hc.1 j h₁ hj).2 hv
  obtain ⟨h₂,h₂'⟩ := second_scale hm hp hu.le
  obtain ⟨k,hk⟩ := scale_bin hm h₂ (by linarith)
  exact drop (by norm_num) h77 hl' h₂' hk.1 (hc.2.1 k h₂ hk) hv

include hm in
lemma phase_stage (hn : 0 < d.n) (hc : d.comparison μ H value) (hf : d.free b)
    (hi : b.inside (p μ) (d.n*p μ+H*r μ))
    (hd : excess μ ≤ 0.06) (ht : d.phaseTest b corr) (hv : value < corr) :
    d.goal (p μ) (H*r μ) (excess μ) := by
  obtain ⟨a,B,C,y,l,x₀,π₀,i,ha,hB,hC,hl,hj,hb,hc',hπ,hπ',hy,hx,hcorr⟩ := ht
  obtain ⟨hp,hz⟩ := free_bounds hf hi
  have hl' := (period_left hm (by linarith [hf.1]) hi.1.1 hp.2).trans hl
  obtain ⟨h₃,h₃'⟩ := final_scale hm hp hd
  obtain ⟨j,hu⟩ := scale_bin hm h₃ (by linarith [(free_region hm hp).2.1])
  have hs := hj j (hu.1.trans (h₃'.trans (add_le_add_left hl' _)))
  have ht := hy.trans (phase_floor hπ hπ' i hi.2)
  have he : ¬ (0 ≤ x₀ ∧ x₀ ≤ d.n*excess μ) := by
    rintro ⟨h₀,h₁⟩
    have hh := scale_correction hm hn hz h₁ h₀ ha hB hC hs hb hc' ht
    have hh' := hcorr.trans (hh.trans (hc.2.2 j h₃ hd hu))
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hv
      (show 0 < (d.n:ℝ) by exact_mod_cast hn))) hh'
  rcases hx with rfl|⟨rfl,hins⟩
  · exact False.elim (he ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) hm.excess_nonneg⟩)
  · exact inside_goal hins hi (lt_of_not_ge (fun h => he ⟨(target_pos d.n).le,h⟩))

include hm in
theorem localize {U : ℝ → ℝ → ℝ}
    (hn : 0 < d.n) (hp : p μ ∈ Icc (0.14:ℝ) 0.86) (hρ : ρ μ ≤ 2.13)
    (hf : |H| ≤ d.height)
    (hc : d.comparison μ H (U (p μ) (d.n*p μ+H*r μ)))
    (ht : Rect.Cover (d.leaf U) d.start) :
    d.goal (p μ) (H*r μ) (excess μ) := by
  have he : |H*r μ| ≤ d.height/2 := by
    rw [abs_mul,abs_of_pos hm.r_pos]
    linarith [mul_le_mul hf (radius_le hm) hm.r_pos.le ((abs_nonneg H).trans hf)]
  have hi : d.start.inside (p μ) (d.n*p μ+H*r μ) := by
    refine ⟨hp,?_⟩
    unfold start
    constructor <;> dsimp <;>
      linarith [(abs_le.mp he).1,(abs_le.mp he).2,
        mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α := ℝ) d.n),
        mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) d.n)]
  obtain ⟨b,hb,hmem⟩ := ht.locate hi
  have hs := d.coordinates hmem
  have hu {s : ℝ} (h : Localization.Row.test b U s) :
      U (p μ) (d.n*p μ+H*r μ) < s :=
    Rect.upper_strict (by norm_num) (by norm_num) h.1 h.2 hmem
  rcases hb with hw | hz | ⟨hfree,pen,corr,ht₁,ht₂,hco,hph⟩
  · rcases hw with h | h <;> linarith [hs.1,hs.2,(abs_le.mp he).1,(abs_le.mp he).2]
  · obtain ⟨h₁,h₁'⟩ := first_scale hm hp hρ
    obtain ⟨j,hj⟩ := scale_bin hm h₁ h₁'
    obtain ⟨hl,hh⟩ := hc.1 j h₁ hj
    exact False.elim ((not_le_of_gt (hu hz))
      ((mul_nonneg (sub_nonneg.mpr hl.le) hm.excess_nonneg).trans hh))
  · have hd := coarse_stage hm hc hfree hmem hρ hco (hu ht₁)
    exact phase_stage hm hn hc hfree hmem hd.le hph (hu ht₂)

end Zolotarev.Grid.PhaseCheck.Row
