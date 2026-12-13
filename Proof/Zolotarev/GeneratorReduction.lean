module

public import Proof.Zolotarev.Costs
public import Proof.Zolotarev.Stationary

@[expose] public section

/-!
Logical reduction from the generator grid tests to a strict inequality
for positive excess. All analytical and numerical hypotheses are explicit.
The supremum covers both rays and the full closed interval [0,1.5].
-/

noncomputable section
namespace Zolotarev.Grid.Generator

open Set

abbrev Ray := Bool × Icc (0:ℝ) 1.5

def peak (J : Bool → ℝ → ℝ → ℝ → ℝ) (p h : ℝ) :=
  sSup (Set.range fun i : Ray => J i.1 p h i.2.val)

theorem at_peak {J : Bool → ℝ → ℝ → ℝ → ℝ} {p h Δ c F ε : ℝ}
    (hΔ : 0 < Δ)
    (hj : ∀ s x, x ∈ Icc (0:ℝ) 1.5 → F + Δ*(J s p h x - c) < -ε) :
    F + Δ*(peak J p h - c) ≤ -ε := by
  have he : peak J p h ≤ (-ε - F) / Δ + c := by
    have H : (Set.range fun i : Ray => J i.1 p h i.2.val).Nonempty :=
      ⟨_,⟨true,⟨0,by norm_num⟩⟩,rfl⟩
    apply csSup_le H
    rintro _ ⟨i,rfl⟩
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ hΔ).mpr
    linarith [hj i.1 _ i.2.property]
  have hs := (le_div_iff₀ hΔ).mp (sub_le_iff_le_add.mpr he)
  linarith

theorem interpolate_excess {B δ Δ c C L J D ε : ℝ}
    (hb : 0 ≤ B) (hc : c ≤ C) (hΔ : 0 < Δ)
    (hδ : 0 ≤ δ) (hu : δ ≤ Δ) (he : 0 < ε)
    (h₀ : L ≤ C*B) (h₁ : L - c*B + Δ*(J-c) ≤ -ε) (hd : D ≤ L + δ*J) :
    D ≤ C*(B+δ) ∧ (0 < δ → D < C*(B+δ)) := by
  have ht : L - C*B + Δ*(J-C) ≤ -ε := by
    linarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hb hΔ.le)]
  have hs : Δ * (D - C*(B+δ)) ≤ -(δ*ε) := by
    linear_combination Δ * hd + (Δ-δ)*h₀ + δ*ht
  constructor
  · have hh := hs.trans (neg_nonpos.mpr (mul_nonneg hδ he.le))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hΔ)
  · intro hd'
    have hh := lt_of_le_of_lt hs (neg_neg_of_pos (mul_pos hd' he))
    exact sub_neg.mp (neg_of_mul_neg_right hh hΔ.le)

/-- Test for the active near-jump cells, using the derivative normalization
of the manuscript. Any common positive scaling of the derivatives cancels. -/
def NearTest (F : ℝ → ℝ) : Prop :=
  ∃ (G H J : ℝ → ℝ) (M : ℝ),
    (∀ y ∈ Icc (-0.06 : ℝ) 0.06, HasDerivAt F (G y) y) ∧
    (∀ y ∈ Icc (-0.06 : ℝ) 0.06, HasDerivAt G (H y) y) ∧
    (∀ y ∈ Icc (-0.06 : ℝ) 0.06, HasDerivAt H (J y) y) ∧
    (∀ y ∈ Icc (-0.06 : ℝ) 0.06, |J y| ≤ M) ∧
    G 0 = 0 ∧ H 0 + M/50 < 0

theorem reduce {n k m : ℕ} {P p h Δ δ c C D ε : ℝ} {w : Cost}
    {B : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {J : Bool → ℝ → ℝ → ℝ → ℝ}
    {a : Bool → ℝ → ℝ → ℝ}
    (hn : n ≤ 18) (hm : 0 < m)
    (hp : p ∈ Icc P (pAt P m)) (hh : |h| ≤ 0.5)
    (he : h+k-n*p ∈ Icc (-0.64 : ℝ) 0.05)
    (hb : 0 ≤ B p) (hc : c ≤ C) (hΔ : 0 < Δ)
    (hδ : 0 ≤ δ) (hu : δ ≤ Δ) (hε : 0 < ε) (hw : w.valid)
    (hJump : L p 0 ≤ C*B p)
    (hMajor : D ≤ L p h + δ * peak J p h)
    (hNear : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      Near n k (box P i j) → ∀ u ∈ Icc (pAt P i) (pAt P (i+1)), NearTest (L u))
    (hL : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      (box P i j).bounds w.Lp w.Lh (fun u v => L u v - c*B u))
    (hJ : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      ∀ s x, x ∈ Icc (0:ℝ) 1.5 →
        (box P i j).bounds w.Jp w.Jh (fun u v => J s u v x - c))
    (hX : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      ∀ u v, (box P i j).vertex u v → Tested n k u v → ∀ s l, l < 50 →
        0 < ξAt l + a s u v ∧
        Curvature (ξAt l) (ξAt (l+1)) ((ξAt l + a s u v) * w.Jξ)
          (fun x => (x + a s u v) * (J s u v x - c)))
    (hExt : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      ∀ u v, (box P i j).vertex u v → Tested n k u v → 0.06 ≤ |v| →
        L u v - c*B u + w.E₀ < 0)
    (hTop : ∀ i j, i < m → j < 50 → Active n k (box P i j) →
      ∀ u v, (box P i j).vertex u v → Tested n k u v → ∀ s l, l ≤ 50 →
        L u v - c*B u + Δ*(J s u v (ξAt l) - c) + w.E Δ < -ε) :
    D ≤ C*(B p+δ) ∧ (0 < δ → D < C*(B p+δ)) := by
  obtain ⟨i,j,hi,hj,hij⟩ := box_cover hm hp hh
  have hact := active hij hh he
  have htest := fun u v (hv : (box P i j).vertex u v) => tested hn hij hh he hv
  have hL' := hL i j hi hj hact
  have h₀ : L p h ≤ C * B p := by
    rcases le_or_gt |h| 0.06 with hsmall|hlarge
    · obtain ⟨G,H,K,M,d₁,d₂,d₃,hK,hg,ht⟩ :=
        hNear i j hi hj hact (near hij hsmall he) p hij.1
      exact (generator_near hsmall d₁ d₂ d₃ hK hg ht).trans hJump
    · have hlt : L p h - c*B p < 0 := by
        apply Rect.upper_strict (F := fun u v => L u v - c * B u) hw.1 hw.2.1 hL' _ hij
        intro u v huv
        rw [w.baseline]
        exact hExt i j hi hj hact u v huv (htest _ _ huv) (exterior hij hlarge huv)
      exact (sub_neg.mp hlt).le.trans (mul_le_mul_of_nonneg_right hc hb)
  refine interpolate_excess hb hc hΔ hδ hu hε h₀ (at_peak hΔ ?_) hMajor
  intro s x hx
  obtain ⟨l,hl,hl'⟩ := ξ_cover hx
  have hw' := fun u v (hv : (box P i j).vertex u v) =>
    hX i j hi hj hact u v hv (htest _ _ hv) s l hl
  refine box_test (F := fun u v => L u v - c*B u) (J := fun u v y => J s u v y - c)
    (a := a s) hw hΔ.le hij hl' hL' (hJ i j hi hj hact s x hx)
    (fun u v hv => (hw' u v hv).1) (fun u v hv => (hw' u v hv).2) ?_
  intro u v huv ξ hξ
  have ht := hTop i j hi hj hact u v huv (htest _ _ huv) s
  rcases hξ with rfl|rfl
  · exact ht _ hl.le
  · exact ht _ hl

end Zolotarev.Grid.Generator
