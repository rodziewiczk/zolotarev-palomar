module

public import Proof.ArcChords
public import Proof.ArcCharges

@[expose] public section

/-! A common quadratic interpolation error for both scores. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

variable (m : Model) (full : Bool)

def surface (p t : ℝ) :=
  level m full p t - normalAt m p t - quadratic m p

theorem surface_p (hn : m.n ≤ 4) (t : ℝ) : Chord band (fun p => surface m full p t) 144 := by
  have hh : Chord band (fun p => -quadratic m p) ((m.quad:ℝ)/Grid.output) := by
    apply convex_chord (by positivity)
    refine ⟨convex_Icc _ _,?_⟩
    intro l _ z _ a b _ _ hs
    simp only [smul_eq_mul,quadratic]
    linarith only [hs,congrArg (fun w : ℝ => w*((m.offset:ℝ)/Grid.output)) hs]
  have hw := ((level_p m full t).add (normal_p m t)).add hh
  unfold surface
  simp only [sub_eq_add_neg]
  have hq : (m.quad:ℝ)/Grid.output ≤ ↑(if m.n ≤ 4 then 2 else 1 : ℕ) :=
    (div_le_iff₀ Grid.out_pos).mpr (by exact_mod_cast m.cap)

  rw [ite_eq_left hn,Nat.cast_ofNat] at hq
  have hc : (m.n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hd : (↑(m.n-1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show m.n-1 ≤ 3 by omega)
  have he : 5*(m.n:ℝ)*↑(m.n-1:ℕ)*(endpoint full)^2 ≤ 60 := by
    have hu := mul_le_mul hc hd (Nat.cast_nonneg _) (by norm_num)
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by linarith)
    exact pow_le_one₀ (by linarith [(limits full).1]) (limits full).2
  exact hw.relax (by linarith)

theorem surface_t {p : ℝ} (hp : p ∈ band) : Chord univ (surface m full p) 6 := by
  have hw := ((level_t m full hp).add (normal_t m hp)).relax
    (show 5*(endpoint full)^2+0.5 ≤ 6 by cases full <;> norm_num [endpoint])
  intro l hl z hz a b ha hb hs
  unfold surface
  linarith only [hw l hl z hz a b ha hb hs,congrArg (fun w : ℝ => w*quadratic m p) hs]

end Zolotarev.Arc
