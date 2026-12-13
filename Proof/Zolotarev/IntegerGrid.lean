module

public import Proof.Zolotarev.Localization

@[expose] public section

/-! Outward rounding in integer arithmetic for the localization mesh. -/

noncomputable section
namespace Zolotarev.Grid.Localization

open Set

lemma floor_upper (u : ℤ) {d : ℤ} (hd : 0 < d) :
    (u : ℝ) / d < ((u / d : ℤ) : ℝ) + 1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  have hh : u < (u / d + 1) * d :=
    (Int.ediv_lt_iff_lt_mul hd).mp (by omega)
  exact_mod_cast hh

lemma floor_lower (u : ℤ) {d : ℤ} (hd : 0 < d) :
    ((u / d : ℤ) : ℝ) ≤ (u : ℝ) / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  exact_mod_cast Int.ediv_mul_le u hd.ne'

def cell (pl pr tl tr : ℤ) : Rect :=
  ⟨pl/10000, pr/10000, tl/10000, tr/10000⟩

def errNumerator (pl pr tl tr : ℤ) : ℤ :=
  (2150*(pr-pl)^2 + 10*(tr-tl)^2) * 10^14

def errInteger (pl pr tl tr : ℤ) : ℤ :=
  errNumerator pl pr tl tr / (8 * 10000^2) + 1

lemma err_strict (pl pr tl tr : ℤ) :
    (cell pl pr tl tr).error 2150 10 < (errInteger pl pr tl tr : ℝ) / 10^14 := by
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 10^14)).mpr
  unfold errInteger
  rw [Int.cast_add,Int.cast_one]
  refine lt_of_eq_of_lt ?_ (floor_upper (errNumerator pl pr tl tr)
    (by norm_num : (0 : ℤ) < 8 * 10000^2))
  unfold errNumerator cell Rect.error Error
  push_cast
  ring

/-- This is the exact strict integer comparison used at each
non-discarded leaf of match_real.py. -/
theorem test_of_integer {U : ℝ → ℝ → ℝ} {pl pr tl tr best pen : ℤ}
    (hc : (cell pl pr tl tr).bounds 2150 10 U)
    (hv : ∀ u v, (cell pl pr tl tr).vertex u v → U u v ≤ (best : ℝ) / 10^14)
    (ht : best + errInteger pl pr tl tr < pen) :
    Row.test (cell pl pr tl tr) U ((pen : ℝ) / 10^14) := by
  refine ⟨hc, ?_⟩
  intro u v huv
  apply lt_trans (add_lt_add_of_le_of_lt (hv u v huv) (err_strict _ _ _ _))
  rw [← add_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast ht) (by norm_num)

lemma scale_band {D : ℝ} (hD : 0 < D) (j : Band)
    (hx : 2 / D ≤ ((j.val : ℝ) + 41) / 64) : scaleLo j ≤ D := by
  have hh := (div_le_iff₀ hD).mp hx
  unfold scaleLo
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end Zolotarev.Grid.Localization
