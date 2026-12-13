module

public import Proof.FarIntegral
public import Proof.CentralLeading

@[expose] public section

/-! The leading term integrates exactly. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory Central BerryEsseen Bridge
variable {n : ℕ} {u p v w d L : ℝ} {mode : Bool} {J W : Box}

def anchor (mode : Bool) (d : ℝ) := if mode then 3/16+d/6 else 0

lemma lead_eq_wave (d : ℝ) :
    leadWave true d = fun u => 2*π*(3/8)*mainWave (8*d/3) 0 u := by
  funext u
  simp only [leadWave,ite_true,leading,mainWave,wave2,wave0,mul_zero,cos_zero]
  field_simp
  ring

lemma scale_sq : normalScale^2 = 2*π := by
  rw [normalScale,sq_sqrt (by positivity)]

lemma lead_integral (mode : Bool) (d : ℝ) :
    IntegrableOn (leadWave mode d) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), leadWave mode d u) = normalScale*anchor mode d := by
  cases mode
  · rw [show leadWave false d = fun _ => 0 by funext u; simp [leadWave]]
    simp [anchor]
  rw [lead_eq_wave]
  refine ⟨(mainWave_int _ _).const_mul _,?_⟩
  rw [integral_const_mul,← scale_sq,anchor,ite_eq_left rfl]
  have hh := mainWave_eq (8*d/3) 0
  norm_num at hh
  linarith only [congrArg (fun z => z*normalScale) hh]

lemma outer_integral (hn : 19 ≤ n) (hv : 0.13 ≤ v) :
    Cover (fun u => (Ioi (2*radius n v)).indicator
      (fun z => 2*π*tailWave n v z) u) (Ioi 0) (tailPrice n v) := by
  let g := fun z => 2*π*tailWave n v z
  have hh := tail_integral hn hv
  have hi : IntegrableOn g (Ioi (2*radius n v)) := hh.1.const_mul _
  refine ⟨(Ioi (2*radius n v)).indicator g,hi.integrable_indicator measurableSet_Ioi,?_,
    fun _ _ => le_rfl,?_⟩
  · intro x hx
    apply indicator_of_notMem
    intro he
    exact hx (mem_Ioi.mpr (by linarith only [mem_Ioi.mp he,radius_floor hn hv]))
  · rw [integral_indicator measurableSet_Ioi]
    unfold g
    rw [integral_const_mul,hh.2,mul_div_cancel₀ _ (show (2:ℝ)*π ≠ 0 by positivity)]

end Zolotarev.Projection
