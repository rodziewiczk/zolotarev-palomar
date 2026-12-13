module

public import Proof.ArcIntegral
public import Proof.SevenNet

@[expose] public section

/-! The two kernels are finite mixtures of the same translates.
Retaining the full phase only changes the upper endpoint. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


variable (m : Model) (full : Bool)

def level (p t : ℝ) :=
  kernelAt m p t + ∫ s in arc full, signal m p t s

lemma arc_signal_int (p t : ℝ) : IntegrableOn (signal m p t) (arc full) := by
  rw [show signal m p t = fun s => ∑ j ∈ Finset.range (m.n+1), mass m p j*flat (t-j) s by
    ext s; exact signal_eq m _ _ _]
  exact integrable_finsetSum _ (fun j _ => (arc_int full _).const_mul _)

theorem level_sum (p t : ℝ) :
    level m full p t = ∑ j ∈ Finset.range (m.n+1), mass m p j*W full (t-j) := by
  rw [level,kernel_sum]
  simp_rw [signal_eq m]
  rw [integral_finsetSum _ (fun j _ => (arc_int full _).const_mul _)]
  simp_rw [integral_const_mul,W,mul_add,Finset.sum_add_distrib]

lemma level_eq (p t : ℝ) :
    level m full p t = 1/2+∫ s in Ioo 0 (endpoint full), signal m p t s := by
  have hh : Ioc (0:ℝ) (1/2) ∪ Ioc (1/2) (endpoint full) = Ioc 0 (endpoint full) :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (limits full).1.le
  have he : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) (endpoint full)) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hl := signal_int m p t
  have hu := arc_signal_int m full p t
  rw [half,← integrableOn_Ioc_iff_integrableOn_Ioo] at hl
  rw [arc,← integrableOn_Ioc_iff_integrableOn_Ioo] at hu
  rw [← integral_Ioc_eq_integral_Ioo,← hh,setIntegral_union he measurableSet_Ioc hl hu,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,← add_assoc]
  rfl

end Zolotarev.Arc
