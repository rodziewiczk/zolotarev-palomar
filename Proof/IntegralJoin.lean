module

public import Proof.IntegralLead

@[expose] public section

/-! Reconstruction of a global majorant from a single compact interval. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory Central BerryEsseen Bridge
variable {n : ℕ} {u p v w d L : ℝ} {mode : Bool} {J W : Box}

def outerTerm (n : ℕ) (v : ℝ) :=
  (Ioi (2*radius n v)).indicator (fun z => 2*π*tailWave n v z)

def amount (mode : Bool) (n : ℕ) (p v w L : ℝ) :=
  (normalScale*anchor mode (1-2*p)+weight mode w*L+tailPrice n v)/(2*π)

lemma Window.whole (h : Window n p v w mode J W) :
    2*π*envelope n p v w u ≤
      leadWave mode (1-2*p) u + weight mode w*need mode n p v w u + outerTerm n v u := by
  have hr := radius_floor h.size h.variance.1
  have hp : 0 < radius n v := by linarith
  have hw : w = 1/radius n v := h.width_eq
  have he : w*u ≤ 2 ↔ u ≤ 2*radius n v := by
    rw [hw,one_div,inv_mul_eq_div,div_le_iff₀ hp]
  unfold need outerTerm
  by_cases hy : w*u ≤ 2
  · have ht := weight_pos (show 0 < w by rw [hw];positivity) mode
    rw [ite_eq_left hy,indicator_of_notMem (notMem_Ioi.mpr (he.mp hy)),add_zero,
      mul_div_cancel₀ _ ht.ne']
    linarith
  · have ht := lt_of_not_ge (mt he.mpr hy)
    rw [ite_eq_right hy,mul_zero,add_zero,indicator_of_mem (mem_Ioi.mpr ht)]
    apply le_add_of_nonneg_of_le (lead_nonneg h.side u)
    rw [tailWave,← h.width_eq]
    exact mul_le_mul_of_nonneg_left (exterior h.size h.identity h.variance.1 h.width_eq ht)
      (by positivity)

theorem Window.major (h : Window n p v w mode J W)
    (hc : Cover (need mode n p v w) (Ioi 0) L) :
    Major n p v (amount mode n p v w L) := by
  have hw : 0 < w := h.width_eq.symm ▸ width_pos h.size (by linarith only [h.variance.1])
  have ht := (weight_pos hw mode).le
  obtain ⟨g,i,z,e,r⟩ := hc
  obtain ⟨j,l,b,s,t⟩ := outer_integral h.size h.variance.1
  obtain ⟨hm,hm'⟩ := lead_integral mode (1-2*p)
  have ih : IntegrableOn (fun u => weight mode w * g u) (Ioi 0) := i.integrableOn.const_mul _
  have ip : 0 < 2*π := by positivity
  refine ⟨fun u => (leadWave mode (1-2*p) u+weight mode w*g u+j u)/(2*π),
    ((hm.add ih).add l.integrableOn).div_const _,?_,?_⟩
  · intro u hu
    dsimp only
    rw [le_div_iff₀ ip,mul_comm,← h.width_eq]
    exact h.whole.trans (add_le_add (add_le_add_right
      (mul_le_mul_of_nonneg_left (e u hu) ht) _) (s u hu))
  · unfold amount
    have ij : IntegrableOn (fun u => leadWave mode (1-2*p) u+weight mode w*g u) (Ioi 0) := hm.add ih
    rw [integral_div,integral_add ij l.integrableOn,integral_add hm ih,
      hm',integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero z,
      setIntegral_eq_integral_of_forall_compl_eq_zero b]
    exact div_le_div_of_nonneg_right
      (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left r ht) _) t) ip.le

end Zolotarev.Projection
