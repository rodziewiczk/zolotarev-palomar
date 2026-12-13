module

public import Proof.WaveTail
public import Proof.SevenGridW

@[expose] public section

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase

lemma far_negative {x : ℝ} (hx : x < -10) : majorant x ≤ 0.01 := by
  have ht := tail_upper (show 0 < -x by linarith)
  have he : tail (-x) ≤ 1/(-x) :=
    ht.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hs : 1/(-x)^2 ≤ (0.01:ℝ) := by
    rw [div_le_iff₀ (by nlinarith : 0 < (-x)^2)]
    nlinarith
  rw [majorant,closed,ite_eq_right (by linarith : ¬ 0 ≤ x),zero_add,gap,
    ite_eq_right (by linarith : ¬ 0 < x),ite_eq_left (by linarith : x < 0)]
  exact (mul_le_mul_of_nonneg_left (show 1/(-x)^2-1/(-x)+tail (-x) ≤ 0.01 by linarith)
    (Phase.weight_nonneg (-x))).trans (by linarith [Phase.weight_one (-x)])

namespace Grid

def upperWave (i k : ℕ) :=
  if i+10*unit < (k+3)*unit then 1360000000
  else if (k+13)*unit < i then 3350000000 else waveN i k

theorem upper_wave (i k : ℕ) :
    (1+(1/2+∫ s in half, flat (time i-k) s))*output ≤ upperWave i k := by
  have hu := unit_pos
  have he : (time i-k)*(unit:ℝ) = i-((k:ℝ)+3)*unit := by
    rw [time,point,sub_mul,sub_mul,div_mul_cancel₀ _ hu.ne']
    ring
  have hf := flat_upper_tail (time i-k)
  rw [upperWave]
  split
  next h =>
    have hh : (i:ℝ)+10*unit < ((k:ℝ)+3)*unit := by exact_mod_cast h
    have hc : time i-k < -10 := lt_of_mul_lt_mul_right (by linarith) hu.le
    norm_num [output]
    linarith only [hf,far_negative hc]
  next h =>
    split
    next =>
      have hc : majorant (time i-k) ≤ 2 := by
        have ht : closed (time i-k) ≤ 1 := by unfold closed; split <;> norm_num
        unfold majorant
        linarith only [ht,(gap_bounds (time i-k)).2]
      norm_num [output]
      linarith only [hf,hc]
    next h' =>
      have h₀ : ((k:ℝ)+3)*unit ≤ (i:ℝ)+10*unit := by exact_mod_cast le_of_not_gt h
      have h₁ : (i:ℝ) ≤ ((k:ℝ)+13)*unit := by exact_mod_cast le_of_not_gt h'
      have hb : |time i-k| ≤ 10 := by
        rw [abs_le]
        constructor <;> apply le_of_mul_le_mul_right _ hu <;> linarith
      rw [← le_div_iff₀ out_pos]
      have hv := setIntegral_mono_on (flat_int (time i-k)) (major_int _) measurableSet_Ioo
        (fun _ hs => major_bound hs hb)
      have hh := node_value i k
      rw [height,← major_integral] at hh
      linarith only [hv,hh]

end Grid
end Zolotarev.Seven.Direct
