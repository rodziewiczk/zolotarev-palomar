module

public import Proof.ArcThird
public import Proof.ArcSamples
public import Proof.ArcTangent

@[expose] public section

/-! Upper sums at the variance control points. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Seven.FP Seven.Tariff Frequency

lemma area_bound {v : ℝ} {N n m : ℕ} (d : ℕ)
    (hv : v ∈ Ioc (0:ℝ) (1/4)) (hm : Dn v m)
    (hn : 0 < N) (hg : (3*N)%25 = 0) (hc : thirdArea d m N ≤ n) :
    third d v ≤ val n := by
  let f := panel d m (3*N)
  have hh : (↑(2*N:ℕ):ℝ)/(↑(2*(3*N):ℕ):ℝ) = 1/3 := by
    push_cast
    field_simp
  have hi := third_int d hv.1
  rw [← hh,← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have ht := sum_tiles (w := f) (by omega : 0 < 2*(3*N)) hi
    (fun _ hk _ hs => panel_ok d hv.2 hm (by omega) hg (by omega) hs) (le_refl _)
  rw [hh,integral_Ioc_eq_integral_Ioo] at ht
  have ha : Up (val (addTiles f (2*N))) (addTiles f (2*N)) := ⟨nn _,le_rfl⟩
  have hb := ha.divNat (by omega : 0 < 2*(3*N))
  exact (ht.trans hb.2).trans (val_mono hc)

lemma bound0 : third 0 (1/4-0) ≤ 0.0259319183 := by
  refine (area_bound 0 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample0).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound1 : third 0 (1/4-0.006) ≤ 0.0265332239 := by
  refine (area_bound 0 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample1).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound2 : third 0 (1/4-0.016) ≤ 0.0275556717 := by
  refine (area_bound 0 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample2).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound3 : third 0 (1/4-0.032) ≤ 0.0293151255 := by
  refine (area_bound 0 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample3).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound4 : third 1 (1/4-0) ≤ 0.0212713302 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample4).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound5 : third 1 (1/4-0.01) ≤ 0.0221135519 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample5).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound6 : third 1 (1/4-0.014) ≤ 0.0224993782 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample6).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound7 : third 1 (1/4-0.018) ≤ 0.0228920685 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample7).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound8 : third 1 (1/4-0.022) ≤ 0.0232916227 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample8).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound9 : third 1 (1/4-0.029) ≤ 0.0240473658 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample9).trans ?_
  norm_num [val,Seven.FP.M]

lemma bound10 : third 1 (1/4-0.04) ≤ 0.0253358576 := by
  refine (area_bound 1 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
    (by decide) (by decide) sample10).trans ?_
  norm_num [val,Seven.FP.M]

end Zolotarev.Arc
