module

public import Proof.Zolotarev.SineFloor

@[expose] public section

/-! Four consecutive derivative comparisons for sine and cosine. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Phase

lemma actual8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320 - (cos z))
    (g := fun z => sin z - (z-z^3/6+z^5/120-z^7/5040)) _ (by norm_num)
    (fun z hz => by have he := sin_seventh hz; unfold sin7 at he; linarith only [he]) hx
  intro z
  have h := hasDerivAt_id' z
  convert ((((((h.pow 2).div_const 2).const_sub 1).add ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)).add ((h.pow 8).div_const 40320)).sub (Real.hasDerivAt_cos z) using 1
  norm_num
  ring

lemma actual9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120-x^7/5040+x^9/362880 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880 - (sin z))
    (g := fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320 - (cos z)) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (actual8 hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert ((((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub ((h.pow 7).div_const 5040)).add ((h.pow 9).div_const 362880)).sub (Real.hasDerivAt_sin z) using 1
  norm_num
  ring

lemma actual10 {x : ℝ} (hx : 0 ≤ x) :
    1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800 ≤ cos x := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => cos z - (1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800))
    (g := fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880 - (sin z)) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (actual9 hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (Real.hasDerivAt_cos z).sub (((((((h.pow 2).div_const 2).const_sub 1).add ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)).add ((h.pow 8).div_const 40320)).sub ((h.pow 10).div_const 3628800)) using 1
  norm_num
  ring

lemma actual11 {x : ℝ} (hx : 0 ≤ x) :
    x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800 ≤ sin x := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => sin z - (z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800))
    (g := fun z => cos z - (1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800)) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (actual10 hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (Real.hasDerivAt_sin z).sub (((((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub ((h.pow 7).div_const 5040)).add ((h.pow 9).div_const 362880)).sub ((h.pow 11).div_const 39916800)) using 1
  norm_num
  ring

end Zolotarev.Projection
