module

public import Proof.Zolotarev.Hermite

@[expose] public section

/-!
Taylor comparison by monotonicity of the second-order remainder.
A polynomial lower bound on the third derivative yields an explicit
fifth-degree bound for the remainder on the negative half-line.
-/

noncomputable section
namespace Zolotarev.Cut

open Set

structure Triple (f g h k : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt f (g x) x
  second : ∀ x, HasDerivAt g (h x) x
  third : ∀ x, HasDerivAt h (k x) x

def remain (f g h : ℝ → ℝ) (x u : ℝ) := f (x+u)-f x-g x*u-h x*u^2/2

namespace Triple

variable {f g h k : ℝ → ℝ} {a b c u : ℝ}

lemma shift (hd : Triple f g h k) (x : ℝ) :
    Triple (fun z => f (x+z)) (fun z => g (x+z)) (fun z => h (x+z)) (fun z => k (x+z)) := by
  have he (z : ℝ) := (hasDerivAt_id' z).const_add x
  exact ⟨fun z => by simpa using! (hd.first _).comp z (he z),
    fun z => by simpa using! (hd.second _).comp z (he z),
    fun z => by simpa using! (hd.third _).comp z (he z)⟩

lemma neg (hd : Triple f g h k) : Triple (fun z => -f z) (fun z => -g z)
    (fun z => -h z) (fun z => -k z) :=
  ⟨fun z => (hd.first z).neg,fun z => (hd.second z).neg,fun z => (hd.third z).neg⟩

lemma subtract (hd : Triple f g h k) {F G H K : ℝ → ℝ} (he : Triple F G H K) :
    Triple (fun z => f z-F z) (fun z => g z-G z) (fun z => h z-H z) (fun z => k z-K z) :=
  ⟨fun z => (hd.first z).sub (he.first z),fun z => (hd.second z).sub (he.second z),
    fun z => (hd.third z).sub (he.third z)⟩

lemma mono (hd : Triple f g h k) (hk : ∀ z, 0 ≤ k z) (hg : g 0=0) (hh : h 0=0) :
    Monotone f := by
  have hm : Monotone h := monotone_of_deriv_nonneg (fun z => (hd.third z).differentiableAt)
    (fun z => by rw [(hd.third z).deriv]; exact hk z)
  have hn (z : ℝ) : 0 ≤ g z := by
    rcases le_total 0 z with hz|hz
    · have he : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Ici _) (fun x _ => (hd.second x).continuousAt.continuousWithinAt)
        (fun x _ => (hd.second x).hasDerivWithinAt)
        (fun _ hx => hh.symm.le.trans (hm (interior_subset hx)))
      exact hg.symm.le.trans (he self_mem_Ici hz hz)
    · have he : AntitoneOn g (Iic 0) := antitoneOn_of_hasDerivWithinAt_nonpos
        (convex_Iic _) (fun x _ => (hd.second x).continuousAt.continuousWithinAt)
        (fun x _ => (hd.second x).hasDerivWithinAt)
        (fun z hx => (hm (show z ≤ 0 from (show z ∈ Iic (0:ℝ) from interior_subset hx))).trans hh.le)
      exact hg.symm.le.trans (he hz self_mem_Iic hz)
  exact monotone_of_deriv_nonneg (fun x => (hd.first x).differentiableAt)
    (fun x => by rw [(hd.first x).deriv]; exact hn x)

lemma compare (hd : Triple f g h k) (hk : ∀ z, a+b*z+c*z^2 ≤ k z) :
    Monotone fun z => f z - (g 0*z + h 0*z^2/2 + a*z^3/6 + b*z^4/24 + c*z^5/60) := by
  let F (z : ℝ) := g 0*z + h 0*z^2/2 + a*z^3/6 + b*z^4/24 + c*z^5/60
  let G (z : ℝ) := g 0 + h 0*z + a*z^2/2 + b*z^3/6 + c*z^4/12
  let H (z : ℝ) := h 0 + a*z + b*z^2/2 + c*z^3/3
  have he : Triple F G H (fun z => a+b*z+c*z^2) := by
    constructor
    · intro z
      have hz := hasDerivAt_id' z
      convert (((((hz.const_mul (g 0)).add (((hz.pow 2).const_mul (h 0)).div_const 2)).add
        (((hz.pow 3).const_mul a).div_const 6)).add (((hz.pow 4).const_mul b).div_const 24)).add
        (((hz.pow 5).const_mul c).div_const 60)) using 1
      unfold G
      ring
    · intro z
      have hz := hasDerivAt_id' z
      convert (((((hz.const_mul (h 0)).const_add (g 0)).add
        (((hz.pow 2).const_mul a).div_const 2)).add (((hz.pow 3).const_mul b).div_const 6)).add
        (((hz.pow 4).const_mul c).div_const 12)) using 1
      unfold H
      ring
    · intro z
      have hz := hasDerivAt_id' z
      convert ((((hz.const_mul a).const_add (h 0)).add
        (((hz.pow 2).const_mul b).div_const 2)).add (((hz.pow 3).const_mul c).div_const 3)) using 1
      ring
  exact (hd.subtract he).mono (fun z => sub_nonneg.mpr (hk z)) (by simp [G]) (by simp [H])

lemma cubic (hd : Triple f g h k) (hk : ∀ z, -1 ≤ k z) (x : ℝ) :
    (0 ≤ u → -u^3/6 ≤ remain f g h x u) ∧ (u ≤ 0 → remain f g h x u ≤ -u^3/6) := by
  have hm := (hd.shift x).compare (a := -1) (b := 0) (c := 0) (fun z => by simpa using hk (x+z))
  unfold remain
  constructor <;> intro hu <;> have he := hm hu <;> simp only [add_zero] at he <;> linarith

theorem absolute (hd : Triple f g h k) (hk : ∀ z, |k z| ≤ 1) (x u : ℝ) :
    |remain f g h x u| ≤ |u|^3/6 := by
  have hl := hd.cubic (fun z => (abs_le.mp (hk z)).1) x (u := u)
  have hu := hd.neg.cubic (fun z => neg_le_neg (abs_le.mp (hk z)).2) x (u := u)
  unfold remain at hl hu ⊢
  rcases le_total 0 u with hz|hz
  · rw [abs_of_nonneg hz,abs_le]
    constructor <;> linarith [hl.1 hz,hu.1 hz]
  · rw [abs_of_nonpos hz,abs_le]
    constructor <;> linarith [hl.2 hz,hu.2 hz]

end Triple
end Zolotarev.Cut
