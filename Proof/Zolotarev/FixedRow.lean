module

public import Proof.Zolotarev.FixedPrice

@[expose] public section

/-!
Scalar sufficient conditions for a single fixed cut at any sample size. The two
cases concern only the order of the marginal variances. Neither case
moves the cut. The square-root bounds are stated without radicals.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory

structure LocalRow where
  s : Rates
  u : ℝ
  τ : ℝ
  b : ℝ
  R : ℝ
  S : ℝ
  V : ℝ
  Y : ℝ
  Z : ℝ
  plus : Bool
  α : ℝ

namespace LocalRow

def a : ℝ := 0.1229

def cap (d : LocalRow) (m : ℝ) : ℝ :=
  d.V+d.Y*d.Z+d.R*(d.R+(d.u-d.α)-1/2)+(7/200)/m^2

structure Safe (d : LocalRow) (n : ℕ) (m : ℝ) : Prop where
  good : d.s.Admissible
  size : 3 ≤ n
  positive : 0 < m
  floor : m^2 ≤ n*(d.s.l*(1-d.s.l))
  lo : 1/3 ≤ d.s.l
  hi : d.u ≤ 0.51
  span : d.s.l+d.u ≤ 1
  top : d.u-d.α ≤ 1/2
  gap : 1/10 ≤ d.s.l-d.b
  t : d.τ ∈ Ioo (0:ℝ) 1
  radius : d.R ∈ Icc (2/5:ℝ) (n/3)
  y : 0 ≤ d.Y
  z : 0 ≤ d.Z
  y2 : 1/4+d.V ≤ d.Y^2
  z2 : d.V+d.R^2 ≤ d.Z^2
  gain : 2/5 ≤ 1-3*(d.R^2+d.S)/(2*m^2)
  scale : d.s.A^2 ≤ (99/100)^2*(1-d.τ)^3
  growth : (1-2*(d.s.l*(1-d.s.l)))*(3/2+3*(d.τ/(1-d.τ))/8) ≤ d.s.B
  price : (1-d.s.l)*fee d.τ ≤ d.s.J
  first : (1+(d.Y+d.Z)/(n*(1-d.u)))/6 ≤ d.s.X₀
  second : (-2/5+(d.Y+d.Z)/(n*d.s.l))/6 ≤ d.s.X₁
  third : (1+(d.Y+d.Z)/(n*d.s.l))/6 ≤ d.s.Z₁
  lowVar : d.S/n/(5*m) ≤ d.s.d₀
  highVar : d.V/n/(5*m) ≤ d.s.d₁
  larger : d.S ≤ d.V
  low : 0 < d.s.q₀ d.s.l d.α
  high : 0 < d.s.q₁ d.u d.b
  left : d.plus = false → d.cap m/(2*n*(1-d.u)) < d.s.q₀ d.s.l d.α
  right : d.plus = true → 1/(8*n*d.s.l) < d.s.q₁ d.u d.b

structure Fits (d : LocalRow) (n : ℕ) (μ ν : Measure ℝ) (p y r : ℝ) : Prop where
  prob : p ∈ Icc d.s.l d.u
  cut : y ∈ Icc d.α d.b
  pos : r ∈ Icc (-d.R) (max 0 (d.R-1))
  rel : variance μ ν p ≤ p*(1-p)*(d.τ/(1-d.τ))
  overall : n*variance μ ν p ≤ d.S
  low : n*second μ ≤ d.S
  high : n*second ν ≤ d.V
  left : second ν < second μ → d.plus = false
  right : second μ < second ν → d.plus = true

variable {n : ℕ} {m : ℝ} {d : LocalRow} {μ ν : Measure ℝ} {p y r : ℝ}

namespace Safe

variable (h : d.Safe n m)
include h

lemma rootY : √(1/4+d.V) ≤ d.Y := Real.sqrt_le_iff.mpr ⟨h.y,h.y2⟩

lemma rootZ : √(d.V+d.R^2) ≤ d.Z := Real.sqrt_le_iff.mpr ⟨h.z,h.z2⟩

lemma cap_le : c₀ d.V d.R (d.u-d.α) m ≤ d.cap m := by
  unfold c₀ cap
  linarith only [mul_le_mul h.rootY h.rootZ (sqrt_nonneg _) h.y]

lemma scale_le : d.s.A ≤ 99/100*scales (1-d.τ) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (scale_nonneg _))
  rw [mul_pow,scales,← pow_mul,Nat.mul_comm, pow_mul,
    Real.sq_sqrt (sub_nonneg.mpr h.t.2.le)]
  exact h.scale

lemma growth_le (f : d.Fits n μ ν p y r) :
    (1-2*(p*(1-p)))*(3/2+3*(variance μ ν p/(p*(1-p)))/8) ≤ d.s.B := by
  have hp := f.prob
  have hv : 0 < p*(1-p) := mul_pos (by linarith [hp.1,h.lo]) (by linarith [hp.2,h.hi])
  have ht := (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact f.rel :
    variance μ ν p ≤ d.τ/(1-d.τ)*(p*(1-p)))
  have hb : 0 ≤ 1-2*(p*(1-p)) := by nlinarith [sq_nonneg (p-1/2)]
  have he : 1-2*(p*(1-p)) ≤ 1-2*(d.s.l*(1-d.s.l)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-p-d.s.l by linarith [h.span,hp.2])]
  refine le_trans ?_ h.growth
  have hh : 0 < d.τ/(1-d.τ) := div_pos h.t.1 (sub_pos.mpr h.t.2)
  exact (mul_le_mul_of_nonneg_left (show 3/2+3*(variance μ ν p/(p*(1-p)))/8 ≤
    3/2+3*(d.τ/(1-d.τ))/8 by linarith) hb).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

lemma coverage (f : d.Fits n μ ν p y r) :
    d.s.Cover n p m (distanceCap d.V d.R) μ ν := by
  have hl : 0 < d.s.l := by linarith [h.lo]
  have hu : 0 < 1-d.u := by linarith [h.hi]
  have hm : 0 < m := h.positive
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.size; omega)
  have hv : distanceCap d.V d.R ≤ d.Y+d.Z := add_le_add h.rootY h.rootZ
  refine Rates.cover_row hn le_rfl hl (by linarith : d.u < 1)
    f.prob (by unfold distanceCap; positivity) ?_ ?_ ?_ ?_ ?_
  · exact le_trans (by gcongr) h.first
  · exact le_trans (by gcongr) h.second
  · exact le_trans (by gcongr) h.third
  · exact le_trans (div_le_div_of_nonneg_right ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact f.low)) (by positivity)) h.lowVar
  · exact le_trans (div_le_div_of_nonneg_right ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact f.high)) (by positivity)) h.highVar

theorem bounds (f : d.Fits n μ ν p y r) :
    LocalBounds d.s n μ ν p y r d.u d.τ n d.V d.R (d.u-d.α) m d.S := by
  have hp := f.prob
  have hy := f.cut
  have hpa : 1/3 ≤ p := h.lo.trans hp.1
  have hpb : p ≤ 0.51 := hp.2.trans h.hi
  have hl : y < d.s.l := by linarith [hy.2,h.gap]
  have hk : p-y ∈ Icc (1/10:ℝ) (d.u-d.α) := by
    exact ⟨by linarith [hy.2,h.gap,hp.1],by linarith [hy.1,hp.2]⟩
  have hu : d.u < 1 := by linarith [h.hi]
  have hc : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.size; omega)
  refine ⟨h.good,h.size,hn,le_rfl,by linarith [h.lo],by linarith [h.hi],
    hp,hl,hk,h.top,h.radius,
    by linarith [h.radius.1,hk.1,hk.2],f.pos,h.positive,?_,h.gain,h.t,
    f.rel,?_,?_,?_,h.scale_le,h.growth_le f,?_,?_,?_⟩
  · apply h.floor.trans
    apply mul_le_mul_of_nonneg_left _ hn.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-p-d.s.l by linarith [h.span,hp.2])]
  · exact f.overall
  · exact f.low.trans h.larger
  · exact f.high
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hp.1 1)
      (zero_le_one.trans (fee_pos h.t).le)).trans h.price
  · exact h.coverage f
  · refine Rates.separate h.good hp hc hy h.gap h.low h.high ?_ (fun hs => h.right (f.right hs))
    intro hs
    exact (div_le_div_of_nonneg_right h.cap_le
      (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le))).trans_lt (h.left (f.left hs))

end Safe
end LocalRow
end Zolotarev.Cut
