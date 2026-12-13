module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certificates for conditional $K_1$ remainder, sign mass, inward budget, and $\sqrt{10}$

This module discharges eight active-route obligations from
`certificates/certificate_index.md`:

- `C73` (`CERT-CONST-SQRT10`, anchors `j:local:sign`, `dc:tail-normalization`):
  `3162277660 / 10^9 < √10 < 3162277661 / 10^9`.
- `C44` (`CERT-CONST-BINARY-DEFECT`, anchor `j:local:re:residual`):
  `616 / 25 < 2 * (6 + 2 * √10) < 25`.
- `C65` (`CERT-ATLAS-A8-F-SOS`, anchor `j:local:entry201:Kexact`):
  sum-of-squares completion of `F(x, a, t) = x^2 + 2 a x + 3 a^2 - 3 - (3/2) t (x + 2 a)`
  around `(3t/8, 3t/8)`, together with its exact 4-corner maximum and 5-clipped-candidate
  minimum on any closed rectangle `[x_l, x_u] × [a_l, a_u]`.
- `C67` (`CERT-ATLAS-A14-SIGN-MASS-DERIV`, anchor `j:local:sign-mass`):
  derivative numerator factorization for `(a^2 + (1 - a)^2)^2 / a`.
- `C68` (`CERT-CONST-SIGN-MASS`, anchor `j:local:sign-mass`):
  `11261 / 25000 < 8 * (7 * √7 - 17) / 27 < 1 / 2`.
- `C69` (`CERT-ATLAS-A15-INWARD-DERIV`, anchor `j:local:ext:inward-I`):
  derivative numerator identity for the inward-budget lower bound `I(p, s, d)`.
- `C70` (`CERT-ATLAS-A15-B-FLOOR`, anchor `j:local:ext:inward-deficit`):
  algebraic floor identity for `B = 2 l / d - 3 u / 2 ≥ 5 / 4`.
- `C71` (`CERT-ATLAS-A15-G-FLOOR`, anchor `j:local:ext:inward-quadratic`):
  algebraic floor identity for `G = 1 / ((1 - l) d) - 3 (1 - 2 l (1 - l)) / (8 l (1 - l))`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-! ## `C73` and `C44`: Rational enclosures for `√10` and `2 * (6 + 2 * √10)` -/

/-- `CERT-CONST-SQRT10` (`C73`, lower bound): `3162277660 / 10^9 < √10`. -/
theorem certConstSqrt10_lower :
    (3162277660 / 1000000000 : ℝ) < Real.sqrt 10 := by
  have hsq : Real.sqrt 10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hlt : ((3162277660 / 1000000000 : ℝ)) ^ 2 < 10 := by norm_num
  nlinarith

/-- `CERT-CONST-SQRT10` (`C73`, upper bound): `√10 < 3162277661 / 10^9`. -/
theorem certConstSqrt10_upper :
    Real.sqrt 10 < (3162277661 / 1000000000 : ℝ) := by
  have hsq : Real.sqrt 10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hgt : (10 : ℝ) < ((3162277661 / 1000000000 : ℝ)) ^ 2 := by norm_num
  nlinarith

/-- `CERT-CONST-SQRT10` (`C73`, anchors `j:local:sign`, `dc:tail-normalization`):
two-sided strict rational enclosure of `√10`. -/
theorem certConstSqrt10 :
    (3162277660 / 1000000000 : ℝ) < Real.sqrt 10 ∧
      Real.sqrt 10 < (3162277661 / 1000000000 : ℝ) :=
  ⟨certConstSqrt10_lower, certConstSqrt10_upper⟩

/-- `CERT-CONST-BINARY-DEFECT` (`C44`, lower bound, anchor `j:local:re:residual`):
`616 / 25 < 2 * (6 + 2 * √10)`. -/
theorem certConstBinaryDefect_lower :
    (616 / 25 : ℝ) < 2 * (6 + 2 * Real.sqrt 10) := by
  linarith [certConstSqrt10_lower]

/-- `CERT-CONST-BINARY-DEFECT` (`C44`, upper bound, anchor `j:local:re:residual`):
`2 * (6 + 2 * √10) < 25`. -/
theorem certConstBinaryDefect_upper :
    2 * (6 + 2 * Real.sqrt 10) < (25 : ℝ) := by
  linarith [certConstSqrt10_upper]

/-- `CERT-CONST-BINARY-DEFECT` (`C44`, anchor `j:local:re:residual`):
two-sided strict rational enclosure of `2 * (6 + 2 * √10)`. -/
theorem certConstBinaryDefect :
    (616 / 25 : ℝ) < 2 * (6 + 2 * Real.sqrt 10) ∧
      2 * (6 + 2 * Real.sqrt 10) < (25 : ℝ) :=
  ⟨certConstBinaryDefect_lower, certConstBinaryDefect_upper⟩

/-! ## `C65`: `CERT-ATLAS-A8-F-SOS` and exact rectangle extrema (`j:local:entry201:Kexact`) -/

/-- The quadratic conditional-variance kernel
`F(x, a, t) = x^2 + 2 a x + 3 a^2 - 3 - (3/2) t (x + 2 a)` in `j:local:entry201:Kexact`. -/
def kExactKernelPoly (x a t : ℝ) : ℝ :=
  x ^ 2 + 2 * a * x + 3 * a ^ 2 - 3 - (3 / 2 : ℝ) * t * (x + 2 * a)

/-- `CERT-ATLAS-A8-F-SOS` (`C65`, anchor `j:local:entry201:Kexact`):
exact sum-of-squares identity around the stationary point `(3t/8, 3t/8)`. -/
theorem certAtlasA8FSos (x a t : ℝ) :
    kExactKernelPoly x a t - kExactKernelPoly (3 * t / 8) (3 * t / 8) t =
      ((x - 3 * t / 8) + (a - 3 * t / 8)) ^ 2 + 2 * (a - 3 * t / 8) ^ 2 := by
  unfold kExactKernelPoly
  ring

/-- Exact value of `kExactKernelPoly` at its unconstrained minimizer `(3t/8, 3t/8)`. -/
theorem kExactKernelPoly_vertex (t : ℝ) :
    kExactKernelPoly (3 * t / 8) (3 * t / 8) t = -(27 / 32 : ℝ) * t ^ 2 - 3 := by
  unfold kExactKernelPoly
  ring

/-- Global unconstrained lower bound `F(3t/8, 3t/8, t) ≤ F(x, a, t)` via `C65`. -/
theorem kExactKernelPoly_ge_vertex (x a t : ℝ) :
    kExactKernelPoly (3 * t / 8) (3 * t / 8) t ≤ kExactKernelPoly x a t := by
  have hsos := certAtlasA8FSos x a t
  have hnn : 0 ≤ ((x - 3 * t / 8) + (a - 3 * t / 8)) ^ 2 + 2 * (a - 3 * t / 8) ^ 2 := by
    positivity
  linarith

/-- Completion of the square in `a` first (`a_*(x) = t/2 - x/3`). -/
theorem kExactKernelPoly_eq_a_completed (x a t : ℝ) :
    kExactKernelPoly x a t =
      3 * (a - (t / 2 - x / 3)) ^ 2 +
        (2 / 3 : ℝ) * (x - 3 * t / 8) ^ 2 - (27 / 32 : ℝ) * t ^ 2 - 3 := by
  unfold kExactKernelPoly
  ring

/-- Completion of the square in `x` first (`x_*(a) = 3t/4 - a`). -/
theorem kExactKernelPoly_eq_x_completed (x a t : ℝ) :
    kExactKernelPoly x a t =
      (x - (3 * t / 4 - a)) ^ 2 +
        2 * (a - 3 * t / 8) ^ 2 - (27 / 32 : ℝ) * t ^ 2 - 3 := by
  unfold kExactKernelPoly
  ring

/-- On `x + 2 a ≥ 0`, `kExactKernelPoly x a t` is nonincreasing in `t`. -/
theorem kExactKernelPoly_antitone_t {x a t₁ t₂ : ℝ}
    (hxa : 0 ≤ x + 2 * a) (ht : t₁ ≤ t₂) :
    kExactKernelPoly x a t₂ ≤ kExactKernelPoly x a t₁ := by
  unfold kExactKernelPoly
  nlinarith

/-- A convex 1D quadratic `c * x^2 + b * x + d` (`c ≥ 0`) on `[lo, hi]` is bounded
above by the maximum of its two endpoint values. -/
theorem convex_quadratic_le_max_endpoints {c b d lo hi x : ℝ}
    (hc : 0 ≤ c) (hx : x ∈ Set.Icc lo hi) :
    c * x ^ 2 + b * x + d ≤
      max (c * lo ^ 2 + b * lo + d) (c * hi ^ 2 + b * hi + d) := by
  rcases hx with ⟨hlo, hhi⟩
  rcases eq_or_lt_of_le (le_trans hlo hhi) with rfl | hlt
  · have hxeq : x = lo := le_antisymm hhi hlo
    subst hxeq
    exact le_max_left _ _
  · have hident :
        (hi - lo) * (c * x ^ 2 + b * x + d) =
          (hi - x) * (c * lo ^ 2 + b * lo + d) +
            (x - lo) * (c * hi ^ 2 + b * hi + d) +
              c * (hi - lo) * (x - lo) * (x - hi) := by
      ring
    have hnonpos : c * (hi - lo) * (x - lo) * (x - hi) ≤ 0 := by
      have h1 : 0 ≤ c * (hi - lo) * (x - lo) :=
        mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have hmax1 : c * lo ^ 2 + b * lo + d ≤
        max (c * lo ^ 2 + b * lo + d) (c * hi ^ 2 + b * hi + d) := le_max_left _ _
    have hmax2 : c * hi ^ 2 + b * hi + d ≤
        max (c * lo ^ 2 + b * lo + d) (c * hi ^ 2 + b * hi + d) := le_max_right _ _
    have hcomb :
        (hi - x) * (c * lo ^ 2 + b * lo + d) +
            (x - lo) * (c * hi ^ 2 + b * hi + d) ≤
          (hi - lo) * max (c * lo ^ 2 + b * lo + d) (c * hi ^ 2 + b * hi + d) := by
      nlinarith
    nlinarith

/-- Maximum of `kExactKernelPoly (·, ·, t)` over `[xl, xu] × [al, au]` expressed via its
four corners. -/
def kExactRectMax (xl xu al au t : ℝ) : ℝ :=
  max
    (max (kExactKernelPoly xl al t) (kExactKernelPoly xl au t))
    (max (kExactKernelPoly xu al t) (kExactKernelPoly xu au t))

/-- On any closed rectangle `[xl, xu] × [al, au]`, `kExactKernelPoly x a t` is bounded
above by the maximum of its four corner values (`j:local:entry201:Kexact`). -/
theorem kExactKernelPoly_le_rectMax {xl xu al au x a t : ℝ}
    (hx : x ∈ Set.Icc xl xu) (ha : a ∈ Set.Icc al au) :
    kExactKernelPoly x a t ≤ kExactRectMax xl xu al au t := by
  have hrewrite_x : ∀ z : ℝ,
      kExactKernelPoly z a t =
        1 * z ^ 2 + (2 * a - (3 / 2 : ℝ) * t) * z +
          (3 * a ^ 2 - 3 - 3 * t * a) := by
    intro z; unfold kExactKernelPoly; ring
  have hx_bound : kExactKernelPoly x a t ≤
      max (kExactKernelPoly xl a t) (kExactKernelPoly xu a t) := by
    rw [hrewrite_x x, hrewrite_x xl, hrewrite_x xu]
    exact convex_quadratic_le_max_endpoints (by norm_num) hx
  have ha_bound : ∀ z : ℝ,
      kExactKernelPoly z a t ≤ max (kExactKernelPoly z al t) (kExactKernelPoly z au t) := by
    intro z
    have hrewrite_a : ∀ w : ℝ,
        kExactKernelPoly z w t =
          3 * w ^ 2 + (2 * z - 3 * t) * w +
            (z ^ 2 - 3 - (3 / 2 : ℝ) * t * z) := by
      intro w; unfold kExactKernelPoly; ring
    rw [hrewrite_a a, hrewrite_a al, hrewrite_a au]
    exact convex_quadratic_le_max_endpoints (by norm_num) ha
  unfold kExactRectMax
  exact le_trans hx_bound (max_le_max (ha_bound xl) (ha_bound xu))

/-- Clamping a real number `z` into a closed interval `[lo, hi]`. -/
def clipIcc (lo hi z : ℝ) : ℝ :=
  max lo (min hi z)

/-- `clipIcc lo hi z` belongs to `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clipIcc_mem_Icc {lo hi : ℝ} (hle : lo ≤ hi) (z : ℝ) :
    clipIcc lo hi z ∈ Set.Icc lo hi := by
  unfold clipIcc
  exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

/-- `clipIcc lo hi z = z` whenever `z ∈ [lo, hi]`. -/
theorem clipIcc_eq_self {lo hi z : ℝ} (hz : z ∈ Set.Icc lo hi) :
    clipIcc lo hi z = z := by
  unfold clipIcc
  rw [min_eq_right hz.2, max_eq_right hz.1]

/-- Clamping `z` to `[lo, hi]` minimizes `(x - z)^2` over `x ∈ [lo, hi]`. -/
theorem sq_sub_ge_clipIcc {lo hi x z : ℝ} (hx : x ∈ Set.Icc lo hi) :
    (clipIcc lo hi z - z) ^ 2 ≤ (x - z) ^ 2 := by
  rcases hx with ⟨hlo, hhi⟩
  unfold clipIcc
  rcases lt_trichotomy z lo with hzlo | rfl | hzlo
  · have hmin : min hi z = z := min_eq_right (le_trans hzlo.le (le_trans hlo hhi))
    rw [hmin, max_eq_left hzlo.le]
    nlinarith
  · rw [min_eq_right (le_trans hlo hhi), max_eq_right le_rfl]
    nlinarith
  · rcases le_or_gt z hi with hzhi | hzhi
    · rw [min_eq_right hzhi, max_eq_right hzlo.le]
      nlinarith
    · rw [min_eq_left hzhi.le, max_eq_right (le_trans hlo hhi)]
      nlinarith

/-- Exact minimum of `kExactKernelPoly (·, ·, t)` over `[xl, xu] × [al, au]`, evaluated
as the minimum over the five clipped stationary/edge candidates (which already include
the four corners whenever an edge minimizer clips to an endpoint). -/
def kExactRectMin (xl xu al au t : ℝ) : ℝ :=
  min (kExactKernelPoly (clipIcc xl xu (3 * t / 8)) (clipIcc al au (3 * t / 8)) t)
    (min
      (min (kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t)
           (kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t))
      (min (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t)
           (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t)))

/-- Every point `(x, a) ∈ [xl, xu] × [al, au]` satisfies
`kExactRectMin xl xu al au t ≤ kExactKernelPoly x a t` (`j:local:entry201:Kexact`). -/
theorem kExactRectMin_le_kExactKernelPoly {xl xu al au x a t : ℝ}
    (hx : x ∈ Set.Icc xl xu) (ha : a ∈ Set.Icc al au) :
    kExactRectMin xl xu al au t ≤ kExactKernelPoly x a t := by
  rcases hx with ⟨hxl, hxu⟩
  rcases ha with ⟨hal, hau⟩
  have hc1 : kExactRectMin xl xu al au t ≤
      kExactKernelPoly (clipIcc xl xu (3 * t / 8)) (clipIcc al au (3 * t / 8)) t :=
    min_le_left _ _
  have hc2 : kExactRectMin xl xu al au t ≤
      kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hc3 : kExactRectMin xl xu al au t ≤
      kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hc4 : kExactRectMin xl xu al au t ≤
      kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc5 : kExactRectMin xl xu al au t ≤
      kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hedge_al : ∀ y ∈ Set.Icc xl xu,
      kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t ≤ kExactKernelPoly y al t := by
    intro y hy
    rw [kExactKernelPoly_eq_x_completed _ al t, kExactKernelPoly_eq_x_completed y al t]
    have hsq := sq_sub_ge_clipIcc (z := 3 * t / 4 - al) hy
    linarith
  have hedge_au : ∀ y ∈ Set.Icc xl xu,
      kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t ≤ kExactKernelPoly y au t := by
    intro y hy
    rw [kExactKernelPoly_eq_x_completed _ au t, kExactKernelPoly_eq_x_completed y au t]
    have hsq := sq_sub_ge_clipIcc (z := 3 * t / 4 - au) hy
    linarith
  rcases le_or_gt (t / 2 - x / 3) al with ha_lo | ha_lo
  · have hstep1 : kExactKernelPoly x al t ≤ kExactKernelPoly x a t := by
      rw [kExactKernelPoly_eq_a_completed x al t, kExactKernelPoly_eq_a_completed x a t]
      nlinarith
    exact le_trans hc4 (le_trans (hedge_al x ⟨hxl, hxu⟩) hstep1)
  · rcases le_or_gt au (t / 2 - x / 3) with ha_hi | ha_hi
    · have hstep1 : kExactKernelPoly x au t ≤ kExactKernelPoly x a t := by
        rw [kExactKernelPoly_eq_a_completed x au t, kExactKernelPoly_eq_a_completed x a t]
        nlinarith
      exact le_trans hc5 (le_trans (hedge_au x ⟨hxl, hxu⟩) hstep1)
    · have hbase :
          (2 / 3 : ℝ) * (x - 3 * t / 8) ^ 2 - (27 / 32 : ℝ) * t ^ 2 - 3 ≤
            kExactKernelPoly x a t := by
        rw [kExactKernelPoly_eq_a_completed x a t]
        have hsq : 0 ≤ 3 * (a - (t / 2 - x / 3)) ^ 2 := by positivity
        linarith
      rcases lt_or_ge (3 * t / 8) xl with htxl | htxl
      · rcases le_or_gt (t / 2 - xl / 3) au with hxl_au | hxl_au
        · have hclip : clipIcc al au (t / 2 - xl / 3) = t / 2 - xl / 3 :=
            clipIcc_eq_self ⟨by linarith, hxl_au⟩
          have hval : kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t =
              (2 / 3 : ℝ) * (xl - 3 * t / 8) ^ 2 - (27 / 32 : ℝ) * t ^ 2 - 3 := by
            rw [hclip, kExactKernelPoly_eq_a_completed xl (t / 2 - xl / 3) t]
            ring
          exact le_trans hc2 (by rw [hval]; nlinarith)
        · have hxtop_mem : (3 * t / 2 - 3 * au) ∈ Set.Icc xl xu := ⟨by linarith, by linarith⟩
          have hval : kExactKernelPoly (3 * t / 2 - 3 * au) au t =
              (2 / 3 : ℝ) * ((3 * t / 2 - 3 * au) - 3 * t / 8) ^ 2 -
                (27 / 32 : ℝ) * t ^ 2 - 3 := by
            rw [kExactKernelPoly_eq_a_completed (3 * t / 2 - 3 * au) au t]
            ring
          have hle_top : kExactKernelPoly (3 * t / 2 - 3 * au) au t ≤ kExactKernelPoly x a t := by
            rw [hval]
            nlinarith
          exact le_trans hc5 (le_trans (hedge_au _ hxtop_mem) hle_top)
      · rcases lt_or_ge xu (3 * t / 8) with htxu | htxu
        · rcases le_or_gt al (t / 2 - xu / 3) with hxu_al | hxu_al
          · have hclip : clipIcc al au (t / 2 - xu / 3) = t / 2 - xu / 3 :=
              clipIcc_eq_self ⟨hxu_al, by linarith⟩
            have hval : kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t =
                (2 / 3 : ℝ) * (xu - 3 * t / 8) ^ 2 - (27 / 32 : ℝ) * t ^ 2 - 3 := by
              rw [hclip, kExactKernelPoly_eq_a_completed xu (t / 2 - xu / 3) t]
              ring
            exact le_trans hc3 (by rw [hval]; nlinarith)
          · have hxbot_mem : (3 * t / 2 - 3 * al) ∈ Set.Icc xl xu := ⟨by linarith, by linarith⟩
            have hval : kExactKernelPoly (3 * t / 2 - 3 * al) al t =
                (2 / 3 : ℝ) * ((3 * t / 2 - 3 * al) - 3 * t / 8) ^ 2 -
                  (27 / 32 : ℝ) * t ^ 2 - 3 := by
              rw [kExactKernelPoly_eq_a_completed (3 * t / 2 - 3 * al) al t]
              ring
            have hle_bot : kExactKernelPoly (3 * t / 2 - 3 * al) al t ≤ kExactKernelPoly x a t := by
              rw [hval]
              nlinarith
            exact le_trans hc4 (le_trans (hedge_al _ hxbot_mem) hle_bot)
        · rcases lt_or_ge (3 * t / 8) al with htal | htal
          · have hxbot_mem : (3 * t / 2 - 3 * al) ∈ Set.Icc xl xu := ⟨by linarith, by linarith⟩
            have hval : kExactKernelPoly (3 * t / 2 - 3 * al) al t =
                (2 / 3 : ℝ) * ((3 * t / 2 - 3 * al) - 3 * t / 8) ^ 2 -
                  (27 / 32 : ℝ) * t ^ 2 - 3 := by
              rw [kExactKernelPoly_eq_a_completed (3 * t / 2 - 3 * al) al t]
              ring
            have hle_bot : kExactKernelPoly (3 * t / 2 - 3 * al) al t ≤ kExactKernelPoly x a t := by
              rw [hval]
              nlinarith
            exact le_trans hc4 (le_trans (hedge_al _ hxbot_mem) hle_bot)
          · rcases lt_or_ge au (3 * t / 8) with htau | htau
            · have hxtop_mem : (3 * t / 2 - 3 * au) ∈ Set.Icc xl xu := ⟨by linarith, by linarith⟩
              have hval : kExactKernelPoly (3 * t / 2 - 3 * au) au t =
                  (2 / 3 : ℝ) * ((3 * t / 2 - 3 * au) - 3 * t / 8) ^ 2 -
                    (27 / 32 : ℝ) * t ^ 2 - 3 := by
                rw [kExactKernelPoly_eq_a_completed (3 * t / 2 - 3 * au) au t]
                ring
              have hle_top :
                  kExactKernelPoly (3 * t / 2 - 3 * au) au t ≤ kExactKernelPoly x a t := by
                rw [hval]
                nlinarith
              exact le_trans hc5 (le_trans (hedge_au _ hxtop_mem) hle_top)
            · have hclipx : clipIcc xl xu (3 * t / 8) = 3 * t / 8 :=
                clipIcc_eq_self ⟨htxl, htxu⟩
              have hclipa : clipIcc al au (3 * t / 8) = 3 * t / 8 :=
                clipIcc_eq_self ⟨htal, htau⟩
              refine le_trans hc1 ?_
              rw [hclipx, hclipa]
              exact kExactKernelPoly_ge_vertex x a t

/-- `kExactRectMin xl xu al au t` is attained at an actual point of `[xl, xu] × [al, au]`. -/
theorem exists_mem_Icc_kExactKernelPoly_eq_rectMin {xl xu al au : ℝ}
    (hx : xl ≤ xu) (ha : al ≤ au) (t : ℝ) :
    ∃ x₀ ∈ Set.Icc xl xu, ∃ a₀ ∈ Set.Icc al au,
      kExactKernelPoly x₀ a₀ t = kExactRectMin xl xu al au t := by
  unfold kExactRectMin
  rcases min_choice
    (kExactKernelPoly (clipIcc xl xu (3 * t / 8)) (clipIcc al au (3 * t / 8)) t)
    (min
      (min (kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t)
           (kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t))
      (min (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t)
           (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t))) with h1 | h1
  · exact ⟨_, clipIcc_mem_Icc hx _, _, clipIcc_mem_Icc ha _, h1.symm⟩
  · rw [h1]
    rcases min_choice
      (min (kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t)
           (kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t))
      (min (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t)
           (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t)) with h2 | h2
    · rw [h2]
      rcases min_choice
        (kExactKernelPoly xl (clipIcc al au (t / 2 - xl / 3)) t)
        (kExactKernelPoly xu (clipIcc al au (t / 2 - xu / 3)) t) with h3 | h3
      · exact ⟨xl, ⟨le_rfl, hx⟩, _, clipIcc_mem_Icc ha _, h3.symm⟩
      · exact ⟨xu, ⟨hx, le_rfl⟩, _, clipIcc_mem_Icc ha _, h3.symm⟩
    · rw [h2]
      rcases min_choice
        (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - al)) al t)
        (kExactKernelPoly (clipIcc xl xu (3 * t / 4 - au)) au t) with h3 | h3
      · exact ⟨_, clipIcc_mem_Icc hx _, al, ⟨le_rfl, ha⟩, h3.symm⟩
      · exact ⟨_, clipIcc_mem_Icc hx _, au, ⟨ha, le_rfl⟩, h3.symm⟩

/-! ## `C67` and `C68`: Sign-mass derivative identity and constant enclosure (`j:local:sign-mass`) -/

/-- Exact sign-mass constant `8 * (7 * √7 - 17) / 27` in Lemma `j:local:sign-mass`(i). -/
def signMassConst : ℝ :=
  8 * (7 * Real.sqrt 7 - 17) / 27

/-- Rational profile `(a^2 + (1 - a)^2)^2 / a` minimized on `(0, 1)` in Lemma `j:local:sign-mass`(i). -/
def signMassProfile (a : ℝ) : ℝ :=
  (a ^ 2 + (1 - a) ^ 2) ^ 2 / a

/-- `CERT-ATLAS-A14-SIGN-MASS-DERIV` (`C67`, anchor `j:local:sign-mass`):
numerator factorization of `d/da [(a^2 + (1 - a)^2)^2 / a]`. -/
theorem certAtlasA14SignMassDeriv (a : ℝ) :
    a * (2 * (a ^ 2 + (1 - a) ^ 2) * (2 * a - 2 * (1 - a))) -
        (a ^ 2 + (1 - a) ^ 2) ^ 2 =
      (2 * a ^ 2 - 2 * a + 1) * (6 * a ^ 2 - 2 * a - 1) := by
  ring

/-- Exact Fréchet/scalar derivative of `signMassProfile` for `a ≠ 0` via `C67`. -/
theorem hasDerivAt_signMassProfile {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt signMassProfile
      (((2 * a ^ 2 - 2 * a + 1) * (6 * a ^ 2 - 2 * a - 1)) / a ^ 2) a := by
  unfold signMassProfile
  have hx1 : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id' a
  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    have h : (fun x : ℝ => x ^ 2) = (fun x : ℝ => x) * (fun x : ℝ => x) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hx1.mul hx1).congr_deriv (by ring)
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub hx1).congr_deriv (by ring)
  have h1mx2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-(2 * (1 - a))) a := by
    have h : (fun x : ℝ => (1 - x) ^ 2) = (fun x : ℝ => 1 - x) * (fun x : ℝ => 1 - x) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hsub.mul hsub).congr_deriv (by ring)
  have hsum : HasDerivAt (fun x : ℝ => x ^ 2 + (1 - x) ^ 2) (2 * a - 2 * (1 - a)) a :=
    (hx2.add h1mx2).congr_deriv (by ring)
  have hnum : HasDerivAt (fun x : ℝ => (x ^ 2 + (1 - x) ^ 2) ^ 2)
      (2 * (a ^ 2 + (1 - a) ^ 2) * (2 * a - 2 * (1 - a))) a := by
    have h : (fun x : ℝ => (x ^ 2 + (1 - x) ^ 2) ^ 2) =
        (fun x : ℝ => x ^ 2 + (1 - x) ^ 2) * (fun x : ℝ => x ^ 2 + (1 - x) ^ 2) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hsum.mul hsum).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x : ℝ => (x ^ 2 + (1 - x) ^ 2) ^ 2 / x)
      ((2 * (a ^ 2 + (1 - a) ^ 2) * (2 * a - 2 * (1 - a)) * a -
        (a ^ 2 + (1 - a) ^ 2) ^ 2 * 1) / a ^ 2) a :=
    hnum.div hx1 ha
  refine hquot.congr_deriv ?_
  have hid := certAtlasA14SignMassDeriv a
  have hnum_eq :
      2 * (a ^ 2 + (1 - a) ^ 2) * (2 * a - 2 * (1 - a)) * a -
          (a ^ 2 + (1 - a) ^ 2) ^ 2 * 1 =
        (2 * a ^ 2 - 2 * a + 1) * (6 * a ^ 2 - 2 * a - 1) := by
    linarith
  rw [hnum_eq]

/-- Six-decimal strict rational bounds on `√7` used to certify `C68`. -/
theorem sqrt7_bounds :
    (2645751 / 1000000 : ℝ) < Real.sqrt 7 ∧
      Real.sqrt 7 < (2645752 / 1000000 : ℝ) := by
  have hsq : Real.sqrt 7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
  constructor
  · have hlt : ((2645751 / 1000000 : ℝ)) ^ 2 < 7 := by norm_num
    nlinarith
  · have hgt : (7 : ℝ) < ((2645752 / 1000000 : ℝ)) ^ 2 := by norm_num
    nlinarith

/-- `CERT-CONST-SIGN-MASS` (`C68`, lower bound, anchor `j:local:sign-mass`):
`11261 / 25000 < 8 * (7 * √7 - 17) / 27`. -/
theorem certConstSignMass_lower :
    (11261 / 25000 : ℝ) < signMassConst := by
  unfold signMassConst
  linarith [sqrt7_bounds.1]

/-- `CERT-CONST-SIGN-MASS` (`C68`, upper bound, anchor `j:local:sign-mass`):
`8 * (7 * √7 - 17) / 27 < 1 / 2`. -/
theorem certConstSignMass_upper :
    signMassConst < (1 / 2 : ℝ) := by
  unfold signMassConst
  linarith [sqrt7_bounds.2]

/-- `CERT-CONST-SIGN-MASS` (`C68`, anchor `j:local:sign-mass`):
two-sided strict rational enclosure of `signMassConst`. -/
theorem certConstSignMass :
    (11261 / 25000 : ℝ) < signMassConst ∧ signMassConst < (1 / 2 : ℝ) :=
  ⟨certConstSignMass_lower, certConstSignMass_upper⟩

/-! ## `C69`–`C71`: Inward-budget derivative and floor identities (`j:local:sign-mass`(ii)) -/

/-- `CERT-ATLAS-A15-INWARD-DERIV` (`C69`, anchor `j:local:ext:inward-I`):
exact numerator polynomial identity for `(v + s)^{5/2} ∂_s I(p, s, d)` with
`q = 1 - p` and `v = p * (1 - p)`. -/
theorem certAtlasA15InwardDeriv (p s d : ℝ) :
    let q := 1 - p
    let v := p * (1 - p)
    (v + s) * (q * d * (3 * p - d) + 2 * s) -
        (3 / 2 : ℝ) * (q * d * v * (1 - 2 * v) + q * d * (3 * p - d) * s + s ^ 2) =
      q * d * v * (6 * p - 3 * p ^ 2 - d - 3 / 2) +
        q * (2 * p - (1 / 2 : ℝ) * (3 * p - d) * d) * s +
          (1 / 2 : ℝ) * s ^ 2 := by
  dsimp only
  ring

/-- `CERT-ATLAS-A15-B-FLOOR` (`C70`, anchor `j:local:ext:inward-deficit`):
exact identity proving `2 * l / d - (3/2) * u ≥ 5 / 4` when `0 < d ≤ l` and `u ≤ 1 / 2`. -/
theorem certAtlasA15BFloor (l u d : ℝ) :
    2 * l - ((3 / 2 : ℝ) * u * d + (5 / 4 : ℝ) * d) =
      2 * (l - d) + (3 / 4 : ℝ) * d * (1 - 2 * u) := by
  ring

/-- `CERT-ATLAS-A15-G-FLOOR` (`C71`, anchor `j:local:ext:inward-quadratic`):
exact identity proving `1 / ((1 - l) d) - 3 (1 - 2 l (1 - l)) / (8 l (1 - l)) ≥ 5 / (8 l (1 - l)) + 3 / 4`
when `0 < d ≤ l < 1`. -/
theorem certAtlasA15GFloor (l d : ℝ) :
    (8 * l - 3 * d * (1 - 2 * l * (1 - l))) -
        (5 * d + 6 * l * (1 - l) * d) =
      8 * (l - d) := by
  ring

end BerryEsseen
