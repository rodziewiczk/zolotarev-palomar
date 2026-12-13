# Zolotarev’s conjecture on the sharp i.i.d. Berry–Esseen constant

**Bartosz Kołodziejek and Kacper Rodziewicz** · Lean 4.35.0 · Apache-2.0

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Comparison](comparator.json) · [Provenance](formalization.yaml)

Let $X_1,\ldots,X_n$ be independent copies of a real random variable of mean zero,
variance one and finite third absolute moment $\rho$. Write $P$ for their common
law, $\Phi$ for the standard normal CDF and

$$
\Delta_n(P)=\sup_{x\in\mathbb R}
\left|\Pr\left(\frac{X_1+\cdots+X_n}{\sqrt n}\le x\right)-\Phi(x)\right|,
\qquad C_n=\sup_P\frac{\sqrt n\,\Delta_n(P)}{\rho}.
$$

Restricting the last supremum to standardized Bernoulli laws with parameter
$0<p<1$ gives $C_Q(n)$. These are exactly the centered two-point laws of unit
variance. The theorem is

$$
C_n=C_Q(n)<C_E=\frac{3+\sqrt{10}}{6\sqrt{2\pi}}
\quad(n\ge1),\qquad
\sup_{n\ge1}C_n=\lim_{n\to\infty} C_n=C_E.
$$

In particular $\Delta_n(P)<C_E\rho/\sqrt n$ for every admissible law and
every positive sample size. No smaller universal constant works. The
fixed-size equality concerns suprema. It does not assert that every
maximizer has two atoms. The theorem concerns identically distributed
summands and makes no stability claim.

## Read the formal claim

[Challenge.lean](Challenge.lean) defines the product probability space, the
pushforward to the normalized sum, the closed CDF, the score and the two
suprema using Mathlib alone. The sole intentional `sorry` marks the target
of the comparison. [Solution.lean](Solution.lean) imports the proof and
assembles the same declaration independently. The modules must be built
separately because they share declaration names.

| Part of `SharpIID.zolotarev` | Proof |
|---|---|
| Strict inequality for each law | [berry_esseen_strict](Proof/SharpZolotarev.lean) |
| Reduction to Bernoulli laws | [two_point_optimal](Proof/AllEquality.lean) |
| Strict inequality for each fixed-size supremum | [schulz](Proof/SchulzStrict.lean) and [optimalConstant_strict](Proof/SharpZolotarev.lean) |
| Least upper bound and convergence | [optimality and limit_optimal](Proof/SharpZolotarev.lean) |

## Proof map

1. [FirstEighteen](Proof/FirstEighteen.lean) combines the finite cases.
   The first two indices have dedicated arguments. The next cases use
   estimates for sums of independent observations and exact numerical bounds.
2. [TileAll](Proof/TileAll.lean) combines the certified parameter regions
   for all $n\ge19$. [AllEquality](Proof/AllEquality.lean) joins the two
   ranges. The comparison localizes a potential violation and bounds the
   error from replacing the original law by a two-point law.
3. [SchulzStrict](Proof/SchulzStrict.lean) bounds the two-point supremum
   independently. [UniformLower](Proof/UniformLower.lean) supplies a lower
   bound tending to Esseen’s constant. Squeezing proves convergence and
   hence sharpness.

All required certificate data and their proofs are Lean sources. Lake needs
only Mathlib and its pinned dependencies. No sibling repository, external
numerical computation or custom axiom is required.

## Reproduce on Linux

Use Git, Elan, GNU time and bubblewrap with user namespaces available. From
the root of a fresh checkout, use the toolchain selected by `lean-toolchain`.
The following commands fetch only the Mathlib imports used by the project.

```bash
export LEAN_NUM_THREADS=8
lake exe cache get $(grep -rh '^public import Mathlib\.' Proof BerryEsseen Challenge.lean | awk '{print $3}' | sort -u)
bash scripts/check.sh
```

To repeat the project build while retaining Mathlib, use
`bash scripts/check.sh --clean`. This script times the build and then
runs `lake comparator --config comparator.json`. Its target is one
conjunction. The allowed axioms are `propext`, `Quot.sound` and
`Classical.choice`. The two phases may share Lake outputs. The registry
additionally isolates the statement, exports both modules and replays
the proof in independent kernels. A local check alone does not register a result.

See the [local benchmark](checks/local-benchmark.md) for timings and independent kernel results.

## Sources and scope

- [Rodziewicz and Kołodziejek, *The sharp iid Berry–Esseen inequality*](https://hexagonmath.org/2610.00590v2)
  gives the universal constant. The present proof uses a different reduction
  and also compares the two suprema at every positive sample size.
- [Schulz, doctoral thesis, Theorem 1](https://d-nb.info/1197702695/34)
  treats the binomial case. The required estimate is proved internally.
- The [earlier formalization](https://github.com/rodziewiczk/berry-esseen-iid-proof/tree/09da549eb3386047730dcc67c91f57e69582bdde/lean)
  supplies the 29 files under [BerryEsseen](BerryEsseen) and the analytic
  material in the four `Proof/Extracted*` modules. The latter combine selected
  proofs on Fourier inversion, a half-line majorant and Prawitz smoothing.
  Their imports and section boundaries were adapted. A local bound on π was
  renamed to give it a distinct declaration name.
- The two-point comparison was ported from the authors’ development at
  revision `3cd74383e97956bbbeed54e1fc70fbabba4f7bbc`. Codex contributed
  substantially to proof development, certificate generation and packaging.
  [formalization.yaml](formalization.yaml) records the scope and review status.

Maintainer: Kacper Rodziewicz. The code is distributed under the
[Apache License, Version 2.0](LICENSE).
