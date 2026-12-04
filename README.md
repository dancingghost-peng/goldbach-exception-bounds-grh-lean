# Explicit Dyadic and Cumulative Bounds for Goldbach Exceptions under GRH

*Lean Formalization*

**Date: 2026-12-03**  
**Status: Research code; manuscript awaiting independent expert review.**

This repository contains the Lean formalization accompanying a manuscript on explicit dyadic and cumulative bounds for Goldbach exceptions under the generalized Riemann hypothesis (GRH). It provides the proof sources, pinned dependencies, build scripts, and records of the completed local checks. The manuscript will be shared separately.

The formalized statements and their proofs have passed the checks described below. Independent expert review of the correspondence with the manuscript, the hypotheses, the literature, and the mathematical contribution remains pending.

## Main result and assumptions

Let $E_0(X)$ count the even integers in the real interval $(X,2X]$ that have no representation as a sum of two primes. Repeated prime summands are allowed. Assuming GRH, for every real $X\ge 2\cdot10^{18}$,

$$
E_0(X)\le
\left\lfloor C_{100}\sqrt X(\log X)^3\right\rfloor,
\qquad
C_{100}=\frac{841387550000000000}{183437884010817}
=4586.770909058157\ldots.
$$

All logarithms are natural. GRH here concerns all nontrivial zeros of primitive Dirichlet $L$-functions, including the Riemann zeta function at conductor $1$.

For the cumulative count $E_+(Y)$ of exceptional even integers between $4$ and $Y$, the argument gives, for real $Y\ge4\cdot10^{18}$,

$$
E_+(Y)\le(1+\sqrt2)C_{100}\sqrt Y(\log Y)^3,
$$

using GRH and the published finite Goldbach verification through $4\cdot10^{18}$. In Lean, cumulative, overlap, and sharp finite-sum results retain the additional premise `FiniteGoldbachVerification (4 * 10^18)`. This repository does not rerun or formally prove that large computation. Its source is the [published computation of Oliveira e Silva, Herzog and Pardi](https://doi.org/10.1090/S0025-5718-2013-02787-1).

The fixed-scale versions need GRH only for primitive conductors up to $\lfloor\sqrt{2X}\rfloor$ for a dyadic window, or $\lfloor\sqrt Y\rfloor$ for a cumulative endpoint. Both restrictions retain **all zero heights**.

The order $\sqrt X(\log X)^3$ is classical. The manuscript develops explicit constants and thresholds; numerical priority and optimality are not claimed.

## How the argument works

### 1. Smooth the prime sum

Use the compactly supported weight defined by:

| Range of $u$ | Value of $w(u)$ |
| --- | --- |
| $0\le u\le 1/4$ | $4u$ |
| $1/4<u\le 2$ | $1$ |
| $2<u\le 3$ | $3-u$ |
| Otherwise | $0$ |

and study the von Mangoldt exponential sum and its continuous counterpart:

$$
S(\alpha)=\sum_{n\ge1}\Lambda(n)w(n/X)e(n\alpha),
\qquad
I(\beta)=\int_{\mathbb R}w(v/X)e(\beta v)\,dv,
\quad e(t)=\exp(2\pi i t).
$$

### 2. Derive an explicit rational-arc estimate from GRH

The proof uses completed primitive Dirichlet $L$-functions, Hadamard factorization, zero-kernel bounds, Mellin inversion, and contour shifting. Weighted Plancherel estimates control the zero sums. Expansion into multiplicative characters includes explicit costs for character induction and nonunit terms.

For $X\ge10^{18}$, $Q=\lfloor\sqrt X\rfloor$, reduced $a/h$ with $1\le h\le Q$, and $|\beta|\le1/(hQ)$, this gives

$$
\left|S(a/h+\beta)-\frac{\mu(h)}{\varphi(h)}I(\beta)\right|
\le37\sqrt{hX(1+X|\beta|)}\log X.
$$

### 3. Build disjoint major arcs and cover the remaining frequencies

For $X\ge2\cdot10^{18}$, take denominators $h\le H=\lfloor X^{1/3}\rfloor$ and major-arc half-width $1/(100hQ)$. On each major arc set $P=\mu(h)I/\varphi(h)$, and set $P=0$ on the minor arcs.

A diamond-lattice argument supplies reduced approximants satisfying $h(1+X|\beta|)\le\sqrt{2X}$ for every frequency. A separately proved estimate covers these approximants, including denominators exceeding $Q$. The resulting bounds are

$$
\sup_{\mathfrak M}|S-P|^2\le15X^{3/2}(\log X)^2,
\qquad
\sup_{\mathfrak m}|S|^2\le1945X^{3/2}(\log X)^2.
$$

### 4. Bound the total Fourier residual energy

Apply the explicit formula directly to the squared weight $w^2$. Together with Plancherel and the major-arc model, this gives

$$
\int_0^1|S|^2\le\frac{89}{40}X\log X,
\qquad
\int_0^1|P|^2\le\frac{211}{100}X\log X.
$$

For the real Fourier residual

```math
R(N)=\Re\left(
\int_0^1
\left(S(\alpha)^2-P(\alpha)^2\right)
e(-N\alpha)\,d\alpha
\right).
```

Parseval, the arc bounds, and completing the square yield

$$
\sum_{N\in\mathbb Z}|R(N)|^2
\le\frac{16827751}{3860}X^{5/2}(\log X)^3.
$$

### 5. Force a large residual at each Goldbach exception

The truncated singular series is bounded below by $13/10$, and the continuous convolution is at least $3X/4$ on the target window. Two integrations by parts control the arc tails. A quantitative prime-power estimate controls contributions that do not come from two prime summands. The combined loss is less than $87X/10^6$.

Every exceptional even $N\in(X,2X]$ therefore satisfies

$$
-R(N)\ge\frac{974913}{10^6}X.
$$

### 6. Count exceptions and sum dyadic windows

Compare the squared amplitude at every exception with the total residual energy. The resulting coefficient is

$$
\frac{16827751}{3860}
\left(\frac{10^6}{974913}\right)^2=C_{100}.
$$

Integrality gives the dyadic floor bound. Summing disjoint dyadic windows and using the published finite verification for the lower remainder gives the cumulative bound. The code also retains a sharper finite sum with a separate floor/min bound in each window.

## What has been checked in Lean

The recorded local verification used **Lean 4.35.0** and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

- All **225 local modules** were rebuilt from source: 163 project modules and 62 vendored modules.
- **1,820 public theorem declarations** were checked, with their complete types and axiom dependencies exported.
- **11 final interfaces** were checked against manually reviewed complete type specifications.
- The theorem dependencies use only `propext`, `Classical.choice`, and `Quot.sound` as foundational axioms. Project sources contain no `sorry`, `admit`, or new axiom declarations.
- GRH and the finite-verification input described above remain explicit mathematical premises. The actual analytic estimates are constructed by `circleMethod_proved`.

Numerical floor certificates evaluate the upper-bound expression; they do not assert that the actual exceptional count equals that expression. The arc-width ledger compares specified rational budgets for 91 candidates; the analytic model fixes width $100$.

These records describe the completed local delivery run. No GitHub Actions rerun is claimed. Historical paths in the records identify that local run.

## Entry points for review

| File | Purpose |
| --- | --- |
| [PaperAFinal.lean](lean/PaperAFinal.lean) | Final proof entry point |
| [PaperAFullDyadic.lean](lean/PaperAFullDyadic.lean) | Actual dyadic and cumulative bounds under GRH |
| [PaperAProvedCircleMethod.lean](lean/PaperAProvedCircleMethod.lean) | Construction of the analytic input for the original reduction |
| [PaperAFullLocal.lean](lean/PaperAFullLocal.lean) | Conductor-local results |
| [ENTRYPOINTS.md](lean/audit/ENTRYPOINTS.md) | Complete final theorem types and premises |
| [reviewed-entrypoints.lean.in](lean/scripts/reviewed-entrypoints.lean.in) | Manually reviewed final interface specifications |
| [build-report.json](lean/audit/build-report.json) | Source-build commands and artifact hashes |
| [declarations.json](lean/audit/declarations.json) | Complete public-theorem audit |

## Reproduce the checks

Install Git, Python 3.11 or later, and elan. Install or allow elan to obtain the toolchain specified by `lean/lean-toolchain`. From the repository root, run:

```text
cd lean
python scripts/build.py --jobs 2
python scripts/audit.py
```

The dependency revisions are pinned in `lake-manifest.json`. The first build needs network access to obtain the locked dependencies and Mathlib caches. Build caches, compiler binaries, and compiled proof artifacts are excluded from this repository.

The audit requires a completed build of the current checkout. It checks source, configuration, command, log, and compiled-artifact hashes. The manually reviewed interface specifications are not regenerated from the declarations being audited. `.gitattributes` preserves the verified source bytes and line endings. See the [Lean build documentation](lean/README.md) for details.

## Provenance and license scope

Upstream sources, exact revisions, and applicable licenses are documented in [THIRD_PARTY.md](lean/THIRD_PARTY.md), [NOTICE](lean/NOTICE), [LICENSE](lean/LICENSE), and [UPSTREAM.md](lean/PrimeNumberTheoremAnd/UPSTREAM.md). Historical checker claims in the upstream README concern the upstream project.

The upstream licenses are retained for the material to which they apply. A separate public license for the manuscript and newly written additions has not yet been selected.

GPT and Claude assisted mathematical exploration and drafting. The formal sources and audit records specify the checked argument and its exact assumptions.
