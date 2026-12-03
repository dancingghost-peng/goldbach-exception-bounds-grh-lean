# Declaration audit

Audited 1820 public theorems, discovered from Lean's environment.

This audit requires the complete matching source build and checks every recorded compiled artifact. Kernel axioms and explicit hypotheses were checked separately. Eleven manually reviewed complete type ascriptions were checked by Lean; these are not generated from the audited declarations. Mathematical assumptions remain explicit.

## `GoldbachAudit.PaperA.uniformRationalArcUnderGRH`

Actual rational arcs, X >= 10^18, strict constant 37, global GRH and displayed geometric conditions only.

```lean
∀ {X : ℝ},
  10 ^ 18 ≤ X →
    GoldbachAudit.PaperA.PrimitiveDirichletGRH →
      ∀ {h : ℕ},
        0 < h →
          h ≤ ⌊√X⌋₊ →
            ∀ (A : ℤ),
              A.natAbs.Coprime h →
                ∀ {beta : ℝ},
                  |beta| ≤ 1 / (↑h * ↑⌊√X⌋₊) →
                    ‖GoldbachAudit.PaperA.mangoldtSum X ↑(↑A / ↑h + beta) -
                          GoldbachAudit.PaperA.paperArcCoefficient h *
                            GoldbachAudit.PaperA.paperContinuousTerm X beta‖ <
                      37 * √(↑h * X * (1 + X * |beta|)) * Real.log X
```

## `GoldbachAudit.PaperA.uniformRationalArcUnderLocalGRH`

Actual rational arcs, X >= 10^18, constant 37, GRH only for primitive conductors up to floor(sqrt X), at all heights.

```lean
∀ {X : ℝ},
  10 ^ 18 ≤ X →
    GoldbachAudit.PaperA.PrimitiveDirichletGRHUpTo ↑⌊√X⌋₊ →
      ∀ {h : ℕ},
        0 < h →
          h ≤ ⌊√X⌋₊ →
            ∀ (A : ℤ),
              A.natAbs.Coprime h →
                ∀ {beta : ℝ},
                  |beta| ≤ 1 / (↑h * ↑⌊√X⌋₊) →
                    ‖GoldbachAudit.PaperA.mangoldtSum X ↑(↑A / ↑h + beta) -
                          GoldbachAudit.PaperA.paperArcCoefficient h *
                            GoldbachAudit.PaperA.paperContinuousTerm X beta‖ ≤
                      37 * √(↑h * X * (1 + X * |beta|)) * Real.log X
```

## `GoldbachAudit.PaperA.dyadicCountUnderGRH_proved`

Threshold and GRH only; no circleMethod or analytic estimate argument.

```lean
∀ {X : ℝ},
  2 * 10 ^ 18 ≤ X →
    GoldbachAudit.PaperA.PrimitiveDirichletGRH →
      ↑(GoldbachAudit.PaperA.dyadicExceptions X).card ≤ ⌊841387550000000000 / 183437884010817 * (√X * Real.log X ^ 3)⌋
```

## `GoldbachAudit.PaperA.circleMethod_proved`

Constructs the actual residual bounds from GRH and the threshold.

```lean
GoldbachAudit.PaperA.PrimitiveDirichletGRH →
  ∀ (X : ℝ),
    2 * 10 ^ 18 ≤ X →
      GoldbachAudit.PaperA.DyadicFourierBounds X
        (GoldbachAudit.PaperA.paperResidual X (GoldbachAudit.PaperA.paperMajorModel X))
```

## `GoldbachAudit.PaperA.dyadicCountUnderLocalGRH`

Threshold and conductor-local GRH at all heights.

```lean
∀ {X : ℝ},
  2 * 10 ^ 18 ≤ X →
    GoldbachAudit.PaperA.PrimitiveDirichletGRHUpTo ↑⌊√(2 * X)⌋₊ →
      ↑(GoldbachAudit.PaperA.dyadicExceptions X).card ≤ ⌊841387550000000000 / 183437884010817 * (√X * Real.log X ^ 3)⌋
```

## `GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved`

Published finite Goldbach verification is an explicit premise, and is not a Lean-proved computation in this package.

```lean
GoldbachAudit.PaperA.PrimitiveDirichletGRH →
  GoldbachAudit.PaperA.FiniteGoldbachVerification (4 * 10 ^ 18) →
    ∀ {Y : ℝ},
      1 ≤ Y →
        ↑(GoldbachAudit.PaperA.cumulativeExceptions Y).card ≤
          ⌊(1 + √2) * (841387550000000000 / 183437884010817) * (√Y * Real.log Y ^ 3)⌋
```

## `GoldbachAudit.PaperA.cumulativeSharpUnderGRH`

GRH, endpoint range and the explicit finite-verification premise.

```lean
∀ {Y : ℝ},
  4 * 10 ^ 18 ≤ Y →
    GoldbachAudit.PaperA.PrimitiveDirichletGRH →
      GoldbachAudit.PaperA.FiniteGoldbachVerification (4 * 10 ^ 18) →
        ∃ J,
          2 * 10 ^ 18 ≤ GoldbachAudit.PaperA.paperDyadicScale Y J ∧
            GoldbachAudit.PaperA.paperDyadicScale Y J < 4 * 10 ^ 18 ∧
              ↑(GoldbachAudit.PaperA.cumulativeExceptions Y).card ≤
                ∑ j ∈ Finset.range (J + 1),
                  GoldbachAudit.PaperA.paperCumulativeSharpTerm (GoldbachAudit.PaperA.paperDyadicScale Y j)
```

## `GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH`

Y >= 4e18, conductor-local GRH up to floor(sqrt Y), and the explicit finite-verification premise.

```lean
∀ {Y : ℝ},
  4 * 10 ^ 18 ≤ Y →
    GoldbachAudit.PaperA.PrimitiveDirichletGRHUpTo ↑⌊√Y⌋₊ →
      GoldbachAudit.PaperA.FiniteGoldbachVerification (4 * 10 ^ 18) →
        ↑(GoldbachAudit.PaperA.cumulativeExceptions Y).card ≤
          ⌊(1 + √2) * (841387550000000000 / 183437884010817) * (√Y * Real.log Y ^ 3)⌋
```

## `GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH`

Conductor-local GRH, endpoint range and the explicit finite-verification premise.

```lean
∀ {Y : ℝ},
  4 * 10 ^ 18 ≤ Y →
    GoldbachAudit.PaperA.PrimitiveDirichletGRHUpTo ↑⌊√Y⌋₊ →
      GoldbachAudit.PaperA.FiniteGoldbachVerification (4 * 10 ^ 18) →
        ∃ J,
          2 * 10 ^ 18 ≤ GoldbachAudit.PaperA.paperDyadicScale Y J ∧
            GoldbachAudit.PaperA.paperDyadicScale Y J < 4 * 10 ^ 18 ∧
              ↑(GoldbachAudit.PaperA.cumulativeExceptions Y).card ≤
                ∑ j ∈ Finset.range (J + 1),
                  GoldbachAudit.PaperA.paperCumulativeSharpTerm (GoldbachAudit.PaperA.paperDyadicScale Y j)
```

## `GoldbachAudit.PaperA.paperEndpoint_represented_fraction_under_grh`

Actual represented density in (4e18,8e18] exceeds 63.95%; GRH only.

```lean
GoldbachAudit.PaperA.PrimitiveDirichletGRH →
  6395 / 10000 <
    ↑(Finset.filter GoldbachAudit.Reduction.Represents GoldbachAudit.PaperA.paperEndpointEvens).card /
      ↑GoldbachAudit.PaperA.paperEndpointEvens.card
```

## `GoldbachAudit.PaperA.paperActualResidual_even_fourier_energy`

Exact even Fourier energy of the actual residual S^2-P^2; arbitrary real X, without GRH or analytic input hypotheses.

```lean
∀ (X : ℝ),
  have T := fun x => GoldbachAudit.PaperA.mangoldtSum X x ^ 2 - GoldbachAudit.PaperA.paperMajorModel X x ^ 2;
  GoldbachAudit.PaperA.paperEvenFourierEnergy T =
    1 / 2 *
      ∫ (x : AddCircle 1),
        ‖T x‖ ^ 2 + (T x * (starRingEnd ℂ) (T (x + GoldbachAudit.PaperA.paperHalfTurn))).re ∂AddCircle.haarAddCircle
```

