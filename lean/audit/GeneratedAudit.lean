import PaperA
import GoldbachAudit
import Lean

-- Generated runner imports are prepended by scripts/audit.py.
open Lean Elab Command Meta

set_option maxHeartbeats 0
set_option maxRecDepth 200000

elab "#export_paper_a_audit" : command => do
  let env ← getEnv
  let modules : Array Name := #[`DirichletCompletedAudit, `GoldbachAudit, `GoldbachAudit.CertificateA, `GoldbachAudit.PaperAActual, `GoldbachAudit.PaperAAmplitude, `GoldbachAudit.PaperAAssembly, `GoldbachAudit.PaperACompletedL, `GoldbachAudit.PaperAContinuousFourier, `GoldbachAudit.PaperAEnergy, `GoldbachAudit.PaperAFourier, `GoldbachAudit.PaperAGrh, `GoldbachAudit.PaperALoss, `GoldbachAudit.PaperAMajorModel, `GoldbachAudit.PaperAPrimePower, `GoldbachAudit.PaperAPrimeSum, `GoldbachAudit.PaperAWeight, `GoldbachAudit.Reduction, `PaperA, `PaperAActualArcBounds, `PaperAActualArcEndpoint, `PaperAActualEnergy, `PaperAActualPrimitiveErrors, `PaperAActualRationalArcs, `PaperAArcConstantBudget, `PaperAArcFourier, `PaperAArcGeometry, `PaperAArcIntegrals, `PaperAArcNumericalBounds, `PaperABEulerLower, `PaperABLimit, `PaperABPositive, `PaperABSeries, `PaperACharacterError, `PaperACharacterInduction, `PaperAContinuousConvolution, `PaperAContinuousEnergy, `PaperAContinuousTail, `PaperAContinuousTruncation, `PaperACumulativeBasic, `PaperACumulativeBounds, `PaperACumulativeSharp, `PaperACumulativeSharpActual, `PaperADigammaBound, `PaperADirichletEulerBound, `PaperADirichletFiniteContour, `PaperADirichletFiniteExpansion, `PaperADirichletGammaLog, `PaperADirichletGrowth, `PaperADirichletHorizontalHeights, `PaperADirichletHorizontalLogDeriv, `PaperADirichletKernelBounds, `PaperADirichletLBound, `PaperADirichletLogDerivDifference, `PaperADirichletSymmetry, `PaperADirichletZeroLocation, `PaperADirichletZeroSum, `PaperADirichletZeroTruncation, `PaperADivisorTail, `PaperAEndpointCertificates, `PaperAEndpointLogCertificate, `PaperAEvenFourierEnergy, `PaperAFTCSampling, `PaperAFinal, `PaperAFiniteEuler, `PaperAFiniteRectangleResidue, `PaperAFourierMomentDerivative, `PaperAFullDyadic, `PaperAFullLocal, `PaperAGammaGrowth, `PaperAHeightSelection, `PaperAHorizontalLogDeriv, `PaperAL1L2Plancherel, `PaperALatticeApproximation, `PaperALatticeArcNumericalBounds, `PaperALatticeGeometry, `PaperALocalActualRationalArcs, `PaperALocalArcBounds, `PaperALocalDirichletFormula, `PaperALocalDirichletKernel, `PaperALocalGRH, `PaperALocalPrimitiveErrors, `PaperALocalSquaredEnergy, `PaperALocalTwistedBounds, `PaperALocalUniformRationalArc, `PaperALocalZetaFormula, `PaperALocalZetaKernel, `PaperALogIntegral, `PaperALogSquareIntegral, `PaperAMajorArcBudget, `PaperAMangoldtEnergy, `PaperAMellinCauchySchwarz, `PaperAMellinCauchyWeight, `PaperAMellinConstants, `PaperAMellinPhysicalBase, `PaperAMellinPhysicalBudgets, `PaperAMellinPhysicalNorms, `PaperAMellinSamplingBudget, `PaperAMellinScalarIntegrals, `PaperAMellinVerticalBudget, `PaperAMinorArcGeometry, `PaperAMinorModelBudget, `PaperAMinorModelSmall, `PaperAModelBudgets, `PaperAModelTail, `PaperANonunitMass, `PaperAOverlapBounds, `PaperAPhaseDecay, `PaperAPrimeProductCertificate, `PaperAPrimitiveErrorNormalization, `PaperAProvedCircleMethod, `PaperARamanujanDivisors, `PaperARamanujanReality, `PaperARationalCharacterActual, `PaperARationalCharacterCoefficients, `PaperARealPlancherel, `PaperAReciprocalSquares, `PaperARectangleDecomposition, `PaperARectanglePoleKernel, `PaperARectangleResidues, `PaperASingularDecomposition, `PaperASingularDefinitions, `PaperASingularLower, `PaperASingularStrictTransfer, `PaperASquaredContour, `PaperASquaredExplicitFormula, `PaperASquaredHorizontalDecay, `PaperASquaredInfiniteContour, `PaperASquaredMellin, `PaperASquaredMellinInversion, `PaperASquaredPerron, `PaperASquaredVerticalBudget, `PaperASquaredWeightFormula, `PaperASquaredZeroSum, `PaperATotientSecondMoment, `PaperATotientSum, `PaperATwistedContourBase, `PaperATwistedDirichletFormula, `PaperATwistedDirichletHorizontalDecay, `PaperATwistedDirichletPerron, `PaperATwistedFourierDerivative, `PaperATwistedMellin, `PaperATwistedMellinActualRegularity, `PaperATwistedMellinAnalytic, `PaperATwistedMellinBounds, `PaperATwistedMellinDecay, `PaperATwistedMellinRegularity, `PaperATwistedVerticalBounds, `PaperATwistedZeroBounds, `PaperATwistedZetaFormula, `PaperATwistedZetaHorizontalDecay, `PaperATwistedZetaPerron, `PaperAUniformRationalArc, `PaperAWeightedPlancherel, `PaperAZeroCounting, `PaperAZeroKernel, `PaperAZetaCompletion, `PaperAZetaHorizontalHeights, `PaperAZetaKernel, `PaperAZetaSampling, `PaperAZetaTestContour, `PaperAZetaTestPrincipalParts, `PaperAZetaTestZeroTruncation, `PaperAZetaZeroEnumeration]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if isPrivateName name then continue
    let .thmInfo _ := info | continue
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index]!
    if modules.contains moduleName then names := names.push name
  names := names.qsort Name.lt
  let mut records : Array Json := #[]
  for name in names do
    let info ← getConstInfo name
    let some index := env.getModuleIdxFor? name | throwError "Missing defining module for {name}"
    let moduleName := env.header.moduleNames[index]!
    let axioms ← collectAxioms name
    let typeRecord ← liftTermElabM do
      let prettyType ← withOptions (fun o =>
          ((o.setBool `pp.fullNames true).set `pp.maxDepth (1000000 : Nat)).set `pp.maxSteps (100000000 : Nat)) do
        return (← ppExpr info.type).pretty 120
      let fullType ← withOptions (fun o =>
          (((o.setBool `pp.all true).setBool `pp.fullNames true).set `pp.maxDepth (1000000 : Nat)).set `pp.maxSteps (100000000 : Nat)) do
        return (← ppExpr info.type).pretty 120
      forallTelescope info.type fun binders result => do
        let mut domains : Array Json := #[]
        for binder in binders do
          let declaration ← binder.fvarId!.getDecl
          let domain ← withOptions (fun o =>
              ((o.setBool `pp.fullNames true).set `pp.maxDepth (1000000 : Nat)).set `pp.maxSteps (100000000 : Nat)) do
            return (← ppExpr declaration.type).pretty 120
          let proposition ← isProp declaration.type
          domains := domains.push <| Json.mkObj [
            ("name", .str declaration.userName.toString),
            ("binder_info", .str (reprStr declaration.binderInfo)),
            ("is_proposition", .bool proposition),
            ("type", .str domain),
            ("type_constants", .arr (declaration.type.getUsedConstants.map (fun n => .str n.toString)))]
        let resultType ← withOptions (fun o => o.setBool `pp.fullNames true) do
          return (← ppExpr result).pretty 120
        return Json.mkObj [
          ("pretty_type", .str prettyType), ("full_type", .str fullType),
          ("binders", .arr domains), ("result_type", .str resultType)]
    records := records.push <| Json.mkObj [
      ("name", .str name.toString), ("module", .str moduleName.toString),
      ("level_parameters", .arr (info.levelParams.toArray.map (fun n => .str n.toString))),
      ("type", typeRecord), ("axioms", .arr (axioms.map (fun n => .str n.toString)))]
    -- Execute the actual Lean commands for every discovered public theorem.
    elabCommand (← `(command| #check $(mkIdent name)))
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  if records.isEmpty then throwError "No public theorems discovered; audit is incomplete"
  let output := Json.mkObj [
    ("discovery", .str "Lean environment thmInfo, defining module, private-name exclusion"),
    ("theorem_count", toJson records.size), ("declarations", .arr records)]
  IO.FS.writeFile "E:/科研/数学/work/paper_a_release_staging_20261203/lean/audit/declarations.raw.json" (output.pretty ++ "\n")

#export_paper_a_audit

/-
Manually reviewed release interfaces, 3 December 2026.
This is an independent specification, not generated from reflection output.
Each ascription checks the entire Pi type, including data/instance arguments,
the exact mathematical hypotheses, thresholds, and conclusion. Adding a hidden
premise inside a conjunction or a structure must fail this check.
-/
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
open GoldbachAudit.PaperA

#check (@GoldbachAudit.PaperA.uniformRationalArcUnderGRH :
  ∀ {X : ℝ}, (10 ^ 18 : ℝ) ≤ X → PrimitiveDirichletGRH →
    ∀ {h : ℕ}, 0 < h → h ≤ ⌊Real.sqrt X⌋₊ →
    ∀ A : ℤ, A.natAbs.Coprime h → ∀ {beta : ℝ},
    |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) →
    ‖mangoldtSum X (((A : ℝ) / h + beta : ℝ) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X)

#check (@GoldbachAudit.PaperA.uniformRationalArcUnderLocalGRH :
  ∀ {X : ℝ}, (10 ^ 18 : ℝ) ≤ X →
    PrimitiveDirichletGRHUpTo (⌊Real.sqrt X⌋₊ : ℝ) →
    ∀ {h : ℕ}, 0 < h → h ≤ ⌊Real.sqrt X⌋₊ →
    ∀ A : ℤ, A.natAbs.Coprime h → ∀ {beta : ℝ},
    |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) →
    ‖mangoldtSum X (((A : ℝ) / h + beta : ℝ) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X)

#check (@GoldbachAudit.PaperA.dyadicCountUnderGRH_proved :
  ∀ {X : ℝ}, (2 * 10 ^ 18 : ℝ) ≤ X → PrimitiveDirichletGRH →
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋)

#check (@GoldbachAudit.PaperA.circleMethod_proved :
  PrimitiveDirichletGRH → ∀ X : ℝ, (2 * 10 ^ 18 : ℝ) ≤ X →
    DyadicFourierBounds X (paperResidual X (paperMajorModel X)))

#check (@GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved :
  PrimitiveDirichletGRH → FiniteGoldbachVerification (4 * 10 ^ 18) →
    ∀ {Y : ℝ}, 1 ≤ Y → ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋)

#check (@GoldbachAudit.PaperA.dyadicCountUnderLocalGRH :
  ∀ {X : ℝ}, (2 * 10 ^ 18 : ℝ) ≤ X →
    PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ) →
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋)

#check (@GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH :
  ∀ {Y : ℝ}, (4 * 10 ^ 18 : ℝ) ≤ Y →
    PrimitiveDirichletGRHUpTo (⌊Real.sqrt Y⌋₊ : ℝ) →
    FiniteGoldbachVerification (4 * 10 ^ 18) →
    ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋)

#check (@GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH :
  ∀ {Y : ℝ}, (4 * 10 ^ 18 : ℝ) ≤ Y →
    PrimitiveDirichletGRHUpTo (⌊Real.sqrt Y⌋₊ : ℝ) →
    FiniteGoldbachVerification (4 * 10 ^ 18) → ∃ J : ℕ,
    2 * 10 ^ 18 ≤ paperDyadicScale Y J ∧ paperDyadicScale Y J < 4 * 10 ^ 18 ∧
    ((cumulativeExceptions Y).card : ℤ) ≤
      ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Y j))

#check (@GoldbachAudit.PaperA.cumulativeSharpUnderGRH :
  ∀ {Y : ℝ}, (4 * 10 ^ 18 : ℝ) ≤ Y → PrimitiveDirichletGRH →
    FiniteGoldbachVerification (4 * 10 ^ 18) → ∃ J : ℕ,
    2 * 10 ^ 18 ≤ paperDyadicScale Y J ∧ paperDyadicScale Y J < 4 * 10 ^ 18 ∧
    ((cumulativeExceptions Y).card : ℤ) ≤
      ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Y j))

open Classical in
#check (@GoldbachAudit.PaperA.paperEndpoint_represented_fraction_under_grh :
  PrimitiveDirichletGRH → (6395 / 10000 : ℝ) <
    ((paperEndpointEvens.filter GoldbachAudit.Reduction.Represents).card : ℝ) /
      (paperEndpointEvens.card : ℝ))

#check (@GoldbachAudit.PaperA.paperActualResidual_even_fourier_energy :
  ∀ X : ℝ,
    let T : AddCircle (1 : ℝ) → ℂ := fun x => mangoldtSum X x ^ 2 - paperMajorModel X x ^ 2
    paperEvenFourierEnergy T = (1 / 2 : ℝ) *
      ∫ x : AddCircle (1 : ℝ),
        (‖T x‖ ^ 2 + (T x * conj (T (x + paperHalfTurn))).re) ∂AddCircle.haarAddCircle)
