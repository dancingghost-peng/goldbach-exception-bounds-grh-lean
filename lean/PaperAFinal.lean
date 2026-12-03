import PaperAUniformRationalArc
import PaperALocalUniformRationalArc
import PaperAFullLocal
import PaperAProvedCircleMethod
import PaperAEndpointCertificates
import PaperACumulativeSharpActual
import PaperAEvenFourierEnergy

/-!
The final import target for Paper A.

The analytic estimates used by the actual Goldbach exception theorem are proved
in the imported source. The dyadic theorem assumes GRH. Cumulative and overlap
statements additionally display the published finite-verification premise.
Neither GRH nor the finite computation is asserted as a new Lean axiom.

The arc-width ledger is a finite rational comparison of its specified rounded
candidate budgets; the analytic theorem in this package fixes width 100.
-/

#check GoldbachAudit.PaperA.uniformRationalArcUnderGRH
#print axioms GoldbachAudit.PaperA.uniformRationalArcUnderGRH
#check GoldbachAudit.PaperA.uniformRationalArcUnderLocalGRH
#print axioms GoldbachAudit.PaperA.uniformRationalArcUnderLocalGRH
#check GoldbachAudit.PaperA.dyadicCountUnderGRH_proved
#print axioms GoldbachAudit.PaperA.dyadicCountUnderGRH_proved
#check GoldbachAudit.PaperA.circleMethod_proved
#print axioms GoldbachAudit.PaperA.circleMethod_proved
#check GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved
#print axioms GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved
#check GoldbachAudit.PaperA.dyadicCountUnderLocalGRH
#print axioms GoldbachAudit.PaperA.dyadicCountUnderLocalGRH
#check GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH
#print axioms GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH
#check GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH
#print axioms GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH
#check GoldbachAudit.PaperA.cumulativeSharpUnderGRH
#print axioms GoldbachAudit.PaperA.cumulativeSharpUnderGRH
#check GoldbachAudit.PaperA.paperEndpoint_represented_fraction_under_grh
#print axioms GoldbachAudit.PaperA.paperEndpoint_represented_fraction_under_grh
#check GoldbachAudit.PaperA.paperActualResidual_even_fourier_energy
#print axioms GoldbachAudit.PaperA.paperActualResidual_even_fourier_energy
