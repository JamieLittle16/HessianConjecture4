module

import HC4
meta import Lean.Util.CollectAxioms

#print axioms HC4.Polynomial.hc4_of_planarJC2
#print axioms HC4.StatementAudit.planarJC2_iff_hessianFour_injective
#print axioms HC4.StatementAudit.referenceJC2_iff_referenceHC4
#print axioms HC4.StatementAudit.jc2_iff_hc4_explicit
#print axioms HC4.Polynomial.RankThreeCubic.rationalMap_affinePlane

#print axioms HC4.StatementAudit.referenceJC_iff_deepmind_function_equalities
#print axioms HC4.StatementAudit.referenceJC2_constDet_HC4_inverse
#print axioms HC4.StatementAudit.referenceHC4_of_referenceJC2_arbitrary_field
#print axioms HC4.StatementAudit.referenceJC2_iff_referenceHC4_arbitrary_field
#print axioms HC4.StatementAudit.jc2_iff_hc4_explicit_arbitrary_field

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.Polynomial.hc4_of_planarJC2,
      ``HC4.StatementAudit.planarJC2_iff_hessianFour_injective,
      ``HC4.StatementAudit.referenceJC2_iff_referenceHC4,
      ``HC4.StatementAudit.jc2_iff_hc4_explicit,
      ``HC4.Polynomial.RankThreeCubic.rationalMap_affinePlane,
      ``HC4.StatementAudit.referenceJC_iff_deepmind_function_equalities,
      ``HC4.StatementAudit.referenceJC2_constDet_HC4_inverse,
      ``HC4.StatementAudit.referenceHC4_of_referenceJC2_arbitrary_field,
      ``HC4.StatementAudit.referenceJC2_iff_referenceHC4_arbitrary_field,
      ``HC4.StatementAudit.jc2_iff_hc4_explicit_arbitrary_field] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"
