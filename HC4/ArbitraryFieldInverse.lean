module

public import HC4.FinalEquivalence
meta import Lean.Util.CollectAxioms

/-!
# Experimental arbitrary-field polynomial-inverse bridge

First step: the reverse implication does not need algebraic closure.
Recover a planar polynomial inverse by restricting the inverse of the
doubling gradient to the zero-output fibre. This is separate from the
existing verified endpoints.
-/

@[expose] public section

namespace HC4.StatementAudit

open MvPolynomial
open HC4.Newton

noncomputable section

variable {K : Type*} [Field K]

/-- Evaluation commutes with substitution even when the numbers of variables
differ. -/
private theorem eval_aeval_cross {m n : ℕ}
    (u : Fin n → K) (S : Fin m → MvPolynomial (Fin n) K)
    (P : MvPolynomial (Fin m) K) :
    eval u (aeval S P) = eval (fun j => eval u (S j)) P := by
  change aeval u (aeval S P) = aeval (fun j => aeval u (S j)) P
  have h : (aeval u).comp (aeval S) =
      aeval (fun j => aeval u (S j)) := by
    ext j
    simp
  exact DFunLike.congr_fun h P

/-- The polynomial-inverse conjecture HC4 implies JC2 over any infinite
field. The same argument applies in particular to every characteristic-zero
field, without algebraic closure or determinant normalization. -/
theorem referenceJC2_of_referenceHC4_infinite [Infinite K]
    (hHC : ReferenceHC4 K) : ReferenceJC K 2 := by
  classical
  intro F hu
  let P := planarDoublingPotential (F 0) (F 1)
  have hP : IsUnit (Matrix.of (fun i j : Fin 4 =>
      pderiv j (pderiv i P))).det := by
    change IsUnit (HC4.Polynomial.hessianDeterminant P)
    dsimp [P]
    rw [planarDoublingPotential_hessianDeterminant,
      HC4.standardPlanarPairMap_components, ← reference_planar_det]
    exact ((hu.map (rename standardZeroPairEmbedding :
      MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 4) K)).pow 2)
  obtain ⟨H, hright, hleft⟩ := hHC P hP
  let S : Fin 4 → MvPolynomial (Fin 2) K :=
    ![0, 0, X 0, X 1]
  let G : Fin 2 → MvPolynomial (Fin 2) K :=
    fun i => aeval S (H (standardZeroPairEmbedding i))
  let f : (Fin 2 → K) → (Fin 2 → K) :=
    fun u i => eval u (F i)
  let g : (Fin 2 → K) → (Fin 2 → K) :=
    fun u i => eval u (G i)
  let D : (Fin 4 → K) → (Fin 4 → K) := mvGradientMap P
  let h : (Fin 4 → K) → (Fin 4 → K) :=
    fun u i => eval u (H i)
  let J : (Fin 2 → K) → (Fin 4 → K) :=
    fun u => standardJoinPoint ((fun _ => 0), u)
  let I : (Fin 2 → K) → (Fin 4 → K) :=
    fun u => standardJoinPoint (u, (fun _ => 0))
  have hL (u : Fin 4 → K) : h (D u) = u := by
    funext i
    have he := congrArg (fun p : MvPolynomial (Fin 4) K => aeval u p) (hleft i)
    rw [aeval_bind₁, aeval_X] at he
    exact he
  have hR (u : Fin 4 → K) : D (h u) = u := by
    funext i
    have he := congrArg (fun p : MvPolynomial (Fin 4) K => aeval u p) (hright i)
    rw [aeval_bind₁, aeval_X] at he
    exact he
  have hJ (u : Fin 2 → K) : (fun j => eval u (S j)) = J u := by
    funext j
    fin_cases j <;> simp [S, J, standardJoinPoint]
  have hg (u : Fin 2 → K) : g u = standardBasePoint (h (J u)) := by
    funext i
    change eval u (aeval S (H (standardZeroPairEmbedding i))) = _
    rw [eval_aeval_cross, hJ]
    rfl
  have hpos (u : Fin 4 → K) :
      standardFibrePoint (D u) = f (standardBasePoint u) := by
    have he := standardTwoZero_gradient_positive_eq_planar
      (standardTwoZeroA_planarDoublingPotential (F 0) (F 1)).symm
      (standardTwoZeroC_planarDoublingPotential (F 0) (F 1)).symm u
    rw [HC4.standardPlanarPairMap_components] at he
    exact he
  have hDI (u : Fin 2 → K) : D (I u) = J (f u) := by
    apply standardSplitPoint_injective
    apply Prod.ext
    · change standardBasePoint (D (I u)) = standardBasePoint (J (f u))
      have hz := planarDoublingPotential_gradient_zeroPair_at_zeroFibre (F 0) (F 1) u
      rw [show standardBasePoint (J (f u)) = (fun _ => 0) from
        congrArg Prod.fst (standardSplitPoint_join (fun _ => 0) (f u))]
      exact hz
    · change standardFibrePoint (D (I u)) = standardFibrePoint (J (f u))
      rw [hpos]
      rw [show standardBasePoint (I u) = u from
        congrArg Prod.fst (standardSplitPoint_join u (fun _ => 0))]
      exact (congrArg Prod.snd (standardSplitPoint_join (fun _ => 0) (f u))).symm
  have hgf (u : Fin 2 → K) : g (f u) = u := by
    rw [hg, ← hDI, hL]
    exact congrArg Prod.fst (standardSplitPoint_join u (fun _ => 0))
  have hfg (u : Fin 2 → K) : f (g u) = u := by
    rw [hg, ← hpos, hR]
    exact congrArg Prod.snd (standardSplitPoint_join (fun _ => 0) u)
  refine ⟨G, ?_, ?_⟩
  · intro i
    apply MvPolynomial.funext
    intro u
    change aeval u (bind₁ G (F i)) = aeval u (X i)
    rw [aeval_bind₁, aeval_X]
    exact congrFun (hfg u) i
  · intro i
    apply MvPolynomial.funext
    intro u
    change aeval u (bind₁ F (G i)) = aeval u (X i)
    rw [aeval_bind₁, aeval_X]
    exact congrFun (hgf u) i

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.referenceJC2_of_referenceHC4_infinite

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for dep in (← Lean.collectAxioms
      ``HC4.StatementAudit.referenceJC2_of_referenceHC4_infinite) do
    unless allowed.contains dep do
      throwError "Unexpected logical dependency {dep}"
