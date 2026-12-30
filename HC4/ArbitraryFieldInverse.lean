module

public import HC4.FinalEquivalence
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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


/-- A coefficientwise projection along a linear retraction of the extension
field. It is not assumed to be multiplicative. -/
private def projectInverseCoefficients {L : Type*} [Field L] [Algebra K L]
    {n : ℕ} (r : L →ₗ[K] K) (P : MvPolynomial (Fin n) L) :
    MvPolynomial (Fin n) K :=
  ∑ d ∈ P.support, monomial d (r (P.coeff d))

/-- Evaluation at ground-field points commutes with this projection. -/
private theorem eval_projectInverseCoefficients
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (r : L →ₗ[K] K) (P : MvPolynomial (Fin n) L) (u : Fin n → K) :
    eval u (projectInverseCoefficients r P) =
      r (eval (fun j => algebraMap K L (u j)) P) := by
  classical
  have hsum :
      eval (fun j => algebraMap K L (u j)) P =
        ∑ d ∈ P.support,
          eval (fun j => algebraMap K L (u j)) (monomial d (P.coeff d)) := by
    calc
      _ = eval (fun j => algebraMap K L (u j))
            (∑ d ∈ P.support, monomial d (P.coeff d)) :=
        congrArg (fun p : MvPolynomial (Fin n) L =>
          eval (fun j => algebraMap K L (u j)) p)
          (support_sum_monomial_coeff P).symm
      _ = _ := map_sum _ _ _
  unfold projectInverseCoefficients
  rw [map_sum, hsum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial, eval_monomial]
  have hprod :
      d.prod (fun j e => algebraMap K L (u j) ^ e) =
        algebraMap K L (d.prod (fun j e => u j ^ e)) := by
    simp [Finsupp.prod]
  rw [hprod, mul_comm (P.coeff d), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

private theorem eval_map_groundField
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (F : MvPolynomial (Fin n) K) (u : Fin n → K) :
    eval (fun j => algebraMap K L (u j)) (map (algebraMap K L) F) =
      algebraMap K L (eval u F) := by
  rw [eval_map]
  symm
  simpa only [eval₂_id, RingHom.comp_id, Function.comp_def] using
    (eval₂_comp_left (algebraMap K L) (RingHom.id K) u F)

/-- A polynomial inverse over a field extension descends to the ground
field. A linear coefficient retraction gives a left inverse; the existing
extension inverse makes substitution injective, giving the right inverse.
This formulation uses polynomial extensionality over the infinite ground
field and does not require algebraic closure or a Jacobian condition. -/
theorem polynomial_inverse_descends [Infinite K]
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K)
    (H : Fin n → MvPolynomial (Fin n) L)
    (hright : ∀ i, bind₁ H (map (algebraMap K L) (F i)) = X i)
    (hleft : ∀ i, bind₁ (fun j => map (algebraMap K L) (F j)) (H i) = X i) :
    ∃ G : Fin n → MvPolynomial (Fin n) K,
      (∀ i, bind₁ G (F i) = X i) ∧
      (∀ i, bind₁ F (G i) = X i) := by
  classical
  let e := algebraMap K L
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hre (x : K) : r (e x) = x := by
    have hh := congrArg (fun f : K →ₗ[K] K => f x) hr
    exact hh
  let G : Fin n → MvPolynomial (Fin n) K :=
    fun i => projectInverseCoefficients r (H i)
  have heval (x : Fin n → K) :
      (fun j => eval (fun k => e (x k)) (map e (F j))) =
        fun j => e (eval x (F j)) := by
    funext j
    exact eval_map_groundField (F j) x
  have hG (i : Fin n) : bind₁ F (G i) = X i := by
    apply MvPolynomial.funext
    intro x
    change aeval x (bind₁ F (G i)) = aeval x (X i)
    rw [aeval_bind₁, aeval_X]
    change eval (fun j => eval x (F j)) (projectInverseCoefficients r (H i)) = x i
    rw [eval_projectInverseCoefficients]
    change r (eval (fun j => e (eval x (F j))) (H i)) = x i
    rw [← heval x]
    have hh := congrArg (fun p : MvPolynomial (Fin n) L =>
      aeval (fun j => e (x j)) p) (hleft i)
    rw [aeval_bind₁, aeval_X] at hh
    change eval (fun j => eval (fun k => e (x k)) (map e (F j))) (H i) =
      e (x i) at hh
    rw [hh, hre]
  have hinj : Function.Injective (bind₁ F) := by
    intro A B hab
    apply MvPolynomial.map_injective e e.injective
    have hh := congrArg (map e) hab
    rw [map_bind₁, map_bind₁] at hh
    have hh' := congrArg (fun p : MvPolynomial (Fin n) L => bind₁ H p) hh
    rw [bind₁_bind₁, bind₁_bind₁,
      show (fun j => bind₁ H (map e (F j))) = X from funext hright,
      bind₁_X_left] at hh'
    exact hh'
  refine ⟨G, ?_, hG⟩
  intro i
  apply hinj
  rw [bind₁_bind₁, show (fun j => bind₁ F (G j)) = X from funext hG,
    bind₁_X_left]
  simp

/-- It suffices to establish injectivity after extension to an algebraically
closed characteristic-zero field. Polynomial inversion over that field
followed by coefficient descent gives a ground-field inverse. -/
theorem polynomial_inverse_of_geometric_injective [Infinite K]
    {L : Type*} [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
    {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K)
    (hi : Function.Injective (fun x : Fin n → L =>
      fun i => eval x (map (algebraMap K L) (F i)))) :
    ∃ G : Fin n → MvPolynomial (Fin n) K,
      (∀ i, bind₁ G (F i) = X i) ∧
      (∀ i, bind₁ F (G i) = X i) := by
  obtain ⟨H, hright, hleft⟩ :=
    HC4.PolynomialInverseAudit.polynomial_inverse_of_injective_eval
      (fun j => map (algebraMap K L) (F j)) hi
  exact polynomial_inverse_descends F H hright hleft

/-- Scalar extension commutes with the reference Jacobian determinant. -/
theorem referenceJacobian_det_map
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) :
    (referenceJacobian (fun j => map (algebraMap K L) (F j))).det =
      map (algebraMap K L) (referenceJacobian F).det := by
  have h : referenceJacobian (fun j => map (algebraMap K L) (F j)) =
      (map (algebraMap K L)).mapMatrix (referenceJacobian F) := by
    apply Matrix.ext
    intro i j
    change pderiv i (map (algebraMap K L) (F j)) =
      map (algebraMap K L) (pderiv i (F j))
    exact pderiv_map
  rw [h]
  exact ((map (algebraMap K L)).map_det (referenceJacobian F)).symm

/-- The polynomial-inverse Jacobian conjecture descends along extensions
of infinite fields, in every dimension. The converse is not asserted. -/
theorem referenceJC_descends [Infinite K]
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (hJC : ReferenceJC L n) : ReferenceJC K n := by
  intro F hu
  have huL : IsUnit (referenceJacobian
      (fun j => map (algebraMap K L) (F j))).det := by
    rw [referenceJacobian_det_map]
    exact hu.map (map (algebraMap K L))
  obtain ⟨H, hright, hleft⟩ := hJC _ huL
  exact polynomial_inverse_descends F H hright hleft

/-- The four-variable polynomial-inverse Hessian conjecture descends along
extensions of infinite fields. No determinant normalization is needed. -/
theorem referenceHC4_descends [Infinite K]
    {L : Type*} [Field L] [Algebra K L]
    (hHC : ReferenceHC4 L) : ReferenceHC4 K := by
  intro P hu
  have hF : IsUnit (referenceJacobian (fun i => pderiv i P)).det := by
    rw [← explicit_hessian_det_eq_reference]
    exact hu
  have hF' : IsUnit (referenceJacobian
      (fun i => map (algebraMap K L) (pderiv i P))).det := by
    rw [referenceJacobian_det_map]
    exact hF.map (map (algebraMap K L))
  have hP' : IsUnit (Matrix.of (fun i j : Fin 4 =>
      pderiv j (pderiv i (map (algebraMap K L) P)))).det := by
    rw [explicit_hessian_det_eq_reference]
    simpa only [pderiv_map] using hF'
  obtain ⟨H, hright, hleft⟩ := hHC (map (algebraMap K L) P) hP'
  exact polynomial_inverse_descends (fun i => pderiv i P) H
    (by simpa only [pderiv_map] using hright)
    (by simpa only [pderiv_map] using hleft)

/-- A planar JC hypothesis over an algebraically closed characteristic-zero
extension suffices for the Hessian conjecture over the ground field. -/
theorem referenceHC4_of_extension_referenceJC2 [Infinite K]
    {L : Type*} [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
    (hJC : ReferenceJC L 2) : ReferenceHC4 K :=
  referenceHC4_descends (referenceJC2_iff_referenceHC4.mp hJC)

/-- Every characteristic-zero field inherits HC4 from planar JC2 over
its algebraic closure. This does not require JC2 to ascend from K. -/
theorem referenceHC4_of_algebraicClosure_referenceJC2 [CharZero K]
    (hJC : ReferenceJC (AlgebraicClosure K) 2) : ReferenceHC4 K :=
  referenceHC4_of_extension_referenceJC2 hJC

universe u

/-- Universal characteristic-zero equivalence, with the field quantifier
outside each conjecture. This is weaker than the pointwise same-field
equivalence for arbitrary, possibly non-algebraically closed K. -/
theorem universally_referenceJC2_iff_referenceHC4 :
    (∀ (k : Type u) [Field k] [CharZero k], ReferenceJC k 2) ↔
      (∀ (k : Type u) [Field k] [CharZero k], ReferenceHC4 k) := by
  constructor
  · intro h k _ _
    exact referenceHC4_of_algebraicClosure_referenceJC2
      (h (AlgebraicClosure k))
  · intro h k _ _
    exact referenceJC2_of_referenceHC4_infinite (h k)


end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.referenceJC2_of_referenceHC4_infinite
#print axioms HC4.StatementAudit.polynomial_inverse_descends
#print axioms HC4.StatementAudit.polynomial_inverse_of_geometric_injective

#print axioms HC4.StatementAudit.referenceJacobian_det_map
#print axioms HC4.StatementAudit.referenceJC_descends
#print axioms HC4.StatementAudit.referenceHC4_descends
#print axioms HC4.StatementAudit.referenceHC4_of_extension_referenceJC2
#print axioms HC4.StatementAudit.referenceHC4_of_algebraicClosure_referenceJC2
#print axioms HC4.StatementAudit.universally_referenceJC2_iff_referenceHC4

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.referenceJC2_of_referenceHC4_infinite,
      ``HC4.StatementAudit.polynomial_inverse_descends,
      ``HC4.StatementAudit.polynomial_inverse_of_geometric_injective,
      ``HC4.StatementAudit.referenceJacobian_det_map,
      ``HC4.StatementAudit.referenceJC_descends,
      ``HC4.StatementAudit.referenceHC4_descends,
      ``HC4.StatementAudit.referenceHC4_of_extension_referenceJC2,
      ``HC4.StatementAudit.referenceHC4_of_algebraicClosure_referenceJC2,
      ``HC4.StatementAudit.universally_referenceJC2_iff_referenceHC4] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"
