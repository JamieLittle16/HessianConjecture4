module

public import HC4.FinalEquivalence
public import HC4.Polynomial.ArbitraryDeterminantStructure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.Algebra.MvPolynomial.Derivation
meta import Lean.Util.CollectAxioms

/-!
# Arbitrary-field polynomial-inverse equivalence

The reverse implication uses planar doubling. The forward implication
uses the generalized nonzero-constant structural classification, ground-field
planar inverses, geometric injectivity, and coefficient descent. The final
public statement assumes JC2 only over the same characteristic-zero field.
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


/-- Individual Keller automorphisms over K remain injective after every
field extension, without asserting JC over the larger coefficient field. -/
theorem referenceJC_geometric_injective
    {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (hJC : ReferenceJC K n) (F : Fin n → MvPolynomial (Fin n) K)
    (hu : IsUnit (referenceJacobian F).det) :
    Function.Injective (fun x : Fin n → L => fun i =>
      eval x (map (algebraMap K L) (F i))) := by
  obtain ⟨G, _, hleft⟩ := hJC F hu
  apply injective_of_reference_left_inverse
    (fun j => map (algebraMap K L) (F j))
    (fun j => map (algebraMap K L) (G j))
  intro i
  have hh := congrArg (map (algebraMap K L)) (hleft i)
  rw [map_bind₁, map_X] at hh
  exact hh

/-- Exact doubling with an arbitrary base-supported remainder. Only the
specific planar base map must be injective, rather than all planar maps. -/
theorem gradient_injective_of_doubling_with_remainder
    (A B R : MvPolynomial (Fin 2) K)
    (hk : HC4.HasNonzeroConstantPlanarJacobian (standardPlanarPairMap A B))
    (hi : Function.Injective
      (HC4.planarPolynomialMapEval (standardPlanarPairMap A B))) :
    Function.Injective (mvGradientMap
      (planarDoublingPotential A B + rename standardZeroPairEmbedding R)) := by
  classical
  let D := planarDoublingPotential A B
  let P := D + rename standardZeroPairEmbedding R
  let F := standardPlanarPairMap A B
  let J := HC4.planarJacobianMatrixAt F
  let dR : HC4.Point2 K → HC4.Point2 K :=
    fun u i => eval u (pderiv i R)
  have hD (i : Fin 2) : pderiv (standardZeroPairEmbedding i) D =
      X 2 * rename standardZeroPairEmbedding (pderiv i A) +
      X 3 * rename standardZeroPairEmbedding (pderiv i B) := by
    have h2 : pderiv (standardZeroPairEmbedding i)
        (X (2 : Fin 4) : MvPolynomial (Fin 4) K) = 0 := by
      apply pderiv_X_of_ne
      fin_cases i <;> decide
    have h3 : pderiv (standardZeroPairEmbedding i)
        (X (3 : Fin 4) : MvPolynomial (Fin 4) K) = 0 := by
      apply pderiv_X_of_ne
      fin_cases i <;> decide
    change pderiv (standardZeroPairEmbedding i)
      (X 2 * rename standardZeroPairEmbedding A +
       X 3 * rename standardZeroPairEmbedding B) = _
    simp only [map_add, pderiv_mul, h2, h3, zero_mul, zero_add,
      pderiv_rename standardZeroPairEmbedding.injective]
  have hpos (x : Fin 4 → K) :
      standardFibrePoint (mvGradientMap P x) =
        HC4.planarPolynomialMapEval F (standardBasePoint x) := by
    have hs := standardTwoZero_gradient_positive_eq_planar
      (standardTwoZeroA_planarDoublingPotential A B).symm
      (standardTwoZeroC_planarDoublingPotential A B).symm x
    have hsame : standardFibrePoint (mvGradientMap P x) =
        standardFibrePoint (mvGradientMap D x) := by
      funext i
      fin_cases i
      · change eval x (pderiv 2 (D + rename standardZeroPairEmbedding R)) =
          eval x (pderiv 2 D)
        rw [map_add, pderiv_two_rename_standardZeroPair_eq_zero, add_zero]
      · change eval x (pderiv 3 (D + rename standardZeroPairEmbedding R)) =
          eval x (pderiv 3 D)
        rw [map_add, pderiv_three_rename_standardZeroPair_eq_zero, add_zero]
    exact hsame.trans hs
  have he (x : Fin 4 → K) :
      standardSplitPoint (mvGradientMap P x) =
        HC4.doublingGradientMap (HC4.planarPolynomialMapEval F) J dR
          (standardSplitPoint x) := by
    apply Prod.ext
    · funext i
      change eval x (pderiv (standardZeroPairEmbedding i)
        (D + rename standardZeroPairEmbedding R)) =
        Matrix.vecMul (standardFibrePoint x) (J (standardBasePoint x)) i +
          eval (standardBasePoint x) (pderiv i R)
      rw [map_add, hD, pderiv_rename standardZeroPairEmbedding.injective]
      simp only [map_add, map_mul, eval_X, eval_rename_standardZeroPair_at]
      simp [J, F, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        HC4.planarJacobianMatrixAt, standardFibrePoint, standardPlanarPairMap]
    · exact hpos x
  have hinj := HC4.doublingGradientMap_injective_of_det_ne_zero
    (HC4.planarPolynomialMapEval F) J dR hi
      (fun u => HC4.planarJacobianMatrixAt_det_ne_zero F hk u)
  intro x y hxy
  apply standardSplitPoint_injective
  apply hinj
  rw [← he x, ← he y, hxy]

/-- Under JC2 over the ground field, every exact doubling plus a planar
remainder has a polynomial inverse, with no fourth-root or determinant-one
constraint. The planar inverse persists at geometric points. -/
theorem referenceJC2_doubling_with_remainder_inverse [CharZero K]
    (hJC : ReferenceJC K 2) (A B R : MvPolynomial (Fin 2) K)
    (hk : HC4.HasNonzeroConstantPlanarJacobian (standardPlanarPairMap A B)) :
    let P := planarDoublingPotential A B + rename standardZeroPairEmbedding R
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  dsimp only
  let P := planarDoublingPotential A B + rename standardZeroPairEmbedding R
  let L := AlgebraicClosure K
  let e := algebraMap K L
  let F := standardPlanarPairMap A B
  let A' := map e A
  let B' := map e B
  let R' := map e R
  let P' := planarDoublingPotential A' B' + rename standardZeroPairEmbedding R'
  let F' := standardPlanarPairMap A' B'
  have hF : F' = fun j => map e (F j) := by
    funext j
    fin_cases j <;> rfl
  have hu : IsUnit (referenceJacobian F).det := by
    obtain ⟨c, hc, hc'⟩ := hk
    exact (reference_unit_iff F).mpr ⟨c, hc, (reference_planar_det F).trans hc'⟩
  have hu' : IsUnit (referenceJacobian F').det := by
    rw [hF, referenceJacobian_det_map]
    exact hu.map (map e)
  have hk' : HC4.HasNonzeroConstantPlanarJacobian F' := by
    obtain ⟨c, hc, hc'⟩ := (reference_unit_iff F').mp hu'
    exact ⟨c, hc, (reference_planar_det F').symm.trans hc'⟩
  have hi' : Function.Injective (HC4.planarPolynomialMapEval F') := by
    rw [hF]
    exact referenceJC_geometric_injective hJC F hu
  have hgrad := gradient_injective_of_doubling_with_remainder A' B' R' hk' hi'
  have hmap : map e P = P' := by
    simp only [P, P', A', B', R', planarDoublingPotential,
      map_add, map_mul, map_X, map_rename]
  have hi : Function.Injective (fun x : Fin 4 → L => fun i =>
      eval x (map e (pderiv i P))) := by
    intro x y hxy
    apply hgrad
    funext i
    change eval x (pderiv i P') = eval y (pderiv i P')
    rw [← hmap, pderiv_map]
    exact congrFun hxy i
  exact polynomial_inverse_of_geometric_injective (fun i => pderiv i P) hi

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

#print axioms HC4.StatementAudit.referenceJC_geometric_injective
#print axioms HC4.StatementAudit.gradient_injective_of_doubling_with_remainder
#print axioms HC4.StatementAudit.referenceJC2_doubling_with_remainder_inverse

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
      ``HC4.StatementAudit.universally_referenceJC2_iff_referenceHC4,
      ``HC4.StatementAudit.referenceJC_geometric_injective,
      ``HC4.StatementAudit.gradient_injective_of_doubling_with_remainder,
      ``HC4.StatementAudit.referenceJC2_doubling_with_remainder_inverse] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"


namespace HC4.Polynomial

open MvPolynomial HC4.Newton RankThreeCubic
open RankThreeOneVariableKernel (B E)
open nonZeroDivisors
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 8000000 in
theorem globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (s i : Fin 4) (his : i ≠ s) (hws : w s = 0)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p)
    (hii : hessian (initialForm w m P) i i = 0) :
    ∀ j : Fin 4, j ≠ s → hessian P i j = 0 := by
  classical
  let L := initialForm w m P
  let G := pderiv i L
  have hG (j : Fin 4) (hj : j ≠ s) : pderiv j G = 0 :=
    rankThree_restricted_row_zero L s i his hmin hii j hj
  have hG0 : G ≠ 0 := by
    intro hz
    apply globalWeightOptimum_no_constant_partial P w m hw hm hcap hclock hopt hdet i 0
    simpa only [map_zero] using hz
  have hex : ∃ u : Fin 4 →₀ ℕ, coeff u G ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hG0
    apply MvPolynomial.ext
    intro u
    exact hn u
  obtain ⟨u,hu⟩ := hex
  have hu' := rankOne_single_support_of_partialConstants G s hG u hu
  have hwt : Finsupp.weight w u = m - w i :=
    pderiv_isWeightedHomogeneous (initialForm_isWeightedHomogeneous w m P) i hu
  rw [hu',Finsupp.weight_single,hws,smul_zero] at hwt
  have hshift : m - w i = 0 := hwt.symm
  have hrem := sub_initialForm_isWeightLT (hcap.pderiv i)
  rw [← pderiv_initialForm,hshift] at hrem
  have hneg : IsWeightLE w (-1) (pderiv i P - G) := by
    intro u hu
    have hh := hrem hu
    omega
  have hfull : pderiv i P = G := sub_eq_zero.mp
    (eq_zero_of_nonnegativeWeight_negative_cap w hw (-1) (by decide) _ hneg)
  intro j hj
  change pderiv j (pderiv i P) = 0
  rw [hfull]
  exact hG j hj

set_option maxHeartbeats 8000000 in
theorem structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (hNoSplit : ∀ i s : Fin 4, i ≠ s →
      ¬ (∀ j : Fin 4, j ≠ s → hessian P i j = 0))
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hminor : let J := rankThreeComplementJacobian l V
      ∃ i j p q : Fin 3, J i p * J j q ≠ J i q * J j p)
    (hws : w (l.succAbove a) = 0) :
    False := by
  classical
  let s := l.succAbove a
  let L := initialForm w m P
  have hmin := rankThree_rankTwoVelocity_restrictedMinors_zero L l a V hVl hVk
    hreg hV hminor
  have hnon (i : Fin 4) (his : i ≠ s) : hessian L i i ≠ 0 := by
    intro hz
    exact hNoSplit i s his (globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow
      P w m hw hm hcap hclock hopt hdet s i his hws hmin hz)
  let p := s.succAbove 0
  have hps : p ≠ s := Fin.succAbove_ne _ _
  obtain ⟨r,hrs,hrp,hrows,hgrad,hconst⟩ :=
    rankThree_zeroWeight_gradient_ratios L w m hw hm
      (initialForm_isWeightedHomogeneous w m P) s p hps hws hnon hmin
  have hrel := rankThree_kernel_relative_of_gradient_ratios L s p l hps
    (hnon p hps) hreg V hVk hVl hV r hrs hrows hgrad hconst
  let J := rankThreeComplementJacobian l V
  have hcol (b c : Fin 3) (hc : c ≠ a) : J b c = 0 := by
    have hcs : l.succAbove c ≠ s := by
      intro he
      exact hc (Fin.succAbove_right_injective he)
    exact hrel (l.succAbove c) hcs (l.succAbove b)
  obtain ⟨i,j,b,c,hbad⟩ := hminor
  apply hbad
  change J i b * J j c = J i c * J j b
  by_cases hb : b = a
  · by_cases hc : c = a
    · rw [hb,hc]
    · rw [hcol j c hc,hcol i c hc,mul_zero,zero_mul]
  · rw [hcol i b hb,hcol j b hb,zero_mul,mul_zero]

set_option maxHeartbeats 8000000 in
theorem structural_rankThree_no_rankTwoVelocity_of_noSplit
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (hNoSplit : ∀ i s : Fin 4, i ≠ s →
      ¬ (∀ j : Fin 4, j ≠ s → hessian P i j = 0))
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hminor : let J := rankThreeComplementJacobian l V
      ∃ i j p q : Fin 3, J i p * J j q ≠ J i q * J j p) :
    False := by
  by_cases hz : w (l.succAbove a) = 0
  · exact structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit P w m hw hm
      hcap hclock hopt hdet hNoSplit l a V hVl hVk hreg hV hminor hz
  · exact globalWeightOptimum_rankThree_no_rankTwoVelocity_positiveWeight P w m hw hm
      hcap hclock hopt hdet l a V hVl hVk hreg hV hminor
      (lt_of_le_of_ne (hw _) (Ne.symm hz))

set_option maxHeartbeats 8000000 in
theorem structural_rankThree_rankOne_frontier_of_noSplit
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (hNoSplit : ∀ i s : Fin 4, i ≠ s →
      ¬ (∀ j : Fin 4, j ≠ s → hessian P i j = 0))
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0) :
    let J := rankThreeComplementJacobian l V
    let H := ((hessian (initialForm w m P)).submatrix l.succAbove l.succAbove).map
      (algebraMap (B K) (E K))
    J ≠ 0 ∧ H * J = J.transpose * H ∧
      ∃ u v : Fin 3 → E K, u ≠ 0 ∧ v ≠ 0 ∧ u a = 0 ∧
        (∀ i j, J i j = u i * v j) ∧ v ⬝ᵥ u = 0 ∧ J * J = 0 := by
  classical
  let L := initialForm w m P
  let J := rankThreeComplementJacobian l V
  let H := ((hessian L).submatrix l.succAbove l.succAbove).map (algebraMap (B K) (E K))
  have hJ : J ≠ 0 :=
    globalWeightOptimum_rankThree_complementJacobian_ne_zero P w m hw hm hcap
      hclock hopt hdet l hreg V hVl hV
  have h3 : J ^ 3 = 0 := rankThree_complement_cube_zero L l V hVl hreg hV
  have hmin (i j p q : Fin 3) : J i p * J j q = J i q * J j p := by
    by_contra hn
    exact structural_rankThree_no_rankTwoVelocity_of_noSplit P w m hw hm hcap
      hclock hopt hdet hNoSplit l a V hVl hVk hreg hV ⟨i,j,p,q,hn⟩
  obtain ⟨u,v,hu,hv,hfac,hdot,hsq⟩ :=
    rankThree_rankOne_factor_square_zero J hJ h3 hmin
  have hua : u a = 0 := by
    by_contra hn
    apply hv
    funext j
    have he := rankThree_complement_zeroRow l V a hVk j
    change J a j = 0 at he
    rw [hfac] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  exact ⟨hJ,rankThree_complement_selfAdjoint L l V hVl hV,
    u,v,hu,hv,hua,hfac,hdot,hsq⟩

set_option maxHeartbeats 8000000 in
theorem structural_rankThree_no_regularActive_of_noSplit
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (hNoSplit : ∀ i s : Fin 4, i ≠ s →
      ¬ (∀ j : Fin 4, j ≠ s → hessian P i j = 0))
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0) :
    rankTwoPrincipalPivot (hessian (initialForm w m P))
      (l.succAbove (a.succAbove 0)) (l.succAbove (a.succAbove 1)) = 0 := by
  classical
  let L := initialForm w m P
  let b := a.succAbove 0
  let c := a.succAbove 1
  have hba : b ≠ a := Fin.succAbove_ne _ _
  have hca : c ≠ a := Fin.succAbove_ne _ _
  have hbc : b ≠ c := by
    intro he
    exact (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)
  have hcover (j : Fin 3) : j = a ∨ j = b ∨ j = c := by
    by_cases hj : j = a
    · exact Or.inl hj
    obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hj
    have h : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases h with h | h
    · exact Or.inr (Or.inl (by rw [← hq,h]))
    · exact Or.inr (Or.inr (by rw [← hq,h]))
  obtain ⟨_,hself,u,v,hu,hv,hua,hfac,hdot,hsq⟩ :=
    structural_rankThree_rankOne_frontier_of_noSplit P w m hw hm hcap hclock hopt hdet
      hNoSplit l a V hVl hVk hreg hV
  by_contra hactive
  have hclose (d e : Fin 3) (hda : d ≠ a) (hea : e ≠ a) (hde : d ≠ e)
      (hcov : ∀ j : Fin 3, j = a ∨ j = d ∨ j = e)
      (hud : u d ≠ 0)
      (hp : rankTwoPrincipalPivot (hessian L) (l.succAbove d) (l.succAbove e) ≠ 0) :
      False := by
    let s := l.succAbove a
    let i := l.succAbove d
    let k := l.succAbove e
    have his : i ≠ s := fun h => hda (Fin.succAbove_right_injective h)
    have hks : k ≠ s := fun h => hea (Fin.succAbove_right_injective h)
    have hik : i ≠ k := fun h => hde (Fin.succAbove_right_injective h)
    have hcov4 (j : Fin 4) : j = s ∨ j = l ∨ j = i ∨ j = k := by
      by_cases hj : j = l
      · exact Or.inr (Or.inl hj)
      obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hj
      rcases hcov q with h | h | h
      · exact Or.inl (by rw [← hq,h])
      · exact Or.inr (Or.inr (Or.inl (by rw [← hq,h])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hq,h])))
    obtain ⟨r,hrel,htrace,hiso⟩ := rankThree_rankOne_orientedSlope_data L l a d e
      (Ne.symm hda) (Ne.symm hea) hde hcov V u v hud hua hv hfac hdot hsq hself
    exact globalWeightOptimum_rankThree_rankOne_regularActive_oriented P w m hw hm hcap
      hclock hopt hdet l s i k (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      (Fin.succAbove_ne _ _) his hks hik hcov4 V hVl hVk hreg hV hp hsq r hrel htrace hiso
  by_cases hub : u b = 0
  · have huc : u c ≠ 0 := by
      intro hz
      apply hu
      funext j
      rcases hcover j with h | h | h
      · rw [h,hua]; rfl
      · rw [h,hub]; rfl
      · rw [h,hz]; rfl
    refine hclose c b hca hba (Ne.symm hbc) ?_ huc ?_
    · intro j
      rcases hcover j with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · intro hz
      apply hactive
      unfold rankTwoPrincipalPivot at hz ⊢
      change hessian L (l.succAbove b) (l.succAbove b) *
        hessian L (l.succAbove c) (l.succAbove c) -
        hessian L (l.succAbove b) (l.succAbove c) *
          hessian L (l.succAbove c) (l.succAbove b) = 0
      linear_combination hz
  · exact hclose b c hba hca hbc hcover hub hactive

set_option maxHeartbeats 8000000 in
theorem structural_rankThree_zeroWeight_relative_frontier_of_noSplit
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = 1)
    (hNoSplit : ∀ i s : Fin 4, i ≠ s →
      ¬ (∀ j : Fin 4, j ≠ s → hessian P i j = 0))
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0) :
    let s := l.succAbove a
    let L := initialForm w m P
    w s = 0 ∧
      (∀ i, i ≠ s → hessian L i i ≠ 0 ∧ w i = w l) ∧
      (∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p) ∧
      ∀ j, j ≠ s → ∀ i, rankThreePartial j (V i) = 0 := by
  classical
  let L := initialForm w m P
  let s := l.succAbove a
  have hs := structural_rankThree_no_regularActive_of_noSplit P w m hw hm hcap
    hclock hopt hdet hNoSplit l a V hVl hVk hreg hV
  have hmin := rankThree_activePivot_zero_restrictedMinors L l a V hVl hVk hV hs
  have hws : w s = 0 := by
    by_contra hz
    exact globalWeightOptimum_rankThree_no_restrictedRankOne_positiveWeight P w m
      hw hm hcap hclock hopt hdet s hmin (lt_of_le_of_ne (hw s) (Ne.symm hz))
  have hnon (i : Fin 4) (his : i ≠ s) : hessian L i i ≠ 0 := by
    intro hz
    exact hNoSplit i s his (globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow
      P w m hw hm hcap hclock hopt hdet s i his hws hmin hz)
  have hls : l ≠ s := Ne.symm (Fin.succAbove_ne l a)
  have hweights (i : Fin 4) (his : i ≠ s) : w i = w l := by
    by_cases hil : i = l
    · rw [hil]
    have hmix : hessian L i l ≠ 0 := by
      intro hz
      have he := hmin l i l i hls his hls his
      rw [hz,mul_zero] at he
      exact (mul_ne_zero (hnon l hls) (hnon i his)) he
    rcases rankThree_restricted_weightedRatio L w m hw
      (initialForm_isWeightedHomogeneous w m P) s hmin l i hls his hil
      (hnon l hls) hmix with ⟨_,he⟩ | ⟨he,_⟩
    · exact he
    · omega
  obtain ⟨r,hrs,hrp,hrows,hgrad,hconst⟩ :=
    rankThree_zeroWeight_gradient_ratios L w m hw hm
      (initialForm_isWeightedHomogeneous w m P) s l hls hws hnon hmin
  exact ⟨hws,fun i hi => ⟨hnon i hi,hweights i hi⟩,hmin,
    rankThree_kernel_relative_of_gradient_ratios L s l l hls
      (hnon l hls) hreg V hVk hVl hV r hrs hrows hgrad hconst⟩


set_option maxHeartbeats 8000000 in
/-- Structural reduction independent of either conjecture. Every
determinant-one potential admits a determinant-one linear chart with
either a zero-clock nonnegative weight cap or a genuine split Hessian row.
In particular one need not use a point collision during the rank-three
argument. -/
theorem exists_zeroClock_or_splitRow_chart
    (P : B K) (hdet : hessianDeterminant P = 1) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, M.det = 1 ∧
      let Q := weightedLinearSubstitution M P
      (∃ (w : Fin 4 → ℤ) (m : ℤ), (∀ i, 0 ≤ w i) ∧ 0 < m ∧
        IsWeightLE w m Q ∧
        (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) = 0) ∨
      (∃ i s : Fin 4, i ≠ s ∧ ∀ j : Fin 4, j ≠ s → hessian Q i j = 0) := by
  classical
  obtain ⟨M,w,m,hM,hw,hm,hcap,hclock,hopt⟩ := exists_global_integralWeightOptimum P
  let Q := weightedLinearSubstitution M P
  have hdetQ : hessianDeterminant Q = 1 := by
    change hessianDeterminant (weightedLinearSubstitution M P) = 1
    rw [weightedLinearSubstitution_det M hM, hdet, map_one]
  have hoptQ : IsGlobalWeightOptimum Q w m := IsGlobalWeightOptimum.substitution hopt M hM
  by_cases hz : (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) = 0
  · exact ⟨M,hM,Or.inl ⟨w,m,hw,hm,hcap,hz⟩⟩
  have hpos : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) := by omega
  let L := initialForm w m Q
  have hRank := globalWeightOptimum_rankThree Q w m hw hm hcap hpos hoptQ hdetQ
  obtain ⟨d,hd,ha⟩ := singularHessian_fin4_exists_constant_adjugate_annihilator L hRank.1
  obtain ⟨k,hk,_⟩ := extremal_exists_topWeight_pivot w d hd
  let b : Fin 4 → K := fun i => if w i = w k then d i else 0
  have hbk : b k ≠ 0 := by simpa [b] using hk
  have hb : ∀ i, w i ≠ w k → b i = 0 := by intro i hi; simp [b,hi]
  have hba : (hessian L).adjugate *ᵥ (fun i => MvPolynomial.C (b i)) = 0 :=
    weighted_adjugate_annihilator_block w m L
      (initialForm_isWeightedHomogeneous w m Q) d ha (w k)
  let N := annihilatorShear b k
  have hN : N.det = 1 := annihilatorShear_det b k
  have hblock : ∀ i j, w i ≠ w j → N i j = 0 :=
    annihilatorShear_respects_weight w b k hb
  let Q' := weightedLinearSubstitution N Q
  have hcap' : IsWeightLE w m Q' :=
    weightedLinearSubstitution_isWeightLE w N hblock m Q hcap
  have hdet' : hessianDeterminant Q' = 1 := by
    change hessianDeterminant (weightedLinearSubstitution N Q) = 1
    rw [weightedLinearSubstitution_det N hN,hdetQ,map_one]
  have hopt' : IsGlobalWeightOptimum Q' w m := hoptQ.substitution N hN
  let L' := initialForm w m Q'
  let H := hessian L'
  have hcol : ∀ i, H.adjugate i k = 0 := by
    intro i
    change (hessian (initialForm w m (weightedLinearSubstitution N Q))).adjugate i k = 0
    rw [weightedLinearSubstitution_initialForm w N hblock]
    exact weightedLinearSubstitution_zero_adjugate_column L b k hbk hba i
  have hRank' := globalWeightOptimum_rankThree Q' w m hw hm hcap' hpos hopt' hdet'
  have hs : H.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact pderiv_comm_backport _ _ _
  obtain ⟨l,hl⟩ := RankThreeCubic.singular_symmetric_exists_principalCofactor H hs hRank'.1 hRank'.2
  have hkl : k ≠ l := by
    intro he
    subst l
    exact hl (hcol k)
  have hsplit : ∃ i s : Fin 4, i ≠ s ∧
      ∀ j : Fin 4, j ≠ s → hessian Q' i j = 0 := by
    by_contra hn
    have hNoSplit (i s : Fin 4) (his : i ≠ s) :
        ¬ (∀ j : Fin 4, j ≠ s → hessian Q' i j = 0) := by
      intro hr
      exact hn ⟨i,s,his,hr⟩
    obtain ⟨V,hVk,hVl,hV⟩ := rankThree_normalizedKernel_exists L' k l hRank'.1 hcol hl
    obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hkl
    have hVk' : V (l.succAbove a) = 0 := by rw [ha]; exact hVk
    obtain ⟨hws,hnon,hmin,_⟩ :=
      structural_rankThree_zeroWeight_relative_frontier_of_noSplit
        Q' w m hw hm hcap' hpos hopt' hdet' hNoSplit l a V hVl hVk' hl hV
    exact globalWeightOptimum_rankThree_zeroWeight_impossible Q' w m hw hm hcap'
      hpos hopt' hdet' (l.succAbove a) l (Ne.symm (Fin.succAbove_ne l a))
      hws (fun j hj => (hnon j hj).1) (fun j hj => (hnon j hj).2) hmin
  refine ⟨M*N,by rw [Matrix.det_mul,hM,hN,mul_one],?_⟩
  rw [← weightedLinearSubstitution_comp]
  exact Or.inr hsplit

end
end HC4.Polynomial

#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow
#print axioms HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit
#print axioms HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_of_noSplit
#print axioms HC4.Polynomial.structural_rankThree_rankOne_frontier_of_noSplit
#print axioms HC4.Polynomial.structural_rankThree_no_regularActive_of_noSplit
#print axioms HC4.Polynomial.structural_rankThree_zeroWeight_relative_frontier_of_noSplit
#print axioms HC4.Polynomial.exists_zeroClock_or_splitRow_chart

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow,
      ``HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit,
      ``HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_of_noSplit,
      ``HC4.Polynomial.structural_rankThree_rankOne_frontier_of_noSplit,
      ``HC4.Polynomial.structural_rankThree_no_regularActive_of_noSplit,
      ``HC4.Polynomial.structural_rankThree_zeroWeight_relative_frontier_of_noSplit,
      ``HC4.Polynomial.exists_zeroClock_or_splitRow_chart] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"


namespace HC4.StatementAudit

open MvPolynomial HC4.Newton HC4.Polynomial
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The entire standard two-zero weight terminal has a polynomial inverse
under JC2 over its own coefficient field. This includes arbitrary nonzero
constant Hessian determinant and a lower planar remainder. -/
theorem referenceJC2_twoZeroWeight_cap_inverse
    (hJC : ReferenceJC K 2)
    (d : ℤ) (hd : 0 < d) (P : MvPolynomial (Fin 4) K)
    (hcap : HC4.Polynomial.IsWeightLE (standardTwoZeroTerminalWeight d) d P)
    (δ : K) (hδ : δ ≠ 0)
    (hdet : HC4.Polynomial.hessianDeterminant P = C δ) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  classical
  let w := standardTwoZeroTerminalWeight d
  let L := HC4.Polynomial.initialForm w d P
  let R := P - L
  have hR := HC4.Polynomial.sub_initialForm_isWeightLT hcap
  have hRdep : DependsOnlyOnStandardZeroPair R :=
    HC4.Polynomial.twoZero_strictWeight_dependsOnly d hd R hR
  obtain ⟨R₀,hR₀⟩ := dependsOnlyOnStandardZeroPair_exists_planarisation hRdep
  have hclock : (Fintype.card (Fin 4) : ℤ) * d - 2 * (∑ i : Fin 4, w i) = 0 := by
    simp [w, Fin.sum_univ_four] <;> ring
  have hLdet : HC4.Polynomial.hessianDeterminant L = C δ := by
    change HC4.Polynomial.hessianDeterminant (HC4.Polynomial.initialForm w d P) = C δ
    rw [← HC4.Polynomial.initialForm_hessianDeterminant_eq_hessianDeterminant_initialForm w d P hcap,
      hclock, hdet]
    exact HC4.Polynomial.initialForm_eq_self_of_isWeightedHomogeneous
      (MvPolynomial.isWeightedHomogeneous_C w δ)
  have hLhom : IsIntegralWeightedHomogeneous w d L := by
    intro u hu
    have h := HC4.Polynomial.initialForm_isWeightedHomogeneous w d P hu
    change Finsupp.weight (standardTwoZeroTerminalWeight d) u = d at h
    have hweight : Finsupp.weight (standardTwoZeroTerminalWeight d) u =
        ((u 2 : ℤ) + (u 3 : ℤ)) * d := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [Fin.sum_univ_four, standardTwoZeroTerminalWeight, nsmul_eq_mul] <;> ring
      · intro i
        simp
    rw [hweight] at h
    change integralWeightedDegree (standardTwoZeroTerminalWeight d) u = d
    rw [integralWeightedDegree_standardTwoZero]
    exact h
  have hform := standardTwoZero_hasDoublingForm hd hLhom
  obtain ⟨A,B,hA,hB⟩ := standardTwoZeroDoublingForm_hasPlanarPair hform
  have hL : L = planarDoublingPotential A B := by
    unfold planarDoublingPotential
    rw [hA,hB]
    exact hform.1
  let J := HC4.planarJacobianDetPolynomial (standardPlanarPairMap A B)
  have hsquare : (rename standardZeroPairEmbedding J)^2 =
      (C δ : MvPolynomial (Fin 4) K) := by
    rw [← planarDoublingPotential_hessianDeterminant A B, ← hL]
    exact hLdet
  have hJsquare : J^2 = C δ := by
    apply MvPolynomial.rename_injective standardZeroPairEmbedding
      standardZeroPairEmbedding.injective
    simpa only [map_pow, rename_C] using hsquare
  have hJunit : IsUnit J := by
    apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
    rw [hJsquare]
    exact (isUnit_iff_ne_zero.mpr hδ).map (C : K →+* MvPolynomial (Fin 2) K)
  obtain ⟨c,hc,hJ⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hJunit
  have hk : HC4.HasNonzeroConstantPlanarJacobian (standardPlanarPairMap A B) :=
    ⟨c,hc.ne_zero,hJ⟩
  have hP : P = planarDoublingPotential A B + rename standardZeroPairEmbedding R₀ := by
    rw [← hL,hR₀]
    dsimp [R]
    ring
  rw [hP]
  exact referenceJC2_doubling_with_remainder_inverse hJC A B R₀ hk

/-- The complementary weight matching argument uses only a nonzero constant
Hessian determinant, not its normalization to one. -/
theorem zeroClock_has_complementWeightPermutation_nonzero
    (w : Fin 4 → ℤ) (m : ℤ) (P : MvPolynomial (Fin 4) K)
    (hcap : IsWeightLE w m P)
    (hclock : (Fintype.card (Fin 4) : ℤ) * m - 2 * (∑ i : Fin 4, w i) = 0)
    (δ : K) (hδ : δ ≠ 0) (hdet : hessianDeterminant P = C δ) :
    HasTerminalComplementWeightPermutation w m := by
  classical
  let L := initialForm w m P
  have hL : hessianDeterminant L = C δ := by
    change hessianDeterminant (initialForm w m P) = C δ
    rw [← initialForm_hessianDeterminant_eq_hessianDeterminant_initialForm w m P hcap,
      hclock, hdet]
    exact initialForm_eq_self_of_isWeightedHomogeneous (MvPolynomial.isWeightedHomogeneous_C w δ)
  let T := (hessian L).map (MvPolynomial.eval (0 : Fin 4 → K))
  have hT : T.det = δ := by
    change ((MvPolynomial.eval (0 : Fin 4 → K)).mapMatrix (hessian L)).det = δ
    rw [← RingHom.map_det, show (hessian L).det = C δ from hL, eval_C]
  obtain ⟨π, hπ⟩ := matrix4_det_ne_zero_exists_permutation_entries_ne_zero T
    (by rw [hT]; exact hδ)
  refine ⟨π, ?_⟩
  intro i
  by_contra hn
  apply hπ i
  change MvPolynomial.eval (0 : Fin 4 → K) (hessian L (π i) i) = 0
  have hh := hessian_entry_isWeightedHomogeneous
    (initialForm_isWeightedHomogeneous w m P) (π i) i
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hh.coeff_eq_zero 0 (by rw [map_zero]; omega)

set_option maxHeartbeats 8000000 in
/-- Every nonnegative zero-clock terminal has a polynomial inverse under
the ground-field polynomial-inverse JC2, with arbitrary nonzero constant
Hessian determinant. No ascent of JC2 to algebraic closures is used. -/
theorem referenceJC2_nonnegativeWeight_zeroClock_inverse
    (hJC : ReferenceJC K 2)
    (w : Fin 4 → ℤ) (hw : ∀ i, 0 ≤ w i) (m : ℤ) (hm : 0 < m)
    (P : MvPolynomial (Fin 4) K) (hcap : IsWeightLE w m P)
    (hclock : (Fintype.card (Fin 4) : ℤ) * m - 2 * (∑ i : Fin 4, w i) = 0)
    (δ : K) (hδ : δ ≠ 0) (hdet : hessianDeterminant P = C δ) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  classical
  let L := AlgebraicClosure K
  let e := algebraMap K L
  let Q := map e P
  have hδL : e δ ≠ 0 := by
    intro h
    exact hδ (e.injective (h.trans (map_zero e).symm))
  have hdetQ : hessianDeterminant Q = C (e δ) := by
    calc
      _ = (referenceJacobian (fun i => pderiv i Q)).det := (reference_gradient_det Q).symm
      _ = (referenceJacobian (fun i => map e (pderiv i P))).det := by
        simp only [Q, pderiv_map]
      _ = map e (referenceJacobian (fun i => pderiv i P)).det :=
        referenceJacobian_det_map (fun i => pderiv i P)
      _ = _ := by rw [reference_gradient_det, hdet, map_C]
  have hcapQ : IsWeightLE w m Q := by
    intro u hu
    exact hcap (support_map_subset e P hu)
  apply polynomial_inverse_of_geometric_injective (L := L) (fun i => pderiv i P)
  suffices hQ : Function.Injective (mvGradientMap Q) by
    intro x y hxy
    apply hQ
    funext i
    change eval x (pderiv i Q) = eval y (pderiv i Q)
    simpa only [Q, pderiv_map] using congrFun hxy i
  by_cases hz : ∃ a : Fin 4, w a = 0
  · obtain ⟨a, ha⟩ := hz
    by_cases hu : ∀ i, w i = 0 → i = a
    · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((e δ)⁻¹)
        (show 0 < (4 : ℕ) by decide)
      have hScaled : hessianDeterminant (C b * Q) = 1 := by
        rw [hessianDeterminant_C_mul, hdetQ, hb, ← map_mul,
          inv_mul_cancel₀ hδL, map_one]
      have hcapScaled : IsWeightLE w m (C b * Q) := by
        simpa only [zero_add] using
          (isWeightLE_of_isWeightedHomogeneous (MvPolynomial.isWeightedHomogeneous_C w b)).mul hcapQ
      have hi := gradient_injective_of_oneZeroWeight_zeroClock w hw m a ha hu
        (C b * Q) hcapScaled hclock hScaled
      intro x y hxy
      apply hi
      funext i
      change eval x (pderiv i (C b * Q)) = eval y (pderiv i (C b * Q))
      simp only [pderiv_C_mul, map_mul, eval_C]
      exact congrArg (fun t : L => b*t) (congrFun hxy i)
    · push_neg at hu
      obtain ⟨b, hb, hba⟩ := hu
      let s : Equiv.Perm (Fin 4) := Equiv.swap a 0
      let rho : Equiv.Perm (Fin 4) := s.trans (Equiv.swap (s b) 1)
      have hs0 : s a = 0 := Equiv.swap_apply_left _ _
      have hsb : s b ≠ 0 := by
        intro he
        exact hba (s.injective (he.trans hs0.symm))
      have hra : rho a = 0 := by
        change Equiv.swap (s b) 1 (s a) = 0
        rw [hs0, Equiv.swap_apply_of_ne_of_ne (Ne.symm hsb) (by decide : (0 : Fin 4) ≠ 1)]
      have hrb : rho b = 1 := by
        change Equiv.swap (s b) 1 (s b) = 1
        exact Equiv.swap_apply_left _ _
      let w' : Fin 4 → ℤ := fun i => w (rho.symm i)
      have hw0 : w' 0 = 0 := by
        change w (rho.symm 0) = 0
        rw [← hra, rho.symm_apply_apply, ha]
      have hw1 : w' 1 = 0 := by
        change w (rho.symm 1) = 0
        rw [← hrb, rho.symm_apply_apply, hb]
      let P' := rename rho P
      have hcap' : IsWeightLE w' m P' := terminal_isWeightLE_rename_perm w m P hcap rho
      have hclock' : (Fintype.card (Fin 4) : ℤ) * m - 2 * (∑ i : Fin 4, w' i) = 0 := by
        change (Fintype.card (Fin 4) : ℤ) * m - 2 * (∑ i : Fin 4, w (rho.symm i)) = 0
        rw [Equiv.sum_comp rho.symm w]
        exact hclock
      have hdet' : hessianDeterminant P' = C δ := by
        change hessianDeterminant (rename rho P) = C δ
        rw [hessianDeterminant_rename_perm, hdet, rename_C]
      have hperm := zeroClock_has_complementWeightPermutation_nonzero
        w' m P' hcap' hclock' δ hδ hdet'
      have h23 := complementPermutation_two_standard_zeros hm hperm hw0 hw1
      have he : w' = standardTwoZeroTerminalWeight m := by
        funext i
        fin_cases i <;> simp [hw0, hw1, h23.1, h23.2]
      rw [he] at hcap'
      obtain ⟨G,_,hleft⟩ := referenceJC2_twoZeroWeight_cap_inverse
        hJC m hm P' hcap' δ hδ hdet'
      have hi := injective_of_reference_left_inverse
        (fun i => map e (pderiv i P')) (fun j => map e (G j))
        (by
          intro i
          have hh := congrArg (map e) (hleft i)
          rw [map_bind₁,map_X] at hh
          exact hh)
      apply mvGradientMap_injective_of_rename_perm rho Q
      intro x y hxy
      apply hi
      funext i
      have hh := congrFun hxy i
      change eval x (pderiv i (rename rho Q)) =
        eval y (pderiv i (rename rho Q)) at hh
      have hmap : map e P' = rename rho Q := map_rename e rho P
      rw [← hmap, pderiv_map] at hh
      exact hh
  · have hpos (i : Fin 4) : 0 < w i := by
      have h := hw i
      by_contra hn
      exact hz ⟨i, by omega⟩
    exact gradient_injective_of_positiveWeight_zeroClock w hpos m Q hcapQ hclock hδL hdetQ

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.referenceJC2_twoZeroWeight_cap_inverse
#print axioms HC4.StatementAudit.zeroClock_has_complementWeightPermutation_nonzero
#print axioms HC4.StatementAudit.referenceJC2_nonnegativeWeight_zeroClock_inverse

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.referenceJC2_twoZeroWeight_cap_inverse,
      ``HC4.StatementAudit.zeroClock_has_complementWeightPermutation_nonzero,
      ``HC4.StatementAudit.referenceJC2_nonnegativeWeight_zeroClock_inverse] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"

namespace HC4.StatementAudit

open MvPolynomial
noncomputable section

/-- A differential coordinate with derivative one is transcendental over a
characteristic-zero coefficient field, even in a non-domain algebra. -/
theorem polynomial_aeval_injective_of_derivation_one
    {K R : Type*} [Field K] [CharZero K] [CommRing R] [Nontrivial R] [Algebra K R]
    (D : Derivation K R R) (t : R) (ht : D t = 1) :
    Function.Injective (Polynomial.aeval (R := K) t) := by
  classical
  have hzero : ∀ n : ℕ, ∀ p : Polynomial K, p.natDegree = n →
      Polynomial.aeval t p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn hp
      by_cases hz : p.natDegree = 0
      · have he : p = Polynomial.C (p.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hz
        rw [he, Polynomial.aeval_C] at hp
        have hc : p.coeff 0 = 0 :=
          (algebraMap K R).injective (hp.trans (map_zero _).symm)
        rw [he, hc, Polynomial.C_0]
      · have hd : Polynomial.aeval t p.derivative = 0 := by
          have hh := congrArg D hp
          simpa only [D.map_aeval, ht, smul_eq_mul, mul_one, map_zero] using hh
        have hlt : p.derivative.natDegree < n := by
          rw [← hn]
          exact Polynomial.natDegree_derivative_lt hz
        have hd0 := ih p.derivative.natDegree hlt p.derivative rfl hd
        exact (hz (Polynomial.derivative_eq_zero.mp hd0)).elim
  intro p q hpq
  apply sub_eq_zero.mp
  apply hzero (p-q).natDegree (p-q) rfl
  rw [map_sub, hpq, sub_self]

/-- An injective finitely presented algebra over the parameter line has
a prime over some ground-field point of the line. This is the specialization
step; the residue field need not be algebraically closed. -/
theorem exists_ground_parameter_prime_of_injective
    {K R : Type*} [Field K] [Infinite K] [CommRing R]
    (f : Polynomial K →+* R) (hf : Function.Injective f)
    (hfp : f.FinitePresentation) :
    ∃ (c : K) (p : PrimeSpectrum R),
      f (Polynomial.X - Polynomial.C c) ∈ p.asIdeal := by
  classical
  have hd : DenseRange (PrimeSpectrum.comap f) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
    intro x hx
    have hx0 : f x = 0 := hx
    have he : x = 0 := hf (hx0.trans (map_zero f).symm)
    rw [he]
    exact Ideal.zero_mem _
  have hmin : (⊥ : Ideal (Polynomial K)) ∈ minimalPrimes (Polynomial K) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    simp
  have hg : (⊥ : PrimeSpectrum (Polynomial K)) ∈ Set.range (PrimeSpectrum.comap f) :=
    (PrimeSpectrum.denseRange_comap_iff_minimalPrimes f).mp hd _ hmin
  obtain ⟨S,hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hfp)
  have hg' : (⊥ : PrimeSpectrum (Polynomial K)) ∈ S.toSet := by
    rw [hS]
    exact hg
  unfold PrimeSpectrum.ConstructibleSetData.toSet at hg'
  obtain ⟨T,hT⟩ := Set.mem_iUnion.mp hg'
  obtain ⟨hTm,hTg⟩ := Set.mem_iUnion.mp hT
  change (⊥ : PrimeSpectrum (Polynomial K)) ∈
    PrimeSpectrum.zeroLocus (Set.range T.g) \ PrimeSpectrum.zeroLocus {T.f} at hTg
  have hzero (j : Fin T.n) : T.g j = 0 := by
    have hh := (PrimeSpectrum.mem_zeroLocus _ _).mp hTg.1
      (show T.g j ∈ Set.range T.g from ⟨j,rfl⟩)
    change T.g j ∈ (⊥ : Ideal (Polynomial K)) at hh
    simpa using hh
  have hfn : T.f ≠ 0 := by
    intro he
    apply hTg.2
    rw [he]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (by simp)
  obtain ⟨c,hc⟩ : ∃ c : K, T.f.eval c ≠ 0 := by
    by_contra! hn
    apply hfn
    apply Polynomial.funext
    intro x
    simpa using hn x
  let p₀ : PrimeSpectrum (Polynomial K) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom c) (⊥ : PrimeSpectrum K)
  have hp₀ : p₀ ∈ T.toSet := by
    change p₀ ∈ PrimeSpectrum.zeroLocus (Set.range T.g) \
      PrimeSpectrum.zeroLocus {T.f}
    refine ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr ?_, ?_⟩
    · rintro _ ⟨j,rfl⟩
      rw [hzero]
      exact Ideal.zero_mem _
    · intro hh
      have hm := (PrimeSpectrum.mem_zeroLocus _ _).mp hh
        (show T.f ∈ ({T.f} : Set (Polynomial K)) from by simp)
      change Polynomial.evalRingHom c T.f ∈ (⊥ : Ideal K) at hm
      exact hc (Ideal.mem_bot.mp hm)
  have hp₀S : p₀ ∈ S.toSet := by
    unfold PrimeSpectrum.ConstructibleSetData.toSet
    exact Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨hTm,hp₀⟩⟩
  rw [hS] at hp₀S
  obtain ⟨p,hp⟩ := hp₀S
  refine ⟨c,p,?_⟩
  change Polynomial.X - Polynomial.C c ∈ (PrimeSpectrum.comap f p).asIdeal
  rw [hp]
  change Polynomial.evalRingHom c (Polynomial.X - Polynomial.C c) ∈ (⊥ : Ideal K)
  apply Ideal.mem_bot.mpr
  simp

/-- A derivation preserving the generators of an ideal preserves the
entire ideal. -/
theorem derivation_mem_span_of_generators
    {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (s : Set R)
    (hgen : ∀ r ∈ s, D r ∈ Ideal.span s) {r : R} (hr : r ∈ Ideal.span s) :
    D r ∈ Ideal.span s := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => simpa only [map_zero] using (Ideal.span s).zero_mem
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact (Ideal.span s).add_mem ihx ihy
  | smul a x hx ih =>
    change D (a*x) ∈ Ideal.span s
    rw [D.leibniz]
    simp only [smul_eq_mul]
    exact (Ideal.span s).add_mem ((Ideal.span s).mul_mem_left a ih)
      (by rw [mul_comm]; exact (Ideal.span s).mul_mem_left _ hx)

/-- Descend a derivation to a polynomial-relation quotient when it
preserves the generating relations. -/
theorem exists_quotient_derivation_of_span_stable
    {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (s : Set R)
    (hgen : ∀ r ∈ s, D r ∈ Ideal.span s) :
    ∃ D' : Derivation K (R ⧸ Ideal.span s) (R ⧸ Ideal.span s),
      ∀ r : R, D' (Ideal.Quotient.mk (Ideal.span s) r) =
        Ideal.Quotient.mk (Ideal.span s) (D r) := by
  let f := Ideal.Quotient.mkₐ K (Ideal.span s)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hstable : ∀ x, f x = 0 → f (D x) = 0 := by
    intro x hx
    change Ideal.Quotient.mk (Ideal.span s) x = 0 at hx
    change Ideal.Quotient.mk (Ideal.span s) (D x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    exact derivation_mem_span_of_generators D s hgen hx
  refine ⟨Derivation.liftOfSurjective hf (d := D) hstable, ?_⟩
  intro r
  exact Derivation.liftOfSurjective_apply hf hstable r

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.polynomial_aeval_injective_of_derivation_one
#print axioms HC4.StatementAudit.exists_ground_parameter_prime_of_injective
#print axioms HC4.StatementAudit.derivation_mem_span_of_generators
#print axioms HC4.StatementAudit.exists_quotient_derivation_of_span_stable

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.polynomial_aeval_injective_of_derivation_one,
      ``HC4.StatementAudit.exists_ground_parameter_prime_of_injective,
      ``HC4.StatementAudit.derivation_mem_span_of_generators,
      ``HC4.StatementAudit.exists_quotient_derivation_of_span_stable] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"

namespace HC4.StatementAudit

open MvPolynomial
open scoped Matrix
noncomputable section

/-- Specializing the parameter in a polynomial family preserves the
relative Jacobian, including the unit condition. -/
theorem parameter_slice_jacobian_isUnit
    {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Option (Fin n)) K)
    (hJ : IsUnit (Matrix.of (fun i j : Fin n => pderiv (some j) (F i))).det)
    (c : K) :
    IsUnit (referenceJacobian (fun i =>
      aeval (fun | none => C c | some j => X j) (F i))).det := by
  classical
  let E : MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (fun | none => C c | some j => X j)
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) K) :=
    Matrix.of fun i j => pderiv (some j) (F i)
  have hD (j : Fin n) (f : MvPolynomial (Option (Fin n)) K) :
      pderiv j (E f) = E (pderiv (some j) f) := by
    dsimp only [E]
    rw [HC4.Polynomial.RankThreeCubic.derivation_aeval, Fintype.sum_option]
    simp [pderiv_X, Pi.single_apply, mul_ite]
  have hm : referenceJacobian (fun i => E (F i)) =
      (E.toRingHom.mapMatrix J).transpose := by
    apply Matrix.ext
    intro i j
    change pderiv i (E (F j)) = E (pderiv (some i) (F j))
    exact hD i (F j)
  change IsUnit (referenceJacobian (fun i => E (F i))).det
  rw [hm, Matrix.det_transpose, ← E.toRingHom.map_det]
  exact hJ.map E.toRingHom

/-- Evaluation of a polynomial family at a specified parameter and input.
A named map keeps the same evaluator throughout the specialization proof. -/
def parameterFamilyEval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (F : Fin n → MvPolynomial (Option (Fin n)) K) (t : L)
    (x : Fin n → L) : Fin n → L :=
  fun i => aeval (fun j => j.elim t x) (F i)

set_option maxHeartbeats 8000000 in
/-- Ground-field JC implies that every fibre, including at a parameter
in an arbitrary extension field, of a polynomial family with unit
relative Jacobian is injective. The proof uses differential stability
of the collision ideal and Chevalley specialization, not algebraic
ascent of the conjecture. -/
theorem parameter_family_geometric_injective
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    {n : ℕ} (hJC : ReferenceJC K n)
    (F : Fin n → MvPolynomial (Option (Fin n)) K)
    (hJ : IsUnit (Matrix.of (fun i j : Fin n => pderiv (some j) (F i))).det)
    (t : L) :
    Function.Injective (parameterFamilyEval F t) := by
  classical
  unfold parameterFamilyEval
  intro u v huv
  by_contra hne
  have hk : ∃ k : Fin n, u k ≠ v k := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨k,hk⟩ := hk
  let V := Option (Option (Fin n ⊕ Fin n))
  let R := MvPolynomial V K
  let uv : Fin n → V := fun i => some (some (.inl i))
  let vv : Fin n → V := fun i => some (some (.inr i))
  let z : V := some none
  let U : Option (Fin n) → R := fun | none => X none | some i => X (uv i)
  let W : Option (Fin n) → R := fun | none => X none | some i => X (vv i)
  let rel : Fin n → R := fun i => aeval U (F i) - aeval W (F i)
  let sep : R := X z * (X (uv k) - X (vv k)) - 1
  let s : Set R := Set.range rel ∪ {sep}
  let I : Ideal R := Ideal.span s
  let B := R ⧸ I
  let q : R →ₐ[K] B := Ideal.Quotient.mkₐ K I
  -- The given geometric collision witnesses that the collision algebra is nonzero.
  let e : V → L := fun
    | none => t
    | some none => (u k - v k)⁻¹
    | some (some (.inl i)) => u i
    | some (some (.inr i)) => v i
  let E : R →ₐ[K] L := aeval e
  have hEX (i : V) : E (X i) = e i := MvPolynomial.aeval_X e i
  have hEU : E.comp (aeval U) = aeval (fun i => i.elim t u) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    cases i with
    | none => exact hEX none
    | some i => exact hEX (uv i)
  have hEW : E.comp (aeval W) = aeval (fun i => i.elim t v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    cases i with
    | none => exact hEX none
    | some i => exact hEX (vv i)
  have hI : I ≤ RingHom.ker E.toRingHom := by
    apply Ideal.span_le.mpr
    intro r hr
    rcases hr with ⟨i,rfl⟩ | hr
    · change E (rel i) = 0
      change E (aeval U (F i) - aeval W (F i)) = 0
      rw [map_sub, ← AlgHom.comp_apply, hEU, ← AlgHom.comp_apply, hEW]
      exact sub_eq_zero.mpr (congrFun huv i)
    · have he : r = sep := hr
      subst r
      change E (X z * (X (uv k) - X (vv k)) - 1) = 0
      rw [map_sub, map_mul, map_sub, map_one, hEX, hEX, hEX]
      change (u k - v k)⁻¹ * (u k - v k) - 1 = 0
      exact sub_eq_zero.mpr (inv_mul_cancel₀ (sub_ne_zero.mpr hk))
  have hItop : I ≠ ⊤ := by
    intro he
    have h := hI (show (1 : R) ∈ I by simp [he])
    change E 1 = 0 at h
    rw [map_one] at h
    exact (one_ne_zero (α := L)) h
  letI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hItop
  -- Assign velocities preserving both the collision equations and the inverse difference.
  let J : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => aeval W (pderiv (some j) (F i))
  have hJu : IsUnit J.det := by
    let J₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) K) :=
      Matrix.of fun i j => pderiv (some j) (F i)
    let Wa : MvPolynomial (Option (Fin n)) K →ₐ[K] R := aeval W
    have hm : J = Wa.toRingHom.mapMatrix J₀ := by apply Matrix.ext; intro i j; rfl
    rw [hm, ← Wa.toRingHom.map_det]
    exact hJ.map Wa.toRingHom
  let b : Fin n → R := fun i =>
    aeval U (pderiv none (F i)) - aeval W (pderiv none (F i))
  let vel : Fin n → R := J⁻¹ *ᵥ b
  have hv : J *ᵥ vel = b := by
    dsimp only [vel]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJu, Matrix.one_mulVec]
  let dir : V → R := fun
    | none => 1
    | some none => X z ^ 2 * vel k
    | some (some (.inl _)) => 0
    | some (some (.inr j)) => vel j
  let D : Derivation K R R := MvPolynomial.mkDerivation K dir
  have hDX (i : V) : D (X i) = dir i := MvPolynomial.mkDerivation_X _ _ _
  have hDU (f : MvPolynomial (Option (Fin n)) K) :
      D (aeval U f) = aeval U (pderiv none f) := by
    rw [HC4.Polynomial.RankThreeCubic.derivation_aeval, Fintype.sum_option]
    simp [U, uv, hDX, dir]
  have hDW (f : MvPolynomial (Option (Fin n)) K) :
      D (aeval W f) = aeval W (pderiv none f) +
        ∑ j, aeval W (pderiv (some j) f) * vel j := by
    rw [HC4.Polynomial.RankThreeCubic.derivation_aeval, Fintype.sum_option]
    simp [W, vv, hDX, dir]
  have hDrel (i : Fin n) : D (rel i) = 0 := by
    dsimp only [rel]
    rw [map_sub, hDU, hDW]
    have hi := congrFun hv i
    change (∑ j, aeval W (pderiv (some j) (F i)) * vel j) =
      aeval U (pderiv none (F i)) - aeval W (pderiv none (F i)) at hi
    rw [hi]
    ring
  have hDsep : D sep = (X z * vel k) * sep := by
    dsimp only [sep]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      sub_zero, hDX, z, uv, vv, dir]
    ring
  have hgen : ∀ r ∈ s, D r ∈ Ideal.span s := by
    intro r hr
    rcases hr with ⟨i,rfl⟩ | hr
    · rw [hDrel]
      exact Ideal.zero_mem _
    · have he : r = sep := hr
      subst r
      rw [hDsep]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
  obtain ⟨D',hD'⟩ := exists_quotient_derivation_of_span_stable D s hgen
  let tB : B := q (X none)
  have htB : D' tB = 1 := by
    change D' (Ideal.Quotient.mk I (X none)) = 1
    rw [hD' (X none), hDX]
    exact map_one _
  let f : Polynomial K →+* B := (Polynomial.aeval tB).toRingHom
  have hf : Function.Injective f := polynomial_aeval_injective_of_derivation_one D' tB htB
  have hcomp : f.comp Polynomial.C = algebraMap K B := by
    ext a
    exact Polynomial.aeval_C tB a
  have hft : f.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := Polynomial.C)
    rw [hcomp]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfp : f.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  obtain ⟨c,p,hp⟩ := exists_ground_parameter_prime_of_injective f hf hfp
  -- Specialize in the fraction field of the prime quotient, not necessarily K itself.
  letI : p.asIdeal.IsPrime := p.isPrime
  let A := B ⧸ p.asIdeal
  let M := FractionRing A
  let g : B →ₐ[K] M :=
    (IsScalarTower.toAlgHom K A M).comp (Ideal.Quotient.mkₐ K p.asIdeal)
  let h : R →ₐ[K] M := g.comp q
  have hgt : g tB = algebraMap K M c := by
    have hzero : g (f (Polynomial.X - Polynomial.C c)) = 0 := by
      change algebraMap A M (Ideal.Quotient.mk p.asIdeal
        (f (Polynomial.X - Polynomial.C c))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    change g (Polynomial.aeval tB (Polynomial.X - Polynomial.C c)) = 0 at hzero
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, g.commutes] at hzero
    exact sub_eq_zero.mp hzero
  have hkill (r : R) (hr : r ∈ s) : h r = 0 := by
    change g (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr), map_zero]
  let x : Fin n → M := fun i => h (X (uv i))
  let y : Fin n → M := fun i => h (X (vv i))
  have hxy : x ≠ y := by
    intro he
    have hh := hkill sep (Or.inr rfl)
    change h (X z * (X (uv k) - X (vv k)) - 1) = 0 at hh
    rw [map_sub, map_mul, map_sub, map_one] at hh
    change h (X z) * (x k - y k) - 1 = 0 at hh
    rw [he, sub_self, mul_zero, zero_sub, neg_eq_zero] at hh
    exact one_ne_zero hh
  let S : MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (fun | none => C c | some i => X i)
  have hU' : h.comp (aeval U) = (aeval x).comp S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => simpa [U, S, h, tB] using hgt
    | some i => simp [U, S, x]
  have hW' : h.comp (aeval W) = (aeval y).comp S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => simpa [W, S, h, tB] using hgt
    | some i => simp [W, S, y]
  have hEq (i : Fin n) : aeval x (S (F i)) = aeval y (S (F i)) := by
    have hh := hkill (rel i) (Or.inl ⟨i,rfl⟩)
    change h (aeval U (F i) - aeval W (F i)) = 0 at hh
    rw [map_sub, ← AlgHom.comp_apply, hU', ← AlgHom.comp_apply, hW',
      AlgHom.comp_apply, AlgHom.comp_apply] at hh
    exact sub_eq_zero.mp hh
  have hi := referenceJC_geometric_injective (L := M) hJC
    (fun i => S (F i)) (parameter_slice_jacobian_isUnit F hJ c)
  apply hxy
  apply hi
  funext i
  change eval x (map (algebraMap K M) (S (F i))) =
    eval y (map (algebraMap K M) (S (F i)))
  rw [eval_map, eval_map]
  exact hEq i

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.parameter_slice_jacobian_isUnit
#print axioms HC4.StatementAudit.parameter_family_geometric_injective

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.parameter_slice_jacobian_isUnit,
      ``HC4.StatementAudit.parameter_family_geometric_injective] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"

namespace HC4.StatementAudit

open MvPolynomial HC4.Newton HC4.Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- A standard split row and unit Hessian determinant force both the
partner entry and the middle two-by-two determinant to be units.
No determinant normalization is needed. -/
theorem splitRow_standard_cross_unit
    {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin 4) K) (hdet : IsUnit (hessianDeterminant P))
    (hrow : ∀ i : Fin 4, i ≠ 0 → hessian P 3 i = 0) :
    ∃ a : K, a ≠ 0 ∧ hessian P 3 0 = C a ∧
      IsUnit (hessian P 1 1 * hessian P 2 2 - hessian P 1 2 * hessian P 2 1) := by
  classical
  let H := hessian P
  have hs (i j : Fin 4) : H i j = H j i := pderiv_comm_backport j i P
  have hr1 : H 3 1 = 0 := hrow 1 (by decide)
  have hr2 : H 3 2 = 0 := hrow 2 (by decide)
  have hr3 : H 3 3 = 0 := hrow 3 (by decide)
  have hc1 : H 1 3 = 0 := (hs 1 3).trans hr1
  have hc2 : H 2 3 = 0 := (hs 2 3).trans hr2
  have h03 : H 0 3 = H 3 0 := hs 0 3
  have hmatrix : H = !![H 0 0, H 0 1, H 0 2, H 3 0;
      H 1 0, H 1 1, H 1 2, 0;
      H 2 0, H 2 1, H 2 2, 0;
      H 3 0, 0, 0, 0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h03,hr1,hr2,hr3,hc1,hc2]
  have hD : H.det = -(H 3 0)^2 * (H 1 1 * H 2 2 - H 1 2 * H 2 1) := by
    calc
      H.det = (!![H 0 0, H 0 1, H 0 2, H 3 0;
        H 1 0, H 1 1, H 1 2, 0;
        H 2 0, H 2 1, H 2 2, 0;
        H 3 0, 0, 0, 0]).det := congrArg Matrix.det hmatrix
      _ = _ := by
        rw [Matrix.det_succ_row_zero]
        simp only [Fin.sum_univ_four]
        simp [Matrix.det_fin_three, Fin.succAbove]
        ring

  obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp hdet
  change 1 = H.det * r at hr
  rw [hD] at hr
  have hu : IsUnit (H 3 0) := isUnit_iff_dvd_one.mpr
    ⟨-(H 3 0) * (H 1 1 * H 2 2 - H 1 2 * H 2 1) * r,
      by rw [hr]; ring⟩
  obtain ⟨a,ha,hA⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  refine ⟨a,ha.ne_zero,hA,?_⟩
  apply isUnit_iff_dvd_one.mpr
  refine ⟨-(H 3 0)^2 * r,?_⟩
  change 1 = (H 1 1 * H 2 2 - H 1 2 * H 2 1) * (-(H 3 0)^2 * r)
  rw [hr]
  ring

/-- Once the two-dimensional fibres are injective, a standard split row
with a nonzero constant partner gives injectivity of the whole gradient. -/
theorem gradient_injective_of_splitRow_standard_of_fibres
    {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin 4) K) (a : K) (ha0 : a ≠ 0)
    (hrow : ∀ i : Fin 4, i ≠ 0 → hessian P 3 i = 0)
    (hA : hessian P 3 0 = C a)
    (hF : ∀ c : K, Function.Injective (HC4.planarPolynomialMapEval
      (![splitRowSlice c (pderiv 1 P), splitRowSlice c (pderiv 2 P)] :
        HC4.PlanarPolynomialMap K))) :
    Function.Injective (mvGradientMap P) := by
  classical
  let H := hessian P
  have hs (i j : Fin 4) : H i j = H j i := pderiv_comm_backport j i P
  have hc1 : H 1 3 = 0 := (hs 1 3).trans (hrow 1 (by decide))
  have hc2 : H 2 3 = 0 := (hs 2 3).trans (hrow 2 (by decide))
  have h03 : H 0 3 = C a := (hs 0 3).trans hA
  have hlin (j k : Fin 4) (h : ∀ i, hessian P j i = if i = k then MvPolynomial.C a else 0) :
      ∃ b : K, pderiv j P = MvPolynomial.C a * X k + MvPolynomial.C b := by
    let r := pderiv j P - MvPolynomial.C a * X k
    have hr (i : Fin 4) : pderiv i r = 0 := by
      change pderiv i (pderiv j P - MvPolynomial.C a * X k) = 0
      rw [map_sub, MvPolynomial.pderiv_C_mul, ← hessian_apply, h i]
      by_cases hi : i = k
      · subst i
        simp
      · rw [if_neg hi, pderiv_X_of_ne (Ne.symm hi), mul_zero, sub_zero]
    have he := extremal_eq_C_of_all_pderiv_zero r hr
    refine ⟨coeff 0 r, ?_⟩
    change pderiv j P - MvPolynomial.C a * X k = _ at he
    linear_combination he
  obtain ⟨b,hb⟩ := hlin 3 0 (by
    intro i
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl]
      exact hA
    · rw [if_neg hi]
      exact hrow i hi)
  intro x y hxy
  have hbase : x 0 = y 0 := by
    have he := congrFun hxy 3
    change MvPolynomial.eval x (pderiv 3 P) = MvPolynomial.eval y (pderiv 3 P) at he
    rw [hb] at he
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at he
    exact mul_left_cancel₀ ha0 (add_right_cancel he)
  let E := splitRowSlice (x 0)
  let G : HC4.PlanarPolynomialMap K := ![E (pderiv 1 P), E (pderiv 2 P)]
  let px : Fin 2 → K := ![x 1,x 2]
  let py : Fin 2 → K := ![y 1,y 2]
  have heval (z : Fin 4 → K) (hz : z 0 = x 0) (i : Fin 4)
      (hi : pderiv 3 (pderiv i P) = 0) :
      MvPolynomial.eval (![z 1,z 2] : Fin 2 → K) (E (pderiv i P)) =
        MvPolynomial.eval z (pderiv i P) := by
    change MvPolynomial.eval _ (splitRowSlice (x 0) (pderiv i P)) = _
    rw [splitRowSlice_eval]
    apply extremal_eval_eq_of_pderiv_zero _ 3 hi
    intro j hj
    fin_cases j
    · change x 0 = z 0
      exact hz.symm
    · rfl
    · rfl
    · exact (hj rfl).elim
  have hpair : px = py := by
    apply hF (x 0)
    funext i
    fin_cases i
    · change MvPolynomial.eval px (E (pderiv 1 P)) =
        MvPolynomial.eval py (E (pderiv 1 P))
      rw [heval x rfl 1 hc1, heval y hbase.symm 1 hc1]
      exact congrFun hxy 1
    · change MvPolynomial.eval px (E (pderiv 2 P)) =
        MvPolynomial.eval py (E (pderiv 2 P))
      rw [heval x rfl 2 hc2, heval y hbase.symm 2 hc2]
      exact congrFun hxy 2
  have hx1 : x 1 = y 1 := congrFun hpair 0
  have hx2 : x 2 = y 2 := congrFun hpair 1
  let R := pderiv 0 P - MvPolynomial.C a * X 3
  have hR : pderiv 3 R = 0 := by
    change pderiv 3 (pderiv 0 P - MvPolynomial.C a * X 3) = 0
    rw [map_sub, MvPolynomial.pderiv_C_mul, pderiv_X_self, mul_one]
    change H 0 3 - MvPolynomial.C a = 0
    rw [h03, sub_self]
  have hReq := extremal_eval_eq_of_pderiv_zero R 3 hR x y (by
    intro i hi
    fin_cases i
    · exact hbase
    · exact hx1
    · exact hx2
    · exact (hi rfl).elim)
  have he := congrFun hxy 0
  change MvPolynomial.eval x (pderiv 0 P) = MvPolynomial.eval y (pderiv 0 P) at he
  change MvPolynomial.eval x (pderiv 0 P - MvPolynomial.C a * X 3) =
    MvPolynomial.eval y (pderiv 0 P - MvPolynomial.C a * X 3) at hReq
  simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hReq
  rw [he] at hReq
  have hprod : a * x 3 = a * y 3 := by linear_combination -hReq
  have hx3 : x 3 = y 3 := mul_left_cancel₀ ha0 hprod
  funext i
  fin_cases i <;> assumption


set_option maxHeartbeats 8000000 in
/-- Geometric injectivity of a standard split row in an abstract field
extension, assuming JC2 only over the coefficient field. -/
theorem gradient_geometric_injective_of_splitRow_standard
    {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    (hJC : ReferenceJC K 2)
    (P : MvPolynomial (Fin 4) K) (hdet : IsUnit (hessianDeterminant P))
    (hrow : ∀ i : Fin 4, i ≠ 0 → hessian P 3 i = 0) :
    Function.Injective (mvGradientMap (map (algebraMap K L) P)) := by
  classical
  obtain ⟨a,ha,hA,hcross⟩ := splitRow_standard_cross_unit P hdet hrow
  let E : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Option (Fin 2)) K :=
    aeval ![X none, X (some 0), X (some 1), 0]
  let F : Fin 2 → MvPolynomial (Option (Fin 2)) K :=
    ![E (pderiv 1 P), E (pderiv 2 P)]
  have hD0 (f : MvPolynomial (Fin 4) K) :
      pderiv (some 0) (E f) = E (pderiv 1 f) := by
    dsimp only [E]
    rw [RankThreeCubic.derivation_aeval, Fin.sum_univ_four]
    simp [pderiv_X_of_ne]
  have hD1 (f : MvPolynomial (Fin 4) K) :
      pderiv (some 1) (E f) = E (pderiv 2 f) := by
    dsimp only [E]
    rw [RankThreeCubic.derivation_aeval, Fin.sum_univ_four]
    simp [pderiv_X_of_ne]
  have hJ : IsUnit (Matrix.of (fun i j : Fin 2 => pderiv (some j) (F i))).det := by
    rw [Matrix.det_fin_two]
    change IsUnit (pderiv (some 0) (E (pderiv 1 P)) *
      pderiv (some 1) (E (pderiv 2 P)) -
      pderiv (some 1) (E (pderiv 1 P)) * pderiv (some 0) (E (pderiv 2 P)))
    rw [hD0,hD1,hD1,hD0,← map_mul,← map_mul,← map_sub]
    exact hcross.map E
  let e := algebraMap K (L)
  let Q := map e P
  have haL : e a ≠ 0 := by
    intro h
    exact ha (e.injective (h.trans (map_zero e).symm))
  have hrowL (i : Fin 4) (hi : i ≠ 0) : hessian Q 3 i = 0 := by
    change pderiv i (pderiv 3 (map e P)) = 0
    rw [pderiv_map,pderiv_map,← hessian_apply,hrow i hi,map_zero]
  have hAL : hessian Q 3 0 = C (e a) := by
    change pderiv 0 (pderiv 3 (map e P)) = _
    rw [pderiv_map,pderiv_map,← hessian_apply,hA,map_C]
  have heval (c : L) (x : Fin 2 → L) (f : MvPolynomial (Fin 4) K) :
      aeval (fun i => i.elim c x) (E f) =
        eval x (splitRowSlice c (map e f)) := by
    rw [splitRowSlice_eval, eval_map]
    let l : MvPolynomial (Option (Fin 2)) K →ₐ[K] L :=
      aeval (fun i => i.elim c x)
    have he : l.comp E = aeval (![c,x 0,x 1,0] : Fin 4 → L) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [l, E]
    exact AlgHom.congr_fun he f
  have hevalF (c : L) (x : Fin 2 → L) :
      parameterFamilyEval F c x =
        HC4.planarPolynomialMapEval
          (![splitRowSlice c (pderiv 1 Q), splitRowSlice c (pderiv 2 Q)] :
            HC4.PlanarPolynomialMap (L)) x := by
    unfold parameterFamilyEval
    funext i
    fin_cases i
    · change aeval (fun i => i.elim c x) (E (pderiv 1 P)) =
        eval x (splitRowSlice c (pderiv 1 Q))
      simpa only [Q, pderiv_map] using heval c x (pderiv 1 P)
    · change aeval (fun i => i.elim c x) (E (pderiv 2 P)) =
        eval x (splitRowSlice c (pderiv 2 Q))
      simpa only [Q, pderiv_map] using heval c x (pderiv 2 P)
  have hQ : Function.Injective (mvGradientMap Q) := by
    apply gradient_injective_of_splitRow_standard_of_fibres Q (e a) haL hrowL hAL
    intro c x y hxy
    have hfam : Function.Injective (parameterFamilyEval F c) :=
      parameter_family_geometric_injective (K := K) (L := L) hJC F hJ c
    exact hfam ((hevalF c x).trans (hxy.trans (hevalF c y).symm))
  exact hQ

/-- A standard full-source split row yields a polynomial inverse under
JC2 over the coefficient field itself, for every nonzero constant
Hessian determinant. -/
theorem referenceJC2_splitRow_standard_inverse
    {K : Type*} [Field K] [CharZero K]
    (hJC : ReferenceJC K 2)
    (P : MvPolynomial (Fin 4) K) (hdet : IsUnit (hessianDeterminant P))
    (hrow : ∀ i : Fin 4, i ≠ 0 → hessian P 3 i = 0) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  apply polynomial_inverse_of_geometric_injective (L := AlgebraicClosure K) (fun i => pderiv i P)
  intro x y hxy
  apply gradient_geometric_injective_of_splitRow_standard (L := AlgebraicClosure K) hJC P hdet hrow
  funext i
  change eval x (pderiv i (map (algebraMap K (AlgebraicClosure K)) P)) =
    eval y (pderiv i (map (algebraMap K (AlgebraicClosure K)) P))
  simpa only [pderiv_map] using congrFun hxy i

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.splitRow_standard_cross_unit
#print axioms HC4.StatementAudit.gradient_injective_of_splitRow_standard_of_fibres
#print axioms HC4.StatementAudit.gradient_geometric_injective_of_splitRow_standard
#print axioms HC4.StatementAudit.referenceJC2_splitRow_standard_inverse

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.splitRow_standard_cross_unit,
      ``HC4.StatementAudit.gradient_injective_of_splitRow_standard_of_fibres,
      ``HC4.StatementAudit.gradient_geometric_injective_of_splitRow_standard,
      ``HC4.StatementAudit.referenceJC2_splitRow_standard_inverse] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"

namespace HC4.StatementAudit

open MvPolynomial HC4.Newton HC4.Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- Permutation transport for the arbitrary-determinant split-row
polynomial inverse theorem. -/
theorem referenceJC2_splitRow_inverse
    {K : Type*} [Field K] [CharZero K]
    (hJC : ReferenceJC K 2)
    (P : MvPolynomial (Fin 4) K) (hdet : IsUnit (hessianDeterminant P))
    (j k : Fin 4) (hjk : j ≠ k)
    (hrow : ∀ i : Fin 4, i ≠ k → hessian P j i = 0) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  classical
  let s : Equiv.Perm (Fin 4) := Equiv.swap k 0
  let rho : Equiv.Perm (Fin 4) := s.trans (Equiv.swap (s j) 3)
  have hs0 : s k = 0 := Equiv.swap_apply_left _ _
  have hsj : s j ≠ 0 := by
    intro h
    exact hjk (s.injective (h.trans hs0.symm))
  have hk : rho k = 0 := by
    change Equiv.swap (s j) 3 (s k) = 0
    rw [hs0, Equiv.swap_apply_of_ne_of_ne (Ne.symm hsj) (by decide : (0 : Fin 4) ≠ 3)]
  have hj : rho j = 3 := by
    change Equiv.swap (s j) 3 (s j) = 3
    exact Equiv.swap_apply_left _ _
  have hk' : rho.symm 0 = k := by rw [← hk, rho.symm_apply_apply]
  have hj' : rho.symm 3 = j := by rw [← hj, rho.symm_apply_apply]

  let P' := rename rho P
  have hd' : IsUnit (hessianDeterminant P') := by
    change IsUnit (hessianDeterminant (rename rho P))
    rw [hessianDeterminant_rename_perm]
    exact hdet.map (rename rho)
  have hr' : ∀ i : Fin 4, i ≠ 0 → hessian P' 3 i = 0 := by
    intro i hi
    change hessian (rename rho P) 3 i = 0
    rw [hessian_rename_perm]
    change rename rho (hessian P (rho.symm 3) (rho.symm i)) = 0
    rw [hj']
    have hne : rho.symm i ≠ k := by
      intro he
      exact hi (rho.symm.injective (he.trans hk'.symm))
    rw [hrow _ hne, map_zero]
  obtain ⟨G,_,hleft⟩ := referenceJC2_splitRow_standard_inverse hJC P' hd' hr'
  let L := AlgebraicClosure K
  let e := algebraMap K L
  let Q := map e P
  have hi := injective_of_reference_left_inverse
    (fun i => map e (pderiv i P')) (fun j => map e (G j))
    (by
      intro i
      have hh := congrArg (map e) (hleft i)
      rw [map_bind₁,map_X] at hh
      exact hh)
  apply polynomial_inverse_of_geometric_injective (L := L) (fun i => pderiv i P)
  suffices hQ : Function.Injective (mvGradientMap Q) by
    intro x y hxy
    apply hQ
    funext i
    change eval x (pderiv i Q) = eval y (pderiv i Q)
    simpa only [Q,pderiv_map] using congrFun hxy i
  apply mvGradientMap_injective_of_rename_perm rho Q
  intro x y hxy
  apply hi
  funext i
  have hh := congrFun hxy i
  change eval x (pderiv i (rename rho Q)) =
    eval y (pderiv i (rename rho Q)) at hh
  have hmap : map e P' = rename rho Q := map_rename e rho P
  rw [← hmap,pderiv_map] at hh
  exact hh

/-- Coefficient extension commutes with a ground-field linear chart. -/
theorem map_weightedLinearSubstitution_ground
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : Matrix (Fin 4) (Fin 4) K) (P : MvPolynomial (Fin 4) K) :
    map (algebraMap K L) (weightedLinearSubstitution M P) =
      weightedLinearSubstitution (M.map (algebraMap K L)) (map (algebraMap K L) P) := by
  classical
  unfold weightedLinearSubstitution
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [map_sum, map_mul, map_C, map_X]

/-- A polynomial inverse in an invertible determinant-one linear chart
gives a polynomial inverse in the original coordinates. -/
theorem polynomial_gradient_inverse_of_detOne_chart
    {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K) (hM : M.det = 1)
    (P : MvPolynomial (Fin 4) K)
    (G : Fin 4 → MvPolynomial (Fin 4) K)
    (hleft : ∀ i, bind₁ (fun j => pderiv j (weightedLinearSubstitution M P)) (G i) = X i) :
    ∃ H : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ H (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (H i) = X i) := by
  classical
  let L := AlgebraicClosure K
  let e := algebraMap K L
  let N := M.map e
  let Q := map e P
  have hN : N.det = 1 := by
    change (e.mapMatrix M).det = 1
    rw [← e.map_det,hM,map_one]
  have hi := injective_of_reference_left_inverse
    (fun i => map e (pderiv i (weightedLinearSubstitution M P)))
    (fun j => map e (G j))
    (by
      intro i
      have hh := congrArg (map e) (hleft i)
      rw [map_bind₁,map_X] at hh
      exact hh)
  have hMap : map e (weightedLinearSubstitution M P) =
      weightedLinearSubstitution N Q := map_weightedLinearSubstitution_ground M P
  have hNQ : Function.Injective (mvGradientMap (weightedLinearSubstitution N Q)) := by
    intro x y hxy
    apply hi
    funext i
    have hh := congrFun hxy i
    change eval x (pderiv i (weightedLinearSubstitution N Q)) =
      eval y (pderiv i (weightedLinearSubstitution N Q)) at hh
    rw [← hMap,pderiv_map] at hh
    exact hh
  have hQ := (weightedLinearSubstitution_gradient_injective_iff N hN Q).mp hNQ
  apply polynomial_inverse_of_geometric_injective (L := L) (fun i => pderiv i P)
  intro x y hxy
  apply hQ
  funext i
  change eval x (pderiv i Q) = eval y (pderiv i Q)
  simpa only [Q,pderiv_map] using congrFun hxy i

set_option maxHeartbeats 4000000 in
/-- The forward determinant-one polynomial-inverse implication over an
arbitrary characteristic-zero field, assuming JC2 only over that field.
The remaining determinant-normalization issue belongs exclusively to
the structural chart classification for general constant determinant. -/
theorem referenceJC2_detOne_HC4_inverse
    {K : Type*} [Field K] [CharZero K]
    (hJC : ReferenceJC K 2)
    (P : MvPolynomial (Fin 4) K) (hdet : hessianDeterminant P = 1) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  classical
  obtain ⟨M,hM,hshape⟩ := exists_zeroClock_or_splitRow_chart P hdet
  let Q := weightedLinearSubstitution M P
  have hdetQ : hessianDeterminant Q = 1 := by
    change hessianDeterminant (weightedLinearSubstitution M P) = 1
    rw [weightedLinearSubstitution_det M hM,hdet,map_one]
  have hI : ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i Q) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j Q) (G i) = X i) := by
    rcases hshape with ⟨w,m,hw,hm,hcap,hclock⟩ | ⟨i,s,his,hrow⟩
    · apply referenceJC2_nonnegativeWeight_zeroClock_inverse hJC w hw m hm Q hcap hclock 1 one_ne_zero
      rw [hdetQ,map_one]
    · apply referenceJC2_splitRow_inverse hJC Q _ i s his hrow
      rw [hdetQ]
      exact isUnit_one
  obtain ⟨G,_,hleft⟩ := hI
  exact polynomial_gradient_inverse_of_detOne_chart M hM P G hleft

end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.referenceJC2_splitRow_inverse
#print axioms HC4.StatementAudit.map_weightedLinearSubstitution_ground
#print axioms HC4.StatementAudit.polynomial_gradient_inverse_of_detOne_chart
#print axioms HC4.StatementAudit.referenceJC2_detOne_HC4_inverse

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.referenceJC2_splitRow_inverse,
      ``HC4.StatementAudit.map_weightedLinearSubstitution_ground,
      ``HC4.StatementAudit.polynomial_gradient_inverse_of_detOne_chart,
      ``HC4.StatementAudit.referenceJC2_detOne_HC4_inverse] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"


namespace HC4.StatementAudit

open MvPolynomial HC4.Newton HC4.Polynomial
open scoped Matrix BigOperators

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The determinant need only be a nonzero ground-field constant. -/
theorem referenceJC2_constDet_HC4_inverse
    {K : Type*} [Field K] [CharZero K]
    (hJC : ReferenceJC K 2)
    (P : MvPolynomial (Fin 4) K)
    (δ : K) (hδ : δ ≠ 0) (hdet : hessianDeterminant P = C δ) :
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i P) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i) := by
  classical
  obtain ⟨M,hM,hshape⟩ := exists_zeroClock_or_splitRow_chart_constDet hδ P hdet
  let Q := weightedLinearSubstitution M P
  have hdetQ : hessianDeterminant Q = C δ := by
    change hessianDeterminant (weightedLinearSubstitution M P) = C δ
    rw [weightedLinearSubstitution_det M hM,hdet]
    exact (weightedLinearSubstitution M).commutes δ
  have hI : ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ i, bind₁ G (pderiv i Q) = X i) ∧
      (∀ i, bind₁ (fun j => pderiv j Q) (G i) = X i) := by
    rcases hshape with ⟨w,m,hw,hm,hcap,hclock⟩ | ⟨i,s,his,hrow⟩
    · exact referenceJC2_nonnegativeWeight_zeroClock_inverse hJC w hw m hm Q hcap hclock δ hδ hdetQ
    · apply referenceJC2_splitRow_inverse hJC Q _ i s his hrow
      rw [hdetQ]
      exact MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr ⟨δ, isUnit_iff_ne_zero.mpr hδ, rfl⟩
  obtain ⟨G,_,hleft⟩ := hI
  exact polynomial_gradient_inverse_of_detOne_chart M hM P G hleft

/-- Forward implication assuming JC2 only over the very same field. -/
theorem referenceHC4_of_referenceJC2_arbitrary_field
    {K : Type*} [Field K] [CharZero K] (hJC : ReferenceJC K 2) : ReferenceHC4 K := by
  intro P hu
  change IsUnit (hessianDeterminant P) at hu
  obtain ⟨δ,hδ,hdet⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  exact referenceJC2_constDet_HC4_inverse hJC P δ hδ.ne_zero hdet

/-- Pointwise same-field polynomial-inverse equivalence in characteristic zero. -/
theorem referenceJC2_iff_referenceHC4_arbitrary_field
    {K : Type*} [Field K] [CharZero K] : ReferenceJC K 2 ↔ ReferenceHC4 K :=
  ⟨referenceHC4_of_referenceJC2_arbitrary_field, referenceJC2_of_referenceHC4_infinite⟩


/-- The pinned DeepMind RegularFunction.comp convention is bind₁ applied
coordinatewise. This independently expands its function equalities,
rather than importing an open conjecture declaration. -/
theorem referenceJC_iff_deepmind_function_equalities
    {K : Type*} [Field K] (n : ℕ) :
    ReferenceJC K n ↔
      (∀ F : Fin n → MvPolynomial (Fin n) K,
        IsUnit (Matrix.of (fun i j : Fin n => pderiv i (F j))).det →
        ∃ G : Fin n → MvPolynomial (Fin n) K,
          (fun i => bind₁ G (F i)) = X ∧
          (fun i => bind₁ F (G i)) = X) := by
  constructor
  · intro h F hu
    obtain ⟨G, hGF, hFG⟩ := h F hu
    exact ⟨G, funext hGF, funext hFG⟩
  · intro h F hu
    obtain ⟨G, hGF, hFG⟩ := h F hu
    exact ⟨G, congrFun hGF, congrFun hFG⟩

/-- Fully expanded public theorem over the same characteristic-zero field.
Both sides quantify arbitrary polynomials, unit determinants and two
polynomial substitution identities; no algebraic closure is assumed. -/
theorem jc2_iff_hc4_explicit_arbitrary_field
    {K : Type*} [Field K] [CharZero K] :
    (∀ F : Fin 2 → MvPolynomial (Fin 2) K,
      IsUnit (Matrix.of (fun i j : Fin 2 => pderiv i (F j))).det →
      ∃ G : Fin 2 → MvPolynomial (Fin 2) K,
        (∀ i, bind₁ G (F i) = X i) ∧
        (∀ i, bind₁ F (G i) = X i)) ↔
    (∀ P : MvPolynomial (Fin 4) K,
      IsUnit (Matrix.of (fun i j : Fin 4 => pderiv j (pderiv i P))).det →
      ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
        (∀ i, bind₁ G (pderiv i P) = X i) ∧
        (∀ i, bind₁ (fun j => pderiv j P) (G i) = X i)) :=
  referenceJC2_iff_referenceHC4_arbitrary_field


end
end HC4.StatementAudit

#print axioms HC4.StatementAudit.referenceJC2_constDet_HC4_inverse
#print axioms HC4.StatementAudit.referenceHC4_of_referenceJC2_arbitrary_field
#print axioms HC4.StatementAudit.referenceJC2_iff_referenceHC4_arbitrary_field
#print axioms HC4.StatementAudit.referenceJC_iff_deepmind_function_equalities
#print axioms HC4.StatementAudit.jc2_iff_hc4_explicit_arbitrary_field

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.StatementAudit.referenceJC2_constDet_HC4_inverse,
      ``HC4.StatementAudit.referenceHC4_of_referenceJC2_arbitrary_field,
      ``HC4.StatementAudit.referenceJC2_iff_referenceHC4_arbitrary_field,
      ``HC4.StatementAudit.referenceJC_iff_deepmind_function_equalities,
      ``HC4.StatementAudit.jc2_iff_hc4_explicit_arbitrary_field] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"
