# Experimental removal of algebraic closure

Status: research branch only. The existing registered theorem and its proof
are unchanged. The new Lean reverse implication passed CI (run 52839875298), including its transitive axiom audit. The coefficient-descent lemmas passed CI (run 52843437916);
the determinant-one forward implication has since passed CI (run 53004696548). The general-constant extension has now passed Lean CI and the transitive axiom audits (run 53005644003).

## Reverse implication

For a planar Keller map F, let P(X,Y)=Y^T F(X). Its Hessian determinant is
(det DF)^2, a unit. If H is a two-sided polynomial inverse of grad P, set
G(V)=pr_X H(0,V). The identity grad P(X,0)=(0,F(X)) gives G(F(X))=X.
The identity pr_Y grad P(X,Y)=F(X) gives F(G(V))=V.
The Lean experiment proves the two identities by evaluation and polynomial
extensionality over an infinite field. It avoids scalar roots and algebraic closure.

## Forward implication: proposed algebraic route

Audit the terminal calls in NonnegativeWeightZeroClock,
PositiveWeightZeroClock, OneZeroWeightTerminal, TwoZeroWeightFullSource,
WeightedExtremalSplitRow, RankThreeExtremalReduction and
RankThreeOneVariableKernel. Replace the counterexample predicate with absence
of a two-sided polynomial inverse, and use terminal inverse constructors.
Preserve the verified core and introduce generalized lemmas separately where
practical. Propagate a hypothesis det Hess P = C(delta), delta != 0 rather
than det Hess P = 1. The signed-wall stage already handles a general delta.

* With zero determinant weight and no zero-weight coordinates, the constant
  invertible complementary Hessian blocks give polynomial triangular
  inversion by increasing weight. For one zero weight, the base coordinate is
  recovered from an affine gradient component. Invert each subsequent weight
  block over K[base]; the complementary Hessian matrix at the zero section has
  constant unit determinant, so its inverse has polynomial entries.
* With two zero weights the potential is R(X)+Y^T F(X). The determinant is
  (det DF)^2, hence det DF is a nonzero constant. JC2 gives G=F^{-1}.
  Recover X=G(V), Y=(DF(X)^T)^{-1}(U-grad R(X)).
* With a split row the potential is a*x*w + b*w + R(x,y,z), a != 0.
  For determinant delta, the slice (R_y,R_z) has Jacobian determinant
  -delta/a^2. Its inverse must be polynomial jointly in the slice parameter
  and target variables. Recover x=(output_w-b)/a, invert the planar family,
  and recover w=(output_x-R_x)/a.

## Parametric inverse lemma needed for split row

Let F in K[t][y,z]^2 have determinant in K^*. Subtract F(t,0) from its
target. Its formal inverse at the origin exists over K[t], by degree recursion
using the inverse of its linear coefficient matrix. For every t0 in K,
specialization commutes with this recursion. If JC2(K) holds in polynomial
inverse form, each specialization is a polynomial inverse. The standard
inverse-degree bound for a polynomial automorphism in dimension two is at
most its degree. A uniform bound d=max(1,deg_(y,z) F) therefore works for all
specializations. Every coefficient of the formal inverse above degree d
vanishes on all t0 in K. As K is infinite it vanishes identically. Restore the
target translation. This establishes the proposed lemma mathematically, but
a Lean implementation of the degree bound and recursion is still needed
(or an alternative proof).

## Verification gate

CI must compile the new module, check the transitive axiom allowlist, and
retain all existing registered results. Do not merge this research branch
as an arbitrary-field equivalence until the forward implication has been
proved and its own axiom audit has passed. A green build of the reverse
implication alone is not a verification of the proposed full theorem.

## Scalar descent and possible simplification of the split-row terminal

The additional Lean candidate `polynomial_inverse_descends` projects extension-field inverse coefficients through a K-linear retraction of the coefficient embedding, obtains a polynomial left inverse by evaluation on K-points, and proves the right identity using the original extension inverse. `polynomial_inverse_of_geometric_injective` combines this with the existing algebraically closed inverse theorem. The verified descent lemmas do not assume that JC2 over K holds over its algebraic closure.

The split-row planar slices are gradients of a two-variable polynomial, not arbitrary Keller maps. The unconditional low-dimensional Hessian theorem (Dillen for dimension two; de Bondt, *Polynomials with constant Hessian determinants in dimension three*, arXiv:1203.6605, JPAA 219 (2015)) gives a second route: prove geometric injectivity of every split-row gradient by applying HC2 to each slice over an algebraic closure, then descend its polynomial inverse. This avoids the general parametric inverse-degree lemma if HC2 is independently formalized. It does not resolve the two-zero doubling case, which still genuinely uses planar JC2. No external theorem has been introduced as an axiom.

## Universal characteristic-zero result (new candidate)

The field-extension bridge now maps reference Jacobian determinants under
coefficient extension, descends both inverse-conjecture predicates, and proves
`referenceHC4_of_algebraicClosure_referenceJC2`. In particular the universal
statements (JC2 over every characteristic-zero field) and (HC4 over every
characteristic-zero field) are equivalent. This is NOT the pointwise statement
JC2(K) implies HC4(K) for a fixed, arbitrary field K: the added forward theorem
uses JC2 over the algebraic closure. All these declarations passed Lean CI and the axiom audit in run 52844214616.

## Geometric two-zero terminal (verified, run 52844703316)

The new theorem `referenceJC_geometric_injective` applies the polynomial
left inverse of one Keller map over K after any extension; it does not assume
the conjecture for arbitrary maps over that extension. The explicit doubling
with base remainder now has a verified geometric-injectivity proof using the
abstract triangular doubling map. Over the algebraic closure it applies the
mapped planar inverse and the invertible evaluated planar Jacobian; the
verified scalar descent then returns a polynomial inverse over K. To connect
this to the full extremal proof, extract A, B and R from the cap over K and
replace the point-injectivity terminal with this inverse terminal.

## Parametric inverse without the inverse-degree theorem

There is a simpler geometric argument for the split row than formal
power-series recursion. Work over E = algebraic closure of K and let
T(t,x) = (t,F_t(x)), with determinant of the x-Jacobian a unit in K[t].
The full Jacobian determinant of T is also a unit, so T is étale by
the Jacobian criterion. Let X = A^(n+1)_E and Y = A^(n+1)_E be the source and
target, and let Z = (X ×_Y X) minus its diagonal. The diagonal is closed
because T is separated. Projection X ×_Y X → X is étale (base change of T),
hence open, and the restriction to Z is open. Composing with the smooth,
open parameter projection X → A^1_E shows that the parameter image of Z
is open. If Z is nonempty, its image is nonempty open in the affine line,
so contains a point t0 in K, since K is infinite. The nonempty finite-type
fibre over t0 has an E-rational point by the Nullstellensatz. This would
be a distinct collision for F_t0 over E. But JC_n(K) gives a polynomial
inverse of F_t0 over K, hence over E as well. Contradiction.

Thus T is injective on E-points. The existing polynomial inverse theorem
over E and verified scalar descent give a polynomial inverse over K of
T. Its first component is t (T preserves t), hence the other components
constitute the joint polynomial inverse of the family. There is no degree
bound and no independent HC2 theorem in this argument.

The same proof works on a nonempty open parameter subset D(q) containing
all coefficient denominators and the Jacobian determinant denominators and
numerator. Thus JC_n(K) implies JC_n(K(t)): every specialization at K-points
of D(q) has polynomial inverse, so the family has no geometric collision.
In the generic fibre, existing inversion over an algebraic closure and
scalar descent give the inverse over K(t). This is ascent to a purely
transcendental extension, NOT arbitrary algebraic extension.

This is a mathematical argument, not yet Lean-verified. The formalization
needs the relative Jacobian criterion (submersive presentation), openness
of flat finite-presentation or smooth morphisms, product/diagonal point
identification, and the finite-type Nullstellensatz. Mathlib has an
`AlgebraicGeometry/Morphisms/Etale` API and the
`RingTheory/Extension/Presentation/Submersive` infrastructure. No
additional axioms have been added.

## Structure independent of counterexample predicate (verified, run 52845221844)

The original determinant-one proof invokes the conjecture only through
two terminal shapes. Its six rank-three frontier lemmas are now replayed
with the hypothesis that no split row exists, extracting the split row
itself before invoking any planar inverse or injectivity hypothesis.

The proposed endpoint `exists_zeroClock_or_splitRow_chart` asserts that
each determinant-one four-variable potential has a determinant-one ground
field chart in which either a nonnegative weight cap has zero determinant
clock, or a full Hessian row is supported on one distinct column. This
theorem does not mention JC2, collision points or polynomial inverses.
The verified theorem lets the polynomial-inverse proof use this classification
directly instead of propagating a replacement counterexample predicate
through the entire rank-three proof.

This does not yet handle arbitrary nonzero Hessian determinant: the core
structural lemmas need to replace determinant-one with constant nonzero
determinant. The terminal completeness and fieldwise inverse theorem are
still separate remaining tasks.

## Complete zero-clock endpoint (verified, run 52845885681)

The new full-cap theorem extracts the ground-field planar doubling and
base remainder directly from the nonnegative weights in the two-zero
case. It proves the square of the planar Jacobian determinant equals
the given nonzero Hessian determinant, hence the planar Jacobian is a
unit, without taking a fourth root.

The new `referenceJC2_nonnegativeWeight_zeroClock_inverse` assembles
all three cases. Positive and one-zero weights are handled by geometric
injectivity independently of JC2 (the latter is normalized only over
the algebraic closure). Two zero weights are permuted into the standard
chart using a complementary weight matching proved for any nonzero
constant determinant, and the ground-field two-zero terminal supplies
an inverse. All cases return a polynomial inverse via the previously
verified descent bridge. These three declarations passed Lean CI and the axiom audit.

## Differential collision-algebra specialization (candidate)

For a polynomial Keller family in one parameter, form the collision algebra by imposing the equal-output equations and inverting one coordinate difference. Differentiate the parameter with velocity one, hold the first point fixed, and choose the second point's velocity by the inverse fibre Jacobian to preserve equal outputs. The inverse-difference coordinate has velocity equal to its square times the second point's selected velocity. These polynomial velocities preserve the entire relation ideal. The descended derivation proves the parameter is transcendental in any nonzero collision algebra in characteristic zero. Chevalley's theorem then supplies a prime over some ground-field parameter; the residue field may extend the ground field but the inverse of that specialized Keller map extends to it. This reduces the remaining split-row argument to elementary derivations, finite presentation and constructibility, rather than the full relative étale criterion. Initial helper lemmas are awaiting CI; the family theorem is not yet formalized.

A candidate `parameter_family_geometric_injective` now builds the collision algebra explicitly for arbitrary finite dimension and uses the ground-field JC hypothesis only at the specialized parameter. It passed Lean CI in run 53004696548.

The standard split-row terminal is now expressed as a candidate theorem using arbitrary unit Hessian determinant. Its middle two-dimensional family has unit relative Jacobian, with the parameter and split-off coordinate separated before applying the geometric family theorem. This passed Lean CI in run 53004696548.

The candidate `referenceJC2_detOne_HC4_inverse` assembles the zero-clock and split-row cases using the conjecture-free structural classification. The permutation and linear-chart transports use geometric injectivity and coefficient descent, not ascent of JC2 to an algebraic closure. This endpoint passed Lean CI in run 53004696548.


## Determinant-one pointwise forward implication (verified, run 53004696548)

The parameter-family specialization, both terminal shapes, and the chart
transport now pass Lean CI and transitive axiom audits. In particular,
`referenceJC2_detOne_HC4_inverse` uses JC2 only over K, not over its algebraic
closure. The algebraic closure is used to test geometric injectivity of
individual maps whose inverse has already been obtained over K.

## General constant determinant (verified, run 53005644003)

The new module `HC4.Polynomial.ArbitraryDeterminantStructure` replays the
37 determinant-dependent structural theorems with hypotheses
`δ ≠ 0` and `hessianDeterminant P = C δ`. The determinant-one linear charts
preserve that constant; the general affine jet normalization multiplies
it by the square of the chart determinant, which is nonzero. No root
extraction or extension-field JC2 hypothesis is needed.

The verified endpoints are `referenceJC2_constDet_HC4_inverse`,
`referenceHC4_of_referenceJC2_arbitrary_field`, and
`referenceJC2_iff_referenceHC4_arbitrary_field`. Only the last is the desired
pointwise equivalence of the full polynomial-inverse predicates. All
new declarations have explicit transitive axiom allowlists. Lean CI run 53005644003 built the module successfully and audited all 37 structural lemmas and the three final endpoints. The final equivalence depends only on propext, Classical.choice and Quot.sound. The result is conditional equivalence, not an unconditional proof of either conjecture.


## Release statement audit (31 December 2026)

* The reference JC predicate is exactly the pinned DeepMind
  `JacobianConjectureProp K (Fin 2)` after expanding
  `RegularFunction`, `Jacobian`, `comp` and `id`.
  The two function equalities are equivalent to the two coordinatewise
  substitution equations by function extensionality. The new theorem
  `referenceJC_iff_deepmind_function_equalities` checks this independent
  spelling without importing the upstream open conjecture.
  The same dimension-two statement is present on upstream main as checked
  today.
* `ReferenceHC4 K` quantifies every four-variable formal polynomial
  with unit Hessian determinant; the Hessian is the transpose of the
  reference Jacobian of the gradient. Its determinant is unchanged.
  `MvPolynomial.isUnit_iff_eq_C_of_isReduced` makes the unit condition
  equivalent to a nonzero constant over every field.
* The full inverse statements quantify both compositions over K. No
  degree, support-pattern, determinant-one, or closure hypothesis appears
  in the public theorem. Characteristic zero implies the infinitude
  needed by the reverse and specialization arguments. The separate
  determinant-one point-injectivity theorem is unchanged.
* Both Challenge and Solution expose the strengthened theorem under the
  original Comparator declaration name. Challenge imports only Mathlib
  and contains intentional proof holes; Solution does not import it and
  audits the transitive axiom dependencies of both advertised theorems.
* The old Palomar version remains immutable. The new statement is a
  candidate version 2 until independently verified and registered.

This is a formal statement and dependency audit, not external mathematical
peer review or a claim of unconditional JC2/HC4. The December manuscript
extension is an uncompiled review draft.
