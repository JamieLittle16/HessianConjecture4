# Experimental removal of algebraic closure

Status: research branch only. The existing registered theorem and its proof
are unchanged. The new Lean reverse implication is a candidate pending CI;
the forward implication is not yet formalized here.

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
