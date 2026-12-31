module

public import HC4.Polynomial.RankThreeOneVariableKernel
meta import Lean.Util.CollectAxioms

/-!
# Structural classification for arbitrary nonzero constant Hessian determinant

The determinant-one structural chain is replayed with the constant
coefficient retained. All charts are over the original coefficient
field. No extraction of a square or fourth root is used.
-/

@[expose] public section

namespace HC4.Polynomial

open MvPolynomial HC4.Newton RankThreeCubic
open nonZeroDivisors
open RankThreeOneVariableKernel (B E)
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {δ : K}

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_no_constant_partial_constDet (hδ : δ ≠ 0)
    (P : MvPolynomial (Fin 4) K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (k : Fin 4) (c : K) :
    pderiv k (initialForm w m P) ≠ MvPolynomial.C c := by
  classical
  intro hc
  by_cases hz : c = 0
  · subst c
    have he := globalWeightOptimum_no_missing_coordinate P w m hw hm hcap hclock hopt
      (1 : Matrix (Fin 4) (Fin 4) K) Matrix.det_one
      (by intro i j hij; have hne : i ≠ j := by
            intro h; exact hij (congrArg w h)
          simp [Matrix.one_apply, hne]) k
    rw [weightedLinearSubstitution_one] at he
    exact he (by simpa using hc)
  · have hh := pderiv_isWeightedHomogeneous (initialForm_isWeightedHomogeneous w m P) k
    rw [hc] at hh
    have hcoef : coeff (0 : Fin 4 →₀ ℕ) (MvPolynomial.C c : MvPolynomial (Fin 4) K) ≠ 0 := by
      simpa using hz
    have he := hh hcoef
    rw [map_zero] at he
    have hshift : m - w k = 0 := he.symm
    have hrem := sub_initialForm_isWeightLT (hcap.pderiv k)
    rw [← pderiv_initialForm, hc, hshift] at hrem
    have hneg : IsWeightLE w (-1) (pderiv k P - MvPolynomial.C c) := by
      intro u hu
      have hb := hrem hu
      omega
    have hp : pderiv k P = MvPolynomial.C c := sub_eq_zero.mp
      (eq_zero_of_nonnegativeWeight_negative_cap w hw (-1) (by decide) _ hneg)
    have hcol (i : Fin 4) : hessian P i k = 0 := by
      rw [hessian_apply, pderiv_comm_backport k i, hp, pderiv_C]
    exact (MvPolynomial.C_ne_zero.mpr hδ) (hdet.symm.trans (Matrix.det_eq_zero_of_column_eq_zero k hcol))

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_affineCoordinate_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P))) (k : Fin 4) :
    hessian (initialForm w m P) k k ≠ 0 := by
  classical
  intro hkk
  let L := initialForm w m P
  have hD : 0 < (pderiv k L).totalDegree := by
    by_contra hn
    have hz : (pderiv k L).totalDegree = 0 := by omega
    exact globalWeightOptimum_no_constant_partial_constDet hδ P w m hw hm hcap hclock hopt hdet k _
      (totalDegree_eq_zero_iff_eq_C.mp hz)
  obtain ⟨M,p,hM,hpk,hkkQ,hkpQ,hr⟩ :=
    rankTwo_affine_exists_constantRatio_chart L k hkk hL hD
  let Q := weightedLinearSubstitution M L
  obtain ⟨N,l,hN,hkl,hzero⟩ :=
    rankTwo_affine_constantRatio_zeroPlane Q k p hpk hkkQ hkpQ
      (rankTwo_allThreeMinorsZero_substitution L M hL) hr
  apply globalWeightOptimum_no_zero_plane_arbitraryChart P w m hw hm hcap hclock hopt
    (M*N) (by rw [Matrix.det_mul,hM,hN,mul_one]) k l hkl
  dsimp only at hzero ⊢
  rw [← weightedLinearSubstitution_comp]
  exact hzero

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_no_constantHessianKernel_constDet (hδ : δ ≠ 0)
    (P : MvPolynomial (Fin 4) K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (d : Fin 4 → K)
    (hd : hessian (initialForm w m P) *ᵥ (fun i => MvPolynomial.C (d i)) = 0) :
    d = 0 := by
  classical
  by_contra hn
  have hex : ∃ k, d k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  obtain ⟨k,hk⟩ := hex
  let L := initialForm w m P
  let b : Fin 4 → K := fun i => if w i = w k then d i else 0
  have hbk : b k ≠ 0 := by simpa [b] using hk
  have hb (i : Fin 4) (hi : w i ≠ w k) : b i = 0 := by simp [b, hi]
  obtain ⟨c,hc⟩ := extremalDirectionalDerivative_eq_C_of_kernel d L hd
  have hblock := extremalDirectionalDerivative_block w m (w k) L
    (initialForm_isWeightedHomogeneous w m P) d
  change extremalDirectionalDerivative b L =
    initialForm w (m-w k) (extremalDirectionalDerivative d L) at hblock
  rw [hc] at hblock
  have hconst : ∃ a : K, extremalDirectionalDerivative b L = MvPolynomial.C a := by
    by_cases he : m - w k = 0
    · refine ⟨c, ?_⟩
      rw [hblock, he, initialForm_eq_self_of_isWeightedHomogeneous
        (MvPolynomial.isWeightedHomogeneous_C w c)]
    · refine ⟨0, ?_⟩
      rw [hblock, initialForm_eq_zero_of_isWeightedHomogeneous
        (MvPolynomial.isWeightedHomogeneous_C w c) _ he, map_zero]
  obtain ⟨a,ha⟩ := hconst
  let N := extremalKernelShear b k
  let Q := weightedLinearSubstitution N P
  have hN : N.det = 1 := extremalKernelShear_det b k
  have hNb := extremalKernelShear_respects_weight w b k hb
  have hcapQ := weightedLinearSubstitution_isWeightLE w N hNb m P hcap
  have hoptQ := hopt.substitution N hN
  have hdetQ : hessianDeterminant Q = C δ := by
    change hessianDeterminant (weightedLinearSubstitution N P) = C δ
    rw [weightedLinearSubstitution_det N hN, hdet]
    exact (weightedLinearSubstitution N).commutes δ
  have hp : pderiv k (initialForm w m Q) = MvPolynomial.C (a * (b k)⁻¹) := by
    change pderiv k (initialForm w m (weightedLinearSubstitution N P)) = _
    rw [weightedLinearSubstitution_initialForm w N hNb]
    change pderiv k (weightedLinearSubstitution (extremalKernelShear b k) L) = _
    rw [extremalKernelShear_partial L b k hbk, ha]
    have he : weightedLinearSubstitution (extremalKernelShear b k) (MvPolynomial.C a) = MvPolynomial.C a :=
      (weightedLinearSubstitution (extremalKernelShear b k)).commutes a
    rw [he, map_mul]
  exact globalWeightOptimum_no_constant_partial_constDet hδ Q w m hw hm hcapQ hclock hoptQ hdetQ k _ hp

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_exists_principalPivot_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P))) (k : Fin 4) :
    ∃ p : Fin 4, p ≠ k ∧
      rankTwoPrincipalPivot (hessian (initialForm w m P)) k p ≠ 0 := by
  classical
  let L := initialForm w m P
  let A := hessian L
  have hk : A k k ≠ 0 :=
    globalWeightOptimum_rankTwo_no_affineCoordinate_constDet hδ P w m hw hm hcap hclock hopt hdet hL k
  by_contra hn
  have hp (p : Fin 4) : rankTwoPrincipalPivot A k p = 0 := by
    by_cases hpk : p = k
    · subst p
      unfold rankTwoPrincipalPivot
      ring
    · by_contra he
      exact hn ⟨p,hpk,he⟩
  have hs (i j : Fin 4) : A i j = A j i := pderiv_comm_backport j i L
  have hc := rankTwo_zeroPrincipalPivots_crossProducts A hs hL k hk hp
  have hex : ∃ i : Fin 4, i ≠ k := by fin_cases k <;> decide
  obtain ⟨i,hi⟩ := hex
  obtain ⟨c,hc'⟩ := rankOneHessian_twoRows_constant L k i hi hk (hc i)
  obtain ⟨d,hd,hker⟩ := rankOne_kernel_of_proportional_columns L k i hi c (by
    intro j
    rw [show hessian L j i = hessian L i j from hs j i,
      show hessian L j k = hessian L k j from hs j k]
    exact hc' j)
  exact hd (globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap hclock hopt hdet d hker)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_affineDirection_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P)))
    (d : Fin 4 → K) (hd : d ≠ 0) :
    extremalHessianPair (initialForm w m P) d d ≠ 0 := by
  classical
  intro hz
  let L := initialForm w m P
  have hhom : MvPolynomial.IsWeightedHomogeneous w L m :=
    initialForm_isWeightedHomogeneous w m P
  obtain ⟨k,hk,hmax⟩ := extremal_exists_topWeight_pivot w d hd
  let b := extremalWeightBlock w (w k) d
  have hbk : b k = d k := by simp [b,extremalWeightBlock]
  have hb0 : b k ≠ 0 := by rw [hbk]; exact hk
  have hb (i : Fin 4) (hi : w i ≠ w k) : b i = 0 := by
    simp [b,extremalWeightBlock,hi]
  have hpair : extremalHessianPair L b b = 0 := by
    change extremalHessianPair L (extremalWeightBlock w (w k) d)
      (extremalWeightBlock w (w k) d) = 0
    rw [extremalHessianPair_topBlocks L w m _ _ hhom d d hmax hmax]
    change initialForm w (m-w k-w k) (extremalHessianPair (initialForm w m P) d d) = 0
    rw [hz,map_zero]
  let M := extremalKernelShear b k
  have hM : M.det = 1 := extremalKernelShear_det b k
  have hMb := extremalKernelShear_respects_weight w b k hb
  have hcol : (fun i => M i k) = fun i => (b k)⁻¹ * b i := by
    funext i
    change extremalKernelShear b k i k = _
    rw [extremalKernelShear_column b k hb0,div_eq_mul_inv,mul_comm]
  have hkk : hessian (weightedLinearSubstitution M L) k k = 0 := by
    rw [extremalHessianPair_chart_entry,hcol,extremalHessianPair_scale,hpair,
      mul_zero,zero_mul,map_zero]
  let Q := weightedLinearSubstitution M P
  have hcapQ : IsWeightLE w m Q :=
    weightedLinearSubstitution_isWeightLE w M hMb m P hcap
  have hoptQ : IsGlobalWeightOptimum Q w m := hopt.substitution M hM
  have hdetQ : hessianDeterminant Q = C δ := by
    change hessianDeterminant (weightedLinearSubstitution M P) = C δ
    rw [weightedLinearSubstitution_det M hM, hdet]
    exact (weightedLinearSubstitution M).commutes δ
  have hLQ : initialForm w m Q = weightedLinearSubstitution M L := by
    exact weightedLinearSubstitution_initialForm w M hMb m P
  have hminorQ : AllThreeMinorsZero (hessian (initialForm w m Q)) := by
    rw [hLQ]
    exact rankTwo_allThreeMinorsZero_substitution L M hL
  apply globalWeightOptimum_rankTwo_no_affineCoordinate_constDet hδ Q w m hw hm hcapQ hclock
    hoptQ hdetQ hminorQ k
  rw [hLQ]
  exact hkk

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_affineChart_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P)))
    (M : Matrix (Fin 4) (Fin 4) K) (hM : M.det = 1) (k : Fin 4) :
    hessian (weightedLinearSubstitution M (initialForm w m P)) k k ≠ 0 := by
  classical
  let d : Fin 4 → K := fun i => M i k
  have hd : d ≠ 0 := by
    intro hz
    have hzero (i : Fin 4) : M i k = 0 := congrFun hz i
    have he := Matrix.det_eq_zero_of_column_eq_zero k hzero
    rw [hM] at he
    exact one_ne_zero he
  intro hz
  apply globalWeightOptimum_rankTwo_no_affineDirection_constDet hδ P w m hw hm hcap hclock
    hopt hdet hL d hd
  apply rankOne_substitution_injective M hM
  rw [← extremalHessianPair_chart_entry,map_zero]
  exact hz

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_coordinateImage_chart_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P)))
    (M : Matrix (Fin 4) (Fin 4) K) (hM : M.det = 1)
    (k : Fin 4) (z : Fin 4 → B K) (a : B K) (ha : a ≠ 0) :
    hessian (weightedLinearSubstitution M (initialForm w m P)) *ᵥ z ≠
      Pi.single k a := by
  intro hz
  let L := initialForm w m P
  let Q := weightedLinearSubstitution M L
  have hQ : AllThreeMinorsZero (hessian Q) :=
    rankTwo_allThreeMinorsZero_substitution L M hL
  rcases rankTwo_coordinateImage_affine_or_kernel Q hQ k z a ha hz with he | he
  · obtain ⟨i,hi⟩ := he
    exact globalWeightOptimum_rankTwo_no_affineChart_constDet hδ P w m hw hm hcap hclock hopt hdet hL M hM i hi
  · obtain ⟨d,hd,hker⟩ := he
    obtain ⟨e,he0,heker⟩ := rankOne_constantKernel_pullback L M hM d hd hker
    exact he0 (globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap hclock hopt hdet e heker)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_constantImage_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P)))
    (d : Fin 4 → K) (hd : d ≠ 0)
    (z : Fin 4 → B K) (a : B K) (ha : a ≠ 0) :
    hessian (initialForm w m P) *ᵥ z ≠ fun i => a * MvPolynomial.C (d i) := by
  classical
  intro hz
  obtain ⟨k,hk,_⟩ := extremal_exists_topWeight_pivot w d hd
  obtain ⟨M,v,b,hM,hb,hv⟩ :=
    rankTwo_constantImage_to_coordinateChart (initialForm w m P) d k hk z a ha hz
  exact globalWeightOptimum_rankTwo_no_coordinateImage_chart_constDet hδ P w m hw hm hcap
    hclock hopt hdet hL M hM k v b hb hv

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankTwo_no_constantPivotSolution_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (hL : AllThreeMinorsZero (hessian (initialForm w m P)))
    (k p : Fin 4) (hkp : k ≠ p)
    (hreg : rankTwoPrincipalPivot (hessian (initialForm w m P)) k p ≠ 0)
    (d : Fin 4 → K)
    (hd : let A := hessian (initialForm w m P)
      ∀ i, rankTwoPrincipalPivot A k p * MvPolynomial.C (d i) =
        A i k * (A p p * MvPolynomial.C (d k) - A k p * MvPolynomial.C (d p)) +
        A i p * (A k k * MvPolynomial.C (d p) - A p k * MvPolynomial.C (d k))) :
    d = 0 := by
  by_contra hn
  let A := hessian (initialForm w m P)
  obtain ⟨z,hz⟩ := rankTwo_imageWitness_of_pivotEquations A k p hkp
    (fun i => MvPolynomial.C (d i)) hd
  exact globalWeightOptimum_rankTwo_no_constantImage_constDet hδ P w m hw hm hcap hclock hopt hdet
    hL d hn z (rankTwoPrincipalPivot A k p) hreg hz

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_not_rankAtMostTwo_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ) :
    ¬ AllThreeMinorsZero (hessian (initialForm w m P)) := by
  classical
  intro hL
  let L := initialForm w m P
  let A := hessian L
  let k : Fin 4 := 0
  obtain ⟨p,hpk,hreg⟩ :=
    globalWeightOptimum_rankTwo_exists_principalPivot_constDet hδ P w m hw hm hcap hclock hopt hdet hL k
  have hk : A k k ≠ 0 :=
    globalWeightOptimum_rankTwo_no_affineCoordinate_constDet hδ P w m hw hm hcap hclock hopt hdet hL k
  obtain ⟨s,hc⟩ := rankTwo_exists_graphCoordinates k p (Ne.symm hpk)
  let Δ := rankTwoPrincipalPivot A k p
  have hΔ : Δ ≠ 0 := hreg
  let T := {x : Fin 4 → K // MvPolynomial.eval x Δ ≠ 0}
  have hex : ∃ x : Fin 4 → K, MvPolynomial.eval x Δ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hΔ
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x₀,hx₀⟩ := hex
  let t₀ : T := ⟨x₀,hx₀⟩
  let G (x : T) := rankTwoKernelGraph (A.map (MvPolynomial.eval x.val)) k p s
  let B (x : T) := G x - G t₀
  have hp (x y : T) : (G x - G y).det = 0 :=
    rankTwo_regularGraph_sub_det_zero L hL k p s hc y.val x.val y.property x.property k k hk
  have hB (x : T) : (B x).det = 0 := hp x t₀
  have hdiff (x y : T) : (B x - B y).det = 0 := by
    have he : B x - B y = G x - G y := by dsimp [B]; abel
    rw [he]
    exact hp x y
  rcases rankTwo_singularFamily_commonKernel_or_leftKernel B hB hdiff with hr | hl
  · obtain ⟨c,hc0,hcR⟩ := hr
    let d := rankTwoGraphVector k p s (G t₀ *ᵥ c) c
    have hd : d ≠ 0 := by
      intro he
      apply hc0
      funext j
      have hj := rankTwoGraphVector_free hc (G t₀ *ᵥ c) c j
      change d (s j) = c j at hj
      rw [he] at hj
      exact hj.symm
    have hker (x : T) : (A.map (MvPolynomial.eval x.val)) *ᵥ d = 0 := by
      have he := hcR x
      change (G x - G t₀) *ᵥ c = 0 at he
      rw [Matrix.sub_mulVec] at he
      have hh := sub_eq_zero.mp he
      change (A.map (MvPolynomial.eval x.val)) *ᵥ
        rankTwoGraphVector k p s (G t₀ *ᵥ c) c = 0
      rw [← hh]
      exact rankTwoKernelGraph_mem_kernel _ (hL.map (MvPolynomial.eval x.val))
        (by rw [← rankTwoPrincipalPivot_map]; exact x.property) c
    have hpoly : A *ᵥ (fun i => MvPolynomial.C (d i)) = 0 := by
      funext i
      change (∑ j : Fin 4, A i j * MvPolynomial.C (d j)) = 0
      apply rankTwo_polynomial_eq_zero_of_regular_eval Δ _ hΔ
      intro x hx
      have he := congrFun (hker ⟨x,hx⟩) i
      change (∑ j : Fin 4, MvPolynomial.eval x (A i j) * d j) = 0 at he
      simp only [map_sum,map_mul,MvPolynomial.eval_C]
      exact he
    exact hd (globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap hclock hopt hdet d hpoly)
  · obtain ⟨c,hc0,hcL⟩ := hl
    let d := rankTwoGraphVector k p s c (-(c ᵥ* G t₀))
    have hdpiv := rankTwoGraphVector_pivot hc c (-(c ᵥ* G t₀))
    have hdk : d k = c 0 := hdpiv.1
    have hdp : d p = c 1 := hdpiv.2
    have hd : d ≠ 0 := by
      intro he
      apply hc0
      funext j
      fin_cases j
      · rw [he] at hdk
        exact hdk.symm
      · rw [he] at hdp
        exact hdp.symm
    have heval (x : T) :
        ∀ i, rankTwoPrincipalPivot (A.map (MvPolynomial.eval x.val)) k p * d i =
          (MvPolynomial.eval x.val (A i k)) *
            (MvPolynomial.eval x.val (A p p) * d k - MvPolynomial.eval x.val (A k p) * d p) +
          (MvPolynomial.eval x.val (A i p)) *
            (MvPolynomial.eval x.val (A k k) * d p - MvPolynomial.eval x.val (A p k) * d k) := by
      have he := hcL x
      change c ᵥ* (G x - G t₀) = 0 at he
      rw [Matrix.vecMul_sub] at he
      have hh := sub_eq_zero.mp he
      have hs (i j : Fin 4) : (A.map (MvPolynomial.eval x.val)) i j =
          (A.map (MvPolynomial.eval x.val)) j i :=
        congrArg (MvPolynomial.eval x.val) (pderiv_comm_backport j i L)
      have hds (j : Fin 2) : d (s j) = -(c ᵥ* G x) j := by
        have hf := rankTwoGraphVector_free hc c (-(c ᵥ* G t₀)) j
        change d (s j) = (-(c ᵥ* G t₀)) j at hf
        rw [← hh] at hf
        exact hf
      exact rankTwo_graphNormal_pivotEquations _ hs k p s hc
        (by rw [← rankTwoPrincipalPivot_map]; exact x.property) c d hdk hdp hds
    have hpoly (i : Fin 4) :
        Δ * MvPolynomial.C (d i) =
          A i k * (A p p * MvPolynomial.C (d k) - A k p * MvPolynomial.C (d p)) +
          A i p * (A k k * MvPolynomial.C (d p) - A p k * MvPolynomial.C (d k)) := by
      apply sub_eq_zero.mp
      apply rankTwo_polynomial_eq_zero_of_regular_eval Δ _ hΔ
      intro x hx
      have he := heval ⟨x,hx⟩ i
      rw [← rankTwoPrincipalPivot_map] at he
      simp only [map_sub,map_mul,map_add,MvPolynomial.eval_C]
      exact sub_eq_zero.mpr he
    exact hd (globalWeightOptimum_rankTwo_no_constantPivotSolution_constDet hδ P w m hw hm hcap hclock
      hopt hdet hL k p (Ne.symm hpk) hreg d hpoly)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ) :
    (hessian (initialForm w m P)).det = 0 ∧
      (hessian (initialForm w m P)).adjugate ≠ 0 := by
  constructor
  · change hessianDeterminant (initialForm w m P) = 0
    rw [← initialForm_hessianDeterminant_eq_hessianDeterminant_initialForm w m P hcap,hdet]
    exact initialForm_eq_zero_of_isWeightedHomogeneous
      (MvPolynomial.isWeightedHomogeneous_C w δ) _ (ne_of_gt hclock)
  · intro h
    exact globalWeightOptimum_not_rankAtMostTwo_constDet hδ P w m hw hm hcap hclock hopt hdet
      ((allThreeMinorsZero_iff_adjugate_zero _).mpr h)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_complementJacobian_ne_zero_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (l : Fin 4) (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (V : Fin 4 → E K) (hVl : V l = 1)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0) :
    rankThreeComplementJacobian l V ≠ 0 := by
  classical
  intro hJ
  let L := initialForm w m P
  have hother (i j : Fin 4) (hi : i ≠ l) : rankThreePartial i (V j) = 0 := by
    by_cases hj : j = l
    · rw [hj, hVl, Derivation.map_one_eq_zero]
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
      have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) (E K) => M b a) hJ
      change rankThreePartial (l.succAbove a) (V (l.succAbove b)) = 0 at he
      rwa [ha, hb] at he
  have hall (i j : Fin 4) : rankThreePartial i (V j) = 0 := by
    by_cases hi : i = l
    · subst i
      have he := rankThree_normalizedKernel_acceleration_zero L l hreg V hVl hV j
      rw [Finset.sum_eq_single l] at he
      · rwa [hVl, one_mul] at he
      · intro a _ ha
        rw [hother a j ha, mul_zero]
      · simp
    · exact hother i j hi
  have hc (j : Fin 4) : ∃ d : K, V j = algebraMap K (E K) d := by
    apply rankOnePartial_constants
    intro i
    exact hall i j
  choose d hd using hc
  have hd0 : d ≠ 0 := by
    intro hz
    have hl := hd l
    rw [hVl, hz] at hl
    have hbad : (1 : E K) = 0 := by simpa using hl
    exact one_ne_zero hbad
  have hpoly : hessian L *ᵥ (fun i => MvPolynomial.C (d i)) = 0 := by
    funext i
    let f := algebraMap (B K) (E K)
    apply IsFractionRing.injective (B K) (E K)
    change f (∑ j : Fin 4, hessian L i j * MvPolynomial.C (d j)) = f 0
    simp only [map_sum, map_mul, map_zero]
    have hC (a : K) : f (MvPolynomial.C a) = algebraMap K (E K) a :=
      (IsScalarTower.toAlgHom K (B K) (E K)).commutes a
    simp only [hC, ← hd]
    exact congrFun hV i
  exact hd0 (globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap
    hclock hopt hdet d hpoly)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
    apply globalWeightOptimum_no_constant_partial_constDet hδ P w m hw hm hcap hclock hopt hdet i 0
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

set_option maxHeartbeats 12000000 in
theorem structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
    exact hNoSplit i s his (globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow_constDet hδ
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

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_zeroRow_weight_gap_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s i : Fin 4) (his : i ≠ s)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p)
    (hii : hessian (initialForm w m P) i i = 0) :
    w i + w s ≤ m := by
  let L := initialForm w m P
  by_contra hn
  have hL : IsWeightLE w m L :=
    isWeightLE_of_isWeightedHomogeneous (initialForm_isWeightedHomogeneous w m P)
  have hzero : hessian L i s = 0 :=
    eq_zero_of_nonnegativeWeight_negative_cap w hw _ (by omega) _ (hL.hessian_entry i s)
  have hrow (j : Fin 4) : pderiv j (pderiv i L) = 0 := by
    change hessian L i j = 0
    by_cases hj : j = s
    · rw [hj]
      exact hzero
    · exact rankThree_restricted_row_zero L s i his hmin hii j hj
  exact globalWeightOptimum_no_constant_partial_constDet hδ P w m hw hm hcap hclock hopt hdet i _
    (extremal_eq_C_of_all_pderiv_zero (pderiv i L) hrow)

set_option maxHeartbeats 12000000 in
theorem weightCap_exists_partner_constDet (hδ : δ ≠ 0)
    (P : MvPolynomial (Fin 4) K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hcap : IsWeightLE w m P)
    (hdet : hessianDeterminant P = C δ) (j : Fin 4) :
    ∃ k : Fin 4, w j + w k ≤ m := by
  classical
  by_contra hn
  push_neg at hn
  have hzero (i : Fin 4) : hessian P i j = 0 :=
    eq_zero_of_nonnegativeWeight_negative_cap w hw _
      (by have h := hn i; omega) _ (hcap.hessian_entry i j)
  exact (MvPolynomial.C_ne_zero.mpr hδ) (hdet.symm.trans (Matrix.det_eq_zero_of_column_eq_zero j hzero))

set_option maxHeartbeats 12000000 in
theorem weightCap_coordinate_le_constDet (hδ : δ ≠ 0)
    (P : MvPolynomial (Fin 4) K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hcap : IsWeightLE w m P)
    (hdet : hessianDeterminant P = C δ) (j : Fin 4) :
    w j ≤ m := by
  obtain ⟨k,hk⟩ := weightCap_exists_partner_constDet hδ P w m hw hcap hdet j
  have h := hw k
  omega

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_restricted_no_gain_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p : Fin 4) (hps : p ≠ s) (hpos : 0 < w s)
    (hp : hessian (initialForm w m P) p p ≠ 0)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p) :
    (∑ i, rankThreeCollapsedWeight (initialForm w m P) w m s p i) ≤ ∑ i, w i := by
  classical
  let L := initialForm w m P
  let H := hessian L
  let v : Fin 4 → ℤ := fun i => if i = s then 0 else
    if H i i = 0 then m else w p
  change (∑ i, v i) ≤ ∑ i, w i
  by_contra hn
  have hL : MvPolynomial.IsWeightedHomogeneous w L m :=
    initialForm_isWeightedHomogeneous w m P
  have hpw := weightCap_coordinate_le_constDet hδ P w m hw hcap hdet p
  have hvs : v s = 0 := by simp [v]
  have hvp : v p = w p := by simp [v,hps,show H p p ≠ 0 from hp]
  have hvnon (i : Fin 4) : 0 ≤ v i := by
    by_cases hi : i = s
    · simp [v,hi]
    · by_cases hz : H i i = 0 <;> simp [v,hi,hz,le_of_lt hm,hw p]
  have hvle (i : Fin 4) : v i ≤ m := by
    by_cases hi : i = s
    · simp [v,hi,le_of_lt hm]
    · by_cases hz : H i i = 0 <;> simp [v,hi,hz,hpw]
  have hrows (i j : Fin 4) (his : i ≠ s) (hip : i ≠ p) (hjs : j ≠ s)
      (hij : H i j ≠ 0) :
      v i ≤ v p ∧ ∃ n t : ℕ, ∃ c e : K, c ≠ 0 ∧
        H i j * MvPolynomial.monomial (Finsupp.single s n) c =
          H p j * MvPolynomial.monomial (Finsupp.single s t) e := by
    have hii : H i i ≠ 0 := by
      intro hz
      exact hij (rankThree_restricted_row_zero L s i his hmin hz j hjs)
    have hmix : H i p ≠ 0 := by
      intro hz
      have he := hmin p i p i hps his hps his
      change H p p * H i i = H p i * H i p at he
      rw [hz,mul_zero] at he
      exact (mul_ne_zero hp hii) he
    have hr := rankThree_restricted_weightedRatio L w m hw hL s hmin p i
      hps his hip hp hmix
    rcases hr with ⟨hz,_⟩ | ⟨_,n,t,c,e,hc,he,hd,hcross⟩
    · exact (ne_of_gt hpos hz).elim
    refine ⟨by rw [hvp]; simp [v,his,hii],n,t,c,e,hc,?_⟩
    have hrow := hmin p i p j hps his hps hjs
    change H p p * H i j = H p j * H i p at hrow
    apply mul_left_cancel₀ hp
    calc
      H p p * (H i j * MvPolynomial.monomial (Finsupp.single s n) c) =
          H p j * (H i p * MvPolynomial.monomial (Finsupp.single s n) c) := by
        rw [← mul_assoc, hrow, mul_assoc]
      _ = H p j * (H p p * MvPolynomial.monomial (Finsupp.single s t) e) := by rw [hcross]
      _ = H p p * (H p j * MvPolynomial.monomial (Finsupp.single s t) e) := by ring
  have hcapv : IsWeightLE v m L :=
    rankThree_support_cap_of_monomial_rows L w v m hw
      (isWeightLE_of_isWeightedHomogeneous hL) s p hps hvs hvp hvle hrows
  let d : Fin 4 → ℤ := fun i => v i - w i
  have hsum : 0 < ∑ i : Fin 4, d i := by
    change 0 < ∑ i : Fin 4, (v i - w i)
    rw [Finset.sum_sub_distrib]
    omega
  obtain ⟨u,hu,hbad⟩ := globalWeightOptimum_no_improvingSlope P w d m
    hw hm hcap hclock hopt (by intro i hi; change 0 ≤ v i-w i; rw [hi,sub_zero]; exact hvnon i)
    hsum
  have hweight : Finsupp.weight w u = m :=
    ((mem_support_initialForm_iff w m P u).mp hu).2
  have hfun : d = (fun i => (1 : ℤ)*v i + (-1)*w i) := by
    funext i
    simp [d,sub_eq_add_neg]
  rw [hfun,firstWall_weight_scaled_add,one_mul,neg_one_mul,hweight] at hbad
  have he := hcapv hu
  omega

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_one_zero_distinct_weights_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p i j : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hjs : j ≠ s)
    (hip : i ≠ p) (hjp : j ≠ p) (hji : j ≠ i)
    (hcover : ∀ a : Fin 4, a = s ∨ a = p ∨ a = i ∨ a = j)
    (hpos : 0 < w s)
    (hp : hessian (initialForm w m P) p p ≠ 0)
    (hi : hessian (initialForm w m P) i i ≠ 0)
    (hj : hessian (initialForm w m P) j j = 0)
    (hlt : w i < w p)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p) :
    False := by
  classical
  let L := initialForm w m P
  let H := hessian L
  let v := rankThreeCollapsedWeight L w m s p
  have hmix : H i p ≠ 0 := by
    intro hz
    have he := hmin p i p i hps his hps his
    change H p p * H i i = H p i * H i p at he
    rw [hz,mul_zero] at he
    exact (mul_ne_zero hp hi) he
  have hr := rankThree_restricted_weightedRatio L w m hw
    (initialForm_isWeightedHomogeneous w m P) s hmin p i hps his hip hp hmix
  rcases hr with ⟨hz,_⟩ | ⟨_,n,t,c,e,hc,he,hd,hcross⟩
  · exact (ne_of_gt hpos hz).elim
  have hgap : w s ≤ w p - w i := by
    have hprod : 0 < ((t : ℤ)-(n : ℤ))*w s := by rw [← hd]; omega
    have hdiff : 1 ≤ (t : ℤ)-(n : ℤ) := by
      by_contra hn
      have hnon : (t : ℤ)-(n : ℤ) ≤ 0 := by omega
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hnon (le_of_lt hpos))) hprod
    rw [hd]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff (le_of_lt hpos)
  have hgapj := globalWeightOptimum_rankThree_zeroRow_weight_gap_constDet hδ P w m hw hm hcap
    hclock hopt hdet s j hjs hmin hj
  have hvs : v s = 0 := by simp [v,rankThreeCollapsedWeight]
  have hvp : v p = w p := by
    change (if p = s then 0 else if hessian L p p = 0 then m else w p) = w p
    rw [if_neg hps, if_neg (show hessian L p p ≠ 0 from hp)]
  have hvi : v i = w p := by
    change (if i = s then 0 else if hessian L i i = 0 then m else w p) = w p
    rw [if_neg his, if_neg (show hessian L i i ≠ 0 from hi)]
  have hvj : v j = m := by
    change (if j = s then 0 else if hessian L j j = 0 then m else w p) = m
    rw [if_neg hjs, if_pos (show hessian L j j = 0 from hj)]
  have hopt' : (∑ a : Fin 4, v a) ≤ ∑ a : Fin 4, w a :=
    globalWeightOptimum_rankThree_restricted_no_gain_constDet hδ P w m hw hm hcap hclock hopt hdet
      s p hps hpos hp hmin
  have hsum (f : Fin 4 → ℤ) : ∑ a : Fin 4, f a = f s + f p + f i + f j := by
    have hset : (Finset.univ : Finset (Fin 4)) = {s,p,i,j} := by
      ext a
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      exact hcover a
    rw [hset]
    simp [Ne.symm hps,Ne.symm his,Ne.symm hjs,Ne.symm hip,Ne.symm hjp,Ne.symm hji]
    ring
  rw [hsum v,hsum w,hvs,hvp,hvi,hvj] at hopt'
  omega

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_one_zero_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p i j : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hjs : j ≠ s)
    (hip : i ≠ p) (hjp : j ≠ p) (hji : j ≠ i)
    (hcover : ∀ a : Fin 4, a = s ∨ a = p ∨ a = i ∨ a = j)
    (hpos : 0 < w s)
    (hp : hessian (initialForm w m P) p p ≠ 0)
    (hi : hessian (initialForm w m P) i i ≠ 0)
    (hj : hessian (initialForm w m P) j j = 0)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p) :
    False := by
  classical
  rcases lt_trichotomy (w i) (w p) with hlt | heq | hgt
  · exact globalWeightOptimum_rankThree_no_one_zero_distinct_weights_constDet hδ P w m hw hm
      hcap hclock hopt hdet s p i j hps his hjs hip hjp hji hcover hpos hp hi hj hlt hmin
  · let L := initialForm w m P
    obtain ⟨c,hrow⟩ := rankThree_restricted_equalWeight_rows L w m hw
      (initialForm_isWeightedHomogeneous w m P) s p i hps his hip hpos heq hp hi hmin
    obtain ⟨N,hN,hNb,hzero,hfix,hmin'⟩ :=
      rankThree_restricted_shear_zero_row L w s p i hps his hip heq c hrow hmin
    let Q := weightedLinearSubstitution N P
    have hcapQ := weightedLinearSubstitution_isWeightLE w N hNb m P hcap
    have hoptQ := hopt.substitution N hN
    have hlead : initialForm w m Q = weightedLinearSubstitution N L := by
      change initialForm w m (weightedLinearSubstitution N P) = _
      exact weightedLinearSubstitution_initialForm w N hNb m P
    have hii : hessian (initialForm w m Q) i i = 0 := by
      rw [hlead]
      exact hzero i his
    have hjj : hessian (initialForm w m Q) j j = 0 := by
      rw [hlead,hfix j j hji hji,show hessian L j j = 0 from hj,map_zero]
    have hminQ : ∀ a b d e : Fin 4, a ≠ s → b ≠ s → d ≠ s → e ≠ s →
        hessian (initialForm w m Q) a d * hessian (initialForm w m Q) b e =
          hessian (initialForm w m Q) a e * hessian (initialForm w m Q) b d := by
      rw [hlead]
      exact hmin'
    exact (Ne.symm hji) (globalWeightOptimum_rankThree_restricted_atMostOne_zero Q w m
      hw hm hcapQ hclock hoptQ s i j his hjs hminQ hii hjj)
  · have hcover' (a : Fin 4) : a = s ∨ a = i ∨ a = p ∨ a = j := by
      rcases hcover a with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    exact globalWeightOptimum_rankThree_no_one_zero_distinct_weights_constDet hδ P w m hw hm
      hcap hclock hopt hdet s i p j his hps hjs (Ne.symm hip) hji hjp
      hcover' hpos hi hp hj hgt hmin

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p i j : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hjs : j ≠ s)
    (hip : i ≠ p) (hjp : j ≠ p) (hji : j ≠ i)
    (hcover : ∀ a : Fin 4, a = s ∨ a = p ∨ a = i ∨ a = j)
    (hpos : 0 < w s) (heq : w i = w p)
    (hp : hessian (initialForm w m P) p p ≠ 0)
    (hi : hessian (initialForm w m P) i i ≠ 0)
    (hj : hessian (initialForm w m P) j j ≠ 0)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p) :
    False := by
  classical
  let L := initialForm w m P
  obtain ⟨c,hrow⟩ := rankThree_restricted_equalWeight_rows L w m hw
    (initialForm_isWeightedHomogeneous w m P) s p i hps his hip hpos heq hp hi hmin
  obtain ⟨N,hN,hNb,hzero,hfix,hmin'⟩ :=
    rankThree_restricted_shear_zero_row L w s p i hps his hip heq c hrow hmin
  let Q := weightedLinearSubstitution N P
  have hcapQ := weightedLinearSubstitution_isWeightLE w N hNb m P hcap
  have hoptQ := hopt.substitution N hN
  have hdetQ : hessianDeterminant Q = C δ := by
    change hessianDeterminant (weightedLinearSubstitution N P) = C δ
    rw [weightedLinearSubstitution_det N hN, hdet]
    exact (weightedLinearSubstitution N).commutes δ
  have hlead : initialForm w m Q = weightedLinearSubstitution N L := by
    change initialForm w m (weightedLinearSubstitution N P) = _
    exact weightedLinearSubstitution_initialForm w N hNb m P
  have hii : hessian (initialForm w m Q) i i = 0 := by
    rw [hlead]
    exact hzero i his
  have hnon (a : Fin 4) (ha : a ≠ i) (h : hessian L a a ≠ 0) :
      hessian (initialForm w m Q) a a ≠ 0 := by
    rw [hlead,hfix a a ha ha]
    intro hz
    exact h (rankOne_substitution_injective N hN
      (hz.trans (map_zero (weightedLinearSubstitution N)).symm))
  have hminQ : ∀ a b d e : Fin 4, a ≠ s → b ≠ s → d ≠ s → e ≠ s →
      hessian (initialForm w m Q) a d * hessian (initialForm w m Q) b e =
        hessian (initialForm w m Q) a e * hessian (initialForm w m Q) b d := by
    rw [hlead]
    exact hmin'
  have hcover' (a : Fin 4) : a = s ∨ a = p ∨ a = j ∨ a = i := by
    rcases hcover a with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  exact globalWeightOptimum_rankThree_no_one_zero_constDet hδ Q w m hw hm hcapQ hclock hoptQ hdetQ
    s p j i hps hjs his hjp hip (Ne.symm hji) hcover' hpos
    (hnon p (Ne.symm hip) hp) (hnon j hji hj) hii hminQ

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_unique_active_max_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hminor : let J := rankThreeComplementJacobian l V
      ∃ i j p q : Fin 3, J i p * J j q ≠ J i q * J j p)
    (hpos : 0 < w (l.succAbove a))
    (p : Fin 4) (hps : p ≠ l.succAbove a)
    (hp : hessian (initialForm w m P) p p ≠ 0)
    (hsmall : ∀ i, i ≠ l.succAbove a → i ≠ p →
      hessian (initialForm w m P) i i ≠ 0 ∧ w i < w p) :
    False := by
  classical
  let L := initialForm w m P
  let s := l.succAbove a
  let H := hessian L
  let v : Fin 4 → ℤ := fun i => if i = s then 0 else w p
  change p ≠ s at hps
  have hs (i j : Fin 4) : H i j = H j i := pderiv_comm_backport _ _ _
  have hmin := rankThree_rankTwoVelocity_restrictedMinors_zero L l a V hVl hVk
    hreg hV hminor
  have hL : MvPolynomial.IsWeightedHomogeneous w L m :=
    initialForm_isWeightedHomogeneous w m P
  have hmix (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) : H i p ≠ 0 := by
    intro hz
    have he := hmin p i p i hps his hps his
    change H p p * H i i = H p i * H i p at he
    rw [hz,mul_zero] at he
    exact (mul_ne_zero hp (hsmall i his hip).1) he
  have hratio (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) :
      ∃ n t : ℕ, ∃ c e : K, c ≠ 0 ∧ e ≠ 0 ∧
        w p - w i = ((t : ℤ)-(n : ℤ))*w s ∧
        H i p * MvPolynomial.monomial (Finsupp.single s n) c =
          H p p * MvPolynomial.monomial (Finsupp.single s t) e := by
    have he := rankThree_rankTwoVelocity_weightedRatio L w m hw hL l a V
      hVl hVk hreg hV hminor p i hps his hip hp (hmix i his hip)
    rcases he with ⟨hz,_⟩ | ⟨_,hn⟩
    · exact (ne_of_gt hpos hz).elim
    · exact hn
  have hgap (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) :
      w s ≤ w p - w i := by
    obtain ⟨n,t,c,e,hc,he,hd,_⟩ := hratio i his hip
    have hlt := (hsmall i his hip).2
    have hspos : 0 < w s := hpos
    have hprod : 0 < ((t : ℤ)-(n : ℤ))*w s := by rw [← hd]; omega
    have hdiff : 1 ≤ (t : ℤ)-(n : ℤ) := by
      by_contra hn
      have hnon : (t : ℤ)-(n : ℤ) ≤ 0 := by omega
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hnon (le_of_lt hspos))) hprod
    rw [hd]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff (le_of_lt hspos)
  have hvs : v s = 0 := by simp [v]
  have hvp : v p = w p := by simp [v,hps]
  have hvnon (i : Fin 4) : 0 ≤ v i := by
    by_cases hi : i = s <;> simp [v,hi,hw p]
  have hvle (i : Fin 4) : v i ≤ m := by
    have hpw := weightCap_coordinate_le_constDet hδ P w m hw hcap hdet p
    by_cases hi : i = s <;> simp [v,hi,le_of_lt hm,hpw]
  have hrows (i j : Fin 4) (his : i ≠ s) (hip : i ≠ p) (hjs : j ≠ s)
      (hij : H i j ≠ 0) :
      v i ≤ v p ∧ ∃ n t : ℕ, ∃ c e : K, c ≠ 0 ∧
        H i j * MvPolynomial.monomial (Finsupp.single s n) c =
          H p j * MvPolynomial.monomial (Finsupp.single s t) e := by
    obtain ⟨n,t,c,e,hc,he,hd,hcross⟩ := hratio i his hip
    refine ⟨by rw [hvp]; change (if i = s then 0 else w p) ≤ w p; rw [if_neg his],n,t,c,e,hc,?_⟩
    have hrow := hmin p i p j hps his hps hjs
    change H p p * H i j = H p j * H i p at hrow
    apply mul_left_cancel₀ hp
    calc
      H p p * (H i j * MvPolynomial.monomial (Finsupp.single s n) c) =
          H p j * (H i p * MvPolynomial.monomial (Finsupp.single s n) c) := by
        rw [← mul_assoc, hrow, mul_assoc]
      _ = H p j * (H p p * MvPolynomial.monomial (Finsupp.single s t) e) := by rw [hcross]
      _ = H p p * (H p j * MvPolynomial.monomial (Finsupp.single s t) e) := by ring
  have hcapv : IsWeightLE v m L :=
    rankThree_support_cap_of_monomial_rows L w v m hw
      (isWeightLE_of_isWeightedHomogeneous hL) s p hps hvs hvp hvle hrows
  let d : Fin 4 → ℤ := fun i => v i - w i
  have hds : d s = -w s := by change v s - w s = _; rw [hvs,zero_sub]
  have hdp : d p = 0 := by change v p - w p = _; rw [hvp,sub_self]
  have hdge (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) : w s ≤ d i := by
    change w s ≤ v i - w i
    rw [show v i = w p by simp [v,his]]
    exact hgap i his hip
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hps
  have hsum : 0 < ∑ i : Fin 4, d i := by
    rw [Fin.sum_univ_succAbove d s, hds]
    rw [Fin.sum_univ_succAbove (fun i : Fin 3 => d (s.succAbove i)) b]
    change 0 < -w s + (d (s.succAbove b) +
      ∑ i : Fin 2, d (s.succAbove (b.succAbove i)))
    rw [hb,hdp,zero_add,Fin.sum_univ_two]
    have he (i : Fin 2) : w s ≤ d (s.succAbove (b.succAbove i)) := by
      apply hdge
      · exact Fin.succAbove_ne _ _
      · intro h
        have hh : s.succAbove (b.succAbove i) = s.succAbove b := h.trans hb.symm
        exact (Fin.succAbove_ne b i) (Fin.succAbove_right_injective hh)
    have hh0 := he 0
    have hh1 := he 1
    have hsp : 0 < w s := hpos
    omega
  obtain ⟨u,hu,hbad⟩ := globalWeightOptimum_no_improvingSlope P w d m
    hw hm hcap hclock hopt (by intro i hi; change 0 ≤ v i-w i; rw [hi,sub_zero]; exact hvnon i)
    hsum
  have hweight : Finsupp.weight w u = m :=
    ((mem_support_initialForm_iff w m P u).mp hu).2
  have hfun : d = (fun i => (1 : ℤ)*v i + (-1)*w i) := by
    funext i
    simp [d,sub_eq_add_neg]
  rw [hfun,firstWall_weight_scaled_add,one_mul,neg_one_mul,hweight] at hbad
  have he := hcapv hu
  omega

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_rankTwoVelocity_positiveWeight_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (l : Fin 4) (a : Fin 3) (V : Fin 4 → E K)
    (hVl : V l = 1) (hVk : V (l.succAbove a) = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hminor : let J := rankThreeComplementJacobian l V
      ∃ i j p q : Fin 3, J i p * J j q ≠ J i q * J j p)
    (hpos : 0 < w (l.succAbove a)) :
    False := by
  classical
  let s := l.succAbove a
  let L := initialForm w m P
  have hmin := rankThree_rankTwoVelocity_restrictedMinors_zero L l a V hVl hVk
    hreg hV hminor
  have hnon (j : Fin 4) (hjs : j ≠ s) : hessian L j j ≠ 0 := by
    intro hj
    obtain ⟨p,i,hps,his,hip,hjp,hji,hcover⟩ :=
      rankThree_remaining_two_coordinates s j hjs
    have hp : hessian L p p ≠ 0 := by
      intro hz
      exact hjp (globalWeightOptimum_rankThree_restricted_atMostOne_zero P w m
        hw hm hcap hclock hopt s j p hjs hps hmin hj hz)
    have hi : hessian L i i ≠ 0 := by
      intro hz
      exact hji (globalWeightOptimum_rankThree_restricted_atMostOne_zero P w m
        hw hm hcap hclock hopt s j i hjs his hmin hj hz)
    exact globalWeightOptimum_rankThree_no_one_zero_constDet hδ P w m hw hm hcap hclock hopt hdet
      s p i j hps his hjs hip hjp hji hcover hpos hp hi hj hmin
  have hdistinct (p i : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hip : i ≠ p) :
      w i ≠ w p := by
    intro heq
    obtain ⟨q,j,hqs,hjs,hjq,hiq,hij,hcover⟩ :=
      rankThree_remaining_two_coordinates s i his
    have hpcover : p = q ∨ p = j := by
      rcases hcover p with h | h | h | h
      · exact (hps h).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (hip h.symm).elim
    rcases hpcover with h | h
    · subst q
      have hcover' (b : Fin 4) : b = s ∨ b = p ∨ b = i ∨ b = j := by
        rcases hcover b with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      exact globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet hδ P w m hw hm
        hcap hclock hopt hdet s p i j hps his hjs hip hjq (Ne.symm hij)
        hcover' hpos heq (hnon p hps) (hnon i his) (hnon j hjs) hmin
    · subst j
      have hcover' (b : Fin 4) : b = s ∨ b = p ∨ b = i ∨ b = q := by
        rcases hcover b with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      exact globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet hδ P w m hw hm
        hcap hclock hopt hdet s p i q hps his hqs hip (Ne.symm hjq) (Ne.symm hiq)
        hcover' hpos heq (hnon p hps) (hnon i his) (hnon q hqs) hmin
  let T := Finset.univ.filter (fun i : Fin 4 => i ≠ s)
  have hT : T.Nonempty :=
    ⟨s.succAbove 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.succAbove_ne _ _⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T w hT
  have hps : p ≠ s := (Finset.mem_filter.mp hp).2
  apply globalWeightOptimum_rankThree_no_unique_active_max_constDet hδ P w m hw hm
    hcap hclock hopt hdet l a V hVl hVk hreg hV hminor hpos p hps (hnon p hps)
  intro i his hip
  refine ⟨hnon i his,?_⟩
  exact lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,his⟩))
    (hdistinct p i hps his hip)

set_option maxHeartbeats 12000000 in
theorem structural_rankThree_no_rankTwoVelocity_of_noSplit_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
  · exact structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit_constDet hδ P w m hw hm
      hcap hclock hopt hdet hNoSplit l a V hVl hVk hreg hV hminor hz
  · exact globalWeightOptimum_rankThree_no_rankTwoVelocity_positiveWeight_constDet hδ P w m hw hm
      hcap hclock hopt hdet l a V hVl hVk hreg hV hminor
      (lt_of_le_of_ne (hw _) (Ne.symm hz))

set_option maxHeartbeats 12000000 in
theorem structural_rankThree_rankOne_frontier_of_noSplit_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
    globalWeightOptimum_rankThree_complementJacobian_ne_zero_constDet hδ P w m hw hm hcap
      hclock hopt hdet l hreg V hVl hV
  have h3 : J ^ 3 = 0 := rankThree_complement_cube_zero L l V hVl hreg hV
  have hmin (i j p q : Fin 3) : J i p * J j q = J i q * J j p := by
    by_contra hn
    exact structural_rankThree_no_rankTwoVelocity_of_noSplit_constDet hδ P w m hw hm hcap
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

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_affineKernelLine_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (l : Fin 4) (V : Fin 4 → E K)
    (hVl : V l = 1)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hsq : let J := rankThreeComplementJacobian l V; J * J = 0)
    (d e : Fin 4 → K) (hdl : d l = 1) (hel : e l = 0) (he0 : e ≠ 0)
    (t : E K) (hline : ∀ i, V i = algebraMap K (E K) (d i) +
      t * algebraMap K (E K) (e i)) :
    False := by
  classical
  let L := initialForm w m P
  let f := algebraMap (B K) (E K)
  let g := algebraMap K (E K)
  let H := ((hessian L).submatrix l.succAbove l.succAbove).map f
  let J := rankThreeComplementJacobian l V
  have hJ : J ≠ 0 :=
    globalWeightOptimum_rankThree_complementJacobian_ne_zero_constDet hδ P w m hw hm hcap
      hclock hopt hdet l hreg V hVl hV
  have hfac (a b : Fin 3) :
      J a b = rankThreePartial (l.succAbove b) t * g (e (l.succAbove a)) := by
    change rankThreePartial (l.succAbove b) (V (l.succAbove a)) = _
    rw [hline]
    change rankThreePartial (l.succAbove b)
      (algebraMap K (E K) (d (l.succAbove a)) + t * algebraMap K (E K) (e (l.succAbove a))) =
      rankThreePartial (l.succAbove b) t * algebraMap K (E K) (e (l.succAbove a))
    simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap,mul_zero,add_zero,zero_add]
    exact mul_comm _ _
  have hsome : ∃ b : Fin 3, rankThreePartial (l.succAbove b) t ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hJ
    ext a b
    rw [hfac,hn b,zero_mul]
    rfl
  obtain ⟨b,hb⟩ := hsome
  let z := rankThreePartial (l.succAbove b) t
  have hz : z ≠ 0 := hb
  have hiso := rankThree_velocity_column_isotropic H J
    (rankThree_complement_selfAdjoint L l V hVl hV) hsq b
  have hC (c : K) : f (MvPolynomial.C c) = g c :=
    (IsScalarTower.toAlgHom K (B K) (E K)).commutes c
  have hee : extremalHessianPair L e e = 0 := by
    apply IsFractionRing.injective (B K) (E K)
    unfold extremalHessianPair
    change f (∑ i : Fin 4, ∑ j : Fin 4,
      MvPolynomial.C (e i) * hessian L i j * MvPolynomial.C (e j)) = f 0
    simp only [map_sum,map_mul,hC,map_zero]
    rw [Fin.sum_univ_succAbove _ l]
    simp only [hel,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
    have hinner (i : Fin 3) :
        (∑ j : Fin 4, g (e (l.succAbove i)) * f (hessian L (l.succAbove i) j) * g (e j)) =
        ∑ j : Fin 3, g (e (l.succAbove i)) * H i j * g (e (l.succAbove j)) := by
      rw [Fin.sum_univ_succAbove _ l]
      simp only [hel,map_zero,mul_zero,zero_add]
      rfl
    simp only [hinner]
    have he : z * z * (∑ i : Fin 3, ∑ j : Fin 3,
        g (e (l.succAbove i)) * H i j * g (e (l.succAbove j))) = 0 := by
      calc
        _ = ∑ i : Fin 3, ∑ j : Fin 3, J i b * H i j * J j b := by
          simp only [Finset.mul_sum,hfac]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          change z * z * (g (e (l.succAbove i)) * H i j * g (e (l.succAbove j))) =
            (z * g (e (l.succAbove i))) * H i j * (z * g (e (l.succAbove j)))
          ring
        _ = 0 := hiso
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hz hz)
  have hpair (x y : Fin 4 → K) :
      f (extremalHessianPair L x y) =
        ∑ i : Fin 4, ∑ j : Fin 4, g (x i) * f (hessian L i j) * g (y j) := by
    unfold extremalHessianPair
    simp only [map_sum,map_mul,hC]
  have hk (x : Fin 4 → K) :
      f (extremalHessianPair L x d) + t * f (extremalHessianPair L x e) = 0 := by
    rw [hpair,hpair,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    have hi : (∑ j : Fin 4, f (hessian L i j) * V j) = 0 := congrFun hV i
    have hsum : (∑ j : Fin 4,
        (g (x i) * f (hessian L i j) * g (d j) +
        t * (g (x i) * f (hessian L i j) * g (e j)))) =
          g (x i) * (∑ j : Fin 4, f (hessian L i j) * V j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hline]
      ring
    rw [hsum,hi,mul_zero]
  have hed : extremalHessianPair L e d = 0 := by
    apply IsFractionRing.injective (B K) (E K)
    have he := hk e
    rw [hee,map_zero,mul_zero,add_zero] at he
    simpa only [map_zero] using he
  have hde : extremalHessianPair L d e = 0 := by
    rw [← hed]
    unfold extremalHessianPair
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show hessian L j i = hessian L i j from pderiv_comm_backport _ _ _]
    ring
  have hdd : extremalHessianPair L d d = 0 := by
    apply IsFractionRing.injective (B K) (E K)
    have he := hk d
    rw [hde,map_zero,mul_zero,add_zero] at he
    simpa only [map_zero] using he
  let U := Submodule.span K ({d,e} : Set (Fin 4 → K))
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hdl
    exact zero_ne_one hdl
  have hspan (c : K) : e ≠ c • d := by
    intro he
    have hh := congrFun he l
    change e l = c * d l at hh
    rw [hel,hdl,mul_one] at hh
    apply he0
    rw [he,← hh,zero_smul]
  exact globalWeightOptimum_no_constant_isotropicPlane P w m hw hm hcap hclock hopt
    U d e (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    hd0 hspan (extremalHessianPair_span_pair_zero L d e hdd hde hed hee)

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_rankOne_regularActive_oriented_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (l s i k : Fin 4)
    (hsl : s ≠ l) (hil : i ≠ l) (hkl : k ≠ l)
    (his : i ≠ s) (hks : k ≠ s) (hik : i ≠ k)
    (hcover : ∀ a : Fin 4, a = s ∨ a = l ∨ a = i ∨ a = k)
    (V : Fin 4 → E K) (hVl : V l = 1) (hVs : V s = 0)
    (hreg : (hessian (initialForm w m P)).adjugate l l ≠ 0)
    (hV : (hessian (initialForm w m P)).map (algebraMap (B K) (E K)) *ᵥ V = 0)
    (hactive : rankTwoPrincipalPivot (hessian (initialForm w m P)) i k ≠ 0)
    (hsq : let J := rankThreeComplementJacobian l V; J * J = 0)
    (r : E K)
    (hrel : ∀ j, j ≠ l → rankThreePartial j (V k) = r * rankThreePartial j (V i))
    (htrace : rankThreePartial i (V i) + rankThreePartial k (V k) = 0)
    (hiso : let f := algebraMap (B K) (E K); let L := initialForm w m P
      f (hessian L i i) + 2*r*f (hessian L i k) + r*r*f (hessian L k k) = 0) :
    False := by
  classical
  let L := initialForm w m P
  have hconstl (j : Fin 4) : rankThreePartial j (V l) = 0 := by
    rw [hVl,Derivation.map_one_eq_zero]
  have hconsts (j : Fin 4) : rankThreePartial j (V s) = 0 := by
    rw [hVs,map_zero]
  have hsum (F : Fin 4 → E K) : ∑ a, F a = F s + F l + F i + F k := by
    have hu : (Finset.univ : Finset (Fin 4)) = {s,l,i,k} := by
      ext a
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      exact hcover a
    rw [hu,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
    · ring
    · simp [hik]
    · simp [Ne.symm hil,Ne.symm hkl]
    · simp [hsl,Ne.symm his,Ne.symm hks]
  have hacc (b : Fin 4) : rankThreePartial l (V b) +
      V i * rankThreePartial i (V b) + V k * rankThreePartial k (V b) = 0 := by
    have he := rankThree_normalizedKernel_acceleration_zero L l hreg V hVl hV b
    rw [hsum,hVs,hVl,zero_mul,one_mul,zero_add] at he
    exact he
  have hall (j : Fin 4) : rankThreePartial j (V k) = r * rankThreePartial j (V i) := by
    by_cases hj : j = l
    · subst j
      have ha := hacc i
      have hb := hacc k
      rw [hrel i hil,hrel k hkl] at hb
      linear_combination hb - r*ha
    · exact hrel j hj
  by_cases hvar : rankThreePartial k (V i) = 0
  · have hii : rankThreePartial i (V i) = 0 := by
      rw [hall k,hvar,mul_zero,add_zero] at htrace
      exact htrace
    have hik' : rankThreePartial i (V k) = 0 := by rw [hall i,hii,mul_zero]
    have hkk : rankThreePartial k (V k) = 0 := by rw [hall k,hvar,mul_zero]
    have hli : rankThreePartial l (V i) = 0 := by
      have he := hacc i
      rwa [hii,hvar,mul_zero,mul_zero,add_zero,add_zero] at he
    have hlk : rankThreePartial l (V k) = 0 := by rw [hall l,hli,mul_zero]
    have hrelative (a : Fin 4) (ha : a ≠ s) (b : Fin 4) :
        rankThreePartial a (V b) = 0 := by
      rcases hcover b with hb | hb | hb | hb
      · rw [hb,hconsts]
      · rw [hb,hconstl]
      · subst b
        rcases hcover a with hh | hh | hh | hh
        · exact (ha hh).elim
        · rw [hh,hli]
        · rw [hh,hii]
        · rw [hh,hvar]
      · subst b
        rcases hcover a with hh | hh | hh | hh
        · exact (ha hh).elim
        · rw [hh,hlk]
        · rw [hh,hik']
        · rw [hh,hkk]
    obtain ⟨d,hd,hker⟩ := rankThree_oneVariableKernel_constant L s l i k his hks hik
      hcover hactive V hVs hVl hV hrelative
    exact hd (globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap
      hclock hopt hdet d hker)
  · obtain ⟨_,hrk⟩ := rankThree_rankOne_regularActiveSlope_constant L i k hik
      (V i) (V k) r hall htrace hvar hiso hactive
    have hrall (j : Fin 4) : rankThreePartial j r = 0 := by
      have he := rankThree_proportionalDifferential_slope (V i) (V k) r hall j k
      rw [hrk,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right hvar
    obtain ⟨c,hc⟩ := rankOnePartial_constants r hrall
    have hdiff (j : Fin 4) :
        rankThreePartial j (V k - algebraMap K (E K) c * V i) = 0 := by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap,
        mul_zero,add_zero,hall,hc,sub_self]
    obtain ⟨b,hb⟩ := rankOnePartial_constants
      (V k - algebraMap K (E K) c * V i) hdiff
    let d : Fin 4 → K := Pi.single l 1 + Pi.single k b
    let e : Fin 4 → K := Pi.single i 1 + Pi.single k c
    have hdl : d l = 1 := by simp [d,Ne.symm hkl]
    have hel : e l = 0 := by simp [e,Ne.symm hil,Ne.symm hkl]
    have hei : e i = 1 := by simp [e,hik]
    have he0 : e ≠ 0 := by
      intro hz
      rw [hz] at hei
      exact zero_ne_one hei
    apply globalWeightOptimum_rankThree_no_affineKernelLine_constDet hδ P w m hw hm hcap
      hclock hopt hdet l V hVl hreg hV hsq d e hdl hel he0 (V i)
    intro j
    rcases hcover j with hj | hj | hj | hj
    · subst j
      simp [d,e,hVs,hsl,Ne.symm hks,Ne.symm his]
    · subst j
      rw [hVl,hdl,hel,map_one,map_zero,mul_zero,add_zero]
    · subst j
      simp [d,e,hil,hik]
    · subst j
      have hd : d k = b := by simp [d,hkl]
      have he : e k = c := by simp [e,Ne.symm hik]
      rw [hd,he]
      linear_combination hb

set_option maxHeartbeats 12000000 in
theorem structural_rankThree_no_regularActive_of_noSplit_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
    structural_rankThree_rankOne_frontier_of_noSplit_constDet hδ P w m hw hm hcap hclock hopt hdet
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
    exact globalWeightOptimum_rankThree_rankOne_regularActive_oriented_constDet hδ P w m hw hm hcap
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

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_no_restrictedRankOne_positiveWeight_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s : Fin 4)
    (hmin : let L := initialForm w m P
      ∀ i j p q : Fin 4, i ≠ s → j ≠ s → p ≠ s → q ≠ s →
        hessian L i p * hessian L j q = hessian L i q * hessian L j p)
    (hpos : 0 < w s) :
    False := by
  classical
  let L := initialForm w m P
  have hnon (j : Fin 4) (hjs : j ≠ s) : hessian L j j ≠ 0 := by
    intro hj
    obtain ⟨p,i,hps,his,hip,hjp,hji,hcover⟩ :=
      rankThree_remaining_two_coordinates s j hjs
    have hp : hessian L p p ≠ 0 := by
      intro hz
      exact hjp (globalWeightOptimum_rankThree_restricted_atMostOne_zero P w m
        hw hm hcap hclock hopt s j p hjs hps hmin hj hz)
    have hi : hessian L i i ≠ 0 := by
      intro hz
      exact hji (globalWeightOptimum_rankThree_restricted_atMostOne_zero P w m
        hw hm hcap hclock hopt s j i hjs his hmin hj hz)
    exact globalWeightOptimum_rankThree_no_one_zero_constDet hδ P w m hw hm hcap hclock hopt hdet
      s p i j hps his hjs hip hjp hji hcover hpos hp hi hj hmin
  have hdistinct (p i : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hip : i ≠ p) :
      w i ≠ w p := by
    intro heq
    obtain ⟨q,j,hqs,hjs,hjq,hiq,hij,hcover⟩ :=
      rankThree_remaining_two_coordinates s i his
    have hpcover : p = q ∨ p = j := by
      rcases hcover p with h | h | h | h
      · exact (hps h).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (hip h.symm).elim
    rcases hpcover with h | h
    · subst q
      have hcover' (b : Fin 4) : b = s ∨ b = p ∨ b = i ∨ b = j := by
        rcases hcover b with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      exact globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet hδ P w m hw hm
        hcap hclock hopt hdet s p i j hps his hjs hip hjq (Ne.symm hij)
        hcover' hpos heq (hnon p hps) (hnon i his) (hnon j hjs) hmin
    · subst j
      have hcover' (b : Fin 4) : b = s ∨ b = p ∨ b = i ∨ b = q := by
        rcases hcover b with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      exact globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet hδ P w m hw hm
        hcap hclock hopt hdet s p i q hps his hqs hip (Ne.symm hjq) (Ne.symm hiq)
        hcover' hpos heq (hnon p hps) (hnon i his) (hnon q hqs) hmin
  let T := Finset.univ.filter (fun i : Fin 4 => i ≠ s)
  have hT : T.Nonempty :=
    ⟨s.succAbove 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.succAbove_ne _ _⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T w hT
  have hps : p ≠ s := (Finset.mem_filter.mp hp).2
  have hsmall (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) : w i < w p :=
    lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,his⟩))
      (hdistinct p i hps his hip)
  obtain ⟨i,j,his,hjs,hji,hpi,hpj,hcover⟩ := rankThree_remaining_two_coordinates s p hps
  have hgap (i : Fin 4) (his : i ≠ s) (hip : i ≠ p) : w s ≤ w p - w i := by
    have hmix : hessian L i p ≠ 0 := by
      intro hz
      have he := hmin p i p i hps his hps his
      rw [hz,mul_zero] at he
      exact (mul_ne_zero (hnon p hps) (hnon i his)) he
    rcases rankThree_restricted_weightedRatio L w m hw
      (initialForm_isWeightedHomogeneous w m P) s hmin p i hps his hip
      (hnon p hps) hmix with ⟨hz,_⟩ | ⟨_,n,t,c,e,hc,he,hd,_⟩
    · omega
    · have hprod : 0 < ((t : ℤ)-(n : ℤ))*w s := by rw [← hd]; exact sub_pos.mpr (hsmall i his hip)
      have hdiff : 1 ≤ (t : ℤ)-(n : ℤ) := by
        by_contra hn
        have hn' : (t : ℤ)-(n : ℤ) ≤ 0 := by omega
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn' (le_of_lt hpos))) hprod
      rw [hd]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff (le_of_lt hpos)
  have hbound := globalWeightOptimum_rankThree_restricted_no_gain_constDet hδ P w m hw hm hcap
    hclock hopt hdet s p hps hpos (hnon p hps) hmin
  have hsums (f : Fin 4 → ℤ) : ∑ a, f a = f s + f i + f j + f p := by
    have hu : (Finset.univ : Finset (Fin 4)) = {s,i,j,p} := by
      ext a
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      exact hcover a
    rw [hu,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
    · ring
    · simp [Ne.symm hpj]
    · simp [Ne.symm hji,Ne.symm hpi]
    · simp [Ne.symm his,Ne.symm hjs,Ne.symm hps]
  rw [hsums,hsums] at hbound
  have hcollapse (a : Fin 4) (ha : a ≠ s) :
      rankThreeCollapsedWeight (initialForm w m P) w m s p a = w p := by
    have hn : hessian (initialForm w m P) a a ≠ 0 := hnon a ha
    simp only [rankThreeCollapsedWeight,if_neg ha,if_neg hn]
  have hz : rankThreeCollapsedWeight (initialForm w m P) w m s p s = 0 := by
    simp [rankThreeCollapsedWeight]
  rw [hz,hcollapse i his,hcollapse j hjs,hcollapse p hps] at hbound
  have hi := hgap i his (Ne.symm hpi)
  have hj := hgap j hjs (Ne.symm hpj)
  omega

set_option maxHeartbeats 12000000 in
theorem structural_rankThree_zeroWeight_relative_frontier_of_noSplit_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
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
  have hs := structural_rankThree_no_regularActive_of_noSplit_constDet hδ P w m hw hm hcap
    hclock hopt hdet hNoSplit l a V hVl hVk hreg hV
  have hmin := rankThree_activePivot_zero_restrictedMinors L l a V hVl hVk hV hs
  have hws : w s = 0 := by
    by_contra hz
    exact globalWeightOptimum_rankThree_no_restrictedRankOne_positiveWeight_constDet hδ P w m
      hw hm hcap hclock hopt hdet s hmin (lt_of_le_of_ne (hw s) (Ne.symm hz))
  have hnon (i : Fin 4) (his : i ≠ s) : hessian L i i ≠ 0 := by
    intro hz
    exact hNoSplit i s his (globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow_constDet hδ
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

set_option maxHeartbeats 12000000 in
theorem rankThree_zeroWeight_degreeTwo_impossible_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ) (s p : Fin 4)
    (hps : p ≠ s) (hw : ∀ i, 0 ≤ w i)
    (hws : w s = 0) (heq : ∀ i, i ≠ s → w i = w p)
    (hm : m = 2 * w p) (hcap : IsWeightLE w m P)
    (hdet : hessianDeterminant P = C δ)
    (hnon : hessian (initialForm w m P) p p ≠ 0)
    (hmin : let L := initialForm w m P
      ∀ i j a b : Fin 4, i ≠ s → j ≠ s → a ≠ s → b ≠ s →
        hessian L i a * hessian L j b = hessian L i b * hessian L j a) :
    False := by
  classical
  let L := initialForm w m P
  let f := algebraMap (B K) (E K)
  let H := (hessian P).map f
  have he (i j : Fin 4) (hi : i ≠ s) (hj : j ≠ s) :
      hessian L i j = hessian P i j := by
    have hz : m-w i-w j = 0 := by rw [hm,heq i hi,heq j hj]; ring
    have hb : IsWeightLE w 0 (hessian P i j) := by
      rw [← hz]
      exact hcap.hessian_entry i j
    have hh : (hessian P i j).IsWeightedHomogeneous w 0 := by
      intro u hu
      have hle := hb (MvPolynomial.mem_support_iff.mpr hu)
      have hge : 0 ≤ Finsupp.weight w u := by
        rw [Finsupp.weight_apply,Finsupp.sum]
        exact Finset.sum_nonneg (fun a _ => nsmul_nonneg (hw a) _)
      omega
    change hessian (initialForm w m P) i j = _
    rw [hessian_initialForm_entry,hz,initialForm_eq_self_of_isWeightedHomogeneous hh]
  have hp : H p p ≠ 0 := by
    change f (hessian P p p) ≠ 0
    rw [← he p p hps hps]
    simpa only [map_zero] using (IsFractionRing.injective (B K) (E K)).ne hnon
  have hmin' (i j a b : Fin 4) (hi : i ≠ s) (hj : j ≠ s)
      (ha : a ≠ s) (hb : b ≠ s) : H i a * H j b = H i b * H j a := by
    change f (hessian P i a) * f (hessian P j b) =
      f (hessian P i b) * f (hessian P j a)
    rw [← he i a hi ha,← he j b hj hb,← he i b hi hb,← he j a hj ha,
      ← map_mul,← map_mul,hmin i j a b hi hj ha hb]
  obtain ⟨i,k,his,hks,hki,hpi,hpk,_⟩ := rankThree_remaining_two_coordinates s p hps
  have hd := rankThree_borderedRankOne_det_zero H s p i k hps his hks
    (Ne.symm hpi) (Ne.symm hpk) (Ne.symm hki) hp hmin'
  have hδ' : H.det = f (C δ) := by
    change (f.mapMatrix (hessian P)).det = f (C δ)
    rw [← f.map_det]
    change f (hessianDeterminant P) = f (C δ)
    rw [hdet]
  have hn : f (C δ) ≠ 0 := by
    intro hz
    exact (MvPolynomial.C_ne_zero.mpr hδ) ((IsFractionRing.injective (B K) (E K)) (hz.trans (map_zero f).symm))
  exact hn (hδ'.symm.trans hd)

set_option maxHeartbeats 12000000 in
theorem rankThree_relativePhase_no_affineRelation_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ j, 0 ≤ w j) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ j, w j))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p i k : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hks : k ≠ s)
    (hip : i ≠ p) (hkp : k ≠ p) (hki : k ≠ i)
    (r : Fin 4 → E K)
    (hgrad : ∀ j, j ≠ s →
      algebraMap (B K) (E K) (pderiv j (initialForm w m P)) =
      r j * algebraMap (B K) (E K) (pderiv p (initialForm w m P)))
    (B₀ C₀ : K) :
    r k ≠ algebraMap K (E K) B₀ + algebraMap K (E K) C₀ * r i := by
  classical
  intro he
  let L := initialForm w m P
  let f := algebraMap (B K) (E K)
  let g := algebraMap K (E K)
  have hC (a : K) : f (MvPolynomial.C a) = g a :=
    (IsScalarTower.toAlgHom K (B K) (E K)).commutes a
  have hpoly : pderiv k L = MvPolynomial.C B₀ * pderiv p L +
      MvPolynomial.C C₀ * pderiv i L := by
    apply IsFractionRing.injective (B K) (E K)
    change f (pderiv k L) = f (MvPolynomial.C B₀ * pderiv p L +
      MvPolynomial.C C₀ * pderiv i L)
    simp only [map_add,map_mul,hC]
    rw [hgrad k hks,hgrad i his,he]
    ring
  have hh (j : Fin 4) : hessian L j k =
      MvPolynomial.C B₀ * hessian L j p + MvPolynomial.C C₀ * hessian L j i := by
    have hd := congrArg (pderiv j) hpoly
    simp only [map_add,MvPolynomial.pderiv_C_mul,← hessian_apply] at hd
    rw [show hessian L j k = hessian L k j from pderiv_comm_backport _ _ _,
      show hessian L j p = hessian L p j from pderiv_comm_backport _ _ _,
      show hessian L j i = hessian L i j from pderiv_comm_backport _ _ _]
    exact hd
  let d : Fin 4 → K := Pi.single k 1 - Pi.single p B₀ - Pi.single i C₀
  have hd (j : Fin 4) :
      MvPolynomial.C (d j) =
        (Pi.single k 1 : Fin 4 → B K) j -
          (Pi.single p (MvPolynomial.C B₀) : Fin 4 → B K) j -
          (Pi.single i (MvPolynomial.C C₀) : Fin 4 → B K) j := by
    by_cases hj : j = k
    · subst j
      simp [d,hkp,hki]
    · by_cases hjp : j = p
      · subst j
        simp [d,Ne.symm hkp,Ne.symm hip]
      · by_cases hji : j = i
        · subst j
          simp [d,Ne.symm hki,hip]
        · simp [d,hj,hjp,hji]
  have hvec : (fun j => MvPolynomial.C (d j)) =
      (Pi.single k 1 : Fin 4 → B K) -
        (Pi.single p (MvPolynomial.C B₀) : Fin 4 → B K) -
        (Pi.single i (MvPolynomial.C C₀) : Fin 4 → B K) := funext hd
  have hker : hessian L *ᵥ (fun j => MvPolynomial.C (d j)) = 0 := by
    rw [hvec,Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_single,
      Matrix.mulVec_single,Matrix.mulVec_single]
    funext j
    change hessian L j k * 1 - hessian L j p * MvPolynomial.C B₀ -
      hessian L j i * MvPolynomial.C C₀ = 0
    rw [hh j]
    ring
  have hd0 := globalWeightOptimum_no_constantHessianKernel_constDet hδ P w m hw hm hcap hclock
    hopt hdet d hker
  have hdk : d k = 1 := by simp [d,hkp,hki]
  rw [hd0] at hdk
  exact zero_ne_one hdk

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_relativeWronskian_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ j, 0 ≤ w j) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ j, w j))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p i k : Fin 4) (hps : p ≠ s) (his : i ≠ s) (hks : k ≠ s)
    (hip : i ≠ p) (hkp : k ≠ p) (hki : k ≠ i)
    (r : Fin 4 → E K)
    (hgrad : ∀ j, j ≠ s →
      algebraMap (B K) (E K) (pderiv j (initialForm w m P)) =
      r j * algebraMap (B K) (E K) (pderiv p (initialForm w m P)))
    (hconst : ∀ j, j ≠ s → ∀ t, rankThreePartial j (r t) = 0) :
    rankThreePartial s (r i) * rankThreePartial s (rankThreePartial s (r k)) -
      rankThreePartial s (r k) * rankThreePartial s (rankThreePartial s (r i)) ≠ 0 := by
  apply rankThree_relativeWronskian_ne_zero s (r i) (r k)
    (fun j hj => hconst j hj i) (fun j hj => hconst j hj k)
  · intro a he
    have hn := rankThree_relativePhase_no_affineRelation_constDet hδ P w m hw hm hcap hclock
      hopt hdet s p k i hps hks his hkp hip (Ne.symm hki) r hgrad a 0
    apply hn
    simpa only [map_zero,zero_mul,add_zero] using he
  · exact rankThree_relativePhase_no_affineRelation_constDet hδ P w m hw hm hcap hclock
      hopt hdet s p i k hps his hks hip hkp hki r hgrad

set_option maxHeartbeats 12000000 in
theorem rankThree_affine_det_constDet (hδ : δ ≠ 0)
    (M : Matrix (Fin 4) (Fin 4) K) (t : Fin 4 → K) (P : B K)
    (hdet : hessianDeterminant P = C δ) :
    hessianDeterminant (rankThreeAffineSubstitution M t P) =
      MvPolynomial.C (M.det ^ 2 * δ) := by
  unfold hessianDeterminant
  rw [rankThree_affine_hessian,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  change ((MvPolynomial.C : K →+* B K).mapMatrix M).det *
    ((rankThreeAffineSubstitution M t).toRingHom.mapMatrix (hessian P)).det *
    ((MvPolynomial.C : K →+* B K).mapMatrix M).det = _
  rw [← RingHom.map_det,← RingHom.map_det]
  change MvPolynomial.C M.det *
    rankThreeAffineSubstitution M t (hessianDeterminant P) *
      MvPolynomial.C M.det = _
  rw [hdet, show rankThreeAffineSubstitution M t (C δ) = C δ from
    (rankThreeAffineSubstitution M t).commutes δ, map_mul, map_pow]
  ring

set_option maxHeartbeats 12000000 in
theorem rankThree_clearedPhase_normalize_impossible_constDet (hδ : δ ≠ 0)
    (P q a b D N : B K) (e : Fin 4 ≃ Fin 4) (n : ℕ) (hn : 3 ≤ n)
    (hdet : hessianDeterminant P = C δ)
    (hcap : IsWeightLE (fun i => if i = e 0 then 0 else 1) (n : ℤ) P)
    (hq : q ≠ 0) (hD : D ≠ 0) (hN : N ≠ 0)
    (hrel : ∀ j, j ≠ e 0 → pderiv j q = 0 ∧ pderiv j a = 0 ∧ pderiv j b = 0)
    (hrelDN : ∀ j, j ≠ e 0 → pderiv j D = 0 ∧ pderiv j N = 0)
    (hW : rankThreePhaseJetDet (e 0) q a b ≠ 0)
    (heq : D * initialForm (fun i => if i = e 0 then 0 else 1) (n : ℤ) P =
      N * (q*X (e 1)+a*X (e 2)+b*X (e 3))^n) :
    False := by
  classical
  let s := e 0
  let v : Fin 4 → ℤ := fun i => if i = s then 0 else 1
  obtain ⟨x,hqx,hWx,hDN⟩ := rankThree_phaseJet_regularPoint s q a b (D*N)
    hq hW (mul_ne_zero hD hN)
  rw [map_mul] at hDN
  have hDx := (mul_ne_zero_iff.mp hDN).1
  have hNx := (mul_ne_zero_iff.mp hDN).2
  obtain ⟨M,hM,hrelR,hR0,hR1,hR2⟩ :=
    rankThree_phaseJet_normalize s x q a b hWx hrel
  let R : Fin 3 → B K := fun j =>
    ∑ i : Fin 3, MvPolynomial.C (M i j) * (![q,a,b] : Fin 3 → B K) i
  obtain ⟨A,t,hA,ht,hrow,hX0,hX⟩ := rankThree_jetAffineChart e x M hM
  let F := rankThreeAffineSubstitution A t
  let z : Fin 4 → B K := fun i =>
    MvPolynomial.C (t i) + ∑ j : Fin 4, MvPolynomial.C (A i j)*X j
  let Q := F P
  have hFX (i : Fin 4) : F (X i) = z i := MvPolynomial.aeval_X z i
  have hz (i : Fin 4) : (z i).IsWeightedHomogeneous rankThreeWallDegree (v i) := by
    rw [← hFX]
    by_cases hi : i = s
    · subst i
      rw [show v s = 0 by simp [v]]
      change (F (X (e 0))).IsWeightedHomogeneous rankThreeWallDegree 0
      rw [hX0]
      exact (MvPolynomial.isWeightedHomogeneous_C _ _).add
        (MvPolynomial.isWeightedHomogeneous_X K rankThreeWallDegree 0)
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show e.symm i ≠ 0 from by
        intro h
        apply hi
        simpa only [Equiv.apply_symm_apply] using congrArg e h)
      have hij : i = e j.succ := by
        have h := congrArg e hj
        simpa only [Fin.succAbove_zero,Equiv.apply_symm_apply] using h.symm
      rw [show v i = 1 by simp [v,hi],hij,hX]
      apply MvPolynomial.IsWeightedHomogeneous.sum Finset.univ
      intro k _
      have hXk : (X k.succ : B K).IsWeightedHomogeneous rankThreeWallDegree 1 := by
        have hk : rankThreeWallDegree k.succ = 1 := by simp [rankThreeWallDegree]
        rw [← hk]
        exact MvPolynomial.isWeightedHomogeneous_X K _ _
      simpa only [zero_add] using (MvPolynomial.isWeightedHomogeneous_C _ _).mul hXk
  have hcapQ : IsWeightLE rankThreeWallDegree (n : ℤ) Q :=
    rankThree_homogeneousSubstitution_cap v rankThreeWallDegree z hz (n : ℤ) P hcap
  have hface : initialForm rankThreeWallDegree (n : ℤ) Q =
      F (initialForm v (n : ℤ) P) :=
    rankThree_homogeneousSubstitution_initialForm v rankThreeWallDegree z hz (n : ℤ) P
  have hdetQ : hessianDeterminant Q = MvPolynomial.C (A.det ^ 2 * δ) :=
    rankThree_affine_det_constDet hδ A t P hdet
  have hRjet (j : Fin 3) :=
    rankThree_affine_relative A t x s hrow ht (R j) (hrelR j)
  let S : Fin 3 → B K := fun j => F (R j)
  obtain ⟨hScap,hStop⟩ := rankThree_relativeJet_slope S
    (fun j => (hRjet j).1)
    (fun j => (hRjet j).2.2.2.1.trans (hR0 j))
    (fun j => (hRjet j).2.2.2.2.1.trans (hR1 j))
    (fun j => (hRjet j).2.2.2.2.2.trans (hR2 j))
  let T := S 0*X 1+S 1*X 2+S 2*X 3
  obtain ⟨hTcap,hTtop⟩ := rankThree_normalizedPhase_slope S hScap hStop
  have hDjet := rankThree_affine_relative A t x s hrow ht D (fun j hj => (hrelDN j hj).1)
  have hNjet := rankThree_affine_relative A t x s hrow ht N (fun j hj => (hrelDN j hj).2)
  have hD0 := rankThree_relativePolynomial_slope (F D) 0 (MvPolynomial.aeval x D)
    hDjet.1 (fun j hj => (Nat.not_lt_zero j hj).elim) (by simpa using hDjet.2.2.2.1)
  have hN0 := rankThree_relativePolynomial_slope (F N) 0 (MvPolynomial.aeval x N)
    hNjet.1 (fun j hj => (Nat.not_lt_zero j hj).elim) (by simpa using hNjet.2.2.2.1)
  have hphase : F (q*X (e 1)+a*X (e 2)+b*X (e 3)) = T := by
    have hFC (c : K) : F (MvPolynomial.C c) = MvPolynomial.C c := by
      simpa only [MvPolynomial.algebraMap_eq] using F.commutes c
    have hRval (j : Fin 3) : F (R j) =
        MvPolynomial.C (M 0 j) * F q + MvPolynomial.C (M 1 j) * F a +
          MvPolynomial.C (M 2 j) * F b := by
      change F (∑ i : Fin 3, MvPolynomial.C (M i j) *
        (![q,a,b] : Fin 3 → B K) i) = _
      rw [Fin.sum_univ_three]
      change F (MvPolynomial.C (M 0 j) * q + MvPolynomial.C (M 1 j) * a +
        MvPolynomial.C (M 2 j) * b) = _
      simp only [map_add,map_mul,hFC]
    have hx (i : Fin 3) : F (X (e i.succ)) =
        MvPolynomial.C (M i 0) * X 1 + MvPolynomial.C (M i 1) * X 2 +
          MvPolynomial.C (M i 2) * X 3 := by
      have h := hX i
      simp only [Fin.sum_univ_three] at h
      exact h
    have hx1 := hx 0
    have hx2 := hx 1
    have hx3 := hx 2
    change F (X (e 1)) = _ at hx1
    change F (X (e 2)) = _ at hx2
    change F (X (e 3)) = _ at hx3
    change F (q*X (e 1)+a*X (e 2)+b*X (e 3)) =
      F (R 0)*X 1+F (R 1)*X 2+F (R 2)*X 3
    simp only [map_add,map_mul,hx1,hx2,hx3,hRval]
    ring
  have heq' := congrArg F heq
  change F (D * initialForm v (n : ℤ) P) =
    F (N * (q*X (e 1)+a*X (e 2)+b*X (e 3))^n) at heq'
  simp only [map_mul,map_pow,← hface,hphase] at heq'
  exact rankThree_normalized_clearedPhase_impossible Q (F D) (F N) T n hn
    (A.det^2 * δ) (MvPolynomial.aeval x D) (MvPolynomial.aeval x N)
    (mul_ne_zero (pow_ne_zero _ hA) hδ) hDx hNx hdetQ hcapQ
    (by simpa using hD0.1) (by simpa using hN0.1) hTcap
    (by simpa using hD0.2) (by simpa using hN0.2) hTtop heq'

set_option maxHeartbeats 12000000 in
theorem globalWeightOptimum_rankThree_zeroWeight_impossible_constDet (hδ : δ ≠ 0)
    (P : B K) (w : Fin 4 → ℤ) (m : ℤ)
    (hw : ∀ j, 0 ≤ w j) (hm : 0 < m)
    (hcap : IsWeightLE w m P)
    (hclock : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ j, w j))
    (hopt : IsGlobalWeightOptimum P w m) (hdet : hessianDeterminant P = C δ)
    (s p : Fin 4) (hps : p ≠ s) (hws : w s = 0)
    (hnon : ∀ j, j ≠ s → hessian (initialForm w m P) j j ≠ 0)
    (heq : ∀ j, j ≠ s → w j = w p)
    (hmin : ∀ i j a b : Fin 4, i ≠ s → j ≠ s → a ≠ s → b ≠ s →
      hessian (initialForm w m P) i a * hessian (initialForm w m P) j b =
      hessian (initialForm w m P) i b * hessian (initialForm w m P) j a) :
    False := by
  classical
  let L := initialForm w m P
  obtain ⟨n,hn,hwp,hmn,hL,hsupp⟩ := rankThree_relativeDegree P w m s p hps hw hm
    hws heq hcap (hnon p hps)
  have hn3 : 3 ≤ n := by
    by_contra hz
    have hn2 : n = 2 := by omega
    have htwo : m = 2*w p := by rw [hmn,hn2]; norm_num; ring
    exact rankThree_zeroWeight_degreeTwo_impossible_constDet hδ P w m s p hps hw hws heq
      htwo hcap hdet (hnon p hps) hmin
  obtain ⟨r,hrs,hrp,_,hgrad,hconst⟩ := rankThree_zeroWeight_gradient_ratios L w m
    hw hm (initialForm_isWeightedHomogeneous w m P) s p hps hws hnon hmin
  obtain ⟨c,hpower,hc,_⟩ := rankThree_relativePurePower L s p hps n hn hL
    r hrs hrp hgrad hconst
  obtain ⟨i,k,his,hks,hki,hip',hkp',hcover'⟩ :=
    rankThree_remaining_two_coordinates s p hps
  have hip : i ≠ p := Ne.symm hip'
  have hkp : k ≠ p := Ne.symm hkp'
  have hcover (j : Fin 4) : j = s ∨ j = p ∨ j = i ∨ j = k := by
    rcases hcover' j with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
  have hW := globalWeightOptimum_rankThree_relativeWronskian_constDet hδ P w m hw hm
    hcap hclock hopt hdet s p i k hps his hks hip hkp hki r hgrad hconst
  have hL0 : L ≠ 0 := by
    intro hz
    apply hnon p hps
    change pderiv p (pderiv p L) = 0
    rw [hz,map_zero,map_zero]
  obtain ⟨q,a,b,D,N,hq,hD,hN,hrel,hrelDN,ha,hb,hclear⟩ :=
    rankThree_relativePower_clear L s p i k hps his hks hip hkp hki hcover
      n r c hrs hrp hconst hc hL0 hpower
  have hjet := rankThree_phaseJetDet_ne_zero s q a b hq (r i) (r k) ha hb hW
  let f : Fin 4 → Fin 4 := ![s,p,i,k]
  have hf : Function.Surjective f := by
    intro j
    rcases hcover j with h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f
    ⟨Finite.injective_iff_surjective.mpr hf,hf⟩
  let v : Fin 4 → ℤ := fun j => if j = s then 0 else 1
  have hv (u : Fin 4 →₀ ℕ) : Finsupp.weight v u =
      (Finsupp.weight (rankThreeRelativeNatWeight s) u : ℕ) := by
    simpa only [one_mul] using rankThree_equalWeights_factor v s 1 (by simp [v])
      (fun j hj => by simp [v,hj]) u
  have hcapv : IsWeightLE v (n : ℤ) P := by
    intro u hu
    rw [hv]
    exact_mod_cast hsupp u hu
  have hface : initialForm v (n : ℤ) P = L := by
    ext u
    change coeff u (initialForm v (n : ℤ) P) = coeff u (initialForm w m P)
    rw [coeff_initialForm,coeff_initialForm]
    have hweights : Finsupp.weight w u = w p * Finsupp.weight v u := by
      rw [rankThree_equalWeights_factor w s (w p) hws heq,hv]
    rw [hweights,hmn]
    have hiff : w p * Finsupp.weight v u = w p * (n : ℤ) ↔
        Finsupp.weight v u = (n : ℤ) := by
      constructor
      · exact mul_left_cancel₀ (ne_of_gt hwp)
      · intro h
        rw [h]
    by_cases h : Finsupp.weight v u = (n : ℤ)
    · rw [if_pos h,if_pos (hiff.mpr h)]
    · rw [if_neg h,if_neg (fun he => h (hiff.mp he))]
  apply rankThree_clearedPhase_normalize_impossible_constDet hδ P q a b D N e n hn3 hdet
  · exact hcapv
  · exact hq
  · exact hD
  · exact hN
  · exact hrel
  · exact hrelDN
  · exact hjet
  · change D * initialForm v (n : ℤ) P = N * (q*X p+a*X i+b*X k)^n
    rw [hface]
    exact hclear

set_option maxHeartbeats 12000000 in
theorem exists_zeroClock_or_splitRow_chart_constDet (hδ : δ ≠ 0)
    (P : B K) (hdet : hessianDeterminant P = C δ) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, M.det = 1 ∧
      let Q := weightedLinearSubstitution M P
      (∃ (w : Fin 4 → ℤ) (m : ℤ), (∀ i, 0 ≤ w i) ∧ 0 < m ∧
        IsWeightLE w m Q ∧
        (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) = 0) ∨
      (∃ i s : Fin 4, i ≠ s ∧ ∀ j : Fin 4, j ≠ s → hessian Q i j = 0) := by
  classical
  obtain ⟨M,w,m,hM,hw,hm,hcap,hclock,hopt⟩ := exists_global_integralWeightOptimum P
  let Q := weightedLinearSubstitution M P
  have hdetQ : hessianDeterminant Q = C δ := by
    change hessianDeterminant (weightedLinearSubstitution M P) = C δ
    rw [weightedLinearSubstitution_det M hM, hdet]
    exact (weightedLinearSubstitution M).commutes δ
  have hoptQ : IsGlobalWeightOptimum Q w m := IsGlobalWeightOptimum.substitution hopt M hM
  by_cases hz : (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) = 0
  · exact ⟨M,hM,Or.inl ⟨w,m,hw,hm,hcap,hz⟩⟩
  have hpos : 0 < (Fintype.card (Fin 4) : ℤ)*m - 2*(∑ i, w i) := by omega
  let L := initialForm w m Q
  have hRank := globalWeightOptimum_rankThree_constDet hδ Q w m hw hm hcap hpos hoptQ hdetQ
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
  have hdet' : hessianDeterminant Q' = C δ := by
    change hessianDeterminant (weightedLinearSubstitution N Q) = C δ
    rw [weightedLinearSubstitution_det N hN, hdetQ]
    exact (weightedLinearSubstitution N).commutes δ
  have hopt' : IsGlobalWeightOptimum Q' w m := hoptQ.substitution N hN
  let L' := initialForm w m Q'
  let H := hessian L'
  have hcol : ∀ i, H.adjugate i k = 0 := by
    intro i
    change (hessian (initialForm w m (weightedLinearSubstitution N Q))).adjugate i k = 0
    rw [weightedLinearSubstitution_initialForm w N hblock]
    exact weightedLinearSubstitution_zero_adjugate_column L b k hbk hba i
  have hRank' := globalWeightOptimum_rankThree_constDet hδ Q' w m hw hm hcap' hpos hopt' hdet'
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
      structural_rankThree_zeroWeight_relative_frontier_of_noSplit_constDet hδ
        Q' w m hw hm hcap' hpos hopt' hdet' hNoSplit l a V hVl hVk' hl hV
    exact globalWeightOptimum_rankThree_zeroWeight_impossible_constDet hδ Q' w m hw hm hcap'
      hpos hopt' hdet' (l.succAbove a) l (Ne.symm (Fin.succAbove_ne l a))
      hws (fun j hj => (hnon j hj).1) (fun j hj => (hnon j hj).2) hmin
  refine ⟨M*N,by rw [Matrix.det_mul,hM,hN,mul_one],?_⟩
  rw [← weightedLinearSubstitution_comp]
  exact Or.inr hsplit

end
end HC4.Polynomial

#print axioms HC4.Polynomial.globalWeightOptimum_no_constant_partial_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineCoordinate_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_no_constantHessianKernel_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_exists_principalPivot_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineDirection_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineChart_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_coordinateImage_chart_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_constantImage_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankTwo_no_constantPivotSolution_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_not_rankAtMostTwo_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_complementJacobian_ne_zero_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow_constDet
#print axioms HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_zeroRow_weight_gap_constDet
#print axioms HC4.Polynomial.weightCap_exists_partner_constDet
#print axioms HC4.Polynomial.weightCap_coordinate_le_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_restricted_no_gain_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_one_zero_distinct_weights_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_one_zero_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_unique_active_max_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_rankTwoVelocity_positiveWeight_constDet
#print axioms HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_of_noSplit_constDet
#print axioms HC4.Polynomial.structural_rankThree_rankOne_frontier_of_noSplit_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_affineKernelLine_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_rankOne_regularActive_oriented_constDet
#print axioms HC4.Polynomial.structural_rankThree_no_regularActive_of_noSplit_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_no_restrictedRankOne_positiveWeight_constDet
#print axioms HC4.Polynomial.structural_rankThree_zeroWeight_relative_frontier_of_noSplit_constDet
#print axioms HC4.Polynomial.rankThree_zeroWeight_degreeTwo_impossible_constDet
#print axioms HC4.Polynomial.rankThree_relativePhase_no_affineRelation_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_relativeWronskian_constDet
#print axioms HC4.Polynomial.rankThree_affine_det_constDet
#print axioms HC4.Polynomial.rankThree_clearedPhase_normalize_impossible_constDet
#print axioms HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_impossible_constDet
#print axioms HC4.Polynomial.exists_zeroClock_or_splitRow_chart_constDet

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``HC4.Polynomial.globalWeightOptimum_no_constant_partial_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineCoordinate_constDet,
      ``HC4.Polynomial.globalWeightOptimum_no_constantHessianKernel_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_exists_principalPivot_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineDirection_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_affineChart_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_coordinateImage_chart_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_constantImage_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankTwo_no_constantPivotSolution_constDet,
      ``HC4.Polynomial.globalWeightOptimum_not_rankAtMostTwo_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_complementJacobian_ne_zero_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_zeroRow_splitRow_constDet,
      ``HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_zeroWeight_of_noSplit_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_zeroRow_weight_gap_constDet,
      ``HC4.Polynomial.weightCap_exists_partner_constDet,
      ``HC4.Polynomial.weightCap_coordinate_le_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_restricted_no_gain_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_one_zero_distinct_weights_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_one_zero_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_repeated_nonzero_weights_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_unique_active_max_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_rankTwoVelocity_positiveWeight_constDet,
      ``HC4.Polynomial.structural_rankThree_no_rankTwoVelocity_of_noSplit_constDet,
      ``HC4.Polynomial.structural_rankThree_rankOne_frontier_of_noSplit_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_affineKernelLine_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_rankOne_regularActive_oriented_constDet,
      ``HC4.Polynomial.structural_rankThree_no_regularActive_of_noSplit_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_no_restrictedRankOne_positiveWeight_constDet,
      ``HC4.Polynomial.structural_rankThree_zeroWeight_relative_frontier_of_noSplit_constDet,
      ``HC4.Polynomial.rankThree_zeroWeight_degreeTwo_impossible_constDet,
      ``HC4.Polynomial.rankThree_relativePhase_no_affineRelation_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_relativeWronskian_constDet,
      ``HC4.Polynomial.rankThree_affine_det_constDet,
      ``HC4.Polynomial.rankThree_clearedPhase_normalize_impossible_constDet,
      ``HC4.Polynomial.globalWeightOptimum_rankThree_zeroWeight_impossible_constDet,
      ``HC4.Polynomial.exists_zeroClock_or_splitRow_chart_constDet] do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {decl}"
