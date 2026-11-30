/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded variable-coefficient operators on bounded continuous paths

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B1B2_BoundedCoefficientOperator`.

This is an agent expansion of the invariant-manifold argument on the selected
parameter-dependent Lyapunov–Perron route. It supplies the fixed continuous linear
coefficient lift used to differentiate compact-coefficient superposition.
-/

@[expose] public section

noncomputable section


namespace Hilbert16

/-- A bounded continuous coefficient path acts on a parameter and a bounded continuous path.

Source: §2.4, proof of `lem:dulac`, lines 265–267, with the eleven-step agent expansion
recorded in `G09A2B1B2_BoundedCoefficientOperator`. This is an auxiliary construction
for the omitted invariant-manifold argument, not an additional target hypothesis.

`X`, `Y` and `Aspace` are existing Mathlib bounded continuous function spaces with
sup norms. Product norms are max norms. The coefficient varies with `t`, while the
parameter direction `h` is constant in `t`. The witness `L` is continuous linear in
the coefficient path, and `L A` is continuous linear jointly in the two input slots.
The uniqueness clause requires only the pointwise formula of the competing operator.

The final clauses use Mathlib's evaluation map and the product of identity with
evaluation. The latter sends `(p, y)` to `(p, y t)` by definition. Their types already
assert real linearity and continuity. No new definition has a deferred data value.
No compactness, completeness, finite dimensionality or nonemptiness is assumed.
The bounds are inequalities by one, including when the relevant spaces are trivial.

Proof to be formalized in stage 3:

1. Use the standard BoundedContinuousFunction normed real vector spaces X=T→ᵇE, Y=T→ᵇF and
   Aspace=T→ᵇ((Q×E)→L[R]F), and put Z=Q×X. No completion is taken. For A∈Aspace and z=(h,v)∈Z
   define the actual unbundled path b(A,z)(t)=A(t)(h,v(t)). The max product norm gives
   ||z||=max(||h||,||v||) and ||(h,v(t))||=max(||h||,||v(t)||). These are identities for the
   chosen product norms, not norm equivalences with unspecified constants.

2. For fixed A,h,v the functions t↦A(t) and t↦v(t) are continuous by their
   bounded-continuous-function structures. The constant map t↦h and continuity of pairing show
   that t↦(h,v(t)) is continuous. Apply ContinuousOperatorApply with source Q×E to conclude that
   b(A,z) is continuous on the entire arbitrary topological space T.

3. Apply BoundedPathNorm in its forward direction with C=||A|| and C=||v|| (both nonnegative, and
   the corresponding self norm inequalities are reflexive). Thus ||A(t)||≤||A|| and ||v(t)||≤||v||
   for every t. OperatorApplyNorm gives
   ||b(A,z)(t)||≤||A(t)||*max(||h||,||v(t)||)≤||A||*max(||h||,||v||)=||A||*||z||. The second
   inequality follows from monotonicity of max and multiplication of nonnegative reals. The
   uniform bound C(A,z)=||A||*||z|| is nonnegative, including when A or z is zero.

4. Apply BoundedPathConstructor to the explicit function b(A,z), its continuity in step 2 and the
   bound C(A,z) in step 3. This constructs B(A,z)∈Y with exactly B(A,z)(t)=A(t)(h,v(t)); no path
   data are supplied by an unresolved theorem. Apply the reverse direction of BoundedPathNorm,
   retaining C(A,z)≥0, to obtain ||B(A,z)||≤||A||*||z||. Any different proofs of the bound or
   continuity produce the same path by pointwise extensionality.

5. For fixed A and z1=(h1,v1), z2=(h2,v2), evaluate at arbitrary t:
   B(A,z1+z2)(t)=A(t)((h1,v1(t))+(h2,v2(t)))=B(A,z1)(t)+B(A,z2)(t). For every real c,
   B(A,c•z1)(t)=A(t)(c•(h1,v1(t)))=c•B(A,z1)(t). Bounded path operations are pointwise, so
   extensionality proves additivity and real homogeneity. Therefore z↦B(A,z) is a real linear map
   ell_A:Z→Y.

6. Use the estimate from step 4 in BoundedLinearMapConstructor with linear map ell_A and constant
   ||A||. This gives K(A):Z→L[R]Y, with the same values K(A)(z)=B(A,z). Apply OperatorNormBound
   with nonnegative constant ||A|| and the same bound to get ||K(A)||≤||A||. This construction
   works even though neither Z nor Y is assumed complete.

7. For coefficient paths A1,A2 and any z=(h,v),t, coefficient addition is pointwise, so
   K(A1+A2)(z)(t)=(A1(t)+A2(t))(h,v(t))=K(A1)(z)(t)+K(A2)(z)(t). Similarly
   K(c•A1)(z)(t)=c•K(A1)(z)(t) for every real c. First use bounded-path extensionality in t, then
   continuous-linear-map extensionality in z. Thus A↦K(A) is a real linear map
   kappa:Aspace→(Z→L[R]Y). Linearity does not depend on the varying norm bounds used to bundle
   K(A).

8. The bound from step 6 is ||kappa(A)||≤||A||=1*||A||. Apply BoundedLinearMapConstructor with
   constant 1 to obtain L:Aspace→L[R](Z→L[R]Y), with L(A)=K(A). Since 1≥0, OperatorNormBound
   yields ||L||≤1. Steps 4 and 6 give the other requested bounds ||L(A)||≤||A|| and
   ||L(A)(h,v)||≤||A||*max(||h||,||v||), and the construction gives the exact pointwise formula.

9. Suppose another continuous linear map Lprime has the required pointwise formula. For every
   coefficient path A, input z=(h,v) and t, Lprime(A)(z)(t)=A(t)(h,v(t))=L(A)(z)(t).
   Extensionality first in t, then z, then A shows Lprime=L. Uniqueness uses only the formula, so
   it also implies uniqueness among maps satisfying the formula and all the norm bounds.

10. Fix t:T. The linear map ev_t:Y→F, y↦y(t), is additive and real homogeneous by the pointwise
   operations. The forward direction of BoundedPathNorm gives ||ev_t(y)||≤||y||. Bundle it by
   BoundedLinearMapConstructor with constant 1, and apply OperatorNormBound to get ||ev_t||≤1.
   This is the existing BoundedContinuousFunction.evalCLM R t by extensionality. The identical
   argument for E gives evaluation on X. Independently the explicit linear map j_t:Z→Q×E,
   j_t(p,y)=(p,y(t)), is linear coordinatewise and satisfies
   ||j_t(p,y)||=max(||p||,||y(t)||)≤max(||p||,||y||)=||(p,y)||. The same constructor and norm
   bound with constant 1 give J_t with ||J_t||≤1. Thus no additional evaluation or product-map
   theorem is required as a proof dependency.

11. Every bound used a nonnegative constant and every equality used pointwise extensionality, so
   no step assumes T nonempty. If T is empty, X,Y,Aspace have their unique zero paths, the
   constructed L is zero and the assertions for t:T are vacuous. If F is the zero space, or both Q
   and E are zero spaces, the coefficient operator is zero. If only Q or only E is zero, the same
   formulas simply retain the other input component. Accordingly the theorem asserts only upper
   bounds by 1, never equality of an operator norm with 1.
-/
theorem boundedCoefficientOperator
    {T Q E F : Type*} [TopologicalSpace T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    let X := BoundedContinuousFunction T E
    let Y := BoundedContinuousFunction T F
    let Aspace := BoundedContinuousFunction T ((Q × E) →L[ℝ] F)
    ∃ L : Aspace →L[ℝ] ((Q × X) →L[ℝ] Y),
      (∀ (A : Aspace) (h : Q) (v : X) (t : T), L A (h, v) t = A t (h, v t)) ∧
      ‖L‖ ≤ 1 ∧
      (∀ A : Aspace, ‖L A‖ ≤ ‖A‖) ∧
      (∀ (A : Aspace) (h : Q) (v : X), ‖L A (h, v)‖ ≤ ‖A‖ * max ‖h‖ ‖v‖) ∧
      (∀ L' : Aspace →L[ℝ] ((Q × X) →L[ℝ] Y),
        (∀ (A : Aspace) (h : Q) (v : X) (t : T), L' A (h, v) t = A t (h, v t)) →
        L' = L) ∧
      (∀ t : T, ‖(BoundedContinuousFunction.evalCLM ℝ t : Y →L[ℝ] F)‖ ≤ 1) ∧
      (∀ t : T,
        ‖(ContinuousLinearMap.id ℝ Q).prodMap
          (BoundedContinuousFunction.evalCLM ℝ t : X →L[ℝ] E)‖ ≤ 1) := by
  let X := BoundedContinuousFunction T E
  let Y := BoundedContinuousFunction T F
  let Aspace := BoundedContinuousFunction T ((Q × E) →L[ℝ] F)
  have hpair (z : Q × X) (t : T) : ‖(z.1, z.2 t)‖ ≤ ‖z‖ := by
    change max ‖z.1‖ ‖z.2 t‖ ≤ max ‖z.1‖ ‖z.2‖
    exact max_le_max le_rfl ((BoundedContinuousFunction.norm_le (norm_nonneg z.2)).mp
      le_rfl t)
  have hpoint (A : Aspace) (z : Q × X) (t : T) :
      ‖A t (z.1, z.2 t)‖ ≤ ‖A‖ * ‖z‖ := by
    exact ((A t).le_opNorm _).trans (mul_le_mul
      ((BoundedContinuousFunction.norm_le (norm_nonneg A)).mp le_rfl t)
      (hpair z t) (norm_nonneg _) (norm_nonneg _))
  let B (A : Aspace) (z : Q × X) : Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ A t (z.1, z.2 t))
      (A.continuous.clm_apply (continuous_const.prodMk z.2.continuous))
      (‖A‖ * ‖z‖) (hpoint A z)
  have hB (A : Aspace) (z : Q × X) : ‖B A z‖ ≤ ‖A‖ * ‖z‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (hpoint A z)
  let ell (A : Aspace) : (Q × X) →ₗ[ℝ] Y :=
    { toFun := B A
      map_add' := by
        intro z w
        apply BoundedContinuousFunction.ext
        intro t
        change A t ((z.1, z.2 t) + (w.1, w.2 t)) =
          A t (z.1, z.2 t) + A t (w.1, w.2 t)
        exact (A t).map_add _ _
      map_smul' := by
        intro c z
        apply BoundedContinuousFunction.ext
        intro t
        change A t (c • (z.1, z.2 t)) = c • A t (z.1, z.2 t)
        exact (A t).map_smul c _ }
  let K (A : Aspace) : (Q × X) →L[ℝ] Y := (ell A).mkContinuous ‖A‖ (hB A)
  have hK (A : Aspace) : ‖K A‖ ≤ ‖A‖ :=
    (K A).opNorm_le_bound (norm_nonneg A) (hB A)
  let kappa : Aspace →ₗ[ℝ] ((Q × X) →L[ℝ] Y) :=
    { toFun := K
      map_add' := by
        intro A A'
        apply ContinuousLinearMap.ext
        intro z
        apply BoundedContinuousFunction.ext
        intro t
        rfl
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro z
        apply BoundedContinuousFunction.ext
        intro t
        rfl }
  have hkappa (A : Aspace) : ‖kappa A‖ ≤ 1 * ‖A‖ := by
    change ‖K A‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact hK A
  let L : Aspace →L[ℝ] ((Q × X) →L[ℝ] Y) := kappa.mkContinuous 1 hkappa
  refine ⟨L, ?_, ?_, hK, ?_, ?_, ?_, ?_⟩
  · intros
    rfl
  · exact L.opNorm_le_bound zero_le_one hkappa
  · intro A h v
    exact hB A (h, v)
  · intro L' hL'
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    rintro ⟨h, v⟩
    apply BoundedContinuousFunction.ext
    intro t
    exact hL' A h v t
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖y t‖ ≤ 1 * ‖y‖
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg y)).mp le_rfl t
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(z.1, z.2 t)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact hpair z t

end Hilbert16
