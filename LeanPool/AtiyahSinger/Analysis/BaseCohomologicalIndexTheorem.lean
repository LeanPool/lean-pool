/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CohomologicalIndexTheorem
public import LeanPool.AtiyahSinger.Geometry.TangentFiberIntegration

/-!
# The cohomological Atiyah--Singer formula on the oriented base

Public module ID: M0319.

T03. The base orientation is the original integral HomologicalOrientation.
Its induced tangent-fiber cohomological orientation fixes the same Thom
inverse used in fiber integration, including either sign in dimension zero.
The supplied tangent metric equips the original fibers with the native
normed structure required by the Thom API, preserving their topology.
The top-degree class below is the actual finite component of
pi!(ch(u)) cup A-hat(TM)^2. No natural-number subtraction is used to disguise
a character component below the fiber rank as a valid integration input.

Sources: SG III.13, second Theorem 13.8, (13.24), p.255; Atiyah--Singer III,
(2.13) and footnote 4, p.557. The Thom map is pi*(a) cup U, with the base
factor first. Interleaved tangent coordinates differ from base-first/fiber-last
coordinates by (-1)^(n*(n-1)/2). Together with the TX formula's (-1)^n this
gives (-1)^(n*(n+1)/2). Wikipedia's unspecified inverse Thom map does not
independently fix this convention. Ordinary pairing on the compact base
uses the same normalized LF class through the original Hc comparison.

The atlas and differential versions retain precisely their original symbols
and indices. The proofs use the same tangent characteristic formula, Thom inverse
and normalized integral orientation; no characteristic-number equality is added as a premise.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct


attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  tangentBundleFullChartedSpace tangentBundle_full_isManifold

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "TM" => TangentBundle 𝓘(ℝ, V) M
local notation "T" => (TangentSpace 𝓘(ℝ, V) : M → Type)

-- Human-verified.
-- - Finite sums in top degree and the pairings in T02 and T03. The review covers the documented
--   definition or construction.
-- - The same integral orientation and the triangular-number sign in T03. The review covers the
--   documented definition or construction.
/-- The degree-n component of pi!(ch(u)) cup A-hat(TM)^2, with the prescribed Thom inverse. -/
def baseIndexCharacteristicClass (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    (u : CompactSupportKZero TM) : singularCohomology ℚ M n :=
  ∑ k : Fin (n / 2 + 1),
    (eqToIso (by congr 1; omega) :
        singularCohomology ℚ M ((n - 2 * k.val) + 2 * k.val) ≅
          singularCohomology ℚ M n).hom
      (singularCohomologyCup ℚ M (n - 2 * k.val) (2 * k.val)
        (tangentCohomologyFiberIntegral (n := n) g O (n - 2 * k.val)
          ((eqToIso (by congr 1; omega) :
              compactSupportCohomology ℚ TM (2 * (n - k.val)) ≅
                compactSupportCohomology ℚ TM ((n - 2 * k.val) + n)).hom
            (g.tangentCompactSupportChernCharacterComponent (n - k.val) u)))
        (tangentAHatSquareComponent (n := n) hV k.val))

private def indexDegreeCast (C : ℕ → ModuleCat ℚ) {p q : ℕ} (h : p = q) :
    C p →ₗ[ℚ] C q := (eqToIso (congrArg C h)).hom.hom

private theorem indexDegreeCast_comp (C : ℕ → ModuleCat ℚ) {p q r : ℕ}
    (hpq : p = q) (hqr : q = r) (a : C p) :
    indexDegreeCast C hqr (indexDegreeCast C hpq a) =
      indexDegreeCast C (hpq.trans hqr) a := by
  subst q
  subst r
  rfl

omit [SecondCountableTopology M] in
private theorem tangentFiberIntegral_projection_even_degree
    (O : HomologicalOrientation n M) (g : SmoothTangentMetric (n := n) (M := M))
    {p q l d : ℕ} (he : Even p) (hl : l = q + n) (hd : p + q = d)
    (a : singularCohomology ℚ M p) (b : compactSupportCohomology ℚ TM l) :
    tangentCohomologyFiberIntegral g O d
      (indexDegreeCast (compactSupportCohomology ℚ TM) (by omega : p + l = d + n)
        (compactSupportCohomologyAction ℚ TM p l
          (singularCohomologyPullback ℚ
            ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj V T⟩ p a) b)) =
      indexDegreeCast (singularCohomology ℚ M) (by omega : q + p = d)
        (singularCohomologyCup ℚ M q p
          (tangentCohomologyFiberIntegral g O q
            (indexDegreeCast (compactSupportCohomology ℚ TM) hl b)) a) := by
  subst l
  subst d
  let δ := tangentCohomologyFiberIntegral g O q b
  have hproj := tangentCohomologyFiberIntegral_projection g O p q a b
  have hcomm := singularCohomologyCup_comm ℚ M p q a δ
  have hs : (-1 : ℚ) ^ (p * q) = 1 := (he.mul_right q).neg_one_pow
  rw [hs, one_smul] at hcomm
  have hc := congrArg (indexDegreeCast (singularCohomology ℚ M) (Nat.add_comm q p)) hcomm
  change indexDegreeCast (singularCohomology ℚ M) (Nat.add_comm q p)
    (indexDegreeCast (singularCohomology ℚ M) (Nat.add_comm p q) _) = _ at hc
  rw [indexDegreeCast_comp] at hc
  have hc' : singularCohomologyCup ℚ M p q a δ =
      indexDegreeCast (singularCohomology ℚ M) (Nat.add_comm q p)
        (singularCohomologyCup ℚ M q p δ a) := by
    simpa only [indexDegreeCast, eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply] using hc
  exact hproj.trans hc'

omit [SecondCountableTopology M] in
private theorem tangentIndexRetainedTerm_fiberIntegral (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M)) (k : Fin (n / 2 + 1))
    (a : singularCohomology ℚ M (2 * k.val))
    (b : compactSupportCohomology ℚ TM (2 * (n - k.val))) :
    let cT {p q : ℕ} (h : p = q) := indexDegreeCast (compactSupportCohomology ℚ TM) h
    let cH {p q : ℕ} (h : p = q) := indexDegreeCast (singularCohomology ℚ M) h
    let J := (tangentCohomologyFiberIntegral g O n).comp (cT (by omega : 2 * n = n + n))
    let p : C(TM, M) := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj V T⟩
    J (cT (by have := k.isLt; omega)
      (compactSupportCohomologyAction ℚ TM (2 * k.val) (2 * (n - k.val))
        (singularCohomologyPullback ℚ p (2 * k.val) a) b)) =
      cH (by have := k.isLt; omega)
        (singularCohomologyCup ℚ M (n - 2 * k.val) (2 * k.val)
          (tangentCohomologyFiberIntegral g O (n - 2 * k.val)
            (cT (by have := k.isLt; omega) b)) a) := by
  let cT {p q : ℕ} (h : p = q) := indexDegreeCast (compactSupportCohomology ℚ TM) h
  let p : C(TM, M) := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj V T⟩
  have hk : 2 * k.val ≤ n := by have := k.isLt; omega
  have h := tangentFiberIntegral_projection_even_degree O g
    (p := 2 * k.val) (q := n - 2 * k.val) (l := 2 * (n - k.val)) (d := n)
    (by exact even_two.mul_right _) (by omega) (by omega) a b
  change tangentCohomologyFiberIntegral g O n
    (cT (by omega : 2 * n = n + n)
      (cT (by omega : 2 * k.val + 2 * (n - k.val) = 2 * n)
        (compactSupportCohomologyAction ℚ TM (2 * k.val) (2 * (n - k.val))
          (singularCohomologyPullback ℚ p (2 * k.val) a) b))) = _
  dsimp only [cT]
  rw [indexDegreeCast_comp]
  exact h

omit [SecondCountableTopology M] in
private theorem tangentIndexCharacteristicClass_fiberIntegral (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    (u : CompactSupportKZero TM) :
    tangentCohomologyFiberIntegral g O n
      ((eqToIso (by congr 1; omega) :
        compactSupportCohomology ℚ TM (2 * n) ≅
          compactSupportCohomology ℚ TM (n + n)).hom
        (tangentIndexCharacteristicClass g hV u)) =
      baseIndexCharacteristicClass O g hV u := by
  classical
  let cT {p q : ℕ} (h : p = q) : compactSupportCohomology ℚ TM p →ₗ[ℚ]
      compactSupportCohomology ℚ TM q :=
    (eqToIso (congrArg (compactSupportCohomology ℚ TM) h)).hom.hom
  let cH {p q : ℕ} (h : p = q) : singularCohomology ℚ M p →ₗ[ℚ]
      singularCohomology ℚ M q :=
    (eqToIso (congrArg (singularCohomology ℚ M) h)).hom.hom
  let J := (tangentCohomologyFiberIntegral g O n).comp (cT (by omega : 2 * n = n + n))
  let a (k : ℕ) := tangentAHatSquareComponent (n := n) hV k
  let b (k : ℕ) := g.tangentCompactSupportChernCharacterComponent (n - k) u
  let p : C(TM, M) := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj V T⟩
  let f (k : Fin (n + 1)) : singularCohomology ℚ M n :=
    J (cT (by have := k.isLt; omega)
      (compactSupportCohomologyAction ℚ TM (2 * k.val) (2 * (n - k.val))
        (singularCohomologyPullback ℚ p (2 * k.val) (a k.val)) (b k.val)))
  let t (k : Fin (n / 2 + 1)) : singularCohomology ℚ M n :=
    cH (by have := k.isLt; omega)
      (singularCohomologyCup ℚ M (n - 2 * k.val) (2 * k.val)
        (tangentCohomologyFiberIntegral g O (n - 2 * k.val)
          (cT (by have := k.isLt; omega) (b k.val))) (a k.val))
  -- Above the base dimension the ordinary factor vanishes by compact duality.
  have habove (k : ℕ) (hk : n < 2 * k) : a k = 0 := by
    let := compactSupportCohomology_subsingleton_above_dim O (2 * k) hk
    let e := compactSupportCohomologyIso ℚ M (2 * k)
    have hz : e.inv (a k) = 0 := Subsingleton.elim _ _
    have heq := congrArg e.hom hz
    simpa only [Iso.inv_hom_id_apply, map_zero] using heq
  have hfzero (k : Fin (n + 1)) (hk : n < 2 * k.val) : f k = 0 := by
    dsimp only [f]
    rw [habove k.val hk, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero]
  -- Retained terms use the original projection formula and its exact degree transports.
  let e : Fin (n / 2 + 1) → Fin (n + 1) :=
    fun k ↦ ⟨k.val, by have := k.isLt; omega⟩
  have hterm (k : Fin (n / 2 + 1)) : f (e k) = t k :=
    tangentIndexRetainedTerm_fiberIntegral O g k (a k.val) (b k.val)
  -- The smaller Fin range consists exactly of the nonvanishing possible base degrees.
  have hsum : (∑ k, t k) = ∑ k, f k := by
    apply Finset.sum_of_injOn e
    · intro i _ j _ hij
      exact Fin.ext (congrArg (fun z : Fin (n + 1) ↦ z.val) hij)
    · intro i _
      exact Finset.mem_univ _
    · intro k _ hk
      apply hfzero
      by_contra hle
      apply hk
      refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    · intro k _
      exact (hterm k).symm
  change J (tangentIndexCharacteristicClass g hV u) = _
  dsimp only [tangentIndexCharacteristicClass]
  rw [map_sum]
  exact hsum.symm

-- Human-verified.
-- - Finite sums in top degree and the pairings in T02 and T03. The review covers the theorem
--   statement and its documented mathematical correspondence.
-- - The same integral orientation and the triangular-number sign in T03. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The original topological index equals the oriented base characteristic number. -/
theorem topologicalIndex_eq_base_characteristic_number (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    (u : CompactSupportKZero TM) :
    ((topologicalIndex V M u : ℤ) : ℚ) =
      (-1 : ℚ) ^ (n * (n + 1) / 2) *
        compactManifoldCohomologyIntegral O (baseIndexCharacteristicClass O g hV u) := by
  /- Stage 1: apply the existing TX formula to this exact u, g and hV.
  Its tangent orientation is the canonical interleaved orientation, not
  an independently supplied orientation on the total space.
  Stage 2: apply tangent_pairing_eq_base_fiberIntegral to that top-degree
  supported class. The inverse Thom map and base evaluation both arise
  from this same integral O, using the same g for native fiber norms.
  Its factor is (-1)^(n*(n-1)/2); multiplying
  by the TX factor (-1)^n gives the displayed exponent n*(n+1)/2.
  Stage 3: expand the finite top-degree TX component. For 2*k > n its
  ordinary A-hat-square factor vanishes: use the compact Hc-to-ordinary
  equivalence and compactSupportCohomology_subsingleton_above_dim O.
  Every remaining k lies in Fin(n/2+1). Its character degree is exactly
  (n-2*k)+n, so the actual inverse Thom map applies without degree truncation.
  Stage 4: use tangentCohomologyFiberIntegral_projection for each retained
  term. Swap the ordinary A-hat factor past the integrated character by
  graded commutativity; its degree 2*k is even, hence this gives no sign.
  Linearity and canonical degree transports yield precisely the displayed
  finite class. In dimension zero, reversing O reverses both the fiber
  Thom inverse and base evaluation, so signed points are retained. The
  empty and disconnected cases use the same original componentwise maps. -/
  have hintegral := tangentIndexCharacteristicClass_fiberIntegral O g hV u
  -- The two geometric orientation signs combine before the actual base evaluation.
  rw [topologicalIndex_eq_tangent_characteristic_number g hV u,
    tangent_pairing_eq_base_fiberIntegral g O, hintegral, ← mul_assoc, ← pow_add]
  have hdegree : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
    have hle := Nat.le_mul_self n
    simp only [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
    omega
  rw [hdegree]

section AtlasOperator

variable {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : M → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  {A : SmoothComplexBundleAtlas (n := n) E}
  {B : SmoothComplexBundleAtlas (n := n) F}

/-- SG (13.24) for the exact atlas PDO and its supplied homogeneous principal representative. -/
theorem AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
    (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    {m : ℝ} (P : AtlasPseudodifferentialOperator A B m)
    (q : SmoothCotangentMetric (n := n) (M := M))
    (a : AtlasSymbolFunction (n := n) E F)
    (hs : IsSmoothOffZeroAtlasSymbol A B a) (hh : IsHomogeneousAtlasSymbol m a)
    (hp : P.principalSymbol = atlasGlobalPrincipalSymbolClass A B m
      (atlasRegularizedSymbol A B q m a hs hh)) (hi : IsEllipticAtlasSymbol a) :
    ((P.toLinearMap.index : ℤ) : ℚ) =
      (-1 : ℚ) ^ (n * (n + 1) / 2) * compactManifoldCohomologyIntegral O
        (baseIndexCharacteristicClass O g hV
          ((tangentCotangentKZeroEquiv g).symm (atlasSymbolKClass A B a hs hi))) := by
  /- Stage 1: the original atlas index evaluation and K-theoretic index
  theorem identify this exact P with its original atlasSymbolKClass.
  Choose a smooth positive density internally as in the TX theorem;
  preserve the supplied homogeneous representative and principal equality.
  Stage 2: the same musical metric g gives the displayed inverse transport.
  Apply topologicalIndex_eq_base_characteristic_number with the original O.
  The radial metric q is not identified with g; no equal-rank, connectedness
  or positive-dimension premise is added. Cross-component smoothing and
  finite clopen rank decomposition are handled by the invoked comparisons. -/
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_smoothPositiveMeasure (n := n) (M := M)
  let := hμ
  -- The actual homogeneous representative evaluates the index of this same operator.
  have hindex := P.analyticIndexOfComponents_atlasSymbolKClass μ q a hs hh hp hi
  rw [analyticIndexOfComponents_eq_cotangentTopologicalIndex μ,
    cotangentTopologicalIndex_eq g] at hindex
  change topologicalIndex V M
    ((tangentCotangentKZeroEquiv g).symm (atlasSymbolKClass A B a hs hi)) =
      P.toLinearMap.index at hindex
  rw [← hindex]
  exact topologicalIndex_eq_base_characteristic_number O g hV _

end AtlasOperator

section DifferentialOperator

variable [MeasurableSpace M] [BorelSpace M]
  {r q : ℕ} {E F : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := n) (r := q) F]

/-- The oriented base formula retains the differential operator's original principal polynomial. -/
theorem DifferentialOperator.index_eq_base_characteristic_number
    (O : HomologicalOrientation n M)
    (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    {m : ℕ} (P : DifferentialOperator (n := n) (r := r) (q := q) E F m)
    (R : QuantizationPresentation (n := n) (r := r) (q := q) E F)
    (hi : P.IsElliptic) :
    ((P.analyticIndex hi : ℤ) : ℚ) =
      (-1 : ℚ) ^ (n * (n + 1) / 2) * compactManifoldCohomologyIntegral O
        (baseIndexCharacteristicClass O g hV
          ((tangentCotangentKZeroEquiv g).symm (P.symbolKClass μ R hi))) := by
  /- Stage 1: apply DifferentialOperator.index_eq_cotangentTopologicalIndex
  to the same original operator, density, quantization presentation and
  ellipticity witness. Its symbol is its own principal polynomial; a second
  homogeneous representative or equality hypothesis is unnecessary.
  Stage 2: transport that exact symbol by the inverse musical map of g
  and apply the preceding base topological formula using this same O and hV.
  The inverse Thom orientation and base fundamental class remain linked
  through O; no unrelated orientation or characteristic-number premise is
  assumed. All dimensions, including zero, retain the original rank behavior. -/
  -- The intrinsic differential symbol retains the supplied density and presentation.
  rw [P.index_eq_cotangentTopologicalIndex μ R hi, cotangentTopologicalIndex_eq g]
  exact topologicalIndex_eq_base_characteristic_number O g hV _

end DifferentialOperator

end AtiyahSinger
