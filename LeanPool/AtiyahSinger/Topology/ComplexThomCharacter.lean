/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.HermitianFlagManifold
public import LeanPool.AtiyahSinger.Topology.ComplexBundleCohomologyThom
public import LeanPool.AtiyahSinger.Topology.ComplexBundleCohomologyVanishing
public import LeanPool.AtiyahSinger.Topology.ComplexBundleCompactSupportCharacter
public import LeanPool.AtiyahSinger.Topology.ComplexCohomologyProjectionFormula
public import LeanPool.AtiyahSinger.Topology.CompactSupportChernAction
public import LeanPool.AtiyahSinger.Topology.ComplexThomDefectDefinition
public import LeanPool.AtiyahSinger.Topology.ComplexSplitThomDefect
public import LeanPool.AtiyahSinger.Topology.HermitianCompactness
public import LeanPool.AtiyahSinger.Topology.InverseTodd
public import LeanPool.AtiyahSinger.Topology.ThomZeroSection

/-!
# The complex Thom character and its characteristic defect

Public module ID: M1719.

C04: SG III.12, equations (12.5)--(12.11), with the original exterior Thom
symbol on E itself. The defect is defined by integrating the supported Chern
character of its actual K-Thom image of the unit. Fiber integration is the
inverse of the original cup-product Thom map, transported through the identity
on the original total-space vectors, with the canonical complex orientation.

SG's formula is (-1)^r Td(conjugate E)^(-1). Here its degree-2j component is
written (-1)^(r+j) times inverseToddClassComponent E h j: conjugation negates
the formal Chern roots and the component is homogeneous of weight j. Thus the
formula keeps the actual original E and never presupposes an unconstructed
conjugate bundle. This convention differs from a dual-exterior Thom symbol.

The rational singular cohomology formulas extend the book's compact-manifold
setting to compact Hausdorff bases. The complex rank is fixed, including zero.
Under the second-countable manifold and integral homological-orientation
hypotheses of ThomGysinComparison, the independent Poincare-duality Gysin
is compared with the rational Thom inverse, with the prescribed cap sign.
That theorem does not apply to every compact Hausdorff base used here.
Atiyah--Singer III, section 2, uses Cech cohomology in its general
compact-space formulation; no general Cech-to-singular support
comparison is assumed here.
The below-rank vanishing and the fiber-integral convolution use the original
supported action. The inverse-Todd defect formula follows on the actual full
flag bundle from finite projective line enlargements and descends through its
injective singular-cohomology pullback. No Euler cancellation on the original
base or unconstructed universal supported comparison is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle CategoryTheory

attribute [local instance] t2Space_totalSpace locallyCompactSpace_totalSpace

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)

/-- The supported character of any actual complex Thom image vanishes below its Thom degree. -/
theorem compactSupportChernCharacter_supportedThom_eq_zero_of_lt
    (u : ComplexKZero X) (k : ℕ) (hk : k < r) :
    h.compactSupportChernCharacterComponent r hr k
        (h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u)) = 0 := by
  /- Stage 1: the same Hermitian metric and native real model identify
  the original support colimit with the relative Thom pair using cofinal
  compact disk bundles. The relative Thom theorem gives zero in degrees
  below real rank 2*r; transport through the original total homeomorphism.
  Stage 2: 2*k < 2*r, so the specified supported character is zero in that
  group for every original virtual coefficient u. This concerns supported
  cohomology itself, not an injectivity assertion after forgetting support.
  The rank-zero branch has no natural-number degree below the Thom degree. -/
  have hdegree : 2 * k < 2 * r := by omega
  exact (h.compactSupportCohomology_subsingleton_below_complex_rank r hr
    (2 * k) hdegree).elim _ _

/-- The inverse Todd formula of Lawson and Michelsohn (*Spin Geometry*, III.12, (12.11)),
expressed with the homogeneous conjugation sign on the original bundle. This version
extends the book's compact-manifold setting to compact Hausdorff bases in rational
singular cohomology. -/
theorem complexThomDefectComponent_eq_inverseTodd (j : ℕ) :
    h.complexThomDefectComponent r hr j =
      (-1 : ℚ) ^ (r + j) • inverseToddClassComponent E h j := by
  /- The original full flag splits this bundle into its projection range
  lines. On that compact Hausdorff base the split-bundle theorem uses
  actual projective enlargements: the common Euler-root factor annihilates
  the difference, and detection makes its section restriction zero.
  Naturality compares both classes along the same flag projection; its
  injective cohomology pullback then returns the equality to X. -/
  classical
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let V := EuclideanSpace ℂ (Fin r)
  let := nativeModelTopology E V
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  let hN := h.nativeModelMetric r
  let := hermitianFlagTopology r E hN
  let Q := HermitianFlagBundle r E hN
  let p := hermitianFlagProjection r E hN
  let : CompactSpace Q := by
    constructor
    simpa only [Set.preimage_univ] using
      (hermitianFlagProjection_isProperMap r E hN).isCompact_preimage isCompact_univ
  let : T2Space Q := t2Space_hermitianFlagBundle r E hN
  let L := HermitianFlagLine r E hN
  let : ∀ i, TopologicalSpace (TotalSpace Unit (L i)) :=
    fun i ↦ hermitianFlagLineTopology r E hN i
  let : ∀ i, IsFiniteRank (L i) := fun i ↦ isFiniteRank_hermitianFlagLine r E hN i
  let := finiteSumTopology r L
  let hL (i : Fin r) : ContinuousHermitianMetric (L i) :=
    (nonempty_continuousHermitianMetric (L i)).some
  have hline (i : Fin r) (q : Q) : Module.finrank ℂ (L i q) = 1 := q.2.property.2.1 i
  let P := (p : Q → X) *ᵖ E
  let := isFiniteRank_pullback (E := E) p
  let hP := h.pullback p
  have hPdim (q : Q) : Module.finrank ℂ (P q) = r := hr (p q)
  -- The inverse phantom retyping recovers the original Unit pullback topology exactly.
  have ht := modelTopology_nativeModelTopology (E := E) r
  dsimp only at ht
  let originalTopology : TopologicalSpace (TotalSpace Unit E) := inferInstance
  let := modelTopology V E
  let nativeSplit := hermitianFlagSplitting r E hN
  let splitLinear (q : Q) : P q ≃ₗ[ℂ] FiniteSum r L q :=
    (nativeSplit.linearEquiv q).symm
  have hforward : Continuous (fun z : TotalSpace Unit P ↦
      (⟨z.proj, splitLinear z.proj z.snd⟩ : TotalSpace Unit (FiniteSum r L))) :=
    nativeSplit.continuous_symm
  have hbackward : Continuous (fun z : TotalSpace Unit (FiniteSum r L) ↦
      (⟨z.proj, (splitLinear z.proj).symm z.snd⟩ : TotalSpace Unit P)) :=
    nativeSplit.continuous_total
  let := originalTopology
  have hpullback :
      @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance (modelTopology V E) =
        @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance inferInstance :=
    congrArg (fun t ↦ @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance t) ht
  let e : Iso P (FiniteSum r L) :=
    { linearEquiv := splitLinear
      continuous_total := by
        rw [hpullback] at hforward
        exact hforward
      continuous_symm := by
        rw [hpullback] at hbackward
        exact hbackward }
  have hvalue := complexThomDefectComponent_eq_inverseTodd_of_lineSplitting r L hL hline
    hP hPdim e j
  -- Both pullbacks use the same p, the original metric, and the identity on its actual fibers.
  have hdefect := complexThomDefectComponent_eq_pullback_of_iso hP h r hPdim hr p
    (Iso.refl P) j
  apply hermitianFlagProjection_cohomology_injective ℚ r E hN (2 * j)
  rw [← hdefect, hvalue, map_smul, inverseToddClassComponent_pullback]

private theorem fiberIntegral_action_of_degree_eq {p q k n : ℕ}
    (hpq : p + q = n) (hk : k = q + 2 * r)
    (a : singularCohomology ℚ X p) (b : compactSupportCohomology ℚ (TotalSpace Unit E) k) :
    let Y := TotalSpace Unit E
    h.complexCohomologyFiberIntegral r hr n
      ((eqToIso (by congr 1; omega) :
          compactSupportCohomology ℚ Y (p + k) ≅ compactSupportCohomology ℚ Y (n + 2 * r)).hom
        (compactSupportCohomologyAction ℚ Y p k
          (singularCohomologyPullback ℚ ⟨π Unit E, continuous_proj (E := E)⟩ p a) b)) =
      (eqToIso (congrArg (singularCohomology ℚ X) hpq)).hom
        (singularCohomologyCup ℚ X p q a
          (h.complexCohomologyFiberIntegral r hr q
            ((eqToIso (congrArg (compactSupportCohomology ℚ Y) hk)).hom b))) := by
  subst n
  subst k
  simpa only [eqToIso.hom, eqToIso.inv, eqToHom_refl, CategoryTheory.id_apply] using
    h.complexCohomologyFiberIntegral_action r hr p q a b

private def thomCharacterIntegralTerm (u : ComplexKZero X) (j : ℕ)
    (i : Fin (r + j + 1)) : singularCohomology ℚ X (2 * j) :=
  let Y := TotalSpace Unit E
  let πE : C(Y, X) := ⟨π Unit E, continuous_proj (E := E)⟩
  let oneK := AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)
  let τ := h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK)
  let d (n : ℕ) := h.compactSupportChernCharacterComponent r hr n τ
  let cT {m n : ℕ} (hmn : m = n) : compactSupportCohomology ℚ Y m →ₗ[ℚ]
      compactSupportCohomology ℚ Y n :=
    (eqToIso (congrArg (compactSupportCohomology ℚ Y) hmn)).hom.hom
  h.complexCohomologyFiberIntegral r hr (2 * j)
    (cT (by omega) (compactSupportCohomologyAction ℚ Y (2 * i.val)
      (2 * (r + j - i.val))
      (singularCohomologyPullback ℚ πE (2 * i.val) (chernCharacterKZeroComponent X i.val u))
      (d (r + j - i.val))))

-- Each retained term uses the projection formula and the defect of the original unit symbol.
private theorem thomCharacterIntegralTerm_eq (u : ComplexKZero X) (j : ℕ)
    (i : Fin (r + j + 1)) (hi : i.val ≤ j) : thomCharacterIntegralTerm h r hr u j i =
      (eqToIso (by congr 1; omega) : singularCohomology ℚ X (2 * (i.val + (j - i.val))) ≅
        singularCohomology ℚ X (2 * j)).hom
        (singularCohomologyEvenCup ℚ X i.val (j - i.val)
          (chernCharacterKZeroComponent X i.val u)
          (h.complexThomDefectComponent r hr (j - i.val))) := by
  let Y := TotalSpace Unit E
  let πE : C(Y, X) := ⟨π Unit E, continuous_proj (E := E)⟩
  let oneK := AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)
  let τ := h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK)
  let d (n : ℕ) := h.compactSupportChernCharacterComponent r hr n τ
  let cT {m n : ℕ} (hmn : m = n) : compactSupportCohomology ℚ Y m →ₗ[ℚ]
      compactSupportCohomology ℚ Y n :=
    (eqToIso (congrArg (compactSupportCohomology ℚ Y) hmn)).hom.hom
  let cH {m n : ℕ} (hmn : m = n) : singularCohomology ℚ X m →ₗ[ℚ]
      singularCohomology ℚ X n :=
    (eqToIso (congrArg (singularCohomology ℚ X) hmn)).hom.hom
  have cT_trans {m n l : ℕ} (hmn : m = n) (hnl : n = l)
      (b : compactSupportCohomology ℚ Y m) :
      cT hnl (cT hmn b) = cT (hmn.trans hnl) b := by
    subst n
    subst l
    rfl
  have cH_trans {m n l : ℕ} (hmn : m = n) (hnl : n = l)
      (b : singularCohomology ℚ X m) : cH hnl (cH hmn b) = cH (hmn.trans hnl) b := by
    subst n
    subst l
    rfl
  have cT_d {m n : ℕ} (hmn : m = n) : cT (congrArg (2 * ·) hmn) (d m) = d n := by
    subst n
    rfl
  let a := chernCharacterKZeroComponent X i.val u
  let b := d (r + j - i.val)
  have hindex : r + j - i.val = r + (j - i.val) := by omega
  have hdegree : 2 * i.val + 2 * (j - i.val) = 2 * j := by omega
  have hbdegree : 2 * (r + j - i.val) = 2 * (j - i.val) + 2 * r := by omega
  change h.complexCohomologyFiberIntegral r hr (2 * j)
    (cT (by omega) (compactSupportCohomologyAction ℚ Y (2 * i.val) (2 * (r + j - i.val))
      (singularCohomologyPullback ℚ πE (2 * i.val) a) (d (r + j - i.val)))) = _
  rw [h.fiberIntegral_action_of_degree_eq r hr hdegree hbdegree a b]
  have hdefect : h.complexCohomologyFiberIntegral r hr (2 * (j - i.val))
      (cT hbdegree b) = h.complexThomDefectComponent r hr (j - i.val) := by
    change h.complexCohomologyFiberIntegral r hr (2 * (j - i.val)) (cT hbdegree b) =
      h.complexCohomologyFiberIntegral r hr (2 * (j - i.val))
        (cT (show 2 * (r + (j - i.val)) = 2 * (j - i.val) + 2 * r by omega)
          (d (r + (j - i.val))))
    rw [← cT_d hindex, cT_trans (congrArg (2 * ·) hindex)
      (show 2 * (r + (j - i.val)) = 2 * (j - i.val) + 2 * r by omega)]
  rw [hdefect]
  change cH hdegree (singularCohomologyCup ℚ X (2 * i.val) (2 * (j - i.val)) a
    (h.complexThomDefectComponent r hr (j - i.val))) =
    cH (by omega) (cH (by omega) (singularCohomologyCup ℚ X (2 * i.val) (2 * (j - i.val)) a
      (h.complexThomDefectComponent r hr (j - i.val))))
  rw [cH_trans (show 2 * i.val + 2 * (j - i.val) = 2 * (i.val + (j - i.val)) by omega)
    (show 2 * (i.val + (j - i.val)) = 2 * j by omega)]

private theorem fiberIntegral_chernCharacter_supportedThom_termSum
    (u : ComplexKZero X) (j : ℕ) :
    let Y := TotalSpace Unit E
    h.complexCohomologyFiberIntegral r hr (2 * j)
      ((eqToIso (by congr 1; omega) : compactSupportCohomology ℚ Y (2 * (r + j)) ≅
        compactSupportCohomology ℚ Y (2 * j + 2 * r)).hom
        (h.compactSupportChernCharacterComponent r hr (r + j)
          (h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u)))) =
      ∑ i : Fin (r + j + 1), thomCharacterIntegralTerm h r hr u j i := by
  let Y := TotalSpace Unit E
  let πE : C(Y, X) := ⟨π Unit E, continuous_proj (E := E)⟩
  let oneK := AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)
  let τ := h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK)
  let d (n : ℕ) := h.compactSupportChernCharacterComponent r hr n τ
  -- The original compact-base Thom map is the graph action on its own unit symbol.
  have haction : h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u) =
      complexKZeroCompactSupportAction πE u τ := by
    let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
    let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h.toCore x).toCore
    have hcompact (v : ComplexKZero X) :
        h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm v) =
          exteriorThomHom E h.continuous_pairing v := by
      change ComplexBundle.supportedThomHom E h.continuous_pairing _ = _
      rw [supportedThomHom_compact, AddMonoidHom.comp_apply]
      exact congrArg (exteriorThomHom E h.continuous_pairing)
        ((compactSupportKZeroCompactEquiv X).apply_symm_apply v)
    have hunit : τ = exteriorThomClass E h.continuous_pairing := by
      rw [show τ = exteriorThomHom E h.continuous_pairing oneK from hcompact oneK]
      exact complexKZeroCompactSupportAction_one πE _
    rw [hcompact u, hunit]
    rfl
  -- Keep all canonical degree changes local; they carry no mathematical choices.
  let cT {m n : ℕ} (hmn : m = n) : compactSupportCohomology ℚ Y m →ₗ[ℚ]
      compactSupportCohomology ℚ Y n :=
    (eqToIso (congrArg (compactSupportCohomology ℚ Y) hmn)).hom.hom
  have cT_trans {m n l : ℕ} (hmn : m = n) (hnl : n = l)
      (b : compactSupportCohomology ℚ Y m) :
      cT hnl (cT hmn b) = cT (hmn.trans hnl) b := by
    subst n
    subst l
    rfl
  let F (i : Fin (r + j + 1)) := thomCharacterIntegralTerm h r hr u j i
  rw [haction, h.compactSupportChernCharacterComponent_action]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change h.complexCohomologyFiberIntegral r hr (2 * j)
    (cT (by omega) (cT (by omega) (compactSupportCohomologyAction ℚ Y (2 * i.val)
      (2 * (r + j - i.val)) _ (d (r + j - i.val))))) = F i
  rw [cT_trans (show 2 * i.val + 2 * (r + j - i.val) = 2 * (r + j) by omega)
    (show 2 * (r + j) = 2 * j + 2 * r by omega)]
  rfl

private theorem thomCharacterIntegralTerm_eq_zero (u : ComplexKZero X) (j : ℕ)
    (i : Fin (r + j + 1)) (hi : j < i.val) : thomCharacterIntegralTerm h r hr u j i = 0 := by
  unfold thomCharacterIntegralTerm
  have hd := h.compactSupportChernCharacter_supportedThom_eq_zero_of_lt r hr
    (AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1))
    (r + j - i.val) (by omega)
  dsimp only
  rw [hd]
  simp only [map_zero]

-- Normalize the original supported Thom graph action and its fiber-integral character.
/-- Fiber integration of the Thom character is multiplication by its defect.
This is the formula in Lawson and Michelsohn (*Spin Geometry*, III.12, (12.9)),
extended from compact manifolds to compact Hausdorff bases in rational singular cohomology. -/
theorem fiberIntegral_chernCharacter_supportedThom (u : ComplexKZero X) (j : ℕ) :
    h.complexCohomologyFiberIntegral r hr (2 * j)
        ((eqToIso (by congr 1; omega) :
            compactSupportCohomology ℚ (TotalSpace Unit E) (2 * (r + j)) ≅
              compactSupportCohomology ℚ (TotalSpace Unit E) (2 * j + 2 * r)).hom
          (h.compactSupportChernCharacterComponent r hr (r + j)
            (h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u)))) =
      ∑ i : Fin (j + 1),
        (eqToIso (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]) :
            singularCohomology ℚ X (2 * (i.val + (j - i.val))) ≅
              singularCohomology ℚ X (2 * j)).hom
          (singularCohomologyEvenCup ℚ X i.val (j - i.val)
            (chernCharacterKZeroComponent X i.val u)
            (h.complexThomDefectComponent r hr (j - i.val))) := by
  rw [h.fiberIntegral_chernCharacter_supportedThom_termSum r hr u j]
  let F (i : Fin (r + j + 1)) := thomCharacterIntegralTerm h r hr u j i
  have hsize : (j + 1) + r = r + j + 1 := by omega
  rw [← Fin.sum_congr' F hsize]
  have htail (i : Fin r) : F ((Fin.natAdd (j + 1) i).cast hsize) = 0 :=
    h.thomCharacterIntegralTerm_eq_zero r hr u j _
      (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
  rw [Fin.sum_trunc (fun i : Fin ((j + 1) + r) ↦ F (i.cast hsize)) htail]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ((i.castAdd r).cast hsize).val ≤ j := by
    simpa only [Fin.val_cast, Fin.val_castAdd] using Nat.le_of_lt_succ i.isLt
  simpa only [F, Fin.val_cast, Fin.val_castAdd] using
    h.thomCharacterIntegralTerm_eq r hr u j ((i.castAdd r).cast hsize) hi

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
