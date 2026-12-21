/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SphereDeRhamFrames
public import LeanPool.AtiyahSinger.Topology.EquivariantBottConjugation
import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport

/-!
# The original de Rham endpoint in a specified full pole chart

Public module ID: M2162.

The inverse image of the two-pole control under either actual full chart is
exactly the origin. This compact inverse image permits pulling back this
particular representative, although the chart is not proper and its image
does not contain the other pole. No pullback homomorphism for arbitrary
compact-support classes along this chart is asserted.

The chart model retains the original bundles, positive symbol, round metric,
and transported derivative actions. The normalized exterior frames supply
the comparison with the original SG Bott boundary on these same carriers.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereTangent sphereComplexifiedTangentTopology
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_model isFiniteRank_pullback

/-- Either full pole chart has precisely one zero of the prescribed endpoint vector. -/
theorem sphereDeRhamVector_tangentChart_eq_zero_iff (r : ℕ) (atInfinity : Bool)
    (z : EuclideanSpace ℂ (Fin r)) :
    sphereDeRhamVector r 1 (orthogonalSphereTangentChart r atInfinity z) = 0 ↔ z = 0 := by
  let u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).re)
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).im)
  let w := sphereHemisphereKoszulVector r atInfinity 1 u v
  let e := sphereTangentChartComplexification r atInfinity u
  have he : e w = sphereDeRhamVector r 1 (orthogonalSphereTangentChart r atInfinity z) :=
    (sphereDeRhamDifferential_chart r atInfinity 1 z).1
  have hezero : e w = 0 ↔ w = 0 := by
    constructor
    · intro h
      exact ((sphereTangentChartComplexification_properties r atInfinity).1 u).1
        (h.trans (map_zero e).symm)
    · intro h
      rw [h, map_zero]
  rw [← he]
  change e w = 0 ↔ z = 0
  rw [hezero]
  constructor
  · intro h
    ext j
    have hj := congrArg (fun w : EuclideanSpace ℂ (Fin r) ↦ w j) h
    have hj' : (z j).im = 0 ∧ (z j).re = 0 := by
      cases atInfinity <;> simpa [w, sphereHemisphereKoszulVector, u, v,
        Complex.ext_iff] using hj
    exact Complex.ext hj'.2 hj'.1
  · intro h
    subst z
    ext j
    cases atInfinity <;> simp [w, sphereHemisphereKoszulVector, u, v]

/-- Equivariance survives pullback whenever this representative has compact control preimage.
This does not define pullback on arbitrary compact-support classes along the given map. -/
theorem ComplexBundle.CompactSupportTriple.IsEquivariant.pullback_of_isCompact_preimage
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    {E F : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (a : CompactSupportTriple E F) (ρE : EquivariantStructure G E)
    (ρF : EquivariantStructure G F) (ha : a.IsEquivariant ρE ρF)
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hcompact : IsCompact (f ⁻¹' a.control)) :
    ({ control := f ⁻¹' a.control
       isCompact_control := hcompact
       boundary := a.boundary.pullback f } :
      CompactSupportTriple ((f : X → Y) *ᵖ E) ((f : X → Y) *ᵖ F)).IsEquivariant
      (ρE.pullback f hf) (ρF.pullback f hf) := by
  have hInv (g : G) (x : X) :
      g • x ∈ f ⁻¹' a.control ↔ x ∈ f ⁻¹' a.control := by
    change f (g • x) ∈ a.control ↔ f x ∈ a.control
    rw [hf]
    exact ha.invariant_control g (f x)
  refine ⟨hInv, ?_⟩
  intro g x v
  -- This compact inverse image uses the original relative pullback square on every boundary fiber.
  have htransport (y z : Y) (hyz : y = z) (hy : y ∈ a.controlᶜ)
      (hz : z ∈ a.controlᶜ) (LE : E (f x) →ₗ[ℂ] E z) (LF : F (f x) →ₗ[ℂ] F z)
      (hsquare : ∀ w, a.boundary.linearEquiv ⟨z, hz⟩ (LE w) =
        LF (a.boundary.linearEquiv ⟨f x, x.property⟩ w)) :
      a.boundary.linearEquiv ⟨y, hy⟩
        ((Eq.mpr (congrArg (fun b ↦ E (f x) →ₗ[ℂ] E b) hyz) LE) v) =
        (Eq.mpr (congrArg (fun b ↦ F (f x) →ₗ[ℂ] F b) hyz) LF)
          (a.boundary.linearEquiv ⟨f x, x.property⟩ v) := by
    subst z
    exact hsquare v
  have hsquare := htransport (f (g • x)) (g • f x) (hf g x)
    (fun h ↦ x.property ((hInv g x).mp h))
    (fun h ↦ x.property ((ha.invariant_control g (f x)).mp h))
    (ρE.linearMap g (f x)) (ρF.linearMap g (f x))
    (ha.boundary_intertwines g ⟨f x, x.property⟩)
  have hl := RelativeTriple.pullback_apply a.boundary f
    ⟨g • x.val, fun h ↦ x.property ((hInv g x).mp h)⟩
    ((ρE.pullback f hf).linearMap g x v)
  have hr := RelativeTriple.pullback_apply a.boundary f x v
  exact hl.trans (hsquare.trans
    (congrArg ((ρF.pullback f hf).linearMap g x) hr).symm)
-- The pulled boundary keeps its two dependent fiber transports along the exact chart square.
/-- The original endpoint pulled into a full pole chart, using its compact inverse-image control. -/
def equivariantSphereDeRhamChartTriple (r : ℕ) (atInfinity : Bool) :
    EquivariantSupportBundleTriple (Matrix.orthogonalGroup (Fin r) ℝ)
      (EuclideanSpace ℂ (Fin r)) := by
  let f := orthogonalSphereTangentChart r atInfinity
  let hf := orthogonalSphereTangentChart_equivariant r atInfinity
  let a := sphereDeRhamTriple r 1
  let E := (sphereDeRhamParityBundle r 0).Fiber
  let F := (sphereDeRhamParityBundle r 1).Fiber
  let ρE := sphereDeRhamParityAction r 0
  let ρF := sphereDeRhamParityAction r 1
  have ha := sphereDeRhamTriple_isEquivariant r 1
  have hcompact : IsCompact (f ⁻¹' a.control) := by
    have heq : f ⁻¹' a.control = ({0} : Set (EuclideanSpace ℂ (Fin r))) := by
      ext z
      exact sphereDeRhamVector_tangentChart_eq_zero_iff r atInfinity z
    rw [heq]
    exact isCompact_singleton
  let b : CompactSupportTriple ((f : _ → _) *ᵖ E) ((f : _ → _) *ᵖ F) :=
    { control := f ⁻¹' a.control
      isCompact_control := hcompact
      boundary := a.boundary.pullback f }
  have hb : b.IsEquivariant (ρE.pullback f hf) (ρF.pullback f hf) :=
    CompactSupportTriple.IsEquivariant.pullback_of_isCompact_preimage a ρE ρF ha f hf hcompact
  exact EquivariantSupportBundleTriple.ofBoundary
    ((sphereDeRhamParityBundle r 0).pullback f) ((sphereDeRhamParityBundle r 1).pullback f)
    b (ρE.pullback f hf) (ρF.pullback f hf) hb

private theorem exists_sphereDeRhamChartExteriorIso (r : ℕ) (atInfinity : Bool) (i : ZMod 2) :
    let V := EuclideanSpace ℂ (Fin r)
    let P : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i
    let Q (x : OrthogonalSphere r) : Type :=
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i
    let := modelTopology P (Bundle.Trivial V P)
    let f := orthogonalSphereTangentChart r atInfinity
    let hf := orthogonalSphereTangentChart_equivariant r atInfinity
    let p := orthogonalSphereTangentProjection r
    let re (z : V) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).re)
    ∃ e : Iso (Bundle.Trivial V P) (f *ᵖ (p *ᵖ Q)),
      e.IsEquivariant (exteriorParityEquivariantStructure
        (G := Matrix.orthogonalGroup (Fin r) ℝ) (V := V) i)
        ((sphereDeRhamParityAction r i).pullback f hf) ∧
      ∀ z w, (e.linearEquiv z w).val =
        ExteriorAlgebra.map (sphereTangentChartUnitaryFrame r atInfinity (re z)) w.val := by
  intro V P Q _ f hf p re
  let chart := exists_sphereTangentChartExteriorFrame r atInfinity i
  let d := chart.choose
  have hd := chart.choose_spec
  let c := pullbackCompIso (E := Q) p f
  have hc := (sphereExteriorParityEquivariantStructure r i).pullbackCompIso_isEquivariant
    p (fun _ _ ↦ rfl) f hf
  have hdEq := sphereTangentChartExteriorFrame_isEquivariant r atInfinity i d hd
  have hcValue (z : V) (w : Q (p (f z))) : (c.linearEquiv z).symm w = w :=
    (congrArg (c.linearEquiv z).symm (pullbackCompIso_apply (E := Q) p f z w).symm).trans
      ((c.linearEquiv z).symm_apply_apply w)
  refine ⟨d.trans c.symm, hdEq.trans hc.symm, ?_⟩
  intro z w
  exact (congrArg Subtype.val (hcValue z (d.linearEquiv z w))).trans (hd z w)

private def trivialBundleScalarIso {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (k : C(X, ℂ)) (hk : ∀ x, k x ≠ 0) :
    let := modelTopology W (Bundle.Trivial X W)
    Iso (Bundle.Trivial X W) (Bundle.Trivial X W) := by
  intro _
  let : IsFiniteRank (Bundle.Trivial X W) := isFiniteRank_model W _
  let t : TotalSpace Unit (Bundle.Trivial X W) ≃ₜ X × W :=
    (unitTotalHomeomorph W (Bundle.Trivial X W)).trans (Bundle.Trivial.homeomorphProd X W)
  let s : Hom (Bundle.Trivial X W) (Bundle.Trivial X W) :=
    { linearMap z := k z • LinearMap.id
      continuous_total :=
        (t.symm.continuous.comp
          (t.continuous.fst.prodMk ((k.continuous.comp t.continuous.fst).smul
            t.continuous.snd))).congr (fun _ ↦ rfl) }
  exact s.toIso (fun z ↦ (LinearEquiv.smulOfNeZero ℂ W (k z) (hk z)).bijective)

private theorem trivialBundleScalarIso_isEquivariant {G X W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (k : C(X, ℂ)) (hk : ∀ x, k x ≠ 0)
    (hInv : ∀ (g : G) (x : X), k (g • x) = k x) :
    let := modelTopology W (Bundle.Trivial X W)
    ∀ σ : EquivariantStructure G (Bundle.Trivial X W),
      (trivialBundleScalarIso k hk).IsEquivariant σ σ := by
  intro _ σ g x w
  change k (g • x) • σ.linearMap g x w = σ.linearMap g x (k x • w)
  exact (congrArg (· • σ.linearMap g x w) (hInv g x)).trans
    ((σ.linearMap g x).map_smul (k x) w).symm

private theorem exists_scaled_trivialBundleIso
    {G X W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {Target : X → Type*} [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit Target)]
    (k : C(X, ℂ)) (hk : ∀ x, k x ≠ 0) (hinv : ∀ (g : G) (x : X), k (g • x) = k x) :
    let := modelTopology W (Bundle.Trivial X W)
    ∀ (ρ : EquivariantStructure G (Bundle.Trivial X W)) (τ : EquivariantStructure G Target),
      ∀ (e : Iso (Bundle.Trivial X W) Target), e.IsEquivariant ρ τ →
        ∃ d : Iso (Bundle.Trivial X W) Target,
          d.IsEquivariant ρ τ ∧ ∀ (x : X) (w : W), d.linearEquiv x w = k x • e.linearEquiv x w := by
  intro _ ρ τ e he
  let q := trivialBundleScalarIso (W := W) k hk
  refine ⟨q.trans e, (trivialBundleScalarIso_isEquivariant (W := W) k hk hinv ρ).trans he, ?_⟩
  intro x w
  change e.linearEquiv x (k x • w) = _
  exact (e.linearEquiv x).map_smul (k x) w

private theorem exists_trivialBundlePullbackIso_equivariant
    {G X W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (H : C(X, X)) (hH : ∀ (g : G) (x : X), H (g • x) = g • H x) :
    let := modelTopology W (Bundle.Trivial X W)
    ∀ (ρ : EquivariantStructure G (Bundle.Trivial X W)),
      (∀ (g : G) (x : X) (w : W), ρ.linearMap g (H x) w = ρ.linearMap g x w) →
      ∃ j : Iso ((H : X → X) *ᵖ (Bundle.Trivial X W)) (Bundle.Trivial X W),
        j.IsEquivariant (ρ.pullback H hH) ρ ∧
        ∀ (x : X) (w : W), j.linearEquiv x w = w := by
  intro _ ρ hρ
  let t : TotalSpace Unit (Bundle.Trivial X W) ≃ₜ X × W :=
    (unitTotalHomeomorph W (Bundle.Trivial X W)).trans (Bundle.Trivial.homeomorphProd X W)
  let e : Iso ((H : X → X) *ᵖ (Bundle.Trivial X W)) (Bundle.Trivial X W) :=
    { linearEquiv z := LinearEquiv.refl ℂ W
      continuous_total := by
        have hp := Pullback.continuous_proj Unit (Bundle.Trivial X W) H
        have hv := (t.continuous.comp
          (Pullback.continuous_lift Unit (Bundle.Trivial X W) H)).snd
        exact (t.symm.continuous.comp (hp.prodMk hv)).congr (fun _ ↦ rfl)
      continuous_symm := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit (Bundle.Trivial X W) H).continuous_iff]
        exact (t.continuous.fst.prodMk (t.symm.continuous.comp
          ((H.continuous.comp t.continuous.fst).prodMk t.continuous.snd))).congr
            (fun _ ↦ rfl) }
  refine ⟨e, ?_, fun _ _ ↦ rfl⟩
  intro g x w
  exact (congrArg (fun p : TotalSpace Unit (Bundle.Trivial X W) ↦ p.snd)
    (ρ.pullback_lift_action H hH g x w)).trans (hρ g x w)

private theorem exists_composed_trivialBundlePullbackIso
    {G X W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Target : X → Type*} [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit Target)]
    (H : C(X, X)) (hH : ∀ (g : G) (x : X), H (g • x) = g • H x) :
    let := modelTopology W (Bundle.Trivial X W)
    ∀ (ρ : EquivariantStructure G (Bundle.Trivial X W)) (τ : EquivariantStructure G Target),
      (∀ (g : G) (x : X) (w : W), ρ.linearMap g (H x) w = ρ.linearMap g x w) →
      ∀ (e : Iso (Bundle.Trivial X W) Target), e.IsEquivariant ρ τ →
      ∃ j : Iso ((H : X → X) *ᵖ (Bundle.Trivial X W)) Target,
        j.IsEquivariant (ρ.pullback H hH) τ ∧ ∀ (x : X) (w : W),
          j.linearEquiv x w = e.linearEquiv x w := by
  intro _ ρ τ hρ e he
  obtain ⟨j, hj, hvalue⟩ := exists_trivialBundlePullbackIso_equivariant H hH ρ hρ
  exact ⟨j.trans e, hj.trans he, fun x w ↦ congrArg (e.linearEquiv x) (hvalue x w)⟩

private theorem exists_scaled_trivialBundlePullbackIso
    {G X W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {Target : X → Type*} [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit Target)]
    (H : C(X, X)) (hH : ∀ (g : G) (x : X), H (g • x) = g • H x)
    (k : C(X, ℂ)) (hk : ∀ x, k x ≠ 0) (hki : ∀ (g : G) (x : X), k (g • x) = k x) :
    let := modelTopology W (Bundle.Trivial X W)
    ∀ (ρ : EquivariantStructure G (Bundle.Trivial X W)) (τ : EquivariantStructure G Target),
      (∀ (g : G) (x : X) (w : W), ρ.linearMap g (H x) w = ρ.linearMap g x w) →
      ∀ (e : Iso (Bundle.Trivial X W) Target), e.IsEquivariant ρ τ →
        ∃ j : Iso ((H : X → X) *ᵖ (Bundle.Trivial X W)) Target,
          j.IsEquivariant (ρ.pullback H hH) τ ∧ ∀ (x : X) (w : W),
            j.linearEquiv x w = k x • e.linearEquiv x w := by
  intro _ ρ τ hρ e he
  obtain ⟨d, hd, hdvalue⟩ := exists_scaled_trivialBundleIso k hk hki ρ τ e he
  obtain ⟨j, hj, hjvalue⟩ := exists_composed_trivialBundlePullbackIso H hH ρ τ hρ d hd
  exact ⟨j, hj, fun x w ↦ (hjvalue x w).trans (hdvalue x w)⟩

private theorem sphereHemisphereKoszulVector_phase (r : ℕ) (atInfinity : Bool)
    (z : EuclideanSpace ℂ (Fin r))
    (w : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin r))) 0) :
    let V := EuclideanSpace ℂ (Fin r)
    let re : V → EuclideanSpace ℝ (Fin r) := fun z ↦ WithLp.toLp 2 (fun j ↦ (z j).re)
    let H : C(V, V) := if atInfinity then orthogonalComplexificationConjugation r
      else ContinuousMap.id V
    (koszulSymbolParity (sphereHemisphereKoszulVector r atInfinity 1 (re z)
      (WithLp.toLp 2 (fun j ↦ (z j).im))) 0 w).val =
      (if atInfinity then Complex.I else -Complex.I) •
        (cliffordSymbolParity (H z) 0 w).val := by
  intro V re H
  have hneg (v : V) : cliffordSymbolParity (-v) 0 w = -cliffordSymbolParity v 0 w := by
    apply Subtype.ext
    change cliffordSymbol (-v) w.val = -(cliffordSymbol v w.val)
    simp [cliffordSymbol, exteriorMultiplication, contraction, sub_eq_add_neg, add_comm]
  cases atInfinity
  · have hv : sphereHemisphereKoszulVector r false 1 (re z)
        (WithLp.toLp 2 (fun j ↦ (z j).im)) = -Complex.I • z := by
      ext j
      change (z j).im + (-Complex.I) * (1 : ℂ) * (re z j : ℂ) =
        (-Complex.I) * z j
      apply Complex.ext <;> simp [re, Complex.mul_re, Complex.mul_im]
    rw [hv]
    simp [koszulSymbolParity, H, smul_smul]
  · have hv : sphereHemisphereKoszulVector r true 1 (re z)
        (WithLp.toLp 2 (fun j ↦ (z j).im)) =
        Complex.I • orthogonalComplexificationConjugation r z := by
      ext j
      apply Complex.ext <;> simp [sphereHemisphereKoszulVector, re,
        orthogonalComplexificationConjugation, Complex.mul_re, Complex.mul_im]
    rw [hv]
    simp [koszulSymbolParity, H, smul_smul, hneg]

-- Retain both pullback topologies in the exact original boundary square.
private theorem exists_sphereHemisphereOddFrameWeight (r : ℕ) (atInfinity : Bool) :
    let V := EuclideanSpace ℂ (Fin r)
    let re (z : V) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).re)
    ∃ k : C(V, ℂ), (∀ z, k z ≠ 0) ∧
      (∀ A z, k (orthogonalComplexificationRepresentation r A z) = k z) ∧
      ∀ z, k z = ((2 / (1 + ‖re z‖ ^ 2) : ℝ) : ℂ) *
        (if atInfinity then Complex.I else -Complex.I) := by
  intro V re
  let R := EuclideanSpace ℝ (Fin r)
  let G := Matrix.orthogonalGroup (Fin r) ℝ
  let k (z : V) : ℂ :=
    ((2 / (1 + ‖re z‖ ^ 2) : ℝ) : ℂ) * (if atInfinity then Complex.I else -Complex.I)
  have hre : Continuous re := (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
    (continuous_pi fun j ↦ Complex.continuous_re.comp
      (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℂ) j))
  have hden (z : V) : (1 + ‖re z‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hscale : Continuous (fun z : V ↦ (2 / (1 + ‖re z‖ ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (hre.norm.pow 2)) hden
  have hk : Continuous k := (Complex.continuous_ofReal.comp hscale).mul continuous_const
  have hkne (z : V) : k z ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (ne_of_gt (show (0 : ℝ) < 2 / (1 + ‖re z‖ ^ 2) by positivity))
    · cases atInfinity <;> simp
  have hkinv (A : G) (z : V) : k (orthogonalComplexificationRepresentation r A z) = k z := by
    have hreal : re (orthogonalComplexificationRepresentation r A z) =
        orthogonalEuclideanIsometry r A (re z) := by
      ext j
      change (∑ l, (A.val j l : ℂ) * z l).re = ∑ l, A.val j l * (z l).re
      simp
    dsimp only [k]
    rw [hreal, (orthogonalEuclideanIsometry r A).norm_map]
  exact ⟨⟨k, hk⟩, hkne, hkinv, fun _ ↦ rfl⟩

private def sphereHemisphereBottMap (r : ℕ) (atInfinity : Bool) :
    C(EuclideanSpace ℂ (Fin r), EuclideanSpace ℂ (Fin r)) :=
  if atInfinity then orthogonalComplexificationConjugation r
  else ContinuousMap.id _

private theorem sphereHemisphereBottMap_properties (r : ℕ) (atInfinity : Bool) :
    let H := sphereHemisphereBottMap r atInfinity
    (∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) (z : EuclideanSpace ℂ (Fin r)),
      H (orthogonalComplexificationRepresentation r A z) =
        orthogonalComplexificationRepresentation r A (H z)) ∧
      IsProperMap H ∧ H 0 = 0 ∧ Function.Involutive H := by
  cases atInfinity
  · exact ⟨fun _ _ ↦ rfl, isProperMap_id, rfl, fun _ ↦ rfl⟩
  · refine ⟨orthogonalComplexificationConjugation_equivariant r,
      orthogonalComplexificationConjugation_isProperMap r, ?_, ?_⟩
    · ext j
      exact star_zero _
    · intro z
      ext j
      exact star_star (z j)

private theorem sphereDeRhamSymbol_chart_bottFrame (r : ℕ) (atInfinity : Bool)
    (z : EuclideanSpace ℂ (Fin r))
    (w : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin r))) 0)
    (a : (sphereDeRhamParityBundle r 0).Fiber (orthogonalSphereTangentChart r atInfinity z))
    (ha : a.val = ExteriorAlgebra.map (sphereTangentChartUnitaryFrame r atInfinity
      (WithLp.toLp 2 (fun j ↦ (z j).re))) w.val) :
    let re : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).re)
    let k : ℂ := ((2 / (1 + ‖re‖ ^ 2) : ℝ) : ℂ) * (if atInfinity then Complex.I else -Complex.I)
    (sphereDeRhamSymbol r 1 (orthogonalSphereTangentChart r atInfinity z) a).val =
      k • ExteriorAlgebra.map (sphereTangentChartUnitaryFrame r atInfinity re)
        (cliffordSymbolParity (sphereHemisphereBottMap r atInfinity z) 0 w).val := by
  intro re k
  rw [sphereDeRhamSymbol_chart_frame r atInfinity z w a ha, sphereHemisphereKoszulVector_phase,
    map_smul, smul_smul]
  rfl

private theorem sphereDeRhamChartTriple_enlarge_apply (r : ℕ) (atInfinity : Bool)
    (K : Set (EuclideanSpace ℂ (Fin r))) (hK : IsCompact K) :
    let f := orthogonalSphereTangentChart r atInfinity
    let c := equivariantSphereDeRhamChartTriple r atInfinity
    ∀ (hC : c.1.datum.control ⊆ K) (z : (Kᶜ : Set (EuclideanSpace ℂ (Fin r))))
      (v : c.1.source.Fiber z),
      (c.1.datum.enlarge K hK hC).boundary.linearEquiv z v =
        sphereDeRhamSymbol r 1 (f z) v := by
  intro f c hC z v
  have hz : z.val ∈ f ⁻¹' (sphereDeRhamTriple r 1).controlᶜ :=
    fun h ↦ z.property (hC h)
  have hEnlarge := c.1.datum.enlarge_apply K hK hC z v
  exact hEnlarge.trans
    (RelativeTriple.pullback_apply (sphereDeRhamTriple r 1).boundary f ⟨z.val, hz⟩ v)

private theorem commutes_of_boundary_formulas
    {U V W Z : Type*} (a a' : U → V) (b b' : W → Z) (i : U → W) (j : V → Z)
    (h₀ : ∀ u, a u = a' u) (h₁ : ∀ w, b w = b' w)
    (h : ∀ u, j (a' u) = b' (i u)) (u : U) :
    j (a u) = b (i u) :=
  (congrArg j (h₀ u)).trans ((h u).trans (h₁ (i u)).symm)

private def sphereHemisphereBottTriple (r : ℕ) (atInfinity : Bool) :=
  let H := sphereHemisphereBottMap r atInfinity
  let hH := sphereHemisphereBottMap_properties r atInfinity
  let a := equivariantExteriorBottTriple (orthogonalComplexification_unitary r)
  a.pullback H hH.1 hH.2.1

private theorem exists_sphereHemisphereEvenFrame (r : ℕ) (atInfinity : Bool) :
    let a := sphereHemisphereBottTriple r atInfinity
    let c := equivariantSphereDeRhamChartTriple r atInfinity
    ∃ e : Iso a.1.source.Fiber c.1.source.Fiber,
      e.IsEquivariant a.2.sourceAction c.2.sourceAction ∧
      ∀ z w, (e.linearEquiv z w).val = ExteriorAlgebra.map
        (sphereTangentChartUnitaryFrame r atInfinity (WithLp.toLp 2 (fun j ↦ (z j).re))) w.val := by
  let V := EuclideanSpace ℂ (Fin r)
  let G : Type := Matrix.orthogonalGroup (Fin r) ℝ
  let : DistribMulAction G V := orthogonalComplexificationDistribMulAction r
  let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0
  let := modelTopology P (Bundle.Trivial V P)
  let a := sphereHemisphereBottTriple r atInfinity
  let c := equivariantSphereDeRhamChartTriple r atInfinity
  let H := sphereHemisphereBottMap r atInfinity
  have hH := (sphereHemisphereBottMap_properties r atInfinity).1
  have frame := exists_sphereDeRhamChartExteriorIso r atInfinity 0
  have comparison := exists_composed_trivialBundlePullbackIso
    (W := P) (Target := c.1.source.Fiber) H hH
    (exteriorParityEquivariantStructure (G := G) (V := V) 0) c.2.sourceAction
    (fun _ _ _ ↦ rfl) frame.choose frame.choose_spec.1
  let e : Iso a.1.source.Fiber c.1.source.Fiber := comparison.choose
  exact ⟨e, comparison.choose_spec.1, fun z w ↦
    (congrArg Subtype.val (comparison.choose_spec.2 z w)).trans (frame.choose_spec.2 z w)⟩

private theorem exists_sphereHemisphereOddFrame (r : ℕ) (atInfinity : Bool) :
    let a := sphereHemisphereBottTriple r atInfinity
    let c := equivariantSphereDeRhamChartTriple r atInfinity
    ∃ e : Iso a.1.target.Fiber c.1.target.Fiber,
      e.IsEquivariant a.2.targetAction c.2.targetAction ∧
      ∀ z w,
        let re : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ (z j).re)
        let k : ℂ := ((2 / (1 + ‖re‖ ^ 2) : ℝ) : ℂ) *
          (if atInfinity then Complex.I else -Complex.I)
        (e.linearEquiv z w).val =
          k • ExteriorAlgebra.map (sphereTangentChartUnitaryFrame r atInfinity re) w.val := by
  let V := EuclideanSpace ℂ (Fin r)
  let G : Type := Matrix.orthogonalGroup (Fin r) ℝ
  let : DistribMulAction G V := orthogonalComplexificationDistribMulAction r
  let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1
  let := modelTopology P (Bundle.Trivial V P)
  let a := sphereHemisphereBottTriple r atInfinity
  let c := equivariantSphereDeRhamChartTriple r atInfinity
  let H := sphereHemisphereBottMap r atInfinity
  have hH := (sphereHemisphereBottMap_properties r atInfinity).1
  have frame := exists_sphereDeRhamChartExteriorIso r atInfinity 1
  -- The odd frame includes the positive conformal factor and the appropriate pole phase.
  have weight := exists_sphereHemisphereOddFrameWeight r atInfinity
  let k := weight.choose
  have comparison := exists_scaled_trivialBundlePullbackIso
    (W := P) (Target := c.1.target.Fiber) H hH k weight.choose_spec.1 weight.choose_spec.2.1
    (exteriorParityEquivariantStructure (G := G) (V := V) 1) c.2.targetAction
    (fun _ _ _ ↦ rfl) frame.choose frame.choose_spec.1
  let e : Iso a.1.target.Fiber c.1.target.Fiber := comparison.choose
  refine ⟨e, comparison.choose_spec.1, fun z w ↦ ?_⟩
  exact (congrArg Subtype.val (comparison.choose_spec.2 z w)).trans
    ((congrArg ((k z) • ·) (frame.choose_spec.2 z w)).trans
      (congrArg (· • _) (weight.choose_spec.2.2 z)))

private theorem sphereHemisphereBottTriple_isIsomorphic (r : ℕ) (atInfinity : Bool) :
    (sphereHemisphereBottTriple r atInfinity).IsIsomorphic
      (equivariantSphereDeRhamChartTriple r atInfinity) := by
  let V := EuclideanSpace ℂ (Fin r)
  let G : Type := Matrix.orthogonalGroup (Fin r) ℝ
  let : DistribMulAction G V := orthogonalComplexificationDistribMulAction r
  let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0
  let f := orthogonalSphereTangentChart r atInfinity
  let H := sphereHemisphereBottMap r atInfinity
  let hH := sphereHemisphereBottMap_properties r atInfinity
  have hHp := hH.2.1
  have hH0 := hH.2.2.1
  have hHinv := hH.2.2.2
  let a := equivariantExteriorBottTriple (orthogonalComplexification_unitary r)
  let aH := sphereHemisphereBottTriple r atInfinity
  let c := equivariantSphereDeRhamChartTriple r atInfinity
  have evenFrame := exists_sphereHemisphereEvenFrame r atInfinity
  have oddFrame := exists_sphereHemisphereOddFrame r atInfinity
  let evenH := evenFrame.choose
  let oddH := oddFrame.choose
  let K : Set V := {0}
  have hK : IsCompact K := isCompact_singleton
  have hInv (A : G) (z : V) : orthogonalComplexificationRepresentation r A z ∈ K ↔ z ∈ K :=
    (DistribMulAction.toLinearEquiv ℂ V A).map_eq_zero_iff
  have haControl : aH.1.datum.control ⊆ K := fun z hz ↦
    hHinv.injective ((show H z = 0 from hz).trans hH0.symm)
  have hcControl : c.1.datum.control ⊆ K := fun z hz ↦
    (sphereDeRhamVector_tangentChart_eq_zero_iff r atInfinity z).mp hz
  have hcommutes (z : (Kᶜ : Set V)) (w : P) :
      oddH.linearEquiv z ((aH.1.datum.enlarge K hK haControl).boundary.linearEquiv z w) =
        (c.1.datum.enlarge K hK hcControl).boundary.linearEquiv z (evenH.linearEquiv z w) := by
    have leftValue (u : P) :=
      (aH.1.datum.enlarge_apply K hK haControl z u).trans
        (a.1.datum.pullback_apply H hHp ⟨z.val, fun h ↦ z.property (haControl h)⟩ u)
    have rightValue := sphereDeRhamChartTriple_enlarge_apply r atInfinity K hK hcControl z
    refine commutes_of_boundary_formulas _ _ _ _ (evenH.linearEquiv z) (oddH.linearEquiv z)
      leftValue rightValue ?_ w
    intro u
    apply Subtype.ext
    exact (oddFrame.choose_spec.2 z (cliffordSymbolParity (H z) 0 u)).trans
      (sphereDeRhamSymbol_chart_bottFrame r atInfinity z u _ (evenFrame.choose_spec.2 z u)).symm
  exact ⟨K, hK, hInv, haControl, hcControl, evenH, oddH, evenFrame.choose_spec.1,
    oddFrame.choose_spec.1, hcommutes⟩

/-- The two original chart models are the SG Bott class and its actual conjugation pullback. -/
theorem equivariantSphereDeRhamChartTriple_class (r : ℕ) (atInfinity : Bool) :
    (equivariantSphereDeRhamChartTriple r atInfinity).kZeroClass =
      if atInfinity then orthogonalComplexificationConjugationPullback r
        (equivariantExteriorBottClass (orthogonalComplexification_unitary r))
      else equivariantExteriorBottClass (orthogonalComplexification_unitary r) := by
  let V := EuclideanSpace ℂ (Fin r)
  let G : Type := Matrix.orthogonalGroup (Fin r) ℝ
  let : DistribMulAction G V := orthogonalComplexificationDistribMulAction r
  let H := sphereHemisphereBottMap r atInfinity
  let hH := sphereHemisphereBottMap_properties r atInfinity
  have hHeq := hH.1
  have hHp := hH.2.1
  let a := equivariantExteriorBottTriple (orthogonalComplexification_unitary r)
  let aH := a.pullback H hHeq hHp
  let c := equivariantSphereDeRhamChartTriple r atInfinity
  have hiso := sphereHemisphereBottTriple_isIsomorphic r atInfinity
  have hclass := (equivariantSupportTripleKZero_generator_relations.1 aH c hiso).symm
  have hpull := equivariantSupportTripleKZeroPullback_apply H hHeq hHp a
  have h := hclass.trans hpull.symm
  cases atInfinity
  · change c.kZeroClass = a.kZeroClass
    change c.kZeroClass = equivariantSupportTripleKZeroPullback (ContinuousMap.id V)
      (fun _ _ ↦ rfl) isProperMap_id a.kZeroClass at h
    rw [equivariantSupportTripleKZeroPullback_id] at h
    exact h
  · exact h

end AtiyahSinger
