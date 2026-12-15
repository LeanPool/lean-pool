/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantExternalProduct
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationAction
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportFunctoriality
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction

/-!
# External product on the original equivariant support groups

Public module ID: M1791.

The actual reciprocal-cutoff tensor triples determine a unique biadditive
operation on the existing group presentations. Its characterization allows
every invariant cutoff, so it includes independence of those choices. The
operation uses the diagonal action on the product base and retains the full
representation-ring coefficients. Forgetting agrees with the previously
specified ordinary compact-support product after the existing comparison map.

Sources: SG Appendix C.1 and III.13, pp.251--252; Karoubi II.5.21--5.22;
ASI I section 2 for equivariant K theory. The invariant-cutoff presentation
descent is an explicit supplement. Compactness of the acting group supplies
invariant cutoffs. Locally compact Hausdorff bases suffice; no Haar structure,
global metric or paracompactness is assumed. This is not associated-family
descent or a twisted index formula. The original product formulas are proved below.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback sectionModule trivialTopology isFiniteRank_trivial

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [hG : CompactSpace G] [hX : LocallyCompactSpace X] [hY : LocallyCompactSpace Y]

private abbrev AdmissibleCutoff (a : EquivariantSupportBundleTriple G X) :=
  { c : C(X, I) × Set X × Set X //
    IsOpen c.2.1 ∧ a.1.datum.control ⊆ c.2.1 ∧
    (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧
    (∀ x ∉ c.2.2, c.1 x = 1) ∧
    (∀ (g : G) (x : X), c.1 (g • x) = c.1 x) ∧
    ∀ (g : G) (x : X), g • x ∈ c.2.2 ↔ x ∈ c.2.2 }

private def cutoffProductTriple (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c : AdmissibleCutoff a) (d : AdmissibleCutoff b) :=
  supportedEquivariantExternalProductTriple a b
    c.val.1 c.val.2.1 c.property.1 c.property.2.1 c.property.2.2.1
    c.val.2.2 c.property.2.2.2.1 c.property.2.2.2.2.1
    d.val.1 d.val.2.1 d.property.1 d.property.2.1 d.property.2.2.1
    d.val.2.2 d.property.2.2.2.1 d.property.2.2.2.2.1
    c.property.2.2.2.2.2.1 c.property.2.2.2.2.2.2
    d.property.2.2.2.2.2.1 d.property.2.2.2.2.2.2

include hG hX in
private theorem nonempty_admissibleCutoff (a : EquivariantSupportBundleTriple G X) :
    Nonempty (AdmissibleCutoff a) := by
  classical
  obtain ⟨U, hU, ha, _, L, hL, _, hLinv, ρ, hρinv, hzero, hone⟩ :=
    exists_invariant_time_cutoff (G := G) a.1.datum.control a.1.datum.isCompact_control
  exact ⟨⟨(ρ, U, L), hU, ha, hzero, hL, hone, hρinv, hLinv⟩⟩

private theorem exists_bundleHom_linearCombination {Z : Type _} [TopologicalSpace Z]
    (S T : FiniteBundle Z)
    (f g : Hom S.Fiber T.Fiber) (r s : C(Z, ℂ)) :
    ∃ q : Hom S.Fiber T.Fiber, ∀ z,
      q.linearMap z = r z • f.linearMap z + s z • g.linearMap z := by
  classical
  let p : C(TotalSpace Unit S.Fiber, Z) :=
    ⟨fun z ↦ z.proj, continuous_proj (E := S.Fiber)⟩
  let := isFiniteRank_pullback (E := T.Fiber) p
  have hf : Continuous (fun z : TotalSpace Unit S.Fiber ↦
      (⟨z, f.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ T.Fiber))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit T.Fiber p).continuous_iff]
    exact continuous_id.prodMk f.continuous_total
  have hg : Continuous (fun z : TotalSpace Unit S.Fiber ↦
      (⟨z, g.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ T.Fiber))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit T.Fiber p).continuous_iff]
    exact continuous_id.prodMk g.continuous_total
  refine ⟨{ linearMap z := r z • f.linearMap z + s z • g.linearMap z
            continuous_total := ?_ }, fun _ ↦ rfl⟩
  exact (Pullback.continuous_lift Unit T.Fiber p).comp
    (continuous_add_section (p *ᵖ T.Fiber) _ _
      (continuous_smul_section _ (r.comp p) _ hf)
      (continuous_smul_section _ (s.comp p) _ hg))

omit hG hX hY in
private theorem exists_cutoffBundleMap (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c : AdmissibleCutoff a) (d : AdmissibleCutoff b) :
    ∃ q : Hom (a.1.externalProductSource b.1).Fiber
        (a.1.externalProductTarget b.1).Fiber,
      ∀ z, q.linearMap z = reciprocalTensorSymbol
        (a.1.datum.cutoffLinearMap c.val.1 z.1)
        (a.1.datum.inverse.cutoffLinearMap c.val.1 z.1)
        (b.1.datum.cutoffLinearMap d.val.1 z.2)
        (b.1.datum.inverse.cutoffLinearMap d.val.1 z.2) := by
  classical
  let D := (a.1.datum.cutoffHom c.val.1 c.val.2.1
    c.property.1 c.property.2.1 c.property.2.2.1).pullback
      (ContinuousMap.fst : C(X × Y, X))
  let D' := (a.1.datum.inverse.cutoffHom c.val.1 c.val.2.1
    c.property.1 c.property.2.1 c.property.2.2.1).pullback
      (ContinuousMap.fst : C(X × Y, X))
  let E := (b.1.datum.cutoffHom d.val.1 d.val.2.1
    d.property.1 d.property.2.1 d.property.2.2.1).pullback
      (ContinuousMap.snd : C(X × Y, Y))
  let E' := (b.1.datum.inverse.cutoffHom d.val.1 d.val.2.1
    d.property.1 d.property.2.1 d.property.2.2.1).pullback
      (ContinuousMap.snd : C(X × Y, Y))
  obtain ⟨upper, hupper⟩ := exists_bundleHom_linearCombination (a.1.externalProductSource b.1)
    ((a.1.target.pullback ContinuousMap.fst).tensor
      (b.1.source.pullback ContinuousMap.snd))
    ((D.tensor (Hom.id _)).comp sumFst) (((Hom.id _).tensor E').comp sumSnd)
    (ContinuousMap.const _ 1) (ContinuousMap.const _ (-1))
  obtain ⟨lower, hlower⟩ := exists_bundleHom_linearCombination (a.1.externalProductSource b.1)
    ((a.1.source.pullback ContinuousMap.fst).tensor
      (b.1.target.pullback ContinuousMap.snd))
    (((Hom.id _).tensor E).comp sumFst) ((D'.tensor (Hom.id _)).comp sumSnd)
    (ContinuousMap.const _ 1) (ContinuousMap.const _ 1)
  refine ⟨{ linearMap z := reciprocalTensorSymbol
              (a.1.datum.cutoffLinearMap c.val.1 z.1)
              (a.1.datum.inverse.cutoffLinearMap c.val.1 z.1)
              (b.1.datum.cutoffLinearMap d.val.1 z.2)
              (b.1.datum.inverse.cutoffLinearMap d.val.1 z.2)
            continuous_total := ?_ }, fun _ ↦ rfl⟩
  apply continuous_induced_rng.mpr
  apply (upper.continuous_total.prodMk lower.continuous_total).congr
  intro z
  apply Prod.ext <;> apply congrArg (TotalSpace.mk z.proj)
  · rw [hupper]
    simp only [ContinuousMap.const_apply, one_smul, neg_one_smul]
    rfl
  · rw [hlower]
    simp only [ContinuousMap.const_apply, one_smul]
    rfl

omit hG hX hY in
private theorem cutoffProductTriple_boundary (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c : AdmissibleCutoff a) (d : AdmissibleCutoff b)
    (K : Set (X × Y)) (hK : IsCompact K)
    (h : (cutoffProductTriple a b c d).1.datum.control ⊆ K)
    (z : (Kᶜ : Set (X × Y))) (v : (a.1.externalProductSource b.1).Fiber z) :
    (((cutoffProductTriple a b c d).1.datum.enlarge K hK h).boundary.linearEquiv z) v =
      reciprocalTensorSymbol (a.1.datum.cutoffLinearMap c.val.1 z.val.1)
        (a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1)
        (b.1.datum.cutoffLinearMap d.val.1 z.val.2)
        (b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) v := by
  exact ((cutoffProductTriple a b c d).1.datum.enlarge_apply K hK h z v).trans rfl

omit hG hX hY in
private theorem cutoffProductTriple_symbol_bijective (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c : AdmissibleCutoff a) (d : AdmissibleCutoff b)
    (z : X × Y) (hz : z ∉ (cutoffProductTriple a b c d).1.datum.control) :
    Function.Bijective (reciprocalTensorSymbol
      (a.1.datum.cutoffLinearMap c.val.1 z.1) (a.1.datum.inverse.cutoffLinearMap c.val.1 z.1)
      (b.1.datum.cutoffLinearMap d.val.1 z.2) (b.1.datum.inverse.cutoffLinearMap d.val.1 z.2)) := by
  let j : (a.1.externalProductSource b.1).Fiber z ≃ₗ[ℂ] (a.1.externalProductTarget b.1).Fiber z :=
    (cutoffProductTriple a b c d).1.datum.boundary.linearEquiv ⟨z, hz⟩
  exact j.bijective

private def blendCutoffTime (t r s : I) : I :=
  ⟨(1 - (t : ℝ)) * r + (t : ℝ) * s, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) r.property.1)
        (mul_nonneg t.property.1 s.property.1)
    · calc
        (1 - (t : ℝ)) * r + (t : ℝ) * s ≤
            (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left r.property.2
            (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left s.property.2 t.property.1)
        _ = 1 := by ring⟩

private def blendCutoffMap {a : EquivariantSupportBundleTriple G X}
    (c₀ c₁ : AdmissibleCutoff a) (t : I) : C(X, I) :=
  ⟨fun x ↦ blendCutoffTime t (c₀.val.1 x) (c₁.val.1 x), by
    apply Continuous.subtype_mk
    exact (continuous_const.mul
      (continuous_subtype_val.comp c₀.val.1.continuous)).add
        (continuous_const.mul (continuous_subtype_val.comp c₁.val.1.continuous))⟩

private def blendAdmissibleCutoffs {a : EquivariantSupportBundleTriple G X}
    (c₀ c₁ : AdmissibleCutoff a) (t : I) : AdmissibleCutoff a := by
  let ρ := blendCutoffMap c₀ c₁
  let L := c₀.val.2.2 ∪ c₁.val.2.2
  have hL : IsCompact L := c₀.property.2.2.2.1.union c₁.property.2.2.2.1
  have hLinv (g : G) (x : X) : g • x ∈ L ↔ x ∈ L :=
    or_congr (c₀.property.2.2.2.2.2.2 g x) (c₁.property.2.2.2.2.2.2 g x)
  have hρzero (t : I) (x : X) (hx : x ∈ c₀.val.2.1 ∩ c₁.val.2.1) : ρ t x = 0 := by
    apply Subtype.ext
    simp only [ρ, blendCutoffMap, ContinuousMap.coe_mk, blendCutoffTime, c₀.property.2.2.1 x hx.1,
      c₁.property.2.2.1 x hx.2, Set.Icc.coe_zero, mul_zero, add_zero]
  have hρone (t : I) (x : X) (hx : x ∉ L) : ρ t x = 1 := by
    apply Subtype.ext
    have hx₀ : x ∉ c₀.val.2.2 := fun h ↦ hx (Or.inl h)
    have hx₁ : x ∉ c₁.val.2.2 := fun h ↦ hx (Or.inr h)
    simp only [ρ, blendCutoffMap, ContinuousMap.coe_mk, blendCutoffTime,
      c₀.property.2.2.2.2.1 x hx₀,
      c₁.property.2.2.2.2.1 x hx₁, Set.Icc.coe_one, mul_one]
    ring
  exact ⟨(ρ t, c₀.val.2.1 ∩ c₁.val.2.1, L),
      c₀.property.1.inter c₁.property.1,
      fun _ hx ↦ ⟨c₀.property.2.1 hx, c₁.property.2.1 hx⟩,
      hρzero t, hL, hρone t,
      fun g x ↦ by
        change blendCutoffTime t (c₀.val.1 (g • x)) (c₁.val.1 (g • x)) = _
        rw [c₀.property.2.2.2.2.2.1, c₁.property.2.2.2.2.2.1]
        rfl, hLinv⟩

/-- Pointwise bijectivity makes the straight-line cutoff interpolation a bundle isomorphism. -/
theorem exists_interpolatedCutoffIso {Z : Type*} [TopologicalSpace Z]
    (K : Set Z) (E F : FiniteBundle Z) (q₀ q₁ : Hom E.Fiber F.Fiber)
    (hbij : ∀ (t : I) (x : (Kᶜ : Set Z)), Function.Bijective
      (((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap x.val + ((t : ℝ) : ℂ) • q₁.linearMap x.val)) :
    let i := ContinuousMap.subtypeVal (Kᶜ : Set Z)
    let p : C(I × (Kᶜ : Set Z), (Kᶜ : Set Z)) := ContinuousMap.snd
    ∃ comparison : Iso ((E.pullback i).pullback p).Fiber ((F.pullback i).pullback p).Fiber,
      ∀ (x : I × (Kᶜ : Set Z)) (v : E.Fiber x.2.val),
        comparison.linearEquiv x v =
          ((1 - (x.1 : ℝ) : ℝ) : ℂ) • q₀.linearMap x.2.val v +
            ((x.1 : ℝ) : ℂ) • q₁.linearMap x.2.val v := by
  intro i p
  let r : C(I × (Kᶜ : Set Z), ℂ) :=
    ⟨fun x ↦ ((1 - (x.1 : ℝ) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))⟩
  let s : C(I × (Kᶜ : Set Z), ℂ) :=
    ⟨fun x ↦ ((x.1 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)⟩
  obtain ⟨q, hq⟩ := exists_bundleHom_linearCombination
    ((E.pullback i).pullback p) ((F.pullback i).pullback p)
    ((q₀.pullback i).pullback p) ((q₁.pullback i).pullback p) r s
  have hqbij (x : I × (Kᶜ : Set Z)) : Function.Bijective (q.linearMap x) := by
    rw [hq]
    exact hbij x.1 x.2
  refine ⟨q.toIso hqbij, ?_⟩
  intro x v
  exact LinearMap.congr_fun (hq x) v

omit hG hX hY in
private theorem cutoffProductTriple_hom_intertwines
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (c : AdmissibleCutoff a) (d : AdmissibleCutoff b)
    (q : Hom (a.1.externalProductSource b.1).Fiber (a.1.externalProductTarget b.1).Fiber)
    (hq : ∀ z, q.linearMap z = reciprocalTensorSymbol
      (a.1.datum.cutoffLinearMap c.val.1 z.1) (a.1.datum.inverse.cutoffLinearMap c.val.1 z.1)
      (b.1.datum.cutoffLinearMap d.val.1 z.2) (b.1.datum.inverse.cutoffLinearMap d.val.1 z.2))
    (K : Set (X × Y)) (hK : IsCompact K)
    (h : (cutoffProductTriple a b c d).1.datum.control ⊆ K)
    (hKinv : ∀ (g : G) (z : X × Y), g • z ∈ K ↔ z ∈ K)
    (g : G) (z : (Kᶜ : Set (X × Y))) (v : (a.1.externalProductSource b.1).Fiber z.val) :
    q.linearMap (g • z.val) ((a.externalProductSourceAction b).linearMap g z.val v) =
      (a.externalProductTargetAction b).linearMap g z.val (q.linearMap z.val v) := by
  let z' : (Kᶜ : Set (X × Y)) := ⟨g • z.val, fun hz ↦ z.property ((hKinv g z.val).mp hz)⟩
  have hl := (LinearMap.congr_fun (hq z'.val)
    ((a.externalProductSourceAction b).linearMap g z.val v)).trans
    (cutoffProductTriple_boundary a b c d K hK h z' _).symm
  have hr := (cutoffProductTriple_boundary a b c d K hK h z v).trans
    (LinearMap.congr_fun (hq z.val) v).symm
  have hi := ((cutoffProductTriple a b c d).2.isEquivariant.enlarge
    K hK h hKinv).boundary_intertwines g z v
  exact hl.trans (hi.trans (congrArg ((a.externalProductTargetAction b).linearMap g z.val) hr))

omit hG in
/-- An equivariant straight-line cutoff interpolation gives a homotopy of support triples. -/
theorem equivariantHomotopy_of_cutoffInterpolation
    {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (E F : FiniteBundle Z)
    (sourceAction : EquivariantStructure G E.Fiber) (targetAction : EquivariantStructure G F.Fiber)
    (A₀ A₁ : CompactSupportTriple E.Fiber F.Fiber)
    (K : Set Z) (hK : IsCompact K) (hKinv : ∀ (g : G) (z : Z), g • z ∈ K ↔ z ∈ K)
    (hleft : A₀.control ⊆ K) (hright : A₁.control ⊆ K)
    (q₀ q₁ : Hom E.Fiber F.Fiber)
    (h₀ : ∀ (z : (Kᶜ : Set Z)) v,
      q₀.linearMap z.val v = (A₀.enlarge K hK hleft).boundary.linearEquiv z v)
    (h₁ : ∀ (z : (Kᶜ : Set Z)) v,
      q₁.linearMap z.val v = (A₁.enlarge K hK hright).boundary.linearEquiv z v)
    (heqv₀ : ∀ (g : G) (z : (Kᶜ : Set Z)) v,
      q₀.linearMap (g • z.val) (sourceAction.linearMap g z.val v) =
        targetAction.linearMap g z.val (q₀.linearMap z.val v))
    (heqv₁ : ∀ (g : G) (z : (Kᶜ : Set Z)) v,
      q₁.linearMap (g • z.val) (sourceAction.linearMap g z.val v) =
        targetAction.linearMap g z.val (q₁.linearMap z.val v)) :
    let i := ContinuousMap.subtypeVal (Kᶜ : Set Z)
    let p : C(I × (Kᶜ : Set Z), (Kᶜ : Set Z)) := ContinuousMap.snd
    ∀ comparison : Iso ((E.pullback i).pullback p).Fiber ((F.pullback i).pullback p).Fiber,
      (∀ (x : I × (Kᶜ : Set Z)) (v : E.Fiber x.2.val),
        comparison.linearEquiv x v =
          ((1 - (x.1 : ℝ) : ℝ) : ℂ) • q₀.linearMap x.2.val v +
            ((x.1 : ℝ) : ℂ) • q₁.linearMap x.2.val v) →
      Nonempty (CompactSupportTriple.EquivariantHomotopy sourceAction targetAction A₀ A₁) := by
  intro i p comparison he
  refine ⟨{ control := K
            isCompact_control := hK
            invariant_control := hKinv
            left_control := hleft
            right_control := hright
            homotopy := { iso := comparison, map_zero := ?_, map_one := ?_ }
            intertwines := ?_ }⟩
  · intro z v
    refine (he (0, z) v).trans ?_
    simp only [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, add_zero]
    exact h₀ z v
  · intro z v
    refine (he (1, z) v).trans ?_
    simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_smul,
      Complex.ofReal_one, one_smul, zero_add]
    exact h₁ z v
  · intro t g z v
    let z' : (Kᶜ : Set Z) := ⟨g • z.val, fun hz ↦ z.property ((hKinv g z.val).mp hz)⟩
    let action := targetAction.linearMap g z.val
    refine (he (t, z') _).trans ?_
    change ((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap (g • z.val)
      (sourceAction.linearMap g z.val v) +
        ((t : ℝ) : ℂ) • q₁.linearMap (g • z.val) (sourceAction.linearMap g z.val v) = _
    rw [heqv₀, heqv₁]
    exact ((action.map_add _ _).trans
      (congrArg₂ (· + ·) (action.map_smul _ _) (action.map_smul _ _))).symm.trans
        (congrArg action (he (t, z) v).symm)

private theorem cutoffProductTriple_class_eq (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c₀ c₁ : AdmissibleCutoff a)
    (d₀ d₁ : AdmissibleCutoff b) :
    (cutoffProductTriple a b c₀ d₀).kZeroClass = (cutoffProductTriple a b c₁ d₁).kZeroClass := by
  classical
  -- Convex interpolation keeps a common zero neighborhood and a common compact exterior.
  let ρ := blendCutoffMap c₀ c₁
  let τ := blendCutoffMap d₀ d₁
  let L := c₀.val.2.2 ∪ c₁.val.2.2
  let M := d₀.val.2.2 ∪ d₁.val.2.2
  have hL : IsCompact L := c₀.property.2.2.2.1.union c₁.property.2.2.2.1
  have hM : IsCompact M := d₀.property.2.2.2.1.union d₁.property.2.2.2.1
  have hLinv (g : G) (x : X) : g • x ∈ L ↔ x ∈ L :=
    or_congr (c₀.property.2.2.2.2.2.2 g x) (c₁.property.2.2.2.2.2.2 g x)
  have hMinv (g : G) (y : Y) : g • y ∈ M ↔ y ∈ M :=
    or_congr (d₀.property.2.2.2.2.2.2 g y) (d₁.property.2.2.2.2.2.2 g y)
  let ct := blendAdmissibleCutoffs c₀ c₁
  let dt := blendAdmissibleCutoffs d₀ d₁
  obtain ⟨q₀, hq₀⟩ := exists_cutoffBundleMap a b c₀ d₀
  obtain ⟨q₁, hq₁⟩ := exists_cutoffBundleMap a b c₁ d₁
  have mixed (t : I) (z : X × Y) :
      reciprocalTensorSymbol (a.1.datum.cutoffLinearMap (ρ t) z.1)
          (a.1.datum.inverse.cutoffLinearMap (ρ t) z.1)
          (b.1.datum.cutoffLinearMap (τ t) z.2)
          (b.1.datum.inverse.cutoffLinearMap (τ t) z.2) =
        ((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap z +
          ((t : ℝ) : ℂ) • q₁.linearMap z := by
    have h₀ := cutoffLinearMap_blend a.1.source a.1.target a.1.datum
      c₀.val.1 c₁.val.1 (ρ t) t z.1 rfl
    have h₁ := cutoffLinearMap_blend a.1.target a.1.source a.1.datum.inverse
      c₀.val.1 c₁.val.1 (ρ t) t z.1 rfl
    have h₂ := cutoffLinearMap_blend b.1.source b.1.target b.1.datum
      d₀.val.1 d₁.val.1 (τ t) t z.2 rfl
    have h₃ := cutoffLinearMap_blend b.1.target b.1.source b.1.datum.inverse
      d₀.val.1 d₁.val.1 (τ t) t z.2 rfl
    erw [h₀, h₁, h₂, h₃, hq₀, hq₁]
    exact reciprocalTensorSymbol_linearCombination _ _ _ _ _ _ _ _ _ _
  -- The original block interpolation is jointly continuous on one fixed exterior.
  let K := Set.prod L M
  have hK : IsCompact K := hL.prod hM
  have hKinv (g : G) (z : X × Y) : g • z ∈ K ↔ z ∈ K :=
    and_congr (hLinv g z.1) (hMinv g z.2)
  have hbij (t : I) (x : (Kᶜ : Set (X × Y))) : Function.Bijective
      (((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap x.val + ((t : ℝ) : ℂ) • q₁.linearMap x.val) := by
    erw [← mixed t x.val]
    exact cutoffProductTriple_symbol_bijective a b (ct t) (dt t) x.val x.property
  obtain ⟨e, he⟩ := exists_interpolatedCutoffIso K
    (a.1.externalProductSource b.1) (a.1.externalProductTarget b.1) q₀ q₁ hbij
  let A₀ : CompactSupportTriple (a.1.externalProductSource b.1).Fiber
      (a.1.externalProductTarget b.1).Fiber := (cutoffProductTriple a b c₀ d₀).1.datum
  let A₁ : CompactSupportTriple (a.1.externalProductSource b.1).Fiber
      (a.1.externalProductTarget b.1).Fiber := (cutoffProductTriple a b c₁ d₁).1.datum
  have hleft : A₀.control ⊆ K :=
    fun _ hz ↦ ⟨Or.inl hz.1, Or.inl hz.2⟩
  have hright : A₁.control ⊆ K :=
    fun _ hz ↦ ⟨Or.inr hz.1, Or.inr hz.2⟩
  have h₀ (z : (Kᶜ : Set (X × Y))) (v : (a.1.externalProductSource b.1).Fiber z.val) :
      q₀.linearMap z.val v = (A₀.enlarge K hK hleft).boundary.linearEquiv z v :=
    (LinearMap.congr_fun (hq₀ z.val) v).trans
      (cutoffProductTriple_boundary a b c₀ d₀ K hK hleft z v).symm
  have h₁ (z : (Kᶜ : Set (X × Y))) (v : (a.1.externalProductSource b.1).Fiber z.val) :
      q₁.linearMap z.val v = (A₁.enlarge K hK hright).boundary.linearEquiv z v :=
    (LinearMap.congr_fun (hq₁ z.val) v).trans
      (cutoffProductTriple_boundary a b c₁ d₁ K hK hright z v).symm
  have hHomotopy := equivariantHomotopy_of_cutoffInterpolation
    (a.1.externalProductSource b.1) (a.1.externalProductTarget b.1)
    (a.externalProductSourceAction b) (a.externalProductTargetAction b) A₀ A₁
    K hK hKinv hleft hright q₀ q₁ h₀ h₁
    (cutoffProductTriple_hom_intertwines a b c₀ d₀ q₀ hq₀ K hK hleft hKinv)
    (cutoffProductTriple_hom_intertwines a b c₁ d₁ q₁ hq₁ K hK hright hKinv) e he
  exact equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
    (a.1.externalProductSource b.1) (a.1.externalProductTarget b.1)
    (a.externalProductSourceAction b) (a.externalProductTargetAction b) _ _ _ _ hHomotopy

omit hG in
private theorem equivariantSupportTriples_isIsomorphic_of_boundary
    {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (a b : EquivariantSupportBundleTriple G Z)
    (K : Set Z) (hK : IsCompact K) (hInv : ∀ (g : G) (x : Z), g • x ∈ K ↔ x ∈ K)
    (ha : a.1.datum.control ⊆ K) (hb : b.1.datum.control ⊆ K)
    (u : Iso a.1.source.Fiber b.1.source.Fiber) (v : Iso a.1.target.Fiber b.1.target.Fiber)
    (hu : u.IsEquivariant a.2.sourceAction b.2.sourceAction)
    (hv : v.IsEquivariant a.2.targetAction b.2.targetAction)
    (h : ∀ (x : (Kᶜ : Set Z)) (w : a.1.source.Fiber x),
      v.linearEquiv x ((a.1.datum.enlarge K hK ha).boundary.linearEquiv x w) =
        (b.1.datum.enlarge K hK hb).boundary.linearEquiv x (u.linearEquiv x w)) :
    a.IsIsomorphic b :=
  ⟨K, hK, hInv, ha, hb, u, v, hu, hv, h⟩

omit hG hX hY in
private theorem cutoffProductTriple_class_eq_of_natural (a a' : EquivariantSupportBundleTriple G X)
    (b b' : EquivariantSupportBundleTriple G Y)
    (c : AdmissibleCutoff a) (c' : AdmissibleCutoff a')
    (d : AdmissibleCutoff b) (d' : AdmissibleCutoff b')
    (u : Iso a.1.source.Fiber a'.1.source.Fiber)
    (v : Iso a.1.target.Fiber a'.1.target.Fiber)
    (w : Iso b.1.source.Fiber b'.1.source.Fiber)
    (z : Iso b.1.target.Fiber b'.1.target.Fiber)
    (hu : u.IsEquivariant a.2.sourceAction a'.2.sourceAction)
    (hv : v.IsEquivariant a.2.targetAction a'.2.targetAction)
    (hw : w.IsEquivariant b.2.sourceAction b'.2.sourceAction)
    (hz : z.IsEquivariant b.2.targetAction b'.2.targetAction)
    (hD : ∀ x q, v.linearEquiv x (a.1.datum.cutoffLinearMap c.val.1 x q) =
      a'.1.datum.cutoffLinearMap c'.val.1 x (u.linearEquiv x q))
    (hD' : ∀ x q, u.linearEquiv x (a.1.datum.inverse.cutoffLinearMap c.val.1 x q) =
      a'.1.datum.inverse.cutoffLinearMap c'.val.1 x (v.linearEquiv x q))
    (hE : ∀ y q, z.linearEquiv y (b.1.datum.cutoffLinearMap d.val.1 y q) =
      b'.1.datum.cutoffLinearMap d'.val.1 y (w.linearEquiv y q))
    (hE' : ∀ y q, w.linearEquiv y (b.1.datum.inverse.cutoffLinearMap d.val.1 y q) =
      b'.1.datum.inverse.cutoffLinearMap d'.val.1 y (z.linearEquiv y q)) :
    (cutoffProductTriple a b c d).kZeroClass = (cutoffProductTriple a' b' c' d').kZeroClass := by
  classical
  -- Tensor the supplied global comparisons, rather than choosing new equivariant maps.
  let p : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  let q : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let U := ((u.pullback p).tensor (w.pullback q)).sum
    ((v.pullback p).tensor (z.pullback q))
  let V := ((v.pullback p).tensor (w.pullback q)).sum
    ((u.pullback p).tensor (z.pullback q))
  have hux := (EquivariantStructure.pullback_maps _ _ p (fun _ _ ↦ rfl)).2 u hu
  have hvx := (EquivariantStructure.pullback_maps _ _ p (fun _ _ ↦ rfl)).2 v hv
  have hwy := (EquivariantStructure.pullback_maps _ _ q (fun _ _ ↦ rfl)).2 w hw
  have hzy := (EquivariantStructure.pullback_maps _ _ q (fun _ _ ↦ rfl)).2 z hz
  have huw := (EquivariantStructure.tensor_maps _ _ _ _).2 _ _ hux hwy
  have hvz := (EquivariantStructure.tensor_maps _ _ _ _).2 _ _ hvx hzy
  have hvw := (EquivariantStructure.tensor_maps _ _ _ _).2 _ _ hvx hwy
  have huz := (EquivariantStructure.tensor_maps _ _ _ _).2 _ _ hux hzy
  let left := cutoffProductTriple a b c d
  let right := cutoffProductTriple a' b' c' d'
  let K := left.1.datum.control ∪ right.1.datum.control
  have hK : IsCompact K := left.1.datum.isCompact_control.union right.1.datum.isCompact_control
  have hInv (g : G) (x : X × Y) : g • x ∈ K ↔ x ∈ K :=
    (left.2.isEquivariant.invariant_control g x).or
      (right.2.isEquivariant.invariant_control g x)
  have hSource : U.IsEquivariant left.2.sourceAction right.2.sourceAction :=
    fun g x r ↦ Prod.ext (huw g x r.1) (hvz g x r.2)
  have hTarget : V.IsEquivariant left.2.targetAction right.2.targetAction :=
    fun g x r ↦ Prod.ext (hvw g x r.1) (huz g x r.2)
  apply equivariantSupportTripleKZero_generator_relations.1 left right
  refine equivariantSupportTriples_isIsomorphic_of_boundary left right K hK hInv
    Set.subset_union_left Set.subset_union_right U V hSource hTarget ?_
  intro x r
  have hm := reciprocalTensorSymbol_natural_apply
    (a.1.datum.cutoffLinearMap c.val.1 x.val.1)
    (a.1.datum.inverse.cutoffLinearMap c.val.1 x.val.1)
    (b.1.datum.cutoffLinearMap d.val.1 x.val.2)
    (b.1.datum.inverse.cutoffLinearMap d.val.1 x.val.2)
    (a'.1.datum.cutoffLinearMap c'.val.1 x.val.1)
    (a'.1.datum.inverse.cutoffLinearMap c'.val.1 x.val.1)
    (b'.1.datum.cutoffLinearMap d'.val.1 x.val.2)
    (b'.1.datum.inverse.cutoffLinearMap d'.val.1 x.val.2)
    (u.linearEquiv x.val.1).toLinearMap (v.linearEquiv x.val.1).toLinearMap
    (w.linearEquiv x.val.2).toLinearMap (z.linearEquiv x.val.2).toLinearMap
    (hD x.val.1) (hD' x.val.1) (hE x.val.2) (hE' x.val.2) r
  have hl := cutoffProductTriple_boundary a b c d K hK Set.subset_union_left x r
  have hr := cutoffProductTriple_boundary a' b' c' d' K hK Set.subset_union_right x
    (U.linearEquiv x r)
  exact (congrArg (V.linearEquiv x) hl).trans (hm.trans hr.symm)

private def chosenCutoffProductClass (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) : EquivariantSupportTripleKZero G (X × Y) :=
  (cutoffProductTriple a b (Classical.choice (nonempty_admissibleCutoff a))
    (Classical.choice (nonempty_admissibleCutoff b))).kZeroClass

include hG hX hY in
private theorem chosenCutoffProductClass_eq (a : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) (c : AdmissibleCutoff a) (d : AdmissibleCutoff b) :
    chosenCutoffProductClass a b = (cutoffProductTriple a b c d).kZeroClass :=
  cutoffProductTriple_class_eq a b _ c _ d

include hG hX hY in
private theorem chosenCutoffProductClass_congr_left (a a' : EquivariantSupportBundleTriple G X)
    (h : a.IsIsomorphic a') (b : EquivariantSupportBundleTriple G Y) :
    chosenCutoffProductClass a b = chosenCutoffProductClass a' b := by
  classical
  obtain ⟨K, hK, hInv, ha, ha', u, v, hu, hv, hs⟩ := h
  obtain ⟨U, hU, hKU, _, L, hL, _, hLinv, ρ, hρinv, hzero, hone⟩ :=
    exists_invariant_time_cutoff (G := G) K hK
  let c : AdmissibleCutoff a := ⟨(ρ, U, L), hU, ha.trans hKU, hzero, hL, hone, hρinv, hLinv⟩
  let c' : AdmissibleCutoff a' := ⟨(ρ, U, L), hU, ha'.trans hKU, hzero, hL, hone, hρinv, hLinv⟩
  let d := Classical.choice (nonempty_admissibleCutoff b)
  obtain ⟨hD, hD'⟩ := cutoffSquare a.1 a'.1 K hK ha ha' u v hs ρ
    (fun x hx ↦ hzero x (hKU hx))
  exact (chosenCutoffProductClass_eq a b c d).trans
    ((cutoffProductTriple_class_eq_of_natural a a' b b c c' d d u v (Iso.refl _) (Iso.refl _) hu hv
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hD hD'
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans (chosenCutoffProductClass_eq a' b c' d).symm)

include hG hX hY in
private theorem chosenCutoffProductClass_congr_right (b b' : EquivariantSupportBundleTriple G Y)
    (h : b.IsIsomorphic b') (a : EquivariantSupportBundleTriple G X) :
    chosenCutoffProductClass a b = chosenCutoffProductClass a b' := by
  classical
  obtain ⟨K, hK, hInv, hb, hb', w, z, hw, hz, hs⟩ := h
  obtain ⟨V, hV, hKV, _, M, hM, _, hMinv, τ, hτinv, hzero, hone⟩ :=
    exists_invariant_time_cutoff (G := G) K hK
  let c := Classical.choice (nonempty_admissibleCutoff a)
  let d : AdmissibleCutoff b := ⟨(τ, V, M), hV, hb.trans hKV, hzero, hM, hone, hτinv, hMinv⟩
  let d' : AdmissibleCutoff b' := ⟨(τ, V, M), hV, hb'.trans hKV, hzero, hM, hone, hτinv, hMinv⟩
  obtain ⟨hE, hE'⟩ := cutoffSquare b.1 b'.1 K hK hb hb' w z hs τ
    (fun y hy ↦ hzero y (hKV hy))
  exact (chosenCutoffProductClass_eq a b c d).trans
    ((cutoffProductTriple_class_eq_of_natural a a b b' c c d d' (Iso.refl _) (Iso.refl _) w z
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hw hz
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hE hE').trans (chosenCutoffProductClass_eq a b' c d').symm)

omit hG hX hY in
private theorem eq_zero_of_empty_control {Z : Type _} [TopologicalSpace Z] [T2Space Z]
    [MulAction G Z] [ContinuousSMul G Z] (a : EquivariantSupportBundleTriple G Z)
    (hempty : a.1.datum.control = ∅) : a.kZeroClass = 0 := by
  classical
  -- An empty support lets the original boundary extend across the entire base.
  let ρ : C(Z, I) := ContinuousMap.const Z 1
  have ha : a.1.datum.control ⊆ ∅ := by rw [hempty]
  let q := a.1.datum.cutoffHom ρ ∅ isOpen_empty ha (by simp)
  have hout (x : Z) : x ∉ a.1.datum.control := by simp [hempty]
  have hq (x : Z) (r : a.1.source.Fiber x) :
      q.linearMap x r = a.1.datum.boundary.linearEquiv ⟨x, hout x⟩ r := by
    change a.1.datum.cutoffLinearMap ρ x r = _
    rw [a.1.datum.cutoffLinearMap_apply_of_not_mem ρ x (hout x)]
    simp only [ρ, ContinuousMap.const_apply, Set.Icc.coe_one, Complex.ofReal_one, one_smul]
    rfl
  have hbij (x : Z) : Function.Bijective (q.linearMap x) := by
    have hm : q.linearMap x = (a.1.datum.boundary.linearEquiv ⟨x, hout x⟩).toLinearMap :=
      LinearMap.ext (hq x)
    rw [hm]
    exact (a.1.datum.boundary.linearEquiv ⟨x, hout x⟩).bijective
  let e := q.toIso hbij
  have he (x : Z) (r : a.1.source.Fiber x) :
      e.linearEquiv x r = a.1.datum.boundary.linearEquiv ⟨x, hout x⟩ r := hq x r
  have hequiv : e.IsEquivariant a.2.sourceAction a.2.targetAction := by
    intro g x r
    change e.linearEquiv (g • x) (a.2.sourceAction.linearMap g x r) =
      a.2.targetAction.linearMap g x (e.linearEquiv x r)
    rw [he, he]
    exact a.2.isEquivariant.boundary_intertwines g ⟨x, hout x⟩ r
  have hequivInv : e.symm.IsEquivariant a.2.targetAction a.2.sourceAction := by
    intro g x r
    apply (e.linearEquiv (g • x)).injective
    change e.linearEquiv (g • x) ((e.linearEquiv (g • x)).symm
      (a.2.targetAction.linearMap g x r)) =
        e.linearEquiv (g • x) (a.2.sourceAction.linearMap g x ((e.linearEquiv x).symm r))
    refine ((e.linearEquiv (g • x)).apply_symm_apply _).trans ?_
    exact ((hequiv g x ((e.linearEquiv x).symm r)).trans
      (congrArg (a.2.targetAction.linearMap g x)
        ((e.linearEquiv x).apply_symm_apply r))).symm
  have hi : a.IsIsomorphic (EquivariantSupportBundleTriple.identity
      a.1.source a.2.sourceAction) := by
    refine ⟨∅, isCompact_empty, (fun _ _ ↦ Iff.rfl), ha, Set.Subset.refl _,
      Iso.refl _, e.symm, (fun _ _ _ ↦ rfl), hequivInv, ?_⟩
    intro x r
    have hl := a.1.datum.enlarge_apply ∅ isCompact_empty ha x r
    have hr := (SupportBundleTriple.identity a.1.source).datum.enlarge_apply
      ∅ isCompact_empty (Set.Subset.refl _) x r
    rw [hl]
    change (e.linearEquiv x).symm
      (a.1.datum.boundary.linearEquiv ⟨x.val, hout x.val⟩ r) = _
    rw [← he, LinearEquiv.symm_apply_apply]
    exact hr.symm
  exact (equivariantSupportTripleKZero_generator_relations.1 _ _ hi).trans
    (equivariantSupportTripleKZero_generator_relations.2.2 _ _)

include hG hX hY in
private theorem chosenCutoffProductClass_identity_left (E : FiniteBundle X)
    (ρE : EquivariantStructure G E.Fiber)
    (b : EquivariantSupportBundleTriple G Y) :
    chosenCutoffProductClass (EquivariantSupportBundleTriple.identity E ρE) b = 0 := by
  classical
  let a := EquivariantSupportBundleTriple.identity E ρE
  let c : AdmissibleCutoff a := ⟨(ContinuousMap.const X 1, ∅, ∅), isOpen_empty,
    Set.Subset.refl _, (by simp), isCompact_empty, (by simp), (by simp),
    fun _ _ ↦ Iff.rfl⟩
  let d := Classical.choice (nonempty_admissibleCutoff b)
  refine (chosenCutoffProductClass_eq a b c d).trans
    (eq_zero_of_empty_control (cutoffProductTriple a b c d) ?_)
  change Set.prod (∅ : Set X) d.val.2.2 = ∅
  exact Set.empty_prod

include hG hX hY in
private theorem chosenCutoffProductClass_identity_right (F : FiniteBundle Y)
    (ρF : EquivariantStructure G F.Fiber)
    (a : EquivariantSupportBundleTriple G X) :
    chosenCutoffProductClass a (EquivariantSupportBundleTriple.identity F ρF) = 0 := by
  classical
  let b := EquivariantSupportBundleTriple.identity F ρF
  let c := Classical.choice (nonempty_admissibleCutoff a)
  let d : AdmissibleCutoff b := ⟨(ContinuousMap.const Y 1, ∅, ∅), isOpen_empty,
    Set.Subset.refl _, (by simp), isCompact_empty, (by simp), (by simp),
    fun _ _ ↦ Iff.rfl⟩
  refine (chosenCutoffProductClass_eq a b c d).trans
    (eq_zero_of_empty_control (cutoffProductTriple a b c d) ?_)
  change Set.prod c.val.2.2 (∅ : Set Y) = ∅
  exact Set.prod_empty

omit hG hX hY [T2Space X] [T2Space Y] in
private theorem tensor_sum_distributivity_left (J J' : FiniteBundle X) (K : FiniteBundle Y)
    (ρJ : EquivariantStructure G J.Fiber) (ρJ2 : EquivariantStructure G J'.Fiber)
    (ρK : EquivariantStructure G K.Fiber) :
    ∃ e : Iso
      (((J.sum J').pullback ContinuousMap.fst).tensor
        (K.pullback ContinuousMap.snd)).Fiber
      ((((J.pullback ContinuousMap.fst).tensor (K.pullback ContinuousMap.snd)).sum
        ((J'.pullback ContinuousMap.fst).tensor (K.pullback ContinuousMap.snd))).Fiber),
      (∀ z w, e.linearEquiv z w = TensorProduct.prodLeft ℂ ℂ
        (J.Fiber z.1) (J'.Fiber z.1) (K.Fiber z.2) w) ∧
      e.IsEquivariant
        (((ρJ.sum ρJ2).pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
          (ρK.pullback ContinuousMap.snd (fun _ _ ↦ rfl)))
        ((((ρJ.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
          (ρK.pullback ContinuousMap.snd (fun _ _ ↦ rfl))).sum
            ((ρJ2.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
              (ρK.pullback ContinuousMap.snd (fun _ _ ↦ rfl))))) := by
  classical
  let p : C(X × Y, X) := ContinuousMap.fst
  let q : C(X × Y, Y) := ContinuousMap.snd
  let A := ((J.sum J').pullback p).tensor (K.pullback q)
  let B := (J.pullback p).tensor (K.pullback q)
  let C := (J'.pullback p).tensor (K.pullback q)
  let f : Hom A.Fiber B.Fiber :=
    ((sumFst (E := J.Fiber) (F := J'.Fiber)).pullback p).tensor (Hom.id _)
  let g : Hom A.Fiber C.Fiber :=
    ((sumSnd (E := J.Fiber) (F := J'.Fiber)).pullback p).tensor (Hom.id _)
  let d (z : X × Y) :=
    TensorProduct.prodLeft ℂ ℂ (J.Fiber z.1) (J'.Fiber z.1) (K.Fiber z.2)
  have hd (z : X × Y) (w : A.Fiber z) :
      d z w = (f.linearMap z w, g.linearMap z w) := by
    have hm : (d z).toLinearMap = (f.linearMap z).prod (g.linearMap z) := by
      apply TensorProduct.ext'
      intro u v
      rfl
    exact LinearMap.congr_fun hm w
  let D : Hom A.Fiber (B.sum C).Fiber :=
    { linearMap z := (d z).toLinearMap
      continuous_total := by
        apply continuous_induced_rng.mpr
        apply (f.continuous_total.prodMk g.continuous_total).congr
        intro z
        exact congrArg (fun w ↦
          ((⟨z.proj, w.1⟩ : TotalSpace Unit B.Fiber),
            (⟨z.proj, w.2⟩ : TotalSpace Unit C.Fiber))) (hd z.proj z.snd).symm }
  let e := D.toIso (fun z ↦ (d z).bijective)
  refine ⟨e, (fun _ _ ↦ rfl), ?_⟩
  intro g z w
  let sourceAction := ((ρJ.sum ρJ2).pullback p (fun _ _ ↦ rfl)).tensor
    (ρK.pullback q (fun _ _ ↦ rfl))
  let targetAction := ((ρJ.pullback p (fun _ _ ↦ rfl)).tensor
    (ρK.pullback q (fun _ _ ↦ rfl))).sum
      ((ρJ2.pullback p (fun _ _ ↦ rfl)).tensor
        (ρK.pullback q (fun _ _ ↦ rfl)))
  have hm : (e.linearEquiv (g • z)).toLinearMap.comp
      (sourceAction.linearMap g z) =
      (targetAction.linearMap g z).comp (e.linearEquiv z).toLinearMap := by
    apply TensorProduct.ext'
    intro u v
    rfl
  exact LinearMap.congr_fun hm w

omit hG hX hY [T2Space X] [T2Space Y] in
private theorem tensor_sum_distributivity_right (J : FiniteBundle X) (K K' : FiniteBundle Y)
    (ρJ : EquivariantStructure G J.Fiber) (ρK : EquivariantStructure G K.Fiber)
    (ρK2 : EquivariantStructure G K'.Fiber) :
    ∃ e : Iso
      ((J.pullback ContinuousMap.fst).tensor
        ((K.sum K').pullback ContinuousMap.snd)).Fiber
      ((((J.pullback ContinuousMap.fst).tensor (K.pullback ContinuousMap.snd)).sum
        ((J.pullback ContinuousMap.fst).tensor (K'.pullback ContinuousMap.snd))).Fiber),
      (∀ z w, e.linearEquiv z w = TensorProduct.prodRight ℂ ℂ
        (J.Fiber z.1) (K.Fiber z.2) (K'.Fiber z.2) w) ∧
      e.IsEquivariant
        ((ρJ.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
          ((ρK.sum ρK2).pullback ContinuousMap.snd (fun _ _ ↦ rfl)))
        ((((ρJ.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
          (ρK.pullback ContinuousMap.snd (fun _ _ ↦ rfl))).sum
            ((ρJ.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
              (ρK2.pullback ContinuousMap.snd (fun _ _ ↦ rfl))))) := by
  classical
  let p : C(X × Y, X) := ContinuousMap.fst
  let q : C(X × Y, Y) := ContinuousMap.snd
  let A := (J.pullback p).tensor ((K.sum K').pullback q)
  let B := (J.pullback p).tensor (K.pullback q)
  let C := (J.pullback p).tensor (K'.pullback q)
  let f : Hom A.Fiber B.Fiber :=
    (Hom.id _).tensor ((sumFst (E := K.Fiber) (F := K'.Fiber)).pullback q)
  let g : Hom A.Fiber C.Fiber :=
    (Hom.id _).tensor ((sumSnd (E := K.Fiber) (F := K'.Fiber)).pullback q)
  let d (z : X × Y) :=
    TensorProduct.prodRight ℂ ℂ (J.Fiber z.1) (K.Fiber z.2) (K'.Fiber z.2)
  have hd (z : X × Y) (w : A.Fiber z) :
      d z w = (f.linearMap z w, g.linearMap z w) := by
    have hm : (d z).toLinearMap = (f.linearMap z).prod (g.linearMap z) := by
      apply TensorProduct.ext'
      intro u v
      rfl
    exact LinearMap.congr_fun hm w
  let D : Hom A.Fiber (B.sum C).Fiber :=
    { linearMap z := (d z).toLinearMap
      continuous_total := by
        apply continuous_induced_rng.mpr
        apply (f.continuous_total.prodMk g.continuous_total).congr
        intro z
        exact congrArg (fun w ↦
          ((⟨z.proj, w.1⟩ : TotalSpace Unit B.Fiber),
            (⟨z.proj, w.2⟩ : TotalSpace Unit C.Fiber))) (hd z.proj z.snd).symm }
  let e := D.toIso (fun z ↦ (d z).bijective)
  refine ⟨e, (fun _ _ ↦ rfl), ?_⟩
  intro g z w
  let sourceAction := (ρJ.pullback p (fun _ _ ↦ rfl)).tensor
    ((ρK.sum ρK2).pullback q (fun _ _ ↦ rfl))
  let targetAction := ((ρJ.pullback p (fun _ _ ↦ rfl)).tensor
    (ρK.pullback q (fun _ _ ↦ rfl))).sum
      ((ρJ.pullback p (fun _ _ ↦ rfl)).tensor
        (ρK2.pullback q (fun _ _ ↦ rfl)))
  have hm : (e.linearEquiv (g • z)).toLinearMap.comp
      (sourceAction.linearMap g z) =
      (targetAction.linearMap g z).comp (e.linearEquiv z).toLinearMap := by
    apply TensorProduct.ext'
    intro u v
    rfl
  exact LinearMap.congr_fun hm w

omit hG hX hY [T2Space X] [T2Space Y] in
private theorem bundle_sum_shuffle (A B C D : FiniteBundle (X × Y))
    (ρJA : EquivariantStructure G A.Fiber) (ρJB : EquivariantStructure G B.Fiber)
    (ρJC : EquivariantStructure G C.Fiber) (ρJD : EquivariantStructure G D.Fiber) :
    ∃ e : Iso ((A.sum B).sum (C.sum D)).Fiber ((A.sum C).sum (B.sum D)).Fiber,
      (∀ z v, e.linearEquiv z v = ((v.1.1, v.2.1), (v.1.2, v.2.2))) ∧
      e.IsEquivariant ((ρJA.sum ρJB).sum (ρJC.sum ρJD))
        ((ρJA.sum ρJC).sum (ρJB.sum ρJD)) := by
  classical
  let S := (A.sum B).sum (C.sum D)
  let p₁ : Hom S.Fiber A.Fiber := sumFst.comp sumFst
  let p₂ : Hom S.Fiber B.Fiber := sumSnd.comp sumFst
  let p₃ : Hom S.Fiber C.Fiber := sumFst.comp sumSnd
  let p₄ : Hom S.Fiber D.Fiber := sumSnd.comp sumSnd
  let f : Hom S.Fiber (A.sum C).Fiber :=
    { linearMap z := (p₁.linearMap z).prod (p₃.linearMap z)
      continuous_total := continuous_induced_rng.mpr
        (p₁.continuous_total.prodMk p₃.continuous_total) }
  let g : Hom S.Fiber (B.sum D).Fiber :=
    { linearMap z := (p₂.linearMap z).prod (p₄.linearMap z)
      continuous_total := continuous_induced_rng.mpr
        (p₂.continuous_total.prodMk p₄.continuous_total) }
  let q : Hom S.Fiber ((A.sum C).sum (B.sum D)).Fiber :=
    { linearMap z :=
        (LinearEquiv.prodProdProdComm ℂ (A.Fiber z) (B.Fiber z)
          (C.Fiber z) (D.Fiber z)).toLinearMap
      continuous_total := continuous_induced_rng.mpr
        (f.continuous_total.prodMk g.continuous_total) }
  let e := q.toIso (fun z ↦
    (LinearEquiv.prodProdProdComm ℂ (A.Fiber z) (B.Fiber z)
      (C.Fiber z) (D.Fiber z)).bijective)
  exact ⟨e, (fun _ _ ↦ rfl), fun _ _ _ ↦ rfl⟩

private theorem reciprocalTensorSymbol_sum_left {A₀ A₁ B₀ B₁ C₀ C₁ : Type}
  [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
  [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
  [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (b : B₀ →ₗ[ℂ] B₁) (b' : B₁ →ₗ[ℂ] B₀)
    (e : C₀ →ₗ[ℂ] C₁) (e' : C₁ →ₗ[ℂ] C₀) :
    let U := ((TensorProduct.prodLeft ℂ ℂ A₀ B₀ C₀).prodCongr
      (TensorProduct.prodLeft ℂ ℂ A₁ B₁ C₁)).trans
        (LinearEquiv.prodProdProdComm ℂ (A₀ ⊗[ℂ] C₀) (B₀ ⊗[ℂ] C₀)
          (A₁ ⊗[ℂ] C₁) (B₁ ⊗[ℂ] C₁))
    let V := ((TensorProduct.prodLeft ℂ ℂ A₁ B₁ C₀).prodCongr
      (TensorProduct.prodLeft ℂ ℂ A₀ B₀ C₁)).trans
        (LinearEquiv.prodProdProdComm ℂ (A₁ ⊗[ℂ] C₀) (B₁ ⊗[ℂ] C₀)
          (A₀ ⊗[ℂ] C₁) (B₀ ⊗[ℂ] C₁))
    V.toLinearMap.comp (reciprocalTensorSymbol (d.prodMap b) (d'.prodMap b') e e') =
      ((reciprocalTensorSymbol d d' e e').prodMap
        (reciprocalTensorSymbol b b' e e')).comp U.toLinearMap := by
  classical
  dsimp only
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro r s
  all_goals
    rcases r with ⟨r, r'⟩
    simp [reciprocalTensorSymbol]

private theorem shuffle_pair_congr {A B C D : Type*} {p p' : A × B} {q q' : C × D}
    (hp : p = p') (hq : q = q') :
    ((p.1, q.1), (p.2, q.2)) = ((p'.1, q'.1), (p'.2, q'.2)) := by
  rw [hp, hq]

private theorem enlargedSum_boundary_apply {Z : Type*} [TopologicalSpace Z]
    (E F E' F' : FiniteBundle Z)
    (a : CompactSupportTriple E.Fiber F.Fiber) (b : CompactSupportTriple E'.Fiber F'.Fiber)
    (K : Set Z) (hK : IsCompact K) (ha : a.control ⊆ K) (hb : b.control ⊆ K)
    (z : (Kᶜ : Set Z)) (w : E.Fiber z.val × E'.Fiber z.val) :
    ((a.sum b).enlarge K hK (Set.union_subset ha hb)).boundary.linearEquiv z w =
      ((a.enlarge K hK ha).boundary.linearEquiv z w.1,
        (b.enlarge K hK hb).boundary.linearEquiv z w.2) := by
  have hab : a.control ∪ b.control ⊆ K := Set.union_subset ha hb
  let z' : ((a.control ∪ b.control)ᶜ : Set Z) := ⟨z.val, fun hz ↦ z.property (hab hz)⟩
  exact ((a.sum b).enlarge_apply K hK hab z w).trans
    ((CompactSupportTriple.sum_boundary_apply a b z' w).trans
      (Prod.ext (a.enlarge_apply K hK ha z w.1).symm (b.enlarge_apply K hK hb z w.2).symm))

omit hG hX hY in
private theorem cutoffProductTriple_sum_left (a a' : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y)
    (c : AdmissibleCutoff (a.sum a')) (d : AdmissibleCutoff b) :
    let c₀ : AdmissibleCutoff a := ⟨c.val, c.property.1,
      Set.subset_union_left.trans c.property.2.1, c.property.2.2⟩
    let c₁ : AdmissibleCutoff a' := ⟨c.val, c.property.1,
      Set.subset_union_right.trans c.property.2.1, c.property.2.2⟩
    (cutoffProductTriple (a.sum a') b c d).IsIsomorphic
      ((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)) := by
  classical
  intro c₀ c₁
  let p : C(X × Y, X) := ContinuousMap.fst
  let q : C(X × Y, Y) := ContinuousMap.snd
  -- Native tensor distributivity is followed by one equivariant middle-coordinate swap.
  obtain ⟨u₀, hu₀, heU₀⟩ := tensor_sum_distributivity_left a.1.source a'.1.source b.1.source
    a.2.sourceAction a'.2.sourceAction b.2.sourceAction
  obtain ⟨u₁, hu₁, heU₁⟩ := tensor_sum_distributivity_left a.1.target a'.1.target b.1.target
    a.2.targetAction a'.2.targetAction b.2.targetAction
  obtain ⟨v₀, hv₀, heV₀⟩ := tensor_sum_distributivity_left a.1.target a'.1.target b.1.source
    a.2.targetAction a'.2.targetAction b.2.sourceAction
  obtain ⟨v₁, hv₁, heV₁⟩ := tensor_sum_distributivity_left a.1.source a'.1.source b.1.target
    a.2.sourceAction a'.2.sourceAction b.2.targetAction
  obtain ⟨sU, hsU, heSU⟩ := bundle_sum_shuffle
    ((a.1.source.pullback p).tensor (b.1.source.pullback q))
    ((a'.1.source.pullback p).tensor (b.1.source.pullback q))
    ((a.1.target.pullback p).tensor (b.1.target.pullback q))
    ((a'.1.target.pullback p).tensor (b.1.target.pullback q))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a'.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
    ((a'.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
  obtain ⟨sV, hsV, heSV⟩ := bundle_sum_shuffle
    ((a.1.target.pullback p).tensor (b.1.source.pullback q))
    ((a'.1.target.pullback p).tensor (b.1.source.pullback q))
    ((a.1.source.pullback p).tensor (b.1.target.pullback q))
    ((a'.1.source.pullback p).tensor (b.1.target.pullback q))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a'.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
    ((a'.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
  let u := (u₀.sum u₁).trans sU
  let v := (v₀.sum v₁).trans sV
  have heU : u.IsEquivariant ((a.sum a').externalProductSourceAction b)
      (((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).2.sourceAction) := by
    intro g z w
    exact (congrArg (sU.linearEquiv (g • z))
      (Prod.ext (heU₀ g z w.1) (heU₁ g z w.2))).trans
        (heSU g z ((u₀.sum u₁).linearEquiv z w))
  have heV : v.IsEquivariant ((a.sum a').externalProductTargetAction b)
      (((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).2.targetAction) := by
    intro g z w
    exact (congrArg (sV.linearEquiv (g • z))
      (Prod.ext (heV₀ g z w.1) (heV₁ g z w.2))).trans
        (heSV g z ((v₀.sum v₁).linearEquiv z w))
  let K : Set (X × Y) := Set.prod c.val.2.2 d.val.2.2
  have hK : IsCompact K := c.property.2.2.2.1.prod d.property.2.2.2.1
  have hleft : (cutoffProductTriple (a.sum a') b c d).1.datum.control ⊆ K := Set.Subset.refl _
  have hright :
      ((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).1.datum.control ⊆ K :=
    Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)
  refine ⟨K, hK, (fun g z ↦ and_congr
    (c.property.2.2.2.2.2.2 g z.1) (d.property.2.2.2.2.2.2 g z.2)),
    hleft, hright, u, v, heU, heV, ?_⟩
  intro z w
  -- The common cutoff vanishes on the entire union, for the forward and inverse maps.
  obtain ⟨hD, hD'⟩ := cutoffSymbol_sum a.1.source a.1.target a'.1.source a'.1.target
    a.1.datum a'.1.datum c.val.1
    (fun x hx ↦ c.property.2.2.1 x (c.property.2.1 hx)) z.val.1
  have hR (w :
      ((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).1.source.Fiber z) :
      ((((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).1.datum.enlarge K
        hK hright).boundary.linearEquiv z) w =
      (reciprocalTensorSymbol (a.1.datum.cutoffLinearMap c.val.1 z.val.1)
        (a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1)
        (b.1.datum.cutoffLinearMap d.val.1 z.val.2)
        (b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) w.1,
      reciprocalTensorSymbol (a'.1.datum.cutoffLinearMap c.val.1 z.val.1)
        (a'.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1)
        (b.1.datum.cutoffLinearMap d.val.1 z.val.2)
        (b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) w.2) := by
    let left := cutoffProductTriple a b c₀ d
    let right := cutoffProductTriple a' b c₁ d
    have hl := cutoffProductTriple_boundary a b c₀ d K hK (Set.Subset.refl _) z w.1
    have hr := cutoffProductTriple_boundary a' b c₁ d K hK (Set.Subset.refl _) z w.2
    exact (enlargedSum_boundary_apply left.1.source left.1.target right.1.source right.1.target
      left.1.datum right.1.datum K hK (Set.Subset.refl _) (Set.Subset.refl _) z w).trans
        (Prod.ext hl hr)
  -- Identify the native maps with the algebraic distributions using their actual vectors.
  let dU₀ := TensorProduct.prodLeft ℂ ℂ
    (a.1.source.Fiber z.val.1) (a'.1.source.Fiber z.val.1) (b.1.source.Fiber z.val.2)
  let dU₁ := TensorProduct.prodLeft ℂ ℂ
    (a.1.target.Fiber z.val.1) (a'.1.target.Fiber z.val.1) (b.1.target.Fiber z.val.2)
  let dV₀ := TensorProduct.prodLeft ℂ ℂ
    (a.1.target.Fiber z.val.1) (a'.1.target.Fiber z.val.1) (b.1.source.Fiber z.val.2)
  let dV₁ := TensorProduct.prodLeft ℂ ℂ
    (a.1.source.Fiber z.val.1) (a'.1.source.Fiber z.val.1) (b.1.target.Fiber z.val.2)
  let CU := (dU₀.prodCongr dU₁).trans
    (LinearEquiv.prodProdProdComm ℂ
      (a.1.source.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
      (a'.1.source.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
      (a.1.target.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2)
      (a'.1.target.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2))
  let CV := (dV₀.prodCongr dV₁).trans
    (LinearEquiv.prodProdProdComm ℂ
      (a.1.target.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
      (a'.1.target.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
      (a.1.source.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2)
      (a'.1.source.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2))
  have hu (w : (cutoffProductTriple (a.sum a') b c d).1.source.Fiber z) :
      u.linearEquiv z w = CU w :=
    (hsU z _).trans (shuffle_pair_congr (hu₀ z w.1) (hu₁ z w.2))
  have hv (w : (cutoffProductTriple (a.sum a') b c d).1.target.Fiber z) :
      v.linearEquiv z w = CV w :=
    (hsV z _).trans (shuffle_pair_congr (hv₀ z w.1) (hv₁ z w.2))
  let f := a.1.datum.cutoffLinearMap c.val.1 z.val.1
  let f' := a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1
  let g := a'.1.datum.cutoffLinearMap c.val.1 z.val.1
  let g' := a'.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1
  let e := b.1.datum.cutoffLinearMap d.val.1 z.val.2
  let e' := b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2
  have hL := cutoffProductTriple_boundary (a.sum a') b c d K hK hleft z w
  have hsymbol :
      reciprocalTensorSymbol ((a.sum a').1.datum.cutoffLinearMap c.val.1 z.val.1)
          ((a.sum a').1.datum.inverse.cutoffLinearMap c.val.1 z.val.1) e e' =
        reciprocalTensorSymbol (f.prodMap g) (f'.prodMap g') e e' :=
    congrArg₂ (fun D D' ↦ reciprocalTensorSymbol D D' e e')
      (LinearMap.ext hD) (LinearMap.ext hD')
  let R := (reciprocalTensorSymbol f f' e e').prodMap (reciprocalTensorSymbol g g' e e')
  let normalized := reciprocalTensorSymbol (f.prodMap g) (f'.prodMap g') e e' w
  refine (congrArg (v.linearEquiv z) (hL.trans (LinearMap.congr_fun hsymbol w))).trans ?_
  refine (hv normalized).trans ?_
  have h := LinearMap.congr_fun (reciprocalTensorSymbol_sum_left f f' g g' e e') w
  change CV normalized = R (CU w) at h
  exact h.trans ((congrArg R (hu w).symm).trans (hR (u.linearEquiv z w)).symm)

private theorem reciprocalTensorSymbol_sum_right {A₀ A₁ B₀ B₁ C₀ C₁ : Type}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (b : B₀ →ₗ[ℂ] B₁) (b' : B₁ →ₗ[ℂ] B₀)
    (e : C₀ →ₗ[ℂ] C₁) (e' : C₁ →ₗ[ℂ] C₀) :
    let U := ((TensorProduct.prodRight ℂ ℂ A₀ B₀ C₀).prodCongr
      (TensorProduct.prodRight ℂ ℂ A₁ B₁ C₁)).trans
        (LinearEquiv.prodProdProdComm ℂ (A₀ ⊗[ℂ] B₀) (A₀ ⊗[ℂ] C₀)
          (A₁ ⊗[ℂ] B₁) (A₁ ⊗[ℂ] C₁))
    let V := ((TensorProduct.prodRight ℂ ℂ A₁ B₀ C₀).prodCongr
      (TensorProduct.prodRight ℂ ℂ A₀ B₁ C₁)).trans
        (LinearEquiv.prodProdProdComm ℂ (A₁ ⊗[ℂ] B₀) (A₁ ⊗[ℂ] C₀)
          (A₀ ⊗[ℂ] B₁) (A₀ ⊗[ℂ] C₁))
    V.toLinearMap.comp (reciprocalTensorSymbol d d' (b.prodMap e) (b'.prodMap e')) =
      ((reciprocalTensorSymbol d d' b b').prodMap
        (reciprocalTensorSymbol d d' e e')).comp U.toLinearMap := by
  classical
  dsimp only
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro r s
  all_goals
    simp [reciprocalTensorSymbol]

omit hG hX hY in
private theorem cutoffProductTriple_sum_right (a : EquivariantSupportBundleTriple G X)
    (b b' : EquivariantSupportBundleTriple G Y)
    (c : AdmissibleCutoff a) (d : AdmissibleCutoff (b.sum b')) :
    let d₀ : AdmissibleCutoff b := ⟨d.val, d.property.1,
      Set.subset_union_left.trans d.property.2.1, d.property.2.2⟩
    let d₁ : AdmissibleCutoff b' := ⟨d.val, d.property.1,
      Set.subset_union_right.trans d.property.2.1, d.property.2.2⟩
    (cutoffProductTriple a (b.sum b') c d).IsIsomorphic
      ((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)) := by
  classical
  intro d₀ d₁
  let p : C(X × Y, X) := ContinuousMap.fst
  let q : C(X × Y, Y) := ContinuousMap.snd
  -- Distribute the native Y sums, then put the same two even and odd terms together.
  obtain ⟨u₀, hu₀, heU₀⟩ := tensor_sum_distributivity_right a.1.source b.1.source b'.1.source
    a.2.sourceAction b.2.sourceAction b'.2.sourceAction
  obtain ⟨u₁, hu₁, heU₁⟩ := tensor_sum_distributivity_right a.1.target b.1.target b'.1.target
    a.2.targetAction b.2.targetAction b'.2.targetAction
  obtain ⟨v₀, hv₀, heV₀⟩ := tensor_sum_distributivity_right a.1.target b.1.source b'.1.source
    a.2.targetAction b.2.sourceAction b'.2.sourceAction
  obtain ⟨v₁, hv₁, heV₁⟩ := tensor_sum_distributivity_right a.1.source b.1.target b'.1.target
    a.2.sourceAction b.2.targetAction b'.2.targetAction
  obtain ⟨sU, hsU, heSU⟩ := bundle_sum_shuffle
    ((a.1.source.pullback p).tensor (b.1.source.pullback q))
    ((a.1.source.pullback p).tensor (b'.1.source.pullback q))
    ((a.1.target.pullback p).tensor (b.1.target.pullback q))
    ((a.1.target.pullback p).tensor (b'.1.target.pullback q))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b'.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b'.2.targetAction.pullback q (fun _ _ ↦ rfl)))
  obtain ⟨sV, hsV, heSV⟩ := bundle_sum_shuffle
    ((a.1.target.pullback p).tensor (b.1.source.pullback q))
    ((a.1.target.pullback p).tensor (b'.1.source.pullback q))
    ((a.1.source.pullback p).tensor (b.1.target.pullback q))
    ((a.1.source.pullback p).tensor (b'.1.target.pullback q))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.targetAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b'.2.sourceAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b.2.targetAction.pullback q (fun _ _ ↦ rfl)))
    ((a.2.sourceAction.pullback p (fun _ _ ↦ rfl)).tensor
      (b'.2.targetAction.pullback q (fun _ _ ↦ rfl)))
  let u := (u₀.sum u₁).trans sU
  let v := (v₀.sum v₁).trans sV
  have heU : u.IsEquivariant (a.externalProductSourceAction (b.sum b'))
      (((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).2.sourceAction) := by
    intro g z w
    exact (congrArg (sU.linearEquiv (g • z))
      (Prod.ext (heU₀ g z w.1) (heU₁ g z w.2))).trans
        (heSU g z ((u₀.sum u₁).linearEquiv z w))
  have heV : v.IsEquivariant (a.externalProductTargetAction (b.sum b'))
      (((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).2.targetAction) := by
    intro g z w
    exact (congrArg (sV.linearEquiv (g • z))
      (Prod.ext (heV₀ g z w.1) (heV₁ g z w.2))).trans
        (heSV g z ((v₀.sum v₁).linearEquiv z w))
  let K : Set (X × Y) := Set.prod c.val.2.2 d.val.2.2
  have hK : IsCompact K := c.property.2.2.2.1.prod d.property.2.2.2.1
  have hleft : (cutoffProductTriple a (b.sum b') c d).1.datum.control ⊆ K := Set.Subset.refl _
  have hright :
      ((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).1.datum.control ⊆ K :=
    Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)
  refine ⟨K, hK, (fun g z ↦ and_congr
    (c.property.2.2.2.2.2.2 g z.1) (d.property.2.2.2.2.2.2 g z.2)),
    hleft, hright, u, v, heU, heV, ?_⟩
  intro z w
  -- The shared Y cutoff splits both the forward and prescribed inverse boundaries.
  obtain ⟨hD, hD'⟩ := cutoffSymbol_sum b.1.source b.1.target b'.1.source b'.1.target
    b.1.datum b'.1.datum d.val.1
    (fun y hy ↦ d.property.2.2.1 y (d.property.2.1 hy)) z.val.2
  have hR (w :
      ((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).1.source.Fiber z) :
      ((((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).1.datum.enlarge
        K hK hright).boundary.linearEquiv z) w =
      (reciprocalTensorSymbol (a.1.datum.cutoffLinearMap c.val.1 z.val.1)
        (a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1)
        (b.1.datum.cutoffLinearMap d.val.1 z.val.2)
        (b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) w.1,
      reciprocalTensorSymbol (a.1.datum.cutoffLinearMap c.val.1 z.val.1)
        (a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1)
        (b'.1.datum.cutoffLinearMap d.val.1 z.val.2)
        (b'.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) w.2) := by
    let left := cutoffProductTriple a b c d₀
    let right := cutoffProductTriple a b' c d₁
    have hl := cutoffProductTriple_boundary a b c d₀ K hK (Set.Subset.refl _) z w.1
    have hr := cutoffProductTriple_boundary a b' c d₁ K hK (Set.Subset.refl _) z w.2
    exact (enlargedSum_boundary_apply left.1.source left.1.target right.1.source right.1.target
      left.1.datum right.1.datum K hK (Set.Subset.refl _) (Set.Subset.refl _) z w).trans
        (Prod.ext hl hr)
  -- Check the two tensor routes directly, retaining the original negative block.
  let U := ((TensorProduct.prodRight ℂ ℂ (a.1.source.Fiber z.val.1)
    (b.1.source.Fiber z.val.2) (b'.1.source.Fiber z.val.2)).prodCongr
      (TensorProduct.prodRight ℂ ℂ (a.1.target.Fiber z.val.1)
        (b.1.target.Fiber z.val.2) (b'.1.target.Fiber z.val.2))).trans
          (LinearEquiv.prodProdProdComm ℂ
            (a.1.source.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
            (a.1.source.Fiber z.val.1 ⊗[ℂ] b'.1.source.Fiber z.val.2)
            (a.1.target.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2)
            (a.1.target.Fiber z.val.1 ⊗[ℂ] b'.1.target.Fiber z.val.2))
  let V := ((TensorProduct.prodRight ℂ ℂ (a.1.target.Fiber z.val.1)
    (b.1.source.Fiber z.val.2) (b'.1.source.Fiber z.val.2)).prodCongr
      (TensorProduct.prodRight ℂ ℂ (a.1.source.Fiber z.val.1)
        (b.1.target.Fiber z.val.2) (b'.1.target.Fiber z.val.2))).trans
          (LinearEquiv.prodProdProdComm ℂ
            (a.1.target.Fiber z.val.1 ⊗[ℂ] b.1.source.Fiber z.val.2)
            (a.1.target.Fiber z.val.1 ⊗[ℂ] b'.1.source.Fiber z.val.2)
            (a.1.source.Fiber z.val.1 ⊗[ℂ] b.1.target.Fiber z.val.2)
            (a.1.source.Fiber z.val.1 ⊗[ℂ] b'.1.target.Fiber z.val.2))
  have hu (w : (cutoffProductTriple a (b.sum b') c d).1.source.Fiber z) :
      u.linearEquiv z w = U w :=
    (hsU z _).trans (shuffle_pair_congr (hu₀ z w.1) (hu₁ z w.2))
  have hv (w : (cutoffProductTriple a (b.sum b') c d).1.target.Fiber z) :
      v.linearEquiv z w = V w :=
    (hsV z _).trans (shuffle_pair_congr (hv₀ z w.1) (hv₁ z w.2))
  let f := a.1.datum.cutoffLinearMap c.val.1 z.val.1
  let f' := a.1.datum.inverse.cutoffLinearMap c.val.1 z.val.1
  let g := b.1.datum.cutoffLinearMap d.val.1 z.val.2
  let g' := b.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2
  let e := b'.1.datum.cutoffLinearMap d.val.1 z.val.2
  let e' := b'.1.datum.inverse.cutoffLinearMap d.val.1 z.val.2
  have hL := cutoffProductTriple_boundary a (b.sum b') c d K hK hleft z w
  have hsymbol :
      reciprocalTensorSymbol f f' ((b.sum b').1.datum.cutoffLinearMap d.val.1 z.val.2)
          ((b.sum b').1.datum.inverse.cutoffLinearMap d.val.1 z.val.2) =
        reciprocalTensorSymbol f f' (g.prodMap e) (g'.prodMap e') :=
    congrArg₂ (fun D D' ↦ reciprocalTensorSymbol f f' D D')
      (LinearMap.ext hD) (LinearMap.ext hD')
  let R := (reciprocalTensorSymbol f f' g g').prodMap (reciprocalTensorSymbol f f' e e')
  let normalized := reciprocalTensorSymbol f f' (g.prodMap e) (g'.prodMap e') w
  refine (congrArg (v.linearEquiv z) (hL.trans (LinearMap.congr_fun hsymbol w))).trans ?_
  refine (hv normalized).trans ?_
  have h := LinearMap.congr_fun (reciprocalTensorSymbol_sum_right f f' g g' e e') w
  change V normalized = R (U w) at h
  exact h.trans ((congrArg R (hu w).symm).trans (hR (u.linearEquiv z w)).symm)

include hG hX hY in
private theorem chosenCutoffProductClass_add_left (a a' : EquivariantSupportBundleTriple G X)
    (b : EquivariantSupportBundleTriple G Y) :
    chosenCutoffProductClass (a.sum a') b =
      chosenCutoffProductClass a b + chosenCutoffProductClass a' b := by
  classical
  let c := Classical.choice (nonempty_admissibleCutoff (a.sum a'))
  let d := Classical.choice (nonempty_admissibleCutoff b)
  let c₀ : AdmissibleCutoff a := ⟨c.val, c.property.1,
    Set.subset_union_left.trans c.property.2.1, c.property.2.2⟩
  let c₁ : AdmissibleCutoff a' := ⟨c.val, c.property.1,
    Set.subset_union_right.trans c.property.2.1, c.property.2.2⟩
  calc
    chosenCutoffProductClass (a.sum a') b = (cutoffProductTriple (a.sum a') b c d).kZeroClass :=
      chosenCutoffProductClass_eq (a.sum a') b c d
    _ = ((cutoffProductTriple a b c₀ d).sum (cutoffProductTriple a' b c₁ d)).kZeroClass :=
      equivariantSupportTripleKZero_generator_relations.1 _ _
        (cutoffProductTriple_sum_left a a' b c d)
    _ = (cutoffProductTriple a b c₀ d).kZeroClass + (cutoffProductTriple a' b c₁ d).kZeroClass :=
      equivariantSupportTripleKZero_generator_relations.2.1 _ _
    _ = chosenCutoffProductClass a b + chosenCutoffProductClass a' b :=
      congrArg₂ (· + ·) (chosenCutoffProductClass_eq a b c₀ d).symm
        (chosenCutoffProductClass_eq a' b c₁ d).symm

include hG hX hY in
private theorem chosenCutoffProductClass_add_right (b b' : EquivariantSupportBundleTriple G Y)
    (a : EquivariantSupportBundleTriple G X) :
    chosenCutoffProductClass a (b.sum b') =
      chosenCutoffProductClass a b + chosenCutoffProductClass a b' := by
  classical
  let c := Classical.choice (nonempty_admissibleCutoff a)
  let d := Classical.choice (nonempty_admissibleCutoff (b.sum b'))
  let d₀ : AdmissibleCutoff b := ⟨d.val, d.property.1,
    Set.subset_union_left.trans d.property.2.1, d.property.2.2⟩
  let d₁ : AdmissibleCutoff b' := ⟨d.val, d.property.1,
    Set.subset_union_right.trans d.property.2.1, d.property.2.2⟩
  calc
    chosenCutoffProductClass a (b.sum b') = (cutoffProductTriple a (b.sum b') c d).kZeroClass :=
      chosenCutoffProductClass_eq a (b.sum b') c d
    _ = ((cutoffProductTriple a b c d₀).sum (cutoffProductTriple a b' c d₁)).kZeroClass :=
      equivariantSupportTripleKZero_generator_relations.1 _ _
        (cutoffProductTriple_sum_right a b b' c d)
    _ = (cutoffProductTriple a b c d₀).kZeroClass + (cutoffProductTriple a b' c d₁).kZeroClass :=
      equivariantSupportTripleKZero_generator_relations.2.1 _ _
    _ = chosenCutoffProductClass a b + chosenCutoffProductClass a b' :=
      congrArg₂ (· + ·) (chosenCutoffProductClass_eq a b c d₀).symm
        (chosenCutoffProductClass_eq a b' c d₁).symm

omit hG hX hY [T2Space X] [T2Space Y] in
private theorem equivariantSupportProduct_hom_ext
    (f g : EquivariantSupportTripleKZero G Y →+ EquivariantSupportTripleKZero G (X × Y))
    (h : ∀ b : EquivariantSupportBundleTriple G Y, f b.kZeroClass = g b.kZeroClass) :
    f = g := by
  classical
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  exact h

include hG hX hY in
-- The proof retains the original tensor topologies through the two presentation descents.
/-- The actual invariant-cutoff tensor triples descend uniquely through both original groups. -/
theorem existsUnique_equivariantSupportKZeroExternalProduct :
    ∃! μ : EquivariantSupportTripleKZero G X →+
        EquivariantSupportTripleKZero G Y →+ EquivariantSupportTripleKZero G (X × Y),
      ∀ (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
        (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.1.datum.control ⊆ U)
        (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L)
        (hρone : ∀ x ∉ L, ρ x = 1)
        (τ : C(Y, I)) (V : Set Y) (hV : IsOpen V) (hb : b.1.datum.control ⊆ V)
        (hτzero : ∀ y ∈ V, τ y = 0) (M : Set Y) (hM : IsCompact M)
        (hτone : ∀ y ∉ M, τ y = 1)
        (hρinv : ∀ (g : G) (x : X), ρ (g • x) = ρ x)
        (hLinv : ∀ (g : G) (x : X), g • x ∈ L ↔ x ∈ L)
        (hτinv : ∀ (g : G) (y : Y), τ (g • y) = τ y)
        (hMinv : ∀ (g : G) (y : Y), g • y ∈ M ↔ y ∈ M),
        μ a.kZeroClass b.kZeroClass =
          (supportedEquivariantExternalProductTriple a b
            ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
            hρinv hLinv hτinv hMinv).kZeroClass := by
  /- Stage 1: use exists_invariant_time_cutoff on each original compact control.
  This supplies actual admissible data and the product triple. Given two choices,
  interpolate each cutoff by its real convex combination. Use the intersection
  of its two zero neighborhoods and the union of its two compact controls.
  The cutoffs remain invariant and equal one outside those unions. The positive
  sum of squares gives both continuous inverse blocks throughout the interval,
  outside the one fixed product of those unions. The existing equivariant
  boundary-homotopy theorem identifies the output classes.
  Stage 2: for a given equivariant isomorphism at infinity, enlarge the input
  control to its common invariant compact set and choose a common cutoff zero
  near it. Both forward and inverse boundary squares tensor to an actual global
  square of the even and odd bundles. Direct sums distribute via the canonical
  equivariant tensor and sum maps. This preserves addition separately in each
  input. For any equivariant identity bundle, take the constant cutoff one and
  empty zero neighborhood/control in that factor. The displayed block is then
  invertible everywhere, hence its triple is isomorphic to an identity triple.
  Arbitrary equivariant stabilizing bundles are allowed, not only representations.
  Stage 3: apply the original equivariant support-group universal property in
  each input. The resulting biadditive operation has the equation for every
  admissible cutoff by Stage 1. Generator spanning gives uniqueness. No
  equivariant compactification comparison, global metric or Bott theorem is used. -/
  classical
  let f (a : EquivariantSupportBundleTriple G X) :
      EquivariantSupportTripleKZero G Y →+ EquivariantSupportTripleKZero G (X × Y) :=
    (equivariantSupportTripleKZero_universal_property (chosenCutoffProductClass a)
      (fun b b' h ↦ chosenCutoffProductClass_congr_right b b' h a)
      (fun b b' ↦ chosenCutoffProductClass_add_right b b' a)
      (fun F ρF ↦ chosenCutoffProductClass_identity_right F ρF a)).choose
  have hf (a : EquivariantSupportBundleTriple G X)
      (b : EquivariantSupportBundleTriple G Y) : f a b.kZeroClass = chosenCutoffProductClass a b :=
    (equivariantSupportTripleKZero_universal_property (chosenCutoffProductClass a)
      (fun b b' h ↦ chosenCutoffProductClass_congr_right b b' h a)
      (fun b b' ↦ chosenCutoffProductClass_add_right b b' a)
      (fun F ρF ↦ chosenCutoffProductClass_identity_right F ρF a)).choose_spec.1 b
  have fIso (a a' : EquivariantSupportBundleTriple G X) (h : a.IsIsomorphic a') :
      f a = f a' := by
    apply equivariantSupportProduct_hom_ext
    intro b
    exact (hf a b).trans ((chosenCutoffProductClass_congr_left a a' h b).trans (hf a' b).symm)
  have fAdd (a a' : EquivariantSupportBundleTriple G X) : f (a.sum a') = f a + f a' := by
    apply equivariantSupportProduct_hom_ext
    intro b
    exact (hf (a.sum a') b).trans
      ((chosenCutoffProductClass_add_left a a' b).trans (congrArg₂ (· + ·) (hf a b) (hf a' b)).symm)
  have fZero (E : FiniteBundle X) (ρE : EquivariantStructure G E.Fiber) :
      f (EquivariantSupportBundleTriple.identity E ρE) = 0 := by
    apply equivariantSupportProduct_hom_ext
    intro b
    exact (hf _ b).trans (chosenCutoffProductClass_identity_left E ρE b)
  -- Then descend the first presentation with additive homomorphisms as values.
  obtain ⟨μ, hμ, hμunique⟩ :=
    equivariantSupportTripleKZero_universal_property f fIso fAdd fZero
  refine ⟨μ, ?_, ?_⟩
  · intro a b ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
      hρinv hLinv hτinv hMinv
    rw [hμ]
    exact (hf a b).trans (chosenCutoffProductClass_eq a b
      ⟨(ρ, U, L), hU, ha, hρzero, hL, hρone, hρinv, hLinv⟩
      ⟨(τ, V, M), hV, hb, hτzero, hM, hτone, hτinv, hMinv⟩)
  · intro ν hν
    apply hμunique
    intro a
    apply equivariantSupportProduct_hom_ext
    intro b
    let c := Classical.choice (nonempty_admissibleCutoff a)
    let d := Classical.choice (nonempty_admissibleCutoff b)
    have hνvalue : ν a.kZeroClass b.kZeroClass = chosenCutoffProductClass a b := by
      exact hν a b
        c.val.1 c.val.2.1 c.property.1 c.property.2.1 c.property.2.2.1
        c.val.2.2 c.property.2.2.2.1 c.property.2.2.2.2.1
        d.val.1 d.val.2.1 d.property.1 d.property.2.1 d.property.2.2.1
        d.val.2.2 d.property.2.2.2.1 d.property.2.2.2.2.1
        c.property.2.2.2.2.2.1 c.property.2.2.2.2.2.2
        d.property.2.2.2.2.2.1 d.property.2.2.2.2.2.2
    exact hνvalue.trans (hf a b).symm

/-- The specified external product on the existing equivariant support groups. -/
def equivariantSupportKZeroExternalProduct :
    EquivariantSupportTripleKZero G X →+
      EquivariantSupportTripleKZero G Y →+ EquivariantSupportTripleKZero G (X × Y) :=
  Classical.choose (existsUnique_equivariantSupportKZeroExternalProduct
    (G := G) (X := X) (Y := Y)).exists

/-- Every original pair of triples evaluates to its actual invariant-cutoff tensor boundary. -/
theorem equivariantSupportKZeroExternalProduct_class
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.1.datum.control ⊆ U)
    (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L)
    (hρone : ∀ x ∉ L, ρ x = 1)
    (τ : C(Y, I)) (V : Set Y) (hV : IsOpen V) (hb : b.1.datum.control ⊆ V)
    (hτzero : ∀ y ∈ V, τ y = 0) (M : Set Y) (hM : IsCompact M)
    (hτone : ∀ y ∉ M, τ y = 1)
    (hρinv : ∀ (g : G) (x : X), ρ (g • x) = ρ x)
    (hLinv : ∀ (g : G) (x : X), g • x ∈ L ↔ x ∈ L)
    (hτinv : ∀ (g : G) (y : Y), τ (g • y) = τ y)
    (hMinv : ∀ (g : G) (y : Y), g • y ∈ M ↔ y ∈ M) :
    equivariantSupportKZeroExternalProduct a.kZeroClass b.kZeroClass =
      (supportedEquivariantExternalProductTriple a b
        ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
        hρinv hLinv hτinv hMinv).kZeroClass := by
  /- Extract the generator equation from the same unique biadditive witness
  used to define the operation. Its universal quantifiers retain these exact
  two cutoffs, enlarged controls, actions and boundary, without a second choice. -/
  exact (Classical.choose_spec (existsUnique_equivariantSupportKZeroExternalProduct
    (G := G) (X := X) (Y := Y)).exists) a b
    ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv

/-- Ordinary forgetting recovers the previously specified compact-support external product. -/
theorem equivariantSupportKZeroExternalProduct_forget
    (a : EquivariantSupportTripleKZero G X) (b : EquivariantSupportTripleKZero G Y) :
    supportTripleKZeroToCompactSupport
      (equivariantSupportTripleKZeroForget (equivariantSupportKZeroExternalProduct a b)) =
        compactSupportKZeroExternalProduct
          (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget a))
          (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget b)) := by
  /- Stage 1: choose invariant cutoffs for actual input triples. Forgetting their
  product retains exactly the ordinary supportedExternalProductTriple, including
  its even/odd order and L times M control. Apply the ordinary representative
  comparison to the existing compactification product; metrics needed in that
  comparison are only on compact windows, not on either original whole space.
  Stage 2: the original forgetful and support-comparison homomorphisms have the
  stated generator equations. Actual triple representatives reduce arbitrary
  support classes to those equations. Nothing asserts injectivity or
  surjectivity of forgetting. -/
  -- The original equivariant presentation supplies actual representatives for both classes.
  obtain ⟨a, rfl⟩ := equivariantSupportBundleTriple_kZeroClass_surjective a
  obtain ⟨b, rfl⟩ := equivariantSupportBundleTriple_kZeroClass_surjective b
  obtain ⟨U, hU, ha, _, L, hL, _, hLinv, ρ, hρinv, hρzero, hρone⟩ :=
    exists_invariant_time_cutoff (G := G) a.1.datum.control a.1.datum.isCompact_control
  obtain ⟨V, hV, hb, _, M, hM, _, hMinv, τ, hτinv, hτzero, hτone⟩ :=
    exists_invariant_time_cutoff (G := G) b.1.datum.control b.1.datum.isCompact_control
  rw [equivariantSupportKZeroExternalProduct_class a b
    ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv]
  simp only [equivariantSupportTripleKZeroForget_apply,
    supportTripleKZeroToCompactSupport_apply]
  -- Forgetting keeps the literal ordinary reciprocal block and its specified compact control.
  exact supportedExternalProductTriple_compactSupportClass a.1 b.1
    ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone

end AtiyahSinger.ComplexBundle
