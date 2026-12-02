/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportTripleHomotopy

/-!
# Global cutoff maps of a compact-support triple

Public module ID: M2192.

SG Appendix C.1 forms the graded tensor product after extending the boundary
maps over the compact control. For the noncompact Thom construction of C.13
and Karoubi IV.1.10, the input bundles need not carry global Hermitian metrics.
We instead multiply the original boundary isomorphism and its inverse by the
same interval-valued cutoff, zero on an open neighborhood of the control.
Both maps extend by zero, and their two composites are the cutoff squared
times the identity. Where the cutoff equals one they retain the original
boundary map and its actual inverse.

This reciprocal cutoff realization is a project supplement to the standard
graded tensor product construction. It replaces an auxiliary adjoint by the
given inverse, without assuming a global metric on an arbitrary bundle over
a locally compact Hausdorff space. It is intended for tensoring with the
specified exterior symbol whose square is minus the fiber norm squared.

The cutoff is supplied explicitly. Its existing existence theorem is
`exists_time_cutoff`; local compactness is needed there, not for the formulas
or their continuity once the cutoff is given. The formulas below retain
the original boundary and its inverse on the exterior.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]

open scoped Classical in
/-- Multiply the given boundary map by the cutoff and set it to zero on the control. -/
def CompactSupportTriple.cutoffLinearMap (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (x : X) : E x →ₗ[ℂ] F x :=
  if hx : x ∈ a.control then 0 else
    (((ρ x : ℝ) : ℂ)) • (a.boundary.linearEquiv ⟨x, hx⟩).toLinearMap

/-- The cutoff map vanishes on the compact control. -/
theorem CompactSupportTriple.cutoffLinearMap_apply_of_mem (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (x : X) (hx : x ∈ a.control) (v : E x) :
    a.cutoffLinearMap ρ x v = 0 := by
  classical
  exact congrArg (fun f : E x →ₗ[ℂ] F x ↦ f v) (dite_eq_left hx)

/-- Off the control, the cutoff scales the specified boundary map. -/
theorem CompactSupportTriple.cutoffLinearMap_apply_of_not_mem (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (x : X) (hx : x ∉ a.control) (v : E x) :
    a.cutoffLinearMap ρ x v =
      ((ρ x : ℝ) : ℂ) • a.boundary.linearEquiv ⟨x, hx⟩ v := by
  classical
  exact congrArg (fun f : E x →ₗ[ℂ] F x ↦ f v) (dite_eq_right hx)

variable [T2Space X] [IsFiniteRank E] [IsFiniteRank F]

/-- Vanishing near the compact control makes the prescribed extension continuous. -/
theorem CompactSupportTriple.continuous_cutoffLinearMap (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (hcontrol : a.control ⊆ U)
    (hρ : ∀ x ∈ U, ρ x = 0) :
    Continuous (fun z : TotalSpace Unit E ↦
      (⟨z.proj, a.cutoffLinearMap ρ z.proj z.snd⟩ : TotalSpace Unit F)) := by
  /- Stage 1: the compact control is closed because X is Hausdorff. Its open
  complement and U cover X, hence their projection preimages cover the source
  total space. On U the specified formula is zero in every fiber, including
  points of U outside the control. The continuous zero section of F, composed
  with the projection of E, proves continuity on this part.
  Stage 2: on the control complement, the formula is the original continuous
  boundary map multiplied by the continuous scalar rho. Local finite linear
  charts make this scalar action jointly continuous on the same total topology.
  The two local formulas agree on the overlap because rho is zero there.
  Stage 3: glue over this actual open cover. No extension of a bundle across a
  compactification, global Hermitian metric, or paracompactness is used. -/
  classical
  -- Scalar multiplication is continuous in the original finite bundle charts.
  have hsmul : Continuous (fun p : ℂ × TotalSpace Unit F ↦
      (⟨p.2.proj, p.1 • p.2.snd⟩ : TotalSpace Unit F)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨r, e, he, hlinear⟩ := IsFiniteRank.exists_linear_trivialization (E := F) p.2.proj
    apply e.continuousAt_of_comp_left
      (f := fun q : ℂ × TotalSpace Unit F ↦ ⟨q.2.proj, q.1 • q.2.snd⟩)
      ((continuous_proj (E := F)).comp continuous_snd).continuousAt he
    have hcoord := ((e.toOpenPartialHomeomorph.continuousAt
      (e.mem_source.mpr he)).comp continuousAt_snd).snd
    apply (((continuous_proj (E := F)).comp continuous_snd).continuousAt.prodMk
      (continuousAt_fst.smul hcoord)).congr_of_eventuallyEq
    filter_upwards [(e.open_baseSet.preimage
      ((continuous_proj (E := F)).comp continuous_snd)).mem_nhds he] with q hq
    exact Prod.ext (e.proj_toFun _ (e.mem_source.mpr hq))
      ((hlinear q.2.proj hq).map_smul q.1 q.2.snd)
  -- On the exterior, use the original boundary through its native restriction topology.
  let R : Set (TotalSpace Unit E) := {z | z.proj ∉ a.control}
  let base (z : R) : (a.controlᶜ : Set X) := ⟨z.val.proj, z.property⟩
  have hbase : Continuous base :=
    ((continuous_proj (E := E)).comp continuous_subtype_val).subtype_mk _
  let restricted (z : R) : TotalSpace Unit (Restrict E a.controlᶜ) :=
    ⟨base z, z.val.snd⟩
  have hrestricted : Continuous restricted := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E
      (Subtype.val : (a.controlᶜ : Set X) → X)).continuous_iff]
    exact hbase.prodMk continuous_subtype_val
  have hout := (Pullback.continuous_lift Unit F
    (Subtype.val : (a.controlᶜ : Set X) → X)).comp
      (a.boundary.continuous_total.comp hrestricted)
  have hscalar : Continuous (fun z : R ↦ ((ρ z.val.proj : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (ρ.continuous.comp ((continuous_proj (E := E)).comp continuous_subtype_val)))
  have hexterior : ContinuousOn (fun z : TotalSpace Unit E ↦
      (⟨z.proj, a.cutoffLinearMap ρ z.proj z.snd⟩ : TotalSpace Unit F)) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hsmul.comp (hscalar.prodMk hout)).congr
    intro z
    change (⟨z.val.proj, ((ρ z.val.proj : ℝ) : ℂ) •
      a.boundary.linearEquiv (base z) z.val.snd⟩ : TotalSpace Unit F) =
        ⟨z.val.proj, a.cutoffLinearMap ρ z.val.proj z.val.snd⟩
    exact congrArg (TotalSpace.mk z.val.proj)
      (a.cutoffLinearMap_apply_of_not_mem ρ z.val.proj z.property z.val.snd).symm
  -- Near the control the formula is identically the original zero section.
  have hzero (x : X) (hx : x ∈ U) (v : E x) : a.cutoffLinearMap ρ x v = 0 := by
    by_cases hxc : x ∈ a.control
    · exact a.cutoffLinearMap_apply_of_mem ρ x hxc v
    · refine (a.cutoffLinearMap_apply_of_not_mem ρ x hxc v).trans ?_
      rw [hρ x hx]
      change (0 : ℂ) • _ = _
      exact zero_smul ℂ _
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.proj ∈ U
  · apply ((continuous_zero_section F).comp (continuous_proj (E := E))).continuousAt
      |>.congr_of_eventuallyEq
    filter_upwards [(hU.preimage (continuous_proj (E := E))).mem_nhds hz] with w hw
    exact congrArg (TotalSpace.mk w.proj) (hzero w.proj hw w.snd)
  · have hzc : z.proj ∉ a.control := fun h ↦ hz (hcontrol h)
    exact hexterior.continuousAt
      ((a.isCompact_control.isClosed.isOpen_compl.preimage
        (continuous_proj (E := E))).mem_nhds hzc)

/-- The global bundle map has exactly the zero-extended cutoff fiber formula. -/
def CompactSupportTriple.cutoffHom (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (hcontrol : a.control ⊆ U)
    (hρ : ∀ x ∈ U, ρ x = 0) : Hom E F where
  linearMap := a.cutoffLinearMap ρ
  continuous_total := a.continuous_cutoffLinearMap ρ U hU hcontrol hρ

/-- Using the same cutoff on the inverse gives the same nonnegative scalar in both orders. -/
theorem CompactSupportTriple.cutoffHom_inverse_comp (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (hcontrol : a.control ⊆ U)
    (hρ : ∀ x ∈ U, ρ x = 0) (x : X) :
    ((a.inverse.cutoffHom ρ U hU hcontrol hρ).linearMap x).comp
        ((a.cutoffHom ρ U hU hcontrol hρ).linearMap x) =
      (((ρ x : ℝ) : ℂ) ^ 2) • (LinearMap.id : E x →ₗ[ℂ] E x) ∧
    ((a.cutoffHom ρ U hU hcontrol hρ).linearMap x).comp
        ((a.inverse.cutoffHom ρ U hU hcontrol hρ).linearMap x) =
      (((ρ x : ℝ) : ℂ) ^ 2) • (LinearMap.id : F x →ₗ[ℂ] F x) := by
  /- Stage 1: inside the control, containment in U makes rho zero. Both cutoff
  maps are the zero map, so both composites and both scalar identities vanish.
  This does not require the two fiber ranks to agree on the control.
  Stage 2: outside the control, the two maps are rho times the original boundary
  equivalence and rho times its actual inverse. Complex linearity extracts the
  two scalar factors; the two inverse laws give identity in the respective
  source and target fibers. The same rho produces rho squared in both orders. -/
  classical
  by_cases hx : x ∈ a.control
  · -- The same cutoff vanishes on the control even when the two ranks differ there.
    have hzero : ρ x = 0 := hρ x (hcontrol hx)
    constructor <;> ext v <;>
      simp [CompactSupportTriple.cutoffHom, CompactSupportTriple.cutoffLinearMap,
        CompactSupportTriple.inverse, hx, hzero]
  · -- Both compositions use the original boundary inverse and the same scalar twice.
    constructor
    · apply LinearMap.ext
      intro v
      change a.inverse.cutoffLinearMap ρ x (a.cutoffLinearMap ρ x v) = _
      erw [a.inverse.cutoffLinearMap_apply_of_not_mem ρ x hx,
        a.cutoffLinearMap_apply_of_not_mem ρ x hx]
      change ((ρ x : ℝ) : ℂ) • (a.boundary.linearEquiv ⟨x, hx⟩).symm
        (((ρ x : ℝ) : ℂ) • a.boundary.linearEquiv ⟨x, hx⟩ v) =
          (((ρ x : ℝ) : ℂ) ^ 2) • v
      erw [map_smul, (a.boundary.linearEquiv ⟨x, hx⟩).symm_apply_apply v, smul_smul, pow_two]
      rfl
    · apply LinearMap.ext
      intro v
      change a.cutoffLinearMap ρ x (a.inverse.cutoffLinearMap ρ x v) = _
      erw [a.cutoffLinearMap_apply_of_not_mem ρ x hx,
        a.inverse.cutoffLinearMap_apply_of_not_mem ρ x hx]
      change ((ρ x : ℝ) : ℂ) • a.boundary.linearEquiv ⟨x, hx⟩
        (((ρ x : ℝ) : ℂ) • (a.boundary.linearEquiv ⟨x, hx⟩).symm v) =
          (((ρ x : ℝ) : ℂ) ^ 2) • v
      erw [map_smul, (a.boundary.linearEquiv ⟨x, hx⟩).apply_symm_apply v, smul_smul, pow_two]
      rfl

/-- Where the cutoff equals one, both global maps are the prescribed boundary maps. -/
theorem CompactSupportTriple.cutoffHom_boundary (a : CompactSupportTriple E F)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (hcontrol : a.control ⊆ U)
    (hρ : ∀ x ∈ U, ρ x = 0) (x : (a.controlᶜ : Set X)) (hx : ρ x = 1) :
    (a.cutoffHom ρ U hU hcontrol hρ).linearMap x =
        (a.boundary.linearEquiv x).toLinearMap ∧
      (a.inverse.cutoffHom ρ U hU hcontrol hρ).linearMap x =
        (a.boundary.linearEquiv x).symm.toLinearMap := by
  /- The exterior point selects the nonzero-control branch in each definition.
  The same interval equality rho(x)=1 makes both scalar factors one. The
  inverse triple has the original control and inverse boundary equivalence,
  so the second equality retains that specified inverse, without a new choice. -/
  classical
  have hxc : (x : X) ∉ a.control := x.property
  constructor
  · apply LinearMap.ext
    intro v
    exact (a.cutoffLinearMap_apply_of_not_mem ρ x hxc v).trans (by
      rw [hx]
      change (1 : ℂ) • _ = _
      exact one_smul ℂ _)
  · apply LinearMap.ext
    intro v
    exact (a.inverse.cutoffLinearMap_apply_of_not_mem ρ x hxc v).trans (by
      rw [hx]
      change (1 : ℂ) • _ = _
      exact one_smul ℂ _)

/-- A fiberwise linear combination with continuous coefficients is a bundle homomorphism. -/
def Hom.linearCombination {Y : Type*} [TopologicalSpace Y]
    {S T : Y → Type*}
    [∀ x, AddCommGroup (S x)] [∀ x, Module ℂ (S x)] [TopologicalSpace (TotalSpace Unit S)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module ℂ (T x)] [TopologicalSpace (TotalSpace Unit T)]
    [IsFiniteRank S] [IsFiniteRank T] (f₀ f₁ : Hom S T) (r s : C(Y, ℂ)) : Hom S T :=
  { linearMap z := r z • f₀.linearMap z + s z • f₁.linearMap z
    continuous_total := by
      let p' : C(TotalSpace Unit S, Y) :=
        ⟨π Unit S, continuous_proj⟩
      let := isFiniteRank_pullback (E := T) p'
      have hf₀ : Continuous (fun z : TotalSpace Unit S ↦
          (⟨z, f₀.linearMap z.proj z.snd⟩ : TotalSpace Unit (p' *ᵖ T))) := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit T p').continuous_iff]
        exact continuous_id.prodMk f₀.continuous_total
      have hf₁ : Continuous (fun z : TotalSpace Unit S ↦
          (⟨z, f₁.linearMap z.proj z.snd⟩ : TotalSpace Unit (p' *ᵖ T))) := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit T p').continuous_iff]
        exact continuous_id.prodMk f₁.continuous_total
      exact (Pullback.continuous_lift Unit T p').comp
        (continuous_add_section (p' *ᵖ T) _ _
          (continuous_smul_section _ (r.comp p') _ hf₀)
          (continuous_smul_section _ (s.comp p') _ hf₁)) }

/-- A pointwise bijective convex interpolation is an isomorphism homotopy. -/
theorem IsoHomotopy.nonempty_of_convexCombination {Y : Type*} [TopologicalSpace Y]
    {A B : Y → Type*}
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)] [TopologicalSpace (TotalSpace Unit B)]
    [IsFiniteRank A] [IsFiniteRank B] (e₀ e₁ : Iso A B)
    (h : ∀ (t : I) (y : Y), Function.Bijective
      (((1 - (t : ℝ) : ℝ) : ℂ) • (e₀.linearEquiv y).toLinearMap +
        ((t : ℝ) : ℂ) • (e₁.linearEquiv y).toLinearMap)) :
    Nonempty (IsoHomotopy e₀ e₁) := by
  let q : C(I × Y, Y) := ContinuousMap.snd
  let r : C(I × Y, ℂ) := ⟨fun z ↦ ((1 - (z.1 : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
      continuous_fst))⟩
  let s : C(I × Y, ℂ) := ⟨fun z ↦ ((z.1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)⟩
  let : IsFiniteRank (q *ᵖ A) := isFiniteRank_pullback q
  let : IsFiniteRank (q *ᵖ B) := isFiniteRank_pullback q
  let f := Hom.linearCombination (e₀.toHom.pullback q) (e₁.toHom.pullback q) r s
  refine ⟨{ iso := f.toIso (fun z ↦ h z.1 z.2), map_zero := ?_, map_one := ?_ }⟩
  · intro y w
    change r (0, y) • e₀.linearEquiv y w + s (0, y) • e₁.linearEquiv y w = _
    simp only [r, s, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, Complex.ofReal_one,
      Complex.ofReal_zero, one_smul, zero_smul, add_zero]
  · intro y w
    change r (1, y) • e₀.linearEquiv y w + s (1, y) • e₁.linearEquiv y w = _
    simp only [r, s, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, Complex.ofReal_zero,
      Complex.ofReal_one, zero_smul, one_smul, zero_add]

section BundleOperations

attribute [local instance] sumTopology isFiniteRank_sum

/-- Convex combinations of cutoff values give the same combinations of boundary maps. -/
theorem cutoffLinearMap_blend {Z : Type*} [TopologicalSpace Z]
    (E F : FiniteBundle Z) (c : CompactSupportTriple E.Fiber F.Fiber)
    (ρ₀ ρ₁ ρ : C(Z, I)) (t : I) (z : Z)
    (hρ : (ρ z : ℝ) = (1 - (t : ℝ)) * (ρ₀ z : ℝ) + (t : ℝ) * (ρ₁ z : ℝ)) :
    c.cutoffLinearMap ρ z = ((1 - (t : ℝ) : ℝ) : ℂ) • c.cutoffLinearMap ρ₀ z +
      ((t : ℝ) : ℂ) • c.cutoffLinearMap ρ₁ z := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  by_cases hz : z ∈ c.control
  · rw [c.cutoffLinearMap_apply_of_mem ρ z hz, c.cutoffLinearMap_apply_of_mem ρ₀ z hz,
      c.cutoffLinearMap_apply_of_mem ρ₁ z hz, smul_zero, smul_zero, add_zero]
  · rw [c.cutoffLinearMap_apply_of_not_mem ρ z hz, c.cutoffLinearMap_apply_of_not_mem ρ₀ z hz,
      c.cutoffLinearMap_apply_of_not_mem ρ₁ z hz, hρ]
    push_cast
    rw [add_smul, mul_smul, mul_smul]
    rfl

/-- A cutoff that vanishes at the base point gives the zero fiber map there. -/
theorem cutoffLinearMap_eq_zero_of_zero {Z : Type*} [TopologicalSpace Z]
    (E F : FiniteBundle Z) (c : CompactSupportTriple E.Fiber F.Fiber)
    (ρ : C(Z, I)) (z : Z) (hz : ρ z = 0) :
    c.cutoffLinearMap ρ z = 0 := by
  apply LinearMap.ext
  intro v
  by_cases hc : z ∈ c.control
  · exact c.cutoffLinearMap_apply_of_mem ρ z hc v
  · rw [c.cutoffLinearMap_apply_of_not_mem ρ z hc v, hz]
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
    rfl

/-- A boundary square gives squares for both cutoff maps and their prescribed inverses. -/
theorem cutoffSquare {Z : Type*} [TopologicalSpace Z]
    (a a' : SupportBundleTriple Z)
    (K : Set Z) (hK : IsCompact K) (ha : a.datum.control ⊆ K) (ha' : a'.datum.control ⊆ K)
    (u : Iso a.source.Fiber a'.source.Fiber) (v : Iso a.target.Fiber a'.target.Fiber)
    (h : ∀ (x : (Kᶜ : Set Z)) (r : a.source.Fiber x),
      v.linearEquiv x ((a.datum.enlarge K hK ha).boundary.linearEquiv x r) =
        (a'.datum.enlarge K hK ha').boundary.linearEquiv x (u.linearEquiv x r))
    (ρ : C(Z, I)) (hzero : ∀ x ∈ K, ρ x = 0) :
    (∀ x r, v.linearEquiv x (a.datum.cutoffLinearMap ρ x r) =
      a'.datum.cutoffLinearMap ρ x (u.linearEquiv x r)) ∧
    ∀ x r, u.linearEquiv x (a.datum.inverse.cutoffLinearMap ρ x r) =
      a'.datum.inverse.cutoffLinearMap ρ x (v.linearEquiv x r) := by
  have hs (x : (Kᶜ : Set Z)) (r : a.source.Fiber x) :
      v.linearEquiv x (a.datum.boundary.linearEquiv ⟨x, fun hz ↦ x.property (ha hz)⟩ r) =
        a'.datum.boundary.linearEquiv ⟨x, fun hz ↦ x.property (ha' hz)⟩ (u.linearEquiv x r) :=
    (congrArg (v.linearEquiv x) (a.datum.enlarge_apply K hK ha x r)).symm.trans
      ((h x r).trans (a'.datum.enlarge_apply K hK ha' x (u.linearEquiv x r)))
  constructor <;> intro x r
  · by_cases hx : x ∈ K
    · rw [cutoffLinearMap_eq_zero_of_zero a.source a.target a.datum ρ x (hzero x hx),
        cutoffLinearMap_eq_zero_of_zero a'.source a'.target a'.datum ρ x (hzero x hx),
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · have hxa : x ∉ a.datum.control := fun hz ↦ hx (ha hz)
      have hxa' : x ∉ a'.datum.control := fun hz ↦ hx (ha' hz)
      rw [a.datum.cutoffLinearMap_apply_of_not_mem ρ x hxa,
        a'.datum.cutoffLinearMap_apply_of_not_mem ρ x hxa']
      exact ((v.linearEquiv x).map_smul ((ρ x : ℝ) : ℂ) _).trans
        (congrArg (((ρ x : ℝ) : ℂ) • ·) (hs ⟨x, hx⟩ r))
  · by_cases hx : x ∈ K
    · rw [cutoffLinearMap_eq_zero_of_zero a.target a.source a.datum.inverse ρ x (hzero x hx),
        cutoffLinearMap_eq_zero_of_zero a'.target a'.source a'.datum.inverse ρ x (hzero x hx),
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · have hxa : x ∉ a.datum.control := fun hz ↦ hx (ha hz)
      have hxa' : x ∉ a'.datum.control := fun hz ↦ hx (ha' hz)
      let j := a.datum.boundary.linearEquiv ⟨x, hxa⟩
      let k := a'.datum.boundary.linearEquiv ⟨x, hxa'⟩
      have hforward : k (u.linearEquiv x (j.symm r)) = v.linearEquiv x r :=
        (hs ⟨x, hx⟩ (j.symm r)).symm.trans
          (congrArg (v.linearEquiv x) (j.apply_symm_apply r))
      have hinv : u.linearEquiv x (j.symm r) = k.symm (v.linearEquiv x r) :=
        (k.symm_apply_eq.mpr hforward.symm).symm
      rw [a.datum.inverse.cutoffLinearMap_apply_of_not_mem ρ x hxa,
        a'.datum.inverse.cutoffLinearMap_apply_of_not_mem ρ x hxa']
      exact ((u.linearEquiv x).map_smul ((ρ x : ℝ) : ℂ) _).trans
        (congrArg (((ρ x : ℝ) : ℂ) • ·) hinv)

/-- A common cutoff commutes with the sum boundary and its inverse. -/
theorem cutoffSymbol_sum {Z : Type*} [TopologicalSpace Z]
    (E F E' F' : FiniteBundle Z)
    (a : CompactSupportTriple E.Fiber F.Fiber) (a' : CompactSupportTriple E'.Fiber F'.Fiber)
    (ρ : C(Z, I)) (hzero : ∀ x ∈ a.control ∪ a'.control, ρ x = 0) (x : Z) :
    (∀ w, (a.sum a').cutoffLinearMap ρ x w =
      (a.cutoffLinearMap ρ x w.1, a'.cutoffLinearMap ρ x w.2)) ∧
    (∀ w, (a.sum a').inverse.cutoffLinearMap ρ x w =
      (a.inverse.cutoffLinearMap ρ x w.1, a'.inverse.cutoffLinearMap ρ x w.2)) := by
  have zeroMap (J K : FiniteBundle Z) (b : CompactSupportTriple J.Fiber K.Fiber)
      (hz : ρ x = 0) : b.cutoffLinearMap ρ x = 0 :=
    cutoffLinearMap_eq_zero_of_zero J K b ρ x hz
  by_cases hx : x ∈ a.control ∪ a'.control
  · have hz := hzero x hx
    constructor
    · intro w
      erw [zeroMap (E.sum E') (F.sum F') (a.sum a') hz,
        zeroMap E F a hz, zeroMap E' F' a' hz]
      rfl
    · intro w
      erw [zeroMap (F.sum F') (E.sum E') (a.sum a').inverse hz,
        zeroMap F E a.inverse hz, zeroMap F' E' a'.inverse hz]
      rfl
  · have ha : x ∉ a.control := fun h ↦ hx (Or.inl h)
    have ha' : x ∉ a'.control := fun h ↦ hx (Or.inr h)
    have hscontrol : x ∉ (a.sum a').control := hx
    constructor
    · intro w
      erw [(a.sum a').cutoffLinearMap_apply_of_not_mem ρ x hscontrol,
        a.cutoffLinearMap_apply_of_not_mem ρ x ha, a'.cutoffLinearMap_apply_of_not_mem ρ x ha',
        CompactSupportTriple.sum_boundary_apply a a' ⟨x, hx⟩ w]
      rfl
    · intro w
      erw [(a.sum a').inverse.cutoffLinearMap_apply_of_not_mem ρ x hscontrol,
        a.inverse.cutoffLinearMap_apply_of_not_mem ρ x ha,
        a'.inverse.cutoffLinearMap_apply_of_not_mem ρ x ha',
        CompactSupportTriple.sum_boundary_symm_apply a a' ⟨x, hx⟩ w]
      rfl

end BundleOperations

end AtiyahSinger.ComplexBundle
