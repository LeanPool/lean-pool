/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/Orientability.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.FaceVectorBasic
public import LeanPool.SteffenPolyhedron.PaperLib.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Simplicial Orientability, Fundamental Cycles, and the Six-Vertex Real Projective Plane

Integral orientability of finite combinatorial weak and strong $d$-pseudomanifolds via fundamental
chains in `TauCeti.OrderedSimplicialChain`, top-dimensional simplicial homology classes of closed
pseudomanifolds, explicit fundamental cycles of the standard $d$-spheres
`standardSuccSimplexBoundary d`, and the six-vertex hemi-icosahedral real projective plane
$\mathbb{RP}^2_6$ (`rp2Six`), proved to be a closed strong $2$-pseudomanifold with
$(f_0, f_1, f_2) = (6, 15, 10)$ and $\chi = 1$ that is non-orientable over $\mathbb{Z}$.

## Main declarations

- `AbstractSimplicialComplex.outBoundary`, `AbstractSimplicialComplex.IsFundamentalChain`,
  `AbstractSimplicialComplex.IsOrientablePseudomanifold`: outgoing ordered simplicial boundary maps,
  integral fundamental $d$-chains, and orientable weak $d$-pseudomanifolds.
- `AbstractSimplicialComplex.cycleHomologyClass`,
  `AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero`,
  `AbstractSimplicialComplex.IsFundamentalChain.cycleHomologyClass_ne_zero`: degree-$d$ simplicial
  homology classes of $d$-cycles, cycle characterization of fundamental chains on closed weak
  $d$-pseudomanifolds, and non-vanishing of the fundamental homology class.
- `AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet`,
  `AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain`,
  `AbstractSimplicialComplex.isOrientablePseudomanifold_standardSuccSimplexBoundary`: explicit
  alternating fundamental $d$-cycle and orientability of `standardSuccSimplexBoundary d`.
- `AbstractSimplicialComplex.rp2SixTriangles`, `AbstractSimplicialComplex.rp2Six`,
  `AbstractSimplicialComplex.faceCount_rp2Six_zero`,
  `AbstractSimplicialComplex.faceCount_rp2Six_one`,
  `AbstractSimplicialComplex.faceCount_rp2Six_two`,
  `AbstractSimplicialComplex.eulerChar_rp2Six`,
  `AbstractSimplicialComplex.isPseudomanifold_rp2Six`,
  `AbstractSimplicialComplex.isClosedWeakPseudomanifold_rp2Six`,
  `AbstractSimplicialComplex.not_exists_isFundamentalChain_rp2Six`,
  `AbstractSimplicialComplex.not_isOrientablePseudomanifold_rp2Six`: the six-vertex real projective
  plane $\mathbb{RP}^2_6$, its face vector and Euler characteristic, its closed strong
  $2$-pseudomanifold structure, and its non-orientability over $\mathbb{Z}$.
-/

public section

open CategoryTheory

namespace AbstractSimplicialComplex

section PureCells

variable {ι : Type*}

/-- A pure $d$-dimensional abstract simplicial complex has no $(d + 1)$-cells. -/
theorem isEmpty_realizationCell_succ_of_isPure {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsPure d) : IsEmpty (RealizationCell K (d + 1)) :=
  ⟨fun τ ↦ by have := hK.card_le τ.1.2; have := τ.2; omega⟩

end PureCells

section Orientability

universe u v
variable {ι : Type u} [LinearOrder ι]

/-- The outgoing ordered simplicial boundary map in degree $d$: equal to $0$ at $d = 0$ and
`TauCeti.OrderedSimplicialChain.boundary R n` at $d = n + 1$. -/
noncomputable def outBoundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    ∀ d : ℕ, TauCeti.OrderedSimplicialChain K R d →ₗ[R]
      TauCeti.OrderedSimplicialChain K R (d - 1)
  | 0 => 0
  | n + 1 => TauCeti.OrderedSimplicialChain.boundary R n

/-- Definitional equation for `AbstractSimplicialComplex.outBoundary`. -/
theorem outBoundary_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ) :
    K.outBoundary R d =
      match d with
      | 0 => 0
      | n + 1 => TauCeti.OrderedSimplicialChain.boundary R n := by
  cases d <;> rfl

/-- In degree `0`, `K.outBoundary R 0` is the zero linear map. -/
@[simp, grind =]
theorem outBoundary_zero (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    K.outBoundary R 0 = 0 := by rfl

/-- In degree `n + 1`, `K.outBoundary R (n + 1)` coincides with
`TauCeti.OrderedSimplicialChain.boundary R n`. -/
@[simp, grind =]
theorem outBoundary_succ (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.outBoundary R (n + 1) = TauCeti.OrderedSimplicialChain.boundary R n := by rfl

/-- The outgoing boundary of an incoming boundary vanishes in every degree $d$. -/
theorem outBoundary_comp_boundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (d : ℕ) :
    K.outBoundary R d ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R d = 0 := by
  cases d with
  | zero => exact LinearMap.zero_comp _
  | succ n => exact TauCeti.OrderedSimplicialChain.boundary_boundary R n

/-- An integral ordered $d$-chain $c \in C_d(K; \mathbb{Z})$ is a fundamental chain of $K$ if its
coefficient on every $d$-cell lies in $\{1, -1\}$ and its outgoing boundary vanishes on every
$(d - 1)$-cell whose underlying face is an interior $d$-ridge of $K$. -/
def IsFundamentalChain (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d) : Prop :=
  (∀ σ : RealizationCell K d, c σ = 1 ∨ c σ = -1) ∧
    ∀ ρ : RealizationCell K (d - 1),
      K.IsInteriorRidge d ρ.1.1 → K.outBoundary ℤ d c ρ = 0

/-- Definitional characterization of `AbstractSimplicialComplex.IsFundamentalChain`. -/
theorem isFundamentalChain_def (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d) :
    K.IsFundamentalChain d c ↔
      (∀ σ : RealizationCell K d, c σ = 1 ∨ c σ = -1) ∧
        ∀ ρ : RealizationCell K (d - 1),
          K.IsInteriorRidge d ρ.1.1 → K.outBoundary ℤ d c ρ = 0 := by rfl

/-- Characterization of `K.IsFundamentalChain d c`: every $d$-cell has coefficient $\pm 1$ and the
outgoing boundary vanishes on every interior $d$-ridge. -/
@[simp, grind =]
theorem isFundamentalChain_iff {K : AbstractSimplicialComplex ι} {d : ℕ}
    {c : TauCeti.OrderedSimplicialChain K ℤ d} :
    K.IsFundamentalChain d c ↔
      (∀ σ : RealizationCell K d, c σ = 1 ∨ c σ = -1) ∧
        ∀ ρ : RealizationCell K (d - 1),
          K.IsInteriorRidge d ρ.1.1 → K.outBoundary ℤ d c ρ = 0 := by rfl

/-- An abstract simplicial complex $K$ is an orientable $d$-pseudomanifold if it is a weak
$d$-pseudomanifold with finitely many faces that admits an integral fundamental $d$-chain. -/
def IsOrientablePseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsWeakPseudomanifold d ∧ K.faces.Finite ∧
    ∃ c : TauCeti.OrderedSimplicialChain K ℤ d, K.IsFundamentalChain d c

/-- Definitional characterization of `AbstractSimplicialComplex.IsOrientablePseudomanifold`. -/
theorem isOrientablePseudomanifold_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsOrientablePseudomanifold d ↔
      K.IsWeakPseudomanifold d ∧ K.faces.Finite ∧
        ∃ c : TauCeti.OrderedSimplicialChain K ℤ d, K.IsFundamentalChain d c := by rfl

/-- Characterization of `K.IsOrientablePseudomanifold d`: `K` is a finite weak $d$-pseudomanifold
admitting an integral fundamental $d$-chain. -/
@[simp, grind =]
theorem isOrientablePseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsOrientablePseudomanifold d ↔
      K.IsWeakPseudomanifold d ∧ K.faces.Finite ∧
        ∃ c : TauCeti.OrderedSimplicialChain K ℤ d, K.IsFundamentalChain d c := by rfl

/-- On a closed weak $d$-pseudomanifold ($1 \le d$), an integral $d$-chain is a fundamental chain
if and only if all of its $d$-cell coefficients lie in $\{1, -1\}$ and its outgoing boundary
vanishes identically. -/
theorem isFundamentalChain_iff_outBoundary_eq_zero {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsClosedWeakPseudomanifold d)
    {c : TauCeti.OrderedSimplicialChain K ℤ d} :
    K.IsFundamentalChain d c ↔
      (∀ σ : RealizationCell K d, c σ = 1 ∨ c σ = -1) ∧ K.outBoundary ℤ d c = 0 := by
  rw [isFundamentalChain_def]
  obtain ⟨hweak, hclosed⟩ := isClosedWeakPseudomanifold_iff.mp hK
  rw [isWeakPseudomanifold_iff] at hweak
  rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hclosed
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h _ _ ↦ by rw [h]; rfl⟩
  ext ρ
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge d ρ.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨ρ.1.2, by have := ρ.2; omega⟩
  have hnb := PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hclosed ρ.1.1
  exact h ρ (isInteriorRidge_iff.mpr
    ((hweak.isInteriorRidge_iff_not_isBoundaryRidge).mpr ⟨hridge, hnb⟩))

/-- On a closed weak $d$-pseudomanifold ($1 \le d$), an integral $d$-chain with $\pm 1$
coefficients is a fundamental chain if and only if it is a $d$-cycle (`K.outBoundary ℤ d c = 0`). -/
theorem isFundamentalChain_iff_outBoundary_eq_zero_of_coeff {K : AbstractSimplicialComplex ι}
    {d : ℕ} (hd : 1 ≤ d) (hK : K.IsClosedWeakPseudomanifold d)
    {c : TauCeti.OrderedSimplicialChain K ℤ d}
    (hc : ∀ σ : RealizationCell K d, c σ = 1 ∨ c σ = -1) :
    K.IsFundamentalChain d c ↔ K.outBoundary ℤ d c = 0 := by
  rw [isFundamentalChain_iff_outBoundary_eq_zero hd hK]; exact ⟨And.right, fun h ↦ ⟨hc, h⟩⟩

/-- Every fundamental $d$-chain on a complex with at least one $d$-cell is nonzero. -/
theorem IsFundamentalChain.ne_zero {K : AbstractSimplicialComplex ι} {d : ℕ}
    {c : TauCeti.OrderedSimplicialChain K ℤ d} [Nonempty (RealizationCell K d)]
    (hc : K.IsFundamentalChain d c) : c ≠ 0 := by
  obtain ⟨σ⟩ := ‹Nonempty (RealizationCell K d)›; intro h0
  rcases (isFundamentalChain_def K d c |>.mp hc).1 σ with h1 | hm1 <;>
    [rw [h0, Finsupp.zero_apply] at h1; rw [h0, Finsupp.zero_apply] at hm1] <;> omega

/-- Vanishing of `outBoundary` transports to the outgoing differential of the degree-$d$ short
complex of `TauCeti.orderedSimplicialChainComplex`. -/
theorem sc_g_apply_eq_zero {K : AbstractSimplicialComplex ι} {R : Type v} [Ring R]
    {d : ℕ} {c : TauCeti.OrderedSimplicialChain K R d} (hc : K.outBoundary R d c = 0) :
    ((TauCeti.orderedSimplicialChainComplex K R).sc d).g
      (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm c) = 0 := by
  let C := TauCeti.orderedSimplicialChainComplex K R
  change (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm ≫
    C.d d ((ComplexShape.down ℕ).next d)) c = 0
  by_cases hrel : (ComplexShape.down ℕ).Rel d ((ComplexShape.down ℕ).next d)
  · generalize hj : (ComplexShape.down ℕ).next d = j at hrel ⊢
    have hdj : j + 1 = d := hrel; subst hdj
    have hc' : TauCeti.OrderedSimplicialChain.boundary R j c = 0 := by
      rwa [outBoundary_succ] at hc
    rw [TauCeti.orderedSimplicialChainComplex_d]; simp [hc']
  · rw [C.shape _ _ hrel]; simp

/-- The simplicial homology class in `(TauCeti.orderedSimplicialChainComplex K R).homology d`
represented by an ordered simplicial $d$-cycle $c$ (`K.outBoundary R d c = 0`). -/
noncomputable def cycleHomologyClass (K : AbstractSimplicialComplex ι) {R : Type v} [Ring R]
    (d : ℕ) (c : TauCeti.OrderedSimplicialChain K R d) (hc : K.outBoundary R d c = 0) :
    (TauCeti.orderedSimplicialChainComplex K R).homology d :=
  let C := TauCeti.orderedSimplicialChainComplex K R
  let x : (C.sc d).X₂ := eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm c
  C.homologyπ d ((C.sc d).moduleCatCyclesIso.inv ⟨x, sc_g_apply_eq_zero hc⟩)

/-- Definitional equation for `AbstractSimplicialComplex.cycleHomologyClass`. -/
theorem cycleHomologyClass_def (K : AbstractSimplicialComplex ι) {R : Type v} [Ring R]
    (d : ℕ) (c : TauCeti.OrderedSimplicialChain K R d) (hc : K.outBoundary R d c = 0) :
    K.cycleHomologyClass d c hc =
      (TauCeti.orderedSimplicialChainComplex K R).homologyπ d
        (((TauCeti.orderedSimplicialChainComplex K R).sc d).moduleCatCyclesIso.inv
          ⟨eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm c,
            sc_g_apply_eq_zero hc⟩) := by rfl

/-- The homology class of a $d$-cycle $c$ vanishes in degree-$d$ simplicial homology if and only if
$c$ is the boundary of some $(d + 1)$-chain. -/
theorem cycleHomologyClass_eq_zero_iff {K : AbstractSimplicialComplex ι} {R : Type v} [Ring R]
    {d : ℕ} {c : TauCeti.OrderedSimplicialChain K R d} (hc : K.outBoundary R d c = 0) :
    K.cycleHomologyClass d c hc = 0 ↔
      ∃ y : TauCeti.OrderedSimplicialChain K R (d + 1),
        TauCeti.OrderedSimplicialChain.boundary R d y = c := by
  let C := TauCeti.orderedSimplicialChainComplex K R
  let S := C.sc d
  let x : S.X₂ := eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm c
  let z : LinearMap.ker S.g.hom := ⟨x, sc_g_apply_eq_zero hc⟩
  have hι : Function.Injective S.homologyι :=
    (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  have hpi : S.homologyι (K.cycleHomologyClass d c hc) = S.pOpcycles x := by
    rw [cycleHomologyClass_def]
    change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ S.homologyι) z = S.pOpcycles x
    rw [ShortComplex.homology_π_ι, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]; rfl
  have h0 : K.cycleHomologyClass d c hc = 0 ↔ S.pOpcycles x = 0 :=
    ⟨fun h ↦ by
      have h' : S.homologyι (K.cycleHomologyClass d c hc) = S.homologyι 0 :=
        congrArg (fun u : S.homology ↦ S.homologyι u) h
      rwa [hpi, map_zero] at h',
     fun h ↦ hι (hpi.trans (h.trans (map_zero _).symm))⟩
  rw [h0, S.moduleCat_pOpcycles_eq_zero_iff]
  have hprev : (ComplexShape.down ℕ).prev d = d + 1 := (ComplexShape.down ℕ).prev_eq' rfl
  have hf_comp : C.d ((ComplexShape.down ℕ).prev d) d ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d) =
      (C.XIsoOfEq hprev).hom ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (d + 1)) ≫
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R d) := by
    have hf : C.d ((ComplexShape.down ℕ).prev d) d = (C.XIsoOfEq hprev).hom ≫ C.d (d + 1) d := by
      generalize hk : (ComplexShape.down ℕ).prev d = k at hprev ⊢; subst hprev; simp
    rw [hf, TauCeti.orderedSimplicialChainComplex_d]; simp
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (d + 1))
      ((C.XIsoOfEq hprev).hom w), ?_⟩
    have hw' := congrArg
      (fun u : C.X d ↦ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d) u) hw
    have hx' : eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d) x = c := by
      change (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d)) c = c; simp
    have hw'' : (C.d ((ComplexShape.down ℕ).prev d) d ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d)) w = c := hw'.trans hx'
    rw [hf_comp] at hw''; exact hw''
  · rintro ⟨y, rfl⟩
    let e₁ : ModuleCat.of R (TauCeti.OrderedSimplicialChain K R (d + 1)) ≅
        C.X ((ComplexShape.down ℕ).prev d) :=
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R (d + 1))).symm ≪≫
        (C.XIsoOfEq hprev).symm
    refine ⟨e₁.hom y, ?_⟩
    apply (ModuleCat.mono_iff_injective
      (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d))).mp inferInstance
    change (e₁.hom ≫ C.d ((ComplexShape.down ℕ).prev d) d ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d)) y =
      (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d).symm ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d)) _
    have hlhs : e₁.hom ≫ C.d ((ComplexShape.down ℕ).prev d) d ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R d) =
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R d) := by
      rw [hf_comp]; simp [e₁]
    rw [hlhs]; simp

/-- On any pure $d$-dimensional abstract simplicial complex, a $d$-cycle represents the zero
homology class if and only if it is the zero chain, since $C_{d + 1}(K; R) = 0$. -/
theorem cycleHomologyClass_eq_zero_iff_of_isPure {K : AbstractSimplicialComplex ι} {R : Type v}
    [Ring R] {d : ℕ} (hK : K.toPreAbstractSimplicialComplex.IsPure d)
    {c : TauCeti.OrderedSimplicialChain K R d} (hc : K.outBoundary R d c = 0) :
    K.cycleHomologyClass d c hc = 0 ↔ c = 0 := by
  have _ : IsEmpty (RealizationCell K (d + 1)) := isEmpty_realizationCell_succ_of_isPure hK
  rw [cycleHomologyClass_eq_zero_iff hc]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ by rw [Subsingleton.elim y 0, map_zero],
    fun h0 ↦ ⟨0, by rw [map_zero, h0]⟩⟩

/-- On a closed weak $d$-pseudomanifold ($1 \le d$) with at least one $d$-cell, every fundamental
$d$-chain $c$ is a cycle whose homology class in
`(TauCeti.orderedSimplicialChainComplex K ℤ).homology d` is nonzero. -/
theorem IsFundamentalChain.cycleHomologyClass_ne_zero {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K.IsClosedWeakPseudomanifold d) [Nonempty (RealizationCell K d)]
    {c : TauCeti.OrderedSimplicialChain K ℤ d} (hc : K.IsFundamentalChain d c) :
    K.cycleHomologyClass d c
      ((isFundamentalChain_iff_outBoundary_eq_zero hd hK).mp hc).2 ≠ 0 := by
  have hpure : K.toPreAbstractSimplicialComplex.IsPure d :=
    ((isWeakPseudomanifold_iff.mp (isClosedWeakPseudomanifold_iff.mp hK).1)).isPure
  exact fun hzero ↦ hc.ne_zero ((cycleHomologyClass_eq_zero_iff_of_isPure hpure _).mp hzero)

end Orientability

section StandardSphere

private theorem vertexEmbedding_eq_of_mem_of_strictMono {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (c : RealizationCell K n)
    (g : Fin (n + 1) → ι) (hmem : ∀ i, g i ∈ c.1.1) (hmono : StrictMono g) :
    ⇑c.vertexEmbedding = g := by
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image g := by
    rw [c.image_vertexEmbedding]
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
      (by rw [c.2, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin])).symm
  have hfg : ∀ i, ∃ j, c.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem c.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin (n + 1) → Fin (n + 1) := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = c.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle; exact not_lt_of_ge hgle (c.strictMono_vertexEmbedding hij)
  have hid : eFun = id := hem.eq_id
  funext i; rw [← he i, hid, id]

private def standardSphereCellEquivTop {d k : ℕ} (hk : k ≤ d) :
    RealizationCell (standardSuccSimplexBoundary d) k ≃
      RealizationCell (⊤ : AbstractSimplicialComplex (Fin (d + 2))) k where
  toFun σ := ⟨⟨σ.1.1, Finset.card_pos.mp (by rw [σ.2]; omega)⟩, σ.2⟩
  invFun τ := ⟨⟨τ.1.1, mem_standardSuccSimplexBoundary_iff.mpr
    ⟨Finset.card_pos.mp (by rw [τ.2]; omega), Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by
        have hcard := congrArg Finset.card h
        simp only [τ.2, Finset.card_univ, Fintype.card_fin] at hcard; omega⟩⟩⟩, τ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def standardSphereTopCell (d : ℕ) :
    RealizationCell (⊤ : AbstractSimplicialComplex (Fin (d + 2))) (d + 1) :=
  ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩

/-- The explicit $j$-th $d$-cell $\mathrm{univ} \setminus \{j\}$ of
`standardSuccSimplexBoundary d`. -/
def standardSuccSimplexBoundaryFacet (d : ℕ) (j : Fin (d + 2)) :
    RealizationCell (standardSuccSimplexBoundary d) d :=
  ⟨⟨Finset.univ.erase j, mem_standardSuccSimplexBoundary_iff.mpr
    ⟨Finset.card_pos.mp (by simp [Finset.card_erase_of_mem]),
      Finset.erase_ssubset (Finset.mem_univ j)⟩⟩,
    by simp [Finset.card_erase_of_mem]⟩

/-- Definitional equation for `standardSuccSimplexBoundaryFacet`. -/
theorem standardSuccSimplexBoundaryFacet_def (d : ℕ) (j : Fin (d + 2)) :
    standardSuccSimplexBoundaryFacet d j =
      ⟨⟨Finset.univ.erase j, mem_standardSuccSimplexBoundary_iff.mpr
        ⟨Finset.card_pos.mp (by simp [Finset.card_erase_of_mem]),
          Finset.erase_ssubset (Finset.mem_univ j)⟩⟩,
        by simp [Finset.card_erase_of_mem]⟩ := by rfl

/-- The underlying vertex finset of `standardSuccSimplexBoundaryFacet d j` is
`Finset.univ.erase j`. -/
@[simp, grind =]
theorem standardSuccSimplexBoundaryFacet_val (d : ℕ) (j : Fin (d + 2)) :
    (standardSuccSimplexBoundaryFacet d j).1.1 = Finset.univ.erase j := by rfl

private theorem standardSphereCellEquivTop_facet (d : ℕ) (j : Fin (d + 2)) :
    standardSphereCellEquivTop (le_refl d) (standardSuccSimplexBoundaryFacet d j) =
      (standardSphereTopCell d).face j := by
  apply RealizationCell.ext
  have hemb : ⇑(standardSphereTopCell d).vertexEmbedding = id :=
    vertexEmbedding_eq_of_mem_of_strictMono (standardSphereTopCell d) id
      (fun i ↦ Finset.mem_univ i) strictMono_id
  change (standardSuccSimplexBoundaryFacet d j).1.1 = ((standardSphereTopCell d).face j).1.1
  rw [standardSuccSimplexBoundaryFacet_val, RealizationCell.face_val, hemb]; rfl

/-- The explicit fundamental $d$-cycle $\sum_{j = 0}^{d + 1} (-1)^j [\partial_j \Delta^{d + 1}]$
on `standardSuccSimplexBoundary d`, given by the alternating sum of the $d$-facets
`standardSuccSimplexBoundaryFacet d j`. -/
noncomputable def standardSuccSimplexBoundaryFundamentalChain (d : ℕ) :
    TauCeti.OrderedSimplicialChain (standardSuccSimplexBoundary d) ℤ d :=
  ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (standardSuccSimplexBoundaryFacet d j) 1

/-- Definitional equation for `standardSuccSimplexBoundaryFundamentalChain`. -/
theorem standardSuccSimplexBoundaryFundamentalChain_def (d : ℕ) :
    standardSuccSimplexBoundaryFundamentalChain d =
      ∑ j : Fin (d + 2),
        (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (standardSuccSimplexBoundaryFacet d j) 1 := by rfl

private theorem standardSphereCellEquivTop_face {d m : ℕ} (hm : m + 1 ≤ d)
    (σ : RealizationCell (standardSuccSimplexBoundary d) (m + 1)) (i : Fin (m + 2)) :
    (standardSphereCellEquivTop hm σ).face i =
      standardSphereCellEquivTop (Nat.le_of_succ_le hm) (σ.face i) := by
  apply RealizationCell.ext
  have hemb : ⇑(standardSphereCellEquivTop hm σ).vertexEmbedding = ⇑σ.vertexEmbedding :=
    vertexEmbedding_eq_of_mem_of_strictMono _ _ (fun j ↦ σ.vertexEmbedding_mem j)
      σ.strictMono_vertexEmbedding
  change ((standardSphereCellEquivTop hm σ).face i).1.1 = (σ.face i).1.1
  rw [RealizationCell.face_val, RealizationCell.face_val, hemb]; rfl

/-- The explicit alternating facet sum `standardSuccSimplexBoundaryFundamentalChain d` is an
integral fundamental $d$-chain of `standardSuccSimplexBoundary d`, with vanishing outgoing
boundary. -/
theorem isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain (d : ℕ) :
    (standardSuccSimplexBoundary d).IsFundamentalChain d
      (standardSuccSimplexBoundaryFundamentalChain d) ∧
      (standardSuccSimplexBoundary d).outBoundary ℤ d
        (standardSuccSimplexBoundaryFundamentalChain d) = 0 := by
  have hcoeff : ∀ σ : RealizationCell (standardSuccSimplexBoundary d) d,
      standardSuccSimplexBoundaryFundamentalChain d σ = 1 ∨
        standardSuccSimplexBoundaryFundamentalChain d σ = -1 := fun σ ↦ by
    obtain ⟨j, hj⟩ := ((standardSphereTopCell d).exists_face_eq_iff_subset _).mpr
      (Finset.subset_univ (standardSphereCellEquivTop (le_refl d) σ).1.1)
    have hfacet : standardSuccSimplexBoundaryFacet d j = σ :=
      (standardSphereCellEquivTop (le_refl d)).injective
        ((standardSphereCellEquivTop_facet d j).trans hj)
    subst hfacet
    have hinj : Function.Injective (standardSuccSimplexBoundaryFacet d) := fun i₁ i₂ hi ↦
      (standardSphereTopCell d).face_injective
        ((standardSphereCellEquivTop_facet d i₁).symm.trans
          ((congrArg (standardSphereCellEquivTop (le_refl d)) hi).trans
            (standardSphereCellEquivTop_facet d i₂)))
    have heval : standardSuccSimplexBoundaryFundamentalChain d
        (standardSuccSimplexBoundaryFacet d j) = (-1 : ℤ) ^ (j : ℕ) := by
      rw [standardSuccSimplexBoundaryFundamentalChain_def, Finsupp.finsetSum_apply,
        Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hinj.ne hij]
      · simp
    rw [heval]; exact neg_one_pow_eq_or ℤ (j : ℕ)
  have hbdry : (standardSuccSimplexBoundary d).outBoundary ℤ d
      (standardSuccSimplexBoundaryFundamentalChain d) = 0 := by
    cases d with
    | zero => exact LinearMap.zero_apply _
    | succ m =>
      rw [outBoundary_succ, standardSuccSimplexBoundaryFundamentalChain_def, map_sum]
      ext ρ; rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
      have htop_zero :
          (TauCeti.OrderedSimplicialChain.boundary ℤ m
            (TauCeti.OrderedSimplicialChain.boundary ℤ (m + 1)
              (Finsupp.single (standardSphereTopCell (m + 1)) 1)))
            (standardSphereCellEquivTop (Nat.le_succ m) ρ) = 0 := by
        have hbb := LinearMap.congr_fun
          (TauCeti.OrderedSimplicialChain.boundary_boundary
            (K := (⊤ : AbstractSimplicialComplex (Fin (m + 3)))) ℤ m)
          (Finsupp.single (standardSphereTopCell (m + 1)) 1)
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
        rw [hbb, Finsupp.zero_apply]
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum,
        Finsupp.finsetSum_apply] at htop_zero
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans htop_zero
      rw [map_zsmul, map_zsmul, Finsupp.smul_apply, Finsupp.smul_apply,
        TauCeti.OrderedSimplicialChain.boundary_single,
        TauCeti.OrderedSimplicialChain.boundary_single,
        Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      refine congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hface_eq :
          ((standardSuccSimplexBoundaryFacet (m + 1) j).face i = ρ) ↔
            (((standardSphereTopCell (m + 1)).face j).face i =
              standardSphereCellEquivTop (Nat.le_succ m) ρ) := by
        rw [← (standardSphereCellEquivTop (Nat.le_succ m)).apply_eq_iff_eq,
          ← standardSphereCellEquivTop_face (le_refl (m + 1)),
          standardSphereCellEquivTop_facet]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, hface_eq]
  exact ⟨isFundamentalChain_def _ _ _ |>.mpr
    ⟨hcoeff, fun ρ _ ↦ by rw [hbdry, Finsupp.zero_apply]⟩, hbdry⟩

/-- For every $d \in \mathbb{N}$ (and in particular every $d \ge 1$), the standard $d$-sphere
`standardSuccSimplexBoundary d` on `Fin (d + 2)` is a closed orientable $d$-pseudomanifold. -/
theorem isOrientablePseudomanifold_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).IsOrientablePseudomanifold d :=
  isOrientablePseudomanifold_def _ _ |>.mpr
    ⟨(isPseudomanifold_standardSuccSimplexBoundary d).isWeakPseudomanifold, Set.toFinite _,
      standardSuccSimplexBoundaryFundamentalChain d,
      (isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain d).1⟩

end StandardSphere

section RealProjectivePlane

/-- The ten generating $2$-simplices of the minimal six-vertex hemi-icosahedral triangulation of
the real projective plane on `Fin 6`. -/
def rp2SixTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
    {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}}

/-- Definitional equation for `AbstractSimplicialComplex.rp2SixTriangles`. -/
theorem rp2SixTriangles_def :
    rp2SixTriangles = {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
      {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} := by rfl

/-- The six-vertex real projective plane $\mathbb{RP}^2_6$, as an abstract simplicial complex on
`Fin 6` generated by the ten triangles in `rp2SixTriangles`. -/
def rp2Six : AbstractSimplicialComplex (Fin 6) where
  faces := {σ | σ.Nonempty ∧ ∃ t ∈ rp2SixTriangles, σ ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hσ, t, ht, hσt⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, t, ht, hτσ.trans hσt⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ v : Fin 6, ∃ t ∈ rp2SixTriangles, v ∈ t) v⟩

/-- Definitional equation for the face set of `AbstractSimplicialComplex.rp2Six`. -/
theorem rp2Six_def :
    rp2Six.faces = {σ : Finset (Fin 6) | σ.Nonempty ∧ ∃ t ∈ rp2SixTriangles, σ ⊆ t} := by rfl

/-- Membership characterization for `AbstractSimplicialComplex.rp2Six`: a finite set `σ` is a face
iff it is nonempty and contained in one of the ten triangles of `rp2SixTriangles`. -/
@[simp, grind =]
theorem mem_rp2Six_iff {σ : Finset (Fin 6)} :
    σ ∈ rp2Six ↔ σ.Nonempty ∧ ∃ t ∈ rp2SixTriangles, σ ⊆ t := by rfl

/-- $\mathbb{RP}^2_6$ has finitely many faces. -/
theorem finite_faces_rp2Six : rp2Six.faces.Finite := Set.toFinite _

private lemma card_of_mem_rp2SixTriangles {t : Finset (Fin 6)} (ht : t ∈ rp2SixTriangles) :
    t.card = 3 := by
  rw [rp2SixTriangles_def] at ht; revert t; decide

private lemma mem_rp2Six_of_mem_rp2SixTriangles {t : Finset (Fin 6)} (ht : t ∈ rp2SixTriangles) :
    t ∈ rp2Six :=
  mem_rp2Six_iff.mpr
    ⟨Finset.card_pos.mp (by rw [card_of_mem_rp2SixTriangles ht]; omega), t, ht, Finset.Subset.rfl⟩

private lemma mem_rp2Six_and_card_three_iff {σ : Finset (Fin 6)} :
    (σ ∈ rp2Six ∧ σ.card = 3) ↔ σ ∈ rp2SixTriangles :=
  ⟨fun ⟨hσ, hcard⟩ ↦ by
    obtain ⟨_, t, ht, hσt⟩ := mem_rp2Six_iff.mp hσ
    exact Finset.eq_of_subset_of_card_le hσt
      (by rw [hcard, card_of_mem_rp2SixTriangles ht]) ▸ ht,
   fun h ↦ ⟨mem_rp2Six_of_mem_rp2SixTriangles h, card_of_mem_rp2SixTriangles h⟩⟩

private lemma faceCount_rp2Six_eq_card (k : ℕ) :
    rp2Six.faceCount k =
      (Finset.univ.filter fun σ : Finset (Fin 6) ↦
        (∃ t ∈ rp2SixTriangles, σ ⊆ t) ∧ σ.card = k + 1).card := by
  rw [faceCount_eq_card_filter finite_faces_rp2Six]
  congr 1; ext σ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_univ, true_and]
  change (σ ∈ rp2Six ∧ σ.card = k + 1) ↔ (∃ t ∈ rp2SixTriangles, σ ⊆ t) ∧ σ.card = k + 1
  rw [mem_rp2Six_iff]
  exact ⟨fun ⟨⟨_, ht⟩, hc⟩ ↦ ⟨ht, hc⟩,
    fun ⟨ht, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), ht⟩, hc⟩⟩

/-- $\mathbb{RP}^2_6$ has $f_0 = 6$ vertices ($0$-simplices). -/
@[simp]
theorem faceCount_rp2Six_zero : rp2Six.faceCount 0 = 6 := by
  rw [faceCount_rp2Six_eq_card, rp2SixTriangles_def]; decide

/-- $\mathbb{RP}^2_6$ has $f_1 = 15$ edges ($1$-simplices), i.e., its $1$-skeleton is $K_6$. -/
@[simp]
theorem faceCount_rp2Six_one : rp2Six.faceCount 1 = 15 := by
  rw [faceCount_rp2Six_eq_card, rp2SixTriangles_def]; decide

/-- $\mathbb{RP}^2_6$ has $f_2 = 10$ triangles ($2$-simplices). -/
@[simp]
theorem faceCount_rp2Six_two : rp2Six.faceCount 2 = 10 := by
  rw [faceCount_rp2Six_eq_card, rp2SixTriangles_def]; decide

/-- The combinatorial Euler characteristic $\chi(\mathbb{RP}^2_6) = f_0 - f_1 + f_2$ equals
$6 - 15 + 10 = 1$. -/
@[simp]
theorem eulerChar_rp2Six : rp2Six.eulerChar = 1 := by
  have hd : ∀ σ ∈ rp2Six, σ.card ≤ 3 := fun σ hσ ↦ by
    obtain ⟨_, t, ht, hσt⟩ := mem_rp2Six_iff.mp hσ
    exact (Finset.card_le_card hσt).trans (card_of_mem_rp2SixTriangles ht).le
  rw [eulerChar_eq_sum_faceCount finite_faces_rp2Six hd, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, faceCount_rp2Six_zero, faceCount_rp2Six_one,
    faceCount_rp2Six_two]
  norm_num

private lemma incidentFacets_rp2Six_encard {ρ : Finset (Fin 6)}
    (hρ : rp2Six.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (rp2Six.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := by
  have hρcard : ρ.card = 2 := (PreAbstractSimplicialComplex.isRidge_iff.mp hρ).2
  have hset : rp2Six.toPreAbstractSimplicialComplex.incidentFacets 2 ρ =
      ↑(rp2SixTriangles.filter fun t ↦ ρ ⊆ t) := by
    ext σ; simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      mem_toPreAbstractSimplicialComplex, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨hσ, hρσ, hcard⟩ ↦ ⟨mem_rp2Six_and_card_three_iff.mp ⟨hσ, hcard⟩, hρσ⟩,
      fun ⟨ht, hρσ⟩ ↦ ⟨mem_rp2Six_of_mem_rp2SixTriangles ht, hρσ, card_of_mem_rp2SixTriangles ht⟩⟩
  have hcard : ∀ e : Finset (Fin 6), e.card = 2 →
      (rp2SixTriangles.filter fun t ↦ e ⊆ t).card = 2 := by
    rw [rp2SixTriangles_def]; decide
  rw [hset, ← (Finset.finite_toSet _).cast_ncard_eq, Set.ncard_coe_finset, hcard ρ hρcard]; rfl

private lemma reflTransGen_of_two_step {α : Type*} {r : α → α → Prop}
    (hr : ∀ ⦃x y⦄, r x y → r y x) {x₀ : α}
    (h : ∀ y, y = x₀ ∨ r x₀ y ∨ ∃ z, r x₀ z ∧ r z y) (a b : α) :
    Relation.ReflTransGen r a b := by
  have hfrom : ∀ y, Relation.ReflTransGen r x₀ y := fun y ↦ by
    rcases h y with rfl | h1 | ⟨z, h1, h2⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h1
    · exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)
  have hsymm : ∀ {u v}, Relation.ReflTransGen r u v → Relation.ReflTransGen r v u := by
    intro u v huv; induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hr hstep)).trans ih
  exact (hsymm (hfrom a)).trans (hfrom b)

/-- $\mathbb{RP}^2_6$ is a (strong) $2$-pseudomanifold. -/
theorem isPseudomanifold_rp2Six : rp2Six.IsPseudomanifold 2 := by
  rw [isPseudomanifold_iff, PreAbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff]
  refine ⟨⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_,
    fun ρ hρ ↦ (incidentFacets_rp2Six_encard hρ).le⟩, ?_⟩
  · obtain ⟨_, t, ht, hσt⟩ := mem_rp2Six_iff.mp hσ
    exact ⟨t, mem_rp2Six_of_mem_rp2SixTriangles ht, hσt, card_of_mem_rp2SixTriangles ht⟩
  · have ht0_mem : ({0, 1, 2} : Finset (Fin 6)) ∈ rp2SixTriangles := by
      rw [rp2SixTriangles_def]; decide
    let t0 : {σ : Finset (Fin 6) // σ ∈ rp2Six.toPreAbstractSimplicialComplex ∧ σ.card = 3} :=
      ⟨{0, 1, 2}, mem_rp2Six_of_mem_rp2SixTriangles ht0_mem, by decide⟩
    have hconn : ∀ t ∈ rp2SixTriangles, t = {0, 1, 2} ∨
        (t ≠ {0, 1, 2} ∧ (({0, 1, 2} : Finset (Fin 6)) ∩ t).card = 2) ∨
        ∃ s ∈ rp2SixTriangles, (s ≠ {0, 1, 2} ∧ (({0, 1, 2} : Finset (Fin 6)) ∩ s).card = 2) ∧
          (t ≠ s ∧ (s ∩ t).card = 2) := by
      rw [rp2SixTriangles_def]; decide
    refine reflTransGen_of_two_step (fun _ _ h ↦ h.symm) (x₀ := t0) fun σ ↦ ?_
    rcases hconn σ.1 (mem_rp2Six_and_card_three_iff.mp σ.2) with h0 | h1 | ⟨s, hs, hs1, hs2⟩
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Or.inl
        (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨h1.1.symm, h1.2⟩))
    · exact Or.inr (Or.inr ⟨⟨s, mem_rp2Six_of_mem_rp2SixTriangles hs,
        card_of_mem_rp2SixTriangles hs⟩,
        PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨hs1.1.symm, hs1.2⟩,
        PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨hs2.1.symm, hs2.2⟩⟩)

/-- $\mathbb{RP}^2_6$ has empty pseudomanifold boundary $\partial_2 \mathbb{RP}^2_6 = \bot$. -/
@[simp]
theorem pseudomanifoldBoundary_rp2Six : rp2Six.pseudomanifoldBoundary 2 = ⊥ := by
  rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  refine PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨hρ1, hρ2⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
  exact absurd (hρ2.symm.trans (incidentFacets_rp2Six_encard hρ1)) (by decide)

/-- $\mathbb{RP}^2_6$ is a closed weak $2$-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_rp2Six : rp2Six.IsClosedWeakPseudomanifold 2 :=
  isClosedWeakPseudomanifold_iff.mpr
    ⟨isPseudomanifold_rp2Six.isWeakPseudomanifold, pseudomanifoldBoundary_rp2Six⟩

private def rp2Cell2 (t : Finset (Fin 6)) (ht : t ∈ rp2SixTriangles) :
    RealizationCell rp2Six 2 :=
  ⟨⟨t, mem_rp2Six_of_mem_rp2SixTriangles ht⟩, card_of_mem_rp2SixTriangles ht⟩

private theorem boundary_rp2Six_apply_edge (c : TauCeti.OrderedSimplicialChain rp2Six ℤ 2)
    (e : RealizationCell rp2Six 1) (σ₁ σ₂ : RealizationCell rp2Six 2) (hne : σ₁ ≠ σ₂)
    (j₁ j₂ : Fin 3) (hf₁ : σ₁.face j₁ = e) (hf₂ : σ₂.face j₂ = e)
    (honly : ∀ t ∈ rp2SixTriangles, e.1.1 ⊆ t → t = σ₁.1.1 ∨ t = σ₂.1.1) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 1 c e =
      (-1 : ℤ) ^ (j₁ : ℕ) * c σ₁ + (-1 : ℤ) ^ (j₂ : ℕ) * c σ₂ := by
  classical
  let S : Finset (RealizationCell rp2Six 2) := c.support ∪ {σ₁, σ₂}
  have hc_sum : (∑ σ ∈ S, c σ • Finsupp.single σ (1 : ℤ)) = c := by
    ext τ; rw [Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ S
    · rw [Finset.sum_eq_single τ (fun σ _ hστ ↦ by simp [hστ]) (fun h ↦ (h hτ).elim)]; simp
    · rw [Finset.sum_eq_zero fun σ hσ ↦ by have hστ : σ ≠ τ := fun h ↦ hτ (h ▸ hσ); simp [hστ]]
      exact (Finsupp.notMem_support_iff.mp fun hm ↦ hτ (Finset.mem_union_left _ hm)).symm
  have hzero : ∀ σ ∈ S, σ ≠ σ₁ ∧ σ ≠ σ₂ →
      TauCeti.OrderedSimplicialChain.boundary ℤ 1 (c σ • Finsupp.single σ (1 : ℤ)) e = 0 := by
    intro σ _ hnot
    rw [map_zsmul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ σ e ?_, smul_zero]
    exact fun hsub ↦ (honly σ.1.1 (mem_rp2Six_and_card_three_iff.mp ⟨σ.1.2, σ.2⟩) hsub).elim
      (fun h1 ↦ hnot.1 (RealizationCell.ext h1)) (fun h2 ↦ hnot.2 (RealizationCell.ext h2))
  have hmap := congrArg (fun x ↦ TauCeti.OrderedSimplicialChain.boundary ℤ 1 x e) hc_sum.symm
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_add σ₁ σ₂ hne hzero
    (fun h ↦ (h (by simp [S])).elim) (fun h ↦ (h (by simp [S])).elim)] at hmap
  simp only [map_zsmul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id] at hmap
  rw [← hf₁, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hf₁,
    ← hf₂, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hf₂] at hmap
  exact hmap.trans (by ring)

private lemma vertexEmbedding_rp2Cell2 {a b c : Fin 6} (hab : a < b) (hbc : b < c)
    (ht : ({a, b, c} : Finset (Fin 6)) ∈ rp2SixTriangles) :
    (rp2Cell2 {a, b, c} ht).vertexEmbedding 0 = a ∧
      (rp2Cell2 {a, b, c} ht).vertexEmbedding 1 = b ∧
      (rp2Cell2 {a, b, c} ht).vertexEmbedding 2 = c := by
  let g : Fin 3 → Fin 6 := ![a, b, c]
  have heq := vertexEmbedding_eq_of_mem_of_strictMono (rp2Cell2 {a, b, c} ht) g
    (fun i ↦ by fin_cases i <;> simp [g, rp2Cell2])
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> [exact hab; exact hbc])
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

private lemma boundary_rp2Six_ordered_pair (c : TauCeti.OrderedSimplicialChain rp2Six ℤ 2)
    (hc : TauCeti.OrderedSimplicialChain.boundary ℤ 1 c = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6}
    (h1a : a₁ < b₁) (h1b : b₁ < c₁) (ht₁ : ({a₁, b₁, c₁} : Finset (Fin 6)) ∈ rp2SixTriangles)
    (h2a : a₂ < b₂) (h2b : b₂ < c₂) (ht₂ : ({a₂, b₂, c₂} : Finset (Fin 6)) ∈ rp2SixTriangles)
    (hne : ({a₁, b₁, c₁} : Finset (Fin 6)) ≠ {a₂, b₂, c₂})
    (j₁ j₂ : Fin 3)
    (hface : ({a₂, b₂, c₂} : Finset (Fin 6)).erase (![a₂, b₂, c₂] j₂) =
      ({a₁, b₁, c₁} : Finset (Fin 6)).erase (![a₁, b₁, c₁] j₁))
    (honly : ∀ t ∈ rp2SixTriangles,
      ({a₁, b₁, c₁} : Finset (Fin 6)).erase (![a₁, b₁, c₁] j₁) ⊆ t →
      t = {a₁, b₁, c₁} ∨ t = {a₂, b₂, c₂}) :
    (-1 : ℤ) ^ (j₁ : ℕ) * c (rp2Cell2 {a₁, b₁, c₁} ht₁) +
      (-1 : ℤ) ^ (j₂ : ℕ) * c (rp2Cell2 {a₂, b₂, c₂} ht₂) = 0 := by
  let σ₁ := rp2Cell2 {a₁, b₁, c₁} ht₁
  let σ₂ := rp2Cell2 {a₂, b₂, c₂} ht₂
  have hv₁ : σ₁.vertexEmbedding j₁ = ![a₁, b₁, c₁] j₁ := by
    obtain ⟨h0, h1, h2⟩ := vertexEmbedding_rp2Cell2 h1a h1b ht₁
    fin_cases j₁ <;> [exact h0; exact h1; exact h2]
  have hv₂ : σ₂.vertexEmbedding j₂ = ![a₂, b₂, c₂] j₂ := by
    obtain ⟨h0, h1, h2⟩ := vertexEmbedding_rp2Cell2 h2a h2b ht₂
    fin_cases j₂ <;> [exact h0; exact h1; exact h2]
  have hf₁_val : (σ₁.face j₁).1.1 = ({a₁, b₁, c₁} : Finset (Fin 6)).erase (![a₁, b₁, c₁] j₁) := by
    rw [RealizationCell.face_val, hv₁]; rfl
  have hf₂_eq : σ₂.face j₂ = σ₁.face j₁ := RealizationCell.ext (by
    rw [RealizationCell.face_val, hv₂, hf₁_val]; exact hface)
  have hσ_ne : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg (fun x ↦ x.1.1) h)
  have hbd := boundary_rp2Six_apply_edge c (σ₁.face j₁) σ₁ σ₂ hσ_ne j₁ j₂ rfl hf₂_eq
    (by rw [hf₁_val]; exact honly)
  rw [hc, Finsupp.zero_apply] at hbd
  exact hbd.symm

/-- $\mathbb{RP}^2_6$ admits no integral fundamental $2$-chain: evaluating $\partial c$ around the
five-triangle M\"obius cycle $\{0,1,2\}, \{0,2,3\}, \{0,3,4\}, \{1,3,4\}, \{1,2,4\}$ along the
edges $\{0,2\}, \{0,3\}, \{1,2\}, \{3,4\}, \{1,4\}$ forces $2 c([0,1,2]) = 0$, contradicting
$c([0,1,2]) \in \{1, -1\}$. -/
theorem not_exists_isFundamentalChain_rp2Six :
    ¬ ∃ c : TauCeti.OrderedSimplicialChain rp2Six ℤ 2, rp2Six.IsFundamentalChain 2 c := by
  rintro ⟨c, hc⟩
  obtain ⟨hcoeff, hbdry0⟩ :=
    (isFundamentalChain_iff_outBoundary_eq_zero (by omega) isClosedWeakPseudomanifold_rp2Six).mp hc
  rw [outBoundary_succ] at hbdry0
  have ht012 : ({0, 1, 2} : Finset (Fin 6)) ∈ rp2SixTriangles := by rw [rp2SixTriangles_def]; decide
  have ht023 : ({0, 2, 3} : Finset (Fin 6)) ∈ rp2SixTriangles := by rw [rp2SixTriangles_def]; decide
  have ht034 : ({0, 3, 4} : Finset (Fin 6)) ∈ rp2SixTriangles := by rw [rp2SixTriangles_def]; decide
  have ht124 : ({1, 2, 4} : Finset (Fin 6)) ∈ rp2SixTriangles := by rw [rp2SixTriangles_def]; decide
  have ht134 : ({1, 3, 4} : Finset (Fin 6)) ∈ rp2SixTriangles := by rw [rp2SixTriangles_def]; decide
  have hE02 := boundary_rp2Six_ordered_pair c hbdry0
    (by decide) (by decide) ht012 (by decide) (by decide) ht023 (by decide) 1 2
    (by decide) (by rw [rp2SixTriangles_def]; decide)
  have hE03 := boundary_rp2Six_ordered_pair c hbdry0
    (by decide) (by decide) ht023 (by decide) (by decide) ht034 (by decide) 1 2
    (by decide) (by rw [rp2SixTriangles_def]; decide)
  have hE12 := boundary_rp2Six_ordered_pair c hbdry0
    (by decide) (by decide) ht012 (by decide) (by decide) ht124 (by decide) 0 2
    (by decide) (by rw [rp2SixTriangles_def]; decide)
  have hE34 := boundary_rp2Six_ordered_pair c hbdry0
    (by decide) (by decide) ht034 (by decide) (by decide) ht134 (by decide) 0 0
    (by decide) (by rw [rp2SixTriangles_def]; decide)
  have hE14 := boundary_rp2Six_ordered_pair c hbdry0
    (by decide) (by decide) ht124 (by decide) (by decide) ht134 (by decide) 1 1
    (by decide) (by rw [rp2SixTriangles_def]; decide)
  norm_num at hE02 hE03 hE12 hE34 hE14
  rcases hcoeff (rp2Cell2 {0, 1, 2} ht012) with h1 | hm1 <;> omega

/-- The six-vertex real projective plane $\mathbb{RP}^2_6$ is not an orientable
$2$-pseudomanifold. -/
theorem not_isOrientablePseudomanifold_rp2Six : ¬ rp2Six.IsOrientablePseudomanifold 2 :=
  fun h ↦ not_exists_isFundamentalChain_rp2Six (isOrientablePseudomanifold_def _ _ |>.mp h).2.2

end RealProjectivePlane

section Witnesses

/-- Positive existential witness for `IsOrientablePseudomanifold` and `IsPseudomanifold` on the
nontrivial vertex type `Fin (d + 2)`. -/
theorem exists_isOrientablePseudomanifold (d : ℕ) :
    ∃ K : AbstractSimplicialComplex (Fin (d + 2)),
      K.IsPseudomanifold d ∧ K.IsClosedWeakPseudomanifold d ∧
        K.IsOrientablePseudomanifold d :=
  ⟨standardSuccSimplexBoundary d, isPseudomanifold_standardSuccSimplexBoundary d,
    isClosedWeakPseudomanifold_standardSuccSimplexBoundary d,
    isOrientablePseudomanifold_standardSuccSimplexBoundary d⟩

/-- Separation witness on `Fin 6`: there exists a closed strong $2$-pseudomanifold that is not
orientable over $\mathbb{Z}$. -/
theorem exists_isPseudomanifold_not_isOrientablePseudomanifold :
    ∃ K : AbstractSimplicialComplex (Fin 6),
      K.IsPseudomanifold 2 ∧ K.IsClosedWeakPseudomanifold 2 ∧
        ¬ K.IsOrientablePseudomanifold 2 :=
  ⟨rp2Six, isPseudomanifold_rp2Six, isClosedWeakPseudomanifold_rp2Six,
    not_isOrientablePseudomanifold_rp2Six⟩

end Witnesses

end AbstractSimplicialComplex
