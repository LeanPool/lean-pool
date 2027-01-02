/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.CutNormSampling.FaceCoordinates
public import TauCeti.Combinatorics.Hypergraph.Basic

/-!
# Hypergraphons and their homomorphism densities

A `k`-uniform hypergraphon is a symmetric measurable function of the coordinates `x_s`, `s` a
nonempty proper subset of `[k]`, with values in `[0, 1]`: `2 ^ k - 2` coordinates, not `k`.
The homomorphism density of a finite `k`-uniform hypergraph `F` on `V` in `W` is

`t(F, W) = ∫ ∏_{e ∈ F} W((x_s)_{∅ ≠ s ⊊ e}) dx`,

the integral being over the uniform variables `x_s`, `s ⊆ V`, `1 ≤ |s| < k`.

The coordinates (`LowerFace`, `pullback`) come from `LeanPool.CutNormSampling.FaceCoordinates`.

## Main definitions

* `Hypergraphon k`: the hypergraphons.
* `edgeEmb`: a labelling of an edge by `Fin k`. `Hypergraphon.apply_pullback_eq_of_range_eq` shows
  that the choice is irrelevant.
* `Hypergraphon.homDensity`: the density `t(F, W)`.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Definition 1.2.
* G. Elek, B. Szegedy, *A measure-theoretic approach to the theory of dense hypergraphs*,
  Adv. Math. 231 (2012).
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {V V' : Type*} {k : ℕ}

/-- The volume of an initial interval in the unit interval. -/
theorem integral_indicator_Iic (p : I) :
    ∫ y : I, (Set.Iic p).indicator (fun _ => (1 : ℝ)) y = p := by
  rw [integral_indicator_const _ measurableSet_Iic]
  simp [measureReal_def, p.property.1]

theorem vertexFace_injective (hk : 1 < k) :
    Function.Injective (vertexFace hk : V → LowerFace V k) :=
  fun a b h => by simpa [vertexFace] using congrArg Subtype.val h

theorem pullback_trans {V'' : Type*} (φ : V ↪ V') (ψ : V' ↪ V'') (x : LowerFace V'' k → I) :
    pullback (φ.trans ψ) x = pullback φ (pullback ψ x) := by
  funext s
  simp only [pullback_apply]
  congr 1
  exact Subtype.ext (Finset.map_map φ ψ s.val).symm

/-- A **`k`-uniform hypergraphon**: a measurable `[0, 1]`-valued function of the coordinates indexed
by the nonempty proper subsets of `Fin k`, invariant under the permutations of `Fin k`. -/
structure Hypergraphon (k : ℕ) where
  /-- The underlying function. -/
  toFun : (LowerFace (Fin k) k → I) → I
  /-- The underlying function is measurable. -/
  measurable' : Measurable toFun
  /-- The underlying function is invariant under relabelling. -/
  symm' : ∀ (τ : Equiv.Perm (Fin k)) (x), toFun (pullback τ.toEmbedding x) = toFun x

/-- A labelling by `Fin k` of a set of `k` vertices. -/
noncomputable def edgeEmb (e : Finset V) (he : e.card = k) : Fin k ↪ V :=
  (e.equivFinOfCardEq he).symm.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem range_edgeEmb (e : Finset V) (he : e.card = k) :
    Set.range (edgeEmb e he) = e := by
  ext v
  simp [edgeEmb, Set.range_comp]

theorem edgeEmb_mem (e : Finset V) (he : e.card = k) (i : Fin k) : edgeEmb e he i ∈ e := by
  rw [← Finset.mem_coe, ← range_edgeEmb e he]
  exact Set.mem_range_self i

namespace Hypergraphon

instance : CoeFun (Hypergraphon k) fun _ => (LowerFace (Fin k) k → I) → I := ⟨toFun⟩

theorem measurable (W : Hypergraphon k) : Measurable W := W.measurable'

/-- The value of a hypergraphon on an edge does not depend on the labelling of the edge. -/
theorem apply_pullback_eq_of_range_eq (W : Hypergraphon k) {φ ψ : Fin k ↪ V}
    (h : Set.range φ = Set.range ψ) (x : LowerFace V k → I) :
    W (pullback φ x) = W (pullback ψ x) := by
  let τ : Equiv.Perm (Fin k) := (Equiv.ofInjective φ φ.injective).trans
    ((Equiv.subtypeEquivRight fun v => by rw [h]).trans (Equiv.ofInjective ψ ψ.injective).symm)
  have hτ : τ.toEmbedding.trans ψ = φ := by
    ext i
    exact congrArg Subtype.val ((Equiv.ofInjective ψ ψ.injective).apply_symm_apply _)
  rw [← hτ, pullback_trans]
  exact W.symm' τ _

/-- The factor of the edge `e` in the homomorphism density. -/
noncomputable def edgeFactor (W : Hypergraphon k) (F : TauCeti.UniformHypergraph k V)
    (e : F.edges) (x : LowerFace V k → I) : ℝ :=
  W (pullback (edgeEmb e.val (F.edge_card e.val e.property)) x)

variable [Fintype V]

/-- The **homomorphism density** `t(F, W)` of a finite `k`-uniform hypergraph in a hypergraphon. -/
noncomputable def homDensity (F : TauCeti.UniformHypergraph k V) (W : Hypergraphon k) : ℝ :=
  ∫ x : LowerFace V k → I, ∏ e : F.edges, W.edgeFactor F e x

omit [Fintype V] in
theorem measurable_edgeFactor (W : Hypergraphon k) (F : TauCeti.UniformHypergraph k V)
    (e : F.edges) : Measurable (W.edgeFactor F e) :=
  measurable_subtypeVal.comp (W.measurable.comp (measurable_pullback _))

omit [Fintype V] in
theorem edgeFactor_mem (W : Hypergraphon k) (F : TauCeti.UniformHypergraph k V)
    (e : F.edges) (x : LowerFace V k → I) : W.edgeFactor F e x ∈ Set.Icc (0 : ℝ) 1 :=
  (W _).property

theorem homDensity_nonneg (F : TauCeti.UniformHypergraph k V) (W : Hypergraphon k) :
    0 ≤ homDensity F W :=
  integral_nonneg fun x => Finset.prod_nonneg fun e _ => (W.edgeFactor_mem F e x).1

theorem homDensity_le_one (F : TauCeti.UniformHypergraph k V) (W : Hypergraphon k) :
    homDensity F W ≤ 1 := by
  refine (integral_mono_of_nonneg (g := fun _ => (1 : ℝ))
    (ae_of_all _ fun x => Finset.prod_nonneg fun e _ => (W.edgeFactor_mem F e x).1)
    (integrable_const _) (ae_of_all _ fun x => Finset.prod_le_one₀
      (fun e _ => (W.edgeFactor_mem F e x).1) fun e _ => (W.edgeFactor_mem F e x).2)).trans ?_
  simp

/-- The constant hypergraphon, the limit of the binomial random `k`-uniform hypergraphs. -/
def const (k : ℕ) (p : I) : Hypergraphon k where
  toFun _ := p
  measurable' := measurable_const
  symm' _ _ := rfl

/-- `t(F, p) = p ^ |F|` for a constant hypergraphon. -/
theorem homDensity_const (F : TauCeti.UniformHypergraph k V) (p : I) :
    homDensity F (const k p) = (p : ℝ) ^ F.edges.card := by
  simp [homDensity, edgeFactor, const]

end Hypergraphon

end HypergraphLimits
