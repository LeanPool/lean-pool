/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Polyhedron, FacetsExposed, Polytope
module

public import LeanPool.Kepler.Text.Fan.GaussBonnet.SplitFanDiag
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Continuous

/-!
# Kepler.Text.Fan.Polytope.Polyhedron

Face theory, affine dimension, relative interior, and polyhedron halfspace
representations in `ℝ³` (`V3`).
-/

@[expose] public section

/-! ### Section: `Polyhedron` -/
section
namespace Kepler.Text

open Kepler.Geom Set

namespace PolytopeInternal
end PolytopeInternal
open PolytopeInternal

/-- Affine dimension, with value negative one for the empty set. -/
noncomputable def affDim (s : Set V3) : ℤ :=
  if s = ∅ then -1 else (Module.finrank ℝ (vectorSpan ℝ s) : ℤ)

/-- Convex subset containing the endpoints of every ambient segment that meets its relative open
segment. -/
def FaceOf (t s : Set V3) : Prop :=
  t ⊆ s ∧ Convex ℝ t ∧
    ∀ a b x : V3, a ∈ s → b ∈ s → x ∈ t → x ∈ openSegment ℝ a b → a ∈ t ∧ b ∈ t

/-- Nonempty face whose affine dimension is one below the ambient set. -/
def FacetOf (f s : Set V3) : Prop :=
  FaceOf f s ∧ f ≠ ∅ ∧ affDim f = affDim s - 1

/-- One-dimensional face of the ambient set. -/
def edgeOf (e s : Set V3) : Prop :=
  FaceOf e s ∧ affDim e = 1

/-- Pairs of endpoints whose segments are one-dimensional faces. -/
def edges (s : Set V3) : Set (Set V3) :=
  {e : Set V3 | ∃ v w : V3, e = {v, w} ∧ edgeOf (segment ℝ v w) s}

/-- A finite intersection of closed affine half-spaces with nonzero normals. -/
def polyhedron (s : Set V3) : Prop :=
  ∃ F : Set (Set V3), F.Finite ∧ s = ⋂₀ F ∧
    ∀ h ∈ F, ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}

theorem FaceOf.refl {s : Set V3} (hs : Convex ℝ s) : FaceOf s s :=
  ⟨Subset.rfl, hs, fun _ _ _ ha hb _ _ => ⟨ha, hb⟩⟩

theorem empty_faceOf (s : Set V3) : FaceOf ∅ s :=
  ⟨empty_subset s, convex_empty, fun _ _ x _ _ hx _ => absurd hx (Set.notMem_empty x)⟩

theorem faceOf_empty {s : Set V3} : FaceOf s ∅ ↔ s = ∅ :=
  ⟨fun ⟨hsub, _, _⟩ => Set.subset_empty_iff.1 hsub, fun h => h ▸ empty_faceOf ∅⟩

theorem FaceOf.imp_convex {s t : Set V3} (h : FaceOf t s) : Convex ℝ t := h.2.1

theorem FaceOf.trans {s t u : Set V3} (hst : FaceOf s t) (htu : FaceOf t u) : FaceOf s u :=
  ⟨hst.1.trans htu.1, hst.2.1, fun a b x ha hb hx hseg =>
    let ⟨ha', hb'⟩ := htu.2.2 a b x ha hb (hst.1 hx) hseg
    hst.2.2 a b x ha' hb' hx hseg⟩

theorem faceOf_face {f s t : Set V3} (h : FaceOf t s) :
    FaceOf f t ↔ FaceOf f s ∧ f ⊆ t :=
  ⟨fun hft => ⟨hft.trans h, hft.1⟩,
   fun ⟨⟨_, hcv, hc⟩, hsub⟩ => ⟨hsub, hcv, fun a b x ha hb hx hseg => hc a b x (h.1 ha) (h.1 hb) hx
     hseg⟩⟩

theorem faceOf_subset {f s t : Set V3} (h : FaceOf f s) (h1 : f ⊆ t) (h2 : t ⊆ s) :
    FaceOf f t :=
  ⟨h1, h.2.1, fun a b x ha hb hx hseg => h.2.2 a b x (h2 ha) (h2 hb) hx hseg⟩

theorem faceOf_inter {s t1 t2 : Set V3} (h1 : FaceOf t1 s) (h2 : FaceOf t2 s) :
    FaceOf (t1 ∩ t2) s :=
  ⟨Set.inter_subset_right.trans h2.1, h1.2.1.inter h2.2.1, fun a b x ha hb hx hseg =>
    let ⟨ha1, hb1⟩ := h1.2.2 a b x ha hb hx.1 hseg
    let ⟨ha2, hb2⟩ := h2.2.2 a b x ha hb hx.2 hseg
    ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩⟩

theorem faceOf_sing {x : V3} {s : Set V3} :
    FaceOf {x} s ↔ x ∈ Set.extremePoints ℝ s := by
  rw [mem_extremePoints_iff_left]
  refine ⟨fun ⟨hsub, _, hc⟩ => ⟨hsub rfl, fun y hy z hz hs => (hc y z x hy hz rfl hs).1⟩,
    fun ⟨hx, hc⟩ => ⟨Set.singleton_subset_iff.2 hx, convex_singleton x, fun a b y ha hb hy hs =>
      ?_⟩⟩
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨hc a ha b hb hs, hc b hb a ha (openSegment_symm ℝ a b ▸ hs)⟩

theorem affDim_empty : affDim (∅ : Set V3) = -1 := by simp [affDim]

theorem affDim_singleton (x : V3) : affDim {x} = 0 := by
  simp [affDim, vectorSpan_singleton]

theorem affDim_mono {s t : Set V3} (hsub : s ⊆ t) (hs : s.Nonempty) :
    affDim s ≤ affDim t := by
  simp only [affDim, hs.ne_empty, (hs.mono hsub).ne_empty, ↓reduceIte]
  exact Nat.cast_le.2 (Submodule.finrank_mono (vectorSpan_mono ℝ hsub))

private theorem vectorSpan_segment (v w : V3) :
    vectorSpan ℝ (segment ℝ v w) = ℝ ∙ (w - v) := by
  refine le_antisymm ?_ (by
    rw [vectorSpan_def]
    exact Submodule.span_mono (Set.singleton_subset_iff.2
      (vsub_mem_vsub (right_mem_segment ℝ v w) (left_mem_segment ℝ v w))))
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨p, ⟨α, β, _, _, hαβ, rfl⟩, q, ⟨α', β', _, _, hαβ', rfl⟩, rfl⟩
  dsimp only
  rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨α' - α, ?_⟩
  rw [show β = 1 - α by linarith, show β' = 1 - α' by linarith]; module

theorem affDim_segment (v w : V3) : affDim (segment ℝ v w) = 1 ↔ v ≠ w := by
  constructor
  · rintro h rfl; rw [segment_same, affDim_singleton] at h; exact zero_ne_one h
  · intro h
    have hne : (segment ℝ v w).Nonempty := ⟨v, left_mem_segment ℝ v w⟩
    simp only [affDim, hne.ne_empty, ↓reduceIte]
    rw [vectorSpan_segment, finrank_span_singleton (sub_ne_zero.2 h.symm)]
    norm_cast

/-- The linear functional obtained by taking the dot product with a fixed vector. -/
def PolytopeInternal.dotRight (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a.ofLp x.ofLp y.ofLp
  map_smul' r x := by change a.ofLp ⬝ᵥ (r • x.ofLp) = r * (a.ofLp ⬝ᵥ x.ofLp); simp [dotProduct_smul]

theorem affDim_hyperplane {a : V3} (ha : a ≠ 0) (b : ℝ) :
    affDim {x : V3 | a ⬝ᵥ x = b} = 2 := by
  set H := {x : V3 | a ⬝ᵥ x = b}
  have hc : a.ofLp ⬝ᵥ a.ofLp ≠ 0 := fun h => ha (by simpa using dotProduct_self_eq_zero.1 h)
  have hsolve : ∀ r : ℝ, ∃ x : V3, dotRight a x = r := fun r =>
    ⟨(r / (a.ofLp ⬝ᵥ a.ofLp)) • a, by
      change a.ofLp ⬝ᵥ ((r / (a.ofLp ⬝ᵥ a.ofLp)) • a.ofLp) = r
      rw [dotProduct_smul, smul_eq_mul]; field_simp⟩
  obtain ⟨p0, hp0⟩ := hsolve b
  have key : vectorSpan ℝ H = LinearMap.ker (dotRight a) := by
    refine le_antisymm ?_ fun z hz => ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      dsimp only
      rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub]
      exact sub_eq_zero.2 (hp.trans hq.symm)
    · have hpmz : p0 - z ∈ H := by
        change dotRight a (p0 - z) = b
        rw [LinearMap.map_sub, hp0, LinearMap.mem_ker.1 hz, sub_zero]
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨p0, hp0, p0 - z, hpmz, by simp⟩)
  have h1 : Module.finrank ℝ (LinearMap.ker (dotRight a)) = 2 := by
    have hnk := LinearMap.finrank_range_add_finrank_ker (dotRight a)
    rw [LinearMap.range_eq_top.2 hsolve, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at hnk
    omega
  have hHne : H.Nonempty := ⟨p0, hp0⟩
  simp only [affDim, hHne.ne_empty, ↓reduceIte]
  rw [key, h1]; rfl

theorem affDim_of_nonempty {s : Set V3} (hs : s.Nonempty) :
    affDim s = (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
  simp [affDim, hs.ne_empty]

theorem affDim_ne_empty {s : Set V3} (hs : s ≠ ∅) :
    affDim s = (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
  simp [affDim, hs]

theorem affDim_nonneg_of_nonempty {s : Set V3} (hs : s.Nonempty) : 0 ≤ affDim s := by
  rw [affDim_of_nonempty hs]; exact Nat.cast_nonneg _

theorem affDim_nonneg_iff {s : Set V3} : 0 ≤ affDim s ↔ s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty]
  · exact ⟨fun _ => hs, fun _ => affDim_nonneg_of_nonempty hs⟩

theorem affDim_le_three (s : Set V3) : affDim s ≤ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [affDim_empty]; norm_num
  · rw [affDim_of_nonempty hs]
    have hle : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 :=
      (Submodule.finrank_le (vectorSpan ℝ s)).trans_eq finrank_euclideanSpace_fin
    exact_mod_cast hle

theorem affDim_affineSpan (s : Set V3) : affDim (affineSpan ℝ s : Set V3) = affDim s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty, AffineSubspace.span_empty]
  · rw [affDim_of_nonempty hs, affDim_of_nonempty (hs.mono (subset_affineSpan ℝ s)),
      ← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

theorem affDim_convexHull (s : Set V3) : affDim (convexHull ℝ s) = affDim s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty]
  · rw [affDim_of_nonempty hs, affDim_of_nonempty (hs.mono (subset_convexHull ℝ s)),
      ← direction_affineSpan ℝ (convexHull ℝ s), affineSpan_convexHull, direction_affineSpan]

theorem affDim_eq_zero_iff {s : Set V3} : affDim s = 0 ↔ ∃ a : V3, s = {a} := by
  constructor
  · intro h
    have hne : s.Nonempty := affDim_nonneg_iff.1 (by omega)
    rw [affDim_of_nonempty hne, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at h
    rw [vectorSpan_eq_bot_iff_subsingleton] at h
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, Set.Subset.antisymm (fun x hx => h hx ha) (Set.singleton_subset_iff.2 ha)⟩
  · rintro ⟨a, rfl⟩
    exact affDim_singleton a

theorem affDim_le_card {s : Set V3} (hfin : s.Finite) (hne : s.Nonempty) :
    affDim s + 1 ≤ (Nat.card s : ℤ) := by
  have : Fintype ↥s := hfin.fintype
  have : Nonempty ↥s := hne.to_subtype
  have h1 := finrank_vectorSpan_range_add_one_le (k := ℝ) (V := V3) (P := V3) (fun x : ↥s => (x :
    V3))
  rw [Subtype.range_coe] at h1
  rw [affDim_of_nonempty hne, Nat.card_eq_fintype_card]
  omega

theorem affDim_triple_le (a b c : V3) : affDim ({a, b, c} : Set V3) ≤ 2 := by
  have h1 := affDim_le_card (s := ({a, b, c} : Set V3)) (by simp) ⟨a, by simp⟩
  have h2 : Nat.card ({a, b, c} : Set V3) ≤ 3 := by
    simpa [Nat.card_eq_fintype_card] using
      (Finset.card_le_three : ({a, b, c} : Finset V3).card ≤ 3)
  omega

theorem affDim_insert_le {s : Set V3} (hs : s.Nonempty) (y : V3) :
    affDim (insert y s) ≤ affDim s + 1 := by
  rw [affDim_of_nonempty hs, affDim_of_nonempty ⟨y, Set.mem_insert y s⟩]
  have hle : vectorSpan ℝ (insert y s) ≤ vectorSpan ℝ (insert y (affineSpan ℝ s : Set V3)) :=
    vectorSpan_mono ℝ (Set.insert_subset_insert (subset_affineSpan ℝ s))
  have hfr := (Submodule.finrank_mono hle).trans (finrank_vectorSpan_insert_le (affineSpan ℝ s) y)
  rw [direction_affineSpan] at hfr
  exact_mod_cast hfr

theorem affDim_insert_of_notMem {s : Set V3} (hs : s.Nonempty) {y : V3}
    (hy : y ∉ (affineSpan ℝ s : Set V3)) :
    affDim (insert y s) = affDim s + 1 := by
  obtain ⟨y0, hy0⟩ := hs
  set D := vectorSpan ℝ s
  have mD : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ D := fun a ha b hb =>
    vsub_mem_vectorSpan ℝ ha hb
  have hvec : vectorSpan ℝ (insert y s) = D ⊔ (ℝ ∙ (y - y0)) := by
    have hgen : y - y0 ∈ vectorSpan ℝ (insert y s) :=
      vsub_mem_vectorSpan ℝ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy0)
    refine le_antisymm ?_ (sup_le (vectorSpan_mono ℝ (Set.subset_insert y s))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hgen)))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    dsimp only; rw [vsub_eq_sub]
    rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
    · simp
    · rw [show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_left (mD x' hx' y0 hy0))
    · rw [show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_left (mD x hx y0 hy0))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · exact Submodule.mem_sup_left (mD x hx x' hx')
  have hvD : y - y0 ∉ D := fun h => hy (by
    have hmem := AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact h) (subset_affineSpan ℝ s hy0)
    rwa [vadd_eq_add, sub_add_cancel] at hmem)
  have hinf : D ⊓ (ℝ ∙ (y - y0)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨hwK, hwS⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    by_cases ht0 : t = 0
    · simp [ht0]
    · exfalso; apply hvD
      rw [show y - y0 = t⁻¹ • (t • (y - y0)) from by rw [inv_smul_smul₀ ht0]]
      exact Submodule.smul_mem _ _ hwK
  have hne0 : y - y0 ≠ 0 := fun h => hvD (h ▸ Submodule.zero_mem D)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq D (ℝ ∙ (y - y0))
  rw [← hvec, hinf, finrank_bot, finrank_span_singleton hne0] at hfr
  rw [affDim_of_nonempty ⟨y0, hy0⟩, affDim_of_nonempty ⟨y0, Set.mem_insert_of_mem y hy0⟩]
  change (Module.finrank ℝ (vectorSpan ℝ (insert y s)) : ℤ) = (Module.finrank ℝ D : ℤ) + 1
  omega

theorem affDim_union_le (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simp only [Set.empty_union, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty,
      CharP.cast_eq_zero, zero_add, le_refl]
  | insert ha hs' ih =>
    rename_i a s'
    have hcard : Nat.card (insert a s' : Set V3) = Nat.card s' + 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem ha hs', ← Nat.card_coe_set_eq]
    rw [Set.insert_union, hcard]
    rcases (s' ∪ t).eq_empty_or_nonempty with hst | hst
    · have hs0 : s' = ∅ := Set.eq_empty_of_subset_empty (hst ▸ Set.subset_union_left)
      have ht0 : t = ∅ := Set.eq_empty_of_subset_empty (hst ▸ Set.subset_union_right)
      simp [hs0, ht0, affDim_singleton, affDim_empty]
    · have hle := affDim_insert_le hst a
      push_cast; omega

theorem affDim_inter_hyperplane {A H : Set V3} {c : V3} {d : ℝ}
    (hH : ∀ x : V3, x ∈ H ↔ c ⬝ᵥ x = d)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ H).Nonempty)
    (hnot : ¬ A ⊆ H) : affDim (A ∩ H) = affDim A - 1 := by
  obtain ⟨p0, hp0A, hp0H⟩ := hIntNe
  have hp0H' : c ⬝ᵥ p0 = d := (hH p0).1 hp0H
  obtain ⟨z, hzA, hzH⟩ := Set.not_subset.mp hnot
  have hu_ex : ∃ u ∈ vectorSpan ℝ A, c ⬝ᵥ u ≠ 0 := by
    refine ⟨z - p0, vsub_mem_vectorSpan ℝ hzA hp0A, fun h0 => hzH ((hH z).2 ?_)⟩
    have : c ⬝ᵥ z - c ⬝ᵥ p0 = 0 := Eq.trans (dotProduct_sub c.ofLp z.ofLp p0.ofLp).symm h0
    linarith
  obtain ⟨u, huD, hu0⟩ := hu_ex
  set K : Submodule ℝ V3 := vectorSpan ℝ (A ∩ H)
  have hKkerle : K ≤ LinearMap.ker (dotRight c) := by
    dsimp only [K]; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change c ⬝ᵥ (x - y) = 0
    rw [show c ⬝ᵥ (x - y) = c ⬝ᵥ x - c ⬝ᵥ y from dotProduct_sub c.ofLp x.ofLp y.ofLp,
      (hH x).1 hx.2, (hH y).1 hy.2, sub_self]
  have hKle : K ≤ vectorSpan ℝ A := vectorSpan_mono ℝ Set.inter_subset_left
  have hkerD : ∀ w ∈ vectorSpan ℝ A, c ⬝ᵥ w = 0 → w ∈ K := fun w hwD hw0 => by
    have hmemA : w +ᵥ p0 ∈ A := hA ▸ AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ A ▸ hwD) (subset_affineSpan ℝ A hp0A)
    have hmemH : c ⬝ᵥ (w +ᵥ p0) = d := by
      change c.ofLp ⬝ᵥ (w.ofLp + p0.ofLp) = d
      rw [dotProduct_add, hw0, hp0H', zero_add]
    have h1 : w +ᵥ p0 ∈ A ∩ H := ⟨hmemA, (hH _).2 hmemH⟩
    have h2 : p0 ∈ A ∩ H := ⟨hp0A, hp0H⟩
    simpa using vsub_mem_vectorSpan ℝ h1 h2
  have hsup : vectorSpan ℝ A = K ⊔ (ℝ ∙ u) := by
    refine le_antisymm (fun w hwD => ?_) (sup_le hKle (Submodule.span_le.2
      (Set.singleton_subset_iff.2 huD)))
    refine Submodule.mem_sup.2 ⟨w - (c ⬝ᵥ w / c ⬝ᵥ u) • u, hkerD _
      (sub_mem hwD (Submodule.smul_mem _ _ huD)) ?_,
      (c ⬝ᵥ w / c ⬝ᵥ u) • u, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, sub_add_cancel _ _⟩
    change c.ofLp ⬝ᵥ (w.ofLp - (c ⬝ᵥ w / c ⬝ᵥ u) • u.ofLp) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hu0, sub_self]
  have hinf : K ⊓ (ℝ ∙ u) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨hwK, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    have h1 : s * (c ⬝ᵥ u) = 0 := by
      have hk : c.ofLp ⬝ᵥ (s • u.ofLp) = 0 := hKkerle hwK
      rwa [dotProduct_smul, smul_eq_mul] at hk
    rw [(mul_eq_zero.mp h1).resolve_right hu0, zero_smul]
  have hune : u ≠ 0 := fun h => hu0 (by simp [h])
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ u)
  rw [hinf, finrank_bot, finrank_span_singleton hune, ← hsup] at hfr
  rw [affDim_of_nonempty (⟨p0, hp0A, hp0H⟩ : (A ∩ H).Nonempty),
    affDim_of_nonempty ⟨p0, hp0A⟩]
  change (Module.finrank ℝ K : ℤ) = (Module.finrank ℝ (vectorSpan ℝ A) : ℤ) - 1
  omega

theorem mem_rint_iff {s : Set V3} {x : V3} :
    x ∈ intrinsicInterior ℝ s ↔
      x ∈ s ∧ ∃ ε > 0, (Metric.ball x ε ∩ (affineSpan ℝ s : Set V3)) ⊆ s := by
  constructor
  · intro hmem
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hmem
    obtain ⟨t, htsub, htopen, hyt⟩ := mem_interior.1 hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen y hyt
    exact ⟨Set.mem_preimage.1 (interior_subset hy), ε, hε, fun w hw =>
      Set.mem_preimage.1 (htsub (hball (Metric.mem_ball.2 hw.1 : (⟨w, hw.2⟩ : ↥(affineSpan ℝ s)) ∈
        Metric.ball y ε)))⟩
  · rintro ⟨hxmem, ε, hε, hsub⟩
    have hxaff : x ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hxmem
    exact mem_intrinsicInterior.2 ⟨⟨x, hxaff⟩, mem_interior.2
      ⟨Metric.ball (⟨x, hxaff⟩ : ↥(affineSpan ℝ s)) ε, fun w hw => hsub ⟨hw, w.property⟩,
        Metric.isOpen_ball, Metric.mem_ball_self hε⟩, rfl⟩

theorem PolytopeInternal.affineSpan_lineq {s : Set V3} {p p' q : V3}
    (hp : p ∈ (affineSpan ℝ s : Set V3)) (hp' : p' ∈ (affineSpan ℝ s : Set V3))
    (hq : q ∈ (affineSpan ℝ s : Set V3)) (t : ℝ) :
    p' + t • (q - p) ∈ (affineSpan ℝ s : Set V3) := by
  have h := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hq hp)) hp'
  rwa [vadd_eq_add, vsub_eq_sub, add_comm] at h

theorem subset_of_faceOf {t s u : Set V3} (hface : FaceOf t s) (husub : u ⊆ s)
    (hdisj : ¬Disjoint t (intrinsicInterior ℝ u)) : u ⊆ t := by
  obtain ⟨b, hbt, hbi⟩ := Set.not_disjoint_iff.1 hdisj
  obtain ⟨hbu, ε, hε0, hball⟩ := mem_rint_iff.1 hbi
  have hbu_aff : b ∈ (affineSpan ℝ u : Set V3) := subset_affineSpan ℝ u hbu
  intro c hc
  by_cases hcb : c = b
  · exact hcb ▸ hbt
  · have hnb : ‖b - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hcb))
    set lam := ε / (2 * ‖b - c‖)
    have hlam0 : 0 < lam := div_pos hε0 (by positivity)
    have hdm : b + lam • (b - c) ∈ u := hball ⟨Metric.mem_ball.2 <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
      have : lam * ‖b - c‖ = ε / 2 := by dsimp [lam]; field_simp
      linarith,
      affineSpan_lineq (subset_affineSpan ℝ u hc) hbu_aff hbu_aff lam⟩
    have hbseg : b ∈ openSegment ℝ c (b + lam • (b - c)) := by
      have hpos : 0 < 1 + lam := by linarith
      refine ⟨lam / (1 + lam), 1 / (1 + lam), div_pos hlam0 hpos, div_pos zero_lt_one hpos,
        by field_simp; ring, ?_⟩
      have hnn : (1 + lam : ℝ) ≠ 0 := hpos.ne'
      rw [show b + lam • (b - c) = (1 + lam) • b - lam • c by module, smul_sub, one_div,
        div_eq_inv_mul, smul_smul, smul_smul, mul_comm (1 + lam)⁻¹ lam,
        inv_mul_cancel₀ hnn, one_smul, add_sub_cancel]
    exact (hface.2.2 c _ b (husub hc) (husub hdm) hbt hbseg).1

theorem faceOf_eq {s t u : Set V3} (ht : FaceOf t s) (hu : FaceOf u s)
    (h : ¬Disjoint (intrinsicInterior ℝ t) (intrinsicInterior ℝ u)) : t = u :=
  subset_antisymm
    (subset_of_faceOf hu ht.1 fun hd => h (Disjoint.mono_left intrinsicInterior_subset hd).symm)
    (subset_of_faceOf ht hu.1 fun hd => h (Disjoint.mono_left intrinsicInterior_subset hd))

theorem faceOf_disjoint_rinterior {f s : Set V3} (hf : FaceOf f s) (hne : f ≠ s) :
    Disjoint f (intrinsicInterior ℝ s) := by
  by_contra h
  exact hne (subset_antisymm hf.1 (subset_of_faceOf hf Subset.rfl h))

theorem faceOf_eq_affineInter {t s : Set V3} (_hs : Convex ℝ s) (hface : FaceOf t s) :
    (affineSpan ℝ t : Set V3) ∩ s ⊆ t := by
  by_cases hte : t = ∅
  · rintro y ⟨hyaff, -⟩
    rw [hte, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hyaff
    exact absurd hyaff (by simp)
  · obtain ⟨x0i, hx0i⟩ := Set.Nonempty.intrinsicInterior hface.2.1 (Set.ne_empty_iff_nonempty.1 hte)
    obtain ⟨hx0mem, ε, hε0, hball⟩ := mem_rint_iff.1 hx0i
    have hx0aff : x0i ∈ (affineSpan ℝ t : Set V3) := subset_affineSpan ℝ t hx0mem
    rintro y ⟨hyaff, hys⟩
    by_cases hey : y = x0i
    · exact hey ▸ hx0mem
    · have hnpos : 0 < ‖y - x0i‖ := norm_pos_iff.2 (sub_ne_zero.2 hey)
      set α := min (ε / (2 * ‖y - x0i‖)) (1 / 2)
      have hα0 : 0 < α := lt_min (div_pos hε0 (by positivity)) one_half_pos
      have hα1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hd : x0i + α • (y - x0i) ∈ t := hball ⟨Metric.mem_ball.2 <| by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
        calc α * ‖y - x0i‖ ≤ (ε / (2 * ‖y - x0i‖)) * ‖y - x0i‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le
          _ = ε / 2 := by field_simp
          _ < ε := by linarith,
        affineSpan_lineq hx0aff hx0aff hyaff α⟩
      have hdseg : x0i + α • (y - x0i) ∈ openSegment ℝ x0i y :=
        ⟨1 - α, α, by linarith, hα0, by ring, by module⟩
      exact (hface.2.2 x0i y _ (hface.1 hx0mem) hys hd hdseg).2

theorem PolytopeInternal.dot_add (a x y : V3) : a ⬝ᵥ (x + y) = a ⬝ᵥ x + a ⬝ᵥ y :=
  LinearMap.map_add (dotRight a) x y

theorem PolytopeInternal.dot_sub (a x y : V3) : a ⬝ᵥ (x - y) = a ⬝ᵥ x - a ⬝ᵥ y :=
  LinearMap.map_sub (dotRight a) x y

theorem PolytopeInternal.dot_smul (a : V3) (r : ℝ) (x : V3) : a ⬝ᵥ (r • x) = r * (a ⬝ᵥ x) := by
  simp [dotProduct_smul]

private theorem dot_neg_left (a x : V3) : (-a) ⬝ᵥ x = -(a ⬝ᵥ x) :=
  neg_dotProduct a.ofLp x.ofLp

private theorem convex_halfspace_le (a : V3) (b : ℝ) : Convex ℝ {x : V3 | a ⬝ᵥ x ≤ b} := by
  intro x hx y hy u v hu hv hab
  change a ⬝ᵥ x ≤ b at hx; change a ⬝ᵥ y ≤ b at hy
  change a ⬝ᵥ (u • x + v • y) ≤ b
  rw [dot_add, dot_smul, dot_smul]
  calc u * (a ⬝ᵥ x) + v * (a ⬝ᵥ y) ≤ u * b + v * b :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = b := by rw [← add_mul, hab, one_mul]

private theorem isClosed_halfspace_le (a : V3) (b : ℝ) : IsClosed {x : V3 | a ⬝ᵥ x ≤ b} :=
  isClosed_le (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)) continuous_const

theorem POLYHEDRON_UNIV : polyhedron (univ : Set V3) :=
  ⟨∅, Set.finite_empty, by simp, fun _ hh => absurd hh (by simp)⟩

theorem POLYHEDRON_EMPTY : polyhedron (∅ : Set V3) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : V3)
  refine ⟨{{x : V3 | a ⬝ᵥ x ≤ 0}, {x : V3 | (-a) ⬝ᵥ x ≤ -1}}, by simp, ?_, ?_⟩
  · ext x; simp only [Set.mem_empty_iff_false, false_iff, Set.sInter_insert, Set.sInter_singleton,
      Set.mem_inter_iff, Set.mem_ofPred_eq, dot_neg_left]
    rintro ⟨h1, h2⟩; linarith
  · rintro k (rfl | rfl)
    · exact ⟨a, 0, ha, rfl⟩
    · exact ⟨-a, -1, neg_ne_zero.2 ha, rfl⟩

theorem POLYHEDRON_HALFSPACE_LE {a : V3} (ha : a ≠ 0) (b : ℝ) :
    polyhedron {x : V3 | a ⬝ᵥ x ≤ b} :=
  ⟨{{x : V3 | a ⬝ᵥ x ≤ b}}, Set.finite_singleton _, by simp, fun _ hk =>
    (Set.mem_singleton_iff.1 hk) ▸ ⟨a, b, ha, rfl⟩⟩

theorem POLYHEDRON_INTER {s t : Set V3} (hs : polyhedron s) (ht : polyhedron t) :
    polyhedron (s ∩ t) := by
  obtain ⟨F, hF, rfl, hFp⟩ := hs; obtain ⟨G, hG, rfl, hGp⟩ := ht
  exact ⟨F ∪ G, hF.union hG, Set.sInter_union F G ▸ rfl, fun k hk => hk.elim (hFp k) (hGp k)⟩

theorem POLYHEDRON_HYPERPLANE {a : V3} (ha : a ≠ 0) (b : ℝ) :
    polyhedron {x : V3 | a ⬝ᵥ x = b} := by
  have hset : {x : V3 | a ⬝ᵥ x = b} = {x : V3 | a ⬝ᵥ x ≤ b} ∩ {x : V3 | (-a) ⬝ᵥ x ≤ -b} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot_neg_left]
    exact ⟨fun h => ⟨h.le, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩
  rw [hset]
  exact POLYHEDRON_INTER (POLYHEDRON_HALFSPACE_LE ha b) (POLYHEDRON_HALFSPACE_LE (neg_ne_zero.2 ha)
    (-b))

theorem POLYHEDRON_INTERS {F : Set (Set V3)} (hF : F.Finite)
    (hFprop : ∀ k ∈ F, polyhedron k) : polyhedron (⋂₀ F) := by
  refine Set.Finite.induction_on (motive := fun t _ => (∀ j ∈ t, polyhedron j) → polyhedron (⋂₀ t))
    F hF (fun _ => by simpa using POLYHEDRON_UNIV) (fun {k s'} _ _ ih hp => ?_) hFprop
  rw [Set.sInter_insert]
  exact POLYHEDRON_INTER (hp k (Set.mem_insert k s')) (ih fun j hj => hp j (Set.mem_insert_of_mem k
    hj))

theorem POLYHEDRON_IMP_CLOSED {s : Set V3} (hs : polyhedron s) : IsClosed s := by
  obtain ⟨F, _, rfl, hFp⟩ := hs
  exact isClosed_sInter fun k hk => by
    obtain ⟨a, b, -, rfl⟩ := hFp k hk
    exact isClosed_halfspace_le a b

theorem POLYHEDRON_IMP_CONVEX {s : Set V3} (hs : polyhedron s) : Convex ℝ s := by
  obtain ⟨F, _, rfl, hFp⟩ := hs
  exact convex_sInter fun k hk => by
    obtain ⟨a, b, -, rfl⟩ := hFp k hk
    exact convex_halfspace_le a b

private theorem inner_eq_dot (v u : V3) : inner ℝ v u = v ⬝ᵥ u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

private theorem affineSubspace_polyhedron (A : AffineSubspace ℝ V3) :
    polyhedron (A : Set V3) := by
  rcases eq_or_ne A ⊥ with rfl | hbot
  · rw [AffineSubspace.bot_coe]; exact POLYHEDRON_EMPTY
  · obtain ⟨c, hc⟩ := (AffineSubspace.nonempty_iff_ne_bot A).2 hbot
    set K := A.direction
    have hmem : ∀ x : V3, x ∈ A ↔ x - c ∈ K := fun x =>
      ⟨fun hx => vsub_eq_sub x c ▸ AffineSubspace.vsub_mem_direction hx hc,
       fun hxc => by simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hxc hc⟩
    obtain ⟨t0, ht0⟩ := (Submodule.fg_iff_finiteDimensional _).2 (inferInstance : FiniteDimensional
      ℝ Kᗮ)
    set t : Finset V3 := t0.filter (· ≠ 0)
    have hspan : Submodule.span ℝ (↑t : Set V3) = Kᗮ := by
      rw [← ht0]
      refine le_antisymm (Submodule.span_mono fun v hv => (Finset.mem_filter.1 hv).1)
        (Submodule.span_le.2 fun v hv => ?_)
      by_cases hv0 : v = 0
      · exact hv0 ▸ Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_filter.2 ⟨hv, hv0⟩)
    have hK2 : Kᗮᗮ = K := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact (Submodule.isClosed_of_finiteDimensional K).submodule_topologicalClosure_eq
    have hbridge : ∀ x : V3, x - c ∈ K ↔ ∀ v ∈ (↑t : Set V3), v ⬝ᵥ x = v ⬝ᵥ c := fun x => by
      constructor
      · intro hxm v hv
        have hvK : v ∈ Kᗮ := hspan ▸ Submodule.subset_span hv
        have h0 : v ⬝ᵥ (x - c) = 0 := inner_eq_dot v (x - c) ▸ (Submodule.mem_orthogonal' _ _).1 hvK
          (x - c) hxm
        linarith [dot_sub v x c]
      · intro h
        have hmem2 : x - c ∈ Kᗮᗮ := (Submodule.mem_orthogonal _ _).2 fun u hu => by
          have hsp : Submodule.span ℝ (↑t : Set V3) ≤ LinearMap.ker (dotRight (x - c)) :=
            Submodule.span_le.2 fun v hv => by
              rw [SetLike.mem_coe, LinearMap.mem_ker]
              change (x - c).ofLp ⬝ᵥ v.ofLp = 0
              rw [dotProduct_comm]; exact (dot_sub v x c).trans (sub_eq_zero.2 (h v hv))
          have hu0 : (x - c).ofLp ⬝ᵥ u.ofLp = 0 := hsp (hspan.symm ▸ hu)
          rw [inner_eq_dot, dotProduct_comm]; exact hu0
        exact hK2 ▸ hmem2
    have hEq : (A : Set V3) = ⋂₀ ((fun v : V3 => {x : V3 | v ⬝ᵥ x = v ⬝ᵥ c}) '' (↑t : Set V3)) := by
      ext x; simp [hmem, hbridge]
    rw [hEq]
    exact POLYHEDRON_INTERS (t.finite_toSet.image _) fun k hk => by
      rcases hk with ⟨v, hv, rfl⟩
      exact POLYHEDRON_HYPERPLANE (Finset.mem_filter.1 hv).2 (v ⬝ᵥ c)

theorem POLYHEDRON_AFFINE_HULL (s : Set V3) : polyhedron (affineSpan ℝ s : Set V3) :=
  affineSubspace_polyhedron _

theorem POLYHEDRON_INTER_AFFINE {s : Set V3} :
    polyhedron s ↔ ∃ F : Set (Set V3), F.Finite ∧
      s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F ∧
      ∀ h ∈ F, ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := by
  constructor
  · rintro ⟨F, hF, rfl, hFp⟩
    exact ⟨F, hF, Set.Subset.antisymm (fun x hx => ⟨subset_affineSpan ℝ _ hx, hx⟩)
      Set.inter_subset_right, hFp⟩
  · rintro ⟨F, hF, hs, hFp⟩
    rw [hs]
    exact POLYHEDRON_INTER (POLYHEDRON_AFFINE_HULL s)
      (POLYHEDRON_INTERS hF fun k hk => by
        obtain ⟨a, b, ha, rfl⟩ := hFp k hk
        exact POLYHEDRON_HALFSPACE_LE ha b)

theorem POLYHEDRON_INTER_AFFINE_MINIMAL {s : Set V3} :
    polyhedron s ↔ ∃ F : Set (Set V3), F.Finite ∧
      s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F ∧
      (∀ h ∈ F, ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}) ∧
      ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F' := by
  refine ⟨fun h => ?_, fun ⟨F, hF, hs, hFp, _⟩ => POLYHEDRON_INTER_AFFINE.2 ⟨F, hF, hs, hFp⟩⟩
  obtain ⟨F0, hF0, hs0, hF0p⟩ := POLYHEDRON_INTER_AFFINE.1 h
  set Swit : Set (Set (Set V3)) := {G | G.Finite ∧ s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ G ∧
    ∀ h ∈ G, ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}}
  have hWne : Swit.Nonempty := ⟨F0, hF0, hs0, hF0p⟩
  set F := Function.argminOn Set.ncard Swit hWne
  obtain ⟨hF, hs, hFp⟩ := Function.argminOn_mem Set.ncard Swit hWne
  refine ⟨F, hF, hs, hFp, fun F' hsub => Set.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩⟩
  · exact Set.subset_inter (subset_affineSpan ℝ s)
      (hs ▸ Set.inter_subset_right.trans (Set.sInter_subset_sInter hsub.1))
  · exact Function.not_lt_argminOn (f := Set.ncard) Swit
      (show F' ∈ Swit from ⟨hF.subset hsub.1, heq, fun h hk => hFp h (hsub.1 hk)⟩)
      (Set.ncard_lt_ncard hsub hF)

theorem RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ)
    (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F') :
    intrinsicInterior ℝ s = {x : V3 | x ∈ s ∧ ∀ h ∈ F, a h ⬝ᵥ x < b h} := by
  have : Finite F := hF
  ext x; constructor
  · intro hx
    obtain ⟨hxmem, ε, hε0, hball⟩ := mem_rint_iff.1 hx
    refine ⟨hxmem, fun h hk => ?_⟩
    obtain ⟨-, hh⟩ := hFprop h hk
    have hxA : a h ⬝ᵥ x ≤ b h := by have := (hs ▸ hxmem).2 h hk; rwa [hh] at this
    by_contra hcon
    have heq : a h ⬝ᵥ x = b h := le_antisymm hxA (not_lt.1 hcon)
    have hsdiff : F \ {h} ⊂ F := Set.sdiff_subset.ssubset_of_ne fun hEq => (hEq ▸ hk).2 rfl
    obtain ⟨-, z, ⟨hzaff, hzRest⟩, hzs⟩ := Set.ssubset_iff_exists.1 (hmin _ hsdiff)
    have hAz : b h < a h ⬝ᵥ z := by
      have hkz : z ∉ h := fun hzh => hzs (hs ▸ ⟨hzaff, fun i hi => by
        by_cases hih : i = h
        · exact hih ▸ hzh
        · exact hzRest i ⟨hi, hih⟩⟩)
      rw [hh] at hkz; exact not_le.1 hkz
    set t : ℝ := min (1 / 2) (ε / (2 * (‖z - x‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε0 (by positivity))
    have hwball : ‖x + t • (z - x) - x‖ < ε := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hK0 : 0 ≤ ε / (2 * (‖z - x‖ + 1)) := div_nonneg hε0.le (by positivity)
      calc t * ‖z - x‖ ≤ (ε / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ ≤ (ε / (2 * (‖z - x‖ + 1))) * (‖z - x‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hK0
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    have hw : x + t • (z - x) ∈ s :=
      hball ⟨hwball, affineSpan_lineq (subset_affineSpan ℝ s hxmem) (subset_affineSpan ℝ s hxmem)
        hzaff t⟩
    have hwA : a h ⬝ᵥ (x + t • (z - x)) ≤ b h := by have := (hs ▸ hw).2 h hk; rwa [hh] at this
    rw [dot_add, dot_smul, dot_sub, heq] at hwA
    nlinarith
  · rintro ⟨hxmem, hstrict⟩
    set O : Set V3 := ⋂ h : F, {y : V3 | a h ⬝ᵥ y < b h}
    have hOopen : IsOpen O := isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)) continuous_const
    obtain ⟨δ, hδ0, hballδ⟩ := Metric.isOpen_iff.1 hOopen x (Set.mem_iInter.2 fun h => hstrict h.val
      h.property)
    refine mem_rint_iff.2 ⟨hxmem, δ, hδ0, fun y hy => hs ▸ ⟨hy.2, fun i hi => ?_⟩⟩
    rw [(hFprop i hi).2]
    have hyi : a i ⬝ᵥ y < b i := Set.mem_iInter.1 (hballδ (Metric.mem_ball.2 hy.1)) ⟨i, hi⟩
    exact le_of_lt hyi

private theorem faceOf_supporting_eq {s : Set V3} (hs : Convex ℝ s) (a : V3) (c : ℝ)
    (hsub : ∀ x ∈ s, a ⬝ᵥ x ≤ c) :
    FaceOf (s ∩ {x : V3 | a ⬝ᵥ x = c}) s := by
  refine ⟨Set.inter_subset_left, ?_, ?_⟩
  · rintro p ⟨hps, hpP⟩ q ⟨hqs, hqP⟩ u v hu hv hab
    change a ⬝ᵥ p = c at hpP; change a ⬝ᵥ q = c at hqP
    refine ⟨hs hps hqs hu hv hab, ?_⟩
    change a ⬝ᵥ (u • p + v • q) = c
    rw [dot_add, dot_smul, dot_smul, hpP, hqP, ← add_mul, hab, one_mul]
  · rintro p q x hps hqs ⟨-, hxe⟩ ⟨u, v, hu0, hv0, huv, hxuv⟩
    have hpx : a ⬝ᵥ (u • p + v • q) = c := by
      have : a ⬝ᵥ x = c := hxe
      rwa [← hxuv] at this
    rw [dot_add, dot_smul, dot_smul] at hpx
    have hsum : u * (c - a ⬝ᵥ p) + v * (c - a ⬝ᵥ q) = 0 := by
      calc
        u * (c - a ⬝ᵥ p) + v * (c - a ⬝ᵥ q) =
            (u + v) * c - (u * (a ⬝ᵥ p) + v * (a ⬝ᵥ q)) := by ring
        _ = 0 := by rw [huv, one_mul, hpx, sub_self]
    have hp := hsub p hps; have hq := hsub q hqs
    refine ⟨⟨hps, ?_⟩, ⟨hqs, ?_⟩⟩
    · change a ⬝ᵥ p = c; by_contra hne
      linarith [mul_pos hu0 (sub_pos.2 (lt_of_le_of_ne hp hne)), mul_nonneg hv0.le (sub_nonneg.2
        hq)]
    · change a ⬝ᵥ q = c; by_contra hne
      linarith [mul_pos hv0 (sub_pos.2 (lt_of_le_of_ne hq hne)), mul_nonneg hu0.le (sub_nonneg.2
        hp)]

theorem FACE_OF_POLYHEDRON_SLICE {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (_hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (h : Set V3) (hk : h ∈ F) :
    FaceOf (s ∩ {x : V3 | a h ⬝ᵥ x = b h}) s :=
  faceOf_supporting_eq
    (POLYHEDRON_IMP_CONVEX (POLYHEDRON_INTER_AFFINE.2 ⟨F, hF, hs,
      fun k hk => ⟨a k, b k, (hFprop k hk).1, (hFprop k hk).2⟩⟩))
    (a h) (b h) (fun _ hx => by have := (hs ▸ hx).2 h hk; rwa [(hFprop h hk).2] at this)

theorem FACE_OF_AFF_DIM_LT {f s : Set V3} (hsc : Convex ℝ s) (hface : FaceOf f s)
    (hne : f ≠ s) : affDim f < affDim s := by
  by_cases hf : f = ∅
  · have hsne : s ≠ ∅ := fun h => hne (h ▸ hf)
    simp only [hf, affDim, hsne, ↓reduceIte]
    linarith [Nat.cast_nonneg (α := ℤ) (Module.finrank ℝ (vectorSpan ℝ s))]
  · have hfne : f.Nonempty := Set.ne_empty_iff_nonempty.1 hf
    have hsne : s.Nonempty := hfne.mono hface.1
    obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hsc hsne
    have hxf : x ∉ f := fun hmem => (Set.disjoint_left.1 (faceOf_disjoint_rinterior hface hne)) hmem
      hx
    by_contra hcon
    have hfeq : affDim f = affDim s := le_antisymm (affDim_mono hface.1 hfne) (not_lt.1 hcon)
    simp only [affDim, hf, hsne.ne_empty, ↓reduceIte, Nat.cast_inj] at hfeq
    have hveq : vectorSpan ℝ f = vectorSpan ℝ s :=
      Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hface.1) hfeq.symm.le
    obtain ⟨p, hp⟩ := hfne
    have heq : affineSpan ℝ f = affineSpan ℝ s :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (by rw [direction_affineSpan, direction_affineSpan, hveq])
        ⟨p, subset_affineSpan ℝ _ hp⟩ (affineSpan_mono ℝ hface.1)
    obtain ⟨hxmem, -, -, -⟩ := mem_rint_iff.1 hx
    exact hxf (faceOf_eq_affineInter hsc hface ⟨heq ▸ subset_affineSpan ℝ s hxmem, hxmem⟩)

end Kepler.Text
end

/-! ### Section: `FacetsExposed` -/
section
/-! Minimal halfspace slicing, facets/faces, extreme points, and cones (`polytope.ml`,
`polyhedron.hl`). -/

namespace Kepler.Text

open Kepler.Geom Set PolytopeInternal

/-! ## #12a Slice kit for the minimal halfspace representation -/

private theorem convex_of_minrep {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h}) :
    Convex ℝ s :=
  POLYHEDRON_IMP_CONVEX (POLYHEDRON_INTER_AFFINE.2 ⟨F, hF, hs,
    fun k hk => ⟨a k, b k, (hFprop k hk).1, (hFprop k hk).2⟩⟩)

private theorem isOpen_lt_dot_or (v : V3) (c : ℝ) (P : Prop) :
    IsOpen {y : V3 | v ⬝ᵥ y < c ∨ P} := by
  by_cases hP : P
  · rw [show {y : V3 | v ⬝ᵥ y < c ∨ P} = univ by ext y; simp [hP]]
    exact isOpen_univ
  · rw [show {y : V3 | v ⬝ᵥ y < c ∨ P} = {y : V3 | v ⬝ᵥ y < c} by ext y; simp [hP]]
    exact isOpen_lt (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)) continuous_const

private theorem mem_hF_le {F : Set (Set V3)} {a : Set V3 → V3} {b : Set V3 → ℝ}
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    {j : Set V3} (hjF : j ∈ F) {x : V3} (hx : x ∈ j) : a j ⬝ᵥ x ≤ b j := by
  rwa [(hFprop j hjF).2] at hx

private theorem tight_constraint_of_face {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    {c : Set V3} (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    ∃ x ∈ intrinsicInterior ℝ c, ∃ j ∈ F,
      x ∈ c ∧ x ∈ s ∧ a j ⬝ᵥ x = b j := by
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hcf.2.1 (Set.ne_empty_iff_nonempty.1 hcne)
  have hxc : x ∈ c := (mem_rint_iff.1 hx).1
  have hxs : x ∈ s := hcf.1 hxc
  have hxnot : x ∉ intrinsicInterior ℝ s :=
    Set.disjoint_left.1 (faceOf_disjoint_rinterior hcf hcs) hxc
  obtain ⟨j, hjF, hj⟩ : ∃ i ∈ F, ¬a i ⬝ᵥ x < b i := by
    by_contra hcon; push Not at hcon; exact hxnot (hrie ▸ ⟨hxs, hcon⟩)
  have hxj : a j ⬝ᵥ x ≤ b j := mem_hF_le hFprop hjF (Set.mem_sInter.1 (hs ▸ hxs).2 j hjF)
  exact ⟨x, hx, j, hjF, hxc, hxs, le_antisymm hxj (not_lt.1 hj)⟩

/-- For each constraint `h` of an irredundant representation there are points
of `s` strictly on both sides of the hyperplane `{a h ⬝ᵥ x = b h}`. -/
private theorem slice_sides {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    ∃ x z : V3, x ∈ s ∧ (∀ i ∈ F, a i ⬝ᵥ x < b i) ∧
      z ∈ (affineSpan ℝ s : Set V3) ∩ ⋂₀ (F \ {h}) ∧
      a h ⬝ᵥ x < b h ∧ b h < a h ⬝ᵥ z := by
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior
    (convex_of_minrep a b hF hs hFprop) (Set.ne_empty_iff_nonempty.1 hsne)
  rw [hrie] at hx
  have hsdiff : F \ {h} ⊂ F :=
    Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, fun hEq => (hEq ▸ hh).2 rfl⟩
  obtain ⟨-, z, hzT, hzs⟩ := Set.ssubset_iff_exists.1 (hmin _ hsdiff)
  have hzF : z ∉ ⋂₀ F := fun hz' => hzs (hs.symm ▸ ⟨hzT.1, hz'⟩)
  obtain ⟨i, hiF, hzi⟩ : ∃ i ∈ F, z ∉ i := by
    by_contra hcon; push Not at hcon; exact hzF (Set.mem_sInter.2 hcon)
  have hih : i = h := by
    by_contra hne; exact hzi (Set.mem_sInter.1 hzT.2 i ⟨hiF, hne⟩)
  have hzA : b h < a h ⬝ᵥ z := by
    have hkz : z ∉ h := hih ▸ hzi
    rw [(hFprop h hh).2] at hkz; exact not_le.1 hkz
  exact ⟨x, z, hx.1, hx.2, hzT, hx.2 h hh, hzA⟩

/-- The crossing point: `h` is tight and all other constraints are strict. -/
private theorem slice_cross {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    ∃ x : V3, x ∈ s ∧ a h ⬝ᵥ x = b h ∧
      (∀ i ∈ F, i ≠ h → a i ⬝ᵥ x < b i) ∧ x ∈ (affineSpan ℝ s : Set V3) := by
  obtain ⟨p, z, hps, hpstrict, hzs, hpl, hzg⟩ :=
    slice_sides a b hF hs hFprop hmin hsne h hh
  have hpaff : p ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hps
  set t := (b h - a h ⬝ᵥ p) / (a h ⬝ᵥ z - a h ⬝ᵥ p)
  have htp : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have htden : t * (a h ⬝ᵥ z - a h ⬝ᵥ p) = b h - a h ⬝ᵥ p := div_mul_cancel₀ _ (by linarith)
  have hqdot : ∀ w : V3, w ⬝ᵥ (p + t • (z - p)) = w ⬝ᵥ p + t * (w ⬝ᵥ z - w ⬝ᵥ p) := fun w => by
    rw [dot_add, dot_smul, dot_sub]
  have hqeq : a h ⬝ᵥ (p + t • (z - p)) = b h := by
    rw [hqdot]; linarith
  have hqlt : ∀ i ∈ F, i ≠ h → a i ⬝ᵥ (p + t • (z - p)) < b i := fun i hi hih => by
    have hiz : a i ⬝ᵥ z ≤ b i := mem_hF_le hFprop hi (Set.mem_sInter.1 hzs.2 i ⟨hi, hih⟩)
    rw [hqdot]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hiz (a i ⬝ᵥ p)) htp.le
    have := mul_lt_mul_of_pos_right ht1 (sub_pos.2 (hpstrict i hi))
    linarith
  have hqaff : p + t • (z - p) ∈ (affineSpan ℝ s : Set V3) := affineSpan_lineq hpaff hpaff hzs.1 t
  refine ⟨p + t • (z - p), ?_, hqeq, hqlt, hqaff⟩
  rw [hs]; refine ⟨hqaff, fun i hi => ?_⟩
  rw [(hFprop i hi).2]
  by_cases hih : i = h
  · exact le_of_eq (hih ▸ hqeq)
  · exact le_of_lt (hqlt i hi hih)

/-- The span of a nonempty hyperplane slice of `s` is the direction of `s`
killed by the slice's normal vector. -/
private theorem vectorSpan_slice {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    vectorSpan ℝ (s ∩ {x : V3 | a h ⬝ᵥ x = b h})
      = vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h)) := by
  classical
  obtain ⟨x0, hx0s, hx0eq, hx0st, hx0aff⟩ := slice_cross a b hF hs hFprop hmin hsne h hh
  have : Finite F := hF
  refine le_antisymm (le_inf (vectorSpan_mono ℝ Set.inter_subset_left) ?_) ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change dotRight (a h) (p - q) = 0
    rw [LinearMap.map_sub]; exact sub_eq_zero.2 (hp.2.trans hq.2.symm)
  · intro w hw
    obtain ⟨hwW, hwK⟩ := Submodule.mem_inf.1 hw
    have hwK'' : a h ⬝ᵥ w = 0 := LinearMap.mem_ker.1 hwK
    set O : Set V3 := ⋂ i : F, {y : V3 | a i.val ⬝ᵥ y < b i.val ∨ i.val = h}
    have hOopen : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt_dot_or _ _ _
    have hx0O : x0 ∈ O := Set.mem_iInter.2 fun i =>
      if hih : i.val = h then Or.inr hih else Or.inl (hx0st i.val i.property hih)
    obtain ⟨ε, hε0, hballO⟩ := Metric.isOpen_iff.1 hOopen x0 hx0O
    set t := ε / (2 * (‖w‖ + 1))
    have ht0 : 0 < t := div_pos hε0 (by positivity)
    have htball : dist (x0 + t • w) x0 < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 : t * ‖w‖ ≤ t * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h2 : t * (‖w‖ + 1) = ε / 2 := by dsimp only [t]; field_simp
      linarith
    have hqA : x0 + t • w ∈ (affineSpan ℝ s : Set V3) := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (direction_affineSpan ℝ s ▸ hwW)) hx0aff
    have hqH : a h ⬝ᵥ (x0 + t • w) = b h := by
      rw [dot_add, dot_smul, hx0eq, hwK'', mul_zero, add_zero]
    have hqs : x0 + t • w ∈ s := by
      rw [hs]; refine ⟨hqA, Set.mem_sInter.2 fun i hi => ?_⟩
      rw [(hFprop i hi).2]
      by_cases hih : i = h
      · exact le_of_eq (hih ▸ hqH)
      · exact le_of_lt ((Set.mem_iInter.1 (hballO htball) ⟨i, hi⟩).resolve_right hih)
    have hgen : (x0 + t • w - x0 : V3) ∈ vectorSpan ℝ (s ∩ {y : V3 | a h ⬝ᵥ y = b h}) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨x0 + t • w, ⟨hqs, hqH⟩, x0, ⟨hx0s, hx0eq⟩, rfl⟩)
    have hscale : w = t⁻¹ • (x0 + t • w - x0) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ ht0.ne']
    rw [hscale]; exact Submodule.smul_mem _ _ hgen

/-- Codimension-one property: the hyperplane slice has affine dimension `affDim s - 1`. -/
private theorem affDim_slice {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    affDim (s ∩ {x : V3 | a h ⬝ᵥ x = b h}) = affDim s - 1 := by
  classical
  obtain ⟨x0, hx0s, hx0eq, -, -⟩ := slice_cross a b hF hs hFprop hmin hsne h hh
  have hune : s ∩ {x : V3 | a h ⬝ᵥ x = b h} ≠ ∅ :=
    Set.ne_empty_iff_nonempty.2 ⟨x0, hx0s, hx0eq⟩
  obtain ⟨p, z, hps, -, hzs, hpl, hzg⟩ := slice_sides a b hF hs hFprop hmin hsne h hh
  have hwW : z - p ∈ vectorSpan ℝ s :=
    direction_affineSpan ℝ s ▸ AffineSubspace.vsub_mem_direction hzs.1 (subset_affineSpan ℝ s hps)
  have hwne : dotRight (a h) (z - p) ≠ 0 := by
    change a h ⬝ᵥ (z - p) ≠ 0; rw [dot_sub]; linarith
  have hzp : (z - p : V3) ≠ 0 := fun hc => hwne (by simp [hc])
  have hsup : (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) ⊔ (ℝ ∙ (z - p)) =
      vectorSpan ℝ s := by
    refine le_antisymm (sup_le inf_le_left (Submodule.span_le.2 (Set.singleton_subset_iff.2 hwW)))
      ?_
    intro v hv
    set c := dotRight (a h) v / dotRight (a h) (z - p)
    refine Submodule.mem_sup.2 ⟨v - c • (z - p), ⟨Submodule.sub_mem _ hv (Submodule.smul_mem _ _
      hwW), ?_⟩,
      c • (z - p), Submodule.mem_span_singleton.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub, LinearMap.map_smul, smul_eq_mul]
    dsimp only [c]; field_simp; ring
  have hinf : (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) ⊓ (ℝ ∙ (z - p)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨⟨-, hvK⟩, hvS⟩ := hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvS
    have hker : c * dotRight (a h) (z - p) = 0 := by simpa using LinearMap.mem_ker.1 hvK
    rw [(mul_eq_zero.1 hker).resolve_right hwne, zero_smul]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) (ℝ ∙ (z - p))
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hzp] at h1
  rw [affDim_ne_empty hune, affDim_ne_empty hsne]
  rw [vectorSpan_slice a b hF hs hFprop hmin hsne h hh]
  omega

/-! ## #13 FACET_OF_POLYHEDRON_EXPLICIT (HOL polytope.ml:4718) -/

/-- HOL `FACET_OF_POLYHEDRON_EXPLICIT`: for a polyhedron given by an
irredundant halfspace representation, the facets are exactly the hyperplane
slices cut out by single constraints of the representation. -/
theorem FACET_OF_POLYHEDRON_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (c : Set V3) :
    FacetOf c s ↔ ∃ h, h ∈ F ∧ c = s ∩ {x : V3 | a h ⬝ᵥ x = b h} := by
  classical
  constructor
  · rintro ⟨hface, hcne, hcdim⟩
    by_cases hse : s = ∅
    · exact absurd (faceOf_empty.1 (hse ▸ hface)) hcne
    have hconv := convex_of_minrep a b hF hs hFprop
    have hcs : c ≠ s := fun heq => by rw [heq] at hcdim; omega
    obtain ⟨x, hx, j, hjF, hxc, hxs, hjeq⟩ :=
      tight_constraint_of_face a b hF hs hFprop hmin hface hcne hcs
    have hcu : c ⊆ s ∩ {y : V3 | a j ⬝ᵥ y = b j} :=
      subset_of_faceOf (FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin j hjF)
        hface.1 (Set.not_disjoint_iff.2 ⟨x, ⟨hxs, hjeq⟩, hx⟩)
    have hun : s ∩ {y : V3 | a j ⬝ᵥ y = b j} ≠ ∅ :=
      Set.ne_empty_iff_nonempty.2 ⟨x, hxs, hjeq⟩
    have hfeq2 : Module.finrank ℝ (vectorSpan ℝ c) =
        Module.finrank ℝ (vectorSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j})) := by
      have h1 : affDim c = affDim (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
        hcdim.trans (affDim_slice a b hF hs hFprop hmin hse j hjF).symm
      rw [affDim_ne_empty hcne, affDim_ne_empty hun] at h1
      exact_mod_cast h1
    have hveq : vectorSpan ℝ c = vectorSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
      Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hcu) hfeq2.symm.le
    have heq2 : affineSpan ℝ c = affineSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (by rw [direction_affineSpan, direction_affineSpan, hveq])
        ⟨x, subset_affineSpan ℝ _ hxc⟩ (affineSpan_mono ℝ hcu)
    exact ⟨j, hjF, subset_antisymm hcu fun y hy =>
      faceOf_eq_affineInter hconv hface ⟨heq2 ▸ subset_affineSpan ℝ _ hy, hy.1⟩⟩
  · rintro ⟨j, hjF, rfl⟩
    by_cases hse : s = ∅
    · exfalso
      have hne0 : (∅ : Set (Set V3)) ⊂ F :=
        Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, fun h => Set.notMem_empty j (h ▸ hjF)⟩
      obtain ⟨-, w, hwT, -⟩ := Set.ssubset_iff_exists.1 (hmin _ hne0)
      rw [hse, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hwT
      exact hwT.1
    obtain ⟨x0, hx0s, hx0eq, -, -⟩ := slice_cross a b hF hs hFprop hmin hse j hjF
    exact ⟨FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin j hjF,
      Set.ne_empty_iff_nonempty.2 ⟨x0, hx0s, hx0eq⟩,
      affDim_slice a b hF hs hFprop hmin hse j hjF⟩

/-! ## #14 FACE_OF_POLYHEDRON_SUBSET_EXPLICIT kit -/

/-- The affine span of a set inside a hyperplane stays inside the hyperplane. -/
private theorem affineSpan_subset_hyperplane {t : Set V3} {a : V3} {b : ℝ}
    (hsub : t ⊆ {x : V3 | a ⬝ᵥ x = b}) (p : V3) (hp : a ⬝ᵥ p = b) :
    (affineSpan ℝ t : Set V3) ⊆ {x : V3 | a ⬝ᵥ x = b} := by
  have hT : affineSpan ℝ t ≤ AffineSubspace.mk' p (LinearMap.ker (dotRight a)) :=
    affineSpan_le.2 fun q hq => by
      refine SetLike.mem_coe.2 (AffineSubspace.mem_mk'.2 ?_)
      rw [vsub_eq_sub, LinearMap.mem_ker, LinearMap.map_sub]
      exact sub_eq_zero.2 ((hsub hq).trans hp.symm)
  intro q hq
  have h1 : a ⬝ᵥ (q - p) = 0 := AffineSubspace.mem_mk'.1 (hT hq)
  rw [dot_sub] at h1; change a ⬝ᵥ q = b; linarith

/-- The intersection of a finite nonempty family of faces of `s` is a face. -/
private theorem faceOf_sInter {s : Set V3} :
    ∀ G : Set (Set V3), G.Finite → (∀ u ∈ G, FaceOf u s) → G.Nonempty →
      FaceOf (⋂₀ G) s := by
  intro G hG
  refine Set.Finite.induction_on (motive := fun G _ => (∀ u ∈ G, FaceOf u s) → G.Nonempty →
      FaceOf (⋂₀ G) s) G hG (fun _ hne => absurd hne (by simp)) ?_
  intro u G' _ _ ih hmem _
  rw [Set.sInter_insert]
  by_cases hG'e : G' = ∅
  · subst hG'e; rw [Set.sInter_empty, Set.inter_univ]; exact hmem u (Set.mem_insert u ∅)
  · exact faceOf_inter (hmem u (Set.mem_insert u G'))
      (ih (fun v hv => hmem v (Set.mem_insert_of_mem _ hv)) (Set.ne_empty_iff_nonempty.1 hG'e))

/-- HOL `FACE_OF_POLYHEDRON_EXPLICIT` (polytope.ml:5065): every nonempty
proper face of `s` is the intersection of the hyperplane slices (from the
irredundant representation) that contain it. -/
theorem FACE_OF_POLYHEDRON_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    {c : Set V3} (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    c = ⋂₀ {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
      c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}} := by
  classical
  have : Finite F := hF
  obtain ⟨x, hx, j, hjF, hxc, hxs, hjeq⟩ :=
    tight_constraint_of_face a b hF hs hFprop hmin hcf hcne hcs
  set I : Set (Set V3) := {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
    c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}
  set I' : Set (Set V3) := {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
    x ∈ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}
  have hIne : I'.Nonempty := ⟨_, j, hjF, rfl, hxs, hjeq⟩
  have hII' : I = I' := Set.ext fun u => by
    constructor
    · rintro ⟨h, hHF, rfl, hcsub⟩; exact ⟨h, hHF, rfl, hcsub hxc⟩
    · rintro ⟨h, hHF, rfl, hxT⟩
      exact ⟨h, hHF, rfl,
        subset_of_faceOf (FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin h hHF)
          hcf.1 (Set.not_disjoint_iff.2 ⟨x, hxT, hx⟩)⟩
  have hIfin : I'.Finite :=
    (hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset
      (by rintro _ ⟨h, hHF, rfl, -⟩; exact ⟨h, hHF, rfl⟩)
  have hfaceI : FaceOf (⋂₀ I') s := faceOf_sInter I' hIfin
    (by rintro _ ⟨h, hHF, rfl, -⟩; exact FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin h hHF) hIne
  have hxmI' : x ∈ ⋂₀ I' := by rintro _ ⟨_, _, rfl, hxT⟩; exact hxT
  set O : Set V3 := ⋂ i : F, {p : V3 | a i.val ⬝ᵥ p < b i.val ∨ a i.val ⬝ᵥ x = b i.val}
  have hOopen : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt_dot_or _ _ _
  have hxO : x ∈ O := Set.mem_iInter.2 fun i =>
    if hih : a i.val ⬝ᵥ x = b i.val then Or.inr hih
    else Or.inl (lt_of_le_of_ne (mem_hF_le hFprop i.property (Set.mem_sInter.1 (hs ▸
        hxs).2 i.val i.property)) hih)
  obtain ⟨ε', hε0', hballO⟩ := Metric.isOpen_iff.1 hOopen x hxO
  have hxmI'rint : x ∈ intrinsicInterior ℝ (⋂₀ I') := by
    refine mem_rint_iff.2 ⟨hxmI', ε', hε0', fun y ⟨hyb, hyaff⟩ => ?_⟩
    have hyH : ∀ i ∈ F, a i ⬝ᵥ x = b i → a i ⬝ᵥ y = b i := fun i hiF hiEq =>
      affineSpan_subset_hyperplane Set.inter_subset_right x hiEq
        (affineSpan_mono ℝ (Set.sInter_subset_of_mem (S := I') ⟨i, hiF, rfl, hxs, hiEq⟩) hyaff)
    obtain ⟨v, hvI'⟩ := hIne
    have hvs : v ⊆ s := by obtain ⟨_, _, rfl, -⟩ := hvI'; exact Set.inter_subset_left
    have hyA : y ∈ (affineSpan ℝ s : Set V3) :=
      affineSpan_mono ℝ ((Set.sInter_subset_of_mem hvI').trans hvs) hyaff
    have hyF : y ∈ ⋂₀ F := Set.mem_sInter.2 fun i hiF => by
      rw [(hFprop i hiF).2]
      rcases Set.mem_iInter.1 (hballO hyb) ⟨i, hiF⟩ with h1 | h2
      · exact h1.le
      · exact (hyH i hiF h2).le
    rintro u ⟨h, hHF, rfl, hxT⟩
    exact ⟨hs.symm ▸ ⟨hyA, hyF⟩, hyH h hHF hxT.2⟩
  refine subset_antisymm (by rintro y hy _ ⟨_, _, rfl, hcsub⟩; exact hcsub hy) ?_
  rw [hII']
  exact (faceOf_eq hcf hfaceI (Set.not_disjoint_iff.2 ⟨x, hx, hxmI'rint⟩)).symm.subset

/-- Skolemized minimal halfspace representation of a polyhedron. -/
private theorem minrep_skolem {s : Set V3} (hsp : polyhedron s) :
    ∃ F : Set (Set V3), F.Finite ∧ s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F ∧
      ∃ a : Set V3 → V3, ∃ b : Set V3 → ℝ,
        (∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h}) ∧
        ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F' := by
  classical
  obtain ⟨F, hF, hs, hFprop, hmin⟩ := POLYHEDRON_INTER_AFFINE_MINIMAL.1 hsp
  have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ,
      h ∈ F → a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := fun h => by
    by_cases hh : h ∈ F
    · obtain ⟨a, b, ha, hb⟩ := hFprop h hh; exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨0, 0, fun hF0 => absurd hF0 hh⟩
  choose a b ha hb using hsk
  exact ⟨F, hF, hs, a, b, fun h hh => ⟨ha h hh, hb h hh⟩, hmin⟩

/-- HOL `RELATIVE_INTERIOR_OF_POLYHEDRON` (polytope.ml:5359): the relative
interior of a polyhedron is the polyhedron minus its facets. -/
theorem RELATIVE_INTERIOR_OF_POLYHEDRON {s : Set V3} (hsp : polyhedron s) :
    intrinsicInterior ℝ s = s \ ⋃₀ {f : Set V3 | FacetOf f s} := by
  classical
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  refine Set.ext fun x => ⟨fun hxmem => ?_, fun ⟨hxS, hxnof⟩ => ?_⟩
  · rw [hrie] at hxmem
    refine ⟨hxmem.1, fun hcon => ?_⟩
    obtain ⟨f, hf, hxf⟩ := Set.mem_sUnion.1 hcon
    obtain ⟨j, hjF, rfl⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin f).1 hf
    exact (hxmem.2 j hjF).ne hxf.2
  · rw [hrie]
    refine ⟨hxS, fun i hiF => ?_⟩
    by_contra hcon
    have hxle : a i ⬝ᵥ x ≤ b i := mem_hF_le hFprop hiF (Set.mem_sInter.1 (hs ▸ hxS).2 i hiF)
    have hfacet := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin _).2 ⟨i, hiF, rfl⟩
    exact hxnof (Set.mem_sUnion.2 ⟨_, hfacet, hxS, le_antisymm hxle (not_lt.1 hcon)⟩)

/-! ## #9-ALT RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT -/

/-! ## #18 FACE_OF_POLYHEDRON_SUBSET_FACET (S3) -/

/-! ## #19 Finiteness of faces, facets and extreme points (S3) -/

/-- HOL `FINITE_POLYHEDRON_FACETS` (polytope.ml:157): a polyhedron has finitely many facets. -/
theorem FINITE_POLYHEDRON_FACETS {s : Set V3} (hsp : polyhedron s) :
    {f : Set V3 | FacetOf f s}.Finite := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  refine (hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset fun f hf => ?_
  obtain ⟨j, hjF, rfl⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin f).1 hf
  exact ⟨j, hjF, rfl⟩

/-- HOL `FINITE_POLYHEDRON_FACES` (polytope.ml:121): a polyhedron has finitely many faces. -/
theorem FINITE_POLYHEDRON_FACES {s : Set V3} (hsp : polyhedron s) :
    {f : Set V3 | FaceOf f s}.Finite := by
  classical
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  have hfin : ((fun T => ⋂₀ {u : Set V3 | ∃ h ∈ T, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h}}) ''
      {T | T ⊆ F}).Finite := hF.powerset.image _
  refine ((hfin.insert ∅).insert s).subset fun c hc => ?_
  by_cases hc0 : c = ∅; · exact Or.inr (Or.inl hc0)
  by_cases hcs : c = s; · exact Or.inl hcs
  refine Or.inr (Or.inr ⟨{h ∈ F | c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}, fun _ hh => hh.1, ?_⟩)
  exact (congrArg Set.sInter (Set.ext fun _ => by
      constructor
      · rintro ⟨h, ⟨hFh, hcsub⟩, rfl⟩; exact ⟨h, hFh, rfl, hcsub⟩
      · rintro ⟨h, hFh, rfl, hcsub⟩; exact ⟨h, ⟨hFh, hcsub⟩, rfl⟩)).trans
    (FACE_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin hc hc0 hcs).symm

/-! ## #20 Exposed faces (S3) -/

/-- HOL `FACE_OF_POLYHEDRON_POLYHEDRON` (polytope.ml:103): a face of a polyhedron is a polyhedron.
-/
theorem FACE_OF_POLYHEDRON_POLYHEDRON {s : Set V3} (hsp : polyhedron s) {c : Set V3}
    (hcf : FaceOf c s) : polyhedron c := by
  by_cases hc0 : c = ∅; · exact hc0 ▸ POLYHEDRON_EMPTY
  by_cases hcs : c = s; · exact hcs ▸ hsp
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  rw [FACE_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin hcf hc0 hcs]
  exact POLYHEDRON_INTERS
    ((hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset
      (by rintro _ ⟨h, hFh, rfl, -⟩; exact ⟨h, hFh, rfl⟩))
    (by rintro _ ⟨h, hFh, rfl, -⟩; exact POLYHEDRON_INTER hsp (POLYHEDRON_HYPERPLANE (hFprop h
      hFh).1 (b h)))

/-! ## #21 Existence of extreme points (S3) -/

/-! ## #22 Segment family (S3) -/

private theorem leftEndpoint_extreme (a b : V3) :
    a ∈ Set.extremePoints ℝ (segment ℝ a b) := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨left_mem_segment ℝ a b, fun y ⟨l₁, m₁, hl₁, hm₁, hlm₁, hye⟩
      z ⟨l₂, m₂, hl₂, hm₂, hlm₂, hze⟩ ⟨l, m, hl, hm, hlm, hxe⟩ => ?_⟩
  by_cases hab : a = b
  · left; rw [hab] at hye ⊢; rw [← add_smul, hlm₁, one_smul] at hye; exact hye.symm
  rcases hl.eq_or_lt with rfl | hl0
  · right; rw [zero_smul, zero_add] at hxe; rw [show m = 1 by linarith, one_smul] at hxe; exact hxe
  have hB : (l * m₁ + m * m₂) • (b - a) = 0 := by
    have hxeq : (l * l₁ + m * l₂) • a + (l * m₁ + m * m₂) • b = a := by
      linear_combination (norm := module) hxe + l • hye + m • hze
    have hA' : l * l₁ + m * l₂ = 1 - (l * m₁ + m * m₂) := by nlinarith
    rw [hA'] at hxeq; linear_combination (norm := module) hxeq
  have hB0 : l * m₁ + m * m₂ = 0 :=
    (smul_eq_zero.1 hB).resolve_right (sub_ne_zero.2 (Ne.symm hab))
  have hmul : l * m₁ = 0 := by
    nlinarith [mul_nonneg hl0.le hm₁, mul_nonneg hm hm₂]
  have hm₁0 : m₁ = 0 := (mul_eq_zero.1 hmul).resolve_left hl0.ne'
  left; rw [← hye, hm₁0, zero_smul, add_zero, show l₁ = 1 by linarith, one_smul]

/-- HOL `EXTREME_POINT_OF_SEGMENT` (polytope1.ml:1865). -/
theorem EXTREME_POINT_OF_SEGMENT (a b x : V3) :
    x ∈ Set.extremePoints ℝ (segment ℝ a b) ↔ x = a ∨ x = b := by
  constructor
  · intro hx
    obtain ⟨⟨l, m, hl, hm, hlm, hxe⟩, hcond⟩ := mem_extremePoints_iff_forall_segment.1 hx
    rcases hl.eq_or_lt with rfl | hl0
    · right; rw [← hxe, zero_smul, zero_add, show m = 1 by linarith, one_smul]
    rcases hm.eq_or_lt with rfl | hm0
    · left; rw [← hxe, zero_smul, add_zero, show l = 1 by linarith, one_smul]
    exact (hcond a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)
      ⟨l, m, hl0.le, hm0.le, hlm, hxe⟩).imp Eq.symm Eq.symm
  · rintro (h | h)
    · rw [h]; exact leftEndpoint_extreme a b
    · rw [h, segment_symm]; exact leftEndpoint_extreme b a

/-! ## #23 Polytope basics (S3) -/

/-- HOL `polytope` (polytope1.ml): a polytope is the convex hull of a finite set. -/
def polytope (s : Set V3) : Prop :=
  ∃ F : Set V3, F.Finite ∧ convexHull ℝ F = s

/-- HOL `POLYTOPE_IMP_COMPACT`. -/
theorem POLYTOPE_IMP_COMPACT {s : Set V3} (h : polytope s) : IsCompact s := by
  obtain ⟨F, hF, rfl⟩ := h; exact hF.isCompact_convexHull ℝ

/-! ## #24 Collinear faces of a polyhedron (S3) -/

/-! ## #25 Cones `aff_ge {z} s` over a convex hull (S3) -/

end Kepler.Text
end
