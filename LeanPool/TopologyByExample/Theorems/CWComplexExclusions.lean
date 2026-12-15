/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.EckmannHilton
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExclusionsV3
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Core exclusion theorems for connected CW-complexes

This file proves the foundational exclusion and structural theorems for the connected CW-complexes
study, spanning four interacting areas:

1. **Homotopy, fundamental group, H-spaces, and covering spaces:**
   * `contractible_simplyConnected`, `contractible_aspherical`, `contractible_acyclic`,
     `contractible_rationallyAcyclic`.
   * `simplyConnected_abelianFundamentalGroup`, `simplyConnected_finiteFundamentalGroup`,
     `simplyConnected_finitelyGeneratedFundamentalGroup`,
     `simplyConnected_torsionFreeFundamentalGroup`.
   * `finiteFundamentalGroup_finitelyGeneratedFundamentalGroup`,
     `pathConnected_finite_torsionFree_simplyConnected`.
   * `admitsTopologicalGroupStructure_admitsHSpaceStructure`,
     `admitsHSpaceStructure_abelianFundamentalGroup` (Eckmann–Hilton),
     `admitsHSpaceStructure_nonempty`.
   * `coveringHomotopyGroupEquiv` and `isCoveringMap_aspherical_of_aspherical`.
2. **Singular homology and Euler characteristic:**
   * `acyclic_trivialFirstHomology`, `acyclic_torsionFreeHomology`,
     `acyclic_finitelyGeneratedHomology`, `acyclic_rationallyAcyclic` (via clearing denominators
     in rational singular chains).
   * `rationallyAcyclic_not_eulerCharacteristicZero`, `acyclic_connected`,
     `rationallyAcyclic_connected`.
   * Complete subsingleton collapses (`empty-space` vs `one-point-space`).
3. **Point-set CW-complex theory:**
   * `cw_t2`, `cw_locallyPathConnected`, `cw_locallyConnected`, `cw_connected_pathPreconnected`.
   * `cw_isCompact_finite_openCells`, `cw_compact_finiteCells`, `cw_compact_locallyCompact`,
     `cw_compact_separable`, `cw_compact_finiteDimensional`.
   * `cw_locallyCompact_compactOpenHomeoGroup` (via Arens's theorem),
     `cw_connected_locallyCompact_separable`,
     `cw_connected_locallyCompact_noncompact_not_fixedPointProperty` (via Polish spaces).
4. **Top-cell openness, rigidity, and homogeneity:**
   * `cw_coveringDimLe_isEmpty_cell_gt` (via Brouwer covering dimension of cubes),
     `cw_openCell_isOpen_of_maxDim`.
   * `cw_connected_finiteDimensional_not_subsingleton_not_rigid`.
   * `cw_finiteDimensional_homogeneous_locallyCompact`,
     `cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology Metric
open scoped unitInterval HSpaces

namespace TopologyByExample.CWComplexes

universe u v

/-! ### Part 1: Pure homotopy, fundamental group, H-spaces, and covering spaces -/

section HomotopyExclusions

variable {X : Type u} [TopologicalSpace X]

/-- Every contractible space is simply connected. -/
theorem contractible_simplyConnected [ContractibleSpace X] : SimplyConnectedSpace X :=
  SimplyConnectedSpace.ofContractible X

/-- Every simply connected space is connected (`PreconnectedSpace`). -/
theorem simplyConnected_connected [SimplyConnectedSpace X] : PreconnectedSpace X :=
  inferInstance

/-- Every simply connected space is path-connected (`PathPreconnectedSpace`). -/
theorem simplyConnected_pathPreconnected [SimplyConnectedSpace X] : PathPreconnectedSpace X :=
  ⟨PathConnectedSpace.joined⟩

/-- Every simply connected space has abelian fundamental group. -/
theorem simplyConnected_abelianFundamentalGroup [SimplyConnectedSpace X] :
    AbelianFundamentalGroupSpace X := by
  refine ⟨fun x a b ↦ ?_⟩
  have hsub : Subsingleton (FundamentalGroup X x) := by
    refine ⟨fun p q ↦ ?_⟩
    rcases p with ⟨p⟩; rcases q with ⟨q⟩
    congr 1
    refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ Quotient.sound
      (SimplyConnectedSpace.paths_homotopic γ₁ γ₂)
  exact Subsingleton.elim _ _

/-- Every simply connected space has finite fundamental group. -/
theorem simplyConnected_finiteFundamentalGroup [SimplyConnectedSpace X] :
    FiniteFundamentalGroupSpace X := by
  refine ⟨fun x ↦ ?_⟩
  have : Subsingleton (FundamentalGroup X x) := by
    refine ⟨fun p q ↦ ?_⟩
    rcases p with ⟨p⟩; rcases q with ⟨q⟩
    congr 1
    refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ Quotient.sound
      (SimplyConnectedSpace.paths_homotopic γ₁ γ₂)
  exact Finite.of_subsingleton

/-- Every finite group is finitely generated. -/
private theorem group_fg_of_finite {G : Type*} [Group G] [Finite G] : Group.FG G := by
  let := Fintype.ofFinite G
  exact ⟨⟨Finset.univ, by ext g; simp⟩⟩

/-- Every simply connected space has finitely generated fundamental group. -/
theorem simplyConnected_finitelyGeneratedFundamentalGroup [SimplyConnectedSpace X] :
    FinitelyGeneratedFundamentalGroupSpace X := by
  have := simplyConnected_finiteFundamentalGroup (X := X)
  exact ⟨fun x ↦ @group_fg_of_finite _ _ (this.out x)⟩

/-- Every simply connected space has torsion-free fundamental group. -/
theorem simplyConnected_torsionFreeFundamentalGroup [SimplyConnectedSpace X] :
    TorsionFreeFundamentalGroupSpace X := by
  refine ⟨fun x g _ _ _ ↦ ?_⟩
  rcases g with ⟨p⟩
  change End.of p = End.of ⟦Path.refl x⟧
  congr 1
  refine Quotient.inductionOn p fun γ ↦ Quotient.sound
    (SimplyConnectedSpace.paths_homotopic γ (Path.refl x))

/-- Every space with finite fundamental group has finitely generated fundamental group. -/
theorem finiteFundamentalGroup_finitelyGeneratedFundamentalGroup
    [h : FiniteFundamentalGroupSpace X] : FinitelyGeneratedFundamentalGroupSpace X :=
  ⟨fun x ↦ @group_fg_of_finite _ _ (h.out x)⟩

/-- A path-connected space whose fundamental group is both finite and torsion-free is simply
connected. -/
theorem pathConnected_finite_torsionFree_simplyConnected [PathConnectedSpace X]
    [hfin : FiniteFundamentalGroupSpace X] [htf : TorsionFreeFundamentalGroupSpace X] :
    SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ ↦ ?_⟩
  let g : FundamentalGroup X x := .of ⟦γ⟧
  have : Finite (FundamentalGroup X x) := hfin.out x
  have hpos : 0 < orderOf g := orderOf_pos g
  have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have h1 : g = 1 := htf.out x g (orderOf g) (Nat.ne_of_gt hpos) hpow
  have hEq : (⟦γ⟧ : Path.Homotopic.Quotient x x) = ⟦Path.refl x⟧ :=
    congrArg End.asHom h1
  exact Quotient.exact hEq

/-- A path-connected (`PathPreconnectedSpace`) nonempty space whose fundamental group is both
finite and torsion-free is simply connected. -/
theorem pathPreconnected_nonempty_finite_torsionFree_simplyConnected [h : PathPreconnectedSpace X]
    [Nonempty X] [FiniteFundamentalGroupSpace X] [TorsionFreeFundamentalGroupSpace X] :
    SimplyConnectedSpace X := by
  have : PathConnectedSpace X := ⟨‹Nonempty X›, h.joined⟩
  exact pathConnected_finite_torsionFree_simplyConnected

/-- Every space admitting a basepoint-preserving contraction to a point `e` admits an H-space
structure (with constant multiplication at `e`). -/
theorem admitsHSpaceStructure_of_strongContractible (e : X)
    (H : (ContinuousMap.const X e).HomotopyRel (ContinuousMap.id X) {e}) :
    AdmitsHSpaceStructure X :=
  ⟨⟨{
    hmul := ContinuousMap.const (X × X) e
    e := e
    hmul_e_e := rfl
    eHmul := H
    hmulE := H
  }⟩⟩

/-- Every space admitting a topological group structure admits an H-space structure. -/
theorem admitsTopologicalGroupStructure_admitsHSpaceStructure
    [h : AdmitsTopologicalGroupStructure X] : AdmitsHSpaceStructure X := by
  obtain ⟨hgrp, htop⟩ := h.out
  exact ⟨⟨@IsTopologicalGroup.hSpace X _ hgrp htop⟩⟩

/-- Every space admitting an H-space structure is nonempty. -/
theorem admitsHSpaceStructure_nonempty [h : AdmitsHSpaceStructure X] : Nonempty X := by
  obtain ⟨hs⟩ := h.out
  exact ⟨hs.e⟩

/-- Every nonempty subsingleton space is contractible. -/
theorem nonempty_subsingleton_contractible [Subsingleton X] [Nonempty X] :
    ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨x₀, ⟨{
    toContinuousMap := ContinuousMap.const (I × X) x₀
    map_zero_left := fun x ↦ Subsingleton.elim x₀ x
    map_one_left := fun _ ↦ rfl
  }⟩⟩

/-- Every subsingleton space admitting an H-space structure is contractible. -/
theorem subsingleton_admitsHSpaceStructure_contractible [Subsingleton X]
    [AdmitsHSpaceStructure X] : ContractibleSpace X := by
  have := admitsHSpaceStructure_nonempty (X := X)
  exact nonempty_subsingleton_contractible

/-- **Eckmann–Hilton for H-spaces:** every path-connected space admitting an H-space structure has
abelian fundamental group at every basepoint. -/
theorem pathConnected_admitsHSpaceStructure_abelianFundamentalGroup [PathConnectedSpace X]
    [hH : AdmitsHSpaceStructure X] : AbelianFundamentalGroupSpace X := by
  obtain ⟨hs⟩ := hH.out
  let e : X := hs.e
  have hab_e : ∀ a b : FundamentalGroup X e, a * b = b * a := by
    let mulH : Path.Homotopic.Quotient e e → Path.Homotopic.Quotient e e →
        Path.Homotopic.Quotient e e :=
      Quotient.map₂
        (fun γ₁ γ₂ ↦ {
          toFun := fun t ↦ hs.hmul (γ₁ t, γ₂ t)
          continuous_toFun := by fun_prop
          source' := by
            change hs.hmul (γ₁ 0, γ₂ 0) = hs.e; simp [γ₁.source, γ₂.source, e, hs.hmul_e_e]
          target' := by
            change hs.hmul (γ₁ 1, γ₂ 1) = hs.e; simp [γ₁.target, γ₂.target, e, hs.hmul_e_e]
        })
        (fun γ₁ γ₁' ⟨H₁⟩ γ₂ γ₂' ⟨H₂⟩ ↦ ⟨{
          toContinuousMap := ⟨fun p ↦ hs.hmul (H₁ p, H₂ p), by fun_prop⟩
          map_zero_left := fun t ↦ by simp
          map_one_left := fun t ↦ by simp
          prop' := fun s t ht ↦ by
            rcases ht with rfl | rfl
            · have h1 : H₁ (s, 0) = γ₁ 0 := H₁.prop' s 0 (Or.inl rfl)
              have h2 : H₂ (s, 0) = γ₂ 0 := H₂.prop' s 0 (Or.inl rfl)
              change hs.hmul (H₁ (s, 0), H₂ (s, 0)) = hs.hmul (γ₁ 0, γ₂ 0)
              rw [h1, h2]
            · have h1 : H₁ (s, 1) = γ₁ 1 := H₁.prop' s 1 (Or.inr rfl)
              have h2 : H₂ (s, 1) = γ₂ 1 := H₂.prop' s 1 (Or.inr rfl)
              change hs.hmul (H₁ (s, 1), H₂ (s, 1)) = hs.hmul (γ₁ 1, γ₂ 1)
              rw [h1, h2]
        }⟩)
    let reflQ : Path.Homotopic.Quotient e e := ⟦Path.refl e⟧
    have hmulH_one_left : ∀ p : Path.Homotopic.Quotient e e, mulH reflQ p = p := by
      intro p
      refine Quotient.inductionOn p fun γ ↦ ?_
      apply Quotient.sound
      refine ⟨{
        toContinuousMap := ⟨fun q ↦ hs.eHmul (q.1, γ q.2), by fun_prop⟩
        map_zero_left := fun t ↦ by
          change hs.eHmul (0, γ t) = hs.hmul (e, γ t)
          simp [e]
        map_one_left := fun t ↦ by simp
        prop' := fun s t ht ↦ by
          rcases ht with rfl | rfl
          · have h0 : hs.eHmul (s, e) = hs.hmul (e, e) :=
              hs.eHmul.prop' s hs.e (Set.mem_singleton hs.e)
            change hs.eHmul (s, γ 0) = hs.hmul (e, γ 0)
            rw [γ.source]
            exact h0
          · have h1 : hs.eHmul (s, e) = hs.hmul (e, e) :=
              hs.eHmul.prop' s hs.e (Set.mem_singleton hs.e)
            change hs.eHmul (s, γ 1) = hs.hmul (e, γ 1)
            rw [γ.target]
            exact h1
      }⟩
    have hmulH_one_right : ∀ p : Path.Homotopic.Quotient e e, mulH p reflQ = p := by
      intro p
      refine Quotient.inductionOn p fun γ ↦ ?_
      apply Quotient.sound
      refine ⟨{
        toContinuousMap := ⟨fun q ↦ hs.hmulE (q.1, γ q.2), by fun_prop⟩
        map_zero_left := fun t ↦ by
          change hs.hmulE (0, γ t) = hs.hmul (γ t, e)
          simp [e]
        map_one_left := fun t ↦ by simp
        prop' := fun s t ht ↦ by
          rcases ht with rfl | rfl
          · have h0 : hs.hmulE (s, e) = hs.hmul (e, e) :=
              hs.hmulE.prop' s hs.e (Set.mem_singleton hs.e)
            change hs.hmulE (s, γ 0) = hs.hmul (γ 0, e)
            rw [γ.source]
            exact h0
          · have h1 : hs.hmulE (s, e) = hs.hmul (e, e) :=
              hs.hmulE.prop' s hs.e (Set.mem_singleton hs.e)
            change hs.hmulE (s, γ 1) = hs.hmul (γ 1, e)
            rw [γ.target]
            exact h1
      }⟩
    have hdist : ∀ a b c d : Path.Homotopic.Quotient e e,
        mulH (a.trans b) (c.trans d) = (mulH a c).trans (mulH b d) := by
      intro a b c d
      refine Quotient.inductionOn₂ a b fun γ₁ γ₂ ↦ ?_
      refine Quotient.inductionOn₂ c d fun δ₁ δ₂ ↦ ?_
      apply Quotient.sound
      refine ⟨(Path.Homotopy.refl _).cast rfl ?_⟩
      ext t
      change hs.hmul ((γ₁.trans γ₂) t, (δ₁.trans δ₂) t) = _
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    have htrans_refl : ∀ p : Path.Homotopic.Quotient e e, p.trans reflQ = p := fun p ↦
      Quotient.inductionOn p fun γ ↦ Quotient.sound ⟨Path.Homotopy.transRefl γ⟩
    have hrefl_trans : ∀ p : Path.Homotopic.Quotient e e, reflQ.trans p = p := fun p ↦
      Quotient.inductionOn p fun γ ↦ Quotient.sound ⟨Path.Homotopy.reflTrans γ⟩
    have hcomm : ∀ p q : Path.Homotopic.Quotient e e, p.trans q = q.trans p := by
      intro p q
      have h1 : p.trans q = (mulH p reflQ).trans (mulH reflQ q) := by
        rw [hmulH_one_right, hmulH_one_left]
      have h2 : (mulH p reflQ).trans (mulH reflQ q) =
          mulH (p.trans reflQ) (reflQ.trans q) := (hdist _ _ _ _).symm
      have h3 : mulH (p.trans reflQ) (reflQ.trans q) = mulH p q := by
        rw [htrans_refl, hrefl_trans]
      have h4 : mulH p q = mulH (reflQ.trans p) (q.trans reflQ) := by
        rw [hrefl_trans, htrans_refl]
      have h5 : mulH (reflQ.trans p) (q.trans reflQ) =
          (mulH reflQ q).trans (mulH p reflQ) := hdist _ _ _ _
      have h6 : (mulH reflQ q).trans (mulH p reflQ) = q.trans p := by
        rw [hmulH_one_left, hmulH_one_right]
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    intro a b
    rcases a with ⟨p⟩
    rcases b with ⟨q⟩
    exact congrArg (fun r : FundamentalGroupoid.mk e ⟶ FundamentalGroupoid.mk e ↦ End.of r)
      (hcomm q p)
  refine ⟨fun x a b ↦ ?_⟩
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := X) (x₀ := x) (x₁ := e)
  apply φ.injective
  rw [map_mul, map_mul]
  exact hab_e (φ a) (φ b)

/-- **Eckmann–Hilton for H-spaces** (phrased with `PathPreconnectedSpace`, since an H-space is
automatically nonempty). -/
theorem pathPreconnected_admitsHSpaceStructure_abelianFundamentalGroup
    [h : PathPreconnectedSpace X] [AdmitsHSpaceStructure X] : AbelianFundamentalGroupSpace X := by
  have : Nonempty X := admitsHSpaceStructure_nonempty
  have : PathConnectedSpace X := ⟨this, h.joined⟩
  exact pathConnected_admitsHSpaceStructure_abelianFundamentalGroup

/-- Helper replacing deprecated `mul_le_one₀`: if `a ≤ 1` and `0 ≤ b ≤ 1`, then `a * b ≤ 1`. -/
lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb1

/-- Distance from a point `u` of the `n`-cube `Fin n → I` to its boundary `Cube.boundary (Fin n)`.
-/
private def cubeBoundaryDist {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i ↦ min (u i : ℝ) (1 - (u i : ℝ)))

private lemma continuous_cubeBoundaryDist {n : ℕ} (hn : 1 ≤ n) :
    Continuous (cubeBoundaryDist hn) := by
  have hgen : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun u : Fin n → I ↦ s.inf' hs fun i ↦ min (u i : ℝ) (1 - (u i : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a t ha ih =>
      intro _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using (continuous_subtype_val.comp (continuous_apply a)).min
          (continuous_const.sub (continuous_subtype_val.comp (continuous_apply a)))
      · simp only [Finset.inf'_insert ht]
        exact ((continuous_subtype_val.comp (continuous_apply a)).min
          (continuous_const.sub (continuous_subtype_val.comp (continuous_apply a)))).min (ih ht)
  exact hgen Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma cubeBoundaryDist_nonneg {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) :
    0 ≤ cubeBoundaryDist hn u :=
  Finset.le_inf' _ _ fun i _ ↦ le_min (u i).property.1 (sub_nonneg.2 (u i).property.2)

private lemma cubeBoundaryDist_le_half {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) :
    cubeBoundaryDist hn u ≤ 1 / 2 := by
  have h0 : cubeBoundaryDist hn u ≤ min (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ)) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  have h1 := min_le_left (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ))
  have h2 := min_le_right (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ))
  linarith

private lemma cubeBoundaryDist_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) :
    cubeBoundaryDist hn u = 0 ↔ u ∈ Cube.boundary (Fin n) := by
  constructor
  · intro h0
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ min (u j : ℝ) (1 - (u j : ℝ)))
    have hi' : cubeBoundaryDist hn u = min (u i : ℝ) (1 - (u i : ℝ)) := hi
    rw [h0] at hi'
    rcases min_eq_iff.mp hi'.symm with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨i, Or.inl (Subtype.ext h1)⟩
    · exact ⟨i, Or.inr (Subtype.ext (show (u i : ℝ) = 1 by linarith))⟩
  · rintro ⟨i, hi⟩
    apply le_antisymm _ (cubeBoundaryDist_nonneg hn u)
    calc cubeBoundaryDist hn u ≤ min (u i : ℝ) (1 - (u i : ℝ)) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ = 0 := by rcases hi with hi | hi <;> simp [hi]

/-- Radial rescaling map on `I × (Fin n → I)` used to contract higher homotopy loops. -/
private def cubeRescale (n : ℕ) (p : I × (Fin n → I)) (i : Fin n) : I :=
  if (p.1 : ℝ) < 1 then
    ⟨max 0 (min 1 (((p.2 i : ℝ) - (p.1 : ℝ) / 2) / (1 - (p.1 : ℝ)))),
     ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  else
    p.2 i

private lemma continuousOn_cubeRescale (n : ℕ) :
    ContinuousOn (cubeRescale n) {p : I × (Fin n → I) | (p.1 : ℝ) < 1} := by
  let O : Set (I × (Fin n → I)) := {p | (p.1 : ℝ) < 1}
  refine continuousOn_pi.mpr fun i ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hdiv : Continuous (fun p : O ↦
      ((p.val.2 i : ℝ) - (p.val.1 : ℝ) / 2) / (1 - (p.val.1 : ℝ))) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ sub_ne_zero.mpr (ne_of_gt p.property))
  refine ((continuous_const (y := (0 : ℝ))).max
    ((continuous_const (y := (1 : ℝ))).min hdiv)).congr fun p ↦ ?_
  change max 0 (min 1 (((p.val.2 i : ℝ) - (p.val.1 : ℝ) / 2) / (1 - (p.val.1 : ℝ)))) =
    (cubeRescale n p.val i : ℝ)
  have hp : (p.val.1 : ℝ) < 1 := p.property
  simp only [cubeRescale, hp, ↓reduceIte]

private lemma cubeRescale_zero (n : ℕ) (u : Fin n → I) : cubeRescale n (0, u) = u := by
  ext i
  simp [cubeRescale, (u i).property.1, (u i).property.2]

private lemma cubeRescale_mem_boundary {n : ℕ} (hn : 1 ≤ n) {p : I × (Fin n → I)}
    (hpO : (p.1 : ℝ) < 1) (heq : (p.1 : ℝ) = 2 * cubeBoundaryDist hn p.2) :
    cubeRescale n p ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j ↦ min (p.2 j : ℝ) (1 - (p.2 j : ℝ)))
  have hi' : cubeBoundaryDist hn p.2 = min (p.2 i : ℝ) (1 - (p.2 i : ℝ)) := hi
  refine ⟨i, ?_⟩
  have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr hpO
  rcases min_eq_iff.mp hi'.symm with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left
    ext
    change (cubeRescale n p i : ℝ) = 0
    have hnum : (p.2 i : ℝ) - (p.1 : ℝ) / 2 = 0 := by linarith
    dsimp only [cubeRescale]
    simp only [hpO, ↓reduceIte, hnum, zero_div]
    norm_num
  · right
    ext
    change (cubeRescale n p i : ℝ) = 1
    have hnum : (p.2 i : ℝ) - (p.1 : ℝ) / 2 = 1 - (p.1 : ℝ) := by linarith
    dsimp only [cubeRescale]
    simp only [hpO, ↓reduceIte, hnum, div_self (ne_of_gt hpos)]
    norm_num

/-- Every contractible space is aspherical (`π_n(X, x)` is trivial for all `n ≥ 2`). -/
theorem contractible_aspherical [ContractibleSpace X] : AsphericalSpace X := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨c, ⟨H0⟩⟩ := id_nullhomotopic X
  have hpc : PathConnectedSpace X := inferInstance
  obtain ⟨γ⟩ := hpc.joined c x
  let G : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x) :=
    H0.trans {
      toContinuousMap := ⟨fun p ↦ γ p.1, by fun_prop⟩
      map_zero_left := fun _ ↦ γ.source
      map_one_left := fun _ ↦ γ.target
    }
  have hn1 : 1 ≤ n := by omega
  let d : (Fin n → I) → ℝ := cubeBoundaryDist hn1
  have hd_cont : Continuous d := continuous_cubeBoundaryDist hn1
  have hd_nonneg : ∀ u, 0 ≤ d u := cubeBoundaryDist_nonneg hn1
  have hd_le_half : ∀ u, d u ≤ 1 / 2 := cubeBoundaryDist_le_half hn1
  have hd_zero_iff : ∀ u, d u = 0 ↔ u ∈ Cube.boundary (Fin n) := cubeBoundaryDist_eq_zero_iff hn1
  let targetLoop : GenLoop (Fin n) X x :=
    ⟨⟨fun u ↦ G (⟨min 1 (2 * d u), ⟨le_min zero_le_one (by linarith [hd_nonneg u]),
        min_le_left _ _⟩⟩, x),
      G.continuous.comp (Continuous.prodMk
        (Continuous.subtype_mk (continuous_const.min (continuous_const.mul hd_cont)) _)
        continuous_const)⟩,
     fun u hu ↦ by
       have hd0 : d u = 0 := (hd_zero_iff u).mpr hu
       have h0 : (⟨min 1 (2 * d u), ⟨le_min zero_le_one (by linarith [hd_nonneg u]),
           min_le_left _ _⟩⟩ : I) = 0 := by
         ext; simp [hd0]
       change G (⟨min 1 (2 * d u), _⟩, x) = x
       rw [h0]
       exact G.map_zero_left x⟩
  have hnull : ∀ f : GenLoop (Fin n) X x, GenLoop.Homotopic f targetLoop := by
    intro f
    let rescale : (I × (Fin n → I)) → (Fin n → I) := cubeRescale n
    let K : I × (Fin n → I) → X := fun p ↦
      if (p.1 : ℝ) ≤ 2 * d p.2 then
        G (p.1, f (rescale p))
      else
        G (⟨min 1 (2 * d p.2), ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]),
          min_le_left _ _⟩⟩, x)
    have hK_cont : Continuous K := by
      rw [continuous_iff_continuousAt]
      intro ⟨t₀, u₀⟩
      by_cases ht1 : (t₀ : ℝ) = 1
      · by_cases hd1 : 2 * d u₀ < 1
        · have hev : K =ᶠ[𝓝 (t₀, u₀)] fun p ↦ G (⟨min 1 (2 * d p.2),
              ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩, x) := by
            have hopen : IsOpen {p : I × (Fin n → I) | 2 * d p.2 < (p.1 : ℝ)} :=
              isOpen_lt (continuous_const.mul (hd_cont.comp continuous_snd))
                (continuous_subtype_val.comp continuous_fst)
            filter_upwards [hopen.mem_nhds (by simpa [ht1] using hd1)] with p hp
            simp only [K, ite_eq_right_iff]
            exact fun hle ↦ absurd hle (not_le.mpr hp)
          refine ContinuousAt.congr ?_ hev.symm
          exact (G.continuous.comp (Continuous.prodMk
            (Continuous.subtype_mk (continuous_const.min
              (continuous_const.mul (hd_cont.comp continuous_snd))) _)
            continuous_const)).continuousAt
        · have hd_eq : 2 * d u₀ = 1 := le_antisymm (by linarith [hd_le_half u₀]) (not_lt.mp hd1)
          have ht_eq : t₀ = 1 := Subtype.ext ht1
          have hval : K (t₀, u₀) = x := by
            have hle : ((1 : I) : ℝ) ≤ 2 * d u₀ := by
              rw [Set.Icc.coe_one]; linarith
            simp only [K, ht_eq, hle, ↓reduceIte]
            exact G.map_one_left (f (rescale (1, u₀)))
          rw [ContinuousAt, hval, _root_.tendsto_nhds]
          intro U hUo hxU
          have hS_cmp : IsCompact (Set.range f ∪ {x}) :=
            (Set.image_univ ▸ (isCompact_univ.image f.val.continuous)).union isCompact_singleton
          have hpre : IsOpen (G ⁻¹' U) := hUo.preimage G.continuous
          have hslice : ({(1 : I)} ×ˢ (Set.range f ∪ {x})) ⊆ G ⁻¹' U := by
            rintro ⟨t, y⟩ ⟨ht, _⟩
            rw [Set.mem_singleton_iff] at ht
            subst ht
            simpa [Set.mem_preimage, G.map_one_left] using hxU
          obtain ⟨V, W, hVo, _, h1V, hSW, hVW⟩ :=
            generalized_tube_lemma isCompact_singleton hS_cmp hpre hslice
          have h1mem : (1 : I) ∈ V := h1V (Set.mem_singleton 1)
          have h2mem : (⟨min 1 (2 * d u₀), ⟨le_min zero_le_one (by linarith [hd_nonneg u₀]),
              min_le_left _ _⟩⟩ : I) ∈ V := by
            convert h1mem
            simp [hd_eq]
          have hnhds1 : {p : I × (Fin n → I) | p.1 ∈ V} ∈ 𝓝 (t₀, u₀) :=
            (hVo.preimage continuous_fst).mem_nhds (by simpa [ht_eq] using h1mem)
          have hnhds2 : {p : I × (Fin n → I) | (⟨min 1 (2 * d p.2),
              ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩ : I) ∈ V} ∈
              𝓝 (t₀, u₀) :=
            (hVo.preimage (Continuous.subtype_mk (continuous_const.min
              (continuous_const.mul (hd_cont.comp continuous_snd))) _)).mem_nhds h2mem
          filter_upwards [Filter.inter_mem hnhds1 hnhds2] with p ⟨hp1, hp2⟩
          change K p ∈ U
          simp only [K]
          split_ifs
          · exact hVW ⟨hp1, hSW (Or.inl ⟨rescale p, rfl⟩)⟩
          · exact hVW ⟨hp2, hSW (Or.inr rfl)⟩
      · have htlt : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.property.2 ht1
        let O : Set (I × (Fin n → I)) := {p | (p.1 : ℝ) < 1}
        have hOo : IsOpen O :=
          isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
        have hrescale_cont : ContinuousOn rescale O := continuousOn_cubeRescale n
        have h1_cont : ContinuousOn (fun p ↦ G (p.1, f (rescale p))) O :=
          G.continuous.comp_continuousOn
            (continuousOn_fst.prodMk (f.val.continuous.comp_continuousOn hrescale_cont))
        have h2_cont : ContinuousOn (fun p ↦ G (⟨min 1 (2 * d p.2),
            ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩, x)) O :=
          (G.continuous.comp (Continuous.prodMk
            (Continuous.subtype_mk (continuous_const.min
              (continuous_const.mul (hd_cont.comp continuous_snd))) _)
            continuous_const)).continuousOn
        have hK_on : ContinuousOn K O := by
          refine ContinuousOn.if ?_ (h1_cont.mono inter_subset_left)
            (h2_cont.mono inter_subset_left)
          intro p ⟨hpO, hfront⟩
          have heq : (p.1 : ℝ) = 2 * d p.2 := by
            have h1 : (p.1 : ℝ) ≤ 2 * d p.2 := by
              have hcl : p ∈ closure {q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2} := hfront.1
              have hclosed : IsClosed {q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2} :=
                isClosed_le (continuous_subtype_val.comp continuous_fst)
                  (continuous_const.mul (hd_cont.comp continuous_snd))
              rwa [hclosed.closure_eq] at hcl
            have h2 : 2 * d p.2 ≤ (p.1 : ℝ) := by
              have hcl : p ∈ closure ({q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2}ᶜ) := by
                rw [closure_compl]
                exact hfront.2
              have hsub : ({q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2}ᶜ) ⊆
                  {q : I × (Fin n → I) | 2 * d q.2 ≤ (q.1 : ℝ)} := by
                intro q hq
                change ¬((q.1 : ℝ) ≤ 2 * d q.2) at hq
                exact le_of_lt (not_le.mp hq)
              have hclosed : IsClosed {q : I × (Fin n → I) | 2 * d q.2 ≤ (q.1 : ℝ)} :=
                isClosed_le (continuous_const.mul (hd_cont.comp continuous_snd))
                  (continuous_subtype_val.comp continuous_fst)
              exact hclosed.closure_subset_iff.mpr hsub hcl
            exact le_antisymm h1 h2
          have hbd : rescale p ∈ Cube.boundary (Fin n) := cubeRescale_mem_boundary hn1 hpO heq
          have hf_eq : f (rescale p) = x := f.property (rescale p) hbd
          have ht_eq : p.1 = ⟨min 1 (2 * d p.2), ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]),
              min_le_left _ _⟩⟩ := by
            ext
            simp [← heq, p.1.property.2]
          rw [hf_eq, ht_eq]
        exact hK_on.continuousAt (hOo.mem_nhds htlt)
    refine ⟨{
      toContinuousMap := ⟨K, hK_cont⟩
      map_zero_left := fun u ↦ by
        simp only [K, Set.Icc.coe_zero]
        have h0 : (0 : ℝ) ≤ 2 * d u := by linarith [hd_nonneg u]
        simp only [h0, ↓reduceIte]
        have hr : rescale (0, u) = u := cubeRescale_zero n u
        rw [hr]
        exact G.map_zero_left (f u)
      map_one_left := fun u ↦ by
        simp only [K, Set.Icc.coe_one]
        by_cases h : (1 : ℝ) ≤ 2 * d u
        · simp only [h, ↓reduceIte]
          have h1 : (⟨min 1 (2 * d u), ⟨le_min zero_le_one (by linarith [hd_nonneg u]),
              min_le_left _ _⟩⟩ : I) = 1 := by
            ext; simp [min_eq_left h]
          change G (1, f (rescale (1, u))) = G (⟨min 1 (2 * d u), _⟩, x)
          rw [h1]
          exact (G.map_one_left _).trans (G.map_one_left x).symm
        · simp only [h, ↓reduceIte]
          rfl
      prop' := fun t u hu ↦ by
        have hd0 : d u = 0 := (hd_zero_iff u).mpr hu
        change K (t, u) = f.val u
        rw [f.property u hu]
        simp only [K, hd0, mul_zero]
        by_cases ht0 : (t : ℝ) ≤ 0
        · simp only [ht0, ↓reduceIte]
          have ht : t = 0 := Subtype.ext (le_antisymm ht0 t.property.1)
          subst ht
          have hr : rescale (0, u) = u := cubeRescale_zero n u
          change G (0, f.val (rescale (0, u))) = x
          rw [hr, f.property u hu]
          exact G.map_zero_left x
        · simp only [ht0, ↓reduceIte]
          have h0 : (⟨min 1 (0 : ℝ), ⟨le_min zero_le_one le_rfl, min_le_left _ _⟩⟩ : I) = 0 := by
            ext; simp
          change G (⟨min 1 (0 : ℝ), _⟩, x) = x
          rw [h0]
          exact G.map_zero_left x
    }⟩
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ ?_
  apply Quotient.sound
  exact (hnull f₁).trans (hnull f₂).symm

/-- A covering map induces a bijection on `n`-th homotopy groups for every `n ≥ 2`. -/
def coveringHomotopyGroupEquiv {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) (e : E) {n : ℕ} (hn : 2 ≤ n) :
    HomotopyGroup.Pi n E e ≃ HomotopyGroup.Pi n B (p e) := by
  have hbd_conn : _root_.IsConnected (Cube.boundary (Fin n)) := by
    refine ⟨⟨fun _ ↦ 0, ⟨⟨0, by omega⟩, Or.inl rfl⟩⟩, ?_⟩
    have hjoin : ∀ u ∈ Cube.boundary (Fin n),
        JoinedIn (Cube.boundary (Fin n)) u (fun _ ↦ 0) := by
      rintro u ⟨i, hi⟩
      rcases hi with hi | hi
      · refine ⟨{
          toFun := fun t j ↦ ⟨(1 - (t : ℝ)) * (u j : ℝ),
            ⟨mul_nonneg (sub_nonneg.2 t.property.2) (u j).property.1,
             mul_le_one_of_nonneg (sub_le_self 1 t.property.1) (u j).property.1 (u j).property.2⟩⟩
          continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk (by fun_prop) _
          source' := by ext j; simp
          target' := by ext j; simp
        }, fun t ↦ ⟨i, Or.inl (by ext; simp [hi])⟩⟩
      · let k : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hki : k ≠ i := by
          dsimp [k]
          split_ifs with h
          · rw [h]; intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
          · exact Ne.symm h
        let v : Fin n → I := Function.update u k 0
        have h1 : JoinedIn (Cube.boundary (Fin n)) u v := by
          refine ⟨{
            toFun := fun t j ↦ if j = k then
                ⟨(1 - (t : ℝ)) * (u k : ℝ),
                 ⟨mul_nonneg (sub_nonneg.2 t.property.2) (u k).property.1,
                  mul_le_one_of_nonneg (sub_le_self 1 t.property.1) (u k).property.1
                    (u k).property.2⟩⟩
              else u j
            continuous_toFun := continuous_pi fun j ↦ by
              split_ifs
              · exact Continuous.subtype_mk
                  ((continuous_const.sub continuous_subtype_val).mul continuous_const) _
              · exact continuous_const
            source' := by ext j; split_ifs with h <;> simp [h]
            target' := by ext j; simp only [v, Function.update]; split_ifs <;> simp
          }, fun t ↦ ⟨i, Or.inr (show (if i = k then _ else u i) = 1 by simp [hki.symm, hi])⟩⟩
        have h2 : JoinedIn (Cube.boundary (Fin n)) v (fun _ ↦ 0) := by
          refine ⟨{
            toFun := fun t j ↦ ⟨(1 - (t : ℝ)) * (v j : ℝ),
              ⟨mul_nonneg (sub_nonneg.2 t.property.2) (v j).property.1,
               mul_le_one_of_nonneg (sub_le_self 1 t.property.1) (v j).property.1 (v j).property.2⟩⟩
            continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk (by fun_prop) _
            source' := by ext j; simp
            target' := by ext j; simp
          }, fun t ↦ ⟨k, Or.inl (by ext; simp [v])⟩⟩
        exact h1.trans h2
    refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hUc hVc hsub hdisj ↦ ?_
    have h0 : (fun _ : Fin n ↦ (0 : I)) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
    rcases hsub h0 with h0U | h0V
    · left
      intro u hu
      obtain ⟨γ, hγ⟩ := hjoin u hu
      have hconn : _root_.IsPreconnected (Set.range γ) :=
        Set.image_univ ▸ isPreconnected_univ.image γ γ.continuous.continuousOn
      have hdisj' : Set.range γ ∩ (U ∩ V) = ∅ :=
        Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (by rintro _ ⟨t, rfl⟩; exact hγ t)).trans hdisj.subset)
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hUc hVc
        (by rintro _ ⟨t, rfl⟩; exact hsub (hγ t)) hdisj' with hU | hV
      · exact hU ⟨0, γ.source⟩
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨h0, h0U, hV ⟨1, γ.target⟩⟩)
    · right
      intro u hu
      obtain ⟨γ, hγ⟩ := hjoin u hu
      have hconn : _root_.IsPreconnected (Set.range γ) :=
        Set.image_univ ▸ isPreconnected_univ.image γ γ.continuous.continuousOn
      have hdisj' : Set.range γ ∩ (U ∩ V) = ∅ :=
        Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (by rintro _ ⟨t, rfl⟩; exact hγ t)).trans hdisj.subset)
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hUc hVc
        (by rintro _ ⟨t, rfl⟩; exact hsub (hγ t)) hdisj' with hU | hV
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨h0, hU ⟨1, γ.target⟩, h0V⟩)
      · exact hV ⟨0, γ.source⟩
  have hliftLoop : ∀ f : GenLoop (Fin n) B (p e),
      ∃ g : GenLoop (Fin n) E e, p ∘ g.val = f.val := by
    intro f
    have h0 : (fun _ : Fin n ↦ (0 : I)) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hf0 : f (fun _ ↦ 0) = p e := f.property _ h0
    let H : C(I × (Fin n → I), B) :=
      ⟨fun q ↦ f (fun i ↦ ⟨(q.1 : ℝ) * (q.2 i : ℝ),
        ⟨mul_nonneg q.1.property.1 (q.2 i).property.1,
          mul_le_one_of_nonneg q.1.property.2 (q.2 i).property.1 (q.2 i).property.2⟩⟩),
       f.val.continuous.comp (continuous_pi fun i ↦ Continuous.subtype_mk
         ((continuous_subtype_val.comp continuous_fst).mul
           (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))
         (fun q ↦ ⟨mul_nonneg q.1.property.1 (q.2 i).property.1,
           mul_le_one_of_nonneg q.1.property.2 (q.2 i).property.1 (q.2 i).property.2⟩))⟩
    have hH0 : ∀ u : Fin n → I, H (0, u) = p e := fun u ↦ by
      have hz : (fun i : Fin n ↦ (⟨((0 : I) : ℝ) * (u i : ℝ),
          ⟨mul_nonneg (0 : I).property.1 (u i).property.1,
           mul_le_one_of_nonneg (0 : I).property.2 (u i).property.1
             (u i).property.2⟩⟩ : I)) = fun _ ↦ 0 := by
        ext i; simp
      change f (fun i ↦ ⟨((0 : I) : ℝ) * (u i : ℝ), _⟩) = p e
      rw [hz, hf0]
    let Hlift : C(I × (Fin n → I), E) :=
      hp.liftHomotopy H (ContinuousMap.const (Fin n → I) e) hH0
    have hHlift_proj : p ∘ Hlift = H := hp.liftHomotopy_lifts H _ hH0
    have hHlift_zero : ∀ u, Hlift (0, u) = e := hp.liftHomotopy_zero H _ hH0
    let gFun : C(Fin n → I, E) :=
      ⟨fun u ↦
        Hlift (1, u), Hlift.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
    have hpg : p ∘ gFun = f.val := by
      ext u
      change p (Hlift (1, u)) = f.val u
      have := congrFun hHlift_proj (1, u)
      change p (Hlift (1, u)) = H (1, u) at this
      rw [this]
      change f (fun i ↦ ⟨((1 : I) : ℝ) * (u i : ℝ), _⟩) = f u
      congr 1; ext i; simp
    have hg0 : gFun (fun _ ↦ 0) = e := by
      have hpath : Continuous (fun t : I ↦ Hlift (t, fun _ ↦ 0)) :=
        Hlift.continuous.comp (Continuous.prodMk continuous_id continuous_const)
      have hconst : p ∘ (fun t : I ↦ Hlift (t, fun _ ↦ 0)) = p ∘ (fun _ : I ↦ e) := by
        ext t
        change p (Hlift (t, fun _ ↦ 0)) = p e
        have := congrFun hHlift_proj (t, fun _ ↦ 0)
        change p (Hlift (t, fun _ ↦ 0)) = H (t, fun _ ↦ 0) at this
        rw [this]
        change f (fun i ↦ ⟨(t : ℝ) * ((0 : I) : ℝ), _⟩) = p e
        have hz : (fun i : Fin n ↦ (⟨(t : ℝ) * ((0 : I) : ℝ),
            ⟨mul_nonneg t.property.1 (0 : I).property.1,
             mul_le_one_of_nonneg t.property.2 (0 : I).property.1
               (0 : I).property.2⟩⟩ : I)) = fun _ ↦ 0 := by
          ext i; simp
        rw [hz, hf0]
      exact congrFun (hp.eq_of_comp_eq hpath continuous_const hconst (0 : I) (hHlift_zero _)) 1
    have hgbd : ∀ u ∈ Cube.boundary (Fin n), gFun u = e := by
      intro u hu
      have hsub : Continuous (fun x : Cube.boundary (Fin n) ↦ gFun x.val) :=
        gFun.continuous.comp continuous_subtype_val
      have hcomp : p ∘ (fun x : Cube.boundary (Fin n) ↦ gFun x.val) =
          p ∘ (fun _ : Cube.boundary (Fin n) ↦ e) := by
        ext ⟨w, hw⟩
        change (p ∘ gFun) w = p e
        rw [congrFun hpg w]
        exact f.property w hw
      have : PreconnectedSpace (Cube.boundary (Fin n)) :=
        isPreconnected_iff_preconnectedSpace.mp hbd_conn.isPreconnected
      have heq := hp.eq_of_comp_eq hsub continuous_const hcomp ⟨fun _ ↦ 0, h0⟩ hg0
      exact congrFun heq ⟨u, hu⟩
    exact ⟨⟨gFun, hgbd⟩, hpg⟩
  let toFun : HomotopyGroup.Pi n E e → HomotopyGroup.Pi n B (p e) :=
    Quotient.map'
      (fun f ↦ ⟨⟨p ∘ f.val, hp.continuous.comp f.val.continuous⟩,
        fun u hu ↦ by change p (f.val u) = p e; rw [f.property u hu]⟩)
      (fun f g ⟨H⟩ ↦ ⟨{
        toContinuousMap := ⟨p ∘ H.toContinuousMap, hp.continuous.comp H.continuous⟩
        map_zero_left := fun u ↦ by simp
        map_one_left := fun u ↦ by simp
        prop' := fun s u hu ↦ by
          change p (H (s, u)) = p (f u)
          exact congrArg p (H.prop' s u hu)
      }⟩)
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ hq ↦ ?_) hq
    have hrel : ContinuousMap.HomotopicRel (ContinuousMap.comp ⟨p, hp.continuous⟩ f₁.val)
        (ContinuousMap.comp ⟨p, hp.continuous⟩ f₂.val) (Cube.boundary (Fin n)) :=
      Quotient.exact hq
    have h0 : (fun _ : Fin n ↦ (0 : I)) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hf0 : f₁.val (fun _ ↦ 0) = f₂.val (fun _ ↦ 0) := by
      rw [f₁.property _ h0, f₂.property _ h0]
    exact Quotient.sound ((hp.homotopicRel_iff_comp ⟨_, h0, hf0⟩).mpr hrel)
  · intro q
    refine Quotient.inductionOn q fun f ↦ ?_
    obtain ⟨g, hpg⟩ := hliftLoop f
    refine ⟨⟦g⟧, ?_⟩
    apply Quotient.sound
    refine ⟨{
      toContinuousMap := ContinuousMap.comp f.val ContinuousMap.snd
      map_zero_left := fun u ↦ (congrFun hpg u).symm
      map_one_left := fun u ↦ rfl
      prop' := fun s u hu ↦ by
        change f u = p (g u)
        exact (congrFun hpg u).symm
    }⟩

/-- If `p : E → B` is a surjective covering map and `E` is aspherical, then `B` is aspherical. -/
theorem isCoveringMap_aspherical_of_aspherical {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) (hsurj : Surjective p) [hE : AsphericalSpace E] :
    AsphericalSpace B := by
  refine ⟨fun b n hn ↦ ?_⟩
  obtain ⟨e, rfl⟩ := hsurj b
  have := hE.out e n hn
  exact (coveringHomotopyGroupEquiv hp e hn).symm.subsingleton

end HomotopyExclusions

/-! ### Part 2: Singular homology, rational acyclicity, and subsingleton collapses -/

section HomologyExclusions

variable {X : Type u} [TopologicalSpace X]

/-- A homotopy equivalence induces a linear equivalence on singular homology. -/
def homotopyEquivSingularHomologyEquiv (R : Type) [CommRing R] {Y : Type u}
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] SingularHomology R Y n := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have hgf : F.map f ≫ F.map g = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    have hH : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) :=
      { toContinuousMap := e.left_inv.some.toContinuousMap
        map_zero_left := e.left_inv.some.map_zero_left
        map_one_left := e.left_inv.some.map_one_left }
    exact hH.congr_homologyMap_singularChainComplexFunctor _ n
  have hfg : F.map g ≫ F.map f = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    have hH : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) :=
      { toContinuousMap := e.right_inv.some.toContinuousMap
        map_zero_left := e.right_inv.some.map_zero_left
        map_one_left := e.right_inv.some.map_one_left }
    exact hH.congr_homologyMap_singularChainComplexFunctor _ n
  exact ({ hom := F.map f, inv := F.map g, hom_inv_id := hgf, inv_hom_id := hfg } :
    F.obj (TopCat.of X) ≅ F.obj (TopCat.of Y)).toLinearEquiv

/-- In a contractible space, all positive-degree singular homology groups vanish for any
coefficient ring `R`. -/
theorem contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    [ContractibleSpace X] {n : ℕ} (hn : 1 ≤ n) : Subsingleton (SingularHomology R X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (X := X)
  let eUnit : Unit ≃ₜ PUnit.{u + 1} :=
    { toFun := fun _ ↦ .unit, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl, right_inv :=
      fun _ ↦ rfl }
  let eqv := homotopyEquivSingularHomologyEquiv R (X := X) (Y := PUnit.{u + 1})
    (e.trans eUnit.toHomotopyEquiv) n
  have hex : (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of PUnit.{u + 1})).ExactAt n :=
    singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace (ModuleCat.{u} R) n
      (ModuleCat.of R (ULift.{u} R)) (TopCat.of PUnit.{u + 1}) (by omega)
  have hzero : Limits.IsZero (SingularHomology R PUnit.{u + 1} n) :=
    hex.isZero_homology
  have hsub : Subsingleton (SingularHomology R PUnit.{u + 1} n) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  exact eqv.toEquiv.subsingleton

/-- For a path-connected space `X`, `H_0(X; R) ≃ₗ[R] R`. -/
def pathConnectedSingularHomologyZeroEquiv (R : Type) [CommRing R] [PathConnectedSpace X] :
    SingularHomology R X 0 ≃ₗ[R] R := by
  haveI : PathConnectedSpace (TopCat.of X) := ‹PathConnectedSpace X›
  let iso : SingularHomology R X 0 ≅ ModuleCat.of R (ULift.{u} R) :=
    asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of R (ULift.{u} R)))
  exact iso.toLinearEquiv.trans ULift.moduleEquiv

/-- For an empty space `X`, `H_n(X; R) = 0` for every `n : ℕ`. -/
theorem isEmpty_singularHomology_subsingleton (R : Type) [CommRing R] [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularHomology R X n) := by
  rcases n with _ | n
  · let iso := (TopCat.of X).singularHomology₀Iso (ModuleCat.of R (ULift.{u} R))
    have : IsEmpty (ZerothHomotopy (TopCat.of X)) := by
      refine ⟨fun q ↦ Quotient.inductionOn q fun x ↦ IsEmpty.false x⟩
    have hzero : Limits.IsZero (∐ fun _ : ZerothHomotopy (TopCat.of X) ↦
        ModuleCat.of R (ULift.{u} R)) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun a b ↦ ?_⟩
      have h0 : (0 : (∐ fun _ : ZerothHomotopy (TopCat.of X) ↦ ModuleCat.of R (ULift.{u} R)) ⟶
          (∐ fun _ : ZerothHomotopy (TopCat.of X) ↦ ModuleCat.of R (ULift.{u} R))) = 𝟙 _ := by
        apply Limits.Sigma.hom_ext
        intro i
        exact IsEmpty.elim ‹_› i
      have ha : a = 0 := by
        have := congrArg (fun f ↦ f a) h0
        simpa using this.symm
      have hb : b = 0 := by
        have := congrArg (fun f ↦ f b) h0
        simpa using this.symm
      exact ha.trans hb.symm
    exact ModuleCat.isZero_iff_subsingleton.mp (hzero.of_iso iso)
  · have hex : (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).ExactAt (n + 1) :=
      singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace (ModuleCat.{u} R) (n + 1)
        (ModuleCat.of R (ULift.{u} R)) (TopCat.of X) (Nat.succ_ne_zero n)
    exact ModuleCat.isZero_iff_subsingleton.mp hex.isZero_homology

/-- Every subsingleton `R`-module is finitely generated. -/
private theorem module_finite_of_subsingleton {R : Type*} {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] : Module.Finite R M :=
  ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩

/-- Every contractible space is integrally acyclic. -/
theorem contractible_acyclic [ContractibleSpace X] : AcyclicSpace X :=
  ⟨inferInstance, fun _ hn ↦ contractible_singularHomology_subsingleton ℤ hn⟩

/-- Every contractible space is rationally acyclic. -/
theorem contractible_rationallyAcyclic [ContractibleSpace X] : RationallyAcyclicSpace X :=
  ⟨inferInstance, fun _ hn ↦ contractible_singularHomology_subsingleton ℚ hn⟩

/-- Every integrally acyclic space has trivial first homology. -/
theorem acyclic_trivialFirstHomology [h : AcyclicSpace X] : TrivialFirstHomologySpace X :=
  ⟨h.vanish 1 le_rfl⟩

/-- Every integrally acyclic space is connected. -/
theorem acyclic_connected [h : AcyclicSpace X] : PreconnectedSpace X := by
  have := h.pathConnected
  infer_instance

/-- Every rationally acyclic space is connected. -/
theorem rationallyAcyclic_connected [h : RationallyAcyclicSpace X] : PreconnectedSpace X := by
  have := h.pathConnected
  infer_instance

/-- Every integrally acyclic space has torsion-free integral homology. -/
theorem acyclic_torsionFreeHomology [h : AcyclicSpace X] : TorsionFreeHomologySpace X := by
  refine ⟨fun n x k hk hkx ↦ ?_⟩
  rcases n with _ | n
  · have := h.pathConnected
    let φ := pathConnectedSingularHomologyZeroEquiv (X := X) ℤ
    apply φ.injective
    rw [map_zero]
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    simpa [hk] using h0
  · have := h.vanish (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    exact Subsingleton.elim x 0

/-- Every integrally acyclic space has finitely generated total homology. -/
theorem acyclic_finitelyGeneratedHomology [h : AcyclicSpace X] :
    FinitelyGeneratedHomologySpace X := by
  refine ⟨⟨1, fun n hn ↦ h.vanish n hn⟩, fun n ↦ ?_⟩
  rcases n with _ | n
  · have := h.pathConnected
    exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv (X := X) ℤ).symm
  · have := h.vanish (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    exact module_finite_of_subsingleton

/-- Every rationally acyclic space has Euler characteristic `1 ≠ 0`, hence fails
`EulerCharacteristicZeroSpace`. -/
theorem rationallyAcyclic_not_eulerCharacteristicZero [h : RationallyAcyclicSpace X] :
    ¬EulerCharacteristicZeroSpace X := by
  rintro ⟨N, hvan, _, hsum⟩
  have := h.pathConnected
  have h0 : Module.finrank ℚ (SingularHomology ℚ X 0) = 1 := by
    rw [(pathConnectedSingularHomologyZeroEquiv (X := X) ℚ).finrank_eq]
    exact Module.finrank_self ℚ
  have hNpos : 0 < N := by
    by_contra hle
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hle
    have : Subsingleton (SingularHomology ℚ X 0) := hvan 0 (by omega)
    have hfin0 : Module.finrank ℚ (SingularHomology ℚ X 0) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hsum1 :
      (∑ n ∈ Finset.range N,
        (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ X n) : ℤ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro n _ hn0
      have : Subsingleton (SingularHomology ℚ X n) := h.vanish n (Nat.pos_of_ne_zero hn0)
      simp [Module.finrank_zero_of_subsingleton]
    · intro h0not
      exact absurd (Finset.mem_range.mpr hNpos) h0not
  omega

/-- If `H_n(X; ℤ) = 0`, then `H_n(X; ℚ) = 0`, proved via flatness of `ℚ` over `ℤ`
(`ModuleCat.extendScalars`). -/
theorem singularHomology_rat_subsingleton_of_int (n : ℕ)
    (hZ : Subsingleton (SingularHomology ℤ X n)) :
    Subsingleton (SingularHomology ℚ X n) := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  let F : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℚ := ModuleCat.extendScalars φ
  have : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
  let C_Z : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
    ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)
  let C_Q : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)
  let R_Z : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  let R_Q : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let isoR : F.obj R_Z ≅ R_Q := by
    refine LinearEquiv.toModuleIso ?_
    let e1 : TensorProduct ℤ ℚ (ULift.{u} ℤ) ≃ₗ[ℚ] TensorProduct ℤ ℚ ℤ :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
        (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    let e2 : TensorProduct ℤ ℚ ℤ ≃ₗ[ℚ] ℚ :=
      TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
    exact e1.trans (e2.trans (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm)
  let isoObj (m : SimplexCategoryᵒᵖ) :
      F.obj (((sigmaConst.obj R_Z).obj ((TopCat.toSSet.{u}.obj (TopCat.of X)).obj m))) ≅
        ((sigmaConst.obj R_Q).obj ((TopCat.toSSet.{u}.obj (TopCat.of X)).obj m)) :=
    (PreservesCoproduct.iso F _).trans (Sigma.mapIso fun _ ↦ isoR)
  let isoSimp :
      ((TopCat.toSSet.{u}.obj (TopCat.of X)) ⋙ sigmaConst.obj R_Z) ⋙ F ≅
        (TopCat.toSSet.{u}.obj (TopCat.of X)) ⋙ sigmaConst.obj R_Q :=
    NatIso.ofComponents isoObj fun {m₁ m₂} ψ ↦ by
      apply (isColimitOfPreserves F (coproductIsCoproduct _)).hom_ext
      intro ⟨sx⟩
      have hι : ∀ (m : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m),
          F.map (Sigma.ι (fun _ ↦ R_Z) s) ≫ (PreservesCoproduct.iso F (fun _ ↦ R_Z)).hom =
            Sigma.ι (fun _ ↦ F.obj R_Z) s := by
        intro m s
        rw [← cancel_mono (PreservesCoproduct.iso F (fun _ ↦ R_Z)).inv, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
      have hcol : ∀ (m : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m),
          Sigma.ι (fun _ ↦ F.obj R_Z) s ≫ (colim.mapIso (Discrete.natIso fun _ ↦ isoR)).hom =
            isoR.hom ≫ Sigma.ι (fun _ ↦ R_Q) s := fun m s ↦
        ι_colimMap (Discrete.natIso (F := Discrete.functor fun _ ↦ F.obj R_Z)
          (G := Discrete.functor fun _ ↦ R_Q) fun _ ↦ isoR).hom ⟨s⟩
      dsimp [isoObj, sigmaConst]
      rw [← Functor.map_comp_assoc]
      simp only [Sigma.ι_comp_map', Category.id_comp]
      rw [← Category.assoc, hι, ← Category.assoc, ← Category.assoc, hι]
      dsimp only [Sigma.mapIso]
      rw [hcol, hcol, Category.assoc, Sigma.ι_comp_map', Category.id_comp]
  have : Limits.PreservesBinaryBiproducts F :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let isoChain : (F.mapHomologicalComplex _).obj C_Z ≅ C_Q :=
    ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F).app _) ≪≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} ℚ)).mapIso isoSimp
  have hzeroZ : Limits.IsZero (C_Z.homology n) :=
    ModuleCat.isZero_iff_subsingleton.mpr hZ
  have hexZ : (C_Z.sc n).Exact :=
    (C_Z.sc n).exact_iff_isZero_homology.mpr hzeroZ
  have hexF : ((C_Z.sc n).map F).Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hexZ ⊢
    exact Module.Flat.lTensor_exact ℚ hexZ
  have hexQ : (C_Q.sc n).Exact :=
    ShortComplex.exact_of_iso ((HomologicalComplex.shortComplexFunctor _ _ n).mapIso isoChain) hexF
  exact ModuleCat.isZero_iff_subsingleton.mp ((C_Q.sc n).exact_iff_isZero_homology.mp hexQ)

/-- Every integrally acyclic space is rationally acyclic. -/
theorem acyclic_rationallyAcyclic [h : AcyclicSpace X] : RationallyAcyclicSpace X :=
  ⟨h.pathConnected, fun n hn ↦ singularHomology_rat_subsingleton_of_int n (h.vanish n hn)⟩

/-! ### Subsingleton collapses -/

/-- Every subsingleton space is aspherical. -/
theorem subsingleton_aspherical [Subsingleton X] : AsphericalSpace X := by
  refine ⟨fun x n _ ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
  refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ ?_
  have heq : f₁ = f₂ := Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  rw [heq]

/-- Every subsingleton space has abelian fundamental group. -/
theorem subsingleton_abelianFundamentalGroup [Subsingleton X] :
    AbelianFundamentalGroupSpace X := by
  refine ⟨fun x a b ↦ ?_⟩
  have hsub : Subsingleton (FundamentalGroup X x) := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with ⟨p⟩; rcases v with ⟨q⟩
    congr 1
    refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ ?_
    have h : γ₁ = γ₂ := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
    rw [h]
  exact Subsingleton.elim _ _

/-- Every subsingleton space has finite fundamental group. -/
theorem subsingleton_finiteFundamentalGroup [Subsingleton X] :
    FiniteFundamentalGroupSpace X := by
  refine ⟨fun x ↦ ?_⟩
  have : Subsingleton (FundamentalGroup X x) := by
    refine ⟨fun a b ↦ ?_⟩
    rcases a with ⟨p⟩; rcases b with ⟨q⟩
    congr 1
    refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ ?_
    have h : γ₁ = γ₂ := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
    rw [h]
  exact Finite.of_subsingleton

/-- Every subsingleton space has finitely generated fundamental group. -/
theorem subsingleton_finitelyGeneratedFundamentalGroup [Subsingleton X] :
    FinitelyGeneratedFundamentalGroupSpace X :=
  have := subsingleton_finiteFundamentalGroup (X := X)
  finiteFundamentalGroup_finitelyGeneratedFundamentalGroup

/-- Every subsingleton space has torsion-free fundamental group. -/
theorem subsingleton_torsionFreeFundamentalGroup [Subsingleton X] :
    TorsionFreeFundamentalGroupSpace X := by
  refine ⟨fun x g _ _ _ ↦ ?_⟩
  rcases g with ⟨p⟩
  change End.of p = End.of ⟦Path.refl x⟧
  congr 1
  refine Quotient.inductionOn p fun γ ↦ ?_
  have h : γ = Path.refl x := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
  rw [h]

/-- Every subsingleton space has trivial first homology. -/
theorem subsingleton_trivialFirstHomology [Subsingleton X] : TrivialFirstHomologySpace X := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨isEmpty_singularHomology_subsingleton ℤ 1⟩
  · have : ContractibleSpace X := nonempty_subsingleton_contractible
    exact ⟨contractible_singularHomology_subsingleton ℤ le_rfl⟩

/-- Every subsingleton space has torsion-free homology. -/
theorem subsingleton_torsionFreeHomology [Subsingleton X] : TorsionFreeHomologySpace X := by
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨fun n x _ _ _ ↦ ?_⟩
    have := isEmpty_singularHomology_subsingleton (X := X) ℤ n
    exact Subsingleton.elim x 0
  · have : ContractibleSpace X := nonempty_subsingleton_contractible
    have : AcyclicSpace X := contractible_acyclic
    exact acyclic_torsionFreeHomology

/-- Every subsingleton space has finitely generated total homology. -/
theorem subsingleton_finitelyGeneratedHomology [Subsingleton X] :
    FinitelyGeneratedHomologySpace X := by
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨⟨0, fun n _ ↦ isEmpty_singularHomology_subsingleton ℤ n⟩, fun n ↦ ?_⟩
    have := isEmpty_singularHomology_subsingleton (X := X) ℤ n
    exact module_finite_of_subsingleton
  · have : ContractibleSpace X := nonempty_subsingleton_contractible
    have : AcyclicSpace X := contractible_acyclic
    exact acyclic_finitelyGeneratedHomology

/-- Every subsingleton non-contractible space (i.e. empty space) has Euler characteristic zero. -/
theorem subsingleton_not_contractible_eulerCharacteristicZero [Subsingleton X]
    (hnc : ¬ContractibleSpace X) : EulerCharacteristicZeroSpace X := by
  have : IsEmpty X := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact hnc nonempty_subsingleton_contractible
  refine ⟨0, fun n _ ↦ isEmpty_singularHomology_subsingleton ℚ n, fun n ↦ ?_, by simp⟩
  have := isEmpty_singularHomology_subsingleton (X := X) ℚ n
  exact module_finite_of_subsingleton

/-- Every simply connected subsingleton space is contractible. -/
theorem subsingleton_simplyConnected_contractible [Subsingleton X] [SimplyConnectedSpace X] :
    ContractibleSpace X :=
  nonempty_subsingleton_contractible

/-- Every integrally acyclic subsingleton space is contractible. -/
theorem subsingleton_acyclic_contractible [Subsingleton X] [h : AcyclicSpace X] :
    ContractibleSpace X := by
  have := h.pathConnected
  exact nonempty_subsingleton_contractible

/-- Every rationally acyclic subsingleton space is contractible. -/
theorem subsingleton_rationallyAcyclic_contractible [Subsingleton X]
    [h : RationallyAcyclicSpace X] : ContractibleSpace X := by
  have := h.pathConnected
  exact nonempty_subsingleton_contractible

/-- Every subsingleton space with the homeomorphism fixed-point property is contractible. -/
theorem subsingleton_hfpp_contractible [Subsingleton X]
    [h : HomeomorphismFixedPointProperty X] : ContractibleSpace X := by
  obtain ⟨x, _⟩ := h.out (Homeomorph.refl X)
  have : Nonempty X := ⟨x⟩
  exact nonempty_subsingleton_contractible

end HomologyExclusions

/-! ### Part 3: Point-set CW-complex theory and homeomorphism-group exclusions -/

section CWPointSet

variable {X : Type u} [TopologicalSpace X]

/-- Shorthand for the open cell `(n, i)` of a CW-complex on `Set.univ`. -/
abbrev cwOpenCell [Topology.CWComplex (Set.univ : Set X)] (n : ℕ)
    (i : Topology.CWComplex.cell (Set.univ : Set X) n) : Set X :=
  Topology.RelCWComplex.openCell (C := (Set.univ : Set X)) (D := ∅) n i

/-- Shorthand for the closed cell `(n, i)` of a CW-complex on `Set.univ`. -/
abbrev cwClosedCell [Topology.CWComplex (Set.univ : Set X)] (n : ℕ)
    (i : Topology.CWComplex.cell (Set.univ : Set X) n) : Set X :=
  Topology.RelCWComplex.closedCell (C := (Set.univ : Set X)) (D := ∅) n i

/-- Every CW-complex is Hausdorff. -/
theorem cw_t2 [h : CWComplexSpace X] : T2Space X := h.t2

/-- A subset of a CW-complex is open iff its preimage in `closedBall 0 1` under every
characteristic map is open in `closedBall 0 1`. -/
theorem cw_isOpen_iff_preimage_closedBall [T2Space X] [hCW : Topology.CWComplex (Set.univ : Set X)]
    {U : Set X} :
    IsOpen U ↔ ∀ (n : ℕ) (i : hCW.cell n),
      IsOpen ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) ⁻¹' U) := by
  constructor
  · intro hUo n i
    exact hUo.preimage (hCW.continuousOn n i).domRestrict
  · intro hU
    rw [← isClosed_compl_iff]
    refine hCW.closed' Uᶜ (Set.subset_univ _) fun n i ↦ ?_
    have hcl : IsClosed ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦
      hCW.map n i v.val) ⁻¹' Uᶜ) :=
      (hU n i).isClosed_compl
    have hcmp : IsCompact ((Subtype.val : Metric.closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ) ''
        ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) ⁻¹' Uᶜ)) :=
      (hcl.isCompact).image continuous_subtype_val
    have himg : Uᶜ ∩ hCW.map n i '' Metric.closedBall 0 1 =
        hCW.map n i '' ((Subtype.val : Metric.closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ) ''
          ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) ⁻¹' Uᶜ)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage,
        Subtype.exists]
      constructor
      · rintro ⟨hxU, v, hv, rfl⟩
        exact ⟨v, ⟨v, hv, hxU, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, hxU, rfl⟩, rfl⟩
        exact ⟨hxU, v, hv, rfl⟩
    rw [himg]
    have hsub : ((Subtype.val : Metric.closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ) ''
        ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) ⁻¹' Uᶜ)) ⊆
        Metric.closedBall 0 1 := by
      rintro _ ⟨v, _, rfl⟩; exact v.property
    exact (hcmp.image_of_continuousOn ((hCW.continuousOn n i).mono hsub)).isClosed

/-- Every CW-complex is locally path-connected. -/
theorem cw_locallyPathConnected [h : CWComplexSpace X] : LocallyPathConnectedSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  refine locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr fun x U hUo ↦ ?_
  rw [cw_isOpen_iff_preimage_closedBall]
  intro n i
  rw [isOpen_iff_mem_nhds]
  intro v hv
  let f : C(Metric.closedBall (0 : Fin n → ℝ) 1, X) :=
    ⟨fun w ↦ hCW.map n i w.val, (hCW.continuousOn n i).domRestrict⟩
  have hfv : f v ∈ pathComponentIn U x := hv
  have hvU : v ∈ f ⁻¹' U := (pathComponentIn_subset : pathComponentIn U x ⊆ U) hfv
  have hpreU : IsOpen (f ⁻¹' U) := hUo.preimage f.continuous
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  obtain ⟨V, ⟨hVo, hvV, hVpc⟩, hVU⟩ :=
    (isOpen_isPathConnected_basis v).mem_iff.mp (hpreU.mem_nhds hvU)
  refine Filter.mem_of_superset (hVo.mem_nhds hvV) fun w hw ↦ ?_
  obtain ⟨γ, hγ⟩ := hVpc.joinedIn v hvV w hw
  have hjoin : JoinedIn U (f v) (f w) :=
    ⟨γ.map f.continuous, fun t ↦ hVU (hγ t)⟩
  exact JoinedIn.trans hfv hjoin

/-- Every CW-complex is locally connected. -/
theorem cw_locallyConnected [CWComplexSpace X] : LocallyConnectedSpace X := by
  have := cw_locallyPathConnected (X := X)
  infer_instance

/-- Every connected CW-complex is path-connected (`PathPreconnectedSpace`). -/
theorem cw_connected_pathPreconnected [CWComplexSpace X] [PreconnectedSpace X] :
    PathPreconnectedSpace X := by
  have := cw_locallyPathConnected (X := X)
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨fun x ↦ IsEmpty.elim ‹_› x⟩
  · have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr ⟨inferInstance⟩
    exact ⟨PathConnectedSpace.joined⟩

/-- Every connected nonempty CW-complex is `PathConnectedSpace`. -/
theorem cw_connected_nonempty_pathConnected [CWComplexSpace X] [PreconnectedSpace X]
    [Nonempty X] : PathConnectedSpace X := by
  have := cw_locallyPathConnected (X := X)
  exact pathConnectedSpace_iff_connectedSpace.mpr ⟨inferInstance⟩

/-- Every connected non-subsingleton CW-complex whose fundamental group is both finite and
torsion-free is simply connected. -/
theorem cw_connected_finite_torsionFree_not_subsingleton_simplyConnected [CWComplexSpace X]
    [PreconnectedSpace X] [FiniteFundamentalGroupSpace X] [TorsionFreeFundamentalGroupSpace X]
    (hns : ¬Subsingleton X) : SimplyConnectedSpace X := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hns inferInstance
  have : PathConnectedSpace X := cw_connected_nonempty_pathConnected
  exact pathConnected_finite_torsionFree_simplyConnected

/-- A subset of a CW-complex meeting every open cell in at most one point is closed and
discrete. -/
theorem cw_isClosed_of_subsingleton_inter_openCell [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] {S : Set X}
    (hS : ∀ (n : ℕ) (i : hCW.cell n), (S ∩ cwOpenCell n i).Subsingleton) : IsClosed S := by
  refine hCW.closed' S (Set.subset_univ _) fun n i ↦ ?_
  -- Each closed cell meets only finitely many open cells (itself + finitely many lower open cells).
  obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell (C :=
    (Set.univ : Set X)) n i
  have hfin : (S ∩ cwClosedCell n i).Finite := by
    have hcov : S ∩ cwClosedCell n i ⊆
        (S ∩ cwOpenCell n i) ∪
          ⋃ (m : Fin n), ⋃ (j ∈ J m.val), (S ∩ cwOpenCell m.val j) := by
      intro x ⟨hxS, hxcl⟩
      dsimp only [cwClosedCell] at hxcl
      rw [← Topology.RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxcl
      rcases hxcl with hfr | hop
      · right
        have hm := hJ hfr
        simp only [Set.mem_iUnion, exists_prop] at hm ⊢
        obtain ⟨m, hmn, j, hj, hxj⟩ := hm
        exact ⟨⟨m, hmn⟩, j, hj, hxS, hxj⟩
      · exact Or.inl ⟨hxS, hop⟩
    refine Set.Finite.subset ?_ hcov
    refine (hS n i).finite.union ?_
    exact Set.finite_iUnion fun m ↦ Set.Finite.biUnion (Finset.finite_toSet (J m.val))
      fun j _ ↦ (hS m.val j).finite
  exact hfin.isClosed

/-- Every compact subset of a CW-complex meets only finitely many open cells. -/
theorem cw_isCompact_finite_openCells [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] {K : Set X} (hK : IsCompact K) :
    {c : Σ n, hCW.cell n | (K ∩ cwOpenCell c.1 c.2).Nonempty}.Finite := by
  classical
  let A : Set (Σ n, hCW.cell n) := {c | (K ∩ cwOpenCell c.1 c.2).Nonempty}
  choose x hx using fun c : A ↦ c.property
  have hinj : Function.Injective x := by
    intro c₁ c₂ hEq
    by_contra hne
    have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ c₁.val) (Set.mem_univ c₂.val)
      (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj (hx c₁).2 (hEq ▸ (hx c₂).2)
  have hsub : Set.range x ⊆ K := by
    rintro _ ⟨c, rfl⟩; exact (hx c).1
  have hclosed_sub : ∀ T : Set X, T ⊆ Set.range x → IsClosed T := by
    intro T hT
    refine cw_isClosed_of_subsingleton_inter_openCell fun n i a ⟨haT, haO⟩ b ⟨hbT, hbO⟩ ↦ ?_
    rcases hT haT with ⟨c₁, rfl⟩
    rcases hT hbT with ⟨c₂, rfl⟩
    have hc1 : c₁.val = ⟨n, i⟩ := by
      by_contra hne
      have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ c₁.val) (Set.mem_univ ⟨n, i⟩) hne
      exact Set.disjoint_left.mp hdisj (hx c₁).2 haO
    have hc2 : c₂.val = ⟨n, i⟩ := by
      by_contra hne
      have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ c₂.val) (Set.mem_univ ⟨n, i⟩) hne
      exact Set.disjoint_left.mp hdisj (hx c₂).2 hbO
    rw [Subtype.ext (hc1.trans hc2.symm)]
  have hdisc : DiscreteTopology (Set.range x) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨y, hy⟩
    rw [isOpen_induced_iff]
    refine ⟨(Set.range x \ {y})ᶜ, (hclosed_sub _ sdiff_subset).isOpen_compl, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      not_and, not_not, Subtype.mk.injEq]
    exact ⟨fun h ↦ h hz, fun h _ ↦ h⟩
  have hcmp : IsCompact (Set.range x) := hK.of_isClosed_subset (hclosed_sub _ Subset.rfl) hsub
  have hfin_range : (Set.range x).Finite := by
    have : CompactSpace (Set.range x) := isCompact_iff_compactSpace.mp hcmp
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun y : Set.range x ↦ ({y} : Set (Set.range x)))
      (fun y ↦ isOpen_discrete {y})
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Set.mem_singleton y⟩)
    have hsub_t : (Set.univ : Set (Set.range x)) ⊆ t := fun y hy ↦ by
      have := ht hy
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at this
      obtain ⟨z, hzt, rfl⟩ := this
      exact hzt
    have : Finite (Set.range x) := Set.finite_univ_iff.mp (t.finite_toSet.subset hsub_t)
    exact Set.finite_coe_iff.mp inferInstance
  have : Finite (Set.range x) := hfin_range.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective (fun c : A ↦ (⟨x c, c, rfl⟩ : Set.range x))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h)))

/-- Every compact CW-complex has finitely many cells (`CWComplex.Finite`). -/
theorem cw_compact_finiteCells [T2Space X] [hCW : Topology.CWComplex (Set.univ : Set X)]
    [CompactSpace X] : Topology.CWComplex.Finite (Set.univ : Set X) := by
  rw [Topology.CWComplex.finite_iff_finite_cells]
  have hfin := cw_isCompact_finite_openCells (K := (Set.univ : Set X)) isCompact_univ
  have heq : {c : Σ n, hCW.cell n | (Set.univ ∩ cwOpenCell c.1 c.2).Nonempty} = Set.univ := by
    ext ⟨n, i⟩
    simp [cwOpenCell, Topology.RelCWComplex.openCell_nonempty (C := (Set.univ : Set X)) (D :=
      ∅) n i]
  rw [heq] at hfin
  exact Set.finite_univ_iff.mp hfin

/-- Every compact CW-complex is locally compact. -/
theorem cw_compact_locallyCompact [h : CWComplexSpace X] [CompactSpace X] :
    LocallyCompactSpace X := by
  have : T2Space X := h.t2
  infer_instance

/-- Every compact CW-complex is separable. -/
theorem cw_compact_separable [h : CWComplexSpace X] [CompactSpace X] : SeparableSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have hsep_cell : ∀ c : Σ n, hCW.cell n, IsSeparable (cwClosedCell c.1 c.2) := fun ⟨n, i⟩ ↦ by
    have : SeparableSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := inferInstance
    obtain ⟨D, hDc, hDd⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : Fin n → ℝ) 1)
    refine ⟨(fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) '' D,
      hDc.image _, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    have hvcl : (⟨v, hv⟩ : Metric.closedBall (0 : Fin n → ℝ) 1) ∈ closure D := hDd ⟨v, hv⟩
    exact image_closure_subset_closure_image (hCW.continuousOn n i).domRestrict
      (Set.mem_image_of_mem _ hvcl)
  have hsep_univ : IsSeparable (Set.univ : Set X) := by
    have hunion : (⋃ c : Σ n, hCW.cell n, cwClosedCell c.1 c.2) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
        rw [hCW.union']; exact Set.mem_univ x
      simp only [Set.mem_iUnion] at hx
      obtain ⟨n, i, hxi⟩ := hx
      exact ⟨⟨n, i⟩, hxi⟩
    rw [← hunion]
    exact isSeparable_iUnion.mpr hsep_cell
  exact isSeparable_univ_iff.mp hsep_univ

/-- Every locally compact CW-complex has a compact-open topological homeomorphism group (Arens's
theorem). -/
theorem cw_locallyCompact_compactOpenHomeoGroup [h : CWComplexSpace X] [LocallyCompactSpace X] :
    CompactOpenHomeoGroup X := by
  have : T2Space X := h.t2
  have : LocallyConnectedSpace X := cw_locallyConnected
  exact TopologyByExample.HomeoGroups.locallyCompact_locallyConnected_t2_compactOpenHomeoGroup

/-- Every connected locally compact CW-complex is separable (it has countably many cells). -/
theorem cw_connected_locallyCompact_separable [h : CWComplexSpace X] [PreconnectedSpace X]
    [LocallyCompactSpace X] : SeparableSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  obtain ⟨x₀⟩ := hne
  -- Every point has a compact neighbourhood, which meets only finitely many open cells.
  -- Hence every closed cell (compact) meets the closures of only finitely many open cells!
  have hnbhd_fin : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      {c : Σ n, hCW.cell n | (U ∩ cwOpenCell c.1 c.2).Nonempty}.Finite := by
    intro x
    obtain ⟨K, hKcmp, hKnhds⟩ := exists_compact_mem_nhds x
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKnhds, ?_⟩
    exact (cw_isCompact_finite_openCells hKcmp).subset fun c ⟨y, hyU, hyO⟩ ↦
      ⟨y, interior_subset hyU, hyO⟩
  -- Define `adj c₁ c₂`: closed cells `c₁` and `c₂` intersect.
  -- Every cell has finitely many neighbours!
  have hcell_nbhd_fin : ∀ c : Σ n, hCW.cell n,
      {d : Σ n, hCW.cell n | (cwClosedCell c.1 c.2 ∩ cwClosedCell d.1 d.2).Nonempty}.Finite := by
    intro c
    have hK : IsCompact (cwClosedCell c.1 c.2) := Topology.RelCWComplex.isCompact_closedCell
    choose U hUo hxU hUfin using hnbhd_fin
    obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover U (fun x _ ↦ (hUo x).mem_nhds (hxU x))
    let W : Set X := ⋃ x ∈ t, U x
    have hWo : IsOpen W := isOpen_biUnion fun x _ ↦ hUo x
    have hKW : cwClosedCell c.1 c.2 ⊆ W := ht
    have hWfin : {d : Σ n, hCW.cell n | (W ∩ cwOpenCell d.1 d.2).Nonempty}.Finite := by
      have hsub : {d : Σ n, hCW.cell n | (W ∩ cwOpenCell d.1 d.2).Nonempty} ⊆
          ⋃ x ∈ t, {d : Σ n, hCW.cell n | (U x ∩ cwOpenCell d.1 d.2).Nonempty} := by
        rintro d ⟨y, hyW, hyO⟩
        simp only [W, Set.mem_iUnion, exists_prop] at hyW ⊢
        obtain ⟨x, hxt, hyUx⟩ := hyW
        exact ⟨x, hxt, y, hyUx, hyO⟩
      exact (t.finite_toSet.biUnion fun x _ ↦ hUfin x).subset hsub
    refine hWfin.subset fun d ⟨y, hyc, hyd⟩ ↦ ?_
    have hyW : y ∈ W := hKW hyc
    have hycl : y ∈ closure (cwOpenCell d.1 d.2) := by
      rwa [Topology.RelCWComplex.closure_openCell_eq_closedCell]
    exact mem_closure_iff.mp hycl W hWo hyW
  -- Pick a starting cell `c₀` containing `x₀`, and build the countable reachable set of cells.
  have hx₀_mem : x₀ ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
    rw [hCW.union']; exact Set.mem_univ x₀
  simp only [Set.mem_iUnion] at hx₀_mem
  obtain ⟨n₀, i₀, hx₀c⟩ := hx₀_mem
  let step : Set (Σ n, hCW.cell n) → Set (Σ n, hCW.cell n) := fun S ↦
    S ∪ ⋃ c ∈ S, {d | (cwClosedCell c.1 c.2 ∩ cwClosedCell d.1 d.2).Nonempty}
  let seq : ℕ → Set (Σ n, hCW.cell n) := Nat.rec {⟨n₀, i₀⟩} (fun _ S ↦ step S)
  have hseq_cnt : ∀ k, (seq k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_singleton _
    | succ k ih =>
      exact ih.union (ih.biUnion fun c _ ↦ (hcell_nbhd_fin c).countable)
  let R : Set (Σ n, hCW.cell n) := ⋃ k, seq k
  have hR_cnt : R.Countable := Set.countable_iUnion hseq_cnt
  let Y : Set X := ⋃ c ∈ R, cwClosedCell c.1 c.2
  -- Show `Y` is clopen!
  have hY_closed : IsClosed Y := by
    refine hCW.closed' Y (Set.subset_univ _) fun n i ↦ ?_
    change IsClosed (Y ∩ cwClosedCell n i)
    have hEq : Y ∩ cwClosedCell n i =
        ⋃ c ∈ R ∩ {d | (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty},
          (cwClosedCell c.1 c.2 ∩ cwClosedCell n i) := by
      ext x
      simp only [Y, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨c, hcR, hxc⟩, hxi⟩
        exact ⟨c, ⟨hcR, ⟨x, hxc, hxi⟩⟩, hxc, hxi⟩
      · rintro ⟨c, ⟨hcR, _⟩, hxc, hxi⟩
        exact ⟨⟨c, hcR, hxc⟩, hxi⟩
    rw [hEq]
    have hfin : (R ∩ {d | (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty}).Finite :=
      (hcell_nbhd_fin ⟨n, i⟩).subset fun d ⟨_, hd⟩ ↦ by
        change (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty at hd
        change (cwClosedCell n i ∩ cwClosedCell d.1 d.2).Nonempty
        rwa [Set.inter_comm]
    exact hfin.isClosed_biUnion fun c _ ↦
      Topology.RelCWComplex.isClosed_closedCell.inter Topology.RelCWComplex.isClosed_closedCell
  have hYc_closed : IsClosed Yᶜ := by
    refine hCW.closed' Yᶜ (Set.subset_univ _) fun n i ↦ ?_
    change IsClosed (Yᶜ ∩ cwClosedCell n i)
    by_cases hmem : ⟨n, i⟩ ∈ R
    · have hemp : Yᶜ ∩ cwClosedCell n i = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hxY hxi
        exact hxY (Set.mem_iUnion₂.mpr ⟨⟨n, i⟩, hmem, hxi⟩)
      rw [hemp]
      exact isClosed_empty
    · have hdisj : Disjoint Y (cwClosedCell n i) := by
        rw [Set.disjoint_left]
        intro x hxY hxi
        simp only [Y, Set.mem_iUnion, exists_prop] at hxY
        obtain ⟨c, hcR, hxc⟩ := hxY
        obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hcR
        have hstep : ⟨n, i⟩ ∈ seq (k + 1) :=
          Or.inr (Set.mem_biUnion hck ⟨x, hxc, hxi⟩)
        exact hmem (Set.mem_iUnion.mpr ⟨k + 1, hstep⟩)
      have hEq : Yᶜ ∩ cwClosedCell n i = cwClosedCell n i :=
        Set.inter_eq_right.mpr hdisj.subset_compl_left
      rw [hEq]
      exact Topology.RelCWComplex.isClosed_closedCell
  have hY_clopen : IsClopen Y := ⟨hY_closed, isClosed_compl_iff.mp hYc_closed⟩
  have hY_ne : Y.Nonempty :=
    ⟨x₀, Set.mem_biUnion (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩) hx₀c⟩
  have hY_univ : Y = Set.univ := hY_clopen.eq_univ hY_ne
  -- Each closed cell is separable, and `R` is countable, so `Y = univ` is separable!
  have hsep_cell : ∀ c : Σ n, hCW.cell n, IsSeparable (cwClosedCell c.1 c.2) := fun ⟨n, i⟩ ↦ by
    have : SeparableSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := inferInstance
    obtain ⟨D, hDc, hDd⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : Fin n → ℝ) 1)
    refine ⟨(fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) '' D,
      hDc.image _, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact image_closure_subset_closure_image (hCW.continuousOn n i).domRestrict
      (Set.mem_image_of_mem _ (hDd ⟨v, hv⟩))
  have hsep_univ : IsSeparable (Set.univ : Set X) := by
    rw [← hY_univ]
    have : Countable R := hR_cnt.to_subtype
    have : Y = ⋃ c : R, cwClosedCell c.val.1 c.val.2 := by
      ext x; simp [Y]
    rw [this]
    exact isSeparable_iUnion.mpr fun c ↦ hsep_cell c.val
  exact isSeparable_univ_iff.mp hsep_univ

/-- Every compact CW-complex is metrizable (compact, Hausdorff, and second-countable). -/
theorem cw_compact_metrizable [h : CWComplexSpace X] [CompactSpace X] : MetrizableSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  -- A finite union of compact metrizable closed cells is a quotient of a finite disjoint sum of
  -- compact balls `Σ c, closedBall 0 1` by a closed map (continuous from compact to `T2`), hence
  -- second-countable and therefore metrizable by Urysohn's metrization theorem!
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  let Q := Σ c : Σ n, hCW.cell n, Metric.closedBall (0 : Fin c.1 → ℝ) 1
  let π : Q → X := fun p ↦ hCW.map p.1.1 p.1.2 p.2.val
  have hπ_cont : Continuous π :=
    continuous_sigma fun c ↦ (hCW.continuousOn c.1 c.2).domRestrict
  have hπ_surj : Surjective π := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
      rw [hCW.union']; exact Set.mem_univ x
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, i, v, hv, rfl⟩ := hx
    exact ⟨⟨⟨n, i⟩, ⟨v, hv⟩⟩, rfl⟩
  have : CompactSpace Q := by
    have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
    infer_instance
  have : SecondCountableTopology Q := by
    have : Countable (Σ n, hCW.cell n) := inferInstance
    infer_instance
  have hπ_closed : IsClosedMap π := hπ_cont.isClosedMap
  -- Build a countable network / countable base for `X` from a countable base of `Q` using that
  -- `π` is a closed surjection from compact second-countable `Q` to compact `T2` `X`.
  obtain ⟨B, hBc, hBopen, hBbase⟩ := exists_countable_basis Q
  let finB : Set (Set Q) := {W | ∃ F : Finset (Set Q), (∀ U ∈ F, U ∈ B) ∧ W = ⋃ U ∈ F, U}
  have hfinB_cnt : finB.Countable := by
    let g : Finset B → Set Q := fun F ↦ ⋃ U ∈ F, (U : Set Q)
    have hsub : finB ⊆ Set.range g := by
      rintro W ⟨F, hFB, rfl⟩
      classical
      let F' : Finset B := F.attach.image fun p ↦ (⟨p.val, hFB p.val p.property⟩ : B)
      refine ⟨F', ?_⟩
      ext q
      simp only [g, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨U, hU, hqU⟩
        rcases Finset.mem_image.mp hU with ⟨p, _, rfl⟩
        exact ⟨p.val, p.property, hqU⟩
      · rintro ⟨V, hV, hqV⟩
        exact ⟨⟨V, hFB V hV⟩,
          Finset.mem_image.mpr ⟨⟨V, hV⟩, Finset.mem_attach _ _, rfl⟩, hqV⟩
    have : Countable B := hBc.to_subtype
    exact (Set.countable_range g).mono hsub
  let BX : Set (Set X) := (fun W ↦ (π '' Wᶜ)ᶜ) '' finB
  have hBX_cnt : BX.Countable := hfinB_cnt.image _
  have hBX_base : IsTopologicalBasis BX := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨W, ⟨F, hFB, rfl⟩, rfl⟩
      have hWo : IsOpen (⋃ U ∈ F, U) := isOpen_biUnion fun U hU ↦ hBbase.isOpen (hFB U hU)
      exact (hπ_closed _ hWo.isClosed_compl).isOpen_compl
    · intro x O hxO hOo
      have hfib_cmp : IsCompact (π ⁻¹' {x}) :=
        (isClosed_singleton.preimage hπ_cont).isCompact
      have hsub : π ⁻¹' {x} ⊆ π ⁻¹' O := fun q hq ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
        simpa [hq] using hxO
      have hcov : ∀ q : Q, q ∈ π ⁻¹' {x} → ∃ U ∈ B, q ∈ U ∧ U ⊆ π ⁻¹' O := fun q hq ↦
        hBbase.mem_nhds_iff.mp ((hOo.preimage hπ_cont).mem_nhds (hsub hq))
      classical
      let Uq : Q → Set Q := fun q ↦
        if hq : q ∈ π ⁻¹' {x} then (hcov q hq).choose else Set.univ
      have hUq_mem : ∀ q (hq : q ∈ π ⁻¹' {x}), Uq q ∈ B := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.1
      have hUq_q : ∀ q (hq : q ∈ π ⁻¹' {x}), q ∈ Uq q := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.2.1
      have hUq_sub : ∀ q (hq : q ∈ π ⁻¹' {x}), Uq q ⊆ π ⁻¹' O := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.2.2
      obtain ⟨t, ht_sub, ht⟩ := hfib_cmp.elim_nhds_subcover Uq
        (fun q hq ↦ (hBbase.isOpen (hUq_mem q hq)).mem_nhds (hUq_q q hq))
      let F : Finset (Set Q) := t.image Uq
      let W : Set Q := ⋃ V ∈ F, V
      have hWmem : W ∈ finB := ⟨F, fun V hV ↦ by
        rcases Finset.mem_image.mp hV with ⟨q, hqt, rfl⟩; exact hUq_mem q (ht_sub q hqt), rfl⟩
      refine ⟨(π '' Wᶜ)ᶜ, ⟨W, hWmem, rfl⟩, ?_, ?_⟩
      · intro hx
        rcases hx with ⟨q, hqWc, hqx⟩
        have hqW : q ∈ W := by
          have := ht (show q ∈ π ⁻¹' {x} from hqx)
          simp only [Set.mem_iUnion, exists_prop] at this
          obtain ⟨q', hq't, hqU'⟩ := this
          exact Set.mem_biUnion (Finset.mem_image_of_mem _ hq't) hqU'
        exact hqWc hqW
      · intro y hy
        obtain ⟨q, rfl⟩ := hπ_surj y
        have hqW : q ∈ W := by
          by_contra hqWc
          exact hy ⟨q, hqWc, rfl⟩
        simp only [W, Set.mem_iUnion, exists_prop] at hqW
        obtain ⟨V, hVF, hqV⟩ := hqW
        rcases Finset.mem_image.mp hVF with ⟨q', hq't, rfl⟩
        exact hUq_sub q' (ht_sub q' hq't) hqV
  have : SecondCountableTopology X := ⟨⟨BX, hBX_cnt, hBX_base.eq_generateFrom⟩⟩
  exact metrizableSpace_of_t3_secondCountable X

/-- Every compact subset of a CW-complex is second-countable. -/
private theorem cw_isCompact_secondCountable [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] {K : Set X} (hK : IsCompact K) :
    SecondCountableTopology K := by
  have hfin := cw_isCompact_finite_openCells hK
  let S : Set (Σ n, hCW.cell n) := {c | (K ∩ cwOpenCell c.1 c.2).Nonempty}
  have : Finite S := hfin.to_subtype
  let Q := Σ c : S, Metric.closedBall (0 : Fin c.val.1 → ℝ) 1
  let π : Q → X := fun p ↦ hCW.map p.1.val.1 p.1.val.2 p.2.val
  have hπ_cont : Continuous π :=
    continuous_sigma fun c ↦ (hCW.continuousOn c.val.1 c.val.2).domRestrict
  have hK_sub : K ⊆ Set.range π := by
    intro x hxK
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by
      have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
        Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
      rw [hEq]
      exact Set.mem_univ x
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, i, v, hv, rfl⟩ := hx
    have hmem : (⟨n, i⟩ : Σ m, hCW.cell m) ∈ S := ⟨_, hxK, v, hv, rfl⟩
    exact ⟨⟨⟨⟨n, i⟩, hmem⟩, ⟨v, Metric.ball_subset_closedBall hv⟩⟩, rfl⟩
  let QK : Set Q := π ⁻¹' K
  have hQK_cmp : IsCompact QK := by
    have : Fintype S := Fintype.ofFinite S
    have : CompactSpace Q := inferInstance
    exact (hK.isClosed.preimage hπ_cont).isCompact
  have : SecondCountableTopology Q := by
    have : Countable S := inferInstance
    infer_instance
  have : CompactSpace QK := isCompact_iff_compactSpace.mp hQK_cmp
  have : SecondCountableTopology QK := inferInstance
  let πK : QK → K := fun q ↦ ⟨π q.val, q.property⟩
  have hπK_cont : Continuous πK := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hπK_surj : Surjective πK := fun ⟨x, hx⟩ ↦ by
    obtain ⟨q, rfl⟩ := hK_sub hx
    exact ⟨⟨q, hx⟩, rfl⟩
  have hπK_closed : IsClosedMap πK := hπK_cont.isClosedMap
  obtain ⟨B, hBc, _, hBbase⟩ := exists_countable_basis QK
  let finB : Set (Set QK) := {W | ∃ F : Finset (Set QK), (∀ U ∈ F, U ∈ B) ∧ W = ⋃ U ∈ F, U}
  have hfinB_cnt : finB.Countable := by
    let g : Finset B → Set QK := fun F ↦ ⋃ U ∈ F, (U : Set QK)
    have hsub : finB ⊆ Set.range g := by
      rintro W ⟨F, hFB, rfl⟩
      classical
      refine ⟨F.attach.image fun p ↦ (⟨p.val, hFB p.val p.property⟩ : B), ?_⟩
      ext q
      simp only [g, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨U, hU, hqU⟩
        rcases Finset.mem_image.mp hU with ⟨p, _, rfl⟩
        exact ⟨p.val, p.property, hqU⟩
      · rintro ⟨V, hV, hqV⟩
        exact ⟨⟨V, hFB V hV⟩,
          Finset.mem_image.mpr ⟨⟨V, hV⟩, Finset.mem_attach _ _, rfl⟩, hqV⟩
    have : Countable B := hBc.to_subtype
    exact (Set.countable_range g).mono hsub
  let BK : Set (Set K) := (fun W ↦ (πK '' Wᶜ)ᶜ) '' finB
  have hBK_base : IsTopologicalBasis BK := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨W, ⟨F, hFB, rfl⟩, rfl⟩
      have hWo : IsOpen (⋃ U ∈ F, U) := isOpen_biUnion fun U hU ↦ hBbase.isOpen (hFB U hU)
      exact (hπK_closed _ hWo.isClosed_compl).isOpen_compl
    · intro x O hxO hOo
      have hfib_cmp : IsCompact (πK ⁻¹' {x}) := (isClosed_singleton.preimage hπK_cont).isCompact
      have hcov : ∀ q : QK, q ∈ πK ⁻¹' {x} → ∃ U ∈ B, q ∈ U ∧ U ⊆ πK ⁻¹' O := fun q hq ↦
        hBbase.mem_nhds_iff.mp ((hOo.preimage hπK_cont).mem_nhds (by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
          simpa [hq] using hxO))
      classical
      let Uq : QK → Set QK := fun q ↦
        if hq : q ∈ πK ⁻¹' {x} then (hcov q hq).choose else Set.univ
      have hUq_mem : ∀ q (hq : q ∈ πK ⁻¹' {x}), Uq q ∈ B := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.1
      have hUq_q : ∀ q (hq : q ∈ πK ⁻¹' {x}), q ∈ Uq q := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.2.1
      have hUq_sub : ∀ q (hq : q ∈ πK ⁻¹' {x}), Uq q ⊆ πK ⁻¹' O := fun q hq ↦ by
        simp only [Uq, hq, ↓reduceDIte]; exact (hcov q hq).choose_spec.2.2
      obtain ⟨t, ht_sub, ht⟩ := hfib_cmp.elim_nhds_subcover Uq
        (fun q hq ↦ (hBbase.isOpen (hUq_mem q hq)).mem_nhds (hUq_q q hq))
      let F : Finset (Set QK) := t.image Uq
      let W : Set QK := ⋃ V ∈ F, V
      have hWmem : W ∈ finB := ⟨F, fun V hV ↦ by
        rcases Finset.mem_image.mp hV with ⟨q, hqt, rfl⟩; exact hUq_mem q (ht_sub q hqt), rfl⟩
      refine ⟨(πK '' Wᶜ)ᶜ, ⟨W, hWmem, rfl⟩, ?_, ?_⟩
      · rintro ⟨q, hqWc, hqx⟩
        have := ht (show q ∈ πK ⁻¹' {x} from hqx)
        simp only [Set.mem_iUnion, exists_prop] at this
        obtain ⟨q', hq't, hqU'⟩ := this
        exact hqWc (Set.mem_biUnion (Finset.mem_image_of_mem _ hq't) hqU')
      · intro y hy
        obtain ⟨q, rfl⟩ := hπK_surj y
        have hqW : q ∈ W := by by_contra hqWc; exact hy ⟨q, hqWc, rfl⟩
        simp only [W, Set.mem_iUnion, exists_prop] at hqW
        obtain ⟨V, hVF, hqV⟩ := hqW
        rcases Finset.mem_image.mp hVF with ⟨q', hq't, rfl⟩
        exact hUq_sub q' (ht_sub q' hq't) hqV
  exact ⟨⟨BK, hfinB_cnt.image _, hBK_base.eq_generateFrom⟩⟩

/-- Every connected locally compact CW-complex is `σ`-compact. -/
private theorem cw_connected_locallyCompact_sigmaCompact [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] [PreconnectedSpace X] [LocallyCompactSpace X] :
    SigmaCompactSpace X := by
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  obtain ⟨x₀⟩ := hne
  have hnbhd_fin : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      {c : Σ n, hCW.cell n | (U ∩ cwOpenCell c.1 c.2).Nonempty}.Finite := by
    intro x
    obtain ⟨K, hKcmp, hKnhds⟩ := exists_compact_mem_nhds x
    exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKnhds,
      (cw_isCompact_finite_openCells hKcmp).subset fun c ⟨y, hyU, hyO⟩ ↦
        ⟨y, interior_subset hyU, hyO⟩⟩
  have hcell_nbhd_fin : ∀ c : Σ n, hCW.cell n,
      {d : Σ n, hCW.cell n |
        (cwClosedCell c.1 c.2 ∩ cwClosedCell d.1 d.2).Nonempty}.Finite := by
    intro c
    have hK : IsCompact (cwClosedCell c.1 c.2) := Topology.RelCWComplex.isCompact_closedCell
    choose U hUo hxU hUfin using hnbhd_fin
    obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover U (fun x _ ↦ (hUo x).mem_nhds (hxU x))
    let W : Set X := ⋃ x ∈ t, U x
    have hWo : IsOpen W := isOpen_biUnion fun x _ ↦ hUo x
    have hWfin : {d : Σ n, hCW.cell n | (W ∩ cwOpenCell d.1 d.2).Nonempty}.Finite := by
      refine (t.finite_toSet.biUnion fun x _ ↦ hUfin x).subset ?_
      rintro d ⟨y, hyW, hyO⟩
      simp only [W, Set.mem_iUnion, exists_prop] at hyW ⊢
      obtain ⟨x, hxt, hyUx⟩ := hyW
      exact ⟨x, hxt, y, hyUx, hyO⟩
    refine hWfin.subset fun d ⟨y, hyc, hyd⟩ ↦ ?_
    exact mem_closure_iff.mp (by rwa [Topology.RelCWComplex.closure_openCell_eq_closedCell])
      W hWo (ht hyc)
  have hx₀_mem : x₀ ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
    rw [hCW.union']; exact Set.mem_univ x₀
  simp only [Set.mem_iUnion] at hx₀_mem
  obtain ⟨n₀, i₀, hx₀c⟩ := hx₀_mem
  let step : Set (Σ n, hCW.cell n) → Set (Σ n, hCW.cell n) := fun S ↦
    S ∪ ⋃ c ∈ S, {d | (cwClosedCell c.1 c.2 ∩ cwClosedCell d.1 d.2).Nonempty}
  let seq : ℕ → Set (Σ n, hCW.cell n) := Nat.rec {⟨n₀, i₀⟩} (fun _ S ↦ step S)
  have hseq_cnt : ∀ k, (seq k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_singleton _
    | succ k ih => exact ih.union (ih.biUnion fun c _ ↦ (hcell_nbhd_fin c).countable)
  let R : Set (Σ n, hCW.cell n) := ⋃ k, seq k
  let Y : Set X := ⋃ c ∈ R, cwClosedCell c.1 c.2
  have hY_closed : IsClosed Y := by
    refine hCW.closed' Y (Set.subset_univ _) fun n i ↦ ?_
    change IsClosed (Y ∩ cwClosedCell n i)
    have hEq : Y ∩ cwClosedCell n i =
        ⋃ c ∈ R ∩ {d | (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty},
          (cwClosedCell c.1 c.2 ∩ cwClosedCell n i) := by
      ext x; simp only [Y, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨c, hcR, hxc⟩, hxi⟩ ↦ ⟨c, ⟨hcR, ⟨x, hxc, hxi⟩⟩, hxc, hxi⟩,
        fun ⟨c, ⟨hcR, _⟩, hxc, hxi⟩ ↦ ⟨⟨c, hcR, hxc⟩, hxi⟩⟩
    rw [hEq]
    have hfin : (R ∩ {d | (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty}).Finite :=
      (hcell_nbhd_fin ⟨n, i⟩).subset fun d ⟨_, hd⟩ ↦ by
        change (cwClosedCell d.1 d.2 ∩ cwClosedCell n i).Nonempty at hd
        change (cwClosedCell n i ∩ cwClosedCell d.1 d.2).Nonempty
        rwa [Set.inter_comm]
    exact hfin.isClosed_biUnion fun _ _ ↦
      Topology.RelCWComplex.isClosed_closedCell.inter Topology.RelCWComplex.isClosed_closedCell
  have hYc_closed : IsClosed Yᶜ := by
    refine hCW.closed' Yᶜ (Set.subset_univ _) fun n i ↦ ?_
    change IsClosed (Yᶜ ∩ cwClosedCell n i)
    by_cases hmem : ⟨n, i⟩ ∈ R
    · have hemp : Yᶜ ∩ cwClosedCell n i = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun hxY hxi ↦ hxY (Set.mem_iUnion₂.mpr ⟨⟨n, i⟩, hmem, hxi⟩)
      rw [hemp]; exact isClosed_empty
    · have hdisj : Disjoint Y (cwClosedCell n i) := by
        rw [Set.disjoint_left]
        intro x hxY hxi
        simp only [Y, Set.mem_iUnion, exists_prop] at hxY
        obtain ⟨c, hcR, hxc⟩ := hxY
        obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hcR
        exact hmem (Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_biUnion hck ⟨x, hxc, hxi⟩)⟩)
      rw [Set.inter_eq_right.mpr hdisj.subset_compl_left]
      exact Topology.RelCWComplex.isClosed_closedCell
  have hY_clopen : IsClopen Y := ⟨hY_closed, isClosed_compl_iff.mp hYc_closed⟩
  have hY_univ : Y = Set.univ :=
    hY_clopen.eq_univ ⟨x₀, Set.mem_biUnion (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩) hx₀c⟩
  have hR_cnt : R.Countable := Set.countable_iUnion hseq_cnt
  have hR_ne : R.Nonempty := ⟨⟨n₀, i₀⟩, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩⟩
  obtain ⟨f, hf⟩ := hR_cnt.exists_eq_range hR_ne
  refine ⟨⟨fun k ↦ cwClosedCell (f k).1 (f k).2,
    fun _ ↦ Topology.RelCWComplex.isCompact_closedCell, ?_⟩⟩
  trans Y
  · ext x
    simp only [Y, Set.mem_iUnion, exists_prop, hf, Set.mem_range]
    exact ⟨fun ⟨k, hxk⟩ ↦ ⟨f k, ⟨k, rfl⟩, hxk⟩, fun ⟨_, ⟨k, rfl⟩, hxk⟩ ↦ ⟨k, hxk⟩⟩
  · exact hY_univ

/-- Every connected locally compact CW-complex is Polish (second-countable and completely
metrizable). -/
theorem cw_connected_locallyCompact_polish [h : CWComplexSpace X] [PreconnectedSpace X]
    [LocallyCompactSpace X] : IsCompletelyMetrizableSpace X ∧ SeparableSpace X := by
  have : T2Space X := h.t2
  have : SeparableSpace X := cw_connected_locallyCompact_separable
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  have hK_sc : ∀ K : Set X, IsCompact K → SecondCountableTopology K :=
    fun _ hK ↦ cw_isCompact_secondCountable hK
  have : SigmaCompactSpace X := cw_connected_locallyCompact_sigmaCompact
  -- Now `X` is `σ`-compact and locally compact, so `X` is a countable union of open sets `O_k`
  -- each contained in a compact (hence second-countable!) set `L_k`, giving
  -- `SecondCountableTopology X`!
  have hcover : ∀ k : ℕ, ∃ L : Set X, IsCompact L ∧ compactCovering X k ⊆ interior L := by
    intro k
    choose K hKcmp hKnhds using fun x : X ↦ exists_compact_mem_nhds x
    obtain ⟨t, _, ht⟩ := (isCompact_compactCovering X k).elim_nhds_subcover
      (fun x ↦ interior (K x))
      (fun x _ ↦ isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hKnhds x)))
    refine ⟨⋃ x ∈ t, K x, t.finite_toSet.isCompact_biUnion fun x _ ↦ hKcmp x, ?_⟩
    exact ht.trans (Set.iUnion₂_subset fun x hx ↦
      interior_mono (Set.subset_biUnion_of_mem hx))
  choose L hLcmp hLcov using hcover
  have hbase_k : ∀ k : ℕ, ∃ B : Set (Set X), B.Countable ∧ (∀ U ∈ B, IsOpen U) ∧
      ∀ x ∈ interior (L k), ∀ O : Set X, IsOpen O → x ∈ O → ∃ U ∈ B, x ∈ U ∧ U ⊆ O := by
    intro k
    have : SecondCountableTopology (L k) := hK_sc (L k) (hLcmp k)
    obtain ⟨B', hB'c, _, hB'base⟩ := exists_countable_basis (L k)
    let lift : Set (L k) → Set X := fun V ↦ (Subtype.val '' V) ∩ interior (L k)
    refine ⟨lift '' B', hB'c.image lift, ?_, ?_⟩
    · rintro _ ⟨V, hVB', rfl⟩
      obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp (hB'base.isOpen hVB')
      have hEq : lift V = W ∩ interior (L k) := by
        ext y
        simp only [lift, Set.mem_inter_iff, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨⟨z, hzL, hzV, rfl⟩, hyint⟩
          rw [← hWV] at hzV
          exact ⟨hzV, hyint⟩
        · rintro ⟨hyW, hyint⟩
          refine ⟨⟨y, interior_subset hyint, ?_, rfl⟩, hyint⟩
          rw [← hWV]; exact hyW
      rw [hEq]
      exact hWo.inter isOpen_interior
    · intro x hxint O hOo hxO
      let xL : L k := ⟨x, interior_subset hxint⟩
      have hpre : IsOpen ((Subtype.val : L k → X) ⁻¹' (O ∩ interior (L k))) :=
        (hOo.inter isOpen_interior).preimage continuous_subtype_val
      have hxL_mem : xL ∈ (Subtype.val : L k → X) ⁻¹' (O ∩ interior (L k)) := ⟨hxO, hxint⟩
      obtain ⟨V, hVB', hxV, hVO⟩ := hB'base.mem_nhds_iff.mp (hpre.mem_nhds hxL_mem)
      refine ⟨lift V, ⟨V, hVB', rfl⟩, ⟨⟨xL, hxV, rfl⟩, hxint⟩, ?_⟩
      rintro y ⟨⟨z, hzV, rfl⟩, _⟩
      exact (hVO hzV).1
  choose Bk hBkc hBko hBknhds using hbase_k
  let BX : Set (Set X) := ⋃ k, Bk k
  have hBX_base : IsTopologicalBasis BX := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U hU
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
      exact hBko k U hk
    · intro x O hxO hOo
      have hx : x ∈ ⋃ k, compactCovering X k := by rw [iUnion_compactCovering]; exact Set.mem_univ x
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨U, hUBk, hxU, hUO⟩ := hBknhds k x (hLcov k hxk) O hOo hxO
      exact ⟨U, Set.mem_iUnion.mpr ⟨k, hUBk⟩, hxU, hUO⟩
  have : SecondCountableTopology X := ⟨⟨BX, Set.countable_iUnion hBkc, hBX_base.eq_generateFrom⟩⟩
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  -- Every locally compact second-countable Hausdorff space is completely metrizable via its
  -- one-point compactification `OnePoint X`, which is compact, Hausdorff, and second-countable.
  have : SecondCountableTopology (OnePoint X) := by
    obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
    let K : CompactExhaustion X := CompactExhaustion.choice X
    let S : Set (Set (OnePoint X)) :=
      ((fun U : Set X ↦ ((OnePoint.some : X → OnePoint X) '' U)) '' ℬ) ∪
        Set.range (fun n : ℕ ↦ ((OnePoint.some : X → OnePoint X) '' K n)ᶜ)
    have hSc : S.Countable := (hℬc.image _).union (Set.countable_range _)
    have hSb : IsTopologicalBasis S := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro W (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
        · exact OnePoint.isOpen_image_coe.2 (hℬb.isOpen hU)
        · exact ((K.isCompact n).image OnePoint.continuous_coe).isClosed.isOpen_compl
      · intro a W haW hWo
        cases a with
        | coe x =>
          have hpre_o : IsOpen ((OnePoint.some : X → OnePoint X) ⁻¹' W) :=
            hWo.preimage OnePoint.continuous_coe
          obtain ⟨U, hUℬ, hxU, hUW⟩ := hℬb.isOpen_iff.1 hpre_o x haW
          refine ⟨(OnePoint.some : X → OnePoint X) '' U, Or.inl ⟨U, hUℬ, rfl⟩,
            ⟨x, hxU, rfl⟩, ?_⟩
          rintro _ ⟨y, hyU, rfl⟩
          exact hUW hyU
        | infty =>
          obtain ⟨C, ⟨_, hCk⟩, hCW⟩ :=
            OnePoint.hasBasis_nhds_infty.mem_iff.1 (hWo.mem_nhds haW)
          have hcov : C ⊆ ⋃ n : ℕ, interior (K n) := fun z _ ↦ by
            obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (K.iUnion_eq ▸ (Set.mem_univ z))
            exact Set.mem_iUnion.2 ⟨m + 1, K.subset_interior_succ m hm⟩
          obtain ⟨t, ht⟩ := hCk.elim_finite_subcover (fun n ↦ interior (K n))
            (fun _ ↦ isOpen_interior) hcov
          let N : ℕ := t.sup id
          have hCK : C ⊆ K N := fun z hz ↦ by
            obtain ⟨m, hmt, hzm⟩ := Set.mem_iUnion₂.1 (ht hz)
            exact K.subset (Finset.le_sup (f := id) hmt) (interior_subset hzm)
          refine ⟨((OnePoint.some : X → OnePoint X) '' K N)ᶜ, Or.inr ⟨N, rfl⟩, ?_, ?_⟩
          · rintro ⟨x, _, hx⟩
            exact OnePoint.coe_ne_infty x hx
          · intro z hz
            cases z with
            | infty => exact hCW (Or.inr rfl)
            | coe y =>
              have hyC : y ∈ Cᶜ := fun hy ↦ hz ⟨y, hCK hy, rfl⟩
              exact hCW (Or.inl ⟨y, hyC, rfl⟩)
    exact ⟨⟨S, hSc, hSb.eq_generateFrom⟩⟩
  have : MetrizableSpace (OnePoint X) := metrizableSpace_of_t3_secondCountable (OnePoint X)
  have : IsCompletelyMetrizableSpace (OnePoint X) := by
    let := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
    infer_instance
  have : IsCompletelyMetrizableSpace (Set.range (OnePoint.some : X → OnePoint X)) :=
    OnePoint.isOpenEmbedding_coe.isOpen_range.isCompletelyMetrizableSpace
  have hcm : IsCompletelyMetrizableSpace X :=
    let e := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
    e.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact ⟨hcm, inferInstance⟩

/-- Every non-compact locally compact connected CW-complex fails the fixed-point property. -/
theorem cw_connected_locallyCompact_noncompact_not_fixedPointProperty [CWComplexSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] (hnc : ¬CompactSpace X) :
    ¬FixedPointProperty X := by
  obtain ⟨hcm, hsep⟩ := cw_connected_locallyCompact_polish (X := X)
  have : LocallyConnectedSpace X := cw_locallyConnected
  exact PolishSpaces.not_fixedPointProperty_of_locallyCompact_locallyConnected_noncompact hnc

/-! ### Part 4: Finite-dimensionality, top-cell openness, rigidity, and homogeneity -/

/-- The closed `n`-cube `Fin n → unitInterval` has finite covering dimension (`CoveringDimLe _ (2 ^
n)`
or `≤ (2 ^ n) - 1`; we prove a clean inductive bound using the tube lemma). -/
theorem coveringDimLe_prod_compact {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
    {d₁ d₂ : ℕ} (hA : CoveringDimLe A d₁) (hB : CoveringDimLe B d₂) :
    CoveringDimLe (A × B) ((d₁ + 1) * (d₂ + 1)) := by
  intro m U hUo hUcov
  -- Refine `U` by open boxes `V_a × W_b` using compactness of `A × B`.
  have hbox : ∀ p : A × B, ∃ i : Fin m, ∃ V : Set A, ∃ W : Set B,
      IsOpen V ∧ IsOpen W ∧ p.1 ∈ V ∧ p.2 ∈ W ∧ V ×ˢ W ⊆ U i := by
    intro p
    have hp : p ∈ ⋃ i, U i := by rw [hUcov]; exact Set.mem_univ p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨V, W, hVo, hWo, hpV, hpW, hVW⟩ := isOpen_prod_iff.mp (hUo i) p.1 p.2 hi
    exact ⟨i, V, W, hVo, hWo, hpV, hpW, hVW⟩
  -- For each `a : A`, cover `{a} × B` by finitely many boxes, obtaining an open neighbourhood `G a`
  -- of `a` and a finite open cover `W_a` of `B` such that each `G a × W_a k` sits in some `U i`.
  have hslice : ∀ a : A, ∃ G : Set A, IsOpen G ∧ a ∈ G ∧
      ∃ r : ℕ, ∃ W : Fin r → Set B, ∃ idx : Fin r → Fin m,
        (∀ k, IsOpen (W k)) ∧ (⋃ k, W k) = Set.univ ∧ ∀ k, G ×ˢ W k ⊆ U (idx k) := by
    intro a
    choose idx V W hVo hWo haV hbW hVW using fun b : B ↦ hbox (a, b)
    obtain ⟨t, ht⟩ :=
      isCompact_univ.elim_finite_subcover W hWo (fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hbW b⟩)
    classical
    let e := t.equivFin
    refine ⟨⋂ b ∈ t, V b, isOpen_biInter_finset fun b _ ↦ hVo b,
      Set.mem_iInter₂.mpr fun b _ ↦ haV b, t.card, fun k ↦ W (e.symm k).val,
      fun k ↦ idx (e.symm k).val, fun k ↦ hWo _, ?_, fun k ↦ ?_⟩
    · ext b
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hb := ht (Set.mem_univ b)
      simp only [Set.mem_iUnion, exists_prop] at hb
      obtain ⟨b', hb't, hbb'⟩ := hb
      exact ⟨e ⟨b', hb't⟩, by simpa using hbb'⟩
    · refine Set.prod_mono ?_ Subset.rfl |>.trans (hVW (e.symm k).val)
      exact Set.biInter_subset_of_mem (e.symm k).property
  choose G hGo haG r W idx hWo hWcov hGW using hslice
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover G hGo (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, haG a⟩)
  classical
  let eA := s.equivFin
  let GA : Fin s.card → Set A := fun j ↦ G (eA.symm j).val
  have hGAcov : (⋃ j, GA j) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have ha := hs (Set.mem_univ a)
    simp only [Set.mem_iUnion, exists_prop] at ha
    obtain ⟨a', ha's, haa'⟩ := ha
    exact ⟨eA ⟨a', ha's⟩, by simpa [GA] using haa'⟩
  -- Shrink `GA` to order `≤ d₁ + 1` on `A`, and for each `j`, shrink `W` to order `≤ d₂ + 1` on
  -- `B`.
  obtain ⟨GA', hGA'o, hGA'sub, hGA'cov, hGA'ord⟩ := hA s.card GA (fun j ↦ hGo _) hGAcov
  have hWshr : ∀ j : Fin s.card, ∃ W' : Fin (r (eA.symm j).val) → Set B,
      (∀ k, IsOpen (W' k)) ∧ (∀ k, W' k ⊆ W (eA.symm j).val k) ∧
      (⋃ k, W' k) = Set.univ ∧ ∀ b : B, {k | b ∈ W' k}.ncard ≤ d₂ + 1 :=
    fun j ↦ hB (r (eA.symm j).val) (W (eA.symm j).val) (hWo _) (hWcov _)
  choose W' hW'o hW'sub hW'cov hW'ord using hWshr
  -- Collect the boxes `GA' j ×ˢ W' j k` into `U i` according to `idx`.
  let V : Fin m → Set (A × B) := fun i ↦
    ⋃ (j : Fin s.card), ⋃ (k : Fin (r (eA.symm j).val)),
      if idx (eA.symm j).val k = i then GA' j ×ˢ W' j k else ∅
  refine ⟨V, fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun k ↦ by
      split_ifs
      · exact (hGA'o j).prod (hW'o j k)
      · exact isOpen_empty,
    fun i ↦ iUnion_subset fun j ↦ iUnion_subset fun k ↦ by
      split_ifs with h
      · subst h
        exact (Set.prod_mono (hGA'sub j) (hW'sub j k)).trans (hGW (eA.symm j).val k)
      · exact empty_subset _,
    ?_, ?_⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have ha : a ∈ ⋃ j, GA' j := by rw [hGA'cov]; exact Set.mem_univ a
    obtain ⟨j, haj⟩ := Set.mem_iUnion.mp ha
    have hb : b ∈ ⋃ k, W' j k := by rw [hW'cov j]; exact Set.mem_univ b
    obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp hb
    exact ⟨idx (eA.symm j).val k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, by simp [haj,
      hbk]⟩⟩⟩
  · intro ⟨a, b⟩
    let S : Set (Σ j : Fin s.card, Fin (r (eA.symm j).val)) :=
      {jk | a ∈ GA' jk.1 ∧ b ∈ W' jk.1 jk.2}
    have hsub : {i : Fin m | (a, b) ∈ V i} ⊆ (fun jk : Σ j, Fin (r (eA.symm j).val) ↦
        idx (eA.symm jk.1).val jk.2) '' S := by
      intro i hi
      simp only [Set.mem_ofPred_eq, V, Set.mem_iUnion] at hi
      obtain ⟨j, k, hjk⟩ := hi
      split_ifs at hjk with h
      · exact ⟨⟨j, k⟩, hjk, h⟩
      · exact False.elim hjk
    have hScard : S.ncard ≤ (d₁ + 1) * (d₂ + 1) := by
      have hSfin : S.Finite := Set.toFinite S
      let Aset : Finset (Fin s.card) := Finset.univ.filter fun j ↦ a ∈ GA' j
      let Bset (j : Fin s.card) : Finset (Fin (r (eA.symm j).val)) :=
        Finset.univ.filter fun k ↦ b ∈ W' j k
      have hAcard : Aset.card ≤ d₁ + 1 := by
        simpa [Aset, Set.ncard_eq_toFinset_card'] using hGA'ord a
      have hBcard : ∀ j, (Bset j).card ≤ d₂ + 1 := fun j ↦ by
        simpa [Bset, Set.ncard_eq_toFinset_card'] using hW'ord j b
      have hSeq : hSfin.toFinset = Aset.sigma Bset := by
        ext ⟨j, k⟩
        simp [S, Aset, Bset]
      rw [Set.ncard_eq_toFinset_card _ hSfin, hSeq, Finset.card_sigma]
      calc ∑ j ∈ Aset, (Bset j).card
          ≤ ∑ _j ∈ Aset, (d₂ + 1) := Finset.sum_le_sum fun j _ ↦ hBcard j
        _ = Aset.card * (d₂ + 1) := by simp
        _ ≤ (d₁ + 1) * (d₂ + 1) := Nat.mul_le_mul_right _ hAcard
    exact ((Set.ncard_le_ncard hsub ((Set.toFinite S).image _)).trans
      (Set.ncard_image_le (Set.toFinite S))).trans (hScard.trans (Nat.le_succ _))

/-- Every finite cube `Fin n → unitInterval` has finite covering dimension. -/
theorem finiteDimensional_fin_unitInterval (n : ℕ) :
    FiniteDimensionalSpace (Fin n → unitInterval) := by
  induction n with
  | zero =>
    have : Subsingleton (Fin 0 → unitInterval) := inferInstance
    exact PolishSpaces.finiteDimensional_of_subsingleton
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih.out
    have hI : CoveringDimLe unitInterval 1 :=
      (Homeomorph.dimAtMostOneSpace_iff (Homeomorph.refl unitInterval)).mp
        PolishSpaces.unitInterval_dimAtMostOne |>.out
    have hprod := coveringDimLe_prod_compact hI hd
    let e : (Fin (n + 1) → unitInterval) ≃ₜ unitInterval × (Fin n → unitInterval) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨a, g⟩ ↦ by ext <;> rfl
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦ by
          refine Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    exact ⟨_, Homeomorph.coveringDimLe_of_homeomorph e.symm hprod⟩

/-- Every closed ball `Metric.closedBall (0 : Fin n → ℝ) 1` has finite covering dimension. -/
theorem finiteDimensional_closedBall_fin (n : ℕ) :
    FiniteDimensionalSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := by
  -- `closedBall (0 : Fin n → ℝ) 1` (max norm) is homeomorphic to `Fin n → unitInterval`.
  let e : (Fin n → unitInterval) ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 :=
    { toFun := fun f ↦ ⟨fun i ↦ 2 * (f i : ℝ) - 1, by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(f i).property.1, (f i).property.2]⟩
      invFun := fun x i ↦ ⟨(x.val i + 1) / 2, by
        have hx0 : ‖x.val‖ ≤ 1 := by
          have := x.property
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hx := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx0 i
        rw [Real.norm_eq_abs, abs_le] at hx
        constructor <;> linarith⟩
      left_inv := fun f ↦ by ext i; dsimp; ring
      right_inv := fun x ↦ by ext i; dsimp; ring
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i ↦
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
            continuous_const)
        (fun f ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          rw [Real.norm_eq_abs, abs_le]
          dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
          constructor <;> linarith [(f i).property.1, (f i).property.2])
      continuous_invFun := continuous_pi fun i ↦ Continuous.subtype_mk
        (((continuous_apply i).comp continuous_subtype_val |>.add continuous_const).div_const 2)
        (fun x ↦ by
          have hx0 : ‖x.val‖ ≤ 1 := by
            have := x.property
            rwa [Metric.mem_closedBall, dist_zero_right] at this
          have hx := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx0 i
          rw [Real.norm_eq_abs, abs_le] at hx
          dsimp only [Pi.add_apply, Function.comp_apply]
          constructor <;> linarith) }
  exact (Homeomorph.finiteDimensionalSpace_iff e).mp
    (finiteDimensional_fin_unitInterval n)

/-- **Swelling lemma in a normal space:** given a finite family of closed sets `F i ⊆ U i`
(with `U i` open) of order `≤ k`, there exist open sets `V i` with `F i ⊆ V i ⊆ U i` having the
exact same order `≤ k`. -/
theorem normal_open_swelling [NormalSpace X] {m k : ℕ}
    (F U : Fin m → Set X) (hFc : ∀ i, IsClosed (F i)) (hUo : ∀ i, IsOpen (U i))
    (hFU : ∀ i, F i ⊆ U i) (hord : ∀ x : X, {i : Fin m | x ∈ F i}.ncard ≤ k) :
    ∃ V : Fin m → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, F i ⊆ V i) ∧ (∀ i, V i ⊆ U i) ∧
      ∀ x : X, {i : Fin m | x ∈ V i}.ncard ≤ k := by
  classical
  -- Inductively expand `F 0, F 1, ..., F (m - 1)` one by one while keeping the nerve bound.
  have hstep : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ G : Fin m → Set X,
        (∀ i : Fin m, i.val < t → IsOpen (G i)) ∧
        (∀ i : Fin m, t ≤ i.val → G i = F i) ∧
        (∀ i : Fin m, F i ⊆ G i) ∧
        (∀ i : Fin m, G i ⊆ U i) ∧
        (∀ x : X, {i : Fin m | x ∈ closure (G i)}.ncard ≤ k) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨F, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), fun _ _ ↦ rfl,
        fun _ ↦ Subset.rfl, hFU, fun x ↦ ?_⟩
      convert hord x using 2
      ext i; simp only [Set.mem_ofPred_eq, (hFc i).closure_eq]
    | succ t ih =>
      obtain ⟨G, hGo, hGF, hFG, hGU, hGord⟩ := ih (Nat.le_of_succ_le ht)
      let i₀ : Fin m := ⟨t, ht⟩
      -- Closed bad set `B`: union of all intersections of `k` closures of `G j` (`j ≠ i₀`)
      -- that are disjoint from `F i₀`. Wait: even simpler! Every point `x ∈ F i₀` lies in at most
      -- `k - 1` sets `closure (G j)` with `j ≠ i₀`! So `B = ⋃ (S : Finset (Fin m))` with
      -- `i₀ ∉ S`, `S.card = k`, `⋂ j ∈ S, closure (G j)` is CLOSED and DISJOINT from `F i₀`!
      let badFinsets : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun S ↦ i₀ ∉ S ∧ S.card = k
      let B : Set X := ⋃ S ∈ badFinsets, ⋂ j ∈ S, closure (G j)
      have hBc : IsClosed B :=
        isClosed_biUnion_finset fun S _ ↦ isClosed_biInter fun _ _ ↦ isClosed_closure
      have hFB : Disjoint (F i₀) B := by
        rw [Set.disjoint_left]
        intro x hxF hxB
        simp only [B, Set.mem_iUnion, Set.mem_iInter, exists_prop] at hxB
        obtain ⟨S, hSmem, hxS⟩ := hxB
        simp only [badFinsets, Finset.mem_filter, Finset.mem_univ, true_and] at hSmem
        have hsub : ((insert i₀ S : Finset (Fin m)) : Set (Fin m)) ⊆
            {j : Fin m | x ∈ closure (G j)} := by
          intro j hj
          simp only [Finset.mem_coe, Finset.mem_insert] at hj
          rcases hj with rfl | hjS
          · exact subset_closure (hFG i₀ hxF)
          · exact hxS j hjS
        have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hGord x)
        rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hSmem.1, hSmem.2] at hle
        omega
      -- By normality, separate closed `F i₀` from closed `B ∪ (U i₀)ᶜ`!
      have hdisj : Disjoint (F i₀) (B ∪ (U i₀)ᶜ) :=
        disjoint_union_right.mpr ⟨hFB, Set.disjoint_compl_right_iff_subset.mpr (hFU i₀)⟩
      obtain ⟨V₀, W₀, hV₀o, hW₀o, hFV₀, hBW₀, hV₀W₀⟩ :=
        normal_separation (hFc i₀) (hBc.union (hUo i₀).isClosed_compl) hdisj
      have hclV₀_disj : Disjoint (closure V₀) (B ∪ (U i₀)ᶜ) :=
        Set.disjoint_left.mpr fun x hxcl hxBU ↦
          (Set.disjoint_left.mp hV₀W₀) (mem_closure_iff.mp hxcl W₀ hW₀o
            (hBW₀ hxBU) |>.choose_spec.2)
            (mem_closure_iff.mp hxcl W₀ hW₀o (hBW₀ hxBU) |>.choose_spec.1)
      let G' : Fin m → Set X := Function.update G i₀ V₀
      refine ⟨G', fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun x ↦ ?_⟩
      · by_cases hEq : i = i₀
        · subst hEq; simp [G', hV₀o]
        · have hlt : i.val < t := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hEq (Fin.ext h))
          simpa [G', hEq] using hGo i hlt
      · have hne : i ≠ i₀ := fun h ↦ by subst h; dsimp only [i₀] at hi; omega
        simpa [G', hne] using hGF i (Nat.le_of_succ_le hi)
      · by_cases hEq : i = i₀
        · subst hEq; simpa [G'] using hFV₀
        · simpa [G', hEq] using hFG i
      · by_cases hEq : i = i₀
        · subst hEq
          simp only [G', Function.update_self]
          exact fun x hx ↦ by
            by_contra hnot
            exact Set.disjoint_left.mp hclV₀_disj (subset_closure hx) (Or.inr hnot)
        · simpa [G', hEq] using hGU i
      · by_cases hxV : x ∈ closure V₀
        · -- If `x ∈ closure V₀`, then `x ∉ B`, so `x` lies in at most `k - 1` sets `closure (G j)`
          -- for `j ≠ i₀`!
          have hxnotB : x ∉ B := fun hxB ↦ Set.disjoint_left.mp hclV₀_disj hxV (Or.inl hxB)
          let T : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≠ i₀ ∧ x ∈ closure (G j)
          have hTlt : T.card < k := by
            by_contra hge
            obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
            have hi₀notS : i₀ ∉ S := fun hiS ↦ ((Finset.mem_filter.mp (hST hiS)).2.1) rfl
            have hxS : ∀ j ∈ S, x ∈ closure (G j) := fun j hj ↦
              (Finset.mem_filter.mp (hST hj)).2.2
            exact hxnotB (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀notS,
              hScard⟩)
              (Set.mem_iInter₂.mpr hxS))
          have hsub : {j : Fin m | x ∈ closure (G' j)} ⊆ ((insert i₀ T : Finset (Fin m)) : Set
            (Fin m)) := by
            intro j hj
            simp only [Finset.mem_coe, Finset.mem_insert, T, Finset.mem_filter, Finset.mem_univ,
              true_and]
            by_cases hEq : j = i₀
            · exact Or.inl hEq
            · exact Or.inr ⟨hEq, by simpa [G', hEq] using hj⟩
          calc {j : Fin m | x ∈ closure (G' j)}.ncard
              ≤ ((insert i₀ T : Finset (Fin m)) : Set (Fin m)).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = (insert i₀ T).card := Set.ncard_coe_finset _
            _ ≤ T.card + 1 := Finset.card_insert_le _ _
            _ ≤ k := hTlt
        · have hsub : {j : Fin m | x ∈ closure (G' j)} ⊆ {j : Fin m | x ∈ closure (G j)} := by
            intro j hj
            by_cases hEq : j = i₀
            · subst hEq; simp only [Set.mem_ofPred_eq, G', Function.update_self] at hj
              exact False.elim (hxV hj)
            · simpa [G', hEq] using hj
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hGord x)
  obtain ⟨G, hGo, _, hFG, hGU, hGord⟩ := hstep m le_rfl
  refine ⟨G, fun i ↦ hGo i i.isLt, hFG, hGU, fun x ↦ ?_⟩
  have hsub : {i : Fin m | x ∈ G i} ⊆ {i : Fin m | x ∈ closure (G i)} :=
    fun i hi ↦ subset_closure hi
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hGord x)

/-- Attaching a single open `n`-cell to a closed finite-dimensional subset of a compact Hausdorff
space preserves finite covering dimension. -/
theorem finiteDimensional_of_closed_and_open_ball [CompactSpace X] [T2Space X]
    {A : Set X} (hAc : IsClosed A) (hAdim : FiniteDimensionalSpace A)
    {n : ℕ} (e : Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ (Aᶜ : Set X)) :
    FiniteDimensionalSpace X := by
  obtain ⟨dA, hdA⟩ := hAdim.out
  obtain ⟨dB, hdB⟩ := (finiteDimensional_closedBall_fin n).out
  refine ⟨dA + dB + 1, fun m U hUo hUcov ↦ ?_⟩
  -- Shrink `U` on closed `A` to open sets `V'_i` in `A` of order `≤ dA + 1`, then shrink again to
  -- closed sets `F_i ⊆ V'_i` (using normality of `A`), then swell `F_i` into open sets `V_i ⊆ U_i`
  -- in `X` of order `≤ dA + 1`.
  have hcovA : (⋃ i : Fin m, (Subtype.val : A → X) ⁻¹' U i) = Set.univ := by
    rw [← Set.preimage_iUnion, hUcov, Set.preimage_univ]
  obtain ⟨V', hV'o, hV'U, hV'cov, hV'ord⟩ :=
    hdA m (fun i ↦ (Subtype.val : A → X) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_subtype_val) hcovA
  have : CompactSpace A := isCompact_iff_compactSpace.mp hAc.isCompact
  have : NormalSpace A := inferInstance
  -- Closed shrinking of `V'` in the normal space `A` (`exists_subset_iUnion_closed_subset`!).
  obtain ⟨F', hF'cov, hF'c, hF'V'⟩ :=
    exists_iUnion_eq_closed_subset (fun i ↦ hV'o i) (fun _ ↦ Set.toFinite _) hV'cov
  let F : Fin m → Set X := fun i ↦ Subtype.val '' F' i
  have hFc : ∀ i, IsClosed (F i) := fun i ↦
    hAc.isClosedMap_subtype_val _ (hF'c i)
  have hFU : ∀ i, F i ⊆ U i := fun i ↦ by
    rintro _ ⟨a, ha, rfl⟩; exact hV'U i (hF'V' i ha)
  have hFord : ∀ x : X, {i : Fin m | x ∈ F i}.ncard ≤ dA + 1 := fun x ↦ by
    by_cases hxA : x ∈ A
    · have hsub : {i : Fin m | x ∈ F i} ⊆ {i : Fin m | (⟨x, hxA⟩ : A) ∈ V' i} := by
        intro i hi
        rcases hi with ⟨a, ha, hax⟩
        have : a = ⟨x, hxA⟩ := Subtype.ext hax
        exact hF'V' i (this ▸ ha)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hV'ord ⟨x, hxA⟩)
    · have hemp : {i : Fin m | x ∈ F i} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a, _, rfl⟩; exact hxA a.property
      rw [hemp]; simp
  obtain ⟨V, hVo, hFV, hVU, hVord⟩ := normal_open_swelling F U hFc hUo hFU hFord
  -- Now `K = X \ ⋃ i, V i` is compact and disjoint from `A`, hence `e.symm '' K` is a compact
  -- subset of `ball 0 1`, hence closed inside `closedBall 0 1`, hence `CoveringDimLe K dB`!
  let K : Set X := (⋃ i, V i)ᶜ
  have hKc : IsClosed K := (isOpen_iUnion hVo).isClosed_compl
  have hKA : K ⊆ Aᶜ := fun x hxK hxA ↦ by
    have ha : (⟨x, hxA⟩ : A) ∈ ⋃ i, F' i := by rw [hF'cov]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact hxK (Set.mem_iUnion.mpr ⟨i, hFV i ⟨⟨x, hxA⟩, hi, rfl⟩⟩)
  have hKdim : CoveringDimLe K dB := by
    -- Closed embedding `K ↪ closedBall 0 1` via `e.symm`.
    let g : K → Metric.closedBall (0 : Fin n → ℝ) 1 := fun x ↦
      ⟨(e.symm ⟨x.val, hKA x.property⟩).val, Metric.ball_subset_closedBall (e.symm ⟨x.val,
        hKA x.property⟩).property⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun x ↦ hKA x.property))
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have h1 : (e.symm ⟨x.val, hKA x.property⟩) = (e.symm ⟨y.val, hKA y.property⟩) :=
        Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ) hxy)
      exact Subtype.ext (congrArg (Subtype.val : (Aᶜ : Set X) → X) (e.symm.injective h1))
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
    have hg_emb : Topology.IsClosedEmbedding g := hg_cont.isClosedEmbedding hg_inj
    exact PolishSpaces.coveringDimLe_of_isClosedEmbedding hg_emb hdB
  -- Shrink `U` on `K`, then swell into open sets `W_i ⊆ U_i ∩ Aᶜ` of order `≤ dB + 1`!
  have hcovK : (⋃ i : Fin m, (Subtype.val : K → X) ⁻¹' U i) = Set.univ := by
    rw [← Set.preimage_iUnion, hUcov, Set.preimage_univ]
  obtain ⟨W', hW'o, hW'U, hW'cov, hW'ord⟩ :=
    hKdim m (fun i ↦ (Subtype.val : K → X) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_subtype_val) hcovK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  have : NormalSpace K := inferInstance
  obtain ⟨E', hE'cov, hE'c, hE'W'⟩ :=
    exists_iUnion_eq_closed_subset (fun i ↦ hW'o i) (fun _ ↦ Set.toFinite _) hW'cov
  let E : Fin m → Set X := fun i ↦ Subtype.val '' E' i
  have hEc : ∀ i, IsClosed (E i) := fun i ↦ hKc.isClosedMap_subtype_val _ (hE'c i)
  have hEU : ∀ i, E i ⊆ U i ∩ Aᶜ := fun i ↦ by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hW'U i (hE'W' i ha), hKA a.property⟩
  have hEord : ∀ x : X, {i : Fin m | x ∈ E i}.ncard ≤ dB + 1 := fun x ↦ by
    by_cases hxK : x ∈ K
    · have hsub : {i : Fin m | x ∈ E i} ⊆ {i : Fin m | (⟨x, hxK⟩ : K) ∈ W' i} := by
        intro i hi
        rcases hi with ⟨a, ha, hax⟩
        exact hE'W' i ((Subtype.ext hax : a = ⟨x, hxK⟩) ▸ ha)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hW'ord ⟨x, hxK⟩)
    · have hemp : {i : Fin m | x ∈ E i} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a, _, rfl⟩; exact hxK a.property
      rw [hemp]; simp
  obtain ⟨W, hWo, hEW, hWU, hWord⟩ :=
    normal_open_swelling E (fun i ↦ U i ∩ Aᶜ) hEc (fun i ↦ (hUo i).inter hAc.isOpen_compl) hEU hEord
  refine ⟨fun i ↦ V i ∪ W i, fun i ↦ (hVo i).union (hWo i),
    fun i ↦ union_subset (hVU i) ((hWU i).trans inter_subset_left), ?_, fun x ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxV : ∃ i, x ∈ V i
    · rcases hxV with ⟨i, hi⟩; exact ⟨i, Or.inl hi⟩
    · have hxK : x ∈ K := by simpa [K] using hxV
      have ha : (⟨x, hxK⟩ : K) ∈ ⋃ i, E' i := by rw [hE'cov]; exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact ⟨i, Or.inr (hEW i ⟨⟨x, hxK⟩, hi, rfl⟩)⟩
  · have hsub : {i : Fin m | x ∈ V i ∪ W i} ⊆ {i : Fin m | x ∈ V i} ∪ {i : Fin m | x ∈ W i} :=
      fun _ hi ↦ hi
    calc {i : Fin m | x ∈ V i ∪ W i}.ncard
        ≤ ({i : Fin m | x ∈ V i} ∪ {i : Fin m | x ∈ W i}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ {i : Fin m | x ∈ V i}.ncard + {i : Fin m | x ∈ W i}.ncard := Set.ncard_union_le _ _
      _ ≤ (dA + 1) + (dB + 1) := Nat.add_le_add (hVord x) (hWord x)
      _ = dA + dB + 1 + 1 := by omega

/-- Every compact CW-complex is finite-dimensional (in Lebesgue covering dimension). -/
theorem cw_compact_finiteDimensional [h : CWComplexSpace X] [CompactSpace X] :
    FiniteDimensionalSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  classical
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
  -- Induct on the number of cells of a closed union of open cells `U(S) = ⋃ c ∈ S, openCell c`.
  have haux : ∀ k : ℕ, ∀ S : Finset (Σ n, hCW.cell n), S.card = k →
      IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2) →
      FiniteDimensionalSpace (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      have : IsEmpty (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) := by
        refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
        simp [hS] at hx
      exact PolishSpaces.finiteDimensional_of_isEmpty
    | succ k ih =>
      intro S hcard hSclosed
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a cell `c₀ ∈ S` of maximum dimension.
      obtain ⟨c₀, hc₀S, hc₀max⟩ := S.exists_max_image (fun c ↦ c.1) hSne
      let S' := S.erase c₀
      have hS'card : S'.card = k := by
        rw [Finset.card_erase_of_mem hc₀S, hcard]; rfl
      let US : Set X := ⋃ c ∈ S, cwOpenCell c.1 c.2
      let US' : Set X := ⋃ c ∈ S', cwOpenCell c.1 c.2
      -- Every `c ∈ S'` has `closedCell c ⊆ US'`, so `US' = ⋃ c ∈ S', closedCell c` is closed!
      have hcl_sub : ∀ c ∈ S', cwClosedCell c.1 c.2 ⊆ US' := by
        intro c hcS'
        have hcS : c ∈ S := Finset.mem_of_mem_erase hcS'
        have hc_sub_US : cwClosedCell c.1 c.2 ⊆ US := by
          dsimp only [cwClosedCell]
          rw [← Topology.RelCWComplex.closure_openCell_eq_closedCell]
          exact hSclosed.closure_subset_iff.mpr fun x hx ↦ Set.mem_biUnion hcS hx
        have hdisj : Disjoint (cwClosedCell c.1 c.2) (cwOpenCell c₀.1 c₀.2) := by
          dsimp only [cwClosedCell, cwOpenCell]
          rw [← Topology.RelCWComplex.cellFrontier_union_openCell_eq_closedCell,
            disjoint_union_left]
          refine ⟨?_, hCW.pairwiseDisjoint' (Set.mem_univ c) (Set.mem_univ c₀)
            (Finset.ne_of_mem_erase hcS')⟩
          rw [Set.disjoint_left]
          intro x hxfr hxop
          obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
            (C := (Set.univ : Set X)) c.1 c.2
          have hm := hJ hxfr
          simp only [Set.mem_iUnion, exists_prop] at hm
          obtain ⟨m, hmc, j, _, hxj⟩ := hm
          have hle : c.1 ≤ c₀.1 := hc₀max c hcS
          have hne' : (⟨m, j⟩ : Σ r, hCW.cell r) ≠ c₀ := fun h ↦ by
            have : m = c₀.1 := congrArg Sigma.fst h; omega
          exact Set.disjoint_left.mp
            (hCW.pairwiseDisjoint' (Set.mem_univ ⟨m, j⟩) (Set.mem_univ c₀) hne') hxj hxop
        intro x hxc
        have hxUS := hc_sub_US hxc
        simp only [US, Set.mem_iUnion, exists_prop] at hxUS
        obtain ⟨d, hdS, hxd⟩ := hxUS
        have hdc₀ : d ≠ c₀ := fun h ↦ Set.disjoint_left.mp hdisj hxc (h ▸ hxd)
        exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hdc₀, hdS⟩) hxd
      have hUS'_eq : US' = ⋃ c ∈ S', cwClosedCell c.1 c.2 := by
        apply Subset.antisymm
        · exact Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion hc
            (Topology.RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set X)) (D := ∅)
              c.1 c.2 hx)
        · exact Set.iUnion₂_subset hcl_sub
      have hS'closed : IsClosed US' := by
        rw [hUS'_eq]
        exact isClosed_biUnion_finset fun c _ ↦ Topology.RelCWComplex.isClosed_closedCell
      have hUS'_dim : FiniteDimensionalSpace US' := ih S' hS'card hS'closed
      -- Apply `finiteDimensional_of_closed_and_open_ball` inside the compact Hausdorff space `US`!
      have : CompactSpace US := isCompact_iff_compactSpace.mp hSclosed.isCompact
      let A : Set US := (Subtype.val : US → X) ⁻¹' US'
      have hAc : IsClosed A := hS'closed.preimage continuous_subtype_val
      have hAdim : FiniteDimensionalSpace A := by
        let eA : A ≃ₜ US' :=
          { toFun := fun a ↦ ⟨a.val.val, a.property⟩
            invFun := fun b ↦ ⟨⟨b.val, by
              rcases Set.mem_iUnion₂.mp b.property with ⟨c, hc, hbc⟩
              exact Set.mem_biUnion (Finset.mem_of_mem_erase hc) hbc⟩, b.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun a ↦ a.property)
            continuous_invFun :=
              (continuous_subtype_val.subtype_mk (fun b : US' ↦ by
                rcases Set.mem_iUnion₂.mp b.property with ⟨c, hc, hbc⟩
                exact Set.mem_biUnion (Finset.mem_of_mem_erase hc) hbc)).subtype_mk
                (fun b ↦ b.property) }
        exact (Homeomorph.finiteDimensionalSpace_iff eA.symm).mp hUS'_dim
      have hcompl_eq : ∀ x : US, x ∈ Aᶜ ↔ x.val ∈ cwOpenCell c₀.1 c₀.2 := by
        intro ⟨x, hxUS⟩
        simp only [A, Set.mem_compl_iff, Set.mem_preimage, US', Set.mem_iUnion, exists_prop]
        constructor
        · intro hnot
          rcases Set.mem_iUnion₂.mp hxUS with ⟨c, hcS, hxc⟩
          by_cases hEq : c = c₀
          · exact hEq ▸ hxc
          · exact False.elim (hnot ⟨c, Finset.mem_erase.mpr ⟨hEq, hcS⟩, hxc⟩)
        · rintro hxc₀ ⟨c, hcS', hxc⟩
          exact Set.disjoint_left.mp
            (hCW.pairwiseDisjoint' (Set.mem_univ c) (Set.mem_univ c₀)
              (Finset.ne_of_mem_erase hcS')) hxc hxc₀
      have hsrc : (hCW.map c₀.1 c₀.2).source = Metric.ball 0 1 := hCW.source_eq c₀.1 c₀.2
      have htgt : (hCW.map c₀.1 c₀.2).target = cwOpenCell c₀.1 c₀.2 := by
        change (hCW.map c₀.1 c₀.2).target = hCW.map c₀.1 c₀.2 '' Metric.ball 0 1
        rw [← hsrc, PartialEquiv.image_source_eq_target]
      let eBall : Metric.ball (0 : Fin c₀.1 → ℝ) 1 ≃ₜ (Aᶜ : Set US) :=
        { toFun := fun v ↦
            ⟨⟨hCW.map c₀.1 c₀.2 v.val, Set.mem_biUnion hc₀S ⟨v.val, v.property, rfl⟩⟩,
             (hcompl_eq _).mpr ⟨v.val, v.property, rfl⟩⟩
          invFun := fun y ↦
            ⟨(hCW.map c₀.1 c₀.2).symm y.val.val, by
              rw [← hsrc]
              exact (hCW.map c₀.1 c₀.2).map_target (htgt ▸ (hcompl_eq y.val).mp y.property)⟩
          left_inv := fun v ↦ Subtype.ext ((hCW.map c₀.1 c₀.2).left_inv (hsrc.symm ▸ v.property))
          right_inv := fun y ↦ Subtype.ext (Subtype.ext
            ((hCW.map c₀.1 c₀.2).right_inv (htgt ▸ (hcompl_eq y.val).mp y.property)))
          continuous_toFun :=
            (((hCW.continuousOn c₀.1 c₀.2).mono
              Metric.ball_subset_closedBall).domRestrict.subtype_mk
              (fun v ↦ show hCW.map c₀.1 c₀.2 v.val ∈ US from
                Set.mem_iUnion₂.mpr ⟨c₀, hc₀S, ⟨v.val, v.property, rfl⟩⟩)).subtype_mk
              (fun v ↦ (hcompl_eq _).mpr ⟨v.val, v.property, rfl⟩)
          continuous_invFun := by
            have hmaps : Set.MapsTo (fun y : (Aᶜ : Set US) ↦ y.val.val) Set.univ
                (hCW.map c₀.1 c₀.2).target := fun y _ ↦ htgt ▸ (hcompl_eq y.val).mp y.property
            exact ((hCW.continuousOn_symm c₀.1 c₀.2).comp_continuous
              (continuous_subtype_val.comp continuous_subtype_val)
              (fun y ↦ hmaps trivial)).subtype_mk
              (fun y ↦ by
                rw [← hsrc]
                exact (hCW.map c₀.1 c₀.2).map_target (htgt ▸ (hcompl_eq y.val).mp y.property)) }
      exact finiteDimensional_of_closed_and_open_ball hAc hAdim eBall
  have hall : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2) = Set.univ := by
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, i, hxi⟩ := hx
    exact ⟨⟨n, i⟩, hxi⟩
  have hdim_univ := haux Finset.univ.card Finset.univ rfl (by rw [hall]; exact isClosed_univ)
  let eUniv : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2 : Set X) ≃ₜ X :=
    (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ X)
  exact (Homeomorph.finiteDimensionalSpace_iff eUniv).mp hdim_univ

/-- A top-dimensional open cell in a CW-complex with no cells of higher dimension is open in `X`
and homeomorphic to `Metric.ball (0 : Fin n → ℝ) 1`. -/
theorem cw_openCell_isOpen_of_maxDim [T2Space X] [hCW : Topology.CWComplex (Set.univ : Set X)]
    {n : ℕ} (hmax : ∀ m : ℕ, n < m → IsEmpty (hCW.cell m)) (i : hCW.cell n) :
    IsOpen (cwOpenCell n i) ∧ Nonempty (Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ cwOpenCell n i) := by
  have hopen : IsOpen (cwOpenCell n i) := by
    rw [cw_isOpen_iff_preimage_closedBall]
    intro m j
    by_cases hEq : (⟨m, j⟩ : Σ k, hCW.cell k) = ⟨n, i⟩
    · rcases Sigma.mk.inj_iff.mp hEq.symm with ⟨rfl, hij⟩
      have hij' : j = i := eq_of_heq hij.symm
      rw [hij']
      have hpre : (fun v : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ hCW.map n i v.val) ⁻¹'
          cwOpenCell n i = (Subtype.val : Metric.closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ) ⁻¹'
          Metric.ball 0 1 := by
        ext ⟨v, hv⟩
        simp only [Set.mem_preimage]
        constructor
        · intro hmem
          by_contra hvball
          have hvsph : v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
            rw [Metric.mem_closedBall] at hv
            rw [Metric.mem_ball, not_lt] at hvball
            exact le_antisymm hv hvball
          have hfr : hCW.map n i v ∈ Topology.RelCWComplex.cellFrontier (C :=
            (Set.univ : Set X)) n i :=
            ⟨v, hvsph, rfl⟩
          obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
            (C := (Set.univ : Set X)) n i
          have hm := hJ hfr
          simp only [Set.mem_iUnion, exists_prop] at hm
          obtain ⟨k, hkn, l, _, hkl⟩ := hm
          have hne' : (⟨k, l⟩ : Σ r, hCW.cell r) ≠ ⟨n, i⟩ := fun h ↦ by
            have := (Sigma.mk.inj_iff.mp h).1; omega
          exact Set.disjoint_left.mp
            (hCW.pairwiseDisjoint' (Set.mem_univ ⟨k, l⟩) (Set.mem_univ ⟨n, i⟩) hne') hkl hmem
        · intro hvball
          exact ⟨v, hvball, rfl⟩
      rw [hpre]
      exact Metric.isOpen_ball.preimage continuous_subtype_val
    · -- Any other cell `⟨m, j⟩ ≠ ⟨n, i⟩` has `m ≤ n`, so `closedCell m j` is completely disjoint
      -- from `openCell n i`!
      have hle : m ≤ n := not_lt.mp fun hgt ↦ (hmax m hgt).false j
      have hdisj : Disjoint (cwClosedCell m j) (cwOpenCell n i) := by
        dsimp only [cwClosedCell, cwOpenCell]
        rw [← Topology.RelCWComplex.cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro x hxfr hxop
          obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
            (C := (Set.univ : Set X)) m j
          have hm := hJ hxfr
          simp only [Set.mem_iUnion, exists_prop] at hm
          obtain ⟨k, hkm, l, _, hxl⟩ := hm
          have hne' : (⟨k, l⟩ : Σ r, hCW.cell r) ≠ ⟨n, i⟩ := fun h ↦ by
            have := (Sigma.mk.inj_iff.mp h).1; omega
          exact Set.disjoint_left.mp
            (hCW.pairwiseDisjoint' (Set.mem_univ ⟨k, l⟩) (Set.mem_univ ⟨n, i⟩) hne') hxl hxop
        · exact hCW.pairwiseDisjoint' (Set.mem_univ ⟨m, j⟩) (Set.mem_univ ⟨n, i⟩) hEq
      have hpre : (fun v : Metric.closedBall (0 : Fin m → ℝ) 1 ↦ hCW.map m j v.val) ⁻¹'
          cwOpenCell n i = ∅ := by
        ext ⟨v, hv⟩
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact Set.disjoint_left.mp hdisj ⟨v, hv, rfl⟩
      rw [hpre]
      exact isOpen_empty
  refine ⟨hopen, ⟨?_⟩⟩
  have hsrc : (hCW.map n i).source = Metric.ball 0 1 := hCW.source_eq n i
  have htgt : (hCW.map n i).target = cwOpenCell n i := by
    change (hCW.map n i).target = hCW.map n i '' Metric.ball 0 1
    rw [← hsrc, PartialEquiv.image_source_eq_target]
  exact
    { toFun := fun v ↦ ⟨hCW.map n i v.val, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun x ↦ ⟨(hCW.map n i).symm x.val, by
        rw [← hsrc]
        have hx : x.val ∈ (hCW.map n i).target := by rw [htgt]; exact x.property
        exact (hCW.map n i).map_target hx⟩
      left_inv := fun v ↦ Subtype.ext ((hCW.map n i).left_inv (by rw [hsrc]; exact v.property))
      right_inv := fun x ↦ Subtype.ext ((hCW.map n i).right_inv (by rw [htgt]; exact x.property))
      continuous_toFun :=
        ((hCW.continuousOn n i).mono Metric.ball_subset_closedBall).domRestrict.subtype_mk
          (fun v ↦ ⟨v.val, v.property, rfl⟩)
      continuous_invFun :=
        ((hCW.continuousOn_symm n i).mono (htgt.symm.subset)).domRestrict.subtype_mk
          (fun x ↦ by
            rw [← hsrc]
            have hx : x.val ∈ (hCW.map n i).target := by rw [htgt]; exact x.property
            exact (hCW.map n i).map_target hx) }

/-- If a CW-complex has covering dimension at most `n`, then it has no cells of dimension `> n`
(by Brouwer's lower bound on the covering dimension of cubes). -/
theorem cw_coveringDimLe_isEmpty_cell_gt [T2Space X] [hCW : Topology.CWComplex (Set.univ : Set X)]
    {n : ℕ} (hdim : CoveringDimLe X n) {m : ℕ} (hm : n < m) : IsEmpty (hCW.cell m) := by
  refine ⟨fun i ↦ ?_⟩
  -- Embed `Fin m → unitInterval` as a closed subset inside `openCell m i` (specifically
  -- `closedBall 0 (1/2)`).
  let f : (Fin m → unitInterval) → X := fun v ↦
    hCW.map m i (fun k ↦ (v k : ℝ) / 2)
  have hmaps : ∀ v : Fin m → unitInterval, (fun k ↦
    (v k : ℝ) / 2) ∈ Metric.ball (0 : Fin m → ℝ) 1 := by
    intro v
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro k
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(v k).property.1, (v k).property.2]
  have hf_cont : Continuous f :=
    (hCW.continuousOn m i).comp_continuous (continuous_pi fun k ↦ by fun_prop)
      fun v ↦ Metric.ball_subset_closedBall (hmaps v)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hEq
    have h1 := (hCW.map m i).injOn (hCW.source_eq m i ▸ hmaps v₁) (hCW.source_eq m i ▸ hmaps v₂) hEq
    ext k
    have hk := congrFun h1 k
    linarith
  have hf_emb : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  have hcube : CoveringDimLe (Fin m → unitInterval) n :=
    PolishSpaces.coveringDimLe_of_isClosedEmbedding hf_emb hdim
  -- Embed `Fin (n + 1) → unitInterval` into `Fin m → unitInterval` as a closed subspace.
  let g : (Fin (n + 1) → unitInterval) → (Fin m → unitInterval) := fun v k ↦
    if h : k.val < n + 1 then v ⟨k.val, h⟩ else 0
  have hg_cont : Continuous g := continuous_pi fun k ↦ by
    dsimp [g]; split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hEq
    ext ⟨k, hk⟩
    have h1 := congrFun hEq ⟨k, lt_of_lt_of_le hk hm⟩
    dsimp only [g] at h1
    simp only [hk, ↓reduceDIte] at h1
    exact congrArg Subtype.val h1
  have hcube' : CoveringDimLe (Fin (n + 1) → unitInterval) n :=
    PolishSpaces.coveringDimLe_of_isClosedEmbedding (hg_cont.isClosedEmbedding hg_inj) hcube
  exact PolishSpaces.not_coveringDimLe_fin_unitInterval n hcube'

/-- Compactly supported homeomorphism of `Fin N → ℝ` sending `0 ↦ a` and fixing every point with
`‖v‖ ≥ r`, constructed via the Banach fixed-point theorem whenever `‖a‖ ≤ r / 2` and `0 < r`. -/
def euclideanBallShift {N : ℕ} (a : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ≤ r / 2) :
    (Fin N → ℝ) ≃ₜ (Fin N → ℝ) := by
  let φ : (Fin N → ℝ) → (Fin N → ℝ) := fun v ↦ v + max 0 (1 - ‖v‖ / r) • a
  have hlip_bump : LipschitzWith (1 / r).toNNReal (fun v : Fin N → ℝ ↦ max 0 (1 - ‖v‖ / r)) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have h1 : |max 0 (1 - ‖v‖ / r) - max 0 (1 - ‖w‖ / r)| ≤ |(1 - ‖v‖ / r) - (1 - ‖w‖ / r)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(1 - ‖v‖ / r) - (1 - ‖w‖ / r)| = |‖v‖ - ‖w‖| / r := by
      rw [show (1 - ‖v‖ / r) - (1 - ‖w‖ / r) = -(‖v‖ - ‖w‖) / r by ring, abs_div, abs_neg,
        abs_of_pos hr]
    calc |max 0 (1 - ‖v‖ / r) - max 0 (1 - ‖w‖ / r)|
        ≤ |‖v‖ - ‖w‖| / r := h2 ▸ h1
      _ ≤ dist v w / r := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v w) hr.le
      _ = 1 / r * dist v w := by ring
  let stepFn (w : Fin N → ℝ) : (Fin N → ℝ) → (Fin N → ℝ) := fun v ↦ w - max 0 (1 - ‖v‖ / r) • a
  have hstep_contr : ∀ w : Fin N → ℝ, ContractingWith (1 / 2 : NNReal) (stepFn w) := by
    intro w
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : stepFn w v₁ - stepFn w v₂ =
        (max 0 (1 - ‖v₂‖ / r) - max 0 (1 - ‖v₁‖ / r)) • a := by
      dsimp only [stepFn]; rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hdist := hlip_bump.dist_le_mul v₁ v₂
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hdist
    calc |max 0 (1 - ‖v₁‖ / r) - max 0 (1 - ‖v₂‖ / r)| * ‖a‖
        ≤ (1 / r * dist v₁ v₂) * (r / 2) := mul_le_mul hdist ha (norm_nonneg a) (by positivity)
      _ = ↑(1 / 2 : NNReal) * dist v₁ v₂ := by
          push_cast
          field_simp [ne_of_gt hr]
  let inv : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun w ↦ ContractingWith.fixedPoint (stepFn w) (hstep_contr w)
  have hright : ∀ w, φ (inv w) = w := fun w ↦ by
    have hfp : w - max 0 (1 - ‖inv w‖ / r) • a = inv w := (hstep_contr w).fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp hfp).symm
  have hleft : ∀ v, inv (φ v) = v := fun v ↦ by
    have hfp : Function.IsFixedPt (stepFn (φ v)) v := by
      change φ v - max 0 (1 - ‖v‖ / r) • a = v
      dsimp only [φ]; abel
    exact ((hstep_contr (φ v)).fixedPoint_unique hfp).symm
  have hinv_cont : Continuous inv := by
    refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by linarith, fun w hw ↦ ?_⟩
    have h1 : stepFn w (inv w) = inv w := (hstep_contr w).fixedPoint_isFixedPt
    have h2 : stepFn w₀ (inv w₀) = inv w₀ := (hstep_contr w₀).fixedPoint_isFixedPt
    have htri : dist (inv w) (inv w₀) ≤
        dist (stepFn w (inv w)) (stepFn w (inv w₀)) +
        dist (stepFn w (inv w₀)) (stepFn w₀ (inv w₀)) := by
      conv_lhs => rw [← h1, ← h2]
      exact dist_triangle _ _ _
    have hpart1 : dist (stepFn w (inv w)) (stepFn w (inv w₀)) ≤
        (1 / 2 : ℝ) * dist (inv w) (inv w₀) := by
      simpa using (hstep_contr w).2.dist_le_mul (inv w) (inv w₀)
    have hpart2 : dist (stepFn w (inv w₀)) (stepFn w₀ (inv w₀)) = dist w w₀ := by
      simp [stepFn, dist_eq_norm]
    linarith
  exact
    { toFun := φ
      invFun := inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_id.add
        ((continuous_const.max (continuous_const.sub (continuous_norm.div_const r))).smul
          continuous_const)
      continuous_invFun := hinv_cont }

theorem euclideanBallShift_zero {N : ℕ} (a : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ≤ r / 2) :
    euclideanBallShift a hr ha 0 = a := by
  dsimp [euclideanBallShift]
  simp

theorem euclideanBallShift_eq_self {N : ℕ} (a : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    (ha : ‖a‖ ≤ r / 2) {v : Fin N → ℝ} (hv : r ≤ ‖v‖) :
    euclideanBallShift a hr ha v = v := by
  dsimp [euclideanBallShift]
  have hle : 1 - ‖v‖ / r ≤ 0 := by
    have : 1 ≤ ‖v‖ / r := (one_le_div hr).mpr hv
    linarith
  simp [max_eq_left hle]

/-- Extend a homeomorphism of `Fin N → ℝ` supported inside `Metric.ball 0 r` (`r < 1`) to an
autohomeomorphism of a Hausdorff space `X` containing an open copy of `Metric.ball 0 1`. -/
def extendBallHomeo [T2Space X] {N : ℕ} {U : Set X} (hUo : IsOpen U)
    (e : Metric.ball (0 : Fin N → ℝ) 1 ≃ₜ U)
    (ψ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) {r : ℝ} (hr1 : r < 1)
    (hsupp : ∀ v : Fin N → ℝ, r ≤ ‖v‖ → ψ v = v) : X ≃ₜ X := by
  classical
  have hmem_ball : ∀ v : Metric.ball (0 : Fin N → ℝ) 1,
    ψ v.val ∈ Metric.ball (0 : Fin N → ℝ) 1 := by
    intro v
    by_cases hv : r ≤ ‖v.val‖
    · rw [hsupp v.val hv]; exact v.property
    · by_contra hnot
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
      have hfix : ψ (ψ v.val) = ψ v.val := hsupp (ψ v.val) (le_trans hr1.le hnot)
      have hEq : ψ v.val = v.val := ψ.injective hfix
      have hv1 : ‖v.val‖ < 1 := by
        have hv2 := v.property
        rwa [Metric.mem_ball, dist_zero_right] at hv2
      exact not_lt.mpr hnot (hEq.symm ▸ hv1)
  have hmem_ball_symm : ∀ v : Metric.ball (0 : Fin N → ℝ) 1,
      ψ.symm v.val ∈ Metric.ball (0 : Fin N → ℝ) 1 := by
    intro v
    by_cases hv : r ≤ ‖v.val‖
    · have : ψ.symm v.val = v.val := (ψ.symm_apply_eq).mpr (hsupp v.val hv).symm
      rw [this]; exact v.property
    · by_contra hnot
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
      have hfix : ψ (ψ.symm v.val) = ψ.symm v.val := hsupp (ψ.symm v.val) (le_trans hr1.le hnot)
      rw [ψ.apply_symm_apply] at hfix
      have hv1 : ‖v.val‖ < 1 := by
        have hv2 := v.property
        rwa [Metric.mem_ball, dist_zero_right] at hv2
      exact not_lt.mpr hnot (hfix ▸ hv1)
  let f : X → X := fun x ↦ if hx : x ∈ U then
    (e ⟨ψ (e.symm ⟨x, hx⟩).val, hmem_ball _⟩).val else x
  let g : X → X := fun x ↦ if hx : x ∈ U then
    (e ⟨ψ.symm (e.symm ⟨x, hx⟩).val, hmem_ball_symm _⟩).val else x
  -- Compact core `K = e '' closedBall 0 r` is closed in `X`, so `{U, Kᶜ}` is an open cover!
  let K : Set X := Subtype.val '' (e '' (Subtype.val ⁻¹' Metric.closedBall (0 : Fin N → ℝ) r))
  have hKc : IsClosed K := by
    have hK₀ : IsCompact (Subtype.val ⁻¹' Metric.closedBall (0 : Fin N → ℝ) r :
        Set (Metric.ball (0 : Fin N → ℝ) 1)) := by
      have himg : Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (0 : Fin N → ℝ) r :
          Set (Metric.ball (0 : Fin N → ℝ) 1)) = Metric.closedBall (0 : Fin N → ℝ) r := by
        ext v
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        refine ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, ?_, hv, rfl⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
      exact isCompact_closedBall 0 r
    exact ((hK₀.image e.continuous).image continuous_subtype_val).isClosed
  have hf_id_outside : ∀ x ∈ Kᶜ, f x = x := by
    intro x hxKc
    dsimp [f]
    split_ifs with hxU
    · have hge : r ≤ ‖(e.symm ⟨x, hxU⟩).val‖ := by
        by_contra hlt
        apply hxKc
        refine ⟨⟨x, hxU⟩, ⟨e.symm ⟨x, hxU⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (not_le.mp hlt)
      have hfix := hsupp (e.symm ⟨x, hxU⟩).val hge
      have : (⟨ψ (e.symm ⟨x, hxU⟩).val, hmem_ball _⟩ : Metric.ball (0 : Fin N → ℝ) 1) =
          e.symm ⟨x, hxU⟩ := Subtype.ext hfix
      rw [this, e.apply_symm_apply]
    · rfl
  have hg_id_outside : ∀ x ∈ Kᶜ, g x = x := by
    intro x hxKc
    dsimp [g]
    split_ifs with hxU
    · have hge : r ≤ ‖(e.symm ⟨x, hxU⟩).val‖ := by
        by_contra hlt
        apply hxKc
        refine ⟨⟨x, hxU⟩, ⟨e.symm ⟨x, hxU⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (not_le.mp hlt)
      have hfix : ψ.symm (e.symm ⟨x, hxU⟩).val = (e.symm ⟨x, hxU⟩).val :=
        (ψ.symm_apply_eq).mpr (hsupp _ hge).symm
      have : (⟨ψ.symm (e.symm ⟨x, hxU⟩).val, hmem_ball_symm _⟩ : Metric.ball (0 : Fin N → ℝ) 1) =
          e.symm ⟨x, hxU⟩ := Subtype.ext hfix
      rw [this, e.apply_symm_apply]
    · rfl
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · have hOn : ContinuousOn f U := by
        have hcomp : Continuous (fun y : U ↦ (e ⟨ψ (e.symm y).val, hmem_ball _⟩).val) :=
          continuous_subtype_val.comp (e.continuous.comp (Continuous.subtype_mk
            (ψ.continuous.comp (continuous_subtype_val.comp e.symm.continuous)) _))
        rw [continuousOn_iff_continuous_domRestrict]
        exact hcomp.congr fun y ↦ by simp [f, y.property]
      exact hOn.continuousAt (hUo.mem_nhds hxU)
    · have hxKc : x ∈ Kᶜ := fun hxK ↦ by
        rcases hxK with ⟨y, _, rfl⟩; exact hxU y.property
      exact continuousAt_id.congr
        (Filter.mem_of_superset (hKc.isOpen_compl.mem_nhds hxKc) fun y hy ↦
          (hf_id_outside y hy).symm)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · have hOn : ContinuousOn g U := by
        have hcomp : Continuous (fun y : U ↦ (e ⟨ψ.symm (e.symm y).val, hmem_ball_symm _⟩).val) :=
          continuous_subtype_val.comp (e.continuous.comp (Continuous.subtype_mk
            (ψ.symm.continuous.comp (continuous_subtype_val.comp e.symm.continuous)) _))
        rw [continuousOn_iff_continuous_domRestrict]
        exact hcomp.congr fun y ↦ by simp [g, y.property]
      exact hOn.continuousAt (hUo.mem_nhds hxU)
    · have hxKc : x ∈ Kᶜ := fun hxK ↦ by
        rcases hxK with ⟨y, _, rfl⟩; exact hxU y.property
      exact continuousAt_id.congr
        (Filter.mem_of_superset (hKc.isOpen_compl.mem_nhds hxKc) fun y hy ↦
          (hg_id_outside y hy).symm)
  exact
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        dsimp [f, g]
        split_ifs with hxU hfxU
        · simp
        · exact False.elim (hfxU (e _).property)
        · rfl
      right_inv := fun x ↦ by
        dsimp [f, g]
        split_ifs with hxU hgxU
        · simp
        · exact False.elim (hgxU (e _).property)
        · rfl
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }

theorem extendBallHomeo_apply_of_mem [T2Space X] {N : ℕ} {U : Set X} (hUo : IsOpen U)
    (e : Metric.ball (0 : Fin N → ℝ) 1 ≃ₜ U)
    (ψ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) {r : ℝ} (hr1 : r < 1)
    (hsupp : ∀ v : Fin N → ℝ, r ≤ ‖v‖ → ψ v = v)
    (v : Metric.ball (0 : Fin N → ℝ) 1) (hv : ψ v.val ∈ Metric.ball (0 : Fin N → ℝ) 1) :
    extendBallHomeo hUo e ψ hr1 hsupp (e v).val = (e ⟨ψ v.val, hv⟩).val := by
  classical
  change (if hx : (e v).val ∈ U then (e ⟨ψ (e.symm ⟨(e v).val, hx⟩).val, _⟩).val else (e v).val) = _
  simp only [(e v).property, ↓reduceDIte]
  have hsymm : e.symm ⟨(e v).val, (e v).property⟩ = v := e.symm_apply_apply v
  congr 1; apply congrArg e; apply Subtype.ext
  exact congrArg ψ (congrArg Subtype.val hsymm)

theorem extendBallHomeo_apply_of_notMem [T2Space X] {N : ℕ} {U : Set X} (hUo : IsOpen U)
    (e : Metric.ball (0 : Fin N → ℝ) 1 ≃ₜ U)
    (ψ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) {r : ℝ} (hr1 : r < 1)
    (hsupp : ∀ v : Fin N → ℝ, r ≤ ‖v‖ → ψ v = v)
    {x : X} (hx : x ∉ U) :
    extendBallHomeo hUo e ψ hr1 hsupp x = x := by
  classical
  change (if h : x ∈ U then _ else x) = x
  simp only [hx, ↓reduceDIte]

/-- Every nonempty finite-dimensional CW-complex with a cell of positive dimension admits a
nontrivial autohomeomorphism supported in a top-dimensional open cell, hence is not rigid. -/
theorem cw_connected_finiteDimensional_not_subsingleton_not_rigid [h : CWComplexSpace X]
    [PreconnectedSpace X] [hdim : FiniteDimensionalSpace X] (hns : ¬Subsingleton X) :
    ¬RigidSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  obtain ⟨D, hD⟩ := hdim.out
  have hex_pos : ∃ m : ℕ, 1 ≤ m ∧ Nonempty (hCW.cell m) := by
    by_contra hno
    push Not at hno
    have hdisc : DiscreteTopology X := by
      rw [discreteTopology_iff_forall_isClosed]
      intro A
      refine hCW.closed' A (Set.subset_univ _) fun m i ↦ ?_
      rcases m with _ | m
      · have hsub : (A ∩ cwClosedCell 0 i).Subsingleton := by
          dsimp only [cwClosedCell]
          rw [Topology.RelCWComplex.closedCell_zero_eq_singleton]
          exact Set.subsingleton_singleton.anti inter_subset_right
        exact hsub.finite.isClosed
      · exact (hno (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).elim i
    have : DiscreteTopology X := hdisc
    refine hns ⟨fun x y ↦ ?_⟩
    have hcl : IsClopen ({x} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have heq : ({x} : Set X) = Set.univ := hcl.eq_univ (Set.singleton_nonempty x)
    exact (Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ y)).symm
  classical
  let dims : Finset ℕ := (Finset.range (D + 1)).filter fun m ↦ Nonempty (hCW.cell m)
  have hdims_ne : dims.Nonempty := by
    obtain ⟨m, _, hmne⟩ := hex_pos
    have hmle : m ≤ D :=
      not_lt.mp fun hgt ↦ (cw_coveringDimLe_isEmpty_cell_gt hD hgt).false hmne.some
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmle), hmne⟩⟩
  let N := dims.max' hdims_ne
  have hNne : Nonempty (hCW.cell N) := (Finset.mem_filter.mp (Finset.max'_mem dims hdims_ne)).2
  have hNpos : 1 ≤ N := by
    obtain ⟨m, hm1, hmne⟩ := hex_pos
    have hmle : m ≤ D :=
      not_lt.mp fun hgt ↦ (cw_coveringDimLe_isEmpty_cell_gt hD hgt).false hmne.some
    exact hm1.trans (Finset.le_max' dims m
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmle), hmne⟩))
  have hNmax : ∀ m, N < m → IsEmpty (hCW.cell m) := by
    intro m hm
    by_cases hmD : m ≤ D
    · refine ⟨fun j ↦ ?_⟩
      exact absurd (Finset.le_max' dims m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmD), ⟨j⟩⟩)) (not_le.mpr hm)
    · exact cw_coveringDimLe_isEmpty_cell_gt hD (not_le.mp hmD)
  obtain ⟨hopen, ⟨e⟩⟩ := cw_openCell_isOpen_of_maxDim hNmax hNne.some
  let a : Fin N → ℝ := fun _ ↦ 1 / 4
  have ha_norm : ‖a‖ ≤ (1 / 2 : ℝ) / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _; simp [a]; norm_num
  let ψ := euclideanBallShift a (r := 1 / 2) (by norm_num) ha_norm
  let H := extendBallHomeo hopen e ψ (r := 1 / 2) (by norm_num)
    (fun v hv ↦ euclideanBallShift_eq_self a (by norm_num) ha_norm hv)
  intro hrig
  have hH_id : H = Homeomorph.refl X := hrig.out H
  let p₀ : Metric.ball (0 : Fin N → ℝ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hHp : H (e p₀).val = (e p₀).val := congrArg (fun k : X ≃ₜ X ↦ k (e p₀).val) hH_id
  have ha_mem : a ∈ Metric.ball (0 : Fin N → ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro _; simp [a]; norm_num
  have hψ0 : ψ p₀.val = a := euclideanBallShift_zero a (by norm_num) ha_norm
  have hHval : H (e p₀).val = (e ⟨a, ha_mem⟩).val := by
    have h1 := extendBallHomeo_apply_of_mem hopen e ψ (r := 1 / 2) (by norm_num)
      (fun v hv ↦ euclideanBallShift_eq_self a (by norm_num) ha_norm hv) p₀ (hψ0.symm ▸ ha_mem)
    rw [h1]
    congr 1; apply congrArg e; exact Subtype.ext hψ0
  have hEq : a = 0 := congrArg Subtype.val (e.injective (Subtype.ext (hHval.symm.trans hHp)))
  have h0 : a ⟨0, by omega⟩ = 0 := congrFun hEq ⟨0, by omega⟩
  simp [a] at h0

/-- Every finite-dimensional homogeneous CW-complex is locally compact. -/
theorem cw_finiteDimensional_homogeneous_locallyCompact [h : CWComplexSpace X]
    [hdim : FiniteDimensionalSpace X] [hhom : HomogeneousSpace X] : LocallyCompactSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  obtain ⟨x₀⟩ := hne
  obtain ⟨D, hD⟩ := hdim.out
  classical
  let dims : Finset ℕ := (Finset.range (D + 1)).filter fun m ↦ Nonempty (hCW.cell m)
  have hdims_ne : dims.Nonempty := by
    have hx : x₀ ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
      rw [hCW.union']; exact Set.mem_univ x₀
    simp only [Set.mem_iUnion] at hx
    obtain ⟨m, i, _⟩ := hx
    have hmle : m ≤ D := not_lt.mp fun hgt ↦ (cw_coveringDimLe_isEmpty_cell_gt hD hgt).false i
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmle), ⟨i⟩⟩⟩
  let N := dims.max' hdims_ne
  have hNne : Nonempty (hCW.cell N) := (Finset.mem_filter.mp (Finset.max'_mem dims hdims_ne)).2
  have hNmax : ∀ m, N < m → IsEmpty (hCW.cell m) := by
    intro m hm
    by_cases hmD : m ≤ D
    · refine ⟨fun j ↦ ?_⟩
      exact absurd (Finset.le_max' dims m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmD), ⟨j⟩⟩)) (not_le.mpr hm)
    · exact cw_coveringDimLe_isEmpty_cell_gt hD (not_le.mp hmD)
  obtain ⟨hopen, ⟨e⟩⟩ := cw_openCell_isOpen_of_maxDim hNmax hNne.some
  let p : X := (e ⟨0, Metric.mem_ball_self zero_lt_one⟩).val
  have hp_nhds : ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 p := by
    let K₀ : Set (Metric.ball (0 : Fin N → ℝ) 1) :=
      Subtype.val ⁻¹' Metric.closedBall 0 (1 / 2)
    have hK₀_cmp : IsCompact K₀ := by
      have himg : Subtype.val '' K₀ = Metric.closedBall (0 : Fin N → ℝ) (1 / 2) := by
        ext v
        simp only [Set.mem_image, Set.mem_preimage, K₀, Subtype.exists]
        constructor
        · rintro ⟨_, _, hv, rfl⟩; exact hv
        · intro hv
          refine ⟨v, ?_, hv, rfl⟩
          rw [Metric.mem_closedBall] at hv
          rw [Metric.mem_ball]
          linarith
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
      exact isCompact_closedBall 0 (1 / 2)
    let K : Set X := Subtype.val '' (e '' K₀)
    have hK_cmp : IsCompact K := (hK₀_cmp.image e.continuous).image continuous_subtype_val
    have hU_open : IsOpen (Subtype.val '' (e '' (Subtype.val ⁻¹' Metric.ball (0 : Fin N → ℝ)
      (1 / 2)))) :=
      hopen.isOpenMap_subtype_val _ (e.isOpenMap _
        (Metric.isOpen_ball.preimage continuous_subtype_val))
    have hpU : p ∈ Subtype.val '' (e '' (Subtype.val ⁻¹' Metric.ball (0 : Fin N → ℝ) (1 / 2))) :=
      ⟨e ⟨0, Metric.mem_ball_self zero_lt_one⟩,
       ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.mem_ball_self (by norm_num), rfl⟩, rfl⟩
    have hUK : Subtype.val '' (e '' (Subtype.val ⁻¹' Metric.ball (0 : Fin N → ℝ) (1 / 2))) ⊆ K :=
      Set.image_mono (Set.image_mono fun _ hv ↦ Metric.ball_subset_closedBall hv)
    exact ⟨K, hK_cmp, Filter.mem_of_superset (hU_open.mem_nhds hpU) hUK⟩
  obtain ⟨K, hKcmp, hKnhds⟩ := hp_nhds
  have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ by
    obtain ⟨φ, hφ⟩ := hhom.out p x
    refine ⟨φ '' K, hKcmp.image φ.continuous, ?_⟩
    rw [← hφ]
    exact φ.isOpenMap.image_mem_nhds hKnhds⟩
  infer_instance

/-- Every finite-dimensional homogeneous CW-complex is strongly locally homogeneous (every point
has a Euclidean ball neighbourhood). -/
theorem cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous [h : CWComplexSpace X]
    [hdim : FiniteDimensionalSpace X] [hhom : HomogeneousSpace X] :
    StronglyLocallyHomogeneousSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  rcases isEmpty_or_nonempty X with _ | hne
  · exact ⟨fun x ↦ IsEmpty.elim inferInstance x⟩
  obtain ⟨x₀⟩ := hne
  obtain ⟨D, hD⟩ := hdim.out
  classical
  let dims : Finset ℕ := (Finset.range (D + 1)).filter fun m ↦ Nonempty (hCW.cell m)
  have hdims_ne : dims.Nonempty := by
    have hx : x₀ ∈ ⋃ (n : ℕ) (i : hCW.cell n), hCW.map n i '' Metric.closedBall 0 1 := by
      rw [hCW.union']; exact Set.mem_univ x₀
    simp only [Set.mem_iUnion] at hx
    obtain ⟨m, i, _⟩ := hx
    have hmle : m ≤ D := not_lt.mp fun hgt ↦ (cw_coveringDimLe_isEmpty_cell_gt hD hgt).false i
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmle), ⟨i⟩⟩⟩
  let N := dims.max' hdims_ne
  have hNne : Nonempty (hCW.cell N) := (Finset.mem_filter.mp (Finset.max'_mem dims hdims_ne)).2
  have hNmax : ∀ m, N < m → IsEmpty (hCW.cell m) := by
    intro m hm
    by_cases hmD : m ≤ D
    · refine ⟨fun j ↦ ?_⟩
      exact absurd (Finset.le_max' dims m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmD), ⟨j⟩⟩)) (not_le.mpr hm)
    · exact cw_coveringDimLe_isEmpty_cell_gt hD (not_le.mp hmD)
  obtain ⟨hopen, ⟨e⟩⟩ := cw_openCell_isOpen_of_maxDim hNmax hNne.some
  let p : X := (e ⟨0, Metric.mem_ball_self zero_lt_one⟩).val
  -- First prove SLH at the centre `p` of the open Euclidean ball `e`: any two points in
  -- `ball 0 (r / 4)` can be moved to `0` (hence to each other) by `euclideanBallShift` supported
  -- in `ball 0 r`!
  have hSLH_p : ∀ W : Set X, IsOpen W → p ∈ W →
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
        ∀ a ∈ U, ∀ b ∈ U, ∃ φ : X ≃ₜ X, φ a = b ∧ ∀ z, z ∉ U → φ z = z := by
    intro W hWo hpW
    have hpre : IsOpen ((fun v : Metric.ball (0 : Fin N → ℝ) 1 ↦ (e v).val) ⁻¹' W) :=
      hWo.preimage (continuous_subtype_val.comp e.continuous)
    have h0pre : (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Metric.ball (0 : Fin N → ℝ) 1) ∈
        (fun v : Metric.ball (0 : Fin N → ℝ) 1 ↦ (e v).val) ⁻¹' W := hpW
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hpre _ h0pre
    let r : ℝ := min (1 / 2) (δ / 2)
    have hrpos : 0 < r := lt_min (by norm_num) (by linarith)
    have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hrδ : r < δ := (min_le_right _ _).trans_lt (by linarith)
    -- Take `U = e '' ball 0 (r / 2)`? No, we need `φ` supported in `U` itself!
    -- Take `U = e '' ball 0 r`, and move any `a ∈ ball 0 r` to `0` via a finite chain of small
    -- shifts `euclideanBallShift` supported inside `ball 0 r`!
    -- Specifically, for any `v ∈ ball 0 r`, choose `k : ℕ` large enough that `‖v‖ / (k + 1) ≤ (r -
    -- ‖v‖) / 2`?
    -- Wait: along the straight segment `t ↦ (j / k) • v`, every step moves by `d = (1 / k) • v`
    -- inside a ball of radius `s = (r - ‖v‖) / 2` centred at `(j / k) • v`, which lies ENTIRELY
    -- inside `ball 0 r`!
    let U : Set X := Subtype.val '' (e '' (Subtype.val ⁻¹' Metric.ball (0 : Fin N → ℝ) r))
    have hUo : IsOpen U :=
      hopen.isOpenMap_subtype_val _ (e.isOpenMap _
        (Metric.isOpen_ball.preimage continuous_subtype_val))
    have hpU : p ∈ U :=
      ⟨e ⟨0, Metric.mem_ball_self zero_lt_one⟩,
       ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.mem_ball_self hrpos, rfl⟩, rfl⟩
    have hUW : U ⊆ W := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      apply hδsub
      change dist v.val 0 < δ
      exact (Metric.mem_ball.mp hv).trans hrδ
    -- Helper: move `0 ↦ v` inside `ball 0 r` by a homeomorphism fixing `‖w‖ ≥ r`!
    have hmove : ∀ v : Fin N → ℝ, ‖v‖ < r →
        ∃ ψ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ), ψ 0 = v ∧ ∀ w, r ≤ ‖w‖ → ψ w = w := by
      intro v hv
      -- Choose `k ≥ 1` with `‖v‖ / k ≤ (r - ‖v‖) / 2`.
      have hgap : 0 < (r - ‖v‖) / 2 := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (‖v‖ / ((r - ‖v‖) / 2))
      let m : ℕ := k + 1
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos k)
      let step : Fin N → ℝ := ((1 : ℝ) / m) • v
      have hstep_le : ‖step‖ ≤ (r - ‖v‖) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hlt : ‖v‖ / ((r - ‖v‖) / 2) < m := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
        have := (div_lt_iff₀ hgap).mp hlt
        calc (1 / (m : ℝ)) * ‖v‖ = ‖v‖ / m := by ring
          _ ≤ (r - ‖v‖) / 2 := (div_le_iff₀ hmpos).mpr (by linarith)
      let s : ℝ := (r - ‖v‖) / 2
      -- At stage `j : ℕ` (`j ≤ m`), conjugate `euclideanBallShift step (r := 2 * s)` by
      -- translation to `c_j = (j / m) • v`: it sends `c_j ↦ c_{j+1}` and fixes everything outside
      -- `ball c_j (r - ‖v‖) ⊆ ball 0 r`!
      have hchain : ∀ j : ℕ, j ≤ m →
          ∃ ψ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ),
            ψ 0 = ((j : ℝ) / m) • v ∧ ∀ w, r ≤ ‖w‖ → ψ w = w := by
        intro j hj
        induction j with
        | zero =>
          exact ⟨Homeomorph.refl _, by simp, fun _ _ ↦ rfl⟩
        | succ j ih =>
          obtain ⟨ψ₁, hψ₁0, hψ₁supp⟩ := ih (Nat.le_of_succ_le hj)
          let c : Fin N → ℝ := ((j : ℝ) / m) • v
          have hc_le : ‖c‖ ≤ ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hjle : (j : ℝ) / m ≤ 1 :=
              (div_le_one hmpos).mpr (by exact_mod_cast Nat.le_of_succ_le hj)
            exact mul_le_of_le_one_left (norm_nonneg v) hjle
          have hs2 : 0 < r - ‖v‖ := by linarith
          have hstep2 : ‖step‖ ≤ (r - ‖v‖) / 2 := hstep_le
          let shift := euclideanBallShift step hs2 hstep2
          let conj : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
            (Homeomorph.subRight c).trans (shift.trans (Homeomorph.addRight c))
          refine ⟨ψ₁.trans conj, ?_, ?_⟩
          · change (shift (ψ₁ 0 - c) + c) = ((↑(j + 1) : ℝ) / m) • v
            rw [hψ₁0, sub_self, euclideanBallShift_zero]
            dsimp only [step, c]
            rw [← add_smul]
            congr 1
            push_cast
            ring
          · intro w hw
            change shift (ψ₁ w - c) + c = w
            rw [hψ₁supp w hw]
            have hge : r - ‖v‖ ≤ ‖w - c‖ := by
              have htri : ‖w‖ ≤ ‖c‖ + ‖w - c‖ := norm_le_insert' w c
              linarith
            rw [euclideanBallShift_eq_self step hs2 hstep2 hge]
            abel
      obtain ⟨ψ, hψ0, hψsupp⟩ := hchain m le_rfl
      refine ⟨ψ, ?_, hψsupp⟩
      rw [hψ0, div_self (ne_of_gt hmpos), one_smul]
    refine ⟨U, hUo, hpU, hUW, fun a ha b hb ↦ ?_⟩
    rcases ha with ⟨_, ⟨va, hva, rfl⟩, rfl⟩
    rcases hb with ⟨_, ⟨vb, hvb, rfl⟩, rfl⟩
    obtain ⟨ψa, hψa0, hψasupp⟩ :=
      hmove va.val (by simpa [Metric.mem_ball, dist_zero_right] using hva)
    obtain ⟨ψb, hψb0, hψbsupp⟩ :=
      hmove vb.val (by simpa [Metric.mem_ball, dist_zero_right] using hvb)
    let ψ := ψa.symm.trans ψb
    have hψsupp : ∀ w, r ≤ ‖w‖ → ψ w = w := fun w hw ↦ by
      have ha' : ψa.symm w = w := (ψa.symm_apply_eq).mpr (hψasupp w hw).symm
      simp [ψ, ha', hψbsupp w hw]
    let φ := extendBallHomeo hopen e ψ hr1 hψsupp
    refine ⟨φ, ?_, ?_⟩
    · have hψva : ψ va.val = vb.val := by
        change ψb (ψa.symm va.val) = vb.val
        have h1 : ψa.symm va.val = 0 := (ψa.symm_apply_eq).mpr hψa0.symm
        rw [h1, hψb0]
      have h1 := extendBallHomeo_apply_of_mem hopen e ψ hr1 hψsupp va (hψva.symm ▸ vb.property)
      rw [h1]
      congr 1; apply congrArg e; exact Subtype.ext hψva
    · intro z hzU
      by_cases hzopen : z ∈ cwOpenCell N hNne.some
      · let vz : Metric.ball (0 : Fin N → ℝ) 1 := e.symm ⟨z, hzopen⟩
        have hge : r ≤ ‖vz.val‖ := by
          by_contra hlt
          apply hzU
          refine ⟨⟨z, hzopen⟩, ⟨vz, ?_, e.apply_symm_apply _⟩, rfl⟩
          simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hlt
        have hψvz : ψ vz.val = vz.val := hψsupp _ hge
        have hz_eq : (e vz).val = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzopen⟩)
        have h1 := extendBallHomeo_apply_of_mem hopen e ψ hr1 hψsupp vz (hψvz.symm ▸ vz.property)
        rw [← hz_eq, h1]
        congr 1; apply congrArg e; exact Subtype.ext hψvz
      · exact extendBallHomeo_apply_of_notMem hopen e ψ hr1 hψsupp hzopen
  -- Transport SLH from `p` to every point `x : X` by homogeneity!
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := hhom.out p x
  obtain ⟨U, hUo, hpU, hUW, hUtrans⟩ :=
    hSLH_p (τ ⁻¹' W) (hWo.preimage τ.continuous) (by simpa [hτ] using hxW)
  refine ⟨τ '' U, τ.isOpenMap _ hUo, ⟨p, hpU, hτ⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hUW hu
  · rintro a ⟨ua, hua, rfl⟩ b ⟨ub, hub, rfl⟩
    obtain ⟨φ, hφab, hφsupp⟩ := hUtrans ua hua ub hub
    refine ⟨τ.symm.trans (φ.trans τ), by simp [hφab], fun z hz ↦ ?_⟩
    have hz' : τ.symm z ∉ U := fun hmem ↦ hz ⟨τ.symm z, hmem, τ.apply_symm_apply z⟩
    simp [hφsupp _ hz']

end CWPointSet

end TopologyByExample.CWComplexes
