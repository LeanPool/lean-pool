/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite assembly of actual corner passages

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G11_FiniteCornerPassageAssembly`.
This is the elementary finite assembly step, independent of the construction of a corner.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps HostCyclicPassage
open scoped ContDiff

/-- Actual individually constructed corner passages assemble on a common parameter
neighborhood, compact ball, and positive input interval with one weighted error bound.

Source: §2.4, lines 269–274, spelling out the finite uniformity implicit in R_k.
Intersect the finitely many open parameter neighborhoods. Select corner k's neighborhood
and path from its kth construction; restriction retains the entire ODE witness and every
physical section. Intersect each open transition domain with the common parameter set.
Take the minima of positive parameter radii, input radii and error exponents, and the
maximum of the positive constants. The smaller closed ball lies in every original ball,
and the smaller input interval lies in every original strip. The minimum exponent remains
below every local ratio; for 0<t<1, reducing the exponent increases t^eta. Hence each error
bound implies the common one. Smoothness and coefficient continuity persist by restriction.
No field regularity, saddle construction or first-return result is used in this assembly.
-/
theorem finiteCornerPassageAssembly {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T)
    (hcorner : ∀ k : Edge s,
    ∃ (W : Set (Parameters s)) (hW : IsOpen W) (hzero : (0 : Parameters s) ∈ W)
      (hsub : W ⊆ D₀.parameters),
      let D := D₀.restrictParameters W hW hzero hsub
      ∃ (N : HostCyclicPassage.Neighborhoods D) (R : HostCyclicPassage.TransitionMaps D N)
        (r tStar C η : ℝ) (κ : Parameters s → ℝ) (error : Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        0 < r ∧ P ⊆ W ∧ IsCompact P ∧
        0 < tStar ∧ tStar < 1 ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, η < perturbedRatio d p.2 k) ∧
        P ×ˢ Ioo (0 : ℝ) tStar ⊆ R.domain k ∧
        (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (ContinuousOn κ W ∧ ∀ p ∈ W, 0 < κ p) ∧
        (∀ p ∈ P, ContDiffOn ℝ 1 (error p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ p * t ^ perturbedRatio d p.2 k * (1 + error p t) ∧
            |error p t| + t * |deriv (error p) t| ≤ C * t ^ η)) :
    ∃ (W : Set (Parameters s)) (hW : IsOpen W) (hzero : (0 : Parameters s) ∈ W)
      (hsub : W ⊆ D₀.parameters),
      let D := D₀.restrictParameters W hW hzero hsub
      ∃ (N : HostCyclicPassage.Neighborhoods D) (R : HostCyclicPassage.TransitionMaps D N)
        (r tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
        (error : Edge s → Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        0 < r ∧ P ⊆ W ∧ IsCompact P ∧
        0 < tStar ∧ tStar < 1 ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, P ×ˢ Ioo (0 : ℝ) tStar ⊆ R.domain k) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) W ∧ ∀ p ∈ W, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) := by
  classical
  choose W hW hzero hsub N₀ R₀ r₀ t₀ C₀ η₀ κ error hr₀ hball hcompact
    ht₀ ht₁ hC₀ hη₀ hη₁ hratio hdomain hsmoothR hκ herror using hcorner
  let W' : Set (Parameters s) := ⋂ k, W k
  have hW' : IsOpen W' := isOpen_iInter_of_finite hW
  have hzero' : (0 : Parameters s) ∈ W' := mem_iInter.mpr hzero
  have hWsub (k : Edge s) : W' ⊆ W k := fun _ hp ↦ mem_iInter.mp hp k
  have hsub' : W' ⊆ D₀.parameters := (hWsub (last s)).trans (hsub (last s))
  let D := D₀.restrictParameters W' hW' hzero' hsub'
  let N : HostCyclicPassage.Neighborhoods D := {
    incoming := fun k ↦ (N₀ k).incoming k
    corner := fun k ↦ (N₀ k).corner k
    outgoing := fun k ↦ (N₀ k).outgoing k
    incoming_open := fun k ↦ (N₀ k).incoming_open k
    corner_open := fun k ↦ (N₀ k).corner_open k
    outgoing_open := fun k ↦ (N₀ k).outgoing_open k
    vertex_mem := fun k ↦ (N₀ k).vertex_mem k
    incoming_reference := fun k ↦ (N₀ k).incoming_reference k
    outgoing_reference := fun k ↦ (N₀ k).outgoing_reference k
    corner_incoming_reference := fun k ↦ (N₀ k).corner_incoming_reference k
    corner_outgoing_reference := fun k ↦ (N₀ k).corner_outgoing_reference k
    sector := fun p k ↦ (N₀ k).sector p k
    sector_open := fun p hp k ↦ (N₀ k).sector_open p (hWsub k hp) k
    sector_sub := fun p hp k ↦ (N₀ k).sector_sub p (hWsub k hp) k
    sector_avoids_vertex := fun p hp k ↦ (N₀ k).sector_avoids_vertex p (hWsub k hp) k }
  let R : HostCyclicPassage.TransitionMaps D N := {
    domain := fun k ↦ (R₀ k).domain k ∩ (W' ×ˢ (univ : Set ℝ))
    domain_open := fun k ↦ ((R₀ k).domain_open k).inter (hW'.prod isOpen_univ)
    passage := fun k ↦ (R₀ k).passage k
    flight := fun k ↦ (R₀ k).flight k
    path := fun k ↦ (R₀ k).path k
    realizes := by
      intro k z hz
      have h := (R₀ k).realizes k z hz.1
      exact ⟨hz.2.1, h.2⟩ }
  have hne : (Finset.univ : Finset (Edge s)).Nonempty := ⟨last s, Finset.mem_univ _⟩
  let r := Finset.univ.inf' hne r₀
  let tStar := Finset.univ.inf' hne t₀
  let C := Finset.univ.sup' hne C₀
  let η := Finset.univ.inf' hne η₀
  have hr : 0 < r := (Finset.lt_inf'_iff hne).mpr (fun k _ ↦ hr₀ k)
  have ht : 0 < tStar := (Finset.lt_inf'_iff hne).mpr (fun k _ ↦ ht₀ k)
  have hη : 0 < η := (Finset.lt_inf'_iff hne).mpr (fun k _ ↦ hη₀ k)
  have hrle (k : Edge s) : r ≤ r₀ k := Finset.inf'_le _ (Finset.mem_univ k)
  have htle (k : Edge s) : tStar ≤ t₀ k := Finset.inf'_le _ (Finset.mem_univ k)
  have hηle (k : Edge s) : η ≤ η₀ k := Finset.inf'_le _ (Finset.mem_univ k)
  have hCle (k : Edge s) : C₀ k ≤ C := Finset.le_sup' _ (Finset.mem_univ k)
  have hPsub (k : Edge s) : Metric.closedBall (0 : Parameters s) r ⊆
      Metric.closedBall (0 : Parameters s) (r₀ k) :=
    Metric.closedBall_subset_closedBall (hrle k)
  have hPW : Metric.closedBall (0 : Parameters s) r ⊆ W' := by
    intro p hp
    exact mem_iInter.mpr (fun k ↦ hball k (hPsub k hp))
  have htsub (k : Edge s) : Ioo (0 : ℝ) tStar ⊆ Ioo 0 (t₀ k) :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans_le (htle k)⟩
  refine ⟨W', hW', hzero', hsub', N, R, r, tStar, C, η, κ, error,
    hr, hPW, isCompact_closedBall _ _, ht, (htle (last s)).trans_lt (ht₁ (last s)),
    (hC₀ (last s)).trans_le (hCle (last s)), hη,
    (hηle (last s)).trans_lt (hη₁ (last s)), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k
    exact (hηle k).trans_lt (hratio k p (hPsub k hp))
  · intro k z hz
    exact ⟨hdomain k ⟨hPsub k hz.1, htsub k hz.2⟩, hPW hz.1, mem_univ _⟩
  · intro k
    exact ⟨(hsmoothR k).1.mono inter_subset_left, (hsmoothR k).2.mono inter_subset_left⟩
  · intro k
    exact ⟨(hκ k).1.mono (hWsub k), fun p hp ↦ (hκ k).2 p (hWsub k hp)⟩
  · intro k p hp
    obtain ⟨hreg, hest⟩ := herror k p (hPsub k hp)
    refine ⟨hreg.mono (htsub k), ?_⟩
    intro t ht
    obtain ⟨hexp, hbound⟩ := hest t (htsub k ht)
    refine ⟨hexp, hbound.trans ?_⟩
    exact mul_le_mul (hCle k)
      (Real.rpow_le_rpow_of_exponent_ge ht.1
        (ht.2.trans ((htle (last s)).trans_lt (ht₁ (last s)))).le (hηle k))
      (Real.rpow_nonneg ht.1.le _) ((hC₀ (last s)).trans_le (hCle (last s))).le

end Hilbert16
