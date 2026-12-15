/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofVolumeHeight
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! # Eq21 Actual Roof Hausdorff -/

public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Pointwise Topology

namespace C181Broader

/-- Simultaneous Hausdorff subsequence of three nonempty compact roof
sequences within a single compact physical bound. Three independent
subsequences are not substituted. -/
theorem eq21_actual_common_roof_hausdorff_subseq {E : Type*} [MetricSpace E]
    (D : Set E) (hD : IsCompact D) (K L W : ℕ → NonemptyCompacts E)
    (hK : ∀ n, ↑(K n) ⊆ D) (hL : ∀ n, ↑(L n) ⊆ D) (hW : ∀ n, ↑(W n) ⊆ D) :
    ∃ (K' L' W' : NonemptyCompacts E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (K ∘ φ) atTop (𝓝 K') ∧
      Tendsto (L ∘ φ) atTop (𝓝 L') ∧ Tendsto (W ∘ φ) atTop (𝓝 W') := by
  let S : Set (NonemptyCompacts E) := {C | (C : Set E) ⊆ D}
  have hS : IsCompact S := NonemptyCompacts.isCompact_subsets_of_isCompact hD
  let B (n : ℕ) : NonemptyCompacts E × NonemptyCompacts E × NonemptyCompacts E := (K n, L n, W n)
  have hB (n : ℕ) : B n ∈ S ×ˢ (S ×ˢ S) := ⟨hK n, hL n, hW n⟩
  obtain ⟨T, _, φ, hφ, hT⟩ := (hS.prod (hS.prod hS)).tendsto_subseq hB
  change Tendsto (fun n => (K (φ n), L (φ n), W (φ n))) atTop (𝓝 T) at hT
  let p₁ : (NonemptyCompacts E × NonemptyCompacts E × NonemptyCompacts E) → NonemptyCompacts E :=
    fun X => X.1
  let p₂ : (NonemptyCompacts E × NonemptyCompacts E × NonemptyCompacts E) → NonemptyCompacts E :=
    fun X => X.2.1
  let p₃ : (NonemptyCompacts E × NonemptyCompacts E × NonemptyCompacts E) → NonemptyCompacts E :=
    fun X => X.2.2
  have h₁ : Continuous p₁ := continuous_fst
  have h₂ : Continuous p₂ := continuous_fst.comp continuous_snd
  have h₃ : Continuous p₃ := continuous_snd.comp continuous_snd
  have hK' := (h₁.tendsto T).comp hT
  have hL' := (h₂.tendsto T).comp hT
  have hW' := (h₃.tendsto T).comp hT
  exact ⟨T.1, T.2.1, T.2.2, φ, hφ, hK', hL', hW'⟩

/-- Constant projected compact base remains exactly that base under
the actual Hausdorff limit. No smaller projection is admitted. -/
theorem eq21_actual_hausdorff_projection_const {E X : Type*} [MetricSpace E] [TopologicalSpace X]
  [T2Space X]
    (f : E → X) (hf : Continuous f) (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (S : Set X) (hK : Tendsto K atTop (𝓝 L)) (hproj : ∀ n, f '' (K n : Set E) = S) :
    f '' (L : Set E) = S := by
  let Q := (K 0).map f hf
  have hu : (fun n => (K n).map f hf) = fun _ => Q := by
    funext n
    apply NonemptyCompacts.ext
    rw [NonemptyCompacts.coe_map, hproj n, show (Q : Set X) = S from hproj 0]
  have h := (hf.nonemptyCompacts_map.continuousAt.tendsto).comp hK
  change Tendsto (fun n => (K n).map f hf) atTop (𝓝 (L.map f hf)) at h
  rw [hu] at h
  have hr : L.map f hf = Q := tendsto_nhds_unique h tendsto_const_nhds
  exact (congrArg (fun T : NonemptyCompacts X => (T : Set X)) hr).trans (hproj 0)

/-- Each point in the limiting nonempty compact has genuine approximants
in the original Hausdorff-convergent compacts, with an explicit vanishing
distance bound. -/
theorem eq21_hausdorff_limit_approx {E : Type*} [MetricSpace E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 L)) {x : E} (hx : x ∈ (L : Set E)) :
    ∃ y : ℕ → E, (∀ n, y n ∈ (K n : Set E)) ∧ Tendsto y atTop (𝓝 x) := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hD : ∀ n, ∃ y ∈ (K n : Set E), dist y x < dist (K n) L + e n := by
    intro n
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (K n).nonempty
      L.nonempty (K n).isCompact.isBounded L.isCompact.isBounded
    exact Metric.exists_dist_lt_of_hausdorffDist_lt' hx
      (by rw [← NonemptyCompacts.dist_eq]; exact lt_add_of_pos_right _ (he n)) hfin
  choose z hz hd using hD
  refine ⟨z, hz, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hE : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hC := (tendsto_iff_dist_tendsto_zero.1 hK).add hE
  rw [zero_add] at hC
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) hC

/-- A limit of genuine members of the approximating roofs belongs to
the limiting physical compact. This is closed membership, not an
inclusion asserted for arbitrary sets. -/
theorem eq21_hausdorff_mem_of_tendsto {E : Type*} [MetricSpace E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 L)) (y : ℕ → E) (x : E)
    (hy : ∀ n, y n ∈ (K n : Set E)) (ht : Tendsto y atTop (𝓝 x)) :
    x ∈ (L : Set E) :=
  NonemptyCompacts.isClosed_setOfPred_mem.mem_of_tendsto (ht.prodMk_nhds hK)
    (Eventually.of_forall hy)

/-- A Hausdorff limit of native convex roofs is convex in the original
ambient geometry. -/
theorem eq21_actual_hausdorff_convex_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 L)) (hc : ∀ n, Convex ℝ (K n : Set E)) :
    Convex ℝ (L : Set E) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨X, hX, htX⟩ := eq21_hausdorff_limit_approx K L hK hx
  obtain ⟨Y, hY, htY⟩ := eq21_hausdorff_limit_approx K L hK hy
  exact eq21_hausdorff_mem_of_tendsto K L hK (fun n => a • X n + b • Y n) _
    (fun n => hc n (hX n) (hY n) ha hb hab)
    ((htX.const_smul a).add (htY.const_smul b))

/-- The simultaneous limits preserve the actual Minkowski inclusion of
the three physical roof sequences. -/
theorem eq21_actual_hausdorff_add_subset_limit {E : Type*} [NormedAddCommGroup E]
    (K L W : ℕ → NonemptyCompacts E) (K' L' W' : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 K')) (hL : Tendsto L atTop (𝓝 L'))
    (hW : Tendsto W atTop (𝓝 W'))
    (hAdd : ∀ n, (K n : Set E) + (L n : Set E) ⊆ (W n : Set E)) :
    (K' : Set E) + (L' : Set E) ⊆ (W' : Set E) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨X, hX, htX⟩ := eq21_hausdorff_limit_approx K K' hK hx
  obtain ⟨Y, hY, htY⟩ := eq21_hausdorff_limit_approx L L' hL hy
  exact eq21_hausdorff_mem_of_tendsto W W' hW (fun n => X n + Y n) _
    (fun n => hAdd n (add_mem_add (hX n) (hY n))) (htX.add htY)

end C181Broader
