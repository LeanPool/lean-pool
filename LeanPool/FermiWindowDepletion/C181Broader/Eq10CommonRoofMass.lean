/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HypographHausdorffVolume
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Sequences

/-! A single simultaneous Hausdorff extraction, directly in the printed roof
coordinates. The finite-mesh vertical volumes determine the limit mass for
each of the same three roofs, preserving their true projections and sum. -/
public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace Metric
open scoped Pointwise Topology
namespace C181Broader
private abbrev RF (d : ℕ) := (Fin d → ℝ) × ℝ

private def map₂ {d : ℕ} (f : RF d × RF d → RF d) (cf : Continuous f)
    (K L : NonemptyCompacts (RF d)) : NonemptyCompacts (RF d) :=
  (K ×ˢ L).map f cf

private theorem map₂_lim {d : ℕ} (f : RF d × RF d → RF d) (cf : Continuous f)
    {k l : ℕ → NonemptyCompacts (RF d)} {K L : NonemptyCompacts (RF d)}
    (hk : Tendsto k atTop (𝓝 K)) (hl : Tendsto l atTop (𝓝 L)) :
    Tendsto (fun n => map₂ f cf (k n) (l n)) atTop (𝓝 (map₂ f cf K L)) :=
  cf.nonemptyCompacts_map.continuousAt.tendsto.comp
    (NonemptyCompacts.continuous_prod.continuousAt.tendsto.comp (hk.prodMk_nhds hl))

private theorem roof_convex_lim {d : ℕ} {k : ℕ → NonemptyCompacts (RF d)} {K : NonemptyCompacts
  (RF d)}
    (hk : Tendsto k atTop (𝓝 K)) (c : ∀ n, Convex ℝ (k n : Set (RF d))) : Convex ℝ (K : Set (RF
      d)) := by
  intro x hx y hy a b ha hb hab
  let f (p : RF d × RF d) := a • p.1 + b • p.2
  have hf : Continuous f := (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  have sub (n : ℕ) : map₂ f hf (k n) (k n) ≤ k n := by
    rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    exact c n hv hw ha hb hab
  have h := le_of_tendsto_of_tendsto' (map₂_lim f hf hk hk) hk sub
  exact h (show f (x, y) ∈ map₂ f hf K K from ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

/-- If the three actual scaled mesh volumes approach their exponents/2, the
same limit roofs realize all three exact masses and projections and retain
the required Minkowski inclusion. No independently chosen subsequences. -/
theorem eq10_common_roof_half_masses {d : ℕ}
    (B : Set ((Fin d → ℝ) × ℝ)) (hB : IsCompact B)
    (P : Fin 3 → Set (Fin d → ℝ)) (J : Fin 3 → ℝ)
    (k : ℕ → Fin 3 → Set ((Fin d → ℝ) × ℝ))
    (kc : ∀ n i, IsCompact (k n i)) (kn : ∀ n i, (k n i).Nonempty)
    (cv : ∀ n i, Convex ℝ (k n i)) (kb : ∀ n i, k n i ⊆ B)
    (proj : ∀ n i, Prod.fst '' k n i = P i)
    (plus : ∀ n, k n 0 + k n 1 ⊆ k n 2)
    (mass : ∀ i, Tendsto (fun n => (volume (k n i)).toReal) atTop (𝓝 (J i / 2))) :
    ∃ (K : Fin 3 → Set ((Fin d → ℝ) × ℝ)) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i, IsCompact (K i) ∧ (K i).Nonempty ∧ Convex ℝ (K i) ∧ K i ⊆ B ∧
        Prod.fst '' K i = P i ∧ (volume (K i)).toReal = J i / 2 ∧
        Tendsto (fun n => hausdorffDist (K i) (k (σ n) i)) atTop (𝓝 0)) ∧
      K 0 + K 1 ⊆ K 2 := by
  classical
  let V := RF d
  let S := {L : NonemptyCompacts V | (L : Set V) ⊆ B}
  let v (n : ℕ) (i : Fin 3) : NonemptyCompacts V := ⟨⟨k n i, kc n i⟩, kn n i⟩
  have hbox : IsCompact ((univ : Set (Fin 3)).pi fun _ => S) :=
    isCompact_univ_pi (fun _ => NonemptyCompacts.isCompact_subsets_of_isCompact hB)
  obtain ⟨K, hK, σ, hσ, hlim⟩ := hbox.tendsto_subseq (x := v) (fun n i _ => kb n i)
  have lim (i) : Tendsto (fun n => v (σ n) i) atTop (𝓝 (K i)) :=
    (tendsto_pi_nhds.mp hlim) i
  refine ⟨fun i => (K i : Set V), σ, hσ, ?_, ?_⟩
  · intro i
    have convex := roof_convex_lim (lim i) (fun n => cv (σ n) i)
    have hd : Tendsto (fun n => hausdorffDist (K i : Set V) (k (σ n) i)) atTop (𝓝 0) := by
      change Tendsto (fun n => dist (K i) (v (σ n) i)) atTop (𝓝 0)
      simpa only [dist_comm (v _ _)] using tendsto_iff_dist_tendsto_zero.mp (lim i)
    have hm := native_hypograph_hausdorff_volume (K i).isCompact (K i).nonempty convex
      (fun n => kc (σ n) i) (fun n => kn (σ n) i) (fun n => cv (σ n) i) hB (fun n => kb (σ n) i) hd
    have pr : Prod.fst '' (K i : Set V) = P i := by
      let W := (v 0 i).map Prod.fst continuous_fst
      have eq (n : ℕ) : (v (σ n) i).map Prod.fst continuous_fst = W :=
        NonemptyCompacts.ext ((proj _ i).trans (proj 0 i).symm)
      have limP := continuous_fst.nonemptyCompacts_map.continuousAt.tendsto.comp (lim i)
      have lc : Tendsto (fun n : ℕ => (v (σ n) i).map Prod.fst continuous_fst) atTop (𝓝 W) := by
        simpa only [eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => W) atTop (𝓝 W))
      have same : (K i).map Prod.fst continuous_fst = W := tendsto_nhds_unique limP lc
      have eqP := congrArg (fun L : NonemptyCompacts (Fin d → ℝ) => (L : Set (Fin d → ℝ))) same
      change Prod.fst '' (K i : Set V) = Prod.fst '' k 0 i at eqP
      exact eqP.trans (proj 0 i)
    exact ⟨(K i).isCompact, (K i).nonempty, convex, hK i (mem_univ _), pr,
      tendsto_nhds_unique hm ((mass i).comp hσ.tendsto_atTop), hd⟩
  · let f (p : V × V) := p.1 + p.2
    have hf : Continuous f := continuous_fst.add continuous_snd
    have sub (n) : map₂ f hf (v (σ n) 0) (v (σ n) 1) ≤ v (σ n) 2 := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact plus (σ n) (Set.add_mem_add ha hb)
    have h := le_of_tendsto_of_tendsto' (map₂_lim f hf (lim 0) (lim 1)) (lim 2) sub
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h (show f (a, b) ∈ map₂ f hf (K 0) (K 1) from ⟨(a, b), ⟨ha, hb⟩, rfl⟩)

end C181Broader
