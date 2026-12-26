/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Metrizable.Basic

/-!
# Eberlein–Šmulian, sequential form

A norm-bounded sequence `z` in a reflexive real Banach space `X` has a weakly convergent
subsequence (`PLaplace.exists_weakly_convergent_subseq`).

The proof goes through the closed linear span `Y` of the sequence, which is separable. The
closure `K` of the sequence in the weak topology is compact by reflexivity
`NormedSpace.isCompact_closure_of_isBounded` and lies in `Y` by Hahn–Banach separation. Norming
functionals `g n` of a dense sequence of `Y` separate the points of `Y`, so `w ↦ (g n w)ₙ` is a
continuous injection of the compact space `K` into the metrizable space `ℕ → ℝ`, hence an
embedding. Thus `K` is metrizable and compact, hence sequentially compact.
-/

public section

open Filter Topology

namespace PLaplace

/-- Norming functionals of a dense sequence separate the points of its closure from `0`. -/
theorem W6_exists_dual_ne_zero_of_mem_closure {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (d : ℕ → X) (g : ℕ → StrongDual ℝ X)
    (hg : ∀ n, ‖g n‖ ≤ 1 ∧ g n (d n) = ‖d n‖) {w : X} (hw : w ∈ closure (Set.range d))
    (hw0 : w ≠ 0) : ∃ n, g n w ≠ 0 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  obtain ⟨y, ⟨n, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hw (‖w‖ / 3) (by positivity)
  refine ⟨n, fun h => ?_⟩
  have h1 : |g n (w - d n)| ≤ ‖w - d n‖ := by
    have := (g n).le_opNorm (w - d n)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ ‖g n‖ * ‖w - d n‖ := this
      _ ≤ 1 * ‖w - d n‖ := by gcongr; exact (hg n).1
      _ = _ := one_mul _
  have h2 : g n (w - d n) = g n w - ‖d n‖ := by rw [map_sub, (hg n).2]
  have h3 : ‖w‖ - ‖d n‖ ≤ ‖w - d n‖ := norm_sub_norm_le w (d n)
  have h4 : ‖w - d n‖ < ‖w‖ / 3 := by rw [← dist_eq_norm]; exact hy
  rw [h2, h, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at h1
  linarith

/-- A continuous linear functional is continuous for the weak topology. -/
theorem W6_continuous_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : StrongDual ℝ X) :
    Continuous fun w : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm w) :=
  LinearMap.IsWeak.continuous_eval (topDualPairing ℝ X).flip f

/-- A norm-bounded sequence in a reflexive real Banach space has a weakly convergent subsequence. -/
theorem exists_weakly_convergent_subseq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (z : ℕ → X) (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ x : X, ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ ℓ : StrongDual ℝ X, Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ x)) := by
  obtain ⟨M, hM⟩ := hz
  -- the closed linear span `Y` of the sequence and a dense sequence `d` in it
  set Y : Submodule ℝ X := (Submodule.span ℝ (Set.range z)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (Y : Set X) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range z).isSeparable.span (R := ℝ)).closure
  obtain ⟨c, hc, hYc⟩ := hsep
  obtain ⟨d, hd⟩ := (hc.insert 0).exists_eq_range (Set.insert_nonempty 0 c)
  have hYd : (Y : Set X) ⊆ closure (Set.range d) :=
    hYc.trans (hd ▸ closure_mono (Set.subset_insert 0 c))
  choose g hg using fun n => exists_dual_vector'' ℝ (d n)
  -- the weak closure `K` of the sequence is compact
  let S : Set (WeakSpace ℝ X) := Set.range fun j => toWeakSpace ℝ X (z j)
  have hK : IsCompact (closure S) := by
    apply NormedSpace.isCompact_closure_of_isBounded ℝ X S
    · refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro x ⟨j, hj⟩
      rw [← (toWeakSpace ℝ X).injective hj]
      exact hM j
    · intro φ _
      obtain ⟨x, hx⟩ := hX (WeakDual.toStrongDual φ)
      exact ⟨toWeakSpace ℝ X x, DFunLike.ext _ _ fun ℓ => congrArg (fun F => F ℓ) hx⟩
  -- `K` lies in `Y`
  have hKY : ∀ x ∈ closure S, (toWeakSpace ℝ X).symm x ∈ (Y : Set X) := by
    intro x hx
    by_contra hxY
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point Y.convex
        (Submodule.span ℝ (Set.range z)).isClosed_topologicalClosure hxY
    have hclosed : IsClosed {w : WeakSpace ℝ X | f ((toWeakSpace ℝ X).symm w) ≤ u} :=
      isClosed_le (W6_continuous_eval f) continuous_const
    have hSsub : S ⊆ {w : WeakSpace ℝ X | f ((toWeakSpace ℝ X).symm w) ≤ u} := by
      rintro _ ⟨j, rfl⟩
      have hzY : z j ∈ (Y : Set X) :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
      exact (hfu _ hzY).le
    exact absurd (hclosed.closure_subset_iff.mpr hSsub hx) (not_le.mpr hux)
  -- `K` embeds into `ℕ → ℝ`, hence is a compact metrizable space
  let K := closure S
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φ : K → ℕ → ℝ := fun w n => g n ((toWeakSpace ℝ X).symm w)
  have hΦc : Continuous Φ :=
    continuous_pi fun n => (W6_continuous_eval (g n)).comp continuous_subtypeVal
  have hΦi : Function.Injective Φ := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hmem : (toWeakSpace ℝ X).symm a - (toWeakSpace ℝ X).symm b ∈ (Y : Set X) :=
      Y.sub_mem (hKY a a.property) (hKY b b.property)
    have hne0 : (toWeakSpace ℝ X).symm a - (toWeakSpace ℝ X).symm b ≠ 0 :=
      sub_ne_zero.mpr fun h => hne ((toWeakSpace ℝ X).symm.injective h)
    obtain ⟨n, hn⟩ := W6_exists_dual_ne_zero_of_mem_closure d g hg (hYd hmem) hne0
    apply hn
    rw [map_sub, sub_eq_zero]
    exact congrFun hab n
  have hemb : IsEmbedding Φ := (hΦc.isClosedEmbedding hΦi).isEmbedding
  have : FirstCountableTopology K := hemb.firstCountableTopology
  obtain ⟨a, k, hk, hlim⟩ := SeqCompactSpace.tendsto_subseq
    (fun j => (⟨toWeakSpace ℝ X (z j), subset_closure ⟨j, rfl⟩⟩ : K))
  refine ⟨(toWeakSpace ℝ X).symm a, k, hk, fun ℓ => ?_⟩
  exact (W6_continuous_eval ℓ).continuousAt.tendsto.comp
    ((continuous_subtypeVal.tendsto a).comp hlim)

end PLaplace

end
