/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic
public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow

/-! # Bounded arrival times at a face disjoint from the reference orbit
Source: manuscript §2.4, lines 265–274, compact regular transport.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Bounded arrival times force the face coordinate to tend to its boundary if the
positive face is disjoint from the reference orbit. No regularity of arrival times
or of the selected face coordinates is required.
Source: §2.4, lines 265–274; compact continuous-dependence expansion.
Proof: construct a smooth solution family around the reference on `[0,L]`.
For any positive `η`, compactness of `[0,L] × [η,v]` separates this family,
for nearby initial values, from the face. Uniqueness identifies the supplied
paths with that family up to their arrival times. Thus their coordinates are
eventually below every positive `η`; they are eventually positive by hypothesis. -/
theorem boundedArrivalFaceLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (hX : ContDiff ℝ ∞ X)
    (L v : ℝ) (hL : 0 < L) (γ face : ℝ → E)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X) (Icc 0 L))
    (hface : ContinuousOn face (Icc 0 v))
    (havoid : ∀ t ∈ Icc 0 L, ∀ y ∈ Ioc 0 v, γ t ≠ face y)
    (init : ℝ → E) (hinit : Tendsto init (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)))
    (path : ℝ → ℝ → E) (arrival coord : ℝ → ℝ)
    (hpath : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      arrival x ∈ Icc 0 L ∧ coord x ∈ Ioc 0 v ∧
      IsIntegralCurveOn (path x) (fun _ ↦ X) (Icc 0 (arrival x)) ∧
      path x 0 = init x ∧ path x (arrival x) = face (coord x)) :
    Tendsto coord (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  obtain ⟨ε, W, Φ, hε, hW, hbase, _, hΦ, _, _, _, href, huniq⟩ :=
    smoothNonautonomousFlow (univ : Set (ℝ × ℝ × E)) (fun _ _ z ↦ X z)
      isOpen_univ (hX.comp (contDiff_snd.snd)).contDiffOn 0 L 0 0 γ hL.le
      ⟨le_rfl, hL.le⟩ (fun t ht ↦ (hγ t ht).continuousWithinAt)
      (fun t ht ↦ (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ mem_univ _)
  let J : Set ℝ := Ioo (0 - ε) (L + ε)
  let base : ℝ × ℝ × E := (0, 0, γ 0)
  have hIJ : Icc (0 : ℝ) L ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdata : Tendsto (fun x ↦ ((0 : ℝ), (0 : ℝ), init x)) (𝓝[>] (0 : ℝ))
      (𝓝 base) := tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hinit)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hpath] with x hx
    exact ha.trans hx.2.1.1
  · intro η hη
    let S : Set ((ℝ × ℝ × E) × ℝ) :=
      {z | z.1 ∈ W ∧ Φ z.1 z.2 ∉ face '' Icc η v}
    have hclosed : IsClosed (face '' Icc η v) :=
      (isCompact_Icc.image_of_continuousOn
        (hface.mono (Icc_subset_Icc hη.le le_rfl))).isClosed
    have hS : S ∈ 𝓝 base ×ˢ nhdsSet (Icc (0 : ℝ) L) := by
      apply isCompact_Icc.mem_prod_nhdsSet_of_forall
      intro t ht
      rw [← nhds_prod_eq]
      have hflow : ContinuousAt (fun q : (ℝ × ℝ × E) × ℝ ↦ Φ q.1 q.2)
          (base, t) :=
        hΦ.continuousOn.continuousAt ((hW.prod isOpen_Ioo).mem_nhds
          ⟨hbase, hIJ ht⟩)
      have hnot : Φ base t ∉ face '' Icc η v := by
        rw [href t ht]
        rintro ⟨y, hy, heq⟩
        exact havoid t ht y ⟨hη.trans_le hy.1, hy.2⟩ heq.symm
      exact Filter.inter_mem
        (continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hbase))
        (hflow.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot))
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hS
    filter_upwards [hpath, hdata hU] with x hx hxU
    by_contra hlt
    have hd := hUV (show (((0 : ℝ), (0 : ℝ), init x), arrival x) ∈ U ×ˢ V
      from ⟨hxU, mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hV _ hx.1)⟩)
    have heq := huniq (0, 0, init x) hd.1 (Icc 0 (arrival x)) ordConnected_Icc
      ⟨le_rfl, hx.1.1⟩ (path x) (fun t ht ↦ (hx.2.2.1 t ht).continuousWithinAt)
      (fun t ht ↦ (hx.2.2.1 t (interior_subset ht)).hasDerivAt
        (by rw [interior_Icc] at ht; exact Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ mem_univ _) hx.2.2.2.1 (arrival x)
      ⟨⟨hx.1.1, le_rfl⟩, hIJ hx.1⟩
    exact hd.2 ⟨coord x, ⟨le_of_not_gt hlt, hx.2.1.2⟩,
      hx.2.2.2.2.symm.trans heq⟩

end Hilbert16
