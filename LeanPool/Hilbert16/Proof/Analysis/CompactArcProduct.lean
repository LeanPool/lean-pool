/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# One injective product around a compact central arc

Source: G11A construction steps 6–7, expanding source §2.4, lines 269–280.
The argument uses Mathlib's compact injective neighborhood and compact tube lemma.
-/

@[expose] public section

open Set
open scoped Topology

namespace Hilbert16

/-- Local injectivity and injectivity on a compact central arc give one common parameter
and transverse product where the map is injective, inside a prescribed open neighborhood.

Proof: map the compact time set into the augmented domain. Extend its injectivity to an
open neighborhood by `Set.InjOn.exists_isOpen_superset`, then intersect with `D`. Swap
the time and transverse coordinates and apply `IsCompact.mem_prod_nhdsSet_of_forall`.
Extract an open parameter neighborhood and a symmetric transverse interval, reducing its
radius below `r₀`. Source: G11A steps 6–7 and the two cited Mathlib lemmas.
-/
theorem compactArcProduct
    {Q F : Type*} [TopologicalSpace Q] [TopologicalSpace F] [T2Space F]
    (q : Q) (f : Q × (ℝ × ℝ) → F) (K : Set ℝ) (hK : IsCompact K)
    (D : Set (Q × (ℝ × ℝ))) (hD : IsOpen D)
    (hKD : ∀ t ∈ K, (q, t, 0) ∈ D)
    (hinj : InjOn f ((fun t ↦ (q, t, (0 : ℝ))) '' K))
    (hc : ∀ t ∈ K, ContinuousAt f (q, t, 0))
    (hloc : ∀ t ∈ K, ∃ W ∈ 𝓝 (q, t, (0 : ℝ)), InjOn f W)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ (V : Set Q) (δ : ℝ), IsOpen V ∧ q ∈ V ∧ 0 < δ ∧ δ < r₀ ∧
      V ×ˢ (K ×ˢ Ioo (-δ) δ) ⊆ D ∧ InjOn f (V ×ˢ (K ×ˢ Ioo (-δ) δ)) := by
  have hC : IsCompact ((fun t ↦ (q, t, (0 : ℝ))) '' K) :=
    hK.image (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨W, hW, hCW, hiW⟩ := hinj.exists_isOpen_superset hC
    (by rintro _ ⟨t, ht, rfl⟩; exact hc t ht)
    (by rintro _ ⟨t, ht, rfl⟩; exact hloc t ht)
  let R : (Q × ℝ) × ℝ → Q × (ℝ × ℝ) := fun z ↦ (z.1.1, z.2, z.1.2)
  have hR : Continuous R :=
    continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)
  have hpre : IsOpen (R ⁻¹' (W ∩ D)) := (hW.inter hD).preimage hR
  have hm : R ⁻¹' (W ∩ D) ∈ 𝓝 (q, (0 : ℝ)) ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← nhds_prod_eq]
    exact hpre.mem_nhds ⟨hCW ⟨t, ht, rfl⟩, hKD t ht⟩
  obtain ⟨P, hP, T, hT, hPT⟩ := Filter.mem_prod_iff.mp hm
  have hKT : K ⊆ T := subset_of_mem_nhdsSet hT
  rw [nhds_prod_eq] at hP
  obtain ⟨V₀, hV₀, L, hL, hVL⟩ := Filter.mem_prod_iff.mp hP
  obtain ⟨V, hVV, hV, hqV⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨ε, hε, hεL⟩ := Metric.mem_nhds_iff.mp hL
  let δ := min ε r₀ / 2
  have hδ : 0 < δ := half_pos (lt_min hε hr₀)
  have hδε : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hr₀)) (min_le_left _ _)
  have hδr : δ < r₀ := lt_of_lt_of_le (half_lt_self (lt_min hε hr₀)) (min_le_right _ _)
  have hsub : V ×ˢ (K ×ˢ Ioo (-δ) δ) ⊆ W ∩ D := by
    rintro ⟨p, t, r⟩ ⟨hp, ht, hr⟩
    apply hPT (a := ((p, r), t))
    refine ⟨hVL ⟨hVV hp, hεL ?_⟩, hKT ht⟩
    rw [Real.ball_eq_Ioo]
    constructor <;> dsimp at * <;> linarith [hr.1, hr.2]
  exact ⟨V, δ, hV, hqV, hδ, hδr, hsub.trans inter_subset_right,
    hiW.mono (hsub.trans inter_subset_left)⟩

end Hilbert16
