/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.Polish
public import LeanPool.TopologyByExample.Spaces.UnitInterval
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore

/-!
# Disjoint union of finite-dimensional cubes and its one-point compactification

This file defines two Polish spaces populating the countable-dimensional non-finite-dimensional
sector (`CountableDimensionalSpace`, containing closed copies of `[0, 1]^n` for every `n`):

* `TopologyByExample.DisjointCubes`: the countable topological disjoint union
  `Σ n : ℕ, (Fin (n + 1) → unitInterval)` of positive-dimensional unit cubes `[0, 1]^{n+1}`.
  It is locally compact, σ-compact, locally path-connected, non-compact, disconnected, has no
  isolated points, is neither homogeneous nor rigid, has no countable dispersion set (hence does
  not embed in `ℝ`), and is countable-dimensional.
* `TopologyByExample.CompactCubes`: the one-point compactification `OnePoint DisjointCubes`.
  It is a compact Polish space that is disconnected, not locally connected, has no isolated
  points, is neither homogeneous nor rigid, has no countable dispersion set, and is
  countable-dimensional.

Both spaces admit closed embeddings of every finite-dimensional cube `Fin (n + 1) → unitInterval`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval

namespace TopologyByExample

/-- The countable disjoint union of positive-dimensional unit cubes `[0, 1]^{n+1}`. -/
abbrev DisjointCubes : Type := Σ n : ℕ, (Fin (n + 1) → unitInterval)

/-- The one-point compactification of `DisjointCubes`. -/
abbrev CompactCubes : Type := OnePoint DisjointCubes

namespace DisjointCubesConstruction

/-- Inclusion of the `n`-th cube `[0, 1]^{n+1}` into `DisjointCubes`. -/
def cubeMk (n : ℕ) (x : Fin (n + 1) → I) : DisjointCubes := ⟨n, x⟩

/-- Inclusion of the `n`-th cube `[0, 1]^{n+1}` into `CompactCubes`. -/
def compactCubeMk (n : ℕ) (x : Fin (n + 1) → I) : CompactCubes := OnePoint.some ⟨n, x⟩

/-- `cubeMk n` is a closed embedding. -/
private theorem isClosedEmbedding_cubeMk (n : ℕ) : Topology.IsClosedEmbedding (cubeMk n) :=
  @IsClosedEmbedding.sigmaMk ℕ (fun k : ℕ ↦ Fin (k + 1) → I) _ n

/-- `range (cubeMk n)` is open in `DisjointCubes`. -/
private theorem isOpen_range_cubeMk (n : ℕ) : IsOpen (range (cubeMk n)) := by
  refine isOpen_sigma_iff.2 fun k ↦ ?_
  by_cases hk : k = n
  · subst hk
    convert isOpen_univ
    ext x
    simp [cubeMk]
  · convert isOpen_empty
    ext x
    simp only [mem_preimage, mem_range, mem_empty_iff_false, iff_false, cubeMk]
    rintro ⟨y, hy⟩
    exact hk (congrArg Sigma.fst hy).symm

/-- `range (cubeMk n)` is clopen in `DisjointCubes`. -/
private theorem isClopen_range_cubeMk (n : ℕ) : IsClopen (range (cubeMk n)) :=
  ⟨(isClosedEmbedding_cubeMk n).isClosed_range, isOpen_range_cubeMk n⟩

/-- `DisjointCubes` is locally compact. -/
private theorem locallyCompact_disjointCubes : LocallyCompactSpace DisjointCubes := by
  have _ : WeaklyLocallyCompactSpace DisjointCubes := by
    refine ⟨fun ⟨n, x⟩ ↦ ?_⟩
    refine ⟨range (cubeMk n), ?_, (isOpen_range_cubeMk n).mem_nhds ⟨x, rfl⟩⟩
    rw [← image_univ]
    exact isCompact_univ.image (isClosedEmbedding_cubeMk n).continuous
  exact inferInstance

/-! ### Helper lemmas for `[0, 1]^2` avoiding countable sets -/

/-- A piecewise-linear V-path in `[0, 1]^2` from `p` to `q` via `((p 0 + q 0)/2, s)` (when
`p 0 ≠ q 0`). -/
private def vPathX (p q : Fin 2 → I) (s : I) : Path p q where
  toFun t := fun i ↦
    if ht : (t : ℝ) ≤ 1 / 2 then
      if i = 0 then
        ⟨(1 - 2 * (t : ℝ)) * (p 0 : ℝ) + (2 * (t : ℝ)) * (((p 0 : ℝ) + (q 0 : ℝ)) / 2),
          by nlinarith [t.property.1, ht, (p 0).property.1, (q 0).property.1],
          by nlinarith [t.property.1, ht, (p 0).property.2, (q 0).property.2]⟩
      else
        ⟨(1 - 2 * (t : ℝ)) * (p 1 : ℝ) + (2 * (t : ℝ)) * (s : ℝ),
          by nlinarith [t.property.1, ht, (p 1).property.1, s.property.1],
          by nlinarith [t.property.1, ht, (p 1).property.2, s.property.2]⟩
    else
      if i = 0 then
        ⟨(2 - 2 * (t : ℝ)) * (((p 0 : ℝ) + (q 0 : ℝ)) / 2) + (2 * (t : ℝ) - 1) * (q 0 : ℝ),
          by nlinarith [t.property.2, ht, (p 0).property.1, (q 0).property.1],
          by nlinarith [t.property.2, ht, (p 0).property.2, (q 0).property.2]⟩
      else
        ⟨(2 - 2 * (t : ℝ)) * (s : ℝ) + (2 * (t : ℝ) - 1) * (q 1 : ℝ),
          by nlinarith [t.property.2, ht, (q 1).property.1, s.property.1],
          by nlinarith [t.property.2, ht, (q 1).property.2, s.property.2]⟩
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro i
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    have hcont : Continuous (fun t : I ↦
        if (t : ℝ) ≤ 1 / 2 then
          if i = 0 then
            (1 - 2 * (t : ℝ)) * (p 0 : ℝ) + (2 * (t : ℝ)) * (((p 0 : ℝ) + (q 0 : ℝ)) / 2)
          else
            (1 - 2 * (t : ℝ)) * (p 1 : ℝ) + (2 * (t : ℝ)) * (s : ℝ)
        else
          if i = 0 then
            (2 - 2 * (t : ℝ)) * (((p 0 : ℝ) + (q 0 : ℝ)) / 2) + (2 * (t : ℝ) - 1) * (q 0 : ℝ)
          else
            (2 - 2 * (t : ℝ)) * (s : ℝ) + (2 * (t : ℝ) - 1) * (q 1 : ℝ)) := by
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
      · by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
      · intro t ht
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; rw [ht]; ring
        · simp only [hi, ↓reduceIte]; rw [ht]; ring
    refine hcont.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [ite_eq_left ht, dite_eq_left ht]
      by_cases hi : i = 0 <;> simp [hi]
    · rw [ite_eq_right ht, dite_eq_right ht]
      by_cases hi : i = 0 <;> simp [hi]
  source' := by
    ext i
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    fin_cases i
    · change ((if ht : ((0 : I) : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = (p 0 : ℝ)
      rw [dite_eq_left hle]
      simp
    · change ((if ht : ((0 : I) : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = (p 1 : ℝ)
      rw [dite_eq_left hle]
      simp
  target' := by
    ext i
    have hnle : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    fin_cases i
    · change ((if ht : ((1 : I) : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = (q 0 : ℝ)
      rw [dite_eq_right hnle]
      simp
      ring
    · change ((if ht : ((1 : I) : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = (q 1 : ℝ)
      rw [dite_eq_right hnle]
      simp
      ring

/-- Two `vPathX` curves for distinct heights `s₁ ≠ s₂` meet only at their endpoints `p` and `q`
when `p 0 ≠ q 0`. -/
private theorem vPathX_inter_eq {p q : Fin 2 → I} (hpq : p 0 ≠ q 0) {s₁ s₂ : I} (hs : s₁ ≠ s₂)
    {t₁ t₂ : I} (heq : vPathX p q s₁ t₁ = vPathX p q s₂ t₂) :
    vPathX p q s₁ t₁ = p ∨ vPathX p q s₁ t₁ = q := by
  have h0 : ((vPathX p q s₁ t₁ 0 : I) : ℝ) = ((vPathX p q s₂ t₂ 0 : I) : ℝ) :=
    congrArg (fun f : Fin 2 → I ↦ (f 0 : ℝ)) heq
  have h1 : ((vPathX p q s₁ t₁ 1 : I) : ℝ) = ((vPathX p q s₂ t₂ 1 : I) : ℝ) :=
    congrArg (fun f : Fin 2 → I ↦ (f 1 : ℝ)) heq
  have h0_eval : ∀ (s t : I), ((vPathX p q s t 0 : I) : ℝ) =
      (p 0 : ℝ) + (t : ℝ) * ((q 0 : ℝ) - (p 0 : ℝ)) := fun s t ↦ by
    change ((if _ : (t : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = _
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dite_eq_left ht]; simp only [↓reduceIte]; ring
    · rw [dite_eq_right ht]; simp only [↓reduceIte]; ring
  rw [h0_eval, h0_eval] at h0
  have hpqR : (q 0 : ℝ) - (p 0 : ℝ) ≠ 0 := fun h ↦ hpq (Subtype.ext (by linarith))
  have ht : (t₁ : ℝ) = (t₂ : ℝ) := by
    have : ((t₁ : ℝ) - (t₂ : ℝ)) * ((q 0 : ℝ) - (p 0 : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact (hpqR h).elim
  have hsR : (s₁ : ℝ) ≠ (s₂ : ℝ) := fun h ↦ hs (Subtype.ext h)
  by_cases hle : (t₁ : ℝ) ≤ 1 / 2
  · have hle2 : (t₂ : ℝ) ≤ 1 / 2 := ht ▸ hle
    have hv1 : ((vPathX p q s₁ t₁ 1 : I) : ℝ) =
        (1 - 2 * (t₁ : ℝ)) * (p 1 : ℝ) + 2 * (t₁ : ℝ) * (s₁ : ℝ) := by
      change ((if _ : (t₁ : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = _
      rw [dite_eq_left hle]
      simp
    have hv2 : ((vPathX p q s₂ t₂ 1 : I) : ℝ) =
        (1 - 2 * (t₂ : ℝ)) * (p 1 : ℝ) + 2 * (t₂ : ℝ) * (s₂ : ℝ) := by
      change ((if _ : (t₂ : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = _
      rw [dite_eq_left hle2]
      simp
    rw [hv1, hv2, ← ht] at h1
    have ht0 : (t₁ : ℝ) = 0 := by
      have : 2 * (t₁ : ℝ) * ((s₁ : ℝ) - (s₂ : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact (hsR (by linarith)).elim
    left
    have : t₁ = 0 := Subtype.ext ht0
    rw [this, (vPathX p q s₁).source]
  · have hle2 : ¬(t₂ : ℝ) ≤ 1 / 2 := ht ▸ hle
    have hv1 : ((vPathX p q s₁ t₁ 1 : I) : ℝ) =
        (2 - 2 * (t₁ : ℝ)) * (s₁ : ℝ) + (2 * (t₁ : ℝ) - 1) * (q 1 : ℝ) := by
      change ((if _ : (t₁ : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = _
      rw [dite_eq_right hle]
      simp
    have hv2 : ((vPathX p q s₂ t₂ 1 : I) : ℝ) =
        (2 - 2 * (t₂ : ℝ)) * (s₂ : ℝ) + (2 * (t₂ : ℝ) - 1) * (q 1 : ℝ) := by
      change ((if _ : (t₂ : ℝ) ≤ 1 / 2 then _ else _ : I) : ℝ) = _
      rw [dite_eq_right hle2]
      simp
    rw [hv1, hv2, ← ht] at h1
    have ht1 : (t₁ : ℝ) = 1 := by
      have : (2 - 2 * (t₁ : ℝ)) * ((s₁ : ℝ) - (s₂ : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact (hsR (by linarith)).elim
    right
    have : t₁ = 1 := Subtype.ext ht1
    rw [this, (vPathX p q s₁).target]

/-- For any two distinct points `p ≠ q` in `[0, 1]^2` and any countable set `D` avoiding `p` and
`q`, there is a path from `p` to `q` in `[0, 1]^2` disjoint from `D`. -/
private theorem exists_path_disjoint_countable_square {p q : Fin 2 → I} (hpq : p ≠ q)
    {D : Set (Fin 2 → I)} (hDc : D.Countable) (hpD : p ∉ D) (hqD : q ∉ D) :
    ∃ γ : Path p q, Disjoint (range γ) D := by
  have hcase : ∀ (p q : Fin 2 → I), p 0 ≠ q 0 → ∀ (D : Set (Fin 2 → I)),
      D.Countable → p ∉ D → q ∉ D → ∃ γ : Path p q, Disjoint (range γ) D := by
    intro p q h0 D hDc hpD hqD
    let bad : Set I := {s : I | ∃ d ∈ D, d ∈ range (vPathX p q s)}
    have hbad_count : bad.Countable := by
      have hsub : bad ⊆ ⋃ d ∈ D, {s : I | d ∈ range (vPathX p q s)} := by
        rintro s ⟨d, hdD, hd⟩
        exact mem_biUnion hdD hd
      refine (hDc.biUnion fun d hdD ↦ ?_).mono hsub
      refine Set.Subsingleton.countable fun s₁ hs₁ s₂ hs₂ ↦ ?_
      by_contra hne
      obtain ⟨t₁, ht₁⟩ := hs₁
      obtain ⟨t₂, ht₂⟩ := hs₂
      have heq : vPathX p q s₁ t₁ = vPathX p q s₂ t₂ := ht₁.trans ht₂.symm
      rcases vPathX_inter_eq h0 hne heq with hp | hq
      · exact hpD (by rw [← hp, ht₁]; exact hdD)
      · exact hqD (by rw [← hq, ht₁]; exact hdD)
    have hIunc : ¬(univ : Set I).Countable := fun hc ↦
      UnitInterval.not_countable_Ioo (zero_lt_one' I) (hc.mono (subset_univ _))
    have hne : (badᶜ : Set I).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      exact hIunc (hempty ▸ hbad_count)
    obtain ⟨s, hs⟩ := hne
    refine ⟨vPathX p q s, Set.disjoint_left.2 fun x hx hxD ↦ hs ⟨x, hxD, hx⟩⟩
  by_cases h0 : p 0 ≠ q 0
  · exact hcase p q h0 D hDc hpD hqD
  · push Not at h0
    have h1 : p 1 ≠ q 1 := fun h1 ↦ hpq (funext fun i ↦ by fin_cases i <;> assumption)
    let swap : (Fin 2 → I) ≃ₜ (Fin 2 → I) :=
      { toFun := fun f i ↦ f (Equiv.swap (0 : Fin 2) 1 i)
        invFun := fun f i ↦ f (Equiv.swap (0 : Fin 2) 1 i)
        left_inv := fun f ↦ funext fun i ↦ by simp
        right_inv := fun f ↦ funext fun i ↦ by simp
        continuous_toFun := continuous_pi fun i ↦ continuous_apply _
        continuous_invFun := continuous_pi fun i ↦ continuous_apply _ }
    have hswap0 : swap p 0 ≠ swap q 0 := by simpa [swap] using h1
    have hD'c : (swap '' D).Countable := hDc.image swap
    have hpD' : swap p ∉ swap '' D := fun ⟨x, hxD, hxp⟩ ↦ hpD (swap.injective hxp ▸ hxD)
    have hqD' : swap q ∉ swap '' D := fun ⟨x, hxD, hxq⟩ ↦ hqD (swap.injective hxq ▸ hxD)
    obtain ⟨γ, hγ⟩ := hcase (swap p) (swap q) hswap0 (swap '' D) hD'c hpD' hqD'
    refine ⟨(γ.map swap.symm.continuous).cast (swap.symm_apply_apply p).symm
      (swap.symm_apply_apply q).symm, Set.disjoint_left.2 ?_⟩
    rintro x ⟨t, rfl⟩ hxD
    have hmem : γ t ∈ swap '' D := by
      refine ⟨_, hxD, ?_⟩
      exact swap.apply_symm_apply _
    exact Set.disjoint_left.1 hγ ⟨t, rfl⟩ hmem

/-- Deleting any countable set from `[0, 1]^2` leaves a connected set. -/
private theorem isPreconnected_compl_countable_square {D : Set (Fin 2 → I)} (hDc : D.Countable) :
    IsPreconnected Dᶜ := by
  intro U V hUo hVo hcov ⟨p, hpD, hpU⟩ ⟨q, hqD, hqV⟩
  by_cases hpq : p = q
  · exact ⟨p, hpD, hpU, hpq ▸ hqV⟩
  · obtain ⟨γ, hγ⟩ := exists_path_disjoint_countable_square hpq hDc hpD hqD
    have hsub : range γ ⊆ Dᶜ := Set.disjoint_left.1 hγ
    have hconn : IsPreconnected (range γ) := by
      rw [← image_univ]
      exact isPreconnected_univ.image γ γ.continuous.continuousOn
    obtain ⟨z, hzγ, hzU, hzV⟩ := hconn U V hUo hVo (hsub.trans hcov)
      ⟨p, ⟨0, γ.source⟩, hpU⟩ ⟨q, ⟨1, γ.target⟩, hqV⟩
    exact ⟨z, hsub hzγ, hzU, hzV⟩

/-! ### Helper lemmas for countable-dimensionality -/

/-- Any subset of `[0, 1]` whose real image lies in a set with dense complement in `ℝ` is
zero-dimensional. -/
private theorem zeroDimensional_subspace_unitInterval {S : Set I} {R : Set ℝ}
    (hD : Dense Rᶜ) (hSR : ∀ x ∈ S, (x : ℝ) ∈ R) : ZeroDimensionalSpace S := by
  let f : S → ℝ := fun x ↦ (x.val : ℝ)
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hsub : Rᶜ ⊆ (range f)ᶜ := fun r hr ⟨x, hx⟩ ↦ hr (hx ▸ hSR x.val x.property)
  have hd : Dense (range f)ᶜ := hD.mono hsub
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hxU hUo ↦ ?_
  obtain ⟨W, hWo, hWpre⟩ := hf.isInducing.isOpen_iff.1 hUo
  have hfxW : f x ∈ W := by
    have : x ∈ f ⁻¹' W := hWpre.symm ▸ hxU
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (f x) hfxW
  obtain ⟨a, haIoo, haR⟩ := hd.inter_open_nonempty (Ioo (f x - ε) (f x)) isOpen_Ioo
    ⟨f x - ε / 2, by linarith, by linarith⟩
  obtain ⟨b, hbIoo, hbR⟩ := hd.inter_open_nonempty (Ioo (f x) (f x + ε)) isOpen_Ioo
    ⟨f x + ε / 2, by linarith, by linarith⟩
  let V : Set S := f ⁻¹' Ioo a b
  have hVo : IsOpen V := isOpen_Ioo.preimage hf.continuous
  have hVeq : V = f ⁻¹' Icc a b := by
    ext y
    simp only [V, mem_preimage, mem_Ioo, mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne h1 fun heq ↦ haR ⟨y, heq.symm⟩
    · exact lt_of_le_of_ne h2 fun heq ↦ hbR ⟨y, heq⟩
  have hVc : IsClosed V := by
    rw [hVeq]
    exact isClosed_Icc.preimage hf.continuous
  refine ⟨V, ⟨hVc, hVo⟩, ⟨haIoo.2, hbIoo.1⟩, fun y hy ↦ ?_⟩
  rw [← hWpre]
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [haIoo.1, hy.1], by linarith [hbIoo.2, hy.2]⟩

/-- A finite product of zero-dimensional spaces is zero-dimensional. -/
private theorem zeroDimensional_pi_fin {k : ℕ} {Y : Fin k → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, ZeroDimensionalSpace (Y i)] :
    ZeroDimensionalSpace (∀ i : Fin k, Y i) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hxU hUo ↦ ?_
  have hmem : U ∈ 𝓝 x := hUo.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨s, t, htnhds, htsub⟩ := hmem
  have hpick : ∀ i : Fin k, ∃ V : Set (Y i), IsClopen V ∧ x i ∈ V ∧ V ⊆ t i := fun i ↦ by
    obtain ⟨W, hWt, hWo, hxiW⟩ := mem_nhds_iff.1 (htnhds i)
    have hbasis := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := Y i)).1 inferInstance
    obtain ⟨V, hVcl, hxiV, hVW⟩ := hbasis.mem_nhds_iff.1 (hWo.mem_nhds hxiW)
    exact ⟨V, hVcl, hxiV, hVW.trans hWt⟩
  choose V hVcl hxV hVt using hpick
  refine ⟨univ.pi V, ⟨isClosed_set_pi fun i _ ↦ (hVcl i).isClosed,
    isOpen_set_pi finite_univ fun i _ ↦ (hVcl i).isOpen⟩, fun i _ ↦ hxV i, ?_⟩
  exact (fun y hy ↦ htsub (fun i _ ↦ hVt i (hy i trivial)))

/-- Every finite cube `Fin k → unitInterval` is a finite union (indexed by `Fin k → Bool`) of
zero-dimensional subspaces. -/
private def cubePiece (k : ℕ) (b : Fin k → Bool) : Set (Fin k → I) :=
  {x | ∀ i, if b i then (x i : ℝ) ∈ range ((↑) : ℚ → ℝ) else (x i : ℝ) ∉ range ((↑) : ℚ → ℝ)}

private theorem cubePiece_zeroDimensional (k : ℕ) (b : Fin k → Bool) :
    ZeroDimensionalSpace (cubePiece k b) := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQ_dense_compl : Dense Qᶜ := dense_irrational
  have hQc_dense_compl : Dense (Qᶜ)ᶜ := by
    rw [compl_compl]
    exact Rat.denseRange_cast
  let S : Fin k → Set I := fun i ↦
    if b i then {t : I | (t : ℝ) ∈ Q} else {t : I | (t : ℝ) ∉ Q}
  have hSzd : ∀ i, ZeroDimensionalSpace (S i) := fun i ↦ by
    cases hbi : b i
    · have hEq : S i = {t : I | (t : ℝ) ∉ Q} := by simp [S, hbi]
      rw [hEq]
      exact zeroDimensional_subspace_unitInterval hQc_dense_compl fun _ h ↦ h
    · have hEq : S i = {t : I | (t : ℝ) ∈ Q} := by simp [S, hbi]
      rw [hEq]
      exact zeroDimensional_subspace_unitInterval hQ_dense_compl fun _ h ↦ h
  have _ : ∀ i, ZeroDimensionalSpace (S i) := hSzd
  have _ : ZeroDimensionalSpace (∀ i : Fin k, S i) := zeroDimensional_pi_fin
  let e : cubePiece k b ≃ₜ (∀ i : Fin k, S i) :=
    { toFun := fun x i ↦ ⟨x.val i, by
        have hx := x.property i
        cases hbi : b i
        · simp only [S, hbi, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          exact hx
        · simp only [S, hbi, ↓reduceIte] at hx ⊢
          exact hx⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).val, fun i ↦ by
        have hy := (y i).property
        cases hbi : b i
        · simp only [S, hbi, Bool.false_eq_true, ↓reduceIte] at hy ⊢
          exact hy
        · simp only [S, hbi, ↓reduceIte] at hy ⊢
          exact hy⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun y ↦ by ext i; rfl
      continuous_toFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  exact (Homeomorph.zeroDimensionalSpace_iff e).2 inferInstance

private theorem iUnion_cubePiece (k : ℕ) : (⋃ b : Fin k → Bool, cubePiece k b) = univ := by
  classical
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ decide ((x i : ℝ) ∈ range ((↑) : ℚ → ℝ)), fun i ↦ ?_⟩
  by_cases h : (x i : ℝ) ∈ range ((↑) : ℚ → ℝ) <;> simp [h]

/-! ### Helper for compactness and second-countability of `OnePoint DisjointCubes` -/

/-- The `m`-th compact initial segment of `DisjointCubes`: the union of the first `m` cubes. -/
private def initSeg (m : ℕ) : Set DisjointCubes := {x | x.1 < m}

private theorem isCompact_initSeg (m : ℕ) : IsCompact (initSeg m) := by
  have heq : initSeg m = ⋃ k : Fin m, range (cubeMk k.val) := by
    ext ⟨n, x⟩
    simp only [initSeg, mem_ofPred_eq, mem_iUnion, mem_range, cubeMk]
    constructor
    · intro hn
      exact ⟨⟨n, hn⟩, x, rfl⟩
    · rintro ⟨⟨k, hk⟩, y, h⟩
      cases h
      exact hk
  rw [heq]
  exact isCompact_iUnion fun k ↦ by
    rw [← image_univ]
    exact isCompact_univ.image (isClosedEmbedding_cubeMk k.val).continuous

/-- Every compact subset of `DisjointCubes` lies inside some `initSeg m`. -/
private theorem isCompact_subset_initSeg {K : Set DisjointCubes} (hK : IsCompact K) :
    ∃ m : ℕ, K ⊆ initSeg m := by
  have hcov : K ⊆ ⋃ n : ℕ, range (cubeMk n) := fun ⟨n, x⟩ _ ↦ mem_iUnion.2 ⟨n, x, rfl⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n ↦ range (cubeMk n)) isOpen_range_cubeMk hcov
  refine ⟨F.sup id + 1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnF, y, hy⟩ := mem_iUnion₂.1 (hF hx)
  have hxn : x.1 = n := congrArg Sigma.fst hy.symm
  have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
  exact Nat.lt_succ_of_le (hxn ▸ hle)

/-- Lifting an autohomeomorphism of `DisjointCubes` to `CompactCubes` fixing `∞`. -/
private def onePointCongr (e : DisjointCubes ≃ₜ DisjointCubes) : CompactCubes ≃ₜ CompactCubes := by
  have _ : LocallyCompactSpace DisjointCubes := locallyCompact_disjointCubes
  have hcont : ∀ (g : DisjointCubes ≃ₜ DisjointCubes),
      Continuous (OnePoint.map g : CompactCubes → CompactCubes) := fun g ↦ by
    rw [continuous_def]
    intro U hUo
    rw [OnePoint.isOpen_def] at hUo ⊢
    have hpre : ((↑) : DisjointCubes → CompactCubes) ⁻¹' (OnePoint.map g ⁻¹' U) =
        g ⁻¹' (((↑) : DisjointCubes → CompactCubes) ⁻¹' U) := by
      ext x; rfl
    refine ⟨?_, ?_⟩
    · intro hinf
      rw [hpre]
      have hcmp : IsCompact (((↑) : DisjointCubes → CompactCubes) ⁻¹' U)ᶜ := hUo.1 hinf
      have hpre_c : (g ⁻¹' (((↑) : DisjointCubes → CompactCubes) ⁻¹' U))ᶜ =
          g.symm '' (((↑) : DisjointCubes → CompactCubes) ⁻¹' U)ᶜ := by
        ext x
        simp only [mem_compl_iff, mem_preimage, mem_image]
        constructor
        · intro hx
          exact ⟨g x, hx, g.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
      rw [hpre_c]
      exact hcmp.image g.symm.continuous
    · rw [hpre]
      exact hUo.2.preimage g.continuous
  refine
    { toFun := OnePoint.map e
      invFun := OnePoint.map e.symm
      left_inv := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe y => simp
      right_inv := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe y => simp
      continuous_toFun := hcont e
      continuous_invFun := hcont e.symm }

end DisjointCubesConstruction

open DisjointCubesConstruction

/-! ### Properties of `CompactCubes` -/

namespace CompactCubes

/-- `CompactCubes` is compact. -/
theorem compactSpace : CompactSpace CompactCubes := inferInstance

/-- `CompactCubes` is Hausdorff. -/
theorem t2Space : T2Space CompactCubes := by
  have _ : LocallyCompactSpace DisjointCubes := locallyCompact_disjointCubes
  exact inferInstance

/-- `CompactCubes` is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace CompactCubes := by
  have _ : T2Space CompactCubes := t2Space
  exact inferInstance

/-- `CompactCubes` is σ-compact. -/
theorem sigmaCompactSpace : SigmaCompactSpace CompactCubes := inferInstance

/-- Closed embedding of `[0, 1]^{n+1}` as the `n`-th summand of `CompactCubes`. -/
theorem isClosedEmbedding_cube (n : ℕ) : Topology.IsClosedEmbedding (compactCubeMk n) := by
  have _ : T2Space CompactCubes := t2Space
  have hcont : Continuous (compactCubeMk n) :=
    OnePoint.continuous_coe.comp (isClosedEmbedding_cubeMk n).continuous
  have hinj : Injective (compactCubeMk n) := fun x y h ↦
    (isClosedEmbedding_cubeMk n).injective (OnePoint.coe_injective h)
  exact hcont.isClosedEmbedding hinj

/-- `range (compactCubeMk n)` is clopen in `CompactCubes`. -/
private theorem isClopen_range_compactCubeMk (n : ℕ) : IsClopen (range (compactCubeMk n)) := by
  refine ⟨(isClosedEmbedding_cube n).isClosed_range, ?_⟩
  have heq : range (compactCubeMk n) = OnePoint.some '' range (cubeMk n) := by
    ext y
    simp [compactCubeMk, cubeMk]
  rw [heq]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_range_cubeMk n)

/-- `CompactCubes` is second-countable. -/
theorem secondCountableTopology : SecondCountableTopology CompactCubes := by
  have _ : T2Space CompactCubes := t2Space
  obtain ⟨B, hBc, -, hBbasis⟩ := exists_countable_basis DisjointCubes
  let B₁ : Set (Set CompactCubes) := (fun U ↦ OnePoint.some '' U) '' B
  let B₂ : Set (Set CompactCubes) := range fun m : ℕ ↦ (OnePoint.some '' initSeg m)ᶜ
  refine ⟨⟨B₁ ∪ B₂, (hBc.image _).union (countable_range _), ?_⟩⟩
  refine IsTopologicalBasis.eq_generateFrom
    (isTopologicalBasis_of_isOpen_of_nhds (fun V hV ↦ ?_) fun x U hxU hUo ↦ ?_)
  · rcases hV with ⟨W, hWB, rfl⟩ | ⟨m, rfl⟩
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hBbasis.isOpen hWB)
    · exact ((isCompact_initSeg m).image OnePoint.continuous_coe).isClosed.isOpen_compl
  · induction x using OnePoint.rec with
    | infty =>
      have hKcmp : IsCompact (((↑) : DisjointCubes → CompactCubes) ⁻¹' U)ᶜ :=
        (OnePoint.isOpen_def.1 hUo).1 hxU
      obtain ⟨m, hm⟩ := isCompact_subset_initSeg hKcmp
      refine ⟨(OnePoint.some '' initSeg m)ᶜ, Or.inr ⟨m, rfl⟩, ?_, ?_⟩
      · rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      · intro w hw
        induction w using OnePoint.rec with
        | infty => exact hxU
        | coe z =>
          by_contra hzU
          exact hw ⟨z, hm hzU, rfl⟩
    | coe y =>
      have hpre : IsOpen (OnePoint.some ⁻¹' U : Set DisjointCubes) :=
        hUo.preimage OnePoint.continuous_coe
      obtain ⟨W, hWB, hyW, hWU⟩ := hBbasis.isOpen_iff.1 hpre y hxU
      refine ⟨OnePoint.some '' W, Or.inl ⟨W, hWB, rfl⟩, ⟨y, hyW, rfl⟩, ?_⟩
      rintro _ ⟨z, hzW, rfl⟩
      exact hWU hzW

/-- `CompactCubes` is separable. -/
theorem separableSpace : SeparableSpace CompactCubes := by
  have _ : SecondCountableTopology CompactCubes := secondCountableTopology
  exact inferInstance

/-- `CompactCubes` is metrizable. -/
theorem metrizableSpace : MetrizableSpace CompactCubes := by
  have _ : T2Space CompactCubes := t2Space
  have _ : SecondCountableTopology CompactCubes := secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable CompactCubes

/-- `CompactCubes` is completely metrizable. -/
theorem isCompletelyMetrizableSpace : IsCompletelyMetrizableSpace CompactCubes := by
  have _ : MetrizableSpace CompactCubes := metrizableSpace
  let _ : MetricSpace CompactCubes := metrizableSpaceMetric CompactCubes
  exact inferInstance

/-- `CompactCubes` is a Polish space. -/
theorem polishSpace : PolishSpace CompactCubes := by
  have _ : SecondCountableTopology CompactCubes := secondCountableTopology
  have _ : IsCompletelyMetrizableSpace CompactCubes := isCompletelyMetrizableSpace
  exact inferInstance

/-- `CompactCubes` is not nowhere locally compact. -/
theorem not_nowhereLocallyCompactSpace : ¬NowhereLocallyCompactSpace CompactCubes := by
  have _ : LocallyCompactSpace CompactCubes := locallyCompactSpace
  exact fun _ ↦
    (PolishSpaces.locallyCompact_nowhereLocallyCompact_isEmpty (X := CompactCubes)).false
      OnePoint.infty

/-- `CompactCubes` is not preconnected (the `n = 0` cube is a proper nonempty clopen set). -/
theorem not_preconnectedSpace : ¬PreconnectedSpace CompactCubes := by
  intro _
  have huniv : range (compactCubeMk 0) = univ :=
    (isClopen_range_compactCubeMk 0).eq_univ ⟨compactCubeMk 0 (fun _ ↦ 0), fun _ ↦ 0, rfl⟩
  have hinf : (OnePoint.infty : CompactCubes) ∈ range (compactCubeMk 0) := huniv ▸ trivial
  obtain ⟨x, hx⟩ := hinf
  exact OnePoint.coe_ne_infty _ hx

/-- `CompactCubes` is not connected. -/
theorem not_connectedSpace : ¬ConnectedSpace CompactCubes := fun _ ↦
  not_preconnectedSpace inferInstance

/-- `CompactCubes` has no isolated points. -/
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint CompactCubes := by
  rintro ⟨x, hxo⟩
  induction x using OnePoint.rec with
  | infty =>
    have hcmp : IsCompact (univ : Set DisjointCubes) := by
      have h := (OnePoint.isOpen_def.1 hxo).1 (mem_singleton _)
      convert h
      ext z
      simp
    obtain ⟨m, hm⟩ := isCompact_subset_initSeg hcmp
    exact lt_irrefl m (hm (mem_univ ⟨m, fun _ ↦ 0⟩))
  | coe z =>
    rcases z with ⟨n, y⟩
    have hopen_cube : IsOpen ({y} : Set (Fin (n + 1) → I)) := by
      have hpre : compactCubeMk n ⁻¹' {compactCubeMk n y} = {y} := by
        ext w
        simp only [mem_preimage, mem_singleton_iff]
        exact (isClosedEmbedding_cube n).injective.eq_iff
      rw [← hpre]
      exact hxo.preimage (isClosedEmbedding_cube n).continuous
    have hpre0 : (fun t : I ↦ Function.update y 0 t) ⁻¹' {y} = {y 0} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        have := congrFun h 0
        simpa using this
      · intro h
        rw [h, Function.update_eq_self]
    have hopen0 : IsOpen ({y 0} : Set I) := by
      rw [← hpre0]
      refine hopen_cube.preimage (continuous_pi fun i ↦ ?_)
      by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hi]; exact continuous_const
    have hcl0 : IsClopen ({y 0} : Set I) := ⟨isClosed_singleton, hopen0⟩
    have huniv : ({y 0} : Set I) = univ := hcl0.eq_univ (singleton_nonempty _)
    have h0 : (0 : I) = y 0 := mem_singleton_iff.1 (huniv ▸ mem_univ (0 : I))
    have h1 : (1 : I) = y 0 := mem_singleton_iff.1 (huniv ▸ mem_univ (1 : I))
    exact zero_ne_one (h0.trans h1.symm)

/-- The connected component of `∞` in `CompactCubes` is `{∞}`. -/
private theorem connectedComponent_infty :
    connectedComponent (OnePoint.infty : CompactCubes) = {OnePoint.infty} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 mem_connectedComponent)
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    exfalso
    rcases z with ⟨n, y⟩
    have hcl := isClopen_range_compactCubeMk n
    have hsub : connectedComponent (compactCubeMk n y) ⊆ range (compactCubeMk n) :=
      hcl.connectedComponent_subset ⟨y, rfl⟩
    have heq : connectedComponent (compactCubeMk n y) = connectedComponent OnePoint.infty :=
      connectedComponent_eq (show compactCubeMk n y ∈ connectedComponent OnePoint.infty from hx)
        |>.symm
    rw [heq] at hsub
    obtain ⟨w, hw⟩ := hsub mem_connectedComponent
    exact OnePoint.coe_ne_infty _ hw

/-- `CompactCubes` is not locally connected (the connected component of `∞` is `{∞}`, which is
not open). -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace CompactCubes := by
  intro _
  have hcomp_open : IsOpen (connectedComponent (OnePoint.infty : CompactCubes)) :=
    isOpen_connectedComponent
  rw [connectedComponent_infty] at hcomp_open
  exact not_hasIsolatedPoint ⟨OnePoint.infty, hcomp_open⟩

/-- `CompactCubes` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace : ¬TotallyDisconnectedSpace CompactCubes := by
  intro _
  have hconn : IsPreconnected (range (compactCubeMk 0)) := by
    rw [← image_univ]
    exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
  have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hconn
  have h01 := (isClosedEmbedding_cube 0).injective (hsub ⟨fun _ ↦ 0, rfl⟩ ⟨fun _ ↦ 1, rfl⟩)
  exact zero_ne_one (congrFun h01 0)

/-- `CompactCubes` is not punctiform. -/
theorem not_punctiformSpace : ¬PunctiformSpace CompactCubes := fun ⟨h⟩ ↦ by
  have hcmp : IsCompact (range (compactCubeMk 0)) := by
    rw [← image_univ]
    exact isCompact_univ.image (isClosedEmbedding_cube 0).continuous
  have hconn : IsPreconnected (range (compactCubeMk 0)) := by
    rw [← image_univ]
    exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
  have hsub := h _ hcmp hconn
  have h01 := (isClosedEmbedding_cube 0).injective (hsub ⟨fun _ ↦ 0, rfl⟩ ⟨fun _ ↦ 1, rfl⟩)
  exact zero_ne_one (congrFun h01 0)

/-- `CompactCubes` has no countable dispersion set (it contains a closed copy of `[0, 1]^2`). -/
theorem not_hasCountableDispersionSet : ¬HasCountableDispersionSet CompactCubes := by
  rintro ⟨D, hDc, hDtd⟩
  have he := isClosedEmbedding_cube 1
  let D2 : Set (Fin 2 → I) := compactCubeMk 1 ⁻¹' D
  have hD2c : D2.Countable := hDc.preimage he.injective
  have hconn2 : IsPreconnected D2ᶜ := isPreconnected_compl_countable_square hD2c
  have hsub : compactCubeMk 1 '' D2ᶜ ⊆ Dᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hss : (compactCubeMk 1 '' D2ᶜ).Subsingleton :=
    hDtd _ hsub (hconn2.image _ he.continuous.continuousOn)
  have hunc : ¬(univ : Set (Fin 2 → I)).Countable := by
    intro hc
    have hI : (univ : Set I).Countable := by
      have hsubI : (univ : Set I) ⊆ (fun x : Fin 2 → I ↦ x 0) '' univ :=
        fun t _ ↦ ⟨fun _ ↦ t, trivial, rfl⟩
      exact (hc.image _).mono hsubI
    exact UnitInterval.not_countable_Ioo (zero_lt_one' I) (hI.mono (subset_univ _))
  have hne1 : D2ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact hunc (h ▸ hD2c)
  obtain ⟨p, hp⟩ := hne1
  have hne2 : (D2ᶜ \ {p}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hcov : (univ : Set (Fin 2 → I)) ⊆ D2 ∪ {p} := fun x _ ↦ by
      by_cases hx : x ∈ D2
      · exact Or.inl hx
      · right
        by_contra hxp
        have : x ∈ D2ᶜ \ {p} := ⟨hx, hxp⟩
        rw [h] at this
        exact this
    exact hunc ((hD2c.union (countable_singleton p)).mono hcov)
  obtain ⟨q, hq, hqp⟩ := hne2
  exact hqp (he.injective (hss ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩))

/-- `CompactCubes` does not embed into `ℝ`. -/
theorem not_embeddableInRealLine : ¬EmbeddableInRealLine CompactCubes := fun _ ↦
  not_hasCountableDispersionSet PolishSpaces.embeddableInRealLine_hasCountableDispersionSet

/-- `CompactCubes` is not homogeneous (the connected component of `∞` is `{∞}`, whereas the
connected component of a point in the `n = 0` cube is nontrivial). -/
theorem not_homogeneousSpace : ¬HomogeneousSpace CompactCubes := by
  rintro ⟨h⟩
  obtain ⟨e, he⟩ := h OnePoint.infty (compactCubeMk 0 (fun _ ↦ 0))
  have hconn0 : IsPreconnected (range (compactCubeMk 0)) := by
    rw [← image_univ]
    exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
  have hpre_conn : IsPreconnected (e.symm '' range (compactCubeMk 0)) :=
    hconn0.image e.symm e.symm.continuous.continuousOn
  have hinf_mem : OnePoint.infty ∈ e.symm '' range (compactCubeMk 0) :=
    ⟨compactCubeMk 0 (fun _ ↦ 0), ⟨fun _ ↦ 0, rfl⟩, by rw [← he, e.symm_apply_apply]⟩
  have hsub : e.symm '' range (compactCubeMk 0) ⊆ connectedComponent OnePoint.infty :=
    hpre_conn.subset_connectedComponent hinf_mem
  rw [connectedComponent_infty] at hsub
  have h1 : e.symm (compactCubeMk 0 (fun _ ↦ 1)) = OnePoint.infty :=
    mem_singleton_iff.1 (hsub ⟨compactCubeMk 0 (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩, rfl⟩)
  have h01 : compactCubeMk 0 (fun _ ↦ 1) = compactCubeMk 0 (fun _ ↦ 0) := by
    have := congrArg e h1
    simpa [he] using this
  exact zero_ne_one (congrFun ((isClosedEmbedding_cube 0).injective h01) 0).symm

/-- `CompactCubes` is not rigid (flipping `[0, 1]` on the `n = 0` summand is a nontrivial
autohomeomorphism). -/
theorem not_rigidSpace : ¬RigidSpace CompactCubes := by
  rintro ⟨hrig⟩
  let flipDisj : DisjointCubes → DisjointCubes
    | ⟨0, x⟩ => ⟨0, fun i ↦ unitInterval.symm (x i)⟩
    | ⟨n + 1, x⟩ => ⟨n + 1, x⟩
  have hflip_inv : ∀ x, flipDisj (flipDisj x) = x := by
    rintro ⟨_ | n, x⟩
    · refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      simp [flipDisj]
    · rfl
  have hflip_cont : Continuous flipDisj := by
    refine continuous_sigma fun n ↦ ?_
    cases n with
    | zero =>
      exact (isClosedEmbedding_cubeMk 0).continuous.comp
        (continuous_pi fun i ↦ continuous_symm.comp (continuous_apply i))
    | succ n =>
      exact (isClosedEmbedding_cubeMk (n + 1)).continuous
  let eDisj : DisjointCubes ≃ₜ DisjointCubes :=
    { toFun := flipDisj
      invFun := flipDisj
      left_inv := hflip_inv
      right_inv := hflip_inv
      continuous_toFun := hflip_cont
      continuous_invFun := hflip_cont }
  let e : CompactCubes ≃ₜ CompactCubes := onePointCongr eDisj
  have hrid := hrig e
  have h0 : e (compactCubeMk 0 (fun _ ↦ 0)) = compactCubeMk 0 (fun _ ↦ 0) :=
    congrArg (fun f : CompactCubes ≃ₜ CompactCubes ↦ f (compactCubeMk 0 (fun _ ↦ 0))) hrid
  have h0' : compactCubeMk 0 (fun _ ↦ 1) = compactCubeMk 0 (fun _ ↦ 0) := by
    simpa [e, onePointCongr, eDisj, flipDisj, compactCubeMk] using h0
  have h1 : (fun _ : Fin 1 ↦ (1 : I)) = (fun _ : Fin 1 ↦ (0 : I)) :=
    (isClosedEmbedding_cube 0).injective h0'
  exact zero_ne_one (congrFun h1 0).symm

/-- `CompactCubes` is countable-dimensional. -/
theorem countableDimensionalSpace : CountableDimensionalSpace CompactCubes := by
  let I_idx := Option (Σ n : ℕ, (Fin (n + 1) → Bool))
  have _ : Countable I_idx := inferInstance
  have _ : Nonempty I_idx := ⟨none⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat I_idx
  let piece : I_idx → Set CompactCubes
    | none => {OnePoint.infty}
    | some ⟨n, b⟩ => compactCubeMk n '' cubePiece (n + 1) b
  have hpiece_zd : ∀ idx : I_idx, ZeroDimensionalSpace (piece idx) := fun idx ↦ by
    cases idx with
    | none =>
      change ZeroDimensionalSpace ({OnePoint.infty} : Set CompactCubes)
      infer_instance
    | some nb =>
      rcases nb with ⟨n, b⟩
      change ZeroDimensionalSpace (compactCubeMk n '' cubePiece (n + 1) b : Set CompactCubes)
      have _ : ZeroDimensionalSpace (cubePiece (n + 1) b) := cubePiece_zeroDimensional (n + 1) b
      have hemb := (isClosedEmbedding_cube n).isEmbedding
      let f : cubePiece (n + 1) b → (compactCubeMk n '' cubePiece (n + 1) b : Set CompactCubes) :=
        fun x ↦ ⟨compactCubeMk n x.val, ⟨x.val, x.property, rfl⟩⟩
      let eHomeo : cubePiece (n + 1) b ≃ₜ
          (compactCubeMk n '' cubePiece (n + 1) b : Set CompactCubes) :=
        { toFun := f
          invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
          left_inv := fun x ↦ Subtype.ext (hemb.injective (f x).property.choose_spec.2)
          right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2
          continuous_toFun := (hemb.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := by
            rw [Topology.IsInducing.subtypeVal.continuous_iff]
            rw [hemb.isInducing.continuous_iff]
            have heq : compactCubeMk n ∘ Subtype.val ∘
                (fun y : (compactCubeMk n '' cubePiece (n + 1) b : Set CompactCubes) ↦
                  (⟨y.property.choose, y.property.choose_spec.1⟩ : cubePiece (n + 1) b)) =
                Subtype.val := by
              ext y
              exact y.property.choose_spec.2
            rw [heq]
            exact continuous_subtype_val }
      exact (Homeomorph.zeroDimensionalSpace_iff eHomeo).1 inferInstance
  refine ⟨fun k ↦ piece (enum k), ?_, fun k ↦ hpiece_zd (enum k)⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨k, hk⟩ := henum none
    exact ⟨k, by rw [hk]; exact mem_singleton _⟩
  | coe z =>
    rcases z with ⟨n, y⟩
    have hy : y ∈ ⋃ b : Fin (n + 1) → Bool, cubePiece (n + 1) b :=
      (iUnion_cubePiece (n + 1)) ▸ trivial
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := henum (some ⟨n, b⟩)
    exact ⟨k, by rw [hk]; exact ⟨y, hb, rfl⟩⟩

end CompactCubes

/-! ### Properties of `DisjointCubes` -/

namespace DisjointCubes

/-- Closed embedding of `[0, 1]^{n+1}` as the `n`-th summand of `DisjointCubes`. -/
theorem isClosedEmbedding_cube (n : ℕ) : Topology.IsClosedEmbedding (cubeMk n) :=
  isClosedEmbedding_cubeMk n

/-- `DisjointCubes` is Hausdorff. -/
theorem t2Space : T2Space DisjointCubes := inferInstance

/-- `DisjointCubes` is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace DisjointCubes := locallyCompact_disjointCubes

/-- `DisjointCubes` is σ-compact. -/
theorem sigmaCompactSpace : SigmaCompactSpace DisjointCubes := inferInstance

/-- `DisjointCubes` is second-countable. -/
theorem secondCountableTopology : SecondCountableTopology DisjointCubes := inferInstance

/-- `DisjointCubes` is separable. -/
theorem separableSpace : SeparableSpace DisjointCubes := inferInstance

/-- `DisjointCubes` is metrizable. -/
theorem metrizableSpace : MetrizableSpace DisjointCubes :=
  metrizableSpace_of_t3_secondCountable DisjointCubes

/-- `DisjointCubes` is completely metrizable (as an open subspace of `CompactCubes`). -/
theorem isCompletelyMetrizableSpace : IsCompletelyMetrizableSpace DisjointCubes := by
  have _ : IsCompletelyMetrizableSpace CompactCubes := CompactCubes.isCompletelyMetrizableSpace
  have hopen : IsOpen (range (OnePoint.some : DisjointCubes → CompactCubes)) :=
    OnePoint.isOpenEmbedding_coe.isOpen_range
  have _ : IsCompletelyMetrizableSpace (range (OnePoint.some : DisjointCubes → CompactCubes)) :=
    hopen.isCompletelyMetrizableSpace
  let e : DisjointCubes ≃ₜ range (OnePoint.some : DisjointCubes → CompactCubes) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  exact (Homeomorph.isCompletelyMetrizableSpace_iff e).2 inferInstance

/-- `DisjointCubes` is a Polish space. -/
theorem polishSpace : PolishSpace DisjointCubes := by
  have _ : IsCompletelyMetrizableSpace DisjointCubes := isCompletelyMetrizableSpace
  exact inferInstance

/-- `DisjointCubes` is locally path-connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace DisjointCubes := by
  have _ : ∀ n : ℕ, LocallyPathConnectedSpace (Fin (n + 1) → I) := fun n ↦ by
    have _ : LocallyPathConnectedSpace I := UnitInterval.locallyPathConnectedSpace
    infer_instance
  infer_instance

/-- `DisjointCubes` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace DisjointCubes := by
  have _ : LocallyPathConnectedSpace DisjointCubes := locallyPathConnectedSpace
  exact inferInstance

/-- `DisjointCubes` is not compact. -/
theorem not_compactSpace : ¬CompactSpace DisjointCubes := by
  intro _
  obtain ⟨m, hm⟩ := isCompact_subset_initSeg (isCompact_univ (X := DisjointCubes))
  exact lt_irrefl m (hm (mem_univ ⟨m, fun _ ↦ 0⟩))

/-- `DisjointCubes` is not nowhere locally compact. -/
theorem not_nowhereLocallyCompactSpace : ¬NowhereLocallyCompactSpace DisjointCubes := by
  have _ : LocallyCompactSpace DisjointCubes := locallyCompactSpace
  exact fun _ ↦
    (PolishSpaces.locallyCompact_nowhereLocallyCompact_isEmpty (X := DisjointCubes)).false
      ⟨0, fun _ ↦ 0⟩

/-- `DisjointCubes` has no isolated points. -/
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint DisjointCubes := by
  rintro ⟨x, hxo⟩
  have hopen : IsOpen ({OnePoint.some x} : Set CompactCubes) := by
    have heq : ({OnePoint.some x} : Set CompactCubes) = OnePoint.some '' {x} := by simp
    rw [heq]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hxo
  exact CompactCubes.not_hasIsolatedPoint ⟨OnePoint.some x, hopen⟩

/-- `DisjointCubes` is not preconnected. -/
theorem not_preconnectedSpace : ¬PreconnectedSpace DisjointCubes := by
  intro _
  have huniv : range (cubeMk 0) = univ :=
    (isClopen_range_cubeMk 0).eq_univ ⟨cubeMk 0 (fun _ ↦ 0), fun _ ↦ 0, rfl⟩
  have hmem : (⟨1, fun _ ↦ 0⟩ : DisjointCubes) ∈ range (cubeMk 0) := huniv ▸ trivial
  obtain ⟨x, hx⟩ := hmem
  exact Nat.zero_ne_one (congrArg Sigma.fst hx)

/-- `DisjointCubes` is not connected. -/
theorem not_connectedSpace : ¬ConnectedSpace DisjointCubes := fun _ ↦
  not_preconnectedSpace inferInstance

/-- `DisjointCubes` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace : ¬TotallyDisconnectedSpace DisjointCubes := by
  intro _
  have hconn : IsPreconnected (range (cubeMk 0)) := by
    rw [← image_univ]
    exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
  have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hconn
  have h01 := (isClosedEmbedding_cube 0).injective (hsub ⟨fun _ ↦ 0, rfl⟩ ⟨fun _ ↦ 1, rfl⟩)
  exact zero_ne_one (congrFun h01 0)

/-- `DisjointCubes` is not punctiform. -/
theorem not_punctiformSpace : ¬PunctiformSpace DisjointCubes := fun ⟨h⟩ ↦ by
  have hcmp : IsCompact (range (cubeMk 0)) := by
    rw [← image_univ]
    exact isCompact_univ.image (isClosedEmbedding_cube 0).continuous
  have hconn : IsPreconnected (range (cubeMk 0)) := by
    rw [← image_univ]
    exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
  have hsub := h _ hcmp hconn
  have h01 := (isClosedEmbedding_cube 0).injective (hsub ⟨fun _ ↦ 0, rfl⟩ ⟨fun _ ↦ 1, rfl⟩)
  exact zero_ne_one (congrFun h01 0)

/-- `DisjointCubes` has no countable dispersion set. -/
theorem not_hasCountableDispersionSet : ¬HasCountableDispersionSet DisjointCubes := by
  rintro ⟨D, hDc, hDtd⟩
  refine CompactCubes.not_hasCountableDispersionSet ⟨insert OnePoint.infty (OnePoint.some '' D),
    (hDc.image _).insert _, ?_⟩
  have heq : (insert OnePoint.infty (OnePoint.some '' D) : Set CompactCubes)ᶜ =
      OnePoint.some '' Dᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [OnePoint.coe_ne_infty]
    | coe y =>
      simp only [mem_compl_iff, mem_insert_iff, mem_image, OnePoint.coe_ne_infty, false_or]
      constructor
      · intro hy
        exact ⟨y, fun hyD ↦ hy ⟨y, hyD, rfl⟩, rfl⟩
      · rintro ⟨z, hzD, hzy⟩ ⟨w, hwD, hwy⟩
        have h1 : z = y := OnePoint.coe_injective hzy
        have h2 : w = y := OnePoint.coe_injective hwy
        exact hzD (h1 ▸ h2 ▸ hwD)
  rw [heq]
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.isTotallyDisconnected_image.2 hDtd

/-- `DisjointCubes` does not embed into `ℝ`. -/
theorem not_embeddableInRealLine : ¬EmbeddableInRealLine DisjointCubes := fun _ ↦
  not_hasCountableDispersionSet PolishSpaces.embeddableInRealLine_hasCountableDispersionSet

/-- `DisjointCubes` is not homogeneous (the `n = 0` component `[0, 1]` has a cut point, whereas
every point in the `n = 1` component `[0, 1]^2` leaves a connected complement). -/
theorem not_homogeneousSpace : ¬HomogeneousSpace DisjointCubes := by
  rintro ⟨h⟩
  let mid : Fin 1 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  let p0 : DisjointCubes := cubeMk 0 mid
  let p1 : DisjointCubes := cubeMk 1 (fun _ ↦ 0)
  obtain ⟨e, he⟩ := h p0 p1
  have hcomp_eq : ∀ (n : ℕ) (x : Fin (n + 1) → I),
      connectedComponent (cubeMk n x) = range (cubeMk n) := fun n x ↦ by
    have hconn : IsPreconnected (range (cubeMk n)) := by
      rw [← image_univ]
      exact isPreconnected_univ.image _ (isClosedEmbedding_cube n).continuous.continuousOn
    exact Subset.antisymm ((isClopen_range_cubeMk n).connectedComponent_subset ⟨x, rfl⟩)
      (hconn.subset_connectedComponent ⟨x, rfl⟩)
  have hconn_p1 : IsPreconnected (range (cubeMk 1) \ {p1}) := by
    have heq : range (cubeMk 1) \ {p1} = cubeMk 1 '' ({(fun _ ↦ 0 : Fin 2 → I)}ᶜ) := by
      ext z
      simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact ⟨y, fun h ↦ hy (by rw [h]), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, rfl⟩, fun h ↦ hy ((isClosedEmbedding_cube 1).injective h)⟩
    rw [heq]
    exact (isPreconnected_compl_countable_square (countable_singleton _)).image _
      (isClosedEmbedding_cube 1).continuous.continuousOn
  have hconn_p0 : IsPreconnected (range (cubeMk 0) \ {p0}) := by
    have himg : e.symm '' (range (cubeMk 1) \ {p1}) = range (cubeMk 0) \ {p0} := by
      have hcomp_img : e.symm '' range (cubeMk 1) = range (cubeMk 0) := by
        refine Subset.antisymm ?_ ?_
        · have hc : IsPreconnected (e.symm '' range (cubeMk 1)) := by
            have h1 : IsPreconnected (range (cubeMk 1)) := by
              rw [← image_univ]
              exact isPreconnected_univ.image _ (isClosedEmbedding_cube 1).continuous.continuousOn
            exact h1.image e.symm e.symm.continuous.continuousOn
          have hp0_in : p0 ∈ e.symm '' range (cubeMk 1) :=
            ⟨p1, ⟨fun _ ↦ 0, rfl⟩, by rw [← he, e.symm_apply_apply]⟩
          rw [← hcomp_eq 0 mid]
          exact hc.subset_connectedComponent hp0_in
        · intro x hx
          have hc : IsPreconnected (e '' range (cubeMk 0)) := by
            have h0 : IsPreconnected (range (cubeMk 0)) := by
              rw [← image_univ]
              exact isPreconnected_univ.image _ (isClosedEmbedding_cube 0).continuous.continuousOn
            exact h0.image e e.continuous.continuousOn
          have hp1_in : p1 ∈ e '' range (cubeMk 0) := ⟨p0, ⟨mid, rfl⟩, he⟩
          have hsub : e '' range (cubeMk 0) ⊆ connectedComponent p1 :=
            hc.subset_connectedComponent hp1_in
          rw [hcomp_eq 1] at hsub
          exact ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      rw [image_sdiff e.symm.injective, hcomp_img, image_singleton, ← he, e.symm_apply_apply]
    rw [← himg]
    exact hconn_p1.image e.symm e.symm.continuous.continuousOn
  let U : Set DisjointCubes := cubeMk 0 '' {x : Fin 1 → I | (x 0 : ℝ) < 1 / 2}
  let V : Set DisjointCubes := cubeMk 0 '' {x : Fin 1 → I | 1 / 2 < (x 0 : ℝ)}
  have hUo : IsOpen U := isOpen_sigma_iff.2 fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      have hcont0 : Continuous (fun x : Fin 1 → I ↦ (x 0 : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply (0 : Fin 1))
      convert (isOpen_Iio (a := (1 / 2 : ℝ))).preimage hcont0
      ext x
      simp [U, cubeMk]
    · convert isOpen_empty
      ext x
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, U, cubeMk]
      rintro ⟨y, -, hy⟩
      exact hk (congrArg Sigma.fst hy).symm
  have hVo : IsOpen V := isOpen_sigma_iff.2 fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      have hcont0 : Continuous (fun x : Fin 1 → I ↦ (x 0 : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply (0 : Fin 1))
      convert (isOpen_Ioi (a := (1 / 2 : ℝ))).preimage hcont0
      ext x
      simp [V, cubeMk]
    · convert isOpen_empty
      ext x
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, V, cubeMk]
      rintro ⟨y, -, hy⟩
      exact hk (congrArg Sigma.fst hy).symm
  have hcov : range (cubeMk 0) \ {p0} ⊆ U ∪ V := by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hne : (x 0 : ℝ) ≠ 1 / 2 := fun h ↦ hx (by
      change cubeMk 0 x = cubeMk 0 mid
      congr 1
      ext i
      fin_cases i
      exact h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨x, hlt, rfl⟩
    · exact Or.inr ⟨x, hgt, rfl⟩
  have hUne : ((range (cubeMk 0) \ {p0}) ∩ U).Nonempty := by
    refine ⟨cubeMk 0 (fun _ ↦ 0), ⟨⟨fun _ ↦ 0, rfl⟩, ?_⟩, ⟨fun _ ↦ 0, by norm_num, rfl⟩⟩
    intro h
    have := congrArg (fun f : Fin 1 → I ↦ (f 0 : ℝ)) ((isClosedEmbedding_cube 0).injective h)
    norm_num [mid] at this
  have hVne : ((range (cubeMk 0) \ {p0}) ∩ V).Nonempty := by
    refine ⟨cubeMk 0 (fun _ ↦ 1), ⟨⟨fun _ ↦ 1, rfl⟩, ?_⟩, ⟨fun _ ↦ 1, by norm_num, rfl⟩⟩
    intro h
    have := congrArg (fun f : Fin 1 → I ↦ (f 0 : ℝ)) ((isClosedEmbedding_cube 0).injective h)
    norm_num [mid] at this
  obtain ⟨z, -, ⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩ := hconn_p0 U V hUo hVo hcov hUne hVne
  have hxy : y = x := (isClosedEmbedding_cube 0).injective hyx
  subst hxy
  have h1 : (y 0 : ℝ) < 1 / 2 := hx
  have h2 : 1 / 2 < (y 0 : ℝ) := hy
  linarith

/-- `DisjointCubes` is not rigid. -/
theorem not_rigidSpace : ¬RigidSpace DisjointCubes := by
  rintro ⟨hrig⟩
  let flipDisj : DisjointCubes → DisjointCubes
    | ⟨0, x⟩ => ⟨0, fun i ↦ unitInterval.symm (x i)⟩
    | ⟨n + 1, x⟩ => ⟨n + 1, x⟩
  have hflip_inv : ∀ x, flipDisj (flipDisj x) = x := by
    rintro ⟨_ | n, x⟩
    · refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      simp [flipDisj]
    · rfl
  have hflip_cont : Continuous flipDisj := by
    refine continuous_sigma fun n ↦ ?_
    cases n with
    | zero =>
      exact (isClosedEmbedding_cube 0).continuous.comp
        (continuous_pi fun i ↦ continuous_symm.comp (continuous_apply i))
    | succ n =>
      exact (isClosedEmbedding_cube (n + 1)).continuous
  let e : DisjointCubes ≃ₜ DisjointCubes :=
    { toFun := flipDisj
      invFun := flipDisj
      left_inv := hflip_inv
      right_inv := hflip_inv
      continuous_toFun := hflip_cont
      continuous_invFun := hflip_cont }
  have h0 : e (cubeMk 0 (fun _ ↦ 0)) = cubeMk 0 (fun _ ↦ 0) :=
    congrArg (fun f : DisjointCubes ≃ₜ DisjointCubes ↦ f (cubeMk 0 (fun _ ↦ 0))) (hrig e)
  have h1 := (isClosedEmbedding_cube 0).injective (by simpa [e, flipDisj, cubeMk] using h0)
  exact zero_ne_one (congrFun h1 0).symm

/-- `DisjointCubes` is countable-dimensional. -/
theorem countableDimensionalSpace : CountableDimensionalSpace DisjointCubes := by
  let I_idx := Σ n : ℕ, (Fin (n + 1) → Bool)
  have _ : Countable I_idx := inferInstance
  have _ : Nonempty I_idx := ⟨⟨0, fun _ ↦ false⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat I_idx
  let piece : I_idx → Set DisjointCubes
    | ⟨n, b⟩ => cubeMk n '' cubePiece (n + 1) b
  have hpiece_zd : ∀ idx : I_idx, ZeroDimensionalSpace (piece idx) := fun idx ↦ by
    rcases idx with ⟨n, b⟩
    change ZeroDimensionalSpace (cubeMk n '' cubePiece (n + 1) b : Set DisjointCubes)
    have _ : ZeroDimensionalSpace (cubePiece (n + 1) b) := cubePiece_zeroDimensional (n + 1) b
    have hemb := (isClosedEmbedding_cube n).isEmbedding
    let f : cubePiece (n + 1) b → (cubeMk n '' cubePiece (n + 1) b : Set DisjointCubes) :=
      fun x ↦ ⟨cubeMk n x.val, ⟨x.val, x.property, rfl⟩⟩
    let eHomeo : cubePiece (n + 1) b ≃ₜ (cubeMk n '' cubePiece (n + 1) b : Set DisjointCubes) :=
      { toFun := f
        invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (hemb.injective (f x).property.choose_spec.2)
        right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2
        continuous_toFun := (hemb.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [Topology.IsInducing.subtypeVal.continuous_iff]
          rw [hemb.isInducing.continuous_iff]
          have heq : cubeMk n ∘ Subtype.val ∘
              (fun y : (cubeMk n '' cubePiece (n + 1) b : Set DisjointCubes) ↦
                (⟨y.property.choose, y.property.choose_spec.1⟩ : cubePiece (n + 1) b)) =
              Subtype.val := funext fun y ↦ y.property.choose_spec.2
          rw [heq]
          exact continuous_subtype_val }
    exact (Homeomorph.zeroDimensionalSpace_iff eHomeo).1 inferInstance
  refine ⟨fun k ↦ piece (enum k), ?_, fun k ↦ hpiece_zd (enum k)⟩
  ext ⟨n, y⟩
  simp only [mem_iUnion, mem_univ, iff_true]
  have hy : y ∈ ⋃ b : Fin (n + 1) → Bool, cubePiece (n + 1) b :=
    (iUnion_cubePiece (n + 1)) ▸ trivial
  obtain ⟨b, hb⟩ := mem_iUnion.1 hy
  obtain ⟨k, hk⟩ := henum ⟨n, b⟩
  exact ⟨k, by rw [hk]; exact ⟨y, hb, rfl⟩⟩

end DisjointCubes

end TopologyByExample
