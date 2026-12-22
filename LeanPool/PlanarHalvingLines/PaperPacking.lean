/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Fekete
public import LeanPool.PlanarHalvingLines.Core

/-! # The packing theorem for rotating planar sweeps -/

@[expose] public section

namespace Halving

open Finset Set

private theorem active_endpoints {N : ℕ} (X : Sweep (Fin N)) (hN : 0 < N) (k : ℕ)
    (I : Set ℝ) (hI : ∃ i, X.ActiveOn k I i) :
    ∃ u v : ℝ, u ∈ I ∧ v ∈ I ∧ X.Generic u ∧ X.Generic v ∧ u < v ∧
      X.activityOn k I * N ≤ X.activity k u v := by
  classical
  let D := {i : Fin N // X.ActiveOn k I i}
  have : Nonempty D := by
    obtain ⟨i, hi⟩ := hI
    exact ⟨⟨i, hi⟩⟩
  choose s t hs ht hsgen htgen hms hmt using fun i : D => i.property
  let F : Finset ℝ := univ.image s ∪ univ.image t
  have hsF (i : D) : s i ∈ F := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have htF (i : D) : t i ∈ F := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let i₀ : D := Classical.choice inferInstance
  have hF : F.Nonempty := ⟨s i₀, hsF i₀⟩
  let u := F.min' hF
  let v := F.max' hF
  have huF : u ∈ F := min'_mem _ _
  have hvF : v ∈ F := max'_mem _ _
  have hlow : ∀ z ∈ F, u ≤ z := fun z hz => min'_le _ _ hz
  have hhigh : ∀ z ∈ F, z ≤ v := fun z hz => le_max' _ _ hz
  have hmem : ∀ z ∈ F, z ∈ I ∧ X.Generic z := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ⟨hs i, hsgen i⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ⟨ht i, htgen i⟩
  have huv : u < v := by
    by_contra! h
    have e : s i₀ = t i₀ := le_antisymm
      ((hhigh _ (hsF i₀)).trans (h.trans (hlow _ (htF i₀))))
      ((hhigh _ (htF i₀)).trans (h.trans (hlow _ (hsF i₀))))
    exact hmt i₀ (e ▸ hms i₀)
  refine ⟨u, v, (hmem _ huF).1, (hmem _ hvF).1, (hmem _ huF).2, (hmem _ hvF).2, huv, ?_⟩
  have hc : (univ.filter (X.ActiveOn k I)).card ≤ X.activity k u v := by
    unfold Sweep.activity
    apply Finset.card_le_card
    intro i hi
    rw [mem_filter] at hi ⊢
    let j : D := ⟨i, hi.2⟩
    exact ⟨mem_univ _, s j, t j, hlow _ (hsF j), hhigh _ (hsF j),
      hlow _ (htF j), hhigh _ (htF j), hsgen j, htgen j, hms j, hmt j⟩
  unfold Sweep.activityOn
  rw [Fintype.card_fin, div_mul_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]
  exact_mod_cast hc

theorem packing_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
    ∀ (N k m : ℕ) (X : Sweep (Fin N)),
      (∀ i j a b : Fin N, i < j → a < b →
        (X.y j - X.y i) / (X.x j - X.x i) =
        (X.y b - X.y a) / (X.x b - X.x a) → i = a ∧ j = b) →
      1 ≤ k → k < N → 1 ≤ m →
      ∀ I : Fin m → Set ℝ, (∀ j, (I j).OrdConnected) →
        (∀ i j, i ≠ j → Disjoint (interior (I i)) (interior (I j))) →
        ∃ j, X.activityOn k (I j) ≤ Cε * (m : ℝ) ^ (-1 + ε) := by
  obtain ⟨Cε, hCε, hA⟩ := A_bound_of_core core ε hε
  refine ⟨Cε, hCε, ?_⟩
  intro N k m X _hsl hk hkN hm I hI hdisj
  classical
  by_contra! h
  have hN : 0 < N := by omega
  have hpos : ∀ j, 0 < X.activityOn k (I j) := fun j =>
    (mul_nonneg hCε.le (Real.rpow_nonneg (Nat.cast_nonneg m) _)).trans_lt (h j)
  have hact : ∀ j, ∃ i, X.ActiveOn k (I j) i := by
    intro j
    by_contra! hc
    have h₀ : X.activityOn k (I j) = 0 := by simp [Sweep.activityOn, hc]
    exact (hpos j).ne' h₀
  choose u v hu hv hgu hgv huv hb using fun j => active_endpoints X hN k (I j) (hact j)
  have hsub : ∀ j, Set.Ioo (u j) (v j) ⊆ interior (I j) := fun j =>
    interior_maximal (Set.Ioo_subset_Icc_self.trans ((hI j).out (hu j) (hv j))) isOpen_Ioo
  let e := Tuple.sort u
  have he : Monotone (fun j => u (e j)) := Tuple.monotone_sort u
  have hd : ∀ j j', j < j' → v (e j) ≤ u (e j') := by
    intro j j' hj
    by_contra! hlt
    obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hlt (huv (e j')))
    have hl : u (e j) < z := (he hj.le).trans_lt hz
    exact Set.disjoint_left.mp (hdisj (e j) (e j') (e.injective.ne hj.ne))
      (hsub _ ⟨hl, (lt_min_iff.mp hz').1⟩) (hsub _ ⟨hz, (lt_min_iff.mp hz').2⟩)
  let J : Intervals X m :=
    { u := fun j => u (e j)
      v := fun j => v (e j)
      gen_u := fun j => hgu (e j)
      gen_v := fun j => hgv (e j)
      lt := fun j => huv (e j)
      disj := hd }
  obtain ⟨j₀, _, hj₀⟩ := univ.exists_min_image (fun j => X.activityOn k (I j))
    (univ_nonempty_iff.2 ⟨(⟨0, hm⟩ : Fin m)⟩)
  have hmem : X.activityOn k (I j₀) ∈ AValues m :=
    ⟨(hpos j₀).le, N, X, k, J, hN, fun j =>
      (mul_le_mul_of_nonneg_right (hj₀ (e j) (mem_univ _)) (Nat.cast_nonneg N)).trans (hb (e j))⟩
  have hle := (le_csSup (AValues_bddAbove hm) hmem).trans (hA m hm)
  have hpow : -(1 - ε) = -1 + ε := by ring
  rw [hpow] at hle
  exact (h j₀).not_ge hle

end Halving
