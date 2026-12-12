/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Contractibility on the real line and countable-dimensional decomposition

This file proves two structural theorems for the Polish spaces study:

* `TopologyByExample.PolishSpaces.connected_nonempty_embeddableInRealLine_contractible`: every
  nonempty connected space embeddable in `ℝ` is contractible (its image in `ℝ` is an interval,
  hence convex and contractible).
* `TopologyByExample.PolishSpaces.finiteDimensional_secondCountable_regular_countableDimensional`:
  every finite-dimensional second-countable regular space is countable-dimensional, proved by a
  Baire-category barycentric perturbation argument in the space of sequences of Urysohn separating
  functions. The dimension-at-most-one corollary is
  `TopologyByExample.PolishSpaces.dimAtMostOne_secondCountable_regular_countableDimensional`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped BoundedContinuousFunction

namespace TopologyByExample.PolishSpaces

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Contractibility of nonempty connected subspaces of `ℝ` -/

/-- Every nonempty connected space embeddable in the real line is contractible. -/
theorem connected_nonempty_embeddableInRealLine_contractible
    [PreconnectedSpace X] [Nonempty X] [EmbeddableInRealLine X] :
    ContractibleSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hord : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have hconv : Convex ℝ (range f) := hord.convex
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (range f).Nonempty := ⟨f x₀, x₀, rfl⟩
  have hcontr : ContractibleSpace (range f) := hconv.contractibleSpace hne
  exact (Homeomorph.contractibleSpace_iff hf.toHomeomorph).2 hcontr

/-! ### General position in `ℝ^(n + 1)` -/

/-- Every proper linear subspace of `Fin (n + 1) → ℝ` is closed and has empty interior. -/
private theorem isClosed_and_interior_empty_of_proper_submodule {n : ℕ}
    (L : Submodule ℝ (Fin (n + 1) → ℝ)) (hL : L ≠ ⊤) :
    IsClosed (L : Set (Fin (n + 1) → ℝ)) ∧ interior (L : Set (Fin (n + 1) → ℝ)) = ∅ := by
  refine ⟨L.isClosed_of_finiteDimensional, eq_empty_iff_forall_notMem.2 fun x hx ↦ hL ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hxL : x ∈ L := interior_subset hx
  rw [eq_top_iff]
  intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have htpos : 0 < t := div_pos hr (by positivity)
  have hmem : x + t • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : ‖v‖ < ‖v‖ + 1 := lt_add_one _
    have h2 : t * ‖v‖ < r / 2 := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have htv : t • v ∈ L := by
    have := L.sub_mem (hball hmem) hxL
    simpa using this
  have hv : t⁻¹ • (t • v) ∈ L := L.smul_mem t⁻¹ htv
  rwa [inv_smul_smul₀ htpos.ne'] at hv

/-- A nonempty open subset of `Fin (n + 1) → ℝ` is not contained in any finite union of proper
linear subspaces. -/
private theorem exists_not_mem_finset_proper_submodules {n : ℕ} {ι : Type*}
    {O : Set (Fin (n + 1) → ℝ)} (hOo : IsOpen O) (hOne : O.Nonempty)
    (s : Finset ι) (L : ι → Submodule ℝ (Fin (n + 1) → ℝ)) (hL : ∀ i ∈ s, L i ≠ ⊤) :
    ∃ v ∈ O, ∀ i ∈ s, v ∉ L i := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨v, hv⟩ := hOne
    exact ⟨v, hv, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    have hLa : L a ≠ ⊤ := hL a (Finset.mem_insert_self a s)
    obtain ⟨hclosed, hint⟩ := isClosed_and_interior_empty_of_proper_submodule (L a) hLa
    have hdense : Dense ((L a : Set (Fin (n + 1) → ℝ))ᶜ) :=
      interior_eq_empty_iff_dense_compl.1 hint
    have hO'o : IsOpen (O ∩ (L a : Set (Fin (n + 1) → ℝ))ᶜ) := hOo.inter hclosed.isOpen_compl
    have hO'ne : (O ∩ (L a : Set (Fin (n + 1) → ℝ))ᶜ).Nonempty :=
      (hdense.inter_open_nonempty O hOo hOne).imp fun _ h ↦ ⟨h.1, h.2⟩
    obtain ⟨v, ⟨hvO, hvnLa⟩, hvs⟩ := ih hO'o hO'ne fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    refine ⟨v, hvO, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact hvnLa
    · exact hvs i his

/-- Inductive construction of general-position points `w r ∈ O r` relative to a centre `c₀`:
every subset of at most `n + 1` differences `w r - c₀` is linearly independent over `ℝ`. -/
private theorem exists_generalPosition_points {n R : ℕ} (c₀ : Fin (n + 1) → ℝ)
    (O : Fin R → Set (Fin (n + 1) → ℝ)) (hOo : ∀ r, IsOpen (O r)) (hOne : ∀ r, (O r).Nonempty) :
    ∃ w : Fin R → (Fin (n + 1) → ℝ), (∀ r, w r ∈ O r) ∧
      ∀ S : Finset (Fin R), S.card ≤ n + 1 →
        LinearIndependent ℝ (fun r : S ↦ w r.val - c₀) := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ R), ∃ w : Fin k → (Fin (n + 1) → ℝ),
      (∀ r : Fin k, w r ∈ O ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) ∧
      ∀ S : Finset (Fin k), S.card ≤ n + 1 →
        LinearIndependent ℝ (fun r : S ↦ w r.val - c₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun S _ ↦ ?_⟩
      have _ : IsEmpty S := ⟨fun r ↦ Fin.elim0 r.val⟩
      exact linearIndependent_empty_type
    | succ k ih =>
      intro hkR
      obtain ⟨w, hwO, hwLI⟩ := ih (Nat.le_of_succ_le hkR)
      let sT : Finset (Finset (Fin k)) := Finset.univ.filter (fun T ↦ T.card ≤ n)
      let L : Finset (Fin k) → Submodule ℝ (Fin (n + 1) → ℝ) :=
        fun T ↦ Submodule.span ℝ
          ((T.image (fun t ↦ w t - c₀) : Finset (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))
      have hL_proper : ∀ T ∈ sT, L T ≠ ⊤ := fun T hT htop ↦ by
        have hcard : T.card ≤ n := (Finset.mem_filter.1 hT).2
        have hfin_lt : Module.finrank ℝ (L T) < Module.finrank ℝ (Fin (n + 1) → ℝ) := by
          have h1 : Module.finrank ℝ (L T) ≤ (T.image (fun t ↦ w t - c₀)).card :=
            finrank_span_finset_le_card _
          have h2 : (T.image (fun t ↦ w t - c₀)).card ≤ T.card := Finset.card_image_le
          have h3 : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by
            simp
          omega
        rw [htop, finrank_top] at hfin_lt
        exact lt_irrefl _ hfin_lt
      let Oshift : Set (Fin (n + 1) → ℝ) := (fun y ↦ y + c₀) ⁻¹' O ⟨k, hkR⟩
      have hOsh_o : IsOpen Oshift := (hOo ⟨k, hkR⟩).preimage (continuous_id.add continuous_const)
      have hOsh_ne : Oshift.Nonempty := by
        obtain ⟨y, hy⟩ := hOne ⟨k, hkR⟩
        exact ⟨y - c₀, by simpa [Oshift] using hy⟩
      obtain ⟨v, hvO, hvL⟩ := exists_not_mem_finset_proper_submodules hOsh_o hOsh_ne sT L hL_proper
      let w' : Fin (k + 1) → (Fin (n + 1) → ℝ) := Fin.snoc w (v + c₀)
      refine ⟨w', fun r ↦ ?_, fun S hScard ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_ r
        · simpa [w', Oshift] using hvO
        · intro i
          simpa [w'] using hwO i
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        by_cases hlast : Fin.last k ∈ S
        · let T : Finset (Fin k) := S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
          have hTcard : T.card ≤ n := by
            have hsub : T.image Fin.castSucc ⊆ S.erase (Fin.last k) := by
              intro x hx
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
              exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i, Finset.mem_preimage.1 hi⟩
            have h1 : T.card = (T.image Fin.castSucc).card :=
              (Finset.card_image_of_injective T (Fin.castSucc_injective k)).symm
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hlast] at h2
            omega
          have hsum_split : g ⟨Fin.last k, hlast⟩ • v +
              ∑ i : T, g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩ •
                (w i.val - c₀) = 0 := by
            have hsum1 : ∑ r : S, g r • (w' r.val - c₀) =
                ∑ r ∈ S, (if h : r ∈ S then g ⟨r, h⟩ • (w' r - c₀) else 0) := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [r.property]
            rw [hsum1, ← Finset.add_sum_erase _ _ hlast] at hg
            have hhead : (if h : Fin.last k ∈ S then
                g ⟨Fin.last k, h⟩ • (w' (Fin.last k) - c₀) else 0) =
                g ⟨Fin.last k, hlast⟩ • v := by
              simp [hlast, w']
            rw [hhead] at hg
            have htail : ∑ r ∈ S.erase (Fin.last k),
                (if h : r ∈ S then g ⟨r, h⟩ • (w' r - c₀) else 0) =
                ∑ i : T, g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩ •
                  (w i.val - c₀) := by
              have herase : S.erase (Fin.last k) = T.image Fin.castSucc := by
                ext x
                simp only [Finset.mem_erase, Finset.mem_image, T, Finset.mem_preimage]
                constructor
                · rintro ⟨hxne, hxS⟩
                  refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ hxS' ↦ ⟨i, hxS', rfl⟩)
                    x hxne hxS
                · rintro ⟨i, hi, rfl⟩
                  exact ⟨Fin.castSucc_ne_last i, hi⟩
              rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h),
                ← Finset.sum_attach T]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hiS : i.val.castSucc ∈ S := Finset.mem_preimage.1 i.property
              simp [hiS, w']
            rwa [htail] at hg
          have hglast : g ⟨Fin.last k, hlast⟩ = 0 := by
            by_contra hne
            have hvmem : v ∈ L T := by
              have hlin : v = ∑ i : T,
                  ((g ⟨Fin.last k, hlast⟩)⁻¹ *
                    -g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩) • (w i.val - c₀) := by
                have h1 : g ⟨Fin.last k, hlast⟩ • v =
                    -(∑ i : T, g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩ •
                      (w i.val - c₀)) := eq_neg_of_add_eq_zero_left hsum_split
                have h2 := congrArg (fun u ↦ (g ⟨Fin.last k, hlast⟩)⁻¹ • u) h1
                simp only [inv_smul_smul₀ hne, Finset.smul_sum, smul_smul,
                  ← Finset.sum_neg_distrib, ← neg_smul] at h2
                exact h2
              rw [hlin]
              refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
              exact Submodule.subset_span
                (Finset.mem_coe.2 (Finset.mem_image_of_mem _ i.property))
            exact hvL T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hTcard⟩) hvmem
          rw [hglast, zero_smul, zero_add] at hsum_split
          have hT_li := Fintype.linearIndependent_iff.1 (hwLI T (by omega))
            (fun i : T ↦ g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩) hsum_split
          rintro ⟨r, hr⟩
          refine Fin.lastCases ?_ ?_ r hr
          · intro hr'; exact hglast
          · intro i hi
            exact hT_li ⟨i, Finset.mem_preimage.2 hi⟩
        · let T : Finset (Fin k) := S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
          have hSeq : S = T.image Fin.castSucc := by
            ext x
            simp only [Finset.mem_image, T, Finset.mem_preimage]
            constructor
            · intro hxS
              refine Fin.lastCases (fun h ↦ (hlast h).elim) (fun i hi ↦ ⟨i, hi, rfl⟩) x hxS
            · rintro ⟨i, hi, rfl⟩
              exact hi
          have hTcard : T.card ≤ n + 1 := by
            rw [hSeq, Finset.card_image_of_injective T (Fin.castSucc_injective k)] at hScard
            exact hScard
          let eTS : T ≃ S :=
            { toFun := fun i ↦ ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩
              invFun := fun r ↦ ⟨r.val.castPred (fun h ↦ hlast (h ▸ r.property)),
                Finset.mem_preimage.2 (by simp [Fin.castSucc_castPred, r.property])⟩
              left_inv := fun i ↦ Subtype.ext Fin.castPred_castSucc
              right_inv := fun r ↦
                Subtype.ext (Fin.castSucc_castPred r.val fun h ↦ hlast (h ▸ r.property)) }
          have hsumT : ∑ i : T,
              g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩ • (w i.val - c₀) = 0 := by
            rw [← hg]
            exact Fintype.sum_equiv eTS _ _ fun i ↦ by simp [eTS, w']
          have hT_li := Fintype.linearIndependent_iff.1 (hwLI T hTcard)
            (fun i : T ↦ g ⟨i.val.castSucc, Finset.mem_preimage.1 i.property⟩) hsumT
          rintro ⟨r, hr⟩
          refine Fin.lastCases (fun h ↦ (hlast h).elim) ?_ r hr
          intro i hi
          exact hT_li ⟨i, Finset.mem_preimage.2 hi⟩
  exact hstep R le_rfl

/-- Convex combinations of at most `n + 1` points in general position relative to `c₀` stay
uniformly bounded away from `c₀`. -/
private theorem exists_pos_dist_center_of_generalPosition {n R : ℕ}
    (c₀ : Fin (n + 1) → ℝ) (w : Fin R → (Fin (n + 1) → ℝ))
    (hLI : ∀ S : Finset (Fin R), S.card ≤ n + 1 →
      LinearIndependent ℝ (fun r : S ↦ w r.val - c₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : Fin R → ℝ, (∀ r, 0 ≤ μ r) → (∑ r, μ r) = 1 →
      {r : Fin R | μ r ≠ 0}.ncard ≤ n + 1 → δ ≤ dist (∑ r, μ r • w r) c₀ := by
  classical
  let simplex (S : Finset (Fin R)) : Set (S → ℝ) :=
    {α | (∀ r, 0 ≤ α r) ∧ (∑ r, α r) = 1}
  let evalW (S : Finset (Fin R)) : (S → ℝ) → (Fin (n + 1) → ℝ) :=
    fun α ↦ ∑ r : S, α r • w r.val
  let K (S : Finset (Fin R)) : Set (Fin (n + 1) → ℝ) := evalW S '' simplex S
  have hK_closed : ∀ S : Finset (Fin R), IsClosed (K S) := fun S ↦ by
    have hsub : simplex S ⊆ Set.univ.pi (fun _ : S ↦ Icc (0 : ℝ) 1) := by
      intro α hα r _
      refine ⟨hα.1 r, ?_⟩
      rw [← hα.2]
      exact Finset.single_le_sum (fun r' _ ↦ hα.1 r') (Finset.mem_univ r)
    have hsimp_closed : IsClosed (simplex S) := by
      have heq : simplex S =
          (⋂ r : S, (fun α : S → ℝ ↦ α r) ⁻¹' Ici (0 : ℝ)) ∩
            ((fun α : S → ℝ ↦ ∑ r : S, α r) ⁻¹' {(1 : ℝ)}) := by
        ext α
        simp [simplex]
      rw [heq]
      exact (isClosed_iInter fun r ↦ isClosed_Ici.preimage (continuous_apply r)).inter
        (isClosed_singleton.preimage (by fun_prop : Continuous fun α : S → ℝ ↦ ∑ r, α r))
    have hsimp_cmp : IsCompact (simplex S) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hsimp_closed hsub
    have heval_cont : Continuous (evalW S) := by
      dsimp only [evalW]; fun_prop
    exact (hsimp_cmp.image heval_cont).isClosed
  have hc₀_notK : ∀ S : Finset (Fin R), S.card ≤ n + 1 → c₀ ∉ K S := by
    intro S hS ⟨α, hα, hαeq⟩
    have hzero : ∑ r : S, α r • (w r.val - c₀) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change evalW S α - (∑ r : S, α r) • c₀ = 0
      rw [hαeq, hα.2, one_smul, sub_self]
    have hall := Fintype.linearIndependent_iff.1 (hLI S hS) α hzero
    have h01 : (0 : ℝ) = 1 := by
      rw [← hα.2]
      exact (Finset.sum_eq_zero fun r _ ↦ hall r).symm
    exact zero_ne_one h01
  let K_all : Set (Fin (n + 1) → ℝ) :=
    ⋃ (S : Finset (Fin R)) (_ : S.card ≤ n + 1), K S
  have hKall_closed : IsClosed K_all := by
    have hfin : ({S : Finset (Fin R) | S.card ≤ n + 1}).Finite := Set.toFinite _
    simpa [K_all] using hfin.isClosed_biUnion fun S _ ↦ hK_closed S
  have hc₀_notAll : c₀ ∉ K_all := by
    simp only [K_all, mem_iUnion, not_exists]
    exact hc₀_notK
  obtain ⟨δ, hδpos, hball⟩ :=
    Metric.mem_nhds_iff.1 (hKall_closed.isOpen_compl.mem_nhds hc₀_notAll)
  refine ⟨δ, hδpos, fun μ hμ0 hμ1 hμcard ↦ ?_⟩
  let S : Finset (Fin R) := Finset.univ.filter (fun r ↦ μ r ≠ 0)
  have hScard : S.card ≤ n + 1 := by
    have heq : (S : Set (Fin R)) = {r : Fin R | μ r ≠ 0} := by
      ext r; simp [S]
    rw [← Set.ncard_coe_finset S, heq]
    exact hμcard
  have hmem : (∑ r, μ r • w r) ∈ K S := by
    refine ⟨fun r : S ↦ μ r.val, ⟨fun r ↦ hμ0 r.val, ?_⟩, ?_⟩
    · rw [Finset.sum_coe_sort S μ]
      have : ∑ r ∈ S, μ r = ∑ r : Fin R, μ r := by
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro r _ hr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
        exact hr
      rw [this, hμ1]
    · dsimp only [evalW]
      rw [Finset.sum_coe_sort S (fun r ↦ μ r • w r)]
      rw [Finset.sum_subset (Finset.subset_univ S)]
      intro r _ hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
      simp [hr]
  have hmemAll : (∑ r, μ r • w r) ∈ K_all :=
    mem_iUnion.2 ⟨S, mem_iUnion.2 ⟨hScard, hmem⟩⟩
  by_contra hlt
  push Not at hlt
  exact hball (Metric.mem_ball.2 hlt) hmemAll

/-! ### Finite partitions of unity in normal spaces -/

/-- Finite shrinking lemma in normal spaces: every finite open cover `(U i)_{i : Fin m}` shrinks
to an open cover `(W i)` with `closure (W i) ⊆ U i`. -/
private theorem normal_finite_shrinking [NormalSpace X] {m : ℕ} (U : Fin m → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ W : Fin m → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, closure (W i) ⊆ U i) ∧
      (⋃ i, W i) = univ := by
  have hstep : ∀ k ≤ m, ∃ W : Fin m → Set X,
      (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ ∧
      (∀ i : Fin m, i.val < k → closure (W i) ⊆ U i) ∧
      (∀ i : Fin m, k ≤ i.val → W i = U i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨U, hUo, hUcov, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro hkm
      have hklt : k < m := Nat.lt_of_succ_le hkm
      obtain ⟨W, hWo, hWcov, hWlt, hWge⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hklt⟩
      let F : Set X := (⋃ (j : Fin m) (_ : j ≠ i₀), W j)ᶜ
      have hFc : IsClosed F :=
        (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hWo j).isClosed_compl
      have hFW : F ⊆ W i₀ := by
        intro x hxF
        have hx : x ∈ ⋃ j, W j := hWcov ▸ trivial
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases hji : j = i₀
        · exact hji ▸ hj
        · exact (hxF (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
      obtain ⟨V₀, hV₀o, hFV₀, hclV₀⟩ := normal_exists_closure_subset hFc (hWo i₀) hFW
      classical
      let W' : Fin m → Set X := fun j ↦ if j = i₀ then V₀ else W j
      refine ⟨W', fun j ↦ ?_, ?_, ?_, ?_⟩
      · by_cases hji : j = i₀ <;> simp [W', hji, hV₀o, hWo j]
      · refine eq_univ_of_forall fun x ↦ ?_
        by_cases hxF : x ∈ F
        · exact mem_iUnion.2 ⟨i₀, by simp [W', hFV₀ hxF]⟩
        · simp only [F, mem_compl_iff, not_not] at hxF
          obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hxF
          exact mem_iUnion.2 ⟨j, by simp [W', hji, hj]⟩
      · intro j hjlt
        by_cases hji : j = i₀
        · subst hji
          simpa [W', hWge i₀ le_rfl] using hclV₀
        · have hjlt' : j.val < k := by
            have hne : j.val ≠ k := fun h ↦ hji (Fin.ext h)
            omega
          simpa [W', hji] using hWlt j hjlt'
      · intro j hjge
        have hji : j ≠ i₀ := fun h ↦ by
          have : j.val = k := congrArg Fin.val h
          omega
        simp [W', hji, hWge j (Nat.le_of_succ_le hjge)]
  obtain ⟨W, hWo, hWcov, hWlt, _⟩ := hstep m le_rfl
  exact ⟨W, hWo, fun i ↦ hWlt i i.isLt, hWcov⟩

/-- Every finite open cover of a normal space admits a subordinate continuous partition of unity. -/
private theorem exists_finite_partition_of_unity [NormalSpace X] {R : ℕ} (V : Fin R → Set X)
    (hVo : ∀ r, IsOpen (V r)) (hVcov : (⋃ r, V r) = univ) :
    ∃ φ : Fin R → X → ℝ, (∀ r, Continuous (φ r)) ∧ (∀ r x, 0 ≤ φ r x) ∧
      (∀ x, (∑ r, φ r x) = 1) ∧ ∀ r x, φ r x ≠ 0 → x ∈ V r := by
  obtain ⟨W, _, hWcl, hWcov⟩ := normal_finite_shrinking V hVo hVcov
  have hury : ∀ r : Fin R, ∃ ψ : C(X, ℝ),
      EqOn ψ 0 (V r)ᶜ ∧ EqOn ψ 1 (closure (W r)) ∧ ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := by
    intro r
    have hdisj : Disjoint (V r)ᶜ (closure (W r)) :=
      Set.disjoint_left.2 fun x hxV hxW ↦ hxV (hWcl r hxW)
    exact exists_continuous_zero_one_of_isClosed (hVo r).isClosed_compl isClosed_closure hdisj
  choose ψ hψ0 hψ1 hψb using hury
  let denom : X → ℝ := fun x ↦ ∑ r : Fin R, ψ r x
  have hdenom_pos : ∀ x, 0 < denom x := fun x ↦ by
    have hx : x ∈ ⋃ r, W r := hWcov ▸ trivial
    obtain ⟨r₀, hr₀⟩ := mem_iUnion.1 hx
    have h1 : (1 : ℝ) ≤ denom x := by
      have hval : ψ r₀ x = 1 := hψ1 r₀ (subset_closure hr₀)
      rw [← hval]
      exact Finset.single_le_sum (fun r _ ↦ (hψb r x).1) (Finset.mem_univ r₀)
    linarith
  have hdenom_cont : Continuous denom := by
    have : ∀ r : Fin R, Continuous (fun x ↦ ψ r x) := fun r ↦ (ψ r).continuous
    dsimp only [denom]; fun_prop
  let φ : Fin R → X → ℝ := fun r x ↦ ψ r x / denom x
  refine ⟨φ, fun r ↦ (ψ r).continuous.div hdenom_cont fun x ↦ (hdenom_pos x).ne',
    fun r x ↦ div_nonneg (hψb r x).1 (hdenom_pos x).le, fun x ↦ ?_, fun r x hne ↦ ?_⟩
  · dsimp only [φ]
    rw [← Finset.sum_div, div_self (hdenom_pos x).ne']
  · by_contra hxV
    have h0 : ψ r x = 0 := hψ0 r hxV
    exact hne (by simp [φ, h0])

/-! ### Basis pairs, box covers, and the Baire space of separating sequences -/

/-- A second-countable regular space admits a countable sequence of disjoint closed pairs
`(A m, C m)` forming a basis of closed neighbourhoods. -/
private theorem exists_countable_basis_closed_pairs [SecondCountableTopology X] [RegularSpace X] :
    ∃ A C : ℕ → Set X,
      (∀ m, IsClosed (A m) ∧ IsClosed (C m) ∧ Disjoint (A m) (C m)) ∧
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ m : ℕ, x ∈ A m ∧ (C m)ᶜ ⊆ U := by
  obtain ⟨B, hBc, -, hBbas⟩ := TopologicalSpace.exists_countable_basis X
  let P : Set (Set X × Set X) := {p | p.1 ∈ B ∧ p.2 ∈ B ∧ closure p.1 ⊆ p.2}
  have hPc : P.Countable := (hBc.prod hBc).mono (show P ⊆ B ×ˢ B from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have _ : Countable P := hPc.to_subtype
  let Aopt : Option P → Set X
    | none => ∅
    | some p => closure p.val.1
  let Copt : Option P → Set X
    | none => ∅
    | some p => (p.val.2)ᶜ
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option P)
  refine ⟨fun m ↦ Aopt (enum m), fun m ↦ Copt (enum m), fun m ↦ ?_, fun x U hUo hxU ↦ ?_⟩
  · dsimp only
    cases h : enum m with
    | none => exact ⟨isClosed_empty, isClosed_empty, empty_disjoint _⟩
    | some p =>
      exact ⟨isClosed_closure, (hBbas.isOpen p.property.2.1).isClosed_compl,
        Set.disjoint_left.2 fun y hy1 hy2 ↦ hy2 (p.property.2.2 hy1)⟩
  · obtain ⟨U₂, hU₂B, hxU₂, hU₂U⟩ := hBbas.exists_subset_of_mem_open hxU hUo
    obtain ⟨K, ⟨hKnhds, hKc⟩, hKU₂⟩ :=
      (closed_nhds_basis x).mem_iff.1 ((hBbas.isOpen hU₂B).mem_nhds hxU₂)
    obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hKnhds
    obtain ⟨U₁, hU₁B, hxU₁, hU₁V⟩ := hBbas.exists_subset_of_mem_open hxV hVo
    have hcl : closure U₁ ⊆ U₂ :=
      (closure_minimal (hU₁V.trans hVK) hKc).trans hKU₂
    let p : P := ⟨(U₁, U₂), hU₁B, hU₂B, hcl⟩
    obtain ⟨m, hm⟩ := henum (some p)
    refine ⟨m, ?_, ?_⟩
    · simp only [hm, Aopt, p]
      exact subset_closure hxU₁
    · simp only [hm, Copt, compl_compl, p]
      exact hU₂U

/-- Cover `[0, 1]^(n + 1)` by finitely many open boxes of coordinate width at most `2 / K < ε / 2`,
each containing a nonempty open sub-box inside `[0, 1]^(n + 1)`. -/
private theorem exists_box_cover (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K R : ℕ) (Q Q₀ : Fin R → Set (Fin (n + 1) → ℝ)),
      1 ≤ K ∧ 2 / (K : ℝ) < ε / 2 ∧
      (∀ r, IsOpen (Q r) ∧ IsOpen (Q₀ r) ∧ (Q₀ r).Nonempty ∧ Q₀ r ⊆ Q r) ∧
      (∀ r, ∀ y ∈ Q₀ r, ∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ r, ∀ u ∈ Q r, ∀ v ∈ Q r, ∀ i, |u i - v i| ≤ 2 / (K : ℝ)) ∧
      (∀ y : Fin (n + 1) → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∃ r, y ∈ Q r) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / ε)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK1)
  have hKgt : 4 / ε < (K : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.2 (le_max_right 1 K₀))
  have h2K : 2 / (K : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hKpos (by norm_num)]
    have h4 : 4 < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hKgt
    linarith
  let J : Fin K → Set ℝ := fun k ↦
    Ioo ((k.val : ℝ) / (K : ℝ) - 1 / (4 * (K : ℝ)))
      (((k.val : ℝ) + 1) / (K : ℝ) + 1 / (4 * (K : ℝ)))
  let J₀ : Fin K → Set ℝ := fun k ↦
    Ioo ((k.val : ℝ) / (K : ℝ)) (((k.val : ℝ) + 1) / (K : ℝ))
  let Idx := Fin (n + 1) → Fin K
  let R : ℕ := Fintype.card Idx
  let eR : Fin R ≃ Idx := (Fintype.equivFin Idx).symm
  let Q : Fin R → Set (Fin (n + 1) → ℝ) := fun r ↦ Set.univ.pi fun i ↦ J (eR r i)
  let Q₀ : Fin R → Set (Fin (n + 1) → ℝ) := fun r ↦ Set.univ.pi fun i ↦ J₀ (eR r i)
  refine ⟨K, R, Q, Q₀, hK1, h2K, fun r ↦ ?_, fun r y hy i ↦ ?_, fun r u hu v hv i ↦ ?_,
    fun y hy ↦ ?_⟩
  · refine ⟨isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo,
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo, ?_, ?_⟩
    · refine ⟨fun i ↦ ((eR r i).val + 1 / 2) / (K : ℝ), fun i _ ↦ ?_⟩
      change (eR r i).val / (K : ℝ) < ((eR r i).val + 1 / 2) / (K : ℝ) ∧
        ((eR r i).val + 1 / 2) / (K : ℝ) < ((eR r i).val + 1) / (K : ℝ)
      constructor <;> exact div_lt_div_of_pos_right (by linarith) hKpos
    · intro y hy i _
      have hi : y i ∈ J₀ (eR r i) := hy i (mem_univ i)
      have hq : (0 : ℝ) < 1 / (4 * (K : ℝ)) := by positivity
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · have hi : y i ∈ J₀ (eR r i) := hy i (mem_univ i)
    have hk0 : (0 : ℝ) ≤ (eR r i).val / (K : ℝ) := by positivity
    have hk1 : ((eR r i).val + 1 : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKpos]
      exact_mod_cast Nat.succ_le_of_lt (eR r i).isLt
    exact ⟨hk0.trans hi.1.le, hi.2.le.trans hk1⟩
  · have hui : u i ∈ J (eR r i) := hu i (mem_univ i)
    have hvi : v i ∈ J (eR r i) := hv i (mem_univ i)
    rw [abs_le]
    have hdiff : (((eR r i).val + 1) / (K : ℝ) + 1 / (4 * (K : ℝ))) -
        ((eR r i).val / (K : ℝ) - 1 / (4 * (K : ℝ))) ≤ 2 / (K : ℝ) := by
      have : (((eR r i).val + 1) / (K : ℝ) + 1 / (4 * (K : ℝ))) -
          ((eR r i).val / (K : ℝ) - 1 / (4 * (K : ℝ))) = 3 / (2 * (K : ℝ)) := by
        field_simp [hKpos.ne']; ring
      rw [this, div_le_div_iff₀ (by positivity) hKpos]
      linarith
    constructor <;> linarith [hui.1, hui.2, hvi.1, hvi.2]
  · have hcoord : ∀ i : Fin (n + 1), ∃ k : Fin K, y i ∈ J k := fun i ↦ by
      have hq : (0 : ℝ) < 1 / (4 * (K : ℝ)) := by positivity
      by_cases hlt1 : y i < 1
      · let m : ℕ := ⌊y i * (K : ℝ)⌋₊
        have hm_lt : m < K := by
          have : y i * (K : ℝ) < (K : ℝ) := by nlinarith
          exact (Nat.floor_lt (mul_nonneg (hy i).1 hKpos.le)).2 this
        have hm_le : (m : ℝ) ≤ y i * (K : ℝ) := Nat.floor_le (mul_nonneg (hy i).1 hKpos.le)
        have hm_gt : y i * (K : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
        · have : (m : ℝ) / (K : ℝ) ≤ y i := (div_le_iff₀ hKpos).2 hm_le
          linarith
        · have : y i < ((m : ℝ) + 1) / (K : ℝ) := (lt_div_iff₀ hKpos).2 hm_gt
          linarith
      · have hy1 : y i = 1 := le_antisymm (hy i).2 (not_lt.1 hlt1)
        refine ⟨⟨K - 1, Nat.sub_lt (Nat.succ_le_iff.1 hK1) Nat.one_pos⟩, ?_, ?_⟩
        · have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hK1
          have hlt : ((K - 1 : ℕ) : ℝ) / (K : ℝ) < 1 := by
            rw [div_lt_one hKpos, hsub]; linarith
          rw [hy1]; linarith
        · have hsub : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
            rw [Nat.cast_sub hK1]; norm_num
          have heq : (((K - 1 : ℕ) : ℝ) + 1) / (K : ℝ) = 1 := by
            rw [hsub, div_self hKpos.ne']
          rw [hy1, heq]; linarith
    choose α hα using hcoord
    exact ⟨eR.symm α, fun i _ ↦ by simpa using hα i⟩

/-- The closed subset of `ℕ → (X →ᵇ ℝ)` consisting of sequences of `[0, 1]`-valued continuous
functions separating `A m` (value `0`) from `C m` (value `1`). -/
private def SepSeq (A C : ℕ → Set X) : Set (ℕ → (X →ᵇ ℝ)) :=
  {g | ∀ m, (∀ x, 0 ≤ g m x ∧ g m x ≤ 1) ∧
    (∀ x ∈ A m, g m x = 0) ∧ (∀ x ∈ C m, g m x = 1)}

/-- `SepSeq A C` is closed in the product space `ℕ → (X →ᵇ ℝ)`. -/
private theorem isClosed_sepSeq (A C : ℕ → Set X) : IsClosed (SepSeq A C) := by
  have heval : ∀ (m : ℕ) (x : X), Continuous (fun g : ℕ → (X →ᵇ ℝ) ↦ g m x) := fun m x ↦
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp (continuous_apply m)
  have heq : SepSeq A C =
      ⋂ m : ℕ,
        (⋂ x : X, {g : ℕ → (X →ᵇ ℝ) | 0 ≤ g m x} ∩ {g | g m x ≤ 1}) ∩
        (⋂ x : X, ⋂ (_ : x ∈ A m), {g : ℕ → (X →ᵇ ℝ) | g m x = 0}) ∩
        (⋂ x : X, ⋂ (_ : x ∈ C m), {g : ℕ → (X →ᵇ ℝ) | g m x = 1}) := by
    ext g
    simp only [SepSeq, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    exact forall_congr' fun m ↦ by tauto
  rw [heq]
  refine isClosed_iInter fun m ↦ ((isClosed_iInter fun x ↦
    (isClosed_Ici.preimage (heval m x)).inter (isClosed_Iic.preimage (heval m x))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (heval m x))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (heval m x))

/-- In a normal space, `SepSeq A C` is nonempty whenever each pair `(A m, C m)` consists of
disjoint closed sets. -/
private theorem nonempty_sepSeq [NormalSpace X] (A C : ℕ → Set X)
    (hAC : ∀ m, IsClosed (A m) ∧ IsClosed (C m) ∧ Disjoint (A m) (C m)) :
    (SepSeq A C).Nonempty := by
  have hex : ∀ m, ∃ f : C(X, ℝ),
      EqOn f 0 (A m) ∧ EqOn f 1 (C m) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
    fun m ↦ exists_continuous_zero_one_of_isClosed (hAC m).1 (hAC m).2.1 (hAC m).2.2
  choose f hf0 hf1 hfb using hex
  let g : ℕ → (X →ᵇ ℝ) := fun m ↦
    BoundedContinuousFunction.mkOfBound (f m) 1 fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hfb m x).1, (hfb m x).2, (hfb m y).1, (hfb m y).2]
  exact ⟨g, fun m ↦ ⟨fun x ↦ hfb m x, fun x hx ↦ hf0 m hx, fun x hx ↦ hf1 m hx⟩⟩

/-- The set of separating sequences in `SepSeq A C` whose restriction to coordinates `I` stays
uniformly bounded away from the midpoint `(1/2, …, 1/2)`. -/
private def AvoidCenter (A C : ℕ → Set X) (I : Finset ℕ) : Set (SepSeq A C) :=
  {g | ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ m ∈ I, δ ≤ |g.val m x - 1 / 2|}

/-- `AvoidCenter A C I` is open in `SepSeq A C`. -/
private theorem isOpen_avoidCenter (A C : ℕ → Set X) (I : Finset ℕ) :
    IsOpen (AvoidCenter A C I) := by
  rw [isOpen_iff_mem_nhds]
  intro g ⟨δ, hδpos, hg⟩
  let U : Set (ℕ → (X →ᵇ ℝ)) :=
    (I : Set ℕ).pi fun m ↦ Metric.ball (g.val m) (δ / 2)
  have hUo : IsOpen U := isOpen_set_pi I.finite_toSet fun _ _ ↦ Metric.isOpen_ball
  have hgU : g ∈ Subtype.val ⁻¹' U := fun m _ ↦ Metric.mem_ball_self (half_pos hδpos)
  refine Filter.mem_of_superset ((hUo.preimage continuous_subtype_val).mem_nhds hgU) ?_
  intro h hh
  refine ⟨δ / 2, half_pos hδpos, fun x ↦ ?_⟩
  obtain ⟨m, hmI, hgm⟩ := hg x
  have hdist : |h.val m x - g.val m x| < δ / 2 := by
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := h.val m) (g := g.val m) x
    have h2 : dist (h.val m) (g.val m) < δ / 2 := hh m hmI
    rw [Real.dist_eq] at h1
    exact h1.trans_lt h2
  refine ⟨m, hmI, ?_⟩
  have htri : |g.val m x - 1 / 2| ≤ |h.val m x - g.val m x| + |h.val m x - 1 / 2| := by
    have heq : g.val m x - 1 / 2 = -(h.val m x - g.val m x) + (h.val m x - 1 / 2) := by ring
    calc |g.val m x - 1 / 2|
        = |-(h.val m x - g.val m x) + (h.val m x - 1 / 2)| := by rw [heq]
      _ ≤ |-(h.val m x - g.val m x)| + |h.val m x - 1 / 2| := abs_add_le _ _
      _ = |h.val m x - g.val m x| + |h.val m x - 1 / 2| := by rw [abs_neg]
  linarith

/-- Extract a uniform positive radius `< 1 / 8` from a finite product-topology neighbourhood in
`ℕ → (X →ᵇ ℝ)`. -/
private theorem exists_uniform_ball_in_pi_open {g : ℕ → (X →ᵇ ℝ)} {W' : Set (ℕ → (X →ᵇ ℝ))}
    (hW'o : IsOpen W') (hgW : g ∈ W') :
    ∃ (F : Finset ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 / 8 ∧
      (F : Set ℕ).pi (fun m ↦ Metric.ball (g m) ε) ⊆ W' := by
  classical
  obtain ⟨F, u, hu_nhds, hFsub⟩ := (isOpen_pi_iff.1 hW'o) g hgW
  have hball : ∀ m : F, ∃ r : ℝ, 0 < r ∧ Metric.ball (g m.val) r ⊆ u m.val :=
    fun m ↦ Metric.mem_nhds_iff.1 ((hu_nhds m.val m.property).1.mem_nhds
      (hu_nhds m.val m.property).2)
  choose r hrpos hrsub using hball
  let radii : Finset ℝ := insert (1 / 16) (Finset.univ.image r)
  have hradii_ne : radii.Nonempty := ⟨1 / 16, Finset.mem_insert_self _ _⟩
  let ε : ℝ := radii.min' hradii_ne
  have hεpos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · norm_num
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hy'
      exact hrpos m
  have hε16 : ε ≤ 1 / 16 := Finset.min'_le radii (1 / 16) (Finset.mem_insert_self _ _)
  refine ⟨F, ε, hεpos, by linarith, fun h hh ↦ hFsub fun m hm ↦ ?_⟩
  have hεr : ε ≤ r ⟨m, hm⟩ :=
    Finset.min'_le radii _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ _)))
  exact hrsub ⟨m, hm⟩ (Metric.ball_subset_ball hεr (hh m hm))

/-- Continuous piecewise-linear cutoff around `c₀`, equal to `1` on the ball of radius `1 / 4`
and `0` outside the ball of radius `3 / 8`. -/
private def centerCutoff {n : ℕ} (c₀ y : Fin (n + 1) → ℝ) : ℝ :=
  max 0 (min 1 (8 * (3 / 8 - dist y c₀)))

private theorem continuous_centerCutoff {n : ℕ} (c₀ : Fin (n + 1) → ℝ) :
    Continuous (centerCutoff c₀) :=
  continuous_const.max (continuous_const.min
    (continuous_const.mul (continuous_const.sub (continuous_id.dist continuous_const))))

private theorem centerCutoff_mem_Icc {n : ℕ} (c₀ y : Fin (n + 1) → ℝ) :
    0 ≤ centerCutoff c₀ y ∧ centerCutoff c₀ y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem centerCutoff_eq_one {n : ℕ} {c₀ y : Fin (n + 1) → ℝ} (hy : dist y c₀ ≤ 1 / 4) :
    centerCutoff c₀ y = 1 := by
  dsimp only [centerCutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem centerCutoff_eq_zero {n : ℕ} {c₀ y : Fin (n + 1) → ℝ} (hy : 3 / 8 ≤ dist y c₀) :
    centerCutoff c₀ y = 0 := by
  dsimp only [centerCutoff]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Barycentric perturbation step: for a space of covering dimension at most `n` and a finite
coordinate set `I` of cardinality `n + 1`, `AvoidCenter A C I` is dense in `SepSeq A C`. -/
private theorem dense_avoidCenter [NormalSpace X] {n : ℕ} (hdim : CoveringDimLe X n)
    (A C : ℕ → Set X) (I : Finset ℕ) (hIcard : I.card = n + 1) :
    Dense (AvoidCenter A C I) := by
  classical
  rw [dense_iff_inter_open]
  intro W hWo ⟨g, hgW⟩
  rw [isOpen_induced_iff] at hWo
  obtain ⟨W', hW'o, rfl⟩ := hWo
  obtain ⟨F, ε, hεpos, hε8, hFsub⟩ := exists_uniform_ball_in_pi_open hW'o hgW
  let e : Fin (n + 1) ≃o I := I.orderIsoOfFin hIcard
  let gI : X → (Fin (n + 1) → ℝ) := fun x i ↦ g.val (e i).val x
  have hgI_cont : Continuous gI := continuous_pi fun i ↦ (g.val (e i).val).continuous
  have hgI_01 : ∀ x i, 0 ≤ gI x i ∧ gI x i ≤ 1 := fun x i ↦ (g.property (e i).val).1 x
  obtain ⟨K, R, Q, Q₀, hK1, h2K, hQprops, hQ₀01, hQdiam, hQcov⟩ := exists_box_cover n hεpos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK1)
  let Ucov : Fin R → Set X := fun r ↦ gI ⁻¹' Q r
  have hUcov_o : ∀ r, IsOpen (Ucov r) := fun r ↦ (hQprops r).1.preimage hgI_cont
  have hUcov_u : (⋃ r, Ucov r) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨r, hr⟩ := hQcov (gI x) (hgI_01 x)
    exact mem_iUnion.2 ⟨r, hr⟩
  obtain ⟨V, hVo, hVU, hVcov, hVord⟩ := hdim R Ucov hUcov_o hUcov_u
  obtain ⟨φ, hφ_cont, hφ_nonneg, hφ_sum, hφ_supp⟩ := exists_finite_partition_of_unity V hVo hVcov
  let c₀ : Fin (n + 1) → ℝ := fun _ ↦ 1 / 2
  obtain ⟨w, hwQ₀, hwLI⟩ :=
    exists_generalPosition_points c₀ Q₀ (fun r ↦ (hQprops r).2.1) (fun r ↦ (hQprops r).2.2.1)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_pos_dist_center_of_generalPosition c₀ w hwLI
  let s : X → (Fin (n + 1) → ℝ) := fun x ↦ ∑ r : Fin R, φ r x • w r
  have hs_cont : Continuous s := by dsimp only [s]; fun_prop
  have hs_01 : ∀ x i, 0 ≤ s x i ∧ s x i ≤ 1 := fun x i ↦ by
    have hsi : s x i = ∑ r : Fin R, φ r x * w r i := by simp [s]
    rw [hsi]
    refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (hφ_nonneg r x) (hQ₀01 r (w r) (hwQ₀ r) i).1,
      ?_⟩
    calc ∑ r : Fin R, φ r x * w r i
        ≤ ∑ r : Fin R, φ r x * 1 :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hQ₀01 r (w r) (hwQ₀ r) i).2 (hφ_nonneg r x)
      _ = 1 := by simp [hφ_sum x]
  have hs_dist : ∀ x i, |s x i - gI x i| ≤ 2 / (K : ℝ) := fun x i ↦ by
    have heq : s x i - gI x i = ∑ r : Fin R, φ r x * (w r i - gI x i) := by
      have hsi : s x i = ∑ r : Fin R, φ r x * w r i := by simp [s]
      rw [hsi]
      calc (∑ r : Fin R, φ r x * w r i) - gI x i
          = (∑ r : Fin R, φ r x * w r i) - (∑ r : Fin R, φ r x) * gI x i := by
              rw [hφ_sum x, one_mul]
        _ = (∑ r : Fin R, φ r x * w r i) - ∑ r : Fin R, φ r x * gI x i := by rw [Finset.sum_mul]
        _ = ∑ r : Fin R, (φ r x * w r i - φ r x * gI x i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ r : Fin R, φ r x * (w r i - gI x i) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    calc |∑ r : Fin R, φ r x * (w r i - gI x i)|
        ≤ ∑ r : Fin R, |φ r x * (w r i - gI x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin R, φ r x * (2 / (K : ℝ)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hφ_nonneg r x)]
          by_cases hφ0 : φ r x = 0
          · simp [hφ0]
          · have hgxQ : gI x ∈ Q r := hVU r (hφ_supp r x hφ0)
            have hwrQ : w r ∈ Q r := (hQprops r).2.2.2 (hwQ₀ r)
            exact mul_le_mul_of_nonneg_left (hQdiam r (w r) hwrQ (gI x) hgxQ i) (hφ_nonneg r x)
      _ = 2 / (K : ℝ) := by rw [← Finset.sum_mul, hφ_sum x, one_mul]
  let χ : (Fin (n + 1) → ℝ) → ℝ := centerCutoff c₀
  let hI : X → (Fin (n + 1) → ℝ) := fun x ↦ (1 - χ (gI x)) • gI x + χ (gI x) • s x
  have hhI_cont : Continuous hI :=
    ((continuous_const.sub ((continuous_centerCutoff c₀).comp hgI_cont)).smul hgI_cont).add
      (((continuous_centerCutoff c₀).comp hgI_cont).smul hs_cont)
  have hhI_01 : ∀ x i, 0 ≤ hI x i ∧ hI x i ≤ 1 := fun x i ↦ by
    have hval : hI x i = (1 - χ (gI x)) * gI x i + χ (gI x) * s x i := rfl
    rw [hval]
    have hχ := centerCutoff_mem_Icc c₀ (gI x)
    have hg01 := hgI_01 x i
    have hs01 := hs_01 x i
    constructor <;> nlinarith
  have hhI_dist_coord : ∀ x i, |hI x i - gI x i| ≤ 2 / (K : ℝ) := fun x i ↦ by
    have heq : hI x i - gI x i = χ (gI x) * (s x i - gI x i) := by
      change (1 - χ (gI x)) * gI x i + χ (gI x) * s x i - gI x i = _
      ring
    rw [heq, abs_mul, abs_of_nonneg (centerCutoff_mem_Icc c₀ (gI x)).1]
    calc χ (gI x) * |s x i - gI x i|
        ≤ 1 * (2 / (K : ℝ)) :=
          mul_le_mul (centerCutoff_mem_Icc c₀ (gI x)).2 (hs_dist x i) (abs_nonneg _) zero_le_one
      _ = 2 / (K : ℝ) := one_mul _
  have hhI_dist : ∀ x, dist (hI x) (gI x) ≤ 2 / (K : ℝ) := fun x ↦ by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    simpa [Real.dist_eq] using hhI_dist_coord x i
  have hhI_A : ∀ i, ∀ x ∈ A (e i).val, hI x i = 0 := fun i x hxA ↦ by
    have hg0 : gI x i = 0 := (g.property (e i).val).2.1 x hxA
    have hdist : 1 / 2 ≤ dist (gI x) c₀ := by
      have h1 := dist_le_pi_dist (gI x) c₀ i
      rw [Real.dist_eq, hg0] at h1
      have h2 : |(0 : ℝ) - c₀ i| = 1 / 2 := by norm_num [c₀]
      rwa [h2] at h1
    have hχ0 : χ (gI x) = 0 := centerCutoff_eq_zero (by linarith)
    change (1 - χ (gI x)) * gI x i + χ (gI x) * s x i = 0
    rw [hχ0, hg0]; ring
  have hhI_C : ∀ i, ∀ x ∈ C (e i).val, hI x i = 1 := fun i x hxC ↦ by
    have hg1 : gI x i = 1 := (g.property (e i).val).2.2 x hxC
    have hdist : 1 / 2 ≤ dist (gI x) c₀ := by
      have h1 := dist_le_pi_dist (gI x) c₀ i
      rw [Real.dist_eq, hg1] at h1
      have h2 : |(1 : ℝ) - c₀ i| = 1 / 2 := by norm_num [c₀]
      rwa [h2] at h1
    have hχ0 : χ (gI x) = 0 := centerCutoff_eq_zero (by linarith)
    change (1 - χ (gI x)) * gI x i + χ (gI x) * s x i = 1
    rw [hχ0, hg1]; ring
  let h_cb : Fin (n + 1) → (X →ᵇ ℝ) := fun i ↦
    BoundedContinuousFunction.mkOfBound ⟨fun x ↦ hI x i, (continuous_apply i).comp hhI_cont⟩ 1
      fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        change -1 ≤ hI x i - hI y i ∧ hI x i - hI y i ≤ 1
        constructor <;> linarith [(hhI_01 x i).1, (hhI_01 x i).2, (hhI_01 y i).1, (hhI_01 y i).2]
  let h_fun : ℕ → (X →ᵇ ℝ) := fun m ↦
    if hm : m ∈ I then h_cb (e.symm ⟨m, hm⟩) else g.val m
  have hh_mem : h_fun ∈ SepSeq A C := fun m ↦ by
    by_cases hm : m ∈ I
    · simp only [h_fun, hm, ↓reduceDIte]
      let i : Fin (n + 1) := e.symm ⟨m, hm⟩
      have hei : (e i).val = m := congrArg Subtype.val (e.apply_symm_apply ⟨m, hm⟩)
      refine ⟨fun x ↦ hhI_01 x i, fun x hx ↦ hhI_A i x (hei.symm ▸ hx),
        fun x hx ↦ hhI_C i x (hei.symm ▸ hx)⟩
    · simp only [h_fun, hm, ↓reduceDIte]
      exact g.property m
  let h : SepSeq A C := ⟨h_fun, hh_mem⟩
  refine ⟨h, ?_, ?_⟩
  · refine hFsub fun m _ ↦ ?_
    rw [Metric.mem_ball]
    by_cases hmI : m ∈ I
    · simp only [h, h_fun, hmI, ↓reduceDIte]
      let i : Fin (n + 1) := e.symm ⟨m, hmI⟩
      have hei : (e i).val = m := congrArg Subtype.val (e.apply_symm_apply ⟨m, hmI⟩)
      have hdist_le : dist (h_cb i) (g.val m) ≤ 2 / (K : ℝ) := by
        rw [BoundedContinuousFunction.dist_le (by positivity)]
        intro x
        change dist (hI x i) (g.val m x) ≤ 2 / (K : ℝ)
        rw [Real.dist_eq, ← hei]
        exact hhI_dist_coord x i
      exact hdist_le.trans_lt (h2K.trans (half_lt_self hεpos))
    · simp [h, h_fun, hmI, hεpos]
  · let δ : ℝ := min δ₁ (3 / 16)
    have hδpos : 0 < δ := lt_min hδ₁pos (by norm_num)
    refine ⟨δ, hδpos, fun x ↦ ?_⟩
    have hdist_c₀ : δ ≤ dist (hI x) c₀ := by
      by_cases hnear : dist (gI x) c₀ ≤ 1 / 4
      · have hχ1 : χ (gI x) = 1 := centerCutoff_eq_one hnear
        have hhI_eq : hI x = s x := by
          dsimp only [hI]
          rw [hχ1, sub_self, zero_smul, zero_add, one_smul]
        rw [hhI_eq]
        have hsupp_card : {r : Fin R | φ r x ≠ 0}.ncard ≤ n + 1 :=
          (ncard_le_ncard (fun r hr ↦ hφ_supp r x hr) (toFinite _)).trans (hVord x)
        exact (min_le_left _ _).trans (hδ₁ (fun r ↦ φ r x) (fun r ↦ hφ_nonneg r x)
          (hφ_sum x) hsupp_card)
      · have hgt : 1 / 4 < dist (gI x) c₀ := not_le.1 hnear
        have hsmall : dist (gI x) (hI x) < 1 / 16 := by
          rw [dist_comm]
          exact (hhI_dist x).trans_lt (h2K.trans (by linarith))
        have htri : dist (gI x) c₀ ≤ dist (gI x) (hI x) + dist (hI x) c₀ := dist_triangle _ _ _
        exact (min_le_right _ _).trans (by linarith)
    have hnotlt : ¬dist (hI x) c₀ < δ := not_lt.2 hdist_c₀
    rw [dist_pi_lt_iff hδpos] at hnotlt
    push Not at hnotlt
    obtain ⟨i, hi⟩ := hnotlt
    refine ⟨(e i).val, (e i).property, ?_⟩
    have hval : h.val (e i).val x = hI x i := by
      simp only [h, h_fun, (e i).property, ↓reduceDIte]
      have : e.symm ⟨(e i).val, (e i).property⟩ = i := e.symm_apply_apply i
      rw [this]
      rfl
    rw [hval]
    simpa [Real.dist_eq, c₀] using hi

/-! ### Finite-dimensional regular second-countable spaces are countable-dimensional -/

/-- Every finite-dimensional second-countable regular space is countable-dimensional. -/
theorem finiteDimensional_secondCountable_regular_countableDimensional
    [FiniteDimensionalSpace X] [SecondCountableTopology X] [RegularSpace X] :
    CountableDimensionalSpace X := by
  classical
  by_cases hne : Nonempty X
  · have _ : NormalSpace X := NormalSpace.of_regularSpace_secondCountableTopology
    obtain ⟨n, hdim⟩ := FiniteDimensionalSpace.out (X := X)
    obtain ⟨A, C, hAC, hbas⟩ := exists_countable_basis_closed_pairs (X := X)
    have hM_closed : IsClosed (SepSeq A C) := isClosed_sepSeq A C
    have _ : IsCompletelyMetrizableSpace (SepSeq A C) := hM_closed.isCompletelyMetrizableSpace
    have _ : BaireSpace (SepSeq A C) := inferInstance
    have hM_ne : Nonempty (SepSeq A C) := (nonempty_sepSeq A C hAC).to_subtype
    let IdxSet := {I : Finset ℕ // I.card = n + 1}
    have hdense : Dense (⋂ I : IdxSet, AvoidCenter A C I.val) :=
      dense_iInter_of_isOpen (fun I ↦ isOpen_avoidCenter A C I.val)
        (fun I ↦ dense_avoidCenter hdim A C I.val I.property)
    obtain ⟨g, hg⟩ := hdense.nonempty
    let L : ℕ → Set X := fun m ↦ {x : X | g.val m x = 1 / 2}
    have hL_fin : ∀ x : X, {m : ℕ | x ∈ L m}.Finite := fun x ↦ by
      by_contra hinf
      obtain ⟨I, hIsub, hIcard⟩ := (Set.Infinite.exists_subset_card_eq hinf (n + 1))
      obtain ⟨δ, hδpos, hgx⟩ := mem_iInter.1 hg ⟨I, hIcard⟩
      obtain ⟨m, hmI, hmd⟩ := hgx x
      have hxm : g.val m x = 1 / 2 := hIsub hmI
      rw [hxm, sub_self, abs_zero] at hmd
      linarith
    let S : Finset ℕ → Set X := fun F ↦ {x : X | ∀ m, x ∈ L m ↔ m ∈ F}
    have hS_cov : (⋃ F : Finset ℕ, S F) = univ := eq_univ_of_forall fun x ↦ by
      refine mem_iUnion.2 ⟨(hL_fin x).toFinset, fun m ↦ ?_⟩
      exact (Set.Finite.mem_toFinset (hL_fin x)).symm
    have hS_zd : ∀ F : Finset ℕ, ZeroDimensionalSpace (S F) := fun F ↦ by
      rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
      refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x W hxW hWo ↦ ?_
      rw [isOpen_induced_iff] at hWo
      obtain ⟨U, hUo, rfl⟩ := hWo
      obtain ⟨m, hxmA, hmCU⟩ := hbas x.val U hUo hxW
      have hgx0 : g.val m x.val = 0 := (g.property m).2.1 x.val hxmA
      have hm_notF : m ∉ F := fun hmF ↦ by
        have hxmL : g.val m x.val = 1 / 2 := (x.property m).2 hmF
        linarith
      have hne_half : ∀ y : S F, g.val m y.val ≠ 1 / 2 := fun y hy ↦
        hm_notF ((y.property m).1 hy)
      let V : Set (S F) := {y : S F | g.val m y.val < 1 / 2}
      have hcont : Continuous (fun y : S F ↦ g.val m y.val) :=
        (g.val m).continuous.comp continuous_subtype_val
      have hVo : IsOpen V := isOpen_Iio.preimage hcont
      have hVc : IsClosed V := by
        have heq : V = {y : S F | g.val m y.val ≤ 1 / 2} := by
          ext y
          simp only [V, mem_ofPred_eq]
          exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne_half y)⟩
        rw [heq]
        exact isClosed_Iic.preimage hcont
      refine ⟨V, ⟨hVc, hVo⟩, ?_, fun y hyV ↦ ?_⟩
      · change g.val m x.val < 1 / 2
        linarith
      · refine hmCU fun hyC ↦ ?_
        have hy1 : g.val m y.val = 1 := (g.property m).2.2 y.val hyC
        have hylt : g.val m y.val < 1 / 2 := hyV
        linarith
    obtain ⟨enumF, henumF⟩ := exists_surjective_nat (Finset ℕ)
    refine ⟨fun k ↦ S (enumF k), ?_, fun k ↦ hS_zd (enumF k)⟩
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨F, hF⟩ := mem_iUnion.1 (hS_cov ▸ mem_univ x)
    obtain ⟨k, hk⟩ := henumF F
    exact mem_iUnion.2 ⟨k, hk ▸ hF⟩
  · have _ : IsEmpty X := not_nonempty_iff.1 hne
    exact countableDimensional_of_isEmpty

/-- Every second-countable regular space of covering dimension at most `1` is
countable-dimensional. -/
theorem dimAtMostOne_secondCountable_regular_countableDimensional
    [DimAtMostOneSpace X] [SecondCountableTopology X] [RegularSpace X] :
    CountableDimensionalSpace X := by
  have _ : FiniteDimensionalSpace X := dimAtMostOne_finiteDimensional
  exact finiteDimensional_secondCountable_regular_countableDimensional

end TopologyByExample.PolishSpaces
