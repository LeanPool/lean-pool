/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Ordinal.Arithmetic
import LeanPool.TopologyByExample.Spaces.CantorSet
import LeanPool.TopologyByExample.Spaces.ContinuumCube
import LeanPool.TopologyByExample.Spaces.OmegaOne
import LeanPool.TopologyByExample.Spaces.StoneCechNaturals
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
import LeanPool.TopologyByExample.Theorems.UltrafilterCardinalities

/-!
# Structural classes of Compact Hausdorff spaces

This file proves core ZFC implications for F-spaces, copies of `βℕ`, dyadic compacta,
Eberlein compacta, and Corson compacta:

* F-spaces and `βℕ`:
  `extremallyDisconnected_fSpace`, `finite_t1_fSpace`,
  `fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence`,
  `fSpace_compact_t2_infinite_containsBetaNat`,
  `containsBetaNat_not_cardinalityAtMostContinuum`,
  `containsBetaNat_t2_not_seqCompact`,
  `containsBetaNat_not_completelyNormal`,
  `containsBetaNat_not_countablyTight`.
* Dyadic compacta:
  `dyadic_compact`, `dyadic_t2`, `finite_t2_dyadic`, `compact_metrizable_dyadic`,
  `dyadic_ccc`, `dyadic_weightAtMostContinuum_separable`.
* Eberlein and Corson compacta:
  `eberleinCompact_corsonCompact`, `corsonCompact_compact`, `corsonCompact_t2`,
  `finite_t2_eberleinCompact`, `compact_metrizable_eberleinCompact`,
  `corsonCompact_frechetUrysohn`, `corsonCompact_separable_metrizable`,
  `eberleinCompact_ccc_metrizable`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u v

variable {X : Type u} [TopologicalSpace X]

/-! ### F-spaces and `βℕ` -/

/-- Every extremally disconnected space is an F-space: cozero sets are open, and disjoint open
sets in an extremally disconnected space have disjoint closures. -/
theorem extremallyDisconnected_fSpace [ExtremallyDisconnected X] : FSpace X := ⟨fun f g hdisj ↦ by
  have hfo : IsOpen {x : X | f x ≠ 0} := isOpen_ne_fun f.continuous continuous_const
  have hgo : IsOpen {x : X | g x ≠ 0} := isOpen_ne_fun g.continuous continuous_const
  have hcl_open : IsOpen (closure {x : X | f x ≠ 0}) :=
    ExtremallyDisconnected.open_closure _ hfo
  rw [disjoint_left]
  intro x hxf hxg
  have hmem : ∀ y, y ∈ closure {x : X | f x ≠ 0} ∩ {x : X | g x ≠ 0} → False := by
    rintro y ⟨h1, h2⟩
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 _ hgo h2
    exact (disjoint_left.1 hdisj) hz2 hz1
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxg _ hcl_open hxf
  exact hmem y ⟨hy1, hy2⟩⟩

/-- Every finite `T₁` space is an F-space (it is discrete, so every set is closed). -/
theorem finite_t1_fSpace [Finite X] [T1Space X] : FSpace X := ⟨fun f g hdisj ↦ by
  have : DiscreteTopology X := inferInstance
  simpa only [closure_eq_iff_isClosed.2 (isClosed_discrete _)] using hdisj⟩

/-- Helper: given a completely regular space, points `x n` inside pairwise disjoint open sets
`U n`, and a subset `A ⊆ ℕ`, there is a continuous real-valued function supported inside
`⋃ n ∈ A, U n` that is positive at every `x n` (`n ∈ A`). -/
private theorem exists_continuous_supported_in_disjoint [CompletelyRegularSpace X]
    {x : ℕ → X} {U : ℕ → Set X} (hUo : ∀ n, IsOpen (U n)) (hxU : ∀ n, x n ∈ U n)
    (hdisj : Pairwise fun m n ↦ Disjoint (U m) (U n)) (A : Set ℕ) :
    ∃ F : C(X, ℝ), {y : X | F y ≠ 0} ⊆ ⋃ n ∈ A, U n ∧ ∀ n ∈ A, F (x n) ≠ 0 := by
  classical
  have hsep : ∀ n : ℕ, ∃ g : C(X, ℝ), (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ g (x n) = 1 ∧
      ∀ y, y ∉ U n → g y = 0 := by
    intro n
    obtain ⟨f, hf, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen
      (x n) (U n) (hUo n) (hxU n)
    refine ⟨⟨fun y ↦ 1 - (f y : ℝ), continuous_const.sub (continuous_subtype_val.comp hf)⟩,
      fun y ↦ ⟨sub_nonneg.2 (f y).property.2, sub_le_self 1 (f y).property.1⟩, ?_, ?_⟩
    · change 1 - (f (x n) : ℝ) = 1
      rw [hfx]; simp
    · intro y hy
      change 1 - (f y : ℝ) = 0
      have h1 : f y = 1 := hfU hy
      rw [h1]; simp
  choose g hg_bd hgx hg0 using hsep
  let term : ℕ → X → ℝ := fun n y ↦ if n ∈ A then ((1 / 2 : ℝ) ^ n) * g n y else 0
  have hterm_cont : ∀ n, Continuous (term n) := fun n ↦ by
    dsimp only [term]
    split_ifs
    · exact continuous_const.mul (g n).continuous
    · exact continuous_const
  have hbound : ∀ (n : ℕ) (y : X), ‖term n y‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n y
    dsimp only [term]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (hg_bd n y).1]
      exact mul_le_of_le_one_right (by positivity) (hg_bd n y).2
    · rw [norm_zero]
      positivity
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_two
  have hF_cont : Continuous (fun y : X ↦ ∑' n : ℕ, term n y) :=
    continuous_tsum hterm_cont hsum hbound
  refine ⟨⟨fun y ↦ ∑' n : ℕ, term n y, hF_cont⟩, ?_, ?_⟩
  · intro y hy
    change (∑' n : ℕ, term n y) ≠ 0 at hy
    by_contra hnot
    have hall : ∀ n : ℕ, term n y = 0 := by
      intro n
      dsimp only [term]
      split_ifs with hnA
      · have hyU : y ∉ U n := fun hyU ↦ hnot (mem_iUnion₂.2 ⟨n, hnA, hyU⟩)
        rw [hg0 n y hyU, mul_zero]
      · rfl
    exact hy (by simp [hall])
  · intro n hnA
    change (∑' k : ℕ, term k (x n)) ≠ 0
    have heq : ∀ k : ℕ, term k (x n) = if k = n then (1 / 2 : ℝ) ^ n else 0 := by
      intro k
      by_cases hkn : k = n
      · subst hkn
        simp [term, hnA, hgx k]
      · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hkn h))]
        dsimp only [term]
        split_ifs
        · have hxnot : x n ∉ U k := fun hmem ↦
            (disjoint_left.1 (hdisj hkn)) hmem (hxU n)
          rw [hg0 k (x n) hxnot, mul_zero]
        · rfl
    rw [tsum_congr heq, tsum_ite_eq]
    positivity

/-- Every infinite Hausdorff space contains a sequence of points separated by pairwise disjoint
open sets. -/
private theorem exists_discrete_seq_of_infinite_t2 [T2Space X] [Infinite X] :
    ∃ (x : ℕ → X) (U : ℕ → Set X),
      (∀ n, IsOpen (U n)) ∧ (∀ n, x n ∈ U n) ∧
      Pairwise fun m n ↦ Disjoint (U m) (U n) := by
  classical
  have hsplit : ∀ V : Set X, IsOpen V → V.Infinite →
      ∃ (a : X) (U W : Set X), IsOpen U ∧ IsOpen W ∧ a ∈ U ∧ U ⊆ V ∧ W ⊆ V ∧
        Disjoint U W ∧ W.Infinite := by
    intro V hVo hVinf
    obtain ⟨p, hpV⟩ := hVinf.nonempty
    obtain ⟨q, hqV, hqp⟩ := (hVinf.sdiff (finite_singleton p)).nonempty
    have hpq : p ≠ q := fun h ↦ hqp (mem_singleton_iff.2 h.symm)
    obtain ⟨Up, Uq, hUpo, hUqo, hpUp, hqUq, hdisj⟩ := t2_separation hpq
    by_cases hinf : (V ∩ Uq).Infinite
    · exact ⟨p, V ∩ Up, V ∩ Uq, hVo.inter hUpo, hVo.inter hUqo, ⟨hpV, hpUp⟩,
        inter_subset_left, inter_subset_left,
        hdisj.mono inter_subset_right inter_subset_right, hinf⟩
    · have hfin : (V ∩ Uq).Finite := Set.not_infinite.1 hinf
      have hinf2 : (V \ (V ∩ Uq)).Infinite := hVinf.sdiff hfin
      -- `V ∩ Uq` is finite and `X` is `T₂`, so `V ∩ Uq` is closed in `X`, making
      -- `W := V \ (V ∩ Uq)` open, infinite, and disjoint from `V ∩ Uq`.
      have hWo : IsOpen (V \ (V ∩ Uq)) := hVo.sdiff hfin.isClosed
      exact ⟨q, V ∩ Uq, V \ (V ∩ Uq), hVo.inter hUqo, hWo, ⟨hqV, hqUq⟩,
        inter_subset_left, sdiff_subset, disjoint_sdiff_self_right, hinf2⟩
  let State := {p : (X × Set X) × Set X //
    IsOpen p.fst.snd ∧ IsOpen p.snd ∧ p.fst.fst ∈ p.fst.snd ∧
    Disjoint p.fst.snd p.snd ∧ p.snd.Infinite}
  have huniv : (Set.univ : Set X).Infinite := infinite_univ
  let init : State :=
    let h0 := hsplit Set.univ isOpen_univ huniv
    let a := Classical.choose h0
    let U := Classical.choose (Classical.choose_spec h0)
    let W := Classical.choose (Classical.choose_spec (Classical.choose_spec h0))
    let hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h0))
    ⟨((a, U), W), hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  let next : State → State := fun st ↦
    let h1 := hsplit st.val.snd st.property.2.1 st.property.2.2.2.2
    let a := Classical.choose h1
    let U := Classical.choose (Classical.choose_spec h1)
    let W := Classical.choose (Classical.choose_spec (Classical.choose_spec h1))
    let hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1))
    ⟨((a, U), W), hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  let seq : ℕ → State := Nat.rec init fun _ st ↦ next st
  have hsubW : ∀ n : ℕ, (seq (n + 1)).val.snd ⊆ (seq n).val.snd := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hsplit (seq n).val.snd (seq n).property.2.1 (seq n).property.2.2.2.2)))).2.2.2.2.1
  have hsubU : ∀ n : ℕ, (seq (n + 1)).val.fst.snd ⊆ (seq n).val.snd := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hsplit (seq n).val.snd (seq n).property.2.1 (seq n).property.2.2.2.2)))).2.2.2.1
  have hanti : ∀ {m n : ℕ}, m ≤ n → (seq n).val.snd ⊆ (seq m).val.snd := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (hsubW _).trans ih
  refine ⟨fun n ↦ (seq n).val.fst.fst, fun n ↦ (seq n).val.fst.snd,
    fun n ↦ (seq n).property.1, fun n ↦ (seq n).property.2.2.1, ?_⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hUsub : (seq n).val.fst.snd ⊆ (seq m).val.snd := by
      have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
      rw [← hn]
      exact (hsubU (n - 1)).trans (hanti (Nat.le_sub_one_of_lt hlt))
    exact (seq m).property.2.2.2.1.mono_right hUsub
  · have hUsub : (seq m).val.fst.snd ⊆ (seq n).val.snd := by
      have hm : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
      rw [← hm]
      exact (hsubU (m - 1)).trans (hanti (Nat.le_sub_one_of_lt hgt))
    exact (seq n).property.2.2.2.1.symm.mono_left hUsub

/-- No completely regular Hausdorff F-space has a nontrivial convergent sequence. -/
theorem fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence [hF : FSpace X]
    [CompletelyRegularSpace X] [T2Space X] : ¬ HasNontrivialConvergentSequence X := by
  classical
  rintro ⟨⟨f, x, hinj, hfx⟩⟩
  -- Shift past the at most one index where `f n = x`.
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, f n ≠ x := by
    by_cases hex : ∃ n₀ : ℕ, f n₀ = x
    · rcases hex with ⟨n₀, hn₀⟩
      exact ⟨n₀ + 1, fun n hn heq ↦ by have := hinj (heq.trans hn₀.symm); omega⟩
    · push Not at hex
      exact ⟨0, fun n _ ↦ hex n⟩
  let g : ℕ → X := fun n ↦ f (n + N₀)
  have hginj : Injective g := fun a b h ↦ by
    have := hinj h; omega
  have hgx : Tendsto g atTop (𝓝 x) := hfx.comp (tendsto_add_atTop_nat N₀)
  have hgne : ∀ n : ℕ, g n ≠ x := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  -- Build pairwise disjoint open sets `U n` around `g n` (also disjoint from a nhd of `x`!).
  have hstep : ∀ (n : ℕ) (S : Finset (Set X)), (∀ V ∈ S, x ∉ closure V ∧ g n ∉ closure V) →
      ∃ U : Set X, IsOpen U ∧ g n ∈ U ∧ x ∉ closure U ∧
        (∀ V ∈ S, Disjoint U V) ∧ ∀ k > n, g k ∉ closure U := by
    intro n S hS
    obtain ⟨U₁, W₁, hU₁o, hW₁o, hgnU₁, hxW₁, hdisj₁⟩ := t2_separation (hgne n)
    -- Only finitely many `k > n` lie in `W₁ᶜ`, and `g` is injective, so avoid them.
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hgx.eventually (hW₁o.mem_nhds hxW₁))
    let F : Finset X := ((Finset.range M).filter (fun k ↦ n < k)).image g
    have hgnF : g n ∉ (F : Set X) := by
      simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      rintro ⟨k, ⟨_, hnk⟩, hgk⟩
      have := hginj hgk; omega
    -- Avoid `closure V` for `V ∈ S` and finite `F` (both closed, not containing `g n`).
    let bad : Set X := (⋃ V ∈ S, closure V) ∪ (F : Set X)
    have hbad_closed : IsClosed bad :=
      (S.finite_toSet.isClosed_biUnion fun V _ ↦ isClosed_closure).union F.finite_toSet.isClosed
    have hgn_not_bad : g n ∉ bad := by
      rintro (hV | hFmem)
      · rcases mem_iUnion₂.1 hV with ⟨V, hVS, hmem⟩
        exact (hS V hVS).2 hmem
      · exact hgnF hFmem
    have hopen : IsOpen (U₁ \ bad) := hU₁o.sdiff hbad_closed
    obtain ⟨K, hKnhds, hKc, hKsub⟩ :=
      exists_mem_nhds_isClosed_subset (hopen.mem_nhds ⟨hgnU₁, hgn_not_bad⟩)
    obtain ⟨U, hUK, hUo, hgnU⟩ := mem_nhds_iff.1 hKnhds
    have hclU : closure U ⊆ U₁ \ bad := (closure_minimal hUK hKc).trans hKsub
    refine ⟨U, hUo, hgnU, ?_, ?_, ?_⟩
    · intro hxcl
      exact (disjoint_left.1 hdisj₁) (hclU hxcl).1 hxW₁
    · intro V hVS
      rw [disjoint_left]
      intro y hyU hyV
      exact (hclU (subset_closure hyU)).2 (Or.inl (mem_iUnion₂.2 ⟨V, hVS, subset_closure hyV⟩))
    · intro k hk hgkcl
      by_cases hkM : k < M
      · exact (hclU hgkcl).2 (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hkM, hk⟩, rfl⟩)))
      · exact (disjoint_left.1 hdisj₁) (hclU hgkcl).1 (hM k (le_of_not_gt hkM))
  -- Inductively choose `U n` via `Nat.rec` on `Fin n → Set X`.
  let Valid : (n : ℕ) → Type u := fun n ↦
    {L : Fin n → Set X //
      (∀ i : Fin n, IsOpen (L i) ∧ g i.val ∈ L i ∧
        x ∉ closure (L i) ∧ ∀ k > i.val, g k ∉ closure (L i)) ∧
      (∀ i j : Fin n, i ≠ j → Disjoint (L i) (L j))}
  let extendValid : ∀ (n : ℕ), Valid n → Valid (n + 1) := fun n prev ↦
    let S : Finset (Set X) := Finset.univ.image prev.val
    have hS : ∀ V ∈ S, x ∉ closure V ∧ g n ∉ closure V := by
      intro V hVS
      rcases Finset.mem_image.1 hVS with ⟨i, _, rfl⟩
      exact ⟨(prev.property.1 i).2.2.1, (prev.property.1 i).2.2.2 n i.isLt⟩
    let h1 := hstep n S hS
    let U := Classical.choose h1
    let hU := Classical.choose_spec h1
    ⟨Fin.snoc prev.val U,
      ⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.2⟩)
        (fun j ↦ by simpa [Fin.snoc_castSucc] using prev.property.1 j) i,
      fun i j ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun j' _ ↦ ?_) j
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using
            hU.2.2.2.1 (prev.val j') (Finset.mem_image.2 ⟨j', Finset.mem_univ j', rfl⟩)
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
          · simpa [Fin.snoc_last, Fin.snoc_castSucc] using
              (hU.2.2.2.1 (prev.val i') (Finset.mem_image.2 ⟨i', Finset.mem_univ i', rfl⟩)).symm
          · have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
            simpa [Fin.snoc_castSucc] using prev.property.2 i' j' hne⟩⟩
  let buildU : ∀ n : ℕ, Valid n := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i _ _ ↦ i.elim0⟩ extendValid
  let U : ℕ → Set X := fun n ↦ (buildU (n + 1)).val (Fin.last n)
  have hU_eq : ∀ {m n : ℕ} (hmn : n < m), (buildU m).val ⟨n, hmn⟩ = U n := by
    intro m
    induction m with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro n hnk
      by_cases hlt : n < k
      · have hcast : (⟨n, hnk⟩ : Fin (k + 1)) = Fin.castSucc ⟨n, hlt⟩ := rfl
        rw [hcast]
        change (extendValid k (buildU k)).val (Fin.castSucc ⟨n, hlt⟩) = U n
        dsimp only [extendValid]
        rw [Fin.snoc_castSucc]
        exact ih hlt
      · have heq : n = k := by omega
        subst heq
        rfl
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ ((buildU (n + 1)).property.1 (Fin.last n)).1
  have hgnU : ∀ n, g n ∈ U n := fun n ↦ ((buildU (n + 1)).property.1 (Fin.last n)).2.1
  have hUdisj : Pairwise fun m n ↦ Disjoint (U m) (U n) := by
    intro m n hmn
    let N := max m n + 1
    have h1 := hU_eq (m := N) (n := m) (by omega)
    have h2 := hU_eq (m := N) (n := n) (by omega)
    rw [← h1, ← h2]
    exact (buildU N).property.2 ⟨m, by omega⟩ ⟨n, by omega⟩ (fun h ↦ hmn (congrArg Fin.val h))
  let Even : Set ℕ := {n | Even n}
  let Odd : Set ℕ := {n | Odd n}
  obtain ⟨F₁, hF₁sub, hF₁pos⟩ :=
    exists_continuous_supported_in_disjoint hUo hgnU hUdisj Even
  obtain ⟨F₂, hF₂sub, hF₂pos⟩ :=
    exists_continuous_supported_in_disjoint hUo hgnU hUdisj Odd
  have hdisjF : Disjoint {y | F₁ y ≠ 0} {y | F₂ y ≠ 0} := by
    rw [disjoint_left]
    intro y hy₁ hy₂
    rcases mem_iUnion₂.1 (hF₁sub hy₁) with ⟨m, hmE, hym⟩
    rcases mem_iUnion₂.1 (hF₂sub hy₂) with ⟨n, hnO, hyn⟩
    have hmn : m ≠ n := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hnO) hmE
    exact (disjoint_left.1 (hUdisj hmn)) hym hyn
  have hcl_disj := hF.out F₁ F₂ hdisjF
  have hx1 : x ∈ closure {y | F₁ y ≠ 0} := by
    have hsub : Tendsto (fun k ↦ g (2 * k)) atTop (𝓝 x) :=
      hgx.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    exact isClosed_closure.mem_of_tendsto hsub
      (Eventually.of_forall fun k ↦ subset_closure (hF₁pos (2 * k) ⟨k, by omega⟩))
  have hx2 : x ∈ closure {y | F₂ y ≠ 0} := by
    have hsub : Tendsto (fun k ↦ g (2 * k + 1)) atTop (𝓝 x) :=
      hgx.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    exact isClosed_closure.mem_of_tendsto hsub
      (Eventually.of_forall fun k ↦ subset_closure (hF₂pos (2 * k + 1) ⟨k, rfl⟩))
  exact (disjoint_left.1 hcl_disj) hx1 hx2

/-- **Gillman–Jerison**: every infinite compact Hausdorff F-space contains a copy of `βℕ`. -/
theorem fSpace_compact_t2_infinite_containsBetaNat [hF : FSpace X] [CompactSpace X] [T2Space X]
    (hinf : ¬ Finite X) : ContainsBetaNat X := ⟨by
  have : Infinite X := not_finite_iff_infinite.1 hinf
  obtain ⟨x, U, hUo, hxU, hUdisj⟩ := exists_discrete_seq_of_infinite_t2 (X := X)
  let βx : Ultrafilter ℕ → X := Ultrafilter.extend x
  have hcont : Continuous βx := continuous_ultrafilter_extend x
  have hinj : Injective βx := by
    intro p q hpq
    by_contra hne
    obtain ⟨A, hAp, hAq⟩ : ∃ A : Set ℕ, A ∈ p ∧ Aᶜ ∈ q := by
      by_contra hall
      push Not at hall
      apply hne
      ext A
      constructor
      · intro hAp
        exact Ultrafilter.compl_notMem_iff.1 (hall A hAp)
      · intro hAq
        by_contra hAnp
        have hAcp : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 hAnp
        have hAccq : Aᶜᶜ ∉ q := hall Aᶜ hAcp
        rw [compl_compl] at hAccq
        exact hAccq hAq
    obtain ⟨F₁, hF₁sub, hF₁pos⟩ := exists_continuous_supported_in_disjoint hUo hxU hUdisj A
    obtain ⟨F₂, hF₂sub, hF₂pos⟩ := exists_continuous_supported_in_disjoint hUo hxU hUdisj Aᶜ
    have hdisjF : Disjoint {y | F₁ y ≠ 0} {y | F₂ y ≠ 0} := by
      rw [disjoint_left]
      intro y hy₁ hy₂
      rcases mem_iUnion₂.1 (hF₁sub hy₁) with ⟨m, hmA, hym⟩
      rcases mem_iUnion₂.1 (hF₂sub hy₂) with ⟨n, hnAc, hyn⟩
      have hmn : m ≠ n := fun h ↦ hnAc (h ▸ hmA)
      exact (disjoint_left.1 (hUdisj hmn)) hym hyn
    have hcl_disj := hF.out F₁ F₂ hdisjF
    have hp_cl : βx p ∈ closure {y | F₁ y ≠ 0} := by
      have hp_mem : p ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' A) := by
        rw [mem_closure_iff_nhds]
        intro W hW
        obtain ⟨_, ⟨B, rfl⟩, hBp, hBW⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.1 hW
        obtain ⟨n, hnB, hnA⟩ := Ultrafilter.nonempty_of_mem (inter_mem hBp hAp)
        exact ⟨pure n, hBW (by simpa using hnB), mem_image_of_mem _ hnA⟩
      have himg := image_closure_subset_closure_image hcont (mem_image_of_mem βx hp_mem)
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨n, hnA, rfl⟩, rfl⟩
      have hext : βx (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      exact hF₁pos n hnA
    have hq_cl : βx q ∈ closure {y | F₂ y ≠ 0} := by
      have hq_mem : q ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' Aᶜ) := by
        rw [mem_closure_iff_nhds]
        intro W hW
        obtain ⟨_, ⟨B, rfl⟩, hBq, hBW⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.1 hW
        obtain ⟨n, hnB, hnAc⟩ := Ultrafilter.nonempty_of_mem (inter_mem hBq hAq)
        exact ⟨pure n, hBW (by simpa using hnB), mem_image_of_mem _ hnAc⟩
      have himg := image_closure_subset_closure_image hcont (mem_image_of_mem βx hq_mem)
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨n, hnAc, rfl⟩, rfl⟩
      have hext : βx (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      exact hF₂pos n hnAc
    exact (disjoint_left.1 hcl_disj) hp_cl (hpq ▸ hq_cl)
  exact ⟨βx, (hcont.isClosedEmbedding hinj).isEmbedding⟩⟩

/-- No space of cardinality at most `𝔠` contains a copy of `βℕ`. -/
theorem containsBetaNat_not_cardinalityAtMostContinuum [h : ContainsBetaNat X] :
    ¬ Cardinal.mk X ≤ Cardinal.continuum := by
  rcases h.out with ⟨f, hf⟩
  intro hle
  have h1 : Cardinal.lift.{u} (Cardinal.mk (Ultrafilter ℕ)) ≤ Cardinal.lift.{0} (Cardinal.mk X) :=
    Cardinal.lift_mk_le'.2 ⟨⟨f, hf.injective⟩⟩
  have h2 : Cardinal.lift.{0} (Cardinal.mk X) ≤
      Cardinal.lift.{0} (Cardinal.continuum : Cardinal.{u}) := Cardinal.lift_le.{0}.2 hle
  have h3 := h1.trans h2
  rw [UltrafilterCardinalities.stoneCech, Cardinal.lift_power, Cardinal.lift_ofNat,
    Cardinal.lift_continuum, Cardinal.lift_continuum] at h3
  exact not_lt_of_ge h3 (Cardinal.cantor Cardinal.continuum)

/-- No sequentially compact Hausdorff space contains a copy of `βℕ`. -/
theorem containsBetaNat_t2_not_seqCompact [h : ContainsBetaNat X] [T2Space X] :
    ¬ SeqCompactSpace X := by
  rcases h.out with ⟨f, hf⟩
  intro hseq
  have hclosed_range : IsClosed (f '' Set.univ) := (isCompact_univ.image hf.continuous).isClosed
  have : SeqCompactSpace (Ultrafilter ℕ) := by
    rw [seqCompactSpace_iff]
    intro u _
    obtain ⟨y, -, φ, hφ, hy⟩ := hseq.isSeqCompact_univ (x := f ∘ u) (fun _ ↦ mem_univ _)
    have hyr : y ∈ f '' Set.univ :=
      hclosed_range.mem_of_tendsto hy (Eventually.of_forall fun k ↦ ⟨u (φ k), trivial, rfl⟩)
    rcases hyr with ⟨p, -, rfl⟩
    exact ⟨p, mem_univ p, φ, hφ, hf.tendsto_nhds_iff.2 hy⟩
  exact StoneCechNaturals.not_seqCompactSpace this

/-- No completely normal space contains a copy of `βℕ`. -/
theorem containsBetaNat_not_completelyNormal [h : ContainsBetaNat X] :
    ¬ CompletelyNormalSpace X := by
  rcases h.out with ⟨f, hf⟩
  intro hcn
  have : CompletelyNormalSpace (Ultrafilter ℕ) := by
    refine ⟨fun s t hst hts ↦ ?_⟩
    have h1 : Disjoint (closure (f '' s)) (f '' t) := by
      rw [disjoint_left]
      rintro _ hx ⟨a, hat, rfl⟩
      have ha : a ∈ closure s := by
        rw [hf.closure_eq_preimage_closure_image]
        exact hx
      exact (disjoint_left.1 hst) ha hat
    have h2 : Disjoint (f '' s) (closure (f '' t)) := by
      rw [disjoint_left]
      rintro _ ⟨a, has, rfl⟩ hx
      have ha : a ∈ closure t := by
        rw [hf.closure_eq_preimage_closure_image]
        exact hx
      exact (disjoint_left.1 hts) has ha
    have hsep : Disjoint (𝓝ˢ (f '' s)) (𝓝ˢ (f '' t)) := hcn.completely_normal h1 h2
    rcases Filter.disjoint_iff.1 hsep with ⟨U, hU, V, hV, hUV⟩
    refine Filter.disjoint_iff.2 ⟨f ⁻¹' U, ?_, f ⁻¹' V, ?_, ?_⟩
    · exact mem_nhdsSet_iff_forall.2 fun a ha ↦
        hf.continuous.continuousAt (mem_nhdsSet_iff_forall.1 hU (f a) (mem_image_of_mem f ha))
    · exact mem_nhdsSet_iff_forall.2 fun a ha ↦
        hf.continuous.continuousAt (mem_nhdsSet_iff_forall.1 hV (f a) (mem_image_of_mem f ha))
    · exact hUV.preimage f
  exact StoneCechNaturals.not_completelyNormalSpace this

/-- Every countable filter base of infinite subsets of `ℕ` (closed under finite intersections
staying infinite) admits an infinite pseudo-intersection. -/
private theorem exists_pseudo_intersection_nat {C : Set (Set ℕ)} (hCc : C.Countable)
    (hCne : C.Nonempty)
    (hfin : ∀ F : Finset (Set ℕ), (F : Set (Set ℕ)) ⊆ C → (⋂ s ∈ F, s).Infinite) :
    ∃ T : Set ℕ, T.Infinite ∧ ∀ s ∈ C, (T \ s).Finite := by
  classical
  have : Countable C := hCc.to_subtype
  have : Nonempty C := hCne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat C
  have hinf_n : ∀ n : ℕ, (⋂ k ≤ n, (enum k).val).Infinite := by
    intro n
    let F : Finset (Set ℕ) := (Finset.range (n + 1)).image fun k ↦ (enum k).val
    have hFC : (F : Set (Set ℕ)) ⊆ C := by
      rintro _ h
      rcases Finset.mem_image.1 (Finset.mem_coe.1 h) with ⟨k, _, rfl⟩
      exact (enum k).property
    have hEq : (⋂ s ∈ F, s) = ⋂ k ≤ n, (enum k).val := by
      ext m
      simp only [F, mem_iInter, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h k hk
        exact h (enum k).val ⟨k, Nat.lt_succ_of_le hk, rfl⟩
      · rintro h _ ⟨k, hk, rfl⟩
        exact h k (Nat.lt_succ_iff.1 hk)
    rw [← hEq]
    exact hfin F hFC
  have hpick : ∀ (n m : ℕ), ∃ x > m, ∀ k ≤ n, x ∈ (enum k).val := fun n m ↦ by
    obtain ⟨x, hx, hgt⟩ := ((hinf_n n).sdiff (finite_le_nat m)).nonempty
    exact ⟨x, lt_of_not_ge fun hle ↦ hgt hle, mem_iInter₂.1 hx⟩
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0)) fun n prev ↦
    Classical.choose (hpick (n + 1) prev)
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hpick (n + 1) (seq n))).1
  have hseq_mem : ∀ n k, k ≤ n → seq n ∈ (enum k).val := by
    intro n k hkn
    cases n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      exact (Classical.choose_spec (hpick 0 0)).2 0 le_rfl
    | succ m =>
      exact (Classical.choose_spec (hpick (m + 1) (seq m))).2 k hkn
  refine ⟨range seq, infinite_range_of_injective hseq_mono.injective, fun s hsC ↦ ?_⟩
  obtain ⟨k, hk⟩ := henum ⟨s, hsC⟩
  have hsub : range seq \ s ⊆ seq '' (Iio k) := by
    rintro _ ⟨⟨n, rfl⟩, hns⟩
    by_cases hkn : k ≤ n
    · exfalso
      have hmem := hseq_mem n k hkn
      rw [congrArg Subtype.val hk] at hmem
      exact hns hmem
    · exact ⟨n, lt_of_not_ge hkn, rfl⟩
  exact ((finite_lt_nat k).image seq).subset hsub

/-- Every infinite subset of `ℕ` splits into two disjoint infinite subsets. -/
private theorem exists_infinite_split_nat {S : Set ℕ} (hS : S.Infinite) :
    ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧ (S \ T).Infinite := by
  let e := Nat.nth (· ∈ S)
  have he_inj : Injective e := (Nat.nth_strictMono hS).injective
  have he_mem : ∀ k, e k ∈ S := Nat.nth_mem_of_infinite hS
  let T : Set ℕ := range fun k ↦ e (2 * k)
  have h2_inj : Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
  have h21_inj : Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp only at h; omega
  refine ⟨T, ?_, infinite_range_of_injective (he_inj.comp h2_inj), ?_⟩
  · rintro _ ⟨k, rfl⟩; exact he_mem (2 * k)
  · refine (infinite_range_of_injective (he_inj.comp h21_inj)).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨he_mem (2 * k + 1), ?_⟩
    rintro ⟨j, hj⟩
    have : 2 * j = 2 * k + 1 := he_inj hj
    omega

/-- `βℕ` does not have countable tightness: a strictly `⊆*`-decreasing `ω₁`-chain of infinite
subsets of `ℕ` yields a free sequence of length `ω₁` in `βℕ \ ℕ` whose accumulation point lies in
no closure of a countable subset. -/
theorem not_countablyTight_ultrafilter_nat : ¬ CountablyTightSpace (Ultrafilter ℕ) := by
  classical
  let succΩ : OmegaOne → OmegaOne := fun α ↦
    wellFounded_lt.min {γ : OmegaOne | α < γ} (exists_gt α)
  have hsucc_gt : ∀ α : OmegaOne, α < succΩ α := fun α ↦
    wellFounded_lt.min_mem {γ : OmegaOne | α < γ} (exists_gt α)
  have hsucc_le : ∀ {α γ : OmegaOne}, α < γ → succΩ α ≤ γ := fun {α γ} hlt ↦
    le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min {δ : OmegaOne | α < δ} hlt h
  let botΩ : OmegaOne := wellFounded_lt.min Set.univ (Set.univ_nonempty)
  have hbot_le : ∀ α : OmegaOne, botΩ ≤ α := fun α ↦
    le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min Set.univ trivial h
  let tower : OmegaOne → Set ℕ :=
    WellFounded.fix (wellFounded_lt (α := OmegaOne)) fun α rec ↦
      if h0 : α = botΩ then Set.univ
      else if hsucc : ∃ β, α = succΩ β then
        let β := Classical.choose hsucc
        have hβα : β < α := (Classical.choose_spec hsucc) ▸ hsucc_gt β
        let S := rec β hβα
        if hSinf : S.Infinite then Classical.choose (exists_infinite_split_nat hSinf) else Set.univ
      else
        let C : Set (Set ℕ) := range fun β : Set.Iio α ↦ rec β.val β.property
        if hok : C.Countable ∧ C.Nonempty ∧
            (∀ F : Finset (Set ℕ), (F : Set (Set ℕ)) ⊆ C → (⋂ s ∈ F, s).Infinite) then
          Classical.choose (exists_pseudo_intersection_nat hok.1 hok.2.1 hok.2.2)
        else Set.univ
  have htower_props : ∀ α : OmegaOne,
      (tower α).Infinite ∧ ∀ β < α, (tower α \ tower β).Finite ∧ (tower β \ tower α).Infinite := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      by_cases h0 : α = botΩ
      · subst h0
        have heq : tower botΩ = Set.univ := by
          dsimp only [tower]
          rw [WellFounded.fix_eq]
          simp
        rw [heq]
        exact ⟨infinite_univ, fun β hβ ↦ False.elim (not_lt_of_ge (hbot_le β) hβ)⟩
      · by_cases hsucc : ∃ β, α = succΩ β
        · let β₀ := Classical.choose hsucc
          have hαeq : α = succΩ β₀ := Classical.choose_spec hsucc
          have hβ₀lt : β₀ < α := hαeq ▸ hsucc_gt β₀
          have hβ₀_ih := ih β₀ hβ₀lt
          have hstep_eq : tower α = Classical.choose (exists_infinite_split_nat hβ₀_ih.1) := by
            dsimp only [tower]
            rw [WellFounded.fix_eq, dite_eq_right_of_eq_false (eq_false h0),
              dite_eq_left_of_eq_true (eq_true hsucc)]
            exact dite_eq_left_of_eq_true (eq_true hβ₀_ih.1)
          have hspec := Classical.choose_spec (exists_infinite_split_nat hβ₀_ih.1)
          rw [← hstep_eq] at hspec
          refine ⟨hspec.2.1, fun γ hγ ↦ ?_⟩
          have hγle : γ ≤ β₀ := by
            by_contra hgt
            exact not_lt_of_ge (hsucc_le (lt_of_not_ge hgt)) (hαeq ▸ hγ)
          rcases lt_or_eq_of_le hγle with hγlt | rfl
          · have hγβ := hβ₀_ih.2 γ hγlt
            refine ⟨(hγβ.1).subset (sdiff_subset_sdiff hspec.1 Subset.rfl), ?_⟩
            exact hγβ.2.mono (sdiff_subset_sdiff Subset.rfl hspec.1)
          · refine ⟨by rw [sdiff_eq_empty.2 hspec.1]; exact finite_empty, hspec.2.2⟩
        · let C : Set (Set ℕ) := range fun β : Set.Iio α ↦ tower β.val
          have hCc : C.Countable := by
            have : Countable (Set.Iio α) := (OmegaOne.countable_Iio α).to_subtype
            exact countable_range _
          have hCne : C.Nonempty :=
            ⟨tower botΩ, ⟨⟨botΩ, lt_of_le_of_ne (hbot_le α) (Ne.symm h0)⟩, rfl⟩⟩
          have hfin : ∀ F : Finset (Set ℕ), (F : Set (Set ℕ)) ⊆ C → (⋂ s ∈ F, s).Infinite := by
            intro F hFC
            by_cases hFe : F = ∅
            · subst hFe; simpa using infinite_univ
            · have hchoose : ∀ s : F, ∃ β : Set.Iio α, tower β.val = s.val := fun s ↦ hFC s.property
              choose idx hidx using hchoose
              let G : Finset (Set.Iio α) := Finset.univ.image idx
              have hGne : G.Nonempty := by
                obtain ⟨s, hs⟩ := (Finset.nonempty_iff_ne_empty.symm).1 hFe
                exact ⟨idx ⟨s, hs⟩, Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩⟩
              let m := G.max' hGne
              have hm_inf : (tower m.val).Infinite := (ih m.val m.property).1
              have hdiff_fin : (tower m.val \ ⋂ s ∈ F, s).Finite := by
                have hsub : tower m.val \ ⋂ s ∈ F, s ⊆ ⋃ s ∈ F, (tower m.val \ s) := by
                  intro x ⟨hxm, hxn⟩
                  simp only [mem_iInter] at hxn
                  push Not at hxn
                  rcases hxn with ⟨s, hsF, hxs⟩
                  exact mem_iUnion₂.2 ⟨s, hsF, hxm, hxs⟩
                refine (F.finite_toSet.biUnion fun s hsF ↦ ?_).subset hsub
                let β := idx ⟨s, hsF⟩
                have hβm : β ≤ m := Finset.le_max' G β
                  (Finset.mem_image.2 ⟨⟨s, hsF⟩, Finset.mem_univ _, rfl⟩)
                have hEqs : s = tower β.val := (hidx ⟨s, hsF⟩).symm
                rw [hEqs]
                rcases lt_or_eq_of_le hβm with hβlt | hβeq
                · exact ((ih m.val m.property).2 β.val hβlt).1
                · rw [hβeq, Set.sdiff_self]; exact finite_empty
              have hsub2 : tower m.val \ (tower m.val \ ⋂ s ∈ F, s) ⊆ ⋂ s ∈ F, s := by
                intro x ⟨h1, h2⟩
                by_contra h3
                exact h2 ⟨h1, h3⟩
              exact (hm_inf.sdiff hdiff_fin).mono hsub2
          have hlim_eq :
              tower α = Classical.choose (exists_pseudo_intersection_nat hCc hCne hfin) := by
            have hok : C.Countable ∧ C.Nonempty ∧
                (∀ F : Finset (Set ℕ), (F : Set (Set ℕ)) ⊆ C → (⋂ s ∈ F, s).Infinite) :=
              ⟨hCc, hCne, hfin⟩
            dsimp only [tower]
            rw [WellFounded.fix_eq, dite_eq_right_of_eq_false (eq_false h0),
              dite_eq_right_of_eq_false (eq_false hsucc)]
            exact dite_eq_left_of_eq_true (eq_true hok)
          have hspec := Classical.choose_spec (exists_pseudo_intersection_nat hCc hCne hfin)
          rw [← hlim_eq] at hspec
          refine ⟨hspec.1, fun γ hγ ↦ ?_⟩
          have hγ_fin : (tower α \ tower γ).Finite := hspec.2 (tower γ) ⟨⟨γ, hγ⟩, rfl⟩
          have hγsucc_lt : succΩ γ < α := by
            rcases lt_or_eq_of_le (hsucc_le hγ) with h1 | h2
            · exact h1
            · exact False.elim (hsucc ⟨γ, h2.symm⟩)
          have hγ1 := (ih (succΩ γ) hγsucc_lt).2 γ (hsucc_gt γ)
          have hα_sγ : (tower α \ tower (succΩ γ)).Finite :=
            hspec.2 (tower (succΩ γ)) ⟨⟨succΩ γ, hγsucc_lt⟩, rfl⟩
          have hsub_inf : (tower γ \ tower (succΩ γ)) \ (tower α \ tower (succΩ γ)) ⊆
              tower γ \ tower α := by
            intro n ⟨⟨hnγ, hnsγ⟩, hnot⟩
            exact ⟨hnγ, fun hnα ↦ hnot ⟨hnα, hnsγ⟩⟩
          exact ⟨hγ_fin, (hγ1.2.sdiff hα_sγ).mono hsub_inf⟩
  have hu_ex : ∀ α : OmegaOne, ∃ u : Ultrafilter ℕ,
      (u : Filter ℕ) ≤ cofinite ∧ (tower α \ tower (succΩ α)) ∈ u := by
    intro α
    have hinf := ((htower_props (succΩ α)).2 α (hsucc_gt α)).2
    have := hinf.cofinite_inf_principal_neBot
    exact ⟨Ultrafilter.of (cofinite ⊓ 𝓟 (tower α \ tower (succΩ α))),
      (Ultrafilter.of_le _).trans inf_le_left,
      Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))⟩
  choose u hu_free hu_mem using hu_ex
  let K : OmegaOne → Set (Ultrafilter ℕ) :=
    fun β ↦ closure {v : Ultrafilter ℕ | ∃ γ : OmegaOne, β ≤ γ ∧ v = u γ}
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K (fun β₁ β₂ ↦ ⟨max β₁ β₂,
      closure_mono fun v ⟨γ, hγ, hv⟩ ↦ ⟨γ, le_trans (le_max_left _ _) hγ, hv⟩,
      closure_mono fun v ⟨γ, hγ, hv⟩ ↦ ⟨γ, le_trans (le_max_right _ _) hγ, hv⟩⟩)
    (fun β ↦ ⟨u β, subset_closure ⟨β, le_rfl, rfl⟩⟩)
    (fun β ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  intro hct
  have hp_cl : p ∈ closure (range u) := by
    have hp0 : p ∈ K botΩ := mem_iInter.1 hp botΩ
    exact closure_mono (s := {v : Ultrafilter ℕ | ∃ γ : OmegaOne, botΩ ≤ γ ∧ v = u γ})
      (t := range u) (fun v ⟨γ, _, hv⟩ ↦ ⟨γ, hv.symm⟩) hp0
  obtain ⟨C, hCu, hCc, hpC⟩ := hct.out (range u) p hp_cl
  have hpre : ∀ c : C, ∃ α : OmegaOne, u α = c.val := fun c ↦ hCu c.property
  choose idx hidx using hpre
  have hbound : ∃ β : OmegaOne, ∀ c : C, idx c < β := by
    have : Countable C := hCc.to_subtype
    obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range idx)
    exact ⟨succΩ m, fun c ↦ lt_of_le_of_lt (hm ⟨c, rfl⟩) (hsucc_gt m)⟩
  obtain ⟨β, hβ⟩ := hbound
  have hbasic_cl : IsClosed {v : Ultrafilter ℕ | tower β ∈ v} := by
    have hEq : {v : Ultrafilter ℕ | tower β ∈ v} = {v : Ultrafilter ℕ | (tower β)ᶜ ∈ v}ᶜ := by
      ext v; simp [Ultrafilter.compl_mem_iff_notMem]
    rw [hEq]
    exact (ultrafilter_isOpen_basic _).isClosed_compl
  have hp_in : tower β ∈ p := by
    have hpβ : p ∈ K β := mem_iInter.1 hp β
    have hsub : {v : Ultrafilter ℕ | ∃ γ : OmegaOne, β ≤ γ ∧ v = u γ} ⊆
        {v : Ultrafilter ℕ | tower β ∈ v} := by
      rintro _ ⟨γ, hβγ, rfl⟩
      have h1 : tower γ ∈ u γ := mem_of_superset (hu_mem γ) sdiff_subset
      rcases lt_or_eq_of_le hβγ with hlt | rfl
      · have hfin := ((htower_props γ).2 β hlt).1
        have hcompl : (tower γ \ tower β)ᶜ ∈ u γ := hu_free γ hfin.compl_mem_cofinite
        exact mem_of_superset (inter_mem h1 hcompl) fun n ⟨hng, hnc⟩ ↦ by
          by_contra hnb; exact hnc ⟨hng, hnb⟩
      · exact h1
    exact closure_minimal hsub hbasic_cl hpβ
  have hC_disj : Disjoint C {v : Ultrafilter ℕ | tower β ∈ v} := by
    rw [disjoint_left]
    intro v hvC hvβ
    let c : C := ⟨v, hvC⟩
    have hsucc_le_β : succΩ (idx c) ≤ β := hsucc_le (hβ c)
    have hv_eq : v = u (idx c) := (hidx c).symm
    rw [hv_eq] at hvβ
    have hdiff_mem : tower (idx c) \ tower (succΩ (idx c)) ∈ u (idx c) := hu_mem (idx c)
    have hfin : (tower β \ tower (succΩ (idx c))).Finite := by
      rcases lt_or_eq_of_le hsucc_le_β with h1 | h2
      · exact ((htower_props β).2 (succΩ (idx c)) h1).1
      · rw [h2, Set.sdiff_self]; exact finite_empty
    have hcompl : (tower β \ tower (succΩ (idx c)))ᶜ ∈ u (idx c) :=
      hu_free (idx c) hfin.compl_mem_cofinite
    obtain ⟨n, ⟨hnβ, ⟨_, hns⟩⟩, hnc⟩ :=
      Ultrafilter.nonempty_of_mem (inter_mem (inter_mem hvβ hdiff_mem) hcompl)
    exact hnc ⟨hnβ, hns⟩
  obtain ⟨v, hv1, hv2⟩ :=
    mem_closure_iff.1 hpC {v : Ultrafilter ℕ | tower β ∈ v} (ultrafilter_isOpen_basic _) hp_in
  exact (disjoint_left.1 hC_disj) hv2 hv1

/-- No countably tight space contains a copy of `βℕ`. -/
theorem containsBetaNat_not_countablyTight [h : ContainsBetaNat X] :
    ¬ CountablyTightSpace X := by
  rcases h.out with ⟨f, hf⟩
  intro hct
  apply not_countablyTight_ultrafilter_nat
  refine ⟨fun A p hp ↦ ?_⟩
  have hp' : f p ∈ closure (f '' A) :=
    image_closure_subset_closure_image hf.continuous (mem_image_of_mem f hp)
  obtain ⟨C, hCA, hCc, hmem⟩ := hct.out (f '' A) (f p) hp'
  refine ⟨f ⁻¹' C, ?_, hCc.preimage hf.injective, ?_⟩
  · intro a ha
    rcases hCA ha with ⟨b, hbA, hba⟩
    exact (hf.injective hba) ▸ hbA
  · rw [hf.closure_eq_preimage_closure_image]
    have hEq : f '' (f ⁻¹' C) = C := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hyC
        rcases hCA hyC with ⟨a, _, rfl⟩
        exact ⟨a, hyC, rfl⟩
    rw [hEq]
    exact hmem

/-! ### Dyadic compacta -/

/-- Every dyadic space is compact. -/
theorem dyadic_compact [h : DyadicSpace X] : CompactSpace X := h.out.1

/-- Every dyadic space is Hausdorff. -/
theorem dyadic_t2 [h : DyadicSpace X] : T2Space X := h.out.2.1

/-- Every finite Hausdorff space is dyadic. -/
theorem finite_t2_dyadic [Finite X] [T2Space X] : DyadicSpace X := ⟨by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases hEmpty : IsEmpty X
  · exact Or.inl hEmpty
  · right
    rw [not_isEmpty_iff] at hEmpty
    have : Fintype X := Fintype.ofFinite X
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let f : (X → Bool) → X := fun g ↦
      if h : ∃ x : X, g x = true then Classical.choose h else Classical.arbitrary X
    have hf_cont : Continuous f := continuous_of_discreteTopology
    have hf_surj : Surjective f := by
      intro x
      classical
      let g : X → Bool := fun y ↦ decide (y = x)
      refine ⟨g, ?_⟩
      dsimp only [f]
      have hex : ∃ y : X, g y = true := ⟨x, by simp [g]⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec : g (Classical.choose hex) = true := Classical.choose_spec hex
      exact of_decide_eq_true hspec
    exact ⟨X, f, hf_cont, hf_surj⟩⟩

/-- Every compact metrizable space is dyadic (by the Hausdorff–Alexandroff theorem). -/
theorem compact_metrizable_dyadic [CompactSpace X] [MetrizableSpace X] : DyadicSpace X := ⟨by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases hEmpty : IsEmpty X
  · exact Or.inl hEmpty
  · right
    rw [not_isEmpty_iff] at hEmpty
    obtain ⟨f, hf, hsurj⟩ := CantorSet.exists_continuous_surjective_of_compactSpace X
    let hCube : (ULift.{u} ℕ → Bool) ≃ₜ (ℕ → Bool) :=
      Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) Equiv.ulift
    exact ⟨ULift.{u} ℕ, f ∘ hCube, hf.comp hCube.continuous, hsurj.comp hCube.surjective⟩⟩

/-- Every Cantor cube `ι → Bool` satisfies the countable chain condition (Marczewski's theorem),
proved by induction on the support size of basic clopen cylinders. -/
private theorem cantorCube_ccc (ι : Type u) :
    ∀ S : Set (Set (ι → Bool)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable := by
  classical
  -- Prove any pairwise-disjoint family of basic cylinders of support size `k` is countable.
  let cyl : Finset (ι × Bool) → Set (ι → Bool) := fun F ↦ {x | ∀ p ∈ F, x p.fst = p.snd}
  have hcyl_ind : ∀ k : ℕ, ∀ C : Set (Finset (ι × Bool)),
      (∀ F ∈ C, F.card = k ∧ (cyl F).Nonempty) →
      C.PairwiseDisjoint cyl → C.Countable := by
    intro k
    induction k with
    | zero =>
      intro C hC _
      refine (countable_singleton (∅ : Finset (ι × Bool))).mono fun F hFC ↦ ?_
      exact Finset.card_eq_zero.1 (hC F hFC).1
    | succ k ih =>
      intro C hC hdisj
      by_cases hCe : C = ∅
      · rw [hCe]; exact countable_empty
      · obtain ⟨F₀, hF₀C⟩ := Set.nonempty_iff_ne_empty.2 hCe
        -- Every `F ∈ C` other than `F₀` must share some coordinate `i ∈ F₀.image Prod.fst`!
        let supp₀ : Finset ι := F₀.image Prod.fst
        have hcover : C ⊆ {F₀} ∪ ⋃ i ∈ supp₀, ⋃ b : Bool, {F ∈ C | (i, b) ∈ F} := by
          intro F hFC
          by_cases hFF₀ : F = F₀
          · exact Or.inl hFF₀
          · right
            have hdisjF : Disjoint (cyl F₀) (cyl F) := hdisj hF₀C hFC (Ne.symm hFF₀)
            by_contra hno
            -- If `F` shares no coordinate with `F₀`, combine witnesses from `cyl F₀` and `cyl F`.
            obtain ⟨x₀, hx₀⟩ := (hC F₀ hF₀C).2
            obtain ⟨x, hx⟩ := (hC F hFC).2
            let y : ι → Bool := fun i ↦ if i ∈ supp₀ then x₀ i else x i
            have hy₀ : y ∈ cyl F₀ := by
              intro p hp
              have hi : p.fst ∈ supp₀ := Finset.mem_image.2 ⟨p, hp, rfl⟩
              simpa [y, hi] using hx₀ p hp
            have hy : y ∈ cyl F := by
              intro p hp
              have hi : p.fst ∉ supp₀ := fun hmem ↦
                hno (mem_iUnion₂.2 ⟨p.fst, hmem, mem_iUnion.2 ⟨p.snd, hFC, hp⟩⟩)
              simpa [y, hi] using hx p hp
            exact (disjoint_left.1 hdisjF) hy₀ hy
        refine ((countable_singleton F₀).union
          (supp₀.countable_toSet.biUnion fun i _ ↦ Set.countable_iUnion fun b : Bool ↦ ?_)).mono
          hcover
        let C' : Set (Finset (ι × Bool)) := {F ∈ C | (i, b) ∈ F}
        let eraseMap : Finset (ι × Bool) → Finset (ι × Bool) := fun F ↦ F.erase (i, b)
        have hinj : InjOn eraseMap C' := by
          intro F₁ hF₁ F₂ hF₂ hEq
          have h1 := Finset.insert_erase hF₁.2
          have h2 := Finset.insert_erase hF₂.2
          rw [← h1, ← h2]
          exact congrArg (insert (i, b)) hEq
        have hC'_img : (eraseMap '' C').Countable := by
          refine ih (eraseMap '' C') ?_ ?_
          · rintro _ ⟨F, ⟨hFC, hmem⟩, rfl⟩
            have hcard : F.card = k + 1 := (hC F hFC).1
            refine ⟨?_, ?_⟩
            · change (F.erase (i, b)).card = k
              rw [Finset.card_erase_of_mem hmem, hcard]
              rfl
            · obtain ⟨x, hx⟩ := (hC F hFC).2
              exact ⟨x, fun p hp ↦ hx p (Finset.mem_of_mem_erase hp)⟩
          · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hne
            have hFne : F₁ ≠ F₂ := fun h ↦ hne (congrArg eraseMap h)
            change Disjoint (cyl (eraseMap F₁)) (cyl (eraseMap F₂))
            rw [disjoint_left]
            intro y hy₁ hy₂
            let y' : ι → Bool := Function.update y i b
            have hy'₁ : y' ∈ cyl F₁ := by
              intro p hp
              by_cases hpi : p.fst = i
              · have hp_snd : p.snd = b := by
                  obtain ⟨x₁, hx₁⟩ := (hC F₁ hF₁.1).2
                  have h1 := hx₁ p hp
                  have h2 := hx₁ (i, b) hF₁.2
                  rw [hpi] at h1
                  exact h1.symm.trans h2
                rw [hpi, hp_snd]; simp [y']
              · have hpne : p ≠ (i, b) := fun h ↦ hpi (congrArg Prod.fst h)
                simpa [y', hpi] using hy₁ p (Finset.mem_erase.2 ⟨hpne, hp⟩)
            have hy'₂ : y' ∈ cyl F₂ := by
              intro p hp
              by_cases hpi : p.fst = i
              · have hp_snd : p.snd = b := by
                  obtain ⟨x₂, hx₂⟩ := (hC F₂ hF₂.1).2
                  have h1 := hx₂ p hp
                  have h2 := hx₂ (i, b) hF₂.2
                  rw [hpi] at h1
                  exact h1.symm.trans h2
                rw [hpi, hp_snd]; simp [y']
              · have hpne : p ≠ (i, b) := fun h ↦ hpi (congrArg Prod.fst h)
                simpa [y', hpi] using hy₂ p (Finset.mem_erase.2 ⟨hpne, hp⟩)
            exact (disjoint_left.1 (hdisj hF₁.1 hF₂.1 hFne)) hy'₁ hy'₂
        have : Countable (eraseMap '' C') := hC'_img.to_subtype
        have hsub_inj : Injective (fun F : C' ↦
            (⟨eraseMap F.val, mem_image_of_mem _ F.property⟩ : eraseMap '' C')) := fun a b h ↦
          Subtype.ext (hinj a.property b.property (congrArg Subtype.val h))
        exact Set.countable_coe_iff.1 hsub_inj.countable
  intro S hS hdisj
  have hpick : ∀ s : S, ∃ F : Finset (ι × Bool), (cyl F).Nonempty ∧ cyl F ⊆ s.val := by
    intro s
    obtain ⟨x, hxs⟩ := (hS s.val s.property).2
    have hnhd : s.val ∈ 𝓝 x := (hS s.val s.property).1.mem_nhds hxs
    rw [nhds_pi, Filter.mem_pi'] at hnhd
    rcases hnhd with ⟨I, t, ht, hIt⟩
    let F : Finset (ι × Bool) := I.image fun i ↦ (i, x i)
    refine ⟨F, ⟨x, fun p hp ↦ ?_⟩, fun y hy ↦ hIt fun i hi ↦ ?_⟩
    · rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩; rfl
    · have hyi : y i = x i := hy (i, x i) (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      rw [hyi]
      exact mem_of_mem_nhds (ht i)
  choose F hFne hFsub using hpick
  have hFinj : Injective F := by
    intro s₁ s₂ hEq
    by_contra hne
    obtain ⟨x, hx⟩ := hFne s₁
    exact (disjoint_left.1 (hdisj s₁.property s₂.property (Subtype.coe_ne_coe.2 hne)))
      (hFsub s₁ hx) (hFsub s₂ (hEq ▸ hx))
  have hC_disj : (range F).PairwiseDisjoint cyl := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
    have hsne : s₁.val ≠ s₂.val := fun h ↦ hne (congrArg F (Subtype.ext h))
    exact (hdisj s₁.property s₂.property hsne).mono (hFsub s₁) (hFsub s₂)
  have hrange_cnt : (range F).Countable := by
    have hdecomp : range F = ⋃ k : ℕ, {G ∈ range F | G.card = k} := by
      ext G; simp
    rw [hdecomp]
    refine Set.countable_iUnion fun k ↦ hcyl_ind k _ (fun G ⟨⟨s, hs⟩, hcard⟩ ↦ ⟨hcard, hs ▸ hFne s⟩)
      (hC_disj.subset fun _ h ↦ h.1)
  have : Countable (range F) := hrange_cnt.to_subtype
  have hS_inj : Injective (fun s : S ↦ (⟨F s, ⟨s, rfl⟩⟩ : range F)) := fun a b h ↦
    hFinj (congrArg Subtype.val h)
  exact Set.countable_coe_iff.1 hS_inj.countable

/-- Every dyadic space satisfies the countable chain condition. -/
theorem dyadic_ccc [h : DyadicSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable := by
  rcases h.out with ⟨_, _, hEmpty | ⟨ι, f, hf, hsurj⟩⟩
  · intro S hS _
    have hSe : S = ∅ := by
      ext s
      simp only [mem_empty_iff_false, iff_false]
      intro hs
      obtain ⟨x, _⟩ := (hS s hs).2
      exact hEmpty.false x
    rw [hSe]; exact countable_empty
  · intro S hS hdisj
    have hpre_inj : InjOn (fun s : Set X ↦ f ⁻¹' s) S := by
      intro s₁ _ s₂ _ hEq
      ext x
      obtain ⟨a, rfl⟩ := hsurj x
      exact Set.ext_iff.1 hEq a
    have hcnt : ((fun s ↦ f ⁻¹' s) '' S).Countable := by
      refine cantorCube_ccc ι _ ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨(hS s hs).1.preimage hf, ?_⟩
        obtain ⟨x, hxs⟩ := (hS s hs).2
        obtain ⟨a, rfl⟩ := hsurj x
        exact ⟨a, hxs⟩
      · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
        have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg _ h)
        exact (hdisj hs₁ hs₂ hsne).preimage f
    have : Countable ((fun s ↦ f ⁻¹' s) '' S) := hcnt.to_subtype
    have hS_inj : Injective (fun s : S ↦
        (⟨f ⁻¹' s.val, mem_image_of_mem _ s.property⟩ : (fun s ↦ f ⁻¹' s) '' S)) := fun a b h ↦
      Subtype.ext (hpre_inj a.property b.property (congrArg Subtype.val h))
    exact Set.countable_coe_iff.1 hS_inj.countable

/-- Every dyadic space of weight at most `𝔠` is separable (by factoring through a subcube of
weight at most `𝔠` and surjecting from the separable continuum cube). -/
theorem dyadic_weightAtMostContinuum_separable [hd : DyadicSpace X]
    [hw : WeightAtMostContinuum X] : SeparableSpace X := by
  classical
  rcases hd.out with ⟨hK, hT2, hEmpty | ⟨ι, f, hf, hsurj⟩⟩
  · exact ⟨⟨∅, countable_empty, fun x ↦ False.elim (hEmpty.false x)⟩⟩
  · obtain ⟨B, hB, hBcard⟩ := hw.out
    -- For every pair `(U, V) ∈ B × B` with `closure U ⊆ V`, separate `f⁻¹(closure U)` and
    -- `f⁻¹(Vᶜ)` by a clopen cylinder union depending on a finite set `F(U, V) ⊆ ι`.
    have hsep : ∀ p : B × B, Disjoint (closure p.fst.val) p.snd.valᶜ →
        ∃ (F : Finset ι) (W : Set (ι → Bool)),
          (∀ a b : ι → Bool, (∀ i ∈ F, a i = b i) → (a ∈ W ↔ b ∈ W)) ∧
          f ⁻¹' closure p.fst.val ⊆ W ∧ Disjoint W (f ⁻¹' p.snd.valᶜ) := by
      intro p hdisj
      have hK1 : IsCompact (f ⁻¹' closure p.fst.val) :=
        (isClosed_closure.preimage hf).isCompact
      have hU2 : IsOpen (f ⁻¹' p.snd.val) := (hB.isOpen p.snd.property).preimage hf
      have hsub : f ⁻¹' closure p.fst.val ⊆ f ⁻¹' p.snd.val := by
        intro a ha
        by_contra hnot
        exact (disjoint_left.1 hdisj) ha hnot
      have hcyl : ∀ a ∈ f ⁻¹' closure p.fst.val, ∃ F : Finset ι,
          {b : ι → Bool | ∀ i ∈ F, b i = a i} ⊆ f ⁻¹' p.snd.val := by
        intro a ha
        have hnhd : f ⁻¹' p.snd.val ∈ 𝓝 a := hU2.mem_nhds (hsub ha)
        rw [nhds_pi, Filter.mem_pi'] at hnhd
        rcases hnhd with ⟨F, t, ht, hFt⟩
        refine ⟨F, fun b hb ↦ hFt fun i hi ↦ ?_⟩
        rw [hb i hi]
        exact mem_of_mem_nhds (ht i)
      choose F hF using hcyl
      let C : ↥(f ⁻¹' closure p.fst.val) → Set (ι → Bool) := fun a ↦
        {b : ι → Bool | ∀ i ∈ F a.val a.property, b i = a.val i}
      have hCopen : ∀ a : ↥(f ⁻¹' closure p.fst.val), IsOpen (C a) := fun a ↦ by
        have hEq : C a = ⋂ i ∈ F a.val a.property, (fun b : ι → Bool ↦ b i) ⁻¹' {a.val i} := by
          ext b; simp [C]
        rw [hEq]
        exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
      obtain ⟨t, ht⟩ := hK1.elim_finite_subcover C hCopen
        (fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, fun _ _ ↦ rfl⟩)
      refine ⟨t.biUnion fun a ↦ F a.val a.property, ⋃ a ∈ t, C a, ?_, ht, ?_⟩
      · intro a b hab
        simp only [mem_iUnion, C, mem_ofPred_eq]
        constructor
        · rintro ⟨c, hc, hac⟩
          refine ⟨c, hc, fun i hi ↦ ?_⟩
          rw [← hab i (Finset.mem_biUnion.2 ⟨c, hc, hi⟩)]
          exact hac i hi
        · rintro ⟨c, hc, hbc⟩
          refine ⟨c, hc, fun i hi ↦ ?_⟩
          rw [hab i (Finset.mem_biUnion.2 ⟨c, hc, hi⟩)]
          exact hbc i hi
      · rw [disjoint_left]
        intro a ha ha2
        simp only [mem_iUnion] at ha
        rcases ha with ⟨c, _, hac⟩
        exact ha2 (hF c.val c.property hac)
    let Fset : B × B → Finset ι := fun p ↦
      if h : Disjoint (closure p.fst.val) p.snd.valᶜ then Classical.choose (hsep p h) else ∅
    let J : Set ι := ⋃ p : B × B, (Fset p : Set ι)
    let π : (ι → Bool) → (J → Bool) := fun a j ↦ a j.val
    have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_apply j.val
    have hπ_surj : Surjective π := fun b ↦
      ⟨fun i ↦ if hi : i ∈ J then b ⟨i, hi⟩ else false, funext fun j ↦ by
        dsimp only [π]; rw [dite_eq_left_of_eq_true (eq_true j.property)]⟩
    have hfact : ∀ a b : ι → Bool, π a = π b → f a = f b := by
      intro a b hab
      by_contra hne
      obtain ⟨V, hVB, hfaV, hfbV⟩ := hB.exists_subset_of_mem_open (mem_compl_singleton_iff.2 hne)
        isClosed_singleton.isOpen_compl
      obtain ⟨K₀, hK₀nhds, hK₀c, hK₀V⟩ := exists_mem_nhds_isClosed_subset
        ((hB.isOpen hVB).mem_nhds hfaV)
      obtain ⟨U₀, hU₀K₀, hU₀o, hfaU₀⟩ := mem_nhds_iff.1 hK₀nhds
      obtain ⟨U, hUB, hfaU, hUU₀⟩ := hB.exists_subset_of_mem_open hfaU₀ hU₀o
      have hclU : closure U ⊆ V :=
        ((closure_mono hUU₀).trans (closure_minimal hU₀K₀ hK₀c)).trans hK₀V
      have hdisj : Disjoint (closure U) Vᶜ := disjoint_compl_right_iff_subset.2 hclU
      let p : B × B := (⟨U, hUB⟩, ⟨V, hVB⟩)
      have hspec := Classical.choose_spec (hsep p hdisj)
      rcases hspec with ⟨W, hWdep, hWa, hWb⟩
      have haW : a ∈ W := hWa (subset_closure hfaU)
      have hagree : ∀ i ∈ Fset p, a i = b i := fun i hi ↦
        congrFun hab ⟨i, mem_iUnion.2 ⟨p, hi⟩⟩
      have hagree' : ∀ i ∈ Classical.choose (hsep p hdisj), a i = b i := by
        intro i hi
        apply hagree i
        dsimp only [Fset]
        rw [dite_eq_left_of_eq_true (eq_true hdisj)]
        exact hi
      have hbW : b ∈ W := (hWdep a b hagree').1 haW
      have hfb_notV : f b ∈ Vᶜ := fun h ↦ hfbV h rfl
      exact (disjoint_left.1 hWb) hbW hfb_notV
    let g : (J → Bool) → X := fun y ↦ f (surjInv hπ_surj y)
    have hgf : ∀ a : ι → Bool, g (π a) = f a := fun a ↦
      hfact (surjInv hπ_surj (π a)) a (surjInv_eq hπ_surj (π a))
    have hg_cont : Continuous g := by
      have hq : IsQuotientMap π := (hπ_cont.isClosedMap).isQuotientMap hπ_cont hπ_surj
      rw [hq.continuous_iff]
      simpa only [Function.comp_def, hgf] using hf
    have hg_surj : Surjective g := fun x ↦ let ⟨a, ha⟩ := hsurj x; ⟨π a, (hgf a).trans ha⟩
    -- `#J ≤ 𝔠`, so `J` embeds into `unitInterval`, hence `ContinuumCube` surjects onto `J → Bool`!
    have hJcard : Cardinal.mk J ≤ Cardinal.continuum := by
      have hBB : Cardinal.mk (B × B) ≤ Cardinal.continuum := by
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        exact (mul_le_mul' hBcard hBcard).trans_eq
          (Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le)
      have hsub : J = ⋃ p : B × B, (Fset p : Set ι) := rfl
      rw [hsub]
      calc
        Cardinal.mk (⋃ p : B × B, (Fset p : Set ι))
            ≤ Cardinal.sum fun p : B × B ↦ Cardinal.mk (Fset p : Set ι) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.mk (B × B) * Cardinal.aleph0 := by
          calc
            Cardinal.sum (fun p : B × B ↦ Cardinal.mk (Fset p : Set ι))
                ≤ Cardinal.sum (fun _ : B × B ↦ (Cardinal.aleph0 : Cardinal.{u})) :=
                  Cardinal.sum_le_sum _ _ fun p ↦ (Fset p).finite_toSet.countable.le_aleph0
            _ = Cardinal.mk (B × B) * Cardinal.aleph0 := by simp
        _ ≤ Cardinal.continuum * Cardinal.continuum :=
          mul_le_mul' hBB Cardinal.aleph0_lt_continuum.le
        _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    have hinj_I : ∃ φ : J → unitInterval, Injective φ := by
      have hunit : Cardinal.mk unitInterval = Cardinal.continuum :=
        Cardinal.mk_Icc_real (a := (0 : ℝ)) (b := 1) zero_lt_one
      have hle : Cardinal.lift.{0} (Cardinal.mk J) ≤
          Cardinal.lift.{u} (Cardinal.mk unitInterval) := by
        rw [Cardinal.lift_id', hunit, Cardinal.lift_continuum]
        exact hJcard
      obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 hle
      exact ⟨e, e.injective⟩
    obtain ⟨φ, hφ_inj⟩ := hinj_I
    -- Continuous surjection from `ContinuumCube` (`unitInterval → unitInterval`) to `J → Bool`?
    -- Wait: `[0, 1]` is connected so it does NOT continuously surject onto `Bool`!
    -- Instead, map `ContinuumCube` to `J → unitInterval` via `u ↦ u ∘ φ` (continuous surjective!),
    -- which is separable, and `J → Bool` embeds into `J → unitInterval`? Wait: `J → Bool` is a
    -- CLOSED subspace of `J → unitInterval`, and separability is NOT hereditary!
    -- Instead, prove `SeparableSpace (unitInterval → Bool)` directly (same Stone-Weierstrass /
    -- rational step-function trick: indicator functions of finite unions of rational intervals are
    -- countable and dense in `unitInterval → Bool`!!).
    let step : List (ℚ × ℚ) → (unitInterval → Bool) := fun L t ↦
      L.any fun ab ↦ decide ((ab.fst : ℝ) < (t : ℝ) ∧ (t : ℝ) < (ab.snd : ℝ))
    have hstep_dense : DenseRange step := by
      rw [denseRange_iff_closure_range, eq_univ_iff_forall]
      intro h
      rw [mem_closure_iff_nhds]
      intro W hW
      rw [nhds_pi, Filter.mem_pi'] at hW
      rcases hW with ⟨F, t, ht, hFt⟩
      -- For each `x ∈ F` with `h x = true`, pick a rational open interval `(q₁, q₂)` around `x`
      -- excluding all other `y ∈ F`.
      have hrat : ∀ x : unitInterval, ∃ ab : ℚ × ℚ,
          (ab.fst : ℝ) < (x : ℝ) ∧ (x : ℝ) < (ab.snd : ℝ) ∧
          ∀ y ∈ F, y ≠ x → ¬ ((ab.fst : ℝ) < (y : ℝ) ∧ (y : ℝ) < (ab.snd : ℝ)) := by
        intro x
        let others : Finset unitInterval := F.erase x
        have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ others, δ ≤ |(y : ℝ) - (x : ℝ)| := by
          by_cases he : others = ∅
          · exact ⟨1, one_pos, fun y hy ↦
              False.elim (by rw [he] at hy; exact Finset.notMem_empty y hy)⟩
          · let d : Finset ℝ := others.image fun y : unitInterval ↦ |(y.val : ℝ) - (x.val : ℝ)|
            have hne_o : others.Nonempty := (Finset.nonempty_iff_ne_empty.symm).1 he
            have hdne : d.Nonempty := hne_o.image _
            refine ⟨d.min' hdne, ?_,
              fun y hy ↦ Finset.min'_le d _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)⟩
            have hmem := Finset.min'_mem d hdne
            rcases Finset.mem_image.1 hmem with ⟨y, hy, hyeq⟩
            rw [← hyeq]
            have hne : (y.val : ℝ) ≠ (x.val : ℝ) :=
              fun h ↦ (Finset.mem_erase.1 hy).1 (Subtype.ext h)
            exact abs_pos.2 (sub_ne_zero.2 hne)
        obtain ⟨δ, hδ, hδle⟩ := hpos
        obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self (x.val : ℝ) hδ)
        obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_add_of_pos_right (x.val : ℝ) hδ)
        refine ⟨(q₁, q₂), hq₁r, hq₂l, fun y hyF hyx ⟨h1, h2⟩ ↦ ?_⟩
        have hle := hδle y (Finset.mem_erase.2 ⟨hyx, hyF⟩)
        have hlt : |(y : ℝ) - (x : ℝ)| < δ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
      choose rat hrat_l hrat_r hrat_excl using hrat
      let L : List (ℚ × ℚ) := (F.filter (fun x ↦ h x = true)).toList.map rat
      refine ⟨step L, hFt fun x hxF ↦ ?_, ⟨L, rfl⟩⟩
      have hEq : step L x = h x := by
        rcases Bool.eq_false_or_eq_true (h x) with hhx | hhx
        · rw [hhx]
          simp only [step, List.any_eq_true, decide_eq_true_eq]
          refine ⟨rat x, ?_, hrat_l x, hrat_r x⟩
          exact List.mem_map.2 ⟨x, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hxF, hhx⟩), rfl⟩
        · rw [hhx, Bool.eq_false_iff]
          intro htrue
          simp only [step, List.any_eq_true, decide_eq_true_eq] at htrue
          rcases htrue with ⟨ab, habL, h1, h2⟩
          rcases List.mem_map.1 habL with ⟨z, hzL, rfl⟩
          rcases Finset.mem_filter.1 (Finset.mem_toList.1 hzL) with ⟨hzF, hhz⟩
          have hxz : x ≠ z := fun heq ↦ by subst heq; rw [hhx] at hhz; exact Bool.false_ne_true hhz
          exact hrat_excl z x hxF hxz ⟨h1, h2⟩
      rw [hEq]
      exact mem_of_mem_nhds (ht x)
    have hsep_cube : SeparableSpace (unitInterval → Bool) :=
      ⟨⟨range step, countable_range step, hstep_dense⟩⟩
    let res : (unitInterval → Bool) → (J → Bool) := fun u j ↦ u (φ j)
    have hres_cont : Continuous res := continuous_pi fun j ↦ continuous_apply (φ j)
    have hres_surj : Surjective res := fun v ↦
      ⟨fun t ↦ if h : ∃ j : J, φ j = t then v (Classical.choose h) else false,
        funext fun j ↦ by
          dsimp only [res]
          have hex : ∃ j' : J, φ j' = φ j := ⟨j, rfl⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          exact congrArg v (hφ_inj (Classical.choose_spec hex))⟩
    exact (hg_surj.comp hres_surj).denseRange.separableSpace (hg_cont.comp hres_cont)

/-! ### Eberlein and Corson compacta -/

/-- Every Eberlein compact space is Corson compact. -/
theorem eberleinCompact_corsonCompact [h : EberleinCompactSpace X] : CorsonCompactSpace X := ⟨by
  rcases h.out with ⟨hK, hT2, Γ, e, he, hc0⟩
  refine ⟨hK, hT2, Γ, e, he, fun x ↦ ?_⟩
  have hsub : {γ : Γ | e x γ ≠ 0} ⊆ ⋃ n : ℕ, {γ : Γ | (1 / ((n : ℝ) + 1)) ≤ |e x γ|} := by
    intro γ hγ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hγ)
    exact mem_iUnion.2 ⟨n, le_of_lt hn⟩
  exact (Set.countable_iUnion fun n : ℕ ↦
    (hc0 x (1 / ((n : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos n))).countable).mono hsub⟩

/-- Every Corson compact space is compact. -/
theorem corsonCompact_compact [h : CorsonCompactSpace X] : CompactSpace X := h.out.1

/-- Every Corson compact space is Hausdorff. -/
theorem corsonCompact_t2 [h : CorsonCompactSpace X] : T2Space X := h.out.2.1

/-- Every finite Hausdorff space is Eberlein compact. -/
theorem finite_t2_eberleinCompact [Finite X] [T2Space X] : EberleinCompactSpace X := ⟨by
  classical
  refine ⟨inferInstance, inferInstance, X, fun x y ↦ if y = x then (1 : ℝ) else 0, ?_, ?_⟩
  · have hcont : Continuous (fun (x : X) (y : X) ↦ if y = x then (1 : ℝ) else 0) :=
      continuous_of_discreteTopology
    have hinj : Injective (fun (x : X) (y : X) ↦ if y = x then (1 : ℝ) else 0) := by
      intro x₁ x₂ h
      have h1 := congrFun h x₁
      simp only [↓reduceIte] at h1
      by_contra hne
      rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hne h))] at h1
      exact one_ne_zero h1
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · intro _ _ _
    exact Set.toFinite _⟩

/-- Every compact metrizable space is Eberlein compact. -/
theorem compact_metrizable_eberleinCompact [CompactSpace X] [MetrizableSpace X] :
    EberleinCompactSpace X := ⟨by
  let := metrizableSpaceMetric X
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases hEmpty : IsEmpty X
  · exact ⟨ULift.{u} ℕ, fun x _ ↦ False.elim (hEmpty.false x),
      (continuous_of_discreteTopology.isClosedEmbedding
        fun x ↦ False.elim (hEmpty.false x)).isEmbedding,
      fun x ↦ False.elim (hEmpty.false x)⟩
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let e : X → (ULift.{u} ℕ → ℝ) := fun x n ↦
      (1 / ((n.down : ℝ) + 1)) * min (dist x (d n.down)) 1
    have hcont : Continuous e := continuous_pi fun n ↦
      continuous_const.mul ((continuous_id.dist continuous_const).min continuous_const)
    have hinj : Injective e := by
      intro x y hxy
      by_contra hne
      have hpos : 0 < dist x y / 2 := half_pos (dist_pos.2 hne)
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hd x (dist x y / 2) hpos
      have heq := congrFun hxy (ULift.up n)
      dsimp only [e] at heq
      have hne0 : (1 / ((n : ℝ) + 1)) ≠ 0 := ne_of_gt (one_div_pos.2 (Nat.cast_add_one_pos n))
      have hmin : min (dist x (d n)) 1 = min (dist y (d n)) 1 := mul_left_cancel₀ hne0 heq
      have hlt : dist x (d n) < dist y (d n) := by
        have htri := dist_triangle x (d n) y
        rw [dist_comm (d n) y] at htri
        linarith
      have h1 : dist x (d n) < min (dist y (d n)) 1 ∨ 1 ≤ dist x (d n) := by
        by_cases hle : 1 ≤ dist x (d n)
        · exact Or.inr hle
        · exact Or.inl (lt_min hlt (lt_of_not_ge hle))
      -- Actually `min (dist x (d n)) 1` could saturate at `1` if `dist x y / 2 ≥ 1`;
      -- use `min (dist x y / 2) (1 / 2)` so `dist x (d n) < 1 / 2 < 1`!
      have hpos' : 0 < min (dist x y / 2) (1 / 2) := lt_min hpos (by norm_num)
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.1 hd x (min (dist x y / 2) (1 / 2)) hpos'
      have heq' := congrFun hxy (ULift.up m)
      dsimp only [e] at heq'
      have hne0' : (1 / ((m : ℝ) + 1)) ≠ 0 := ne_of_gt (one_div_pos.2 (Nat.cast_add_one_pos m))
      have hmin' : min (dist x (d m)) 1 = min (dist y (d m)) 1 := mul_left_cancel₀ hne0' heq'
      have hdx1 : dist x (d m) < 1 := (lt_of_lt_of_le hm (min_le_right _ _)).trans (by norm_num)
      have hdx_lt : dist x (d m) < dist y (d m) := by
        have htri := dist_triangle x (d m) y
        rw [dist_comm (d m) y] at htri
        have := lt_of_lt_of_le hm (min_le_left _ _)
        linarith
      rw [min_eq_left hdx1.le] at hmin'
      exact ne_of_lt (lt_min hdx_lt hdx1) hmin'
    refine ⟨ULift.{u} ℕ, e, (hcont.isClosedEmbedding hinj).isEmbedding, fun x ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hsub : {n : ULift.{u} ℕ | ε ≤ |e x n|} ⊆ ULift.up '' {k : ℕ | k < N} := by
      intro n hn
      refine ⟨n.down, ?_, rfl⟩
      by_contra hge
      have hle : N ≤ n.down := le_of_not_gt hge
      have h1 : |e x n| ≤ 1 / ((n.down : ℝ) + 1) := by
        dsimp only [e]
        rw [abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (le_min dist_nonneg zero_le_one)]
        exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      have h2 : 1 / ((n.down : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
          (by exact_mod_cast Nat.add_le_add_right hle 1)
      have hn' : ε ≤ |e x n| := hn
      linarith
    exact ((finite_lt_nat N).image ULift.up).subset hsub⟩

/-- Every Corson compact space is Fréchet–Urysohn (Kombarov–Mazur countable-support closure
argument). -/
theorem corsonCompact_frechetUrysohn [h : CorsonCompactSpace X] : FrechetUrysohnSpace X := by
  classical
  rcases h.out with ⟨_, _, Γ, e, he, hsupp⟩
  refine ⟨fun A x hx ↦ ?_⟩
  let g : X → (Γ → ℝ) := fun y γ ↦ e y γ - e x γ
  have hgsupp : ∀ y : X, {γ : Γ | g y γ ≠ 0}.Countable := fun y ↦
    ((hsupp y).union (hsupp x)).mono fun γ hγ ↦ by
      by_contra hnot
      rcases not_or.1 hnot with ⟨h1, h2⟩
      rw [mem_ofPred_eq, not_not] at h1 h2
      exact hγ (by simp [g, h1, h2])
  have henum_ex : ∀ y : X, ∃ f : ℕ → Option Γ, ∀ γ : Γ, g y γ ≠ 0 → ∃ k : ℕ, f k = some γ := by
    intro y
    by_cases hne : {γ : Γ | g y γ ≠ 0}.Nonempty
    · have : Countable {γ : Γ | g y γ ≠ 0} := (hgsupp y).to_subtype
      have : Nonempty {γ : Γ | g y γ ≠ 0} := hne.to_subtype
      obtain ⟨s, hs⟩ := exists_surjective_nat {γ : Γ | g y γ ≠ 0}
      refine ⟨fun k ↦ some (s k).val, fun γ hγ ↦ ?_⟩
      obtain ⟨k, hk⟩ := hs ⟨γ, hγ⟩
      exact ⟨k, congrArg (fun z : {γ : Γ | g y γ ≠ 0} ↦ some z.val) hk⟩
    · refine ⟨fun _ ↦ none, fun γ hγ ↦ False.elim (hne ⟨γ, hγ⟩)⟩
  choose enum henum using henum_ex
  have hAne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, closure_empty] at hx
    exact hx
  have hstep : ∀ (n : ℕ) (F : Finset Γ), ∃ y ∈ A,
      ∀ γ ∈ F, |g y γ| < 1 / ((n : ℝ) + 1) := by
    intro n F
    let U : Set X := ⋂ γ ∈ F, {y : X | |g y γ| < 1 / ((n : ℝ) + 1)}
    have hUo : IsOpen U := isOpen_biInter_finset fun γ _ ↦ by
      have hc : Continuous (fun y : X ↦ |g y γ|) :=
        continuous_abs.comp (((continuous_apply γ).comp he.continuous).sub continuous_const)
      exact isOpen_lt hc continuous_const
    have hxU : x ∈ U := mem_iInter₂.2 fun γ _ ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.2 (Nat.cast_add_one_pos n)
      simpa [g] using hpos
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.1 hx U hUo hxU
    exact ⟨y, hyA, mem_iInter₂.1 hyU⟩
  let StepState : (n : ℕ) → Type u := fun n ↦ {f : Fin (n + 1) → X // ∀ i, f i ∈ A}
  let finSupp : ∀ (n : ℕ), (Fin (n + 1) → X) → Finset Γ := fun n f ↦
    (Finset.univ : Finset (Fin (n + 1))).biUnion fun i ↦
      (Finset.range (n + 1)).biUnion fun j ↦
        match enum (f i) j with | some γ => {γ} | none => ∅
  let extendStep : ∀ (n : ℕ), StepState n → StepState (n + 1) := fun n prev ↦
    let F := finSupp n prev.val
    let y := Classical.choose (hstep n F)
    let hy := Classical.choose_spec (hstep n F)
    ⟨Fin.snoc prev.val y, fun i ↦
      Fin.lastCases (by rw [Fin.snoc_last]; exact hy.1)
        (fun j ↦ by rw [Fin.snoc_castSucc]; exact prev.property j) i⟩
  let build : ∀ n : ℕ, StepState n :=
    Nat.rec ⟨fun _ ↦ hAne.some, fun _ ↦ hAne.some_mem⟩ extendStep
  let u : ℕ → X := fun n ↦ (build n).val (Fin.last n)
  have hu_prefix : ∀ {m n : ℕ} (hnm : n ≤ m), (build m).val ⟨n, Nat.lt_succ_of_le hnm⟩ = u n := by
    intro m
    induction m with
    | zero =>
      intro n hnm
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst hn0
      rfl
    | succ k ih =>
      intro n hnk
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · have hle : n ≤ k := Nat.lt_succ_iff.1 hlt
        have hcast : (⟨n, Nat.lt_succ_of_le hnk⟩ : Fin (k + 2)) =
            Fin.castSucc ⟨n, Nat.lt_succ_of_le hle⟩ := rfl
        rw [hcast]
        change (extendStep k (build k)).val (Fin.castSucc ⟨n, Nat.lt_succ_of_le hle⟩) = u n
        dsimp only [extendStep]
        rw [Fin.snoc_castSucc]
        exact ih hle
      · rfl
  have huA : ∀ n : ℕ, u n ∈ A := fun n ↦ (build n).property (Fin.last n)
  refine ⟨u, huA, ?_⟩
  rw [he.tendsto_nhds_iff, tendsto_pi_nhds]
  intro γ
  by_cases hzero : ∀ n : ℕ, g (u n) γ = 0
  · have hconst : (fun n ↦ e (u n) γ) = fun _ ↦ e x γ :=
      funext fun n ↦ sub_eq_zero.1 (hzero n)
    change Tendsto (fun n ↦ e (u n) γ) atTop (𝓝 (e x γ))
    rw [hconst]
    exact tendsto_const_nhds
  · push Not at hzero
    rcases hzero with ⟨i, hi⟩
    obtain ⟨j, hj⟩ := henum (u i) γ hi
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨max (max i j) K + 1, fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hin : i ≤ n := by omega
    have hjn : j < n + 1 := by omega
    have hKn : K ≤ n := by omega
    have hγF : γ ∈ finSupp n (build n).val := by
      refine Finset.mem_biUnion.2 ⟨⟨i, Nat.lt_succ_of_le hin⟩, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hjn, ?_⟩⟩
      rw [hu_prefix hin, hj]
      exact Finset.mem_singleton_self γ
    have hu_eq : u (n + 1) = Classical.choose (hstep n (finSupp n (build n).val)) := by
      change (extendStep n (build n)).val (Fin.last (n + 1)) = _
      dsimp only [extendStep]
      rw [Fin.snoc_last]
    have hlt := (Classical.choose_spec (hstep n (finSupp n (build n).val))).2 γ hγF
    rw [← hu_eq] at hlt
    rw [Real.dist_eq]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos K)
        (by exact_mod_cast Nat.add_le_add_right hKn 1)
    exact lt_trans hlt (lt_of_le_of_lt hle hK)

/-- Every separable Corson compact space is metrizable. -/
theorem corsonCompact_separable_metrizable [h : CorsonCompactSpace X] [SeparableSpace X] :
    MetrizableSpace X := by
  rcases h.out with ⟨hK, hT2, Γ, e, he, hsupp⟩
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let Γ₀ : Set Γ := ⋃ d ∈ D, {γ : Γ | e d γ ≠ 0}
  have hΓ₀c : Γ₀.Countable := hDc.biUnion fun d _ ↦ hsupp d
  have hzero : ∀ (x : X) (γ : Γ), γ ∉ Γ₀ → e x γ = 0 := by
    intro x γ hγ
    have hcl : IsClosed {y : X | e y γ = 0} :=
      isClosed_eq ((continuous_apply γ).comp he.continuous) continuous_const
    have hDsub : D ⊆ {y : X | e y γ = 0} := fun d hd ↦ by
      by_contra hne
      exact hγ (mem_iUnion₂.2 ⟨d, hd, hne⟩)
    have huniv : {y : X | e y γ = 0} = Set.univ :=
      eq_univ_of_subset (closure_minimal hDsub hcl) hDd.closure_eq
    exact Set.eq_univ_iff_forall.1 huniv x
  let g : X → (Γ₀ → ℝ) := fun x γ ↦ e x γ.val
  have hg_cont : Continuous g := continuous_pi fun γ ↦ (continuous_apply γ.val).comp he.continuous
  have hg_inj : Injective g := by
    intro x₁ x₂ hEq
    apply he.injective
    funext γ
    by_cases hγ : γ ∈ Γ₀
    · exact congrFun hEq ⟨γ, hγ⟩
    · rw [hzero x₁ γ hγ, hzero x₂ γ hγ]
  have hg_emb : IsEmbedding g := (hg_cont.isClosedEmbedding hg_inj).isEmbedding
  have : Countable Γ₀ := hΓ₀c.to_subtype
  have : SecondCountableTopology (Γ₀ → ℝ) := inferInstance
  have : SecondCountableTopology X := hg_emb.secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable X

/-- **Rosenthal's theorem**: every Eberlein compact space with the countable chain condition is
metrizable. -/
theorem eberleinCompact_ccc_metrizable [h : EberleinCompactSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : MetrizableSpace X := by
  classical
  rcases h.out with ⟨hK, hT2, Γ, e, he, hc0⟩
  have : BaireSpace X := inferInstance
  -- For any point-finite family `{U γ}` of open sets in a Baire ccc space, only countably many
  -- `U γ` are nonempty.
  have hpf_cnt : ∀ (U : Γ → Set X), (∀ γ, IsOpen (U γ)) →
      (∀ x : X, {γ : Γ | x ∈ U γ}.Finite) → {γ : Γ | (U γ).Nonempty}.Countable := by
    intro U hUo hpf
    -- Every nonempty open `W` contains a nonempty open `V` meeting only finitely many `U γ`.
    have hlocal : ∀ W : Set X, IsOpen W → W.Nonempty →
        ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
          {γ : Γ | (V ∩ U γ).Nonempty}.Finite := by
      intro W hWo hWne
      let F : ℕ → Set X := fun m ↦ {x : X | (hpf x).toFinset.card ≤ m}
      have hFc : ∀ m : ℕ, IsClosed (F m) := fun m ↦ by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        intro x hx
        have hgt : m < (hpf x).toFinset.card := lt_of_not_ge hx
        let G : Finset Γ := (hpf x).toFinset
        refine ⟨⋂ γ ∈ G, U γ, fun y hy hyFm ↦ ?_,
          isOpen_biInter_finset fun γ _ ↦ hUo γ,
          mem_iInter₂.2 fun γ hγ ↦ (Set.Finite.mem_toFinset (hpf x)).1 hγ⟩
        have hsub : G ⊆ (hpf y).toFinset := fun γ hγ ↦
          (Set.Finite.mem_toFinset (hpf y)).2 (mem_iInter₂.1 hy γ hγ)
        have hle := Finset.card_le_card hsub
        exact not_lt_of_ge (le_trans hle hyFm) hgt
      have hcov : W ⊆ ⋃ m : ℕ, F m := fun x _ ↦
        mem_iUnion.2 ⟨(hpf x).toFinset.card,
          show (hpf x).toFinset.card ≤ (hpf x).toFinset.card from le_rfl⟩
      have hex_m : ∃ m : ℕ, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ V ⊆ F m := by
        by_contra hno
        push Not at hno
        let G : ℕ → Set X := fun m ↦ (F m)ᶜ ∪ (closure W)ᶜ
        have hGo : ∀ m : ℕ, IsOpen (G m) := fun m ↦
          (hFc m).isOpen_compl.union isClosed_closure.isOpen_compl
        have hGd : ∀ m : ℕ, Dense (G m) := fun m ↦ by
          rw [dense_iff_inter_open]
          intro O hOo hOne
          by_cases hOW : (O ∩ W).Nonempty
          · have hnsub := hno m (O ∩ W) (hOo.inter hWo) hOW inter_subset_right
            rw [not_subset] at hnsub
            rcases hnsub with ⟨y, ⟨hyO, _⟩, hyFm⟩
            exact ⟨y, hyO, Or.inl hyFm⟩
          · obtain ⟨y, hyO⟩ := hOne
            have hyW : y ∉ closure W := fun hycl ↦ by
              obtain ⟨z, hzO, hzW⟩ := mem_closure_iff.1 hycl O hOo hyO
              exact hOW ⟨z, hzO, hzW⟩
            exact ⟨y, hyO, Or.inr hyW⟩
        obtain ⟨x, hxW, hxG⟩ := (dense_iInter_of_isOpen hGo hGd).inter_open_nonempty W hWo hWne
        rcases mem_iUnion.1 (hcov hxW) with ⟨m, hxm⟩
        rcases mem_iInter.1 hxG m with hnotFm | hnotcl
        · exact hnotFm hxm
        · exact hnotcl (subset_closure hxW)
      let m := Nat.find hex_m
      obtain ⟨V, hVo, hVne, hVW, hVF⟩ := Nat.find_spec hex_m
      by_cases hm0 : m = 0
      · refine ⟨V, hVo, hVne, hVW, ?_⟩
        have hempty : {γ : Γ | (V ∩ U γ).Nonempty} = ∅ := by
          ext γ
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨x, hxV, hxU⟩
          have h0 : (hpf x).toFinset.card ≤ 0 := hm0 ▸ hVF hxV
          have hmem : γ ∈ (hpf x).toFinset := (Set.Finite.mem_toFinset (hpf x)).2 hxU
          have hpos : 0 < (hpf x).toFinset.card := Finset.card_pos.2 ⟨γ, hmem⟩
          omega
        rw [hempty]; exact finite_empty
      · have hnot_prev : ¬ (V ⊆ F (m - 1)) := fun hsub ↦
          Nat.find_min hex_m (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos)
            ⟨V, hVo, hVne, hVW, hsub⟩
        rw [not_subset] at hnot_prev
        obtain ⟨x, hxV, hxFm1⟩ := hnot_prev
        have hcard_eq : (hpf x).toFinset.card = m := by
          have hle : (hpf x).toFinset.card ≤ m := hVF hxV
          have hgt : m - 1 < (hpf x).toFinset.card := lt_of_not_ge hxFm1
          omega
        let G : Finset Γ := (hpf x).toFinset
        let V' : Set X := V ∩ ⋂ γ ∈ G, U γ
        have hV'o : IsOpen V' := hVo.inter (isOpen_biInter_finset fun γ _ ↦ hUo γ)
        have hV'ne : V'.Nonempty :=
          ⟨x, hxV, mem_iInter₂.2 fun γ hγ ↦ (Set.Finite.mem_toFinset (hpf x)).1 hγ⟩
        refine ⟨V', hV'o, hV'ne, inter_subset_left.trans hVW, G.finite_toSet.subset ?_⟩
        intro γ ⟨y, ⟨hyV, hyG⟩, hyU⟩
        by_contra hγnot
        have hsub : insert γ G ⊆ (hpf y).toFinset := by
          intro δ hδ
          rcases Finset.mem_insert.1 hδ with rfl | hδG
          · exact (Set.Finite.mem_toFinset (hpf y)).2 hyU
          · exact (Set.Finite.mem_toFinset (hpf y)).2 (mem_iInter₂.1 hyG δ hδG)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hγnot, hcard_eq] at hle
        exact not_lt_of_ge (hVF hyV) (Nat.lt_of_succ_le hle)
    -- Take a maximal pairwise disjoint family `M` of open sets each meeting finitely many `U γ`.
    let Good : Set (Set X) :=
      {V : Set X | IsOpen V ∧ V.Nonempty ∧ {γ : Γ | (V ∩ U γ).Nonempty}.Finite}
    obtain ⟨M, ⟨hMG, hMdisj⟩, hMmax⟩ :=
      zorn_subset {M : Set (Set X) | M ⊆ Good ∧ M.PairwiseDisjoint id} fun c hc hchain ↦ by
        refine ⟨⋃₀ c, ⟨sUnion_subset fun M hMc ↦ (hc hMc).1, ?_⟩,
          fun M hMc ↦ subset_sUnion_of_mem hMc⟩
        intro V₁ hV₁ V₂ hV₂ hne
        rcases mem_sUnion.1 hV₁ with ⟨M₁, hM₁c, hV₁M₁⟩
        rcases mem_sUnion.1 hV₂ with ⟨M₂, hM₂c, hV₂M₂⟩
        rcases hchain.total hM₁c hM₂c with h12 | h21
        · exact (hc hM₂c).2 (h12 hV₁M₁) hV₂M₂ hne
        · exact (hc hM₁c).2 hV₁M₁ (h21 hV₂M₂) hne
    have hM_cnt : M.Countable := hccc M (fun V hVM ↦ ⟨(hMG hVM).1, (hMG hVM).2.1⟩) hMdisj
    have hsub : {γ : Γ | (U γ).Nonempty} ⊆ ⋃ V ∈ M, {γ : Γ | (V ∩ U γ).Nonempty} := by
      intro γ hγne
      by_contra hnot
      have hdisjM : ∀ V ∈ M, Disjoint V (U γ) := fun V hVM ↦
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne ↦
          hnot (mem_iUnion₂.2 ⟨V, hVM, hne⟩))
      obtain ⟨V, hVo, hVne, hVU, hVfin⟩ := hlocal (U γ) (hUo γ) hγne
      have hVM : V ∈ M := by
        have hM' : insert V M ⊆ Good ∧ (insert V M).PairwiseDisjoint id := by
          refine ⟨insert_subset ⟨hVo, hVne, hVfin⟩ hMG, ?_⟩
          rw [pairwiseDisjoint_insert]
          exact ⟨hMdisj, fun W hWM _ ↦ (hdisjM W hWM).symm.mono_left hVU⟩
        exact (hMmax hM' (subset_insert V M)) (mem_insert V M)
      exact (disjoint_left.1 (hdisjM V hVM)) hVne.some_mem (hVU hVne.some_mem)
    exact (hM_cnt.biUnion fun V hVM ↦ (hMG hVM).2.2.countable).mono hsub
  -- Apply `hpf_cnt` to `U_{k}(γ) = {x | 1/(k+1) < |e x γ|}` for each `k : ℕ`!
  let Γ₀ : Set Γ := ⋃ k : ℕ, {γ : Γ | {x : X | (1 / ((k : ℝ) + 1)) < |e x γ|}.Nonempty}
  have hΓ₀c : Γ₀.Countable := Set.countable_iUnion fun k ↦
    hpf_cnt (fun γ ↦ {x : X | (1 / ((k : ℝ) + 1)) < |e x γ|})
      (fun γ ↦ isOpen_lt continuous_const
        (continuous_abs.comp ((continuous_apply γ).comp he.continuous)))
      (fun x ↦ (hc0 x (1 / ((k : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos k))).subset
        fun γ (hγ : (1 / ((k : ℝ) + 1)) < |e x γ|) ↦
          show (1 / ((k : ℝ) + 1)) ≤ |e x γ| from le_of_lt hγ)
  have hzero : ∀ (x : X) (γ : Γ), γ ∉ Γ₀ → e x γ = 0 := by
    intro x γ hγ
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    exact hγ (mem_iUnion.2 ⟨k, x, hk⟩)
  let g : X → (Γ₀ → ℝ) := fun x γ ↦ e x γ.val
  have hg_cont : Continuous g := continuous_pi fun γ ↦ (continuous_apply γ.val).comp he.continuous
  have hg_inj : Injective g := by
    intro x₁ x₂ hEq
    apply he.injective
    funext γ
    by_cases hγ : γ ∈ Γ₀
    · exact congrFun hEq ⟨γ, hγ⟩
    · rw [hzero x₁ γ hγ, hzero x₂ γ hγ]
  have hg_emb : IsEmbedding g := (hg_cont.isClosedEmbedding hg_inj).isEmbedding
  have : Countable Γ₀ := hΓ₀c.to_subtype
  have : SecondCountableTopology (Γ₀ → ℝ) := inferInstance
  have : SecondCountableTopology X := hg_emb.secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable X

end TopologyByExample.CompactHausdorff
