/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples

/-!
# Orderability, dimension, and real-line embeddability theorems for Polish spaces

This file establishes fifteen structural theorems connecting zero-dimensionality, linear
orderability, embeddability in the real line, connectedness, compactness, the fixed-point
property, homogeneity, topological group structure, and countable dense homogeneity:

* `zeroDimensional_secondCountable_t1_embeddableInRealLine`: every second-countable T₁
  zero-dimensional space embeds into `ℝ` (via a countable clopen basis into `2^ω`).
* `zeroDimensional_secondCountable_t1_linearlyOrderable`: Herrlich's theorem (1965) that every
  second-countable T₁ zero-dimensional space is linearly orderable.
* `secondCountable_linearlyOrderable_embeddableInRealLine`: every second-countable linearly
  orderable space embeds into `ℝ`.
* `connected_embeddableInRealLine_linearlyOrderable`,
  `connected_embeddableInRealLine_locallyConnected`,
  `connected_embeddableInRealLine_locallyCompact`,
  `connected_compact_nonempty_embeddableInRealLine_fixedPointProperty`,
  `fixedPointProperty_embeddableInRealLine_compact`,
  `connected_compact_homogeneous_embeddableInRealLine_subsingleton`.
* `embeddableInRealLine_nowhereLocallyCompact_zeroDimensional`.
* `embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyConnected`,
  `embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyCompact`,
  `embeddableInRealLine_homogeneous_not_totallyDisconnected_not_compact`,
  `admitsTopologicalGroupStructure_of_embeddableInRealLine_homogeneous`,
  `embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval

namespace TopologyByExample.PolishSpaces

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Countable clopen basis and real-line embedding for zero-dimensional spaces -/

/-- Every second-countable zero-dimensional space admits a `ℕ`-indexed clopen basis. -/
private theorem exists_nat_clopen_basis [ZeroDimensionalSpace X] [SecondCountableTopology X] :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧
      ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ n : ℕ, x ∈ U n ∧ U n ⊆ W := by
  classical
  obtain ⟨B, hBc, -, hBbas⟩ := TopologicalSpace.exists_countable_basis X
  have hcl := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 (inferInstance :
    ZeroDimensionalSpace X)
  let P : Set (Set X × Set X) :=
    {p | p.1 ∈ B ∧ p.2 ∈ B ∧ ∃ C : Set X, IsClopen C ∧ p.1 ⊆ C ∧ C ⊆ p.2}
  have hPc : P.Countable :=
    (hBc.prod hBc).mono (show P ⊆ B ×ˢ B from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have _ : Countable P := hPc.to_subtype
  let pick : Option P → Set X
    | none => ∅
    | some p => p.property.2.2.choose
  have hpick_cl : ∀ o : Option P, IsClopen (pick o) := by
    rintro (_ | p)
    · exact isClopen_empty
    · exact p.property.2.2.choose_spec.1
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option P)
  refine ⟨fun n ↦ pick (g n), fun n ↦ hpick_cl (g n), fun W hWo x hxW ↦ ?_⟩
  obtain ⟨U₂, hU₂B, hxU₂, hU₂W⟩ := hBbas.exists_subset_of_mem_open hxW hWo
  obtain ⟨C, hCcl, hxC, hCU₂⟩ :=
    hcl.exists_subset_of_mem_open hxU₂ (hBbas.isOpen hU₂B)
  obtain ⟨U₁, hU₁B, hxU₁, hU₁C⟩ := hBbas.exists_subset_of_mem_open hxC hCcl.isOpen
  let p : P := ⟨(U₁, U₂), hU₁B, hU₂B, C, hCcl, hU₁C, hCU₂⟩
  obtain ⟨n, hn⟩ := hg (some p)
  refine ⟨n, ?_, ?_⟩
  · change x ∈ pick (g n)
    rw [hn]
    exact p.property.2.2.choose_spec.2.1 hxU₁
  · change pick (g n) ⊆ W
    rw [hn]
    exact p.property.2.2.choose_spec.2.2.trans hU₂W

/-- Every second-countable T₁ zero-dimensional space embeds into the real line. -/
theorem zeroDimensional_secondCountable_t1_embeddableInRealLine
    [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] :
    EmbeddableInRealLine X := by
  classical
  obtain ⟨U, hUcl, hUbas⟩ := exists_nat_clopen_basis (X := X)
  let φ : X → (ℕ → Bool) := fun x n ↦ decide (x ∈ U n)
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun n ↦ ?_
    rw [continuous_def]
    intro S _
    have hpre : (fun x ↦ decide (x ∈ U n)) ⁻¹' S =
        (if true ∈ S then U n else ∅) ∪ (if false ∈ S then (U n)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ U n <;> simp [hx]
    rw [hpre]
    have h1 : IsOpen (if true ∈ S then U n else ∅) := by
      by_cases h : true ∈ S <;> simp [h, (hUcl n).isOpen]
    have h2 : IsOpen (if false ∈ S then (U n)ᶜ else ∅) := by
      by_cases h : false ∈ S <;> simp [h, (hUcl n).isClosed.isOpen_compl]
    exact h1.union h2
  have hφ_inj : Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨n, hxn, hn_sub⟩ := hUbas {y}ᶜ isClosed_singleton.isOpen_compl x hne
    have hyn : y ∉ U n := fun hy ↦ hn_sub hy rfl
    have heq : φ x n = φ y n := congrFun hxy n
    simp [φ, hxn, hyn] at heq
  have hφ_ind : Topology.IsInducing φ := by
    refine Topology.IsInducing.mk ?_
    ext W
    rw [isOpen_induced_iff]
    constructor
    · intro hWo
      refine ⟨⋃ (n : ℕ) (_ : U n ⊆ W), {f : ℕ → Bool | f n = true}, ?_, ?_⟩
      · refine isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ ?_
        have hcont : Continuous (fun f : ℕ → Bool ↦ f n) := continuous_apply n
        exact (isOpen_discrete ({true} : Set Bool)).preimage hcont
      · ext x
        simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, φ, decide_eq_true_eq]
        exact ⟨fun ⟨n, hsub, hxn⟩ ↦ hsub hxn, fun hxW ↦ by
          obtain ⟨n, hxn, hsub⟩ := hUbas W hWo x hxW
          exact ⟨n, hsub, hxn⟩⟩
    · rintro ⟨Ω, hΩo, rfl⟩
      exact hΩo.preimage hφ_cont
  obtain ⟨g, hg⟩ := cantorSet_embeddableInRealLine.out
  exact ⟨g ∘ φ, hg.comp ⟨hφ_ind, hφ_inj⟩⟩

/-! ### Herrlich's theorem: zero-dimensional second-countable T₁ spaces are linearly orderable -/

/-- Alphabet of codes used at each level of the clopen-partition tree in Herrlich's theorem. -/
private abbrev HerrlichCode := WithBot (WithTop ℤ)

private def botCode : HerrlichCode := ⊥
private def topCode : HerrlichCode := WithBot.some (⊤ : WithTop ℤ)
private def midCode (z : ℤ) : HerrlichCode := WithBot.some (WithTop.some z)

private theorem botCode_lt_midCode (z : ℤ) : botCode < midCode z :=
  WithBot.bot_lt_coe _

private theorem midCode_lt_topCode (z : ℤ) : midCode z < topCode :=
  WithBot.coe_lt_coe.2 (WithTop.coe_lt_top z)

private theorem botCode_lt_topCode : botCode < topCode :=
  WithBot.bot_lt_coe _

private theorem midCode_lt_midCode {z₁ z₂ : ℤ} : midCode z₁ < midCode z₂ ↔ z₁ < z₂ := by
  simp [midCode]

private theorem midCode_inj {z₁ z₂ : ℤ} (h : midCode z₁ = midCode z₂) : z₁ = z₂ := by
  simpa [midCode] using h

private theorem botCode_le (a : HerrlichCode) : botCode ≤ a := bot_le

private theorem le_topCode (a : HerrlichCode) : a ≤ topCode := by
  rcases a with _ | a'
  · exact botCode_lt_topCode.le
  · exact WithBot.coe_le_coe.2 le_top

private theorem herrlichCode_cases (a : HerrlichCode) :
    a = botCode ∨ a = topCode ∨ ∃ z : ℤ, a = midCode z := by
  rcases a with _ | (_ | z)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨z, rfl⟩)

/-- Core data of splitting a nontrivial cell `C` around distinct endpoints `p, q ∈ C`. -/
private structure CellSplitCore (X : Type u) [TopologicalSpace X] (U : ℕ → Set X) (n : ℕ)
    (C : Set X) where
  p : X
  q : X
  hpC : p ∈ C
  hqC : q ∈ C
  hpq : p ≠ q
  A : ℕ → Set X
  B : ℕ → Set X
  hA_sub : ∀ m, A m ⊆ C
  hB_sub : ∀ m, B m ⊆ C
  hA_clopen : IsClopen C → ∀ m, IsClopen (A m)
  hB_clopen : IsClopen C → ∀ m, IsClopen (B m)
  hpA : ∀ m, p ∈ A m
  hq_notA0 : q ∉ A 0
  hqB : ∀ m, q ∈ B m
  hAB_disj : Disjoint (A 0) (B 0)
  hA_anti : Antitone A
  hB_anti : Antitone B
  hA_basis : ∀ j, p ∈ U j → A j ⊆ U j
  hB_basis : ∀ j, q ∈ U j → B j ⊆ U j
  idxA : (x : X) → x ∈ A 0 → x ≠ p → ℕ
  idxB : (x : X) → x ∈ B 0 → x ≠ q → ℕ
  hidxA_mem : ∀ x hx hxp, x ∈ A (idxA x hx hxp) \ A (idxA x hx hxp + 1)
  hidxB_mem : ∀ x hx hxq, x ∈ B (idxB x hx hxq) \ B (idxB x hx hxq + 1)
  hidxA_eq : ∀ x hx hxp m, x ∈ A m \ A (m + 1) → idxA x hx hxp = m
  hidxB_eq : ∀ x hx hxq m, x ∈ B m \ B (m + 1) → idxB x hx hxq = m

/-- Build `CellSplitCore` for any nontrivial cell `C`. -/
private noncomputable def mkCellSplitCore [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (C : Set X) (hC : C.Nontrivial) : CellSplitCore X U n C := by
  classical
  have hex : ∃ x, x ∈ C ∧ ∃ y, y ∈ C ∧ x ≠ y := hC
  let p : X := hex.choose
  have hpC : p ∈ C := hex.choose_spec.1
  let q : X := hex.choose_spec.2.choose
  have hqC : q ∈ C := hex.choose_spec.2.choose_spec.1
  have hpq : p ≠ q := hex.choose_spec.2.choose_spec.2
  have hsep_pq : ∃ n₀, p ∈ U n₀ ∧ q ∉ U n₀ := by
    obtain ⟨n₀, hpn₀, hsub⟩ := hUbas {q}ᶜ isClosed_singleton.isOpen_compl p hpq
    exact ⟨n₀, hpn₀, fun hq ↦ hsub hq rfl⟩
  let n₀ : ℕ := hsep_pq.choose
  have hpn₀ : p ∈ U n₀ := hsep_pq.choose_spec.1
  have hqn₀ : q ∉ U n₀ := hsep_pq.choose_spec.2
  let atom (x₀ : X) (j : ℕ) : Set X := if x₀ ∈ U j then U j else (U j)ᶜ
  have hatom_cl : ∀ x₀ j, IsClopen (atom x₀ j) := fun x₀ j ↦ by
    by_cases h : x₀ ∈ U j <;> simp [atom, h, hUcl j, (hUcl j).compl]
  have hatom_mem : ∀ x₀ j, x₀ ∈ atom x₀ j := fun x₀ j ↦ by
    by_cases h : x₀ ∈ U j <;> simp [atom, h]
  let A : ℕ → Set X := fun m ↦ C ∩ U n₀ ∩ ⋂ j : Fin (m + 1), atom p j.val
  let B : ℕ → Set X := fun m ↦ (C \ A 0) ∩ ⋂ j : Fin (m + 1), atom q j.val
  have hA_cl : IsClopen C → ∀ m, IsClopen (A m) := fun hCcl m ↦
    (hCcl.inter (hUcl n₀)).inter (isClopen_iInter_of_finite fun j ↦ hatom_cl p j.val)
  have hB_cl : IsClopen C → ∀ m, IsClopen (B m) := fun hCcl m ↦
    (hCcl.diff (hA_cl hCcl 0)).inter (isClopen_iInter_of_finite fun j ↦ hatom_cl q j.val)
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun m x hx ↦
    ⟨hx.1, mem_iInter.2 fun j ↦ mem_iInter.1 hx.2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩⟩
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun m x hx ↦
    ⟨hx.1, mem_iInter.2 fun j ↦ mem_iInter.1 hx.2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩⟩
  have hA_shell : ∀ x, x ∈ A 0 → x ≠ p → ∃ m, x ∉ A (m + 1) := fun x hx0 hne ↦ by
    by_contra hall; push Not at hall
    obtain ⟨j, hpj, hsub⟩ := hUbas {x}ᶜ isClosed_singleton.isOpen_compl p (Ne.symm hne)
    have hxj : x ∈ A j := by cases j with | zero => exact hx0 | succ k => exact hall k
    have hxj' : x ∈ atom p j := mem_iInter.1 hxj.2 ⟨j, Nat.lt_succ_self j⟩
    simp only [atom, hpj, ↓reduceIte] at hxj'
    exact hsub hxj' rfl
  have hB_shell : ∀ x, x ∈ B 0 → x ≠ q → ∃ m, x ∉ B (m + 1) := fun x hx0 hne ↦ by
    by_contra hall; push Not at hall
    obtain ⟨j, hqj, hsub⟩ := hUbas {x}ᶜ isClosed_singleton.isOpen_compl q (Ne.symm hne)
    have hxj : x ∈ B j := by cases j with | zero => exact hx0 | succ k => exact hall k
    have hxj' : x ∈ atom q j := mem_iInter.1 hxj.2 ⟨j, Nat.lt_succ_self j⟩
    simp only [atom, hqj, ↓reduceIte] at hxj'
    exact hsub hxj' rfl
  let idxA (x : X) (hx0 : x ∈ A 0) (hxp : x ≠ p) : ℕ := Nat.find (hA_shell x hx0 hxp)
  let idxB (x : X) (hx0 : x ∈ B 0) (hxq : x ≠ q) : ℕ := Nat.find (hB_shell x hx0 hxq)
  have hidxA_mem : ∀ x hx0 hxp, x ∈ A (idxA x hx0 hxp) \ A (idxA x hx0 hxp + 1) :=
    fun x hx0 hxp ↦ by
      refine ⟨?_, Nat.find_spec (hA_shell x hx0 hxp)⟩
      rcases Nat.eq_zero_or_pos (idxA x hx0 hxp) with h0 | hpos
      · rwa [h0]
      · have := Nat.find_min (hA_shell x hx0 hxp) (Nat.sub_lt hpos Nat.one_pos)
        push Not at this; rwa [Nat.sub_add_cancel hpos] at this
  have hidxB_mem : ∀ x hx0 hxq, x ∈ B (idxB x hx0 hxq) \ B (idxB x hx0 hxq + 1) :=
    fun x hx0 hxq ↦ by
      refine ⟨?_, Nat.find_spec (hB_shell x hx0 hxq)⟩
      rcases Nat.eq_zero_or_pos (idxB x hx0 hxq) with h0 | hpos
      · rwa [h0]
      · have := Nat.find_min (hB_shell x hx0 hxq) (Nat.sub_lt hpos Nat.one_pos)
        push Not at this; rwa [Nat.sub_add_cancel hpos] at this
  exact
    { p := p, q := q, hpC := hpC, hqC := hqC, hpq := hpq, A := A, B := B
      hA_sub := fun _ _ hx ↦ hx.1.1, hB_sub := fun _ _ hx ↦ hx.1.1
      hA_clopen := hA_cl, hB_clopen := hB_cl
      hpA := fun _ ↦ ⟨⟨hpC, hpn₀⟩, mem_iInter.2 fun j ↦ hatom_mem p j.val⟩
      hq_notA0 := fun hq ↦ hqn₀ hq.1.2
      hqB := fun _ ↦ ⟨⟨hqC, fun hq ↦ hqn₀ hq.1.2⟩, mem_iInter.2 fun j ↦ hatom_mem q j.val⟩
      hAB_disj := Set.disjoint_left.2 fun _ hxA hxB ↦ hxB.1.2 hxA
      hA_anti := hA_anti, hB_anti := hB_anti
      hA_basis := fun j hpj _ hx ↦ by
        simpa [atom, hpj] using mem_iInter.1 hx.2 ⟨j, Nat.lt_succ_self j⟩
      hB_basis := fun j hqj _ hx ↦ by
        simpa [atom, hqj] using mem_iInter.1 hx.2 ⟨j, Nat.lt_succ_self j⟩
      idxA := idxA, idxB := idxB, hidxA_mem := hidxA_mem, hidxB_mem := hidxB_mem
      hidxA_eq := fun x hx0 hxp m hm ↦ by
        have h1 := hidxA_mem x hx0 hxp
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h1.2 (hA_anti (Nat.succ_le_of_lt hlt) hm.1)
        · exact hm.2 (hA_anti (Nat.succ_le_of_lt hgt) h1.1)
      hidxB_eq := fun x hx0 hxq m hm ↦ by
        have h1 := hidxB_mem x hx0 hxq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h1.2 (hB_anti (Nat.succ_le_of_lt hlt) hm.1)
        · exact hm.2 (hB_anti (Nat.succ_le_of_lt hgt) h1.1) }

/-- Code assigned to `x ∈ X` by a `CellSplitCore` at stage `n`. -/
private noncomputable def CellSplitCore.code {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (x : X) : HerrlichCode := by
  classical
  exact if hxp : x = D.p then botCode
    else if hxq : x = D.q then topCode
    else if hxA : x ∈ D.A 0 then
      midCode (2 * -((D.idxA x hxA hxp : ℤ) + 1) + if x ∈ U n then 0 else 1)
    else if hxB : x ∈ D.B 0 then
      midCode (2 * ((D.idxB x hxB hxq : ℤ) + 1) + if x ∈ U n then 0 else 1)
    else midCode (if x ∈ U n then 0 else 1)

private theorem CellSplitCore.code_p {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) : D.code D.p = botCode := by
  simp [CellSplitCore.code]

private theorem CellSplitCore.code_q {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) : D.code D.q = topCode := by
  simp [CellSplitCore.code, D.hpq.symm]

private theorem CellSplitCore.code_eq_bot {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (x : X) : D.code x = botCode ↔ x = D.p := by
  classical
  constructor
  · intro h
    by_contra hxp
    by_cases hxq : x = D.q
    · subst hxq
      simp only [CellSplitCore.code, D.hpq.symm, ↓reduceDIte] at h
      exact botCode_lt_topCode.ne' h
    · by_cases hxA : x ∈ D.A 0
      · simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte] at h
        exact (botCode_lt_midCode _).ne' h
      · by_cases hxB : x ∈ D.B 0
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at h
          exact (botCode_lt_midCode _).ne' h
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at h
          exact (botCode_lt_midCode _).ne' h
  · rintro rfl; exact D.code_p

private theorem CellSplitCore.code_eq_top {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (x : X) : D.code x = topCode ↔ x = D.q := by
  classical
  constructor
  · intro h
    by_contra hxq
    by_cases hxp : x = D.p
    · subst hxp
      simp only [CellSplitCore.code, ↓reduceDIte] at h
      exact botCode_lt_topCode.ne h
    · by_cases hxA : x ∈ D.A 0
      · simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte] at h
        exact (midCode_lt_topCode _).ne h
      · by_cases hxB : x ∈ D.B 0
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at h
          exact (midCode_lt_topCode _).ne h
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at h
          exact (midCode_lt_topCode _).ne h
  · rintro rfl; exact D.code_q

private theorem CellSplitCore.code_lt_A {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (k : ℕ) (x : X) :
    D.code x < midCode (-2 * (k : ℤ)) ↔ x ∈ D.A k := by
  classical
  by_cases hxp : x = D.p
  · subst hxp; simp [D.code_p, botCode_lt_midCode, D.hpA k]
  · by_cases hxq : x = D.q
    · subst hxq
      have hqnot : D.q ∉ D.A k := fun hq ↦ D.hq_notA0 (D.hA_anti (Nat.zero_le k) hq)
      simp [D.code_q, hqnot, not_lt.2 (midCode_lt_topCode _).le]
    · by_cases hxA : x ∈ D.A 0
      · simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte, midCode_lt_midCode]
        have hmem := D.hidxA_mem x hxA hxp
        constructor
        · intro hlt
          have hge : k ≤ D.idxA x hxA hxp := by
            by_cases hUn : x ∈ U n <;> simp [hUn] at hlt <;> omega
          exact D.hA_anti hge hmem.1
        · intro hxk
          have hge : k ≤ D.idxA x hxA hxp := by
            by_contra hlt; push Not at hlt
            exact hmem.2 (D.hA_anti (Nat.succ_le_of_lt hlt) hxk)
          by_cases hUn : x ∈ U n <;> simp [hUn] <;> omega
      · have hxnot : x ∉ D.A k := fun hxk ↦ hxA (D.hA_anti (Nat.zero_le k) hxk)
        by_cases hxB : x ∈ D.B 0
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte, midCode_lt_midCode,
            hxnot, iff_false]
          by_cases hUn : x ∈ U n <;> simp [hUn] <;> omega
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte, midCode_lt_midCode,
            hxnot, iff_false]
          by_cases hUn : x ∈ U n
          · simp [hUn]
          · simp [hUn]; omega

private theorem CellSplitCore.code_gt_B {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (k : ℕ) (x : X) :
    midCode (2 * (k : ℤ) + 1) < D.code x ↔ x ∈ D.B k := by
  classical
  by_cases hxp : x = D.p
  · subst hxp
    have hpnot : D.p ∉ D.B k := fun hp ↦
      Set.disjoint_left.1 D.hAB_disj (D.hpA 0) (D.hB_anti (Nat.zero_le k) hp)
    simp [D.code_p, hpnot, not_lt.2 (botCode_lt_midCode _).le]
  · by_cases hxq : x = D.q
    · subst hxq; simp [D.code_q, midCode_lt_topCode, D.hqB k]
    · by_cases hxA : x ∈ D.A 0
      · have hxnot : x ∉ D.B k := fun hxk ↦
          Set.disjoint_left.1 D.hAB_disj hxA (D.hB_anti (Nat.zero_le k) hxk)
        simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte, midCode_lt_midCode,
          hxnot, iff_false]
        by_cases hUn : x ∈ U n <;> simp [hUn] <;> omega
      · by_cases hxB : x ∈ D.B 0
        · simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte, midCode_lt_midCode]
          have hmem := D.hidxB_mem x hxB hxq
          constructor
          · intro hlt
            have hge : k ≤ D.idxB x hxB hxq := by
              by_cases hUn : x ∈ U n <;> simp [hUn] at hlt <;> omega
            exact D.hB_anti hge hmem.1
          · intro hxk
            have hge : k ≤ D.idxB x hxB hxq := by
              by_contra hlt; push Not at hlt
              exact hmem.2 (D.hB_anti (Nat.succ_le_of_lt hlt) hxk)
            by_cases hUn : x ∈ U n <;> simp [hUn] <;> omega
        · have hxnot : x ∉ D.B k := fun hxk ↦ hxB (D.hB_anti (Nat.zero_le k) hxk)
          simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte, midCode_lt_midCode,
            hxnot, iff_false]
          by_cases hUn : x ∈ U n
          · simp [hUn]; omega
          · simp [hUn]

private theorem CellSplitCore.code_mid_clopen {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (hUn : IsClopen (U n)) (hCcl : IsClopen C) (z : ℤ) :
    IsClopen {x ∈ C | D.code x = midCode z} := by
  classical
  let paritySet : Set X := if z % 2 = 0 then U n else (U n)ᶜ
  have hpar_cl : IsClopen paritySet := by
    by_cases h : z % 2 = 0 <;> simp [paritySet, h, hUn, hUn.compl]
  by_cases hz0 : z < 0
  · let m : ℕ := ((-z - 1) / 2).toNat
    have hm_eq : (m : ℤ) = (-z - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have heq : {x ∈ C | D.code x = midCode z} = (D.A m \ D.A (m + 1)) ∩ paritySet := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨_, hcz⟩
        have hxp : x ≠ D.p := fun h ↦ by
          rw [h, D.code_p] at hcz; exact (botCode_lt_midCode z).ne hcz
        have hxq : x ≠ D.q := fun h ↦ by
          rw [h, D.code_q] at hcz; exact (midCode_lt_topCode z).ne' hcz
        have hxA : x ∈ D.A 0 := (D.code_lt_A 0 x).1 (by rw [hcz, midCode_lt_midCode]; omega)
        simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte] at hcz
        have hzeq := midCode_inj hcz
        have hmeq : D.idxA x hxA hxp = m := by
          by_cases hU : x ∈ U n <;> simp [hU] at hzeq <;> omega
        refine ⟨hmeq ▸ D.hidxA_mem x hxA hxp, ?_⟩
        by_cases hU : x ∈ U n
        · simp only [hU, ↓reduceIte, add_zero] at hzeq
          have : z % 2 = 0 := by omega
          simp [paritySet, this, hU]
        · simp only [hU, ↓reduceIte] at hzeq
          have : z % 2 ≠ 0 := by omega
          simp [paritySet, this, hU]
      · rintro ⟨⟨hxm, hxm1⟩, hxpar⟩
        have hxA : x ∈ D.A 0 := D.hA_anti (Nat.zero_le m) hxm
        have hxp : x ≠ D.p := fun h ↦ hxm1 (h ▸ D.hpA (m + 1))
        have hxq : x ≠ D.q := fun h ↦ D.hq_notA0 (h ▸ hxA)
        refine ⟨D.hA_sub m hxm, ?_⟩
        simp only [CellSplitCore.code, hxp, hxq, hxA, ↓reduceDIte,
          D.hidxA_eq x hxA hxp m ⟨hxm, hxm1⟩]
        congr 1
        by_cases hev : z % 2 = 0
        · simp only [paritySet, hev, ↓reduceIte] at hxpar
          simp only [hxpar, ↓reduceIte, add_zero]; omega
        · simp only [paritySet, hev, ↓reduceIte, mem_compl_iff] at hxpar
          simp only [hxpar, ↓reduceIte]; omega
    rw [heq]
    exact ((D.hA_clopen hCcl m).diff (D.hA_clopen hCcl (m + 1))).inter hpar_cl
  · by_cases hz2 : z < 2
    · have heq : {x ∈ C | D.code x = midCode z} = (C \ (D.A 0 ∪ D.B 0)) ∩ paritySet := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff, mem_union, not_or]
        constructor
        · rintro ⟨hxC, hcz⟩
          have hxp : x ≠ D.p := fun h ↦ by
            rw [h, D.code_p] at hcz; exact (botCode_lt_midCode z).ne hcz
          have hxq : x ≠ D.q := fun h ↦ by
            rw [h, D.code_q] at hcz; exact (midCode_lt_topCode z).ne' hcz
          have hxA : x ∉ D.A 0 := fun hA ↦ by
            have := (D.code_lt_A 0 x).2 hA; rw [hcz, midCode_lt_midCode] at this; omega
          have hxB : x ∉ D.B 0 := fun hB ↦ by
            have := (D.code_gt_B 0 x).2 hB; rw [hcz, midCode_lt_midCode] at this; omega
          simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at hcz
          have hzeq := midCode_inj hcz
          refine ⟨⟨hxC, hxA, hxB⟩, ?_⟩
          by_cases hU : x ∈ U n
          · simp only [hU, ↓reduceIte] at hzeq
            have : z % 2 = 0 := by omega
            simp [paritySet, this, hU]
          · simp only [hU, ↓reduceIte] at hzeq
            have : z % 2 ≠ 0 := by omega
            simp [paritySet, this, hU]
        · rintro ⟨⟨hxC, hxA, hxB⟩, hxpar⟩
          have hxp : x ≠ D.p := fun h ↦ hxA (h ▸ D.hpA 0)
          have hxq : x ≠ D.q := fun h ↦ hxB (h ▸ D.hqB 0)
          refine ⟨hxC, ?_⟩
          simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte]
          congr 1
          by_cases hev : z % 2 = 0
          · simp only [paritySet, hev, ↓reduceIte] at hxpar
            simp only [hxpar, ↓reduceIte]; omega
          · simp only [paritySet, hev, ↓reduceIte, mem_compl_iff] at hxpar
            simp only [hxpar, ↓reduceIte]; omega
      rw [heq]
      exact (hCcl.diff ((D.hA_clopen hCcl 0).union (D.hB_clopen hCcl 0))).inter hpar_cl
    · let m : ℕ := ((z - 2) / 2).toNat
      have hm_eq : (m : ℤ) = (z - 2) / 2 := Int.toNat_of_nonneg (by omega)
      have heq : {x ∈ C | D.code x = midCode z} = (D.B m \ D.B (m + 1)) ∩ paritySet := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨_, hcz⟩
          have hxp : x ≠ D.p := fun h ↦ by
            rw [h, D.code_p] at hcz; exact (botCode_lt_midCode z).ne hcz
          have hxq : x ≠ D.q := fun h ↦ by
            rw [h, D.code_q] at hcz; exact (midCode_lt_topCode z).ne' hcz
          have hxB : x ∈ D.B 0 := (D.code_gt_B 0 x).1 (by rw [hcz, midCode_lt_midCode]; omega)
          have hxA : x ∉ D.A 0 := Set.disjoint_right.1 D.hAB_disj hxB
          simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte] at hcz
          have hzeq := midCode_inj hcz
          have hmeq : D.idxB x hxB hxq = m := by
            by_cases hU : x ∈ U n <;> simp [hU] at hzeq <;> omega
          refine ⟨hmeq ▸ D.hidxB_mem x hxB hxq, ?_⟩
          by_cases hU : x ∈ U n
          · simp only [hU, ↓reduceIte, add_zero] at hzeq
            have : z % 2 = 0 := by omega
            simp [paritySet, this, hU]
          · simp only [hU, ↓reduceIte] at hzeq
            have : z % 2 ≠ 0 := by omega
            simp [paritySet, this, hU]
        · rintro ⟨⟨hxm, hxm1⟩, hxpar⟩
          have hxB : x ∈ D.B 0 := D.hB_anti (Nat.zero_le m) hxm
          have hxA : x ∉ D.A 0 := Set.disjoint_right.1 D.hAB_disj hxB
          have hxp : x ≠ D.p := fun h ↦ hxA (h ▸ D.hpA 0)
          have hxq : x ≠ D.q := fun h ↦ hxm1 (h ▸ D.hqB (m + 1))
          refine ⟨D.hB_sub m hxm, ?_⟩
          simp only [CellSplitCore.code, hxp, hxq, hxA, hxB, ↓reduceDIte,
            D.hidxB_eq x hxB hxq m ⟨hxm, hxm1⟩]
          congr 1
          by_cases hev : z % 2 = 0
          · simp only [paritySet, hev, ↓reduceIte] at hxpar
            simp only [hxpar, ↓reduceIte, add_zero]; omega
          · simp only [paritySet, hev, ↓reduceIte, mem_compl_iff] at hxpar
            simp only [hxpar, ↓reduceIte]; omega
      rw [heq]
      exact ((D.hB_clopen hCcl m).diff (D.hB_clopen hCcl (m + 1))).inter hpar_cl

private theorem CellSplitCore.code_lt_clopen {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) (hUn : IsClopen (U n)) (hCcl : IsClopen C) (z : ℤ) :
    IsClopen {x ∈ C | D.code x < midCode z} := by
  have hstep : ∀ w : ℤ, IsClopen {x ∈ C | D.code x < midCode w} →
      IsClopen {x ∈ C | D.code x < midCode (w + 1)} := fun w hw ↦ by
    have heq : {x ∈ C | D.code x < midCode (w + 1)} =
        {x ∈ C | D.code x < midCode w} ∪ {x ∈ C | D.code x = midCode w} := by
      ext x
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hxC, hlt⟩
        rcases herrlichCode_cases (D.code x) with h0 | h1 | ⟨t, ht⟩
        · exact Or.inl ⟨hxC, h0 ▸ botCode_lt_midCode w⟩
        · rw [h1] at hlt; exact absurd hlt (not_lt.2 (midCode_lt_topCode _).le)
        · rw [ht, midCode_lt_midCode] at hlt
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hlt) with htw | rfl
          · exact Or.inl ⟨hxC, ht ▸ midCode_lt_midCode.2 htw⟩
          · exact Or.inr ⟨hxC, ht⟩
      · rintro (⟨hxC, hlt⟩ | ⟨hxC, heq⟩)
        · exact ⟨hxC, hlt.trans (midCode_lt_midCode.2 (lt_add_one w))⟩
        · exact ⟨hxC, heq ▸ midCode_lt_midCode.2 (lt_add_one w)⟩
    rw [heq]; exact hw.union (D.code_mid_clopen hUn hCcl w)
  have heven_neg : ∀ k : ℕ, IsClopen {x ∈ C | D.code x < midCode (-2 * (k : ℤ))} := fun k ↦ by
    have heq : {x ∈ C | D.code x < midCode (-2 * (k : ℤ))} = D.A k := by
      ext x; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨_, hlt⟩ ↦ (D.code_lt_A k x).1 hlt,
        fun hxk ↦ ⟨D.hA_sub k hxk, (D.code_lt_A k x).2 hxk⟩⟩
    rw [heq]; exact D.hA_clopen hCcl k
  have heven_pos : ∀ k : ℕ, IsClopen {x ∈ C | D.code x < midCode (2 * (k : ℤ) + 2)} := fun k ↦ by
    have heq : {x ∈ C | D.code x < midCode (2 * (k : ℤ) + 2)} = C \ D.B k := by
      ext x; simp only [mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hxC, hlt⟩
        refine ⟨hxC, fun hxk ↦ ?_⟩
        have hgt := (D.code_gt_B k x).2 hxk
        rcases herrlichCode_cases (D.code x) with h0 | h1 | ⟨t, ht⟩
        · rw [h0] at hgt; exact not_lt.2 (botCode_lt_midCode _).le hgt
        · rw [h1] at hlt; exact not_lt.2 (midCode_lt_topCode _).le hlt
        · rw [ht, midCode_lt_midCode] at hlt hgt; omega
      · rintro ⟨hxC, hxk⟩
        refine ⟨hxC, lt_of_le_of_lt (not_lt.1 fun h ↦ hxk ((D.code_gt_B k x).1 h))
          (midCode_lt_midCode.2 (by omega))⟩
    rw [heq]; exact hCcl.diff (D.hB_clopen hCcl k)
  by_cases hz0 : z ≤ 0
  · let k : ℕ := ((-z + 1) / 2).toNat
    have hk : (k : ℤ) = (-z + 1) / 2 := Int.toNat_of_nonneg (by omega)
    by_cases hev : z % 2 = 0
    · rw [show z = -2 * (k : ℤ) by omega]; exact heven_neg k
    · rw [show z = -2 * (k : ℤ) + 1 by omega]; exact hstep (-2 * (k : ℤ)) (heven_neg k)
  · by_cases hz1 : z = 1
    · rw [hz1]; simpa using hstep 0 (by simpa using heven_neg 0)
    · let k : ℕ := ((z - 2) / 2).toNat
      have hk : (k : ℤ) = (z - 2) / 2 := Int.toNat_of_nonneg (by omega)
      by_cases hev : z % 2 = 0
      · rw [show z = 2 * (k : ℤ) + 2 by omega]; exact heven_pos k
      · rw [show z = (2 * (k : ℤ) + 2) + 1 by omega]
        exact hstep (2 * (k : ℤ) + 2) (heven_pos k)

private theorem CellSplitCore.code_sep_Un {U : ℕ → Set X} {n : ℕ} {C : Set X}
    (D : CellSplitCore X U n C) {x y : X} (hxy : D.code x = D.code y) :
    x ∈ U n ↔ y ∈ U n := by
  classical
  by_cases hxp : x = D.p
  · have hyp : y = D.p := (D.code_eq_bot y).1 (hxy.symm.trans (hxp ▸ D.code_p))
    rw [hxp, hyp]
  · by_cases hxq : x = D.q
    · have hyq : y = D.q := (D.code_eq_top y).1 (hxy.symm.trans (hxq ▸ D.code_q))
      rw [hxq, hyq]
    · have hyp : y ≠ D.p := fun h ↦ hxp ((D.code_eq_bot x).1 (hxy.trans (h ▸ D.code_p)))
      have hyq : y ≠ D.q := fun h ↦ hxq ((D.code_eq_top x).1 (hxy.trans (h ▸ D.code_q)))
      have hpar : ∀ a : X, a ≠ D.p → a ≠ D.q →
          ∃ z : ℤ, D.code a = midCode z ∧ (z % 2 = 0 ↔ a ∈ U n) := fun a hap haq ↦ by
        by_cases haA : a ∈ D.A 0
        · refine ⟨2 * -((D.idxA a haA hap : ℤ) + 1) + if a ∈ U n then 0 else 1, ?_, ?_⟩
          · simp [CellSplitCore.code, hap, haq, haA]
          · by_cases hUn : a ∈ U n <;> simp [hUn]
        · by_cases haB : a ∈ D.B 0
          · refine ⟨2 * ((D.idxB a haB haq : ℤ) + 1) + if a ∈ U n then 0 else 1, ?_, ?_⟩
            · simp [CellSplitCore.code, hap, haq, haA, haB]
            · by_cases hUn : a ∈ U n
              · simp [hUn]
              · simp [hUn]
          · refine ⟨if a ∈ U n then 0 else 1, ?_, ?_⟩
            · simp [CellSplitCore.code, hap, haq, haA, haB]
            · by_cases hUn : a ∈ U n <;> simp [hUn]
      obtain ⟨zx, hzx, hpx⟩ := hpar x hxp hxq
      obtain ⟨zy, hzy, hpy⟩ := hpar y hyp hyq
      rw [← hpx, midCode_inj (hzx.symm.trans (hxy.trans hzy)), hpy]

omit [TopologicalSpace X] in
/-- Construct a `LinearOrder` on `X` from an injective sequence of codes `f : X → ℕ → HerrlichCode`
using the lexicographic order. -/
private theorem exists_lexLinearOrderOfInjective (f : X → ℕ → HerrlichCode)
    (hinj : Injective f) :
    ∃ o : LinearOrder X, ∀ x y,
      o.lt x y ↔ ∃ n : ℕ, (∀ i < n, f x i = f y i) ∧ f x n < f y n := by
  classical
  let lt : X → X → Prop := fun x y ↦
    ∃ n : ℕ, (∀ i < n, f x i = f y i) ∧ f x n < f y n
  let le : X → X → Prop := fun x y ↦ x = y ∨ lt x y
  have hlt_irrefl : ∀ x, ¬lt x x := fun x ⟨n, _, hlt⟩ ↦ lt_irrefl _ hlt
  have hlt_trans : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z ⟨n, hne, hnl⟩ ⟨m, hme, hml⟩
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact ⟨n, fun i hi ↦ (hne i hi).trans (hme i (hi.trans hlt)), (hme n hlt) ▸ hnl⟩
    · exact ⟨n, fun i hi ↦ (hne i hi).trans (hme i hi), hnl.trans hml⟩
    · exact ⟨m, fun i hi ↦ (hne i (hi.trans hgt)).trans (hme i hi), (hne m hgt).symm ▸ hml⟩
  have hlt_total : ∀ x y, x ≠ y → lt x y ∨ lt y x := by
    intro x y hne
    have hex : ∃ n, f x n ≠ f y n := by
      by_contra hall; push Not at hall; exact hne (hinj (funext hall))
    let n := Nat.find hex
    have hmin : ∀ i < n, f x i = f y i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
    rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
    · exact Or.inl ⟨n, hmin, hlt⟩
    · exact Or.inr ⟨n, fun i hi ↦ (hmin i hi).symm, hgt⟩
  refine ⟨
    { le := le, lt := lt
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | h1
        · exact hbc
        · rcases hbc with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hlt_trans a b c h1 h2)
      lt_iff_le_not_ge := fun a b ↦ by
        refine ⟨fun h ↦ ⟨Or.inr h, fun hba ↦ ?_⟩, fun ⟨hab, hnot⟩ ↦ ?_⟩
        · rcases hba with rfl | hba
          · exact hlt_irrefl _ h
          · exact hlt_irrefl _ (hlt_trans a b a h hba)
        · rcases hab with rfl | hab
          · exact absurd (Or.inl rfl) hnot
          · exact hab
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | h1
        · rfl
        · rcases hba with rfl | h2
          · rfl
          · exact absurd (hlt_trans a b a h1 h2) (hlt_irrefl a)
      le_total := fun a b ↦ by
        by_cases h : a = b
        · exact Or.inl (Or.inl h)
        · rcases hlt_total a b h with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
      toDecidableLE := Classical.decRel le
      toDecidableEq := Classical.decEq X
      toDecidableLT := Classical.decRel lt }, fun _ _ ↦ Iff.rfl⟩

/-- Single step code of a cell `C` at stage `n` in Herrlich's tree. -/
private noncomputable def herrlichStep [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (C : Set X) (x : X) : HerrlichCode := by
  classical
  exact if hC : C.Nontrivial then
    (mkCellSplitCore U hUcl hUbas n C hC).code x
  else botCode

/-- Recursive prefix function for Herrlich's clopen-partition tree. -/
private noncomputable def herrlichPrefix [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W) :
    (n : ℕ) → X → (Fin n → HerrlichCode)
  | 0, _ => Fin.elim0
  | n + 1, x =>
    let prev := herrlichPrefix U hUcl hUbas n
    Fin.snoc (prev x) (herrlichStep U hUcl hUbas n {y : X | prev y = prev x} x)

/-- Cell of `x` at stage `n` in Herrlich's clopen-partition tree. -/
private noncomputable def herrlichCell [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (x : X) : Set X :=
  {y : X | herrlichPrefix U hUcl hUbas n y = herrlichPrefix U hUcl hUbas n x}

/-- Level-`n` code of `x` in Herrlich's tree. -/
private noncomputable def herrlichCode [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (x : X) (n : ℕ) : HerrlichCode :=
  herrlichStep U hUcl hUbas n (herrlichCell U hUcl hUbas n x) x

private theorem herrlichPrefix_eq_iff [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (x y : X) :
    herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ↔
      ∀ i < n, herrlichCode U hUcl hUbas x i = herrlichCode U hUcl hUbas y i := by
  induction n with
  | zero => simp [herrlichPrefix]
  | succ n ih =>
    change Fin.snoc (α := fun _ ↦ HerrlichCode) (herrlichPrefix U hUcl hUbas n x)
        (herrlichCode U hUcl hUbas x n) =
      Fin.snoc (α := fun _ ↦ HerrlichCode) (herrlichPrefix U hUcl hUbas n y)
        (herrlichCode U hUcl hUbas y n) ↔ _
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
      · have hprev : herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y := by
          ext j; simpa [Fin.snoc_castSucc] using congrFun h j.castSucc
        exact ih.1 hprev i hlt
      · rw [heq]; simpa [Fin.snoc_last] using congrFun h (Fin.last n)
    · intro h
      have hprev := ih.2 fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      rw [hprev, h n (Nat.lt_succ_self n)]

private theorem herrlichCode_on_cell [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (x : X) (hnt : (herrlichCell U hUcl hUbas n x).Nontrivial)
    {y : X} (hy : y ∈ herrlichCell U hUcl hUbas n x) :
    herrlichCode U hUcl hUbas y n =
      (mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt).code y := by
  have hce : herrlichCell U hUcl hUbas n y = herrlichCell U hUcl hUbas n x := by
    ext z
    change herrlichPrefix U hUcl hUbas n z = herrlichPrefix U hUcl hUbas n y ↔
      herrlichPrefix U hUcl hUbas n z = herrlichPrefix U hUcl hUbas n x
    have hy' : herrlichPrefix U hUcl hUbas n y = herrlichPrefix U hUcl hUbas n x := hy
    rw [hy']
  dsimp only [herrlichCode, herrlichStep]
  rw [hce]
  simp only [hnt, ↓reduceDIte]

private theorem herrlichCode_injective [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W) :
    Injective (herrlichCode U hUcl hUbas) := by
  intro x y hxy
  by_contra hne
  obtain ⟨k, hxk, hksub⟩ := hUbas {y}ᶜ isClosed_singleton.isOpen_compl x hne
  have hyk : y ∉ U k := fun hy ↦ hksub hy rfl
  have hpref_k : herrlichPrefix U hUcl hUbas k x = herrlichPrefix U hUcl hUbas k y :=
    (herrlichPrefix_eq_iff U hUcl hUbas k x y).2 fun i _ ↦ congrFun hxy i
  have hnt : (herrlichCell U hUcl hUbas k x).Nontrivial := ⟨x, rfl, y, hpref_k.symm, hne⟩
  have hceq : (mkCellSplitCore U hUcl hUbas k (herrlichCell U hUcl hUbas k x) hnt).code x =
      (mkCellSplitCore U hUcl hUbas k (herrlichCell U hUcl hUbas k x) hnt).code y := by
    rw [← herrlichCode_on_cell U hUcl hUbas k x hnt rfl,
      ← herrlichCode_on_cell U hUcl hUbas k x hnt hpref_k.symm]
    exact congrFun hxy k
  exact hyk ((mkCellSplitCore U hUcl hUbas k (herrlichCell U hUcl hUbas k x) hnt).code_sep_Un
    hceq |>.1 hxk)

private theorem herrlichCell_clopen [T1Space X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (n : ℕ) (x : X) (hnt : (herrlichCell U hUcl hUbas n x).Nontrivial) :
    IsClopen (herrlichCell U hUcl hUbas n x) := by
  induction n with
  | zero =>
    have heq : herrlichCell U hUcl hUbas 0 x = univ := by ext y; simp [herrlichCell, herrlichPrefix]
    rw [heq]; exact isClopen_univ
  | succ n ih =>
    have hsub : herrlichCell U hUcl hUbas (n + 1) x ⊆ herrlichCell U hUcl hUbas n x := fun y hy ↦ by
      rw [herrlichCell, mem_ofPred_eq, herrlichPrefix_eq_iff] at hy ⊢
      exact fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)
    have hnt_n : (herrlichCell U hUcl hUbas n x).Nontrivial := hnt.mono hsub
    have hcl_n := ih hnt_n
    let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt_n
    have hcell_eq : herrlichCell U hUcl hUbas (n + 1) x =
        {y ∈ herrlichCell U hUcl hUbas n x | D.code y = herrlichCode U hUcl hUbas x n} := by
      ext y
      simp only [herrlichCell, mem_ofPred_eq, herrlichPrefix_eq_iff]
      constructor
      · intro hy
        have hyn : y ∈ herrlichCell U hUcl hUbas n x :=
          (herrlichPrefix_eq_iff U hUcl hUbas n y x).2 fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)
        refine ⟨fun i hi ↦ hy i (Nat.lt_succ_of_lt hi), ?_⟩
        change (mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt_n).code y =
          herrlichCode U hUcl hUbas x n
        rw [← herrlichCode_on_cell U hUcl hUbas n x hnt_n hyn]
        exact hy n (Nat.lt_succ_self n)
      · rintro ⟨hyn, hdy⟩ i hi
        have hyn' : y ∈ herrlichCell U hUcl hUbas n x :=
          (herrlichPrefix_eq_iff U hUcl hUbas n y x).2 hyn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · exact hyn i hlt
        · rw [heq]
          exact (herrlichCode_on_cell U hUcl hUbas n x hnt_n hyn').trans hdy
    rcases herrlichCode_cases (herrlichCode U hUcl hUbas x n) with hbot | htop | ⟨z, hz⟩
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := hnt
      rw [hcell_eq] at ha hb
      exact hab (((D.code_eq_bot a).1 (ha.2.trans hbot)).trans
        ((D.code_eq_bot b).1 (hb.2.trans hbot)).symm)
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := hnt
      rw [hcell_eq] at ha hb
      exact hab (((D.code_eq_top a).1 (ha.2.trans htop)).trans
        ((D.code_eq_top b).1 (hb.2.trans htop)).symm)
    · rw [hcell_eq, hz]; exact D.code_mid_clopen (hUcl n) hcl_n z

private theorem herrlichCell_minmax [T1Space X] [o : LinearOrder X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (hlt : ∀ x y, x < y ↔ ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
      herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n)
    (n : ℕ) (x : X) :
    (∃ m ∈ herrlichCell U hUcl hUbas n x, ∀ y ∈ herrlichCell U hUcl hUbas n x, m ≤ y) ∧
    (∃ M ∈ herrlichCell U hUcl hUbas n x, ∀ y ∈ herrlichCell U hUcl hUbas n x, y ≤ M) := by
  by_cases hnt : (herrlichCell U hUcl hUbas n x).Nontrivial
  · let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt
    refine ⟨⟨D.p, D.hpC, fun y hy ↦ ?_⟩, ⟨D.q, D.hqC, fun y hy ↦ ?_⟩⟩
    · by_cases hyp : y = D.p
      · exact hyp ▸ le_rfl
      · refine le_of_lt ((hlt D.p y).2 ⟨n, D.hpC.trans hy.symm, ?_⟩)
        rw [herrlichCode_on_cell U hUcl hUbas n x hnt D.hpC,
          herrlichCode_on_cell U hUcl hUbas n x hnt hy, D.code_p]
        exact lt_of_le_of_ne (botCode_le _) fun h ↦ hyp ((D.code_eq_bot y).1 h.symm)
    · by_cases hyq : y = D.q
      · exact hyq ▸ le_rfl
      · refine le_of_lt ((hlt y D.q).2 ⟨n, hy.trans D.hqC.symm, ?_⟩)
        rw [herrlichCode_on_cell U hUcl hUbas n x hnt D.hqC,
          herrlichCode_on_cell U hUcl hUbas n x hnt hy, D.code_q]
        exact lt_of_le_of_ne (le_topCode _) fun h ↦ hyq ((D.code_eq_top y).1 h)
  · have hsub := Set.not_nontrivial_iff.1 hnt
    exact ⟨⟨x, rfl, fun y hy ↦ (hsub hy rfl).symm ▸ le_rfl⟩,
           ⟨x, rfl, fun y hy ↦ (hsub hy rfl) ▸ le_rfl⟩⟩

private theorem herrlich_min_above [T1Space X] [LinearOrder X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (hlt : ∀ x y, x < y ↔ ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
      herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n)
    (n : ℕ) (x : X) (hnt : (herrlichCell U hUcl hUbas n x).Nontrivial) (z₀ : ℤ) :
    ∃ u ∈ herrlichCell U hUcl hUbas n x, ∀ y ∈ herrlichCell U hUcl hUbas n x,
      ((mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt).code y < midCode z₀ ↔
        y < u) := by
  classical
  let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt
  let S : Set ℕ := {k : ℕ | ∃ y ∈ herrlichCell U hUcl hUbas n x, D.code y = midCode (z₀ + (k : ℤ))}
  by_cases hSne : S.Nonempty
  · let kmin := Nat.find hSne
    obtain ⟨w, hwC, hwc⟩ := Nat.find_spec hSne
    obtain ⟨u, huC1, humin⟩ := (herrlichCell_minmax U hUcl hUbas hlt (n + 1) w).1
    have huC : u ∈ herrlichCell U hUcl hUbas n x :=
      ((herrlichPrefix_eq_iff U hUcl hUbas n u w).2 fun i hi ↦
        (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) u w).1 huC1 i (Nat.lt_succ_of_lt hi)).trans hwC
    have huc : D.code u = midCode (z₀ + (kmin : ℤ)) := by
      have h1 := (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) u w).1 huC1 n (Nat.lt_succ_self n)
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt huC,
        herrlichCode_on_cell U hUcl hUbas n x hnt hwC] at h1
      exact h1.trans hwc
    refine ⟨u, huC, fun y hyC ↦ ⟨fun hlt_y ↦ ?_, fun hyu ↦ ?_⟩⟩
    · refine (hlt y u).2 ⟨n, hyC.trans huC.symm, ?_⟩
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt hyC,
        herrlichCode_on_cell U hUcl hUbas n x hnt huC, huc]
      exact hlt_y.trans_le (by simp only [midCode, WithBot.coe_le_coe, WithTop.coe_le_coe]; omega)
    · by_contra hnot
      have hge : midCode z₀ ≤ D.code y := not_lt.1 hnot
      have hcy_ge : D.code u ≤ D.code y := by
        rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨t, ht⟩
        · rw [h0] at hge; exact absurd hge (not_le.2 (botCode_lt_midCode _))
        · rw [h1]; exact le_topCode _
        · rw [ht] at hge ⊢
          have htz : z₀ ≤ t := by simpa [midCode] using hge
          let k : ℕ := (t - z₀).toNat
          have hkmin : kmin ≤ k :=
            Nat.find_min' hSne ⟨y, hyC, (show z₀ + (k : ℤ) = t by omega).symm ▸ ht⟩
          rw [huc]; simp only [midCode, WithBot.coe_le_coe, WithTop.coe_le_coe]; omega
      rcases lt_or_eq_of_le hcy_ge with hgt | heq
      · exact lt_asymm hyu ((hlt u y).2 ⟨n, huC.trans hyC.symm, by
          rw [herrlichCode_on_cell U hUcl hUbas n x hnt huC,
            herrlichCode_on_cell U hUcl hUbas n x hnt hyC]; exact hgt⟩)
      · have hyC1 : y ∈ herrlichCell U hUcl hUbas (n + 1) w := by
          rw [herrlichCell, mem_ofPred_eq, herrlichPrefix_eq_iff]
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlti | heqi
          · exact (herrlichPrefix_eq_iff U hUcl hUbas n y w).1 (hyC.trans hwC.symm) i hlti
          · rw [heqi, herrlichCode_on_cell U hUcl hUbas n x hnt hyC,
              herrlichCode_on_cell U hUcl hUbas n x hnt hwC, ← heq, huc, hwc]
        exact not_lt_of_ge (humin y hyC1) hyu
  · refine ⟨D.q, D.hqC, fun y hyC ↦ ⟨fun hlt_y ↦ ?_, fun hyq ↦ ?_⟩⟩
    · refine (hlt y D.q).2 ⟨n, hyC.trans D.hqC.symm, ?_⟩
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt hyC,
        herrlichCode_on_cell U hUcl hUbas n x hnt D.hqC, D.code_q]
      exact hlt_y.trans (midCode_lt_topCode z₀)
    · by_contra hnot
      have hge : midCode z₀ ≤ D.code y := not_lt.1 hnot
      rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨t, ht⟩
      · rw [h0] at hge; exact absurd hge (not_le.2 (botCode_lt_midCode _))
      · exact lt_irrefl _ (((D.code_eq_top y).1 h1) ▸ hyq)
      · rw [ht] at hge
        have htz : z₀ ≤ t := by simpa [midCode] using hge
        let k : ℕ := (t - z₀).toNat
        exact hSne ⟨k, y, hyC, (show z₀ + (k : ℤ) = t by omega).symm ▸ ht⟩

private theorem herrlich_max_below [T1Space X] [LinearOrder X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (hlt : ∀ x y, x < y ↔ ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
      herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n)
    (n : ℕ) (x : X) (hnt : (herrlichCell U hUcl hUbas n x).Nontrivial) (z₀ : ℤ) :
    ∃ v ∈ herrlichCell U hUcl hUbas n x, ∀ y ∈ herrlichCell U hUcl hUbas n x,
      (midCode z₀ < (mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt).code y ↔
        v < y) := by
  classical
  let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt
  let T : Set ℕ := {k : ℕ | ∃ y ∈ herrlichCell U hUcl hUbas n x, D.code y = midCode (z₀ - (k : ℤ))}
  by_cases hTne : T.Nonempty
  · let kmin := Nat.find hTne
    obtain ⟨w, hwC, hwc⟩ := Nat.find_spec hTne
    obtain ⟨v, hvC1, hvmax⟩ := (herrlichCell_minmax U hUcl hUbas hlt (n + 1) w).2
    have hvC : v ∈ herrlichCell U hUcl hUbas n x :=
      ((herrlichPrefix_eq_iff U hUcl hUbas n v w).2 fun i hi ↦
        (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) v w).1 hvC1 i (Nat.lt_succ_of_lt hi)).trans hwC
    have hvc : D.code v = midCode (z₀ - (kmin : ℤ)) := by
      have h1 := (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) v w).1 hvC1 n (Nat.lt_succ_self n)
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt hvC,
        herrlichCode_on_cell U hUcl hUbas n x hnt hwC] at h1
      exact h1.trans hwc
    refine ⟨v, hvC, fun y hyC ↦ ⟨fun hgt_y ↦ ?_, fun hvy ↦ ?_⟩⟩
    · refine (hlt v y).2 ⟨n, hvC.trans hyC.symm, ?_⟩
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt hvC,
        herrlichCode_on_cell U hUcl hUbas n x hnt hyC, hvc]
      exact lt_of_le_of_lt
        (by simp only [midCode, WithBot.coe_le_coe, WithTop.coe_le_coe]; omega) hgt_y
    · by_contra hnot
      have hle : D.code y ≤ midCode z₀ := not_lt.1 hnot
      have hcy_le : D.code y ≤ D.code v := by
        rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨t, ht⟩
        · rw [h0]; exact botCode_le _
        · rw [h1] at hle; exact absurd hle (not_le.2 (midCode_lt_topCode _))
        · rw [ht] at hle ⊢
          have htz : t ≤ z₀ := by simpa [midCode] using hle
          let k : ℕ := (z₀ - t).toNat
          have hkmin : kmin ≤ k :=
            Nat.find_min' hTne ⟨y, hyC, (show z₀ - (k : ℤ) = t by omega).symm ▸ ht⟩
          rw [hvc]; simp only [midCode, WithBot.coe_le_coe, WithTop.coe_le_coe]; omega
      rcases lt_or_eq_of_le hcy_le with hlt_y | heq
      · exact lt_asymm hvy ((hlt y v).2 ⟨n, hyC.trans hvC.symm, by
          rw [herrlichCode_on_cell U hUcl hUbas n x hnt hyC,
            herrlichCode_on_cell U hUcl hUbas n x hnt hvC]; exact hlt_y⟩)
      · have hyC1 : y ∈ herrlichCell U hUcl hUbas (n + 1) w := by
          rw [herrlichCell, mem_ofPred_eq, herrlichPrefix_eq_iff]
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlti | heqi
          · exact (herrlichPrefix_eq_iff U hUcl hUbas n y w).1 (hyC.trans hwC.symm) i hlti
          · rw [heqi, herrlichCode_on_cell U hUcl hUbas n x hnt hyC,
              herrlichCode_on_cell U hUcl hUbas n x hnt hwC, heq, hvc, hwc]
        exact not_lt_of_ge (hvmax y hyC1) hvy
  · refine ⟨D.p, D.hpC, fun y hyC ↦ ⟨fun hgt_y ↦ ?_, fun hpy ↦ ?_⟩⟩
    · refine (hlt D.p y).2 ⟨n, D.hpC.trans hyC.symm, ?_⟩
      rw [herrlichCode_on_cell U hUcl hUbas n x hnt D.hpC,
        herrlichCode_on_cell U hUcl hUbas n x hnt hyC, D.code_p]
      exact (botCode_lt_midCode z₀).trans hgt_y
    · by_contra hnot
      have hle : D.code y ≤ midCode z₀ := not_lt.1 hnot
      rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨t, ht⟩
      · exact lt_irrefl _ (((D.code_eq_bot y).1 h0) ▸ hpy)
      · rw [h1] at hle; exact absurd hle (not_le.2 (midCode_lt_topCode _))
      · rw [ht] at hle
        have htz : t ≤ z₀ := by simpa [midCode] using hle
        let k : ℕ := (z₀ - t).toNat
        exact hTne ⟨k, y, hyC, (show z₀ - (k : ℤ) = t by omega).symm ▸ ht⟩

private theorem herrlichCell_ordOpen [T1Space X] [LinearOrder X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (hlt : ∀ x y, x < y ↔ ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
      herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n)
    (n : ℕ) (x : X)
    (hmid : ∀ j < n, (herrlichCell U hUcl hUbas j x).Nontrivial ∧
      ∃ z, herrlichCode U hUcl hUbas x j = midCode z) :
    @IsOpen X (Preorder.topology X) (herrlichCell U hUcl hUbas n x) := by
  induction n with
  | zero =>
    have heq : herrlichCell U hUcl hUbas 0 x = univ := by ext y; simp [herrlichCell, herrlichPrefix]
    rw [heq]; exact @isOpen_univ X (Preorder.topology X)
  | succ n ih =>
    have hopen_n := ih fun j hj ↦ hmid j (Nat.lt_succ_of_lt hj)
    obtain ⟨hnt_n, z, hz⟩ := hmid n (Nat.lt_succ_self n)
    obtain ⟨u, _, hu⟩ := herrlich_min_above U hUcl hUbas hlt n x hnt_n (z + 1)
    obtain ⟨v, _, hv⟩ := herrlich_max_below U hUcl hUbas hlt n x hnt_n (z - 1)
    have heq : herrlichCell U hUcl hUbas (n + 1) x =
        herrlichCell U hUcl hUbas n x ∩ (Iio u ∩ Ioi v) := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Ioi]
      constructor
      · intro hy
        have hyn : y ∈ herrlichCell U hUcl hUbas n x :=
          (herrlichPrefix_eq_iff U hUcl hUbas n y x).2 fun i hi ↦
            (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) y x).1 hy i (Nat.lt_succ_of_lt hi)
        have hcy : (mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt_n).code y =
            midCode z := by
          rw [← herrlichCode_on_cell U hUcl hUbas n x hnt_n hyn,
            (herrlichPrefix_eq_iff U hUcl hUbas (n + 1) y x).1 hy n (Nat.lt_succ_self n), hz]
        exact ⟨hyn, (hu y hyn).1 (by rw [hcy, midCode_lt_midCode]; omega),
          (hv y hyn).1 (by rw [hcy, midCode_lt_midCode]; omega)⟩
      · rintro ⟨hyn, hyu, hyv⟩
        have h1 := (hu y hyn).2 hyu
        have h2 := (hv y hyn).2 hyv
        have hcy : (mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt_n).code y =
            midCode z := by
          rcases herrlichCode_cases
            ((mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n x) hnt_n).code y) with
            h0 | htop | ⟨t, ht⟩
          · rw [h0] at h2; exact absurd h2 (not_lt.2 (botCode_lt_midCode _).le)
          · rw [htop] at h1; exact absurd h1 (not_lt.2 (midCode_lt_topCode _).le)
          · rw [ht, midCode_lt_midCode] at h1 h2; rw [ht]; congr 1; omega
        rw [herrlichCell, mem_ofPred_eq, herrlichPrefix_eq_iff]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlti | heqi
        · exact (herrlichPrefix_eq_iff U hUcl hUbas n y x).1 hyn i hlti
        · rw [heqi, herrlichCode_on_cell U hUcl hUbas n x hnt_n hyn, hcy, hz]
    rw [heq]
    have hIio : @IsOpen X (Preorder.topology X) (Iio u) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨u, Or.inr rfl⟩
    have hIoi : @IsOpen X (Preorder.topology X) (Ioi v) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, Or.inl rfl⟩
    exact @IsOpen.inter X (Preorder.topology X) _ _ hopen_n
      (@IsOpen.inter X (Preorder.topology X) _ _ hIio hIoi)

private theorem herrlich_rays_open [T1Space X] [LinearOrder X] (U : ℕ → Set X)
    (hUcl : ∀ k, IsClopen (U k))
    (hUbas : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ k, x ∈ U k ∧ U k ⊆ W)
    (hlt : ∀ x y, x < y ↔ ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
      herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n) :
    (inferInstance : TopologicalSpace X) ≤ Preorder.topology X := by
  refine le_generateFrom ?_
  rintro s ⟨y, rfl | rfl⟩
  · have heq : Ioi y = ⋃ n : ℕ, {x ∈ herrlichCell U hUcl hUbas n y |
        herrlichCode U hUcl hUbas y n < herrlichCode U hUcl hUbas x n} := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_ofPred_eq, herrlichCell, hlt]
      exact ⟨fun ⟨n, hp, hc⟩ ↦ ⟨n, hp.symm, hc⟩, fun ⟨n, hp, hc⟩ ↦ ⟨n, hp.symm, hc⟩⟩
    rw [heq]
    refine isOpen_iUnion fun n ↦ ?_
    by_cases hnt : (herrlichCell U hUcl hUbas n y).Nontrivial
    · have hcl := herrlichCell_clopen U hUcl hUbas n y hnt
      let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n y) hnt
      have hrew : {x ∈ herrlichCell U hUcl hUbas n y |
            herrlichCode U hUcl hUbas y n < herrlichCode U hUcl hUbas x n} =
          {x ∈ herrlichCell U hUcl hUbas n y | D.code y < D.code x} := by
        ext x; simp only [mem_ofPred_eq]
        exact and_congr_right fun hx ↦ by
          rw [herrlichCode_on_cell U hUcl hUbas n y hnt rfl,
            herrlichCode_on_cell U hUcl hUbas n y hnt hx]
      rw [hrew]
      rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨z, hz⟩
      · have heq' : {x ∈ herrlichCell U hUcl hUbas n y | D.code y < D.code x} =
            herrlichCell U hUcl hUbas n y \ {D.p} := by
          ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
          refine and_congr_right fun _ ↦ ?_; rw [h0]
          exact ⟨fun h hxp ↦ (hxp ▸ D.code_p ▸ h).false,
            fun hxp ↦ lt_of_le_of_ne (botCode_le _) fun h ↦ hxp ((D.code_eq_bot x).1 h.symm)⟩
        rw [heq']; exact hcl.isOpen.sdiff isClosed_singleton
      · have heq' : {x ∈ herrlichCell U hUcl hUbas n y | D.code y < D.code x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; rw [h1]; exact not_lt.2 (le_topCode _)
        rw [heq']; exact isOpen_empty
      · have heq' : {x ∈ herrlichCell U hUcl hUbas n y | D.code y < D.code x} =
            herrlichCell U hUcl hUbas n y \
              ({x ∈ herrlichCell U hUcl hUbas n y | D.code x < midCode z} ∪
               {x ∈ herrlichCell U hUcl hUbas n y | D.code x = midCode z}) := by
          ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_union, not_or]
          refine and_congr_right fun hx ↦ ?_; rw [hz]
          refine ⟨fun hgt ↦ ⟨fun h ↦ lt_asymm hgt h.2, fun h ↦ hgt.ne' h.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
          rcases lt_trichotomy (D.code x) (midCode z) with hlt_x | heq_x | hgt_x
          · exact absurd ⟨hx, hlt_x⟩ h1
          · exact absurd ⟨hx, heq_x⟩ h2
          · exact hgt_x
        rw [heq']
        exact (hcl.diff ((D.code_lt_clopen (hUcl n) hcl z).union
          (D.code_mid_clopen (hUcl n) hcl z))).isOpen
    · have heq' : {x ∈ herrlichCell U hUcl hUbas n y |
          herrlichCode U hUcl hUbas y n < herrlichCode U hUcl hUbas x n} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx; rw [(Set.not_nontrivial_iff.1 hnt) hx rfl]; exact lt_irrefl _
      rw [heq']; exact isOpen_empty
  · have heq : Iio y = ⋃ n : ℕ, {x ∈ herrlichCell U hUcl hUbas n y |
        herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n} := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_ofPred_eq, herrlichCell, hlt]
    rw [heq]
    refine isOpen_iUnion fun n ↦ ?_
    by_cases hnt : (herrlichCell U hUcl hUbas n y).Nontrivial
    · have hcl := herrlichCell_clopen U hUcl hUbas n y hnt
      let D := mkCellSplitCore U hUcl hUbas n (herrlichCell U hUcl hUbas n y) hnt
      have hrew : {x ∈ herrlichCell U hUcl hUbas n y |
            herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n} =
          {x ∈ herrlichCell U hUcl hUbas n y | D.code x < D.code y} := by
        ext x; simp only [mem_ofPred_eq]
        exact and_congr_right fun hx ↦ by
          rw [herrlichCode_on_cell U hUcl hUbas n y hnt rfl,
            herrlichCode_on_cell U hUcl hUbas n y hnt hx]
      rw [hrew]
      rcases herrlichCode_cases (D.code y) with h0 | h1 | ⟨z, hz⟩
      · have heq' : {x ∈ herrlichCell U hUcl hUbas n y | D.code x < D.code y} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; rw [h0]; exact not_lt.2 (botCode_le _)
        rw [heq']; exact isOpen_empty
      · have heq' : {x ∈ herrlichCell U hUcl hUbas n y | D.code x < D.code y} =
            herrlichCell U hUcl hUbas n y \ {D.q} := by
          ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
          refine and_congr_right fun _ ↦ ?_; rw [h1]
          exact ⟨fun h hxq ↦ (hxq ▸ D.code_q ▸ h).false,
            fun hxq ↦ lt_of_le_of_ne (le_topCode _) fun h ↦ hxq ((D.code_eq_top x).1 h)⟩
        rw [heq']; exact hcl.isOpen.sdiff isClosed_singleton
      · rw [hz]; exact (D.code_lt_clopen (hUcl n) hcl z).isOpen
    · have heq' : {x ∈ herrlichCell U hUcl hUbas n y |
          herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx; rw [(Set.not_nontrivial_iff.1 hnt) hx rfl]; exact lt_irrefl _
      rw [heq']; exact isOpen_empty

/-- Herrlich's theorem (1965): every second-countable T₁ zero-dimensional space is linearly
orderable. -/
theorem zeroDimensional_secondCountable_t1_linearlyOrderable
    [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  classical
  obtain ⟨U, hUcl, hUbas⟩ := exists_nat_clopen_basis (X := X)
  obtain ⟨o, ho_lt⟩ := exists_lexLinearOrderOfInjective (herrlichCode U hUcl hUbas)
    (herrlichCode_injective U hUcl hUbas)
  let _ : LinearOrder X := o
  have hlt : ∀ x y : X, x < y ↔
      ∃ n, herrlichPrefix U hUcl hUbas n x = herrlichPrefix U hUcl hUbas n y ∧
        herrlichCode U hUcl hUbas x n < herrlichCode U hUcl hUbas y n := fun x y ↦ by
    rw [ho_lt]; simp only [herrlichPrefix_eq_iff]
  refine ⟨o, ⟨le_antisymm (herrlich_rays_open U hUcl hUbas hlt) ?_⟩⟩
  intro W hWo
  rw [@isOpen_iff_forall_mem_open X (Preorder.topology X)]
  intro x hxW
  obtain ⟨k, hxk, hkW⟩ := hUbas W hWo x hxW
  let bad : Set ℕ := {j | j ≤ k ∧
    ¬((herrlichCell U hUcl hUbas j x).Nontrivial ∧ ∃ z, herrlichCode U hUcl hUbas x j = midCode z)}
  by_cases hbad : bad.Nonempty
  · let j₀ := Nat.find hbad
    have hj₀_spec := Nat.find_spec hbad
    have hmid_lt : ∀ j < j₀, (herrlichCell U hUcl hUbas j x).Nontrivial ∧
        ∃ z, herrlichCode U hUcl hUbas x j = midCode z := by
      intro j hj
      by_contra hnot
      exact Nat.find_min hbad hj ⟨hj.le.trans hj₀_spec.1, hnot⟩
    have hopen_j₀ := herrlichCell_ordOpen U hUcl hUbas hlt j₀ x hmid_lt
    by_cases hnt : (herrlichCell U hUcl hUbas j₀ x).Nontrivial
    · let D := mkCellSplitCore U hUcl hUbas j₀ (herrlichCell U hUcl hUbas j₀ x) hnt
      have hnotmid : ¬∃ z, herrlichCode U hUcl hUbas x j₀ = midCode z :=
        fun hm ↦ hj₀_spec.2 ⟨hnt, hm⟩
      rcases herrlichCode_cases (herrlichCode U hUcl hUbas x j₀) with hbot | htop | hmid
      · have hxp : x = D.p :=
          (D.code_eq_bot x).1 ((herrlichCode_on_cell U hUcl hUbas j₀ x hnt rfl).symm.trans hbot)
        have hxAk : x ∈ D.A k := Eq.mpr (congrArg (· ∈ D.A k) hxp) (D.hpA k)
        have hpUk : D.p ∈ U k := by rw [← hxp]; exact hxk
        obtain ⟨u, _, hu⟩ := herrlich_min_above U hUcl hUbas hlt j₀ x hnt (-2 * (k : ℤ))
        refine ⟨herrlichCell U hUcl hUbas j₀ x ∩ Iio u, ?_,
          @IsOpen.inter X (Preorder.topology X) _ _ hopen_j₀
            (TopologicalSpace.isOpen_generateFrom_of_mem ⟨u, Or.inr rfl⟩),
          rfl, (hu x rfl).1 ((D.code_lt_A k x).2 hxAk)⟩
        intro y ⟨hyC, hyu⟩
        exact hkW (D.hA_basis k hpUk ((D.code_lt_A k y).1 ((hu y hyC).2 hyu)))
      · have hxq : x = D.q :=
          (D.code_eq_top x).1 ((herrlichCode_on_cell U hUcl hUbas j₀ x hnt rfl).symm.trans htop)
        have hxBk : x ∈ D.B k := Eq.mpr (congrArg (· ∈ D.B k) hxq) (D.hqB k)
        have hqUk : D.q ∈ U k := by rw [← hxq]; exact hxk
        obtain ⟨v, _, hv⟩ := herrlich_max_below U hUcl hUbas hlt j₀ x hnt (2 * (k : ℤ) + 1)
        refine ⟨herrlichCell U hUcl hUbas j₀ x ∩ Ioi v, ?_,
          @IsOpen.inter X (Preorder.topology X) _ _ hopen_j₀
            (TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, Or.inl rfl⟩),
          rfl, (hv x rfl).1 ((D.code_gt_B k x).2 hxBk)⟩
        intro y ⟨hyC, hyv⟩
        exact hkW (D.hB_basis k hqUk ((D.code_gt_B k y).1 ((hv y hyC).2 hyv)))
      · exact absurd hmid hnotmid
    · have hsub := Set.not_nontrivial_iff.1 hnt
      exact ⟨herrlichCell U hUcl hUbas j₀ x, fun y hy ↦ (hsub hy rfl).symm ▸ hxW, hopen_j₀, rfl⟩
  · have hmid_le : ∀ j < k + 1, (herrlichCell U hUcl hUbas j x).Nontrivial ∧
        ∃ z, herrlichCode U hUcl hUbas x j = midCode z := fun j hj ↦ by
      by_contra hnot; exact hbad ⟨j, Nat.lt_succ_iff.1 hj, hnot⟩
    have hopen_k1 := herrlichCell_ordOpen U hUcl hUbas hlt (k + 1) x hmid_le
    refine ⟨herrlichCell U hUcl hUbas (k + 1) x, ?_, hopen_k1, rfl⟩
    intro y hy
    have hyk : y ∈ herrlichCell U hUcl hUbas k x :=
      (herrlichPrefix_eq_iff U hUcl hUbas k y x).2 fun i hi ↦
        (herrlichPrefix_eq_iff U hUcl hUbas (k + 1) y x).1 hy i (Nat.lt_succ_of_lt hi)
    have hnt_k := (hmid_le k (Nat.lt_succ_self k)).1
    let D := mkCellSplitCore U hUcl hUbas k (herrlichCell U hUcl hUbas k x) hnt_k
    have hceq : D.code y = D.code x := by
      rw [← herrlichCode_on_cell U hUcl hUbas k x hnt_k hyk,
        ← herrlichCode_on_cell U hUcl hUbas k x hnt_k rfl]
      exact (herrlichPrefix_eq_iff U hUcl hUbas (k + 1) y x).1 hy k (Nat.lt_succ_self k)
    exact hkW ((D.code_sep_Un hceq).2 hxk)

/-! ### Second-countable linearly orderable spaces embed into the real line -/

/-- Interpolation of open lower sets in any linearly ordered topological space. -/
private theorem exists_open_lower_between [LinearOrder X] [OrderTopology X]
    {F U : Set X} (hFc : IsClosed F) (hFl : IsLowerSet F) (hUo : IsOpen U) (hUl : IsLowerSet U)
    (hFU : F ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ IsLowerSet V ∧ F ⊆ V ∧ closure V ⊆ U := by
  by_cases heq : F = U
  · exact ⟨U, hUo, hUl, hFU, by rw [← heq, hFc.closure_eq]⟩
  · have hdiff : (U \ F).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
      exact heq (Subset.antisymm hFU h)
    obtain ⟨c, hcU, hcF⟩ := hdiff
    refine ⟨Iio c, isOpen_Iio, IsLowerSet.Iio c, ?_, ?_⟩
    · intro x hxF
      by_contra hnot
      exact hcF (hFl (not_lt.1 hnot) hxF)
    · exact (closure_minimal Iio_subset_Iic_self isClosed_Iic).trans fun x hx ↦ hUl hx hcU

/-- The closure of a lower set in a linearly ordered topological space is a lower set. -/
private theorem isLowerSet_closure_of_orderTopology [LinearOrder X] [OrderTopology X]
    {S : Set X} (hSl : IsLowerSet S) : IsLowerSet (closure S) := by
  intro x y hyx hx
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact hx
  · obtain ⟨z, hzy, hzS⟩ := mem_closure_iff.1 hx (Ioi y) isOpen_Ioi hlt
    exact subset_closure (hSl hzy.le hzS)

/-- Dyadic chain of open lower sets between `Iic a` and `Iio b` in a linearly ordered space. -/
private structure DyadicLowerChain (X : Type u) [TopologicalSpace X] [LinearOrder X]
    (a b : X) (n : ℕ) where
  set : Fin (2 ^ n + 1) → Set X
  isOpen : ∀ i, IsOpen (set i)
  isLower : ∀ i, IsLowerSet (set i)
  mem_zero : a ∈ set ⟨0, Nat.succ_pos _⟩
  top_eq : set ⟨2 ^ n, Nat.lt_succ_self _⟩ = Iio b
  step : ∀ (k : ℕ) (hk : k < 2 ^ n),
    closure (set ⟨k, Nat.lt_succ_of_lt hk⟩) ⊆ set ⟨k + 1, Nat.succ_lt_succ hk⟩

/-- Recursive construction of `DyadicLowerChain`. -/
private noncomputable def mkDyadicLowerChain [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) : (n : ℕ) → DyadicLowerChain X a b n
  | 0 =>
    let ex := exists_open_lower_between isClosed_Iic (IsLowerSet.Iic a)
      isOpen_Iio (IsLowerSet.Iio b) (fun _ hx ↦ lt_of_le_of_lt hx hab)
    { set := fun i ↦ if i.val = 0 then ex.choose else Iio b
      isOpen := fun i ↦ by
        by_cases h : i.val = 0 <;> simp [h, ex.choose_spec.1, isOpen_Iio]
      isLower := fun i ↦ by
        by_cases h : i.val = 0 <;> simp [h, ex.choose_spec.2.1, IsLowerSet.Iio b]
      mem_zero := by simpa using ex.choose_spec.2.2.1 (le_rfl : a ∈ Iic a)
      top_eq := by simp
      step := fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; simpa using ex.choose_spec.2.2.2 }
  | n + 1 =>
    let prev := mkDyadicLowerChain hab n
    let mid (k : ℕ) (hk : k < 2 ^ n) : Set X :=
      (exists_open_lower_between isClosed_closure
        (isLowerSet_closure_of_orderTopology (prev.isLower ⟨k, Nat.lt_succ_of_lt hk⟩))
        (prev.isOpen ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (prev.isLower ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (prev.step k hk)).choose
    have hmid_spec (k : ℕ) (hk : k < 2 ^ n) :=
      (exists_open_lower_between isClosed_closure
        (isLowerSet_closure_of_orderTopology (prev.isLower ⟨k, Nat.lt_succ_of_lt hk⟩))
        (prev.isOpen ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (prev.isLower ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (prev.step k hk)).choose_spec
    let f (i : Fin (2 ^ (n + 1) + 1)) : Set X :=
      if h : i.val % 2 = 0 then prev.set ⟨i.val / 2, by rw [pow_succ] at i; omega⟩
      else mid (i.val / 2) (by rw [pow_succ] at i; omega)
    { set := f
      isOpen := fun i ↦ by
        dsimp only [f]; split_ifs with h
        · exact prev.isOpen _
        · exact (hmid_spec (i.val / 2) (by rw [pow_succ] at i; omega)).1
      isLower := fun i ↦ by
        dsimp only [f]; split_ifs with h
        · exact prev.isLower _
        · exact (hmid_spec (i.val / 2) (by rw [pow_succ] at i; omega)).2.1
      mem_zero := by simpa [f] using prev.mem_zero
      top_eq := by
        have hpow : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
        have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
        simp only [f, hpow, ↓reduceDIte, hdiv]; exact prev.top_eq
      step := fun k hk ↦ by
        dsimp only [f]
        by_cases hev : k % 2 = 0
        · have hodd : (k + 1) % 2 ≠ 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          simp only [hev, hodd, ↓reduceDIte]
          have h1 : (⟨k / 2, by rw [pow_succ] at hk; omega⟩ : Fin (2 ^ n + 1)) =
              ⟨(k + 1) / 2, by rw [pow_succ] at hk; omega⟩ := Fin.ext hdiv.symm
          rw [h1]
          exact (hmid_spec ((k + 1) / 2) (by rw [pow_succ] at hk; omega)).2.2.1
        · have hodd : (k + 1) % 2 = 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hev, hodd, ↓reduceDIte]
          have h1 : (⟨(k + 1) / 2, by rw [pow_succ] at hk; omega⟩ : Fin (2 ^ n + 1)) =
              ⟨k / 2 + 1, by rw [pow_succ] at hk; omega⟩ := Fin.ext hdiv
          rw [h1]
          exact (hmid_spec (k / 2) (by rw [pow_succ] at hk; omega)).2.2.2 }

private theorem mkDyadicLowerChain_mono [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) (n k₁ k₂ : ℕ) (h₁ : k₁ ≤ 2 ^ n) (h₂ : k₂ ≤ 2 ^ n) (hle : k₁ ≤ k₂) :
    (mkDyadicLowerChain hab n).set ⟨k₁, Nat.lt_succ_of_le h₁⟩ ⊆
      (mkDyadicLowerChain hab n).set ⟨k₂, Nat.lt_succ_of_le h₂⟩ := by
  induction k₂ with
  | zero =>
    have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hk1; exact Subset.rfl
  | succ k₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · exact (ih (Nat.le_of_succ_le h₂) (Nat.lt_succ_iff.1 hlt)).trans
        (subset_closure.trans ((mkDyadicLowerChain hab n).step k₂ (Nat.lt_of_succ_le h₂)))

private theorem mkDyadicLowerChain_dbl [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (mkDyadicLowerChain hab (n + 1)).set ⟨2 * k, by rw [pow_succ]; omega⟩ =
      (mkDyadicLowerChain hab n).set ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  change (if h : (2 * k) % 2 = 0 then (mkDyadicLowerChain hab n).set ⟨(2 * k) / 2, _⟩ else _) = _
  simp [hev, hdiv]

private theorem mkDyadicLowerChain_lift [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) (n d k : ℕ) (hk : k ≤ 2 ^ n) :
    (mkDyadicLowerChain hab (n + d)).set
        ⟨k * 2 ^ d, Nat.lt_succ_of_le (by rw [pow_add]; exact Nat.mul_le_mul_right _ hk)⟩ =
      (mkDyadicLowerChain hab n).set ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : k * 2 ^ d ≤ 2 ^ (n + d) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hk
    have h1 : k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) := by ring
    have hle' : k * 2 ^ (d + 1) ≤ 2 ^ ((n + d) + 1) := by
      calc k * 2 ^ (d + 1) ≤ 2 ^ n * 2 ^ (d + 1) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ (n + (d + 1)) := (Nat.pow_add 2 n (d + 1)).symm
    have hcast : (mkDyadicLowerChain hab ((n + d) + 1)).set
          ⟨k * 2 ^ (d + 1), Nat.lt_succ_of_le hle'⟩ =
        (mkDyadicLowerChain hab ((n + d) + 1)).set
          ⟨2 * (k * 2 ^ d), by rw [pow_succ]; omega⟩ := by
      congr 1; exact Fin.ext h1
    change (mkDyadicLowerChain hab ((n + d) + 1)).set ⟨k * 2 ^ (d + 1), _⟩ = _
    rw [hcast, mkDyadicLowerChain_dbl hab (n + d) (k * 2 ^ d) hle, ih]

private theorem mkDyadicLowerChain_cmp [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) (m j : ℕ) (hj : j ≤ 2 ^ m) (n k : ℕ) (hk : k ≤ 2 ^ n)
    (hle : (j : ℝ) / (2 ^ m : ℝ) ≤ (k : ℝ) / (2 ^ n : ℝ)) :
    (mkDyadicLowerChain hab m).set ⟨j, Nat.lt_succ_of_le hj⟩ ⊆
      (mkDyadicLowerChain hab n).set ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hpos_m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hpos_n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hmulN : j * 2 ^ n ≤ k * 2 ^ m := by
    exact_mod_cast (div_le_div_iff₀ hpos_m hpos_n).1 hle
  have hle1 : j * 2 ^ n ≤ 2 ^ (m + n) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hj
  have hle2 : k * 2 ^ m ≤ 2 ^ (m + n) := by
    rw [add_comm, pow_add]; exact Nat.mul_le_mul_right _ hk
  have hle2' : k * 2 ^ m ≤ 2 ^ (n + m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hk
  rw [← mkDyadicLowerChain_lift hab m n j hj, ← mkDyadicLowerChain_lift hab n m k hk]
  have hswap : ∀ (p q : ℕ) (hpq : p = q) (r : ℕ) (h1 : r ≤ 2 ^ p) (h2 : r ≤ 2 ^ q),
      (mkDyadicLowerChain hab p).set ⟨r, Nat.lt_succ_of_le h1⟩ =
        (mkDyadicLowerChain hab q).set ⟨r, Nat.lt_succ_of_le h2⟩ := by
    rintro p _ rfl r _ _; rfl
  rw [hswap (n + m) (m + n) (add_comm n m) (k * 2 ^ m) hle2' hle2]
  exact mkDyadicLowerChain_mono hab (m + n) (j * 2 ^ n) (k * 2 ^ m) hle1 hle2 hmulN

/-- Monotone Urysohn lemma for linearly ordered topological spaces: for any `a < b`, there is a
continuous monotone function `g : X → ℝ` with values in `[0, 1]`, `g a = 0`, and `g b = 1`. -/
private theorem exists_continuous_monotone_zero_one [LinearOrder X] [OrderTopology X]
    {a b : X} (hab : a < b) :
    ∃ g : X → ℝ, Continuous g ∧ Monotone g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g a = 0 ∧ g b = 1 := by
  let V (n k : ℕ) (hk : k ≤ 2 ^ n) : Set X :=
    (mkDyadicLowerChain hab n).set ⟨k, Nat.lt_succ_of_le hk⟩
  let S (x : X) : Set ℝ :=
    insert (1 : ℝ) {r : ℝ | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), r = (k : ℝ) / (2 ^ n : ℝ) ∧ x ∈ V n k hk}
  let g : X → ℝ := fun x ↦ sInf (S x)
  have hS_ne : ∀ x, (S x).Nonempty := fun _ ↦ ⟨1, mem_insert 1 _⟩
  have hS_bdd : ∀ x, BddBelow (S x) := fun _ ↦ ⟨0, by
    rintro r (rfl | ⟨n, k, _, rfl, _⟩)
    · norm_num
    · positivity⟩
  have hg_bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
    ⟨le_csInf (hS_ne x) (by
        rintro r (rfl | ⟨n, k, _, rfl, _⟩)
        · norm_num
        · positivity),
     csInf_le (hS_bdd x) (mem_insert 1 _)⟩
  have hg_a : g a = 0 := by
    apply le_antisymm _ (hg_bounds a).1
    exact csInf_le (hS_bdd a) (Or.inr ⟨0, 0, by norm_num, by norm_num,
      (mkDyadicLowerChain hab 0).mem_zero⟩)
  have hg_b : g b = 1 := by
    apply le_antisymm (hg_bounds b).2
    refine le_csInf (hS_ne b) ?_
    rintro r (rfl | ⟨n, k, hk, rfl, hbk⟩)
    · exact le_rfl
    · exfalso
      have hb_top : b ∈ V n (2 ^ n) le_rfl :=
        mkDyadicLowerChain_mono hab n k (2 ^ n) hk le_rfl hk hbk
      dsimp only [V] at hb_top
      rw [(mkDyadicLowerChain hab n).top_eq] at hb_top
      exact lt_irrefl b hb_top
  have hg_mono : Monotone g := fun x y hxy ↦ by
    refine csInf_le_csInf (hS_bdd x) (hS_ne y) ?_
    rintro r (rfl | ⟨n, k, hk, rfl, hy⟩)
    · exact mem_insert 1 _
    · exact Or.inr ⟨n, k, hk, rfl, (mkDyadicLowerChain hab n).isLower _ hxy hy⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hupper : {y : X | g y < g x + ε} ∈ 𝓝 x := by
      by_cases h1 : 1 < g x + ε
      · exact Filter.mem_of_superset univ_mem fun y _ ↦ (hg_bounds y).2.trans_lt h1
      · obtain ⟨r, hrS, hrlt⟩ := exists_lt_of_csInf_lt (hS_ne x) (show g x < g x + ε by linarith)
        rcases hrS with rfl | ⟨n, k, hk, rfl, hxk⟩
        · linarith
        · refine Filter.mem_of_superset (((mkDyadicLowerChain hab n).isOpen _).mem_nhds hxk)
            fun y hy ↦ (csInf_le (hS_bdd y) (Or.inr ⟨n, k, hk, rfl, hy⟩)).trans_lt hrlt
    have hlower : {y : X | g x - ε < g y} ∈ 𝓝 x := by
      by_cases h0 : g x - ε < 0
      · exact Filter.mem_of_superset univ_mem fun y _ ↦ h0.trans_le (hg_bounds y).1
      · push Not at h0
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
        have hpow_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        have hinv_lt : 1 / (2 ^ n : ℝ) < ε / 3 := by
          have hle : (n : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hn
        let k : ℕ := Nat.floor ((g x - ε) * (2 ^ n : ℝ)) + 1
        have hfl1 : ((k - 1 : ℕ) : ℝ) ≤ (g x - ε) * (2 ^ n : ℝ) := by
          simp only [k, Nat.add_sub_cancel]; exact Nat.floor_le (by nlinarith)
        have hfl2 : (g x - ε) * (2 ^ n : ℝ) < (k : ℝ) := by
          simp only [k, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hlo : g x - ε < (k : ℝ) / (2 ^ n : ℝ) := (lt_div_iff₀ hpow_pos).2 hfl2
        have hhi : ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < g x := by
          rw [div_lt_iff₀ hpow_pos]
          have h1 : (k : ℝ) ≤ (g x - ε) * (2 ^ n : ℝ) + 1 := by
            have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by simp [k]
            linarith
          have h2 : 3 < ε * (2 ^ n : ℝ) := by
            have := (div_lt_iff₀ hpow_pos).1 hinv_lt; linarith
          push_cast; linarith
        have hk1_le : k + 1 ≤ 2 ^ n := by
          have hlt2 : ((k + 1 : ℕ) : ℝ) < (2 ^ n : ℝ) :=
            (div_lt_one hpow_pos).1 (hhi.trans_le (hg_bounds x).2)
          exact le_of_lt (by exact_mod_cast hlt2)
        have hk_lt : k < 2 ^ n := Nat.lt_of_succ_le hk1_le
        have hx_not_k1 : x ∉ V n (k + 1) hk1_le := fun hxmem ↦ by
          have hle := csInf_le (hS_bdd x) (Or.inr ⟨n, k + 1, hk1_le, rfl, hxmem⟩)
          linarith
        have hx_not_cl : x ∈ (closure (V n k hk_lt.le))ᶜ := fun hcl ↦
          hx_not_k1 ((mkDyadicLowerChain hab n).step k hk_lt hcl)
        refine Filter.mem_of_superset
          (isClosed_closure.isOpen_compl.mem_nhds hx_not_cl) fun y hy ↦ ?_
        have hy_not : y ∉ V n k hk_lt.le := fun hym ↦ hy (subset_closure hym)
        have hge : (k : ℝ) / (2 ^ n : ℝ) ≤ g y := by
          refine le_csInf (hS_ne y) ?_
          rintro r (rfl | ⟨m, j, hj, rfl, hym⟩)
          · exact (div_le_one hpow_pos).2 (by exact_mod_cast hk_lt.le)
          · by_contra hlt; push Not at hlt
            exact hy_not (mkDyadicLowerChain_cmp hab m j hj n k hk_lt.le hlt.le hym)
        exact hlo.trans_le hge
    filter_upwards [hupper, hlower] with y hy1 hy2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨g, hg_cont, hg_mono, hg_bounds, hg_a, hg_b⟩

/-- Every second-countable linearly orderable space embeds into the real line. -/
theorem secondCountable_linearlyOrderable_embeddableInRealLine
    [SecondCountableTopology X] (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    EmbeddableInRealLine X := by
  classical
  obtain ⟨o, ho⟩ := hlo
  let _ : LinearOrder X := o
  have _ : OrderTopology X := ho
  by_cases hsub : Subsingleton X
  · exact embeddableInRealLine_of_subsingleton
  · have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨B, hBc, -, hBbas⟩ := TopologicalSpace.exists_countable_basis X
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
    let Lj : Set X := {a : X | ∃ b : X, a < b ∧ Ioo a b = ∅}
    let Rj : Set X := {b : X | ∃ a : X, a < b ∧ Ioo a b = ∅}
    have hLjc : Lj.Countable := by
      have hmap : ∀ a ∈ Lj, ∃ U ∈ B, a ∈ U ∧ ∀ x ∈ U, x ≤ a := by
        rintro a ⟨b, hab, hempty⟩
        have heq : Iic a = Iio b := by
          ext x; simp only [mem_Iic, mem_Iio]
          refine ⟨fun h ↦ lt_of_le_of_lt h hab, fun h ↦ ?_⟩
          by_contra hnot
          have hmem : x ∈ Ioo a b := ⟨not_le.1 hnot, h⟩
          rw [hempty] at hmem; exact hmem
        obtain ⟨U, hUB, haU, hUsub⟩ :=
          hBbas.exists_subset_of_mem_open (le_rfl : a ∈ Iic a) (heq ▸ isOpen_Iio)
        exact ⟨U, hUB, haU, fun x hx ↦ hUsub hx⟩
      choose U hUB haU hUmax using hmap
      have _ : Countable B := hBc.to_subtype
      let f : Lj → B := fun a ↦ ⟨U a.val a.property, hUB a.val a.property⟩
      have hf : Injective f := fun a₁ a₂ h ↦ by
        have hUeq : U a₁.val a₁.property = U a₂.val a₂.property := congrArg Subtype.val h
        refine Subtype.ext (le_antisymm ?_ ?_)
        · exact hUmax a₂.val a₂.property a₁.val (hUeq ▸ haU a₁.val a₁.property)
        · exact hUmax a₁.val a₁.property a₂.val (hUeq.symm ▸ haU a₂.val a₂.property)
      exact countable_coe_iff.1 hf.countable
    have hRjc : Rj.Countable := by
      have hmap : ∀ b ∈ Rj, ∃ U ∈ B, b ∈ U ∧ ∀ x ∈ U, b ≤ x := by
        rintro b ⟨a, hab, hempty⟩
        have heq : Ici b = Ioi a := by
          ext x; simp only [mem_Ici, mem_Ioi]
          refine ⟨fun h ↦ lt_of_lt_of_le hab h, fun h ↦ ?_⟩
          by_contra hnot
          have hmem : x ∈ Ioo a b := ⟨h, not_le.1 hnot⟩
          rw [hempty] at hmem; exact hmem
        obtain ⟨U, hUB, hbU, hUsub⟩ :=
          hBbas.exists_subset_of_mem_open (le_rfl : b ∈ Ici b) (heq ▸ isOpen_Ioi)
        exact ⟨U, hUB, hbU, fun x hx ↦ hUsub hx⟩
      choose U hUB hbU hUmin using hmap
      have _ : Countable B := hBc.to_subtype
      let f : Rj → B := fun b ↦ ⟨U b.val b.property, hUB b.val b.property⟩
      have hf : Injective f := fun b₁ b₂ h ↦ by
        have hUeq : U b₁.val b₁.property = U b₂.val b₂.property := congrArg Subtype.val h
        refine Subtype.ext (le_antisymm ?_ ?_)
        · exact hUmin b₁.val b₁.property b₂.val (hUeq.symm ▸ hbU b₂.val b₂.property)
        · exact hUmin b₂.val b₂.property b₁.val (hUeq ▸ hbU b₁.val b₁.property)
      exact countable_coe_iff.1 hf.countable
    let S : Set X := D ∪ Lj ∪ Rj
    have hSc : S.Countable := (hDc.union hLjc).union hRjc
    have hS_sep : ∀ x y : X, x < y → ∃ s₁ ∈ S, ∃ s₂ ∈ S, x ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ y := by
      intro x y hxy
      by_cases h1 : (Ioo x y).Nonempty
      · obtain ⟨s₁, ⟨hxs₁, hs₁y⟩, hs₁D⟩ := hDd.inter_open_nonempty (Ioo x y) isOpen_Ioo h1
        by_cases h2 : (Ioo s₁ y).Nonempty
        · obtain ⟨s₂, ⟨hs₁s₂, hs₂y⟩, hs₂D⟩ := hDd.inter_open_nonempty (Ioo s₁ y) isOpen_Ioo h2
          exact ⟨s₁, Or.inl (Or.inl hs₁D), s₂, Or.inl (Or.inl hs₂D), hxs₁.le, hs₁s₂, hs₂y.le⟩
        · exact ⟨s₁, Or.inl (Or.inl hs₁D), y, Or.inr ⟨s₁, hs₁y, not_nonempty_iff_eq_empty.1 h2⟩,
            hxs₁.le, hs₁y, le_rfl⟩
      · have hemp := not_nonempty_iff_eq_empty.1 h1
        exact ⟨x, Or.inl (Or.inr ⟨y, hxy, hemp⟩), y, Or.inr ⟨x, hxy, hemp⟩, le_rfl, hxy, le_rfl⟩
    let P : Set (X × X) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2}
    have hPc : P.Countable :=
      (hSc.prod hSc).mono (show P ⊆ S ×ˢ S from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
    have _ : Countable P := hPc.to_subtype
    have _ : Nonempty P := by
      obtain ⟨x, y, hxy⟩ := exists_pair_lt X
      obtain ⟨s₁, hs₁, s₂, hs₂, _, hlt, _⟩ := hS_sep x y hxy
      exact ⟨⟨(s₁, s₂), hs₁, hs₂, hlt⟩⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat P
    let gFun (n : ℕ) : X → ℝ :=
      (exists_continuous_monotone_zero_one (enum n).property.2.2).choose
    have hg_spec (n : ℕ) := (exists_continuous_monotone_zero_one (enum n).property.2.2).choose_spec
    let term (n : ℕ) (x : X) : ℝ := (1 / 2 : ℝ) ^ n * gFun n x
    have hterm_norm : ∀ n x, ‖term n x‖ ≤ (1 / 2 : ℝ) ^ n := fun n x ↦ by
      have h0 := (hg_spec n).2.2.1 x
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h0.1)]
      exact mul_le_of_le_one_right (by positivity) h0.2
    have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_two
    have hsum_term : ∀ x, Summable (fun n ↦ term n x) := fun x ↦
      Summable.of_norm_bounded hsum_geom (fun n ↦ hterm_norm n x)
    let φ : X → ℝ := fun x ↦ ∑' n : ℕ, term n x
    have hφ_cont : Continuous φ :=
      continuous_tsum (fun n ↦ continuous_const.mul (hg_spec n).1) hsum_geom hterm_norm
    have hφ_mono : StrictMono φ := by
      intro x y hxy
      obtain ⟨s₁, hs₁, s₂, hs₂, hxs₁, hs₁s₂, hs₂y⟩ := hS_sep x y hxy
      obtain ⟨n₀, hn₀⟩ := henum ⟨(s₁, s₂), hs₁, hs₂, hs₁s₂⟩
      refine Summable.tsum_lt_tsum (i := n₀) ?_ ?_ (hsum_term x) (hsum_term y)
      · intro n; exact mul_le_mul_of_nonneg_left ((hg_spec n).2.1 hxy.le) (by positivity)
      · have h1 : gFun n₀ x ≤ 0 := by
          have := (hg_spec n₀).2.1 hxs₁
          have h0 : gFun n₀ s₁ = 0 := by
            have h' : gFun n₀ (enum n₀).val.1 = 0 := (hg_spec n₀).2.2.2.1
            rw [hn₀] at h'; exact h'
          linarith
        have h2 : 1 ≤ gFun n₀ y := by
          have := (hg_spec n₀).2.1 hs₂y
          have h1' : gFun n₀ s₂ = 1 := by
            have h' : gFun n₀ (enum n₀).val.2 = 1 := (hg_spec n₀).2.2.2.2
            rw [hn₀] at h'; exact h'
          linarith
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ := by positivity
        dsimp only [term]; nlinarith
    refine ⟨φ, ⟨Topology.IsInducing.mk ?_, hφ_mono.injective⟩⟩
    apply le_antisymm hφ_cont.le_induced
    rw [OrderTopology.topology_eq_generate_intervals (α := X)]
    refine le_generateFrom ?_
    rintro s ⟨a, rfl | rfl⟩
    · refine ⟨Ioi (φ a), isOpen_Ioi, ?_⟩; ext x; simp [hφ_mono.lt_iff_lt]
    · refine ⟨Iio (φ a), isOpen_Iio, ?_⟩; ext x; simp [hφ_mono.lt_iff_lt]

/-! ### Connected subspaces of the real line -/

/-- Every order-connected subset of `ℝ` is locally connected. -/
private theorem locallyConnectedSpace_of_ordConnected_real {S : Set ℝ} (hS : S.OrdConnected) :
    LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hUx ↦ ?_
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := mem_nhds_iff.1 hUx
  obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.1 hU₀o
  have hxW : x.val ∈ W := by have : x ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hxU₀; exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x.val hxW
  let V : Set S := Subtype.val ⁻¹' Ioo (x.val - ε) (x.val + ε)
  refine ⟨V, ?_, isOpen_Ioo.preimage continuous_subtype_val, by simp [V, hε], ?_⟩
  · intro y hy
    apply hU₀U; rw [← hWpre]; apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [V, mem_preimage, mem_Ioo] at hy
    exact ⟨by linarith, by linarith⟩
  · refine ⟨⟨x, by simp [V, hε]⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : (Subtype.val : S → ℝ) '' V = S ∩ Ioo (x.val - ε) (x.val + ε) := by
      ext t
      simp only [V, mem_image, mem_preimage, mem_Ioo, mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨a, haS, haI, hat⟩ ↦ hat ▸ ⟨haS, haI⟩, fun ⟨htS, htI⟩ ↦ ⟨t, htS, htI, rfl⟩⟩
    rw [himg]
    exact (hS.inter ordConnected_Ioo).isPreconnected

/-- Every order-connected subset of `ℝ` is locally compact. -/
private theorem locallyCompactSpace_of_ordConnected_real {S : Set ℝ} (hS : S.OrdConnected) :
    LocallyCompactSpace S := by
  have _ : WeaklyLocallyCompactSpace S := by
    refine ⟨fun x ↦ ?_⟩
    by_cases hlt : ∃ a ∈ S, a < x.val
    · obtain ⟨a, haS, hax⟩ := hlt
      by_cases hgt : ∃ b ∈ S, x.val < b
      · obtain ⟨b, hbS, hxb⟩ := hgt
        let K : Set S := Subtype.val ⁻¹' Icc a b
        have hsub : Icc a b ⊆ range (Subtype.val : S → ℝ) := by
          rw [Subtype.range_coe]; exact hS.out haS hbS
        have himg : (Subtype.val : S → ℝ) '' K = Icc a b := image_preimage_eq_iff.2 hsub
        refine ⟨K, Topology.IsInducing.subtypeVal.isCompact_iff.2 (himg ▸ isCompact_Icc),
          Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨hax, hxb⟩)
            fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩⟩
      · push Not at hgt
        let K : Set S := Subtype.val ⁻¹' Icc a x.val
        have hsub : Icc a x.val ⊆ range (Subtype.val : S → ℝ) := by
          rw [Subtype.range_coe]; exact hS.out haS x.property
        have himg : (Subtype.val : S → ℝ) '' K = Icc a x.val := image_preimage_eq_iff.2 hsub
        refine ⟨K, Topology.IsInducing.subtypeVal.isCompact_iff.2 (himg ▸ isCompact_Icc),
          Filter.mem_of_superset ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hax)
            fun y hy ↦ ⟨hy.le, hgt y.val y.property⟩⟩
    · push Not at hlt
      by_cases hgt : ∃ b ∈ S, x.val < b
      · obtain ⟨b, hbS, hxb⟩ := hgt
        let K : Set S := Subtype.val ⁻¹' Icc x.val b
        have hsub : Icc x.val b ⊆ range (Subtype.val : S → ℝ) := by
          rw [Subtype.range_coe]; exact hS.out x.property hbS
        have himg : (Subtype.val : S → ℝ) '' K = Icc x.val b := image_preimage_eq_iff.2 hsub
        refine ⟨K, Topology.IsInducing.subtypeVal.isCompact_iff.2 (himg ▸ isCompact_Icc),
          Filter.mem_of_superset ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds hxb)
            fun y hy ↦ ⟨hlt y.val y.property, hy.le⟩⟩
      · push Not at hgt
        have _ : Subsingleton S := ⟨fun y z ↦ Subtype.ext (by
          have hy : y.val = x.val := le_antisymm (hgt y.val y.property) (hlt y.val y.property)
          have hz : z.val = x.val := le_antisymm (hgt z.val z.property) (hlt z.val z.property)
          exact hy.trans hz.symm)⟩
        exact ⟨univ, isCompact_univ, univ_mem⟩
  exact inferInstance

/-- Every connected space embeddable in `ℝ` is linearly orderable. -/
theorem connected_embeddableInRealLine_linearlyOrderable
    [PreconnectedSpace X] [EmbeddableInRealLine X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hSord : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have _ : OrderTopology (range f) := orderTopology_of_ordConnected (t := range f)
  exact (Homeomorph.linearlyOrderable_iff hf.toHomeomorph).2 ⟨inferInstance, inferInstance⟩

/-- Every connected space embeddable in `ℝ` is locally connected. -/
theorem connected_embeddableInRealLine_locallyConnected
    [PreconnectedSpace X] [EmbeddableInRealLine X] :
    LocallyConnectedSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hSord : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have _ : LocallyConnectedSpace (range f) := locallyConnectedSpace_of_ordConnected_real hSord
  exact (Homeomorph.locallyConnectedSpace_iff hf.toHomeomorph).2 inferInstance

/-- Every connected space embeddable in `ℝ` is locally compact. -/
theorem connected_embeddableInRealLine_locallyCompact
    [PreconnectedSpace X] [EmbeddableInRealLine X] :
    LocallyCompactSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hSord : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have _ : LocallyCompactSpace (range f) := locallyCompactSpace_of_ordConnected_real hSord
  exact hf.toHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- Helper: every nontrivial compact connected space embeddable in `ℝ` is homeomorphic to
`unitInterval`. -/
private theorem nonempty_homeomorph_unitInterval_of_connected_compact_nontrivial
    [PreconnectedSpace X] [CompactSpace X] [Nontrivial X] [EmbeddableInRealLine X] :
    Nonempty (X ≃ₜ I) := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  let S : Set ℝ := range f
  have hScmp : IsCompact S := isCompact_range hf.continuous
  have hSord : S.OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have hSne : S.Nonempty := range_nonempty f
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have haS : a ∈ S := hScmp.sInf_mem hSne
  have hbS : b ∈ S := hScmp.sSup_mem hSne
  have hab : a < b := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hne : f x ≠ f y := fun h ↦ hxy (hf.injective h)
    have hax : a ≤ f x := csInf_le hScmp.bddBelow ⟨x, rfl⟩
    have hay : a ≤ f y := csInf_le hScmp.bddBelow ⟨y, rfl⟩
    have hxb : f x ≤ b := le_csSup hScmp.bddAbove ⟨x, rfl⟩
    have hyb : f y ≤ b := le_csSup hScmp.bddAbove ⟨y, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have hSeq : S = Icc a b :=
    Subset.antisymm (fun t ht ↦ ⟨csInf_le hScmp.bddBelow ht, le_csSup hScmp.bddAbove ht⟩)
      (hSord.out haS hbS)
  let e1 : X ≃ₜ Icc a b := hf.toHomeomorph.trans (Homeomorph.setCongr hSeq)
  let e2 : Icc a b ≃ₜ I :=
    { toFun := fun t ↦ ⟨(t.val - a) / (b - a),
        div_nonneg (sub_nonneg.2 t.property.1) (sub_pos.2 hab).le,
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right t.property.2 a)⟩
      invFun := fun s ↦ ⟨a + (b - a) * s.val,
        by nlinarith [s.property.1], by nlinarith [s.property.2]⟩
      left_inv := fun t ↦ Subtype.ext (by
        have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [hba]; ring)
      right_inv := fun s ↦ Subtype.ext (by
        have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [hba]; ring)
      continuous_toFun := ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _
      continuous_invFun :=
        (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _ }
  exact ⟨e1.trans e2⟩

/-- Every nonempty compact connected space embeddable in `ℝ` has the fixed-point property. -/
theorem connected_compact_nonempty_embeddableInRealLine_fixedPointProperty
    [PreconnectedSpace X] [CompactSpace X] [Nonempty X] [EmbeddableInRealLine X] :
    FixedPointProperty X := by
  by_cases hsub : Subsingleton X
  · let _ : Unique X := ⟨⟨Classical.arbitrary X⟩, fun _ ↦ Subsingleton.elim _ _⟩
    exact fixedPointProperty_of_unique
  · have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨e⟩ := nonempty_homeomorph_unitInterval_of_connected_compact_nontrivial (X := X)
    exact (Homeomorph.fixedPointProperty_iff e).2 unitInterval_fixedPointProperty

/-- Every space embeddable in `ℝ` with the fixed-point property is compact. -/
theorem fixedPointProperty_embeddableInRealLine_compact
    [FixedPointProperty X] [EmbeddableInRealLine X] :
    CompactSpace X := by
  have _ : PreconnectedSpace X := fixedPointProperty_preconnected
  have _ : Nonempty X := nonempty_of_fixedPointProperty
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  let S : Set ℝ := range f
  have hSord : S.OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have hSne : S.Nonempty := range_nonempty f
  have hSfpp : FixedPointProperty S :=
    (Homeomorph.fixedPointProperty_iff hf.toHomeomorph).1 inferInstance
  have hba : BddAbove S := by
    by_contra hnot
    have hmem : ∀ x : S, x.val + 1 ∈ S := fun x ↦ by
      have : ¬(x.val + 1) ∈ upperBounds S := fun h ↦ hnot ⟨x.val + 1, h⟩
      rw [mem_upperBounds] at this; push Not at this
      obtain ⟨y, hyS, hxy⟩ := this
      exact hSord.out x.property hyS ⟨by linarith, hxy.le⟩
    let g : S → S := fun x ↦ ⟨x.val + 1, hmem x⟩
    obtain ⟨x, hx⟩ := hSfpp.out g ((continuous_subtype_val.add continuous_const).subtype_mk hmem)
    have : x.val + 1 = x.val := congrArg Subtype.val hx
    linarith
  have hbb : BddBelow S := by
    by_contra hnot
    have hmem : ∀ x : S, x.val - 1 ∈ S := fun x ↦ by
      have : ¬(x.val - 1) ∈ lowerBounds S := fun h ↦ hnot ⟨x.val - 1, h⟩
      rw [mem_lowerBounds] at this; push Not at this
      obtain ⟨y, hyS, hyx⟩ := this
      exact hSord.out hyS x.property ⟨hyx.le, by linarith⟩
    let g : S → S := fun x ↦ ⟨x.val - 1, hmem x⟩
    obtain ⟨x, hx⟩ := hSfpp.out g ((continuous_subtype_val.sub continuous_const).subtype_mk hmem)
    have : x.val - 1 = x.val := congrArg Subtype.val hx
    linarith
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have haS : a ∈ S := by
    by_contra hnot
    have hmem : ∀ x : S, (a + x.val) / 2 ∈ S := fun x ↦ by
      have hax : a < x.val := lt_of_le_of_ne (csInf_le hbb x.property) fun h ↦ hnot (h ▸ x.property)
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hSne (show a < (a + x.val) / 2 by linarith)
      exact hSord.out hyS x.property ⟨hy.le, by linarith⟩
    let g : S → S := fun x ↦ ⟨(a + x.val) / 2, hmem x⟩
    obtain ⟨x, hx⟩ := hSfpp.out g
      (((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk hmem)
    have hax : a < x.val := lt_of_le_of_ne (csInf_le hbb x.property) fun h ↦ hnot (h ▸ x.property)
    have : (a + x.val) / 2 = x.val := congrArg Subtype.val hx
    linarith
  have hbS : b ∈ S := by
    by_contra hnot
    have hmem : ∀ x : S, (x.val + b) / 2 ∈ S := fun x ↦ by
      have hxb : x.val < b := lt_of_le_of_ne (le_csSup hba x.property) fun h ↦ hnot (h ▸ x.property)
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hSne (show (x.val + b) / 2 < b by linarith)
      exact hSord.out x.property hyS ⟨by linarith, hy.le⟩
    let g : S → S := fun x ↦ ⟨(x.val + b) / 2, hmem x⟩
    obtain ⟨x, hx⟩ := hSfpp.out g
      (((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk hmem)
    have hxb : x.val < b := lt_of_le_of_ne (le_csSup hba x.property) fun h ↦ hnot (h ▸ x.property)
    have : (x.val + b) / 2 = x.val := congrArg Subtype.val hx
    linarith
  have hSeq : S = Icc a b :=
    Subset.antisymm (fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩) (hSord.out haS hbS)
  have hScmp : CompactSpace S := isCompact_iff_compactSpace.1 (hSeq ▸ isCompact_Icc)
  exact (Homeomorph.compactSpace_iff hf.toHomeomorph).2 hScmp

/-- Every compact connected homogeneous space embeddable in `ℝ` has at most one point. -/
theorem connected_compact_homogeneous_embeddableInRealLine_subsingleton
    [PreconnectedSpace X] [CompactSpace X] [HomogeneousSpace X] [EmbeddableInRealLine X] :
    Subsingleton X := by
  by_contra hnot
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hnot
  obtain ⟨e⟩ := nonempty_homeomorph_unitInterval_of_connected_compact_nontrivial (X := X)
  have hI : HomogeneousSpace I := (Homeomorph.homogeneousSpace_iff e).1 inferInstance
  exact unitInterval_not_homogeneous hI

/-! ### Nowhere locally compact subspaces of the real line -/

/-- Every nowhere locally compact space embeddable in `ℝ` is zero-dimensional. -/
theorem embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
    [EmbeddableInRealLine X] [NowhereLocallyCompactSpace X] :
    ZeroDimensionalSpace X := by
  have _ : PunctiformSpace X := by
    obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
    refine ⟨fun K hKcmp hKconn x hx y hy ↦ ?_⟩
    by_contra hxy
    have hne : f x ≠ f y := fun h ↦ hxy (hf.injective h)
    have hord : (f '' K).OrdConnected := (hKconn.image f hf.continuous.continuousOn).ordConnected
    have hsub : ∀ {a b : ℝ}, a < b → a ∈ f '' K → b ∈ f '' K → False := by
      intro a b hab ha hb
      have hIcc : Icc a b ⊆ f '' K := hord.out ha hb
      have hUsub : f ⁻¹' Ioo a b ⊆ K := fun z hz ↦ by
        obtain ⟨w, hwK, hwf⟩ := hIcc ⟨hz.1.le, hz.2.le⟩
        rwa [hf.injective hwf] at hwK
      have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
      obtain ⟨m, hmK, hmf⟩ := hIcc hmid
      have hm_int : m ∈ interior K :=
        interior_maximal hUsub (isOpen_Ioo.preimage hf.continuous)
          (show f m ∈ Ioo a b by rw [hmf]; exact ⟨by linarith, by linarith⟩)
      rw [NowhereLocallyCompactSpace.out K hKcmp] at hm_int
      exact hm_int
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsub hlt ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    · exact hsub hgt ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
  exact embeddableInRealLine_punctiform_zeroDimensional

/-! ### Homogeneous non-totally-disconnected subspaces of the real line -/

/-- Every nonempty open order-connected subset of `ℝ` is homeomorphic to `ℝ`. -/
private theorem nonempty_homeomorph_real_of_open_ordConnected {W : Set ℝ} (hWo : IsOpen W)
    (hWord : W.OrdConnected) (hWne : W.Nonempty) : Nonempty (W ≃ₜ ℝ) := by
  by_cases hbl : BddBelow W <;> by_cases hbu : BddAbove W
  · let a := sInf W
    let b := sSup W
    have hW_eq : W = Ioo a b := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h1 : x - ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
        have h2 : x + ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
        exact ⟨lt_of_le_of_lt (csInf_le hbl h1) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hbu h2)⟩
      · rintro ⟨hx1, hx2⟩
        obtain ⟨u, huW, hux⟩ := exists_lt_of_csInf_lt hWne hx1
        obtain ⟨v, hvW, hxv⟩ := exists_lt_of_lt_csSup hWne hx2
        exact hWord.out huW hvW ⟨hux.le, hxv.le⟩
    have hab : a < b := by
      obtain ⟨x, hx⟩ := hWne; rw [hW_eq] at hx; exact hx.1.trans hx.2
    let e1 : W ≃ₜ Ioo a b := Homeomorph.setCongr hW_eq
    let e2 : Ioo a b ≃ₜ Ioo (0 : ℝ) 1 :=
      { toFun := fun x ↦ ⟨(x.val - a) / (b - a),
          div_pos (sub_pos.2 x.property.1) (sub_pos.2 hab),
          (div_lt_one (sub_pos.2 hab)).2 (sub_lt_sub_right x.property.2 a)⟩
        invFun := fun y ↦ ⟨a + (b - a) * y.val,
          by nlinarith [y.property.1], by nlinarith [y.property.2]⟩
        left_inv := fun x ↦ Subtype.ext (by
          have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [hba]; ring)
        right_inv := fun y ↦ Subtype.ext (by
          have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [hba]; ring)
        continuous_toFun := ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _
        continuous_invFun :=
          (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _ }
    let e3 : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
      { toFun := fun y ↦ Real.log (y.val / (1 - y.val))
        invFun := fun t ↦ ⟨Real.exp t / (1 + Real.exp t),
          div_pos (Real.exp_pos t) (by linarith [Real.exp_pos t]),
          (div_lt_one (by linarith [Real.exp_pos t])).2 (by linarith)⟩
        left_inv := fun y ↦ Subtype.ext (by
          dsimp only
          have hy1 : 0 < 1 - y.val := sub_pos.2 y.property.2
          rw [Real.exp_log (div_pos y.property.1 hy1)]
          field_simp [hy1.ne']; ring)
        right_inv := fun t ↦ by
          dsimp only
          have hexp : 0 < Real.exp t := Real.exp_pos t
          have hne : 1 + Real.exp t ≠ 0 := by linarith
          have h1 : 1 - Real.exp t / (1 + Real.exp t) = 1 / (1 + Real.exp t) := by
            field_simp [hne]; ring
          rw [h1, show (Real.exp t / (1 + Real.exp t)) / (1 / (1 + Real.exp t)) = Real.exp t by
            field_simp [hne], Real.log_exp]
        continuous_toFun := (continuous_subtype_val.div
          (continuous_const.sub continuous_subtype_val)
          (fun z : Ioo (0 : ℝ) 1 ↦ (sub_pos.2 z.property.2).ne')).log
          (fun z : Ioo (0 : ℝ) 1 ↦ (div_pos z.property.1 (sub_pos.2 z.property.2)).ne')
        continuous_invFun := (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
          (fun t ↦ by change 1 + Real.exp t ≠ 0; linarith [Real.exp_pos t])).subtype_mk _ }
    exact ⟨(e1.trans e2).trans e3⟩
  · let a := sInf W
    have hW_eq : W = Ioi a := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h1 : x - ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
        exact lt_of_le_of_lt (csInf_le hbl h1) (by linarith)
      · intro hx
        obtain ⟨u, huW, hux⟩ := exists_lt_of_csInf_lt hWne hx
        have hnotub : ¬x ∈ upperBounds W := fun h ↦ hbu ⟨x, h⟩
        rw [mem_upperBounds] at hnotub; push Not at hnotub
        obtain ⟨v, hvW, hxv⟩ := hnotub
        exact hWord.out huW hvW ⟨hux.le, hxv.le⟩
    let e2 : Ioi a ≃ₜ ℝ :=
      { toFun := fun x ↦ Real.log (x.val - a)
        invFun := fun t ↦ ⟨a + Real.exp t, by change a < a + Real.exp t; linarith [Real.exp_pos t]⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only; rw [Real.exp_log (sub_pos.2 x.property)]; ring)
        right_inv := fun t ↦ by simp [Real.log_exp]
        continuous_toFun := (continuous_subtype_val.sub continuous_const).log
          (fun x : Ioi a ↦ (sub_pos.2 x.property).ne')
        continuous_invFun := (continuous_const.add Real.continuous_exp).subtype_mk
          (fun t ↦ by change a < a + Real.exp t; linarith [Real.exp_pos t]) }
    exact ⟨(Homeomorph.setCongr hW_eq).trans e2⟩
  · let b := sSup W
    have hW_eq : W = Iio b := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h2 : x + ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
        exact lt_of_lt_of_le (by linarith) (le_csSup hbu h2)
      · intro hx
        obtain ⟨v, hvW, hxv⟩ := exists_lt_of_lt_csSup hWne hx
        have hnotlb : ¬x ∈ lowerBounds W := fun h ↦ hbl ⟨x, h⟩
        rw [mem_lowerBounds] at hnotlb; push Not at hnotlb
        obtain ⟨u, huW, hux⟩ := hnotlb
        exact hWord.out huW hvW ⟨hux.le, hxv.le⟩
    let e2 : Iio b ≃ₜ ℝ :=
      { toFun := fun x ↦ Real.log (b - x.val)
        invFun := fun t ↦ ⟨b - Real.exp t, by change b - Real.exp t < b; linarith [Real.exp_pos t]⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only; rw [Real.exp_log (sub_pos.2 x.property)]; ring)
        right_inv := fun t ↦ by simp [Real.log_exp]
        continuous_toFun := (continuous_const.sub continuous_subtype_val).log
          (fun x : Iio b ↦ (sub_pos.2 x.property).ne')
        continuous_invFun := (continuous_const.sub Real.continuous_exp).subtype_mk
          (fun t ↦ by change b - Real.exp t < b; linarith [Real.exp_pos t]) }
    exact ⟨(Homeomorph.setCongr hW_eq).trans e2⟩
  · have hW_eq : W = univ := hWord.isPreconnected.eq_univ_of_unbounded hbl hbu
    exact ⟨(Homeomorph.setCongr hW_eq).trans (Homeomorph.Set.univ ℝ)⟩

/-- Autohomeomorphisms map connected components to connected components. -/
private theorem image_connectedComponent_homeomorph (e : X ≃ₜ X) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) := by
  apply Subset.antisymm
  · have himg : IsPreconnected (e '' connectedComponent x) :=
      isPreconnected_connectedComponent.image e e.continuous.continuousOn
    exact himg.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
  · intro y hy
    have h1 : e.symm y ∈ connectedComponent x := by
      have hsub := (isPreconnected_connectedComponent.image e.symm
        e.symm.continuous.continuousOn).subset_connectedComponent ⟨e x, mem_connectedComponent, rfl⟩
      have : e.symm y ∈ connectedComponent (e.symm (e x)) := hsub ⟨y, hy, rfl⟩
      simpa using this
    exact ⟨e.symm y, h1, e.apply_symm_apply y⟩

/-- In a homogeneous space embedded in `ℝ`, the image of any nontrivial connected component has no
minimum and no maximum, hence is open in `ℝ`. -/
private theorem isOpen_image_connectedComponent_of_homogeneous [HomogeneousSpace X]
    {f : X → ℝ} (hf : Topology.IsEmbedding f) {x : X}
    (hnt : (connectedComponent x).Nontrivial) :
    IsOpen (f '' connectedComponent x) := by
  let C := connectedComponent x
  have hCord : (f '' C).OrdConnected :=
    (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
  have hno_ext : ∀ (p q l r : X), p ∈ C → q ∈ C → l ∈ C → r ∈ C →
      f l < f q → f q < f r → IsPreconnected (C \ {p}) → False := by
    intro p q l r hp hq hl hr hlq hqr hCp_conn
    obtain ⟨e, he⟩ := HomogeneousSpace.out p q
    have heC : e '' C = C := by
      have h1 : connectedComponent p = C := (connectedComponent_eq hp).symm
      have h2 : connectedComponent q = C := (connectedComponent_eq hq).symm
      calc e '' C = e '' connectedComponent p := by rw [h1]
        _ = connectedComponent (e p) := image_connectedComponent_homeomorph e p
        _ = C := by rw [he, h2]
    have hCq_conn : IsPreconnected (C \ {q}) := by
      have himg : e '' (C \ {p}) = C \ {q} := by
        rw [image_sdiff e.injective, heC, image_singleton, he]
      rw [← himg]
      exact hCp_conn.image e e.continuous.continuousOn
    have hcov : C \ {q} ⊆ f ⁻¹' Iio (f q) ∪ f ⁻¹' Ioi (f q) := fun z ⟨_, hzq⟩ ↦
      lt_or_gt_of_ne fun h ↦ hzq (hf.injective h)
    have hne1 : ((C \ {q}) ∩ f ⁻¹' Iio (f q)).Nonempty :=
      ⟨l, ⟨hl, fun h ↦ by have : l = q := mem_singleton_iff.1 h; rw [this] at hlq; linarith⟩, hlq⟩
    have hne2 : ((C \ {q}) ∩ f ⁻¹' Ioi (f q)).Nonempty :=
      ⟨r, ⟨hr, fun h ↦ by have : r = q := mem_singleton_iff.1 h; rw [this] at hqr; linarith⟩, hqr⟩
    obtain ⟨z, _, hz1, hz2⟩ := hCq_conn _ _ (isOpen_Iio.preimage hf.continuous)
      (isOpen_Ioi.preimage hf.continuous) hcov hne1 hne2
    exact lt_asymm hz1 hz2
  have hno_min : ∀ p ∈ C, ∃ u ∈ C, f u < f p := by
    intro p hp
    by_contra hmin; push Not at hmin
    obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := hnt
    have hr : ∃ r ∈ C, f p < f r := by
      by_cases h1 : y₁ = p
      · exact ⟨y₂, hy₂, lt_of_le_of_ne (hmin y₂ hy₂) fun h ↦ h12 (h1.trans (hf.injective h))⟩
      · exact ⟨y₁, hy₁, lt_of_le_of_ne (hmin y₁ hy₁) fun h ↦ h1 (hf.injective h.symm)⟩
    obtain ⟨r, hrC, hpr⟩ := hr
    have hmid : (f p + f r) / 2 ∈ Icc (f p) (f r) := ⟨by linarith, by linarith⟩
    obtain ⟨q, hqC, hfq⟩ := hCord.out ⟨p, hp, rfl⟩ ⟨r, hrC, rfl⟩ hmid
    have hCp_conn : IsPreconnected (C \ {p}) := by
      rw [← hf.isInducing.isPreconnected_image, image_sdiff hf.injective, image_singleton]
      exact (⟨by
        rintro t₁ ⟨ht₁, ht₁p⟩ t₂ ⟨ht₂, _⟩ t ⟨h1, h2⟩
        refine ⟨hCord.out ht₁ ht₂ ⟨h1, h2⟩, fun htp ↦ ?_⟩
        have ht₁ge : f p ≤ t₁ := by obtain ⟨z, hzC, rfl⟩ := ht₁; exact hmin z hzC
        have ht₁gt : f p < t₁ := lt_of_le_of_ne ht₁ge (Ne.symm ht₁p)
        have : t = f p := htp
        linarith⟩ : ((f '' C) \ {f p}).OrdConnected).isPreconnected
    exact hno_ext p q p r hp hqC hp hrC (by linarith) (by linarith) hCp_conn
  have hno_max : ∀ p ∈ C, ∃ v ∈ C, f p < f v := by
    intro p hp
    by_contra hmax; push Not at hmax
    obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := hnt
    have hl : ∃ l ∈ C, f l < f p := by
      by_cases h1 : y₁ = p
      · exact ⟨y₂, hy₂, lt_of_le_of_ne (hmax y₂ hy₂) fun h ↦ h12 (h1.trans (hf.injective h).symm)⟩
      · exact ⟨y₁, hy₁, lt_of_le_of_ne (hmax y₁ hy₁) fun h ↦ h1 (hf.injective h)⟩
    obtain ⟨l, hlC, hlp⟩ := hl
    have hmid : (f l + f p) / 2 ∈ Icc (f l) (f p) := ⟨by linarith, by linarith⟩
    obtain ⟨q, hqC, hfq⟩ := hCord.out ⟨l, hlC, rfl⟩ ⟨p, hp, rfl⟩ hmid
    have hCp_conn : IsPreconnected (C \ {p}) := by
      rw [← hf.isInducing.isPreconnected_image, image_sdiff hf.injective, image_singleton]
      exact (⟨by
        rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, ht₂p⟩ t ⟨h1, h2⟩
        refine ⟨hCord.out ht₁ ht₂ ⟨h1, h2⟩, fun htp ↦ ?_⟩
        have ht₂le : t₂ ≤ f p := by obtain ⟨z, hzC, rfl⟩ := ht₂; exact hmax z hzC
        have ht₂lt : t₂ < f p := lt_of_le_of_ne ht₂le ht₂p
        have : t = f p := htp
        linarith⟩ : ((f '' C) \ {f p}).OrdConnected).isPreconnected
    exact hno_ext p q l p hp hqC hlC hp (by linarith) (by linarith) hCp_conn
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hpC, rfl⟩
  obtain ⟨u, huC, hup⟩ := hno_min p hpC
  obtain ⟨v, hvC, hpv⟩ := hno_max p hpC
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hup, hpv⟩)
    fun t ht ↦ hCord.out ⟨u, huC, rfl⟩ ⟨v, hvC, rfl⟩ ⟨ht.1.le, ht.2.le⟩

/-- Structure theorem: every homogeneous non-totally-disconnected space embeddable in `ℝ` is
homeomorphic to `ι × ℝ` for a nonempty countable discrete index type `ι : Type 0`. -/
private theorem homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod
    [EmbeddableInRealLine X] [HomogeneousSpace X] (hntd : ¬TotallyDisconnectedSpace X) :
    ∃ (ι : Type) (_ : TopologicalSpace ι),
      DiscreteTopology ι ∧ Nonempty ι ∧ Countable ι ∧ Nonempty (X ≃ₜ ι × ℝ) := by
  classical
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hex_nt : ∃ x₀ : X, (connectedComponent x₀).Nontrivial := by
    by_contra h; push Not at h; apply hntd
    exact ⟨fun s _ hs x hx y hy ↦ h x mem_connectedComponent (hs.subset_connectedComponent hx hy)⟩
  obtain ⟨x₀, a, ha, b, hb, hab⟩ := hex_nt
  have hC0_ord : (f '' connectedComponent x₀).OrdConnected :=
    (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
  have hex_c : ∃ c ∈ connectedComponent x₀, ∃ U : Set X,
      IsOpen U ∧ c ∈ U ∧ U ⊆ connectedComponent x₀ := by
    have haux : ∀ {u v : X}, u ∈ connectedComponent x₀ → v ∈ connectedComponent x₀ → f u < f v →
        ∃ c ∈ connectedComponent x₀, ∃ U : Set X,
          IsOpen U ∧ c ∈ U ∧ U ⊆ connectedComponent x₀ := fun {u v} hu hv huv ↦ by
      have hIcc := hC0_ord.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      have hmid : (f u + f v) / 2 ∈ Icc (f u) (f v) := ⟨by linarith, by linarith⟩
      obtain ⟨c, hcC, hfc⟩ := hIcc hmid
      refine ⟨c, hcC, f ⁻¹' Ioo (f u) (f v), isOpen_Ioo.preimage hf.continuous,
        by rw [mem_preimage, hfc]; exact ⟨by linarith, by linarith⟩, fun z hz ↦ ?_⟩
      obtain ⟨w, hwC, hwf⟩ := hIcc ⟨hz.1.le, hz.2.le⟩
      rwa [hf.injective hwf] at hwC
    rcases lt_or_gt_of_ne (fun h ↦ hab (hf.injective h)) with hlt | hgt
    · exact haux ha hb hlt
    · exact haux hb ha hgt
  obtain ⟨c, hcC, U₀, hU₀o, hcU₀, hU₀sub⟩ := hex_c
  have hcomp_open : ∀ x : X, IsOpen (connectedComponent x) := fun x ↦ by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨e, he⟩ := HomogeneousSpace.out c y
    have hcomp_eq : e '' connectedComponent c = connectedComponent y :=
      he ▸ image_connectedComponent_homeomorph e c
    refine Filter.mem_of_superset ((e.isOpenMap U₀ hU₀o).mem_nhds ⟨c, hcU₀, he⟩) ?_
    rw [connectedComponent_eq hy, ← hcomp_eq, ← connectedComponent_eq hcC]
    exact image_mono hU₀sub
  have hcomp_nt : ∀ x : X, (connectedComponent x).Nontrivial := fun x ↦ by
    obtain ⟨e, he⟩ := HomogeneousSpace.out x₀ x
    rw [← he, ← image_connectedComponent_homeomorph e x₀]
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun h ↦ hab (e.injective h)⟩
  have hcomp_img_open : ∀ x : X, IsOpen (f '' connectedComponent x) := fun x ↦
    isOpen_image_connectedComponent_of_homogeneous hf (hcomp_nt x)
  let ι : Type := {W : Set ℝ // ∃ x : X, W = f '' connectedComponent x}
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hι_ne : Nonempty ι := ⟨⟨f '' connectedComponent x₀, x₀, rfl⟩⟩
  have hι_cnt : Countable ι := by
    have hrat : ∀ c : ι, ∃ q : ℚ, (q : ℝ) ∈ c.val := fun c ↦ by
      obtain ⟨x, hx⟩ := c.property
      have hWo : IsOpen c.val := hx ▸ hcomp_img_open x
      have hWne : c.val.Nonempty := hx ▸ ⟨f x, x, mem_connectedComponent, rfl⟩
      obtain ⟨r, hrW, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty c.val hWo hWne
      exact ⟨q, hrW⟩
    choose qFun hqFun using hrat
    have hinj : Injective qFun := fun c₁ c₂ hq ↦ by
      obtain ⟨x₁, hx₁⟩ := c₁.property; obtain ⟨x₂, hx₂⟩ := c₂.property
      obtain ⟨y₁, hy₁, hf1⟩ := (hx₁ ▸ hqFun c₁ : (qFun c₁ : ℝ) ∈ f '' connectedComponent x₁)
      obtain ⟨y₂, hy₂, hf2⟩ := (hq ▸ hx₂ ▸ hqFun c₂ : (qFun c₁ : ℝ) ∈ f '' connectedComponent x₂)
      have hy : y₁ = y₂ := hf.injective (hf1.trans hf2.symm)
      have hceq : connectedComponent x₁ = connectedComponent x₂ :=
        (connectedComponent_eq hy₁).trans (hy ▸ (connectedComponent_eq hy₂).symm)
      exact Subtype.ext (hx₁.trans (hceq ▸ hx₂.symm))
    exact hinj.countable
  let eW (c : ι) : c.val ≃ₜ ℝ := Classical.choice (by
    obtain ⟨x, hx⟩ := c.property
    exact nonempty_homeomorph_real_of_open_ordConnected (hx ▸ hcomp_img_open x)
      (hx ▸ (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected)
      (hx ▸ ⟨f x, x, mem_connectedComponent, rfl⟩))
  let compOf (x : X) : ι := ⟨f '' connectedComponent x, x, rfl⟩
  have hcompOf_cont : Continuous compOf := by
    rw [continuous_def]; intro S _
    have heq : compOf ⁻¹' S = ⋃ (x : X) (_ : compOf x ∈ S), connectedComponent x := by
      ext y; simp only [mem_preimage, mem_iUnion]
      refine ⟨fun hy ↦ ⟨y, hy, mem_connectedComponent⟩, fun ⟨x, hxS, hyx⟩ ↦ ?_⟩
      have hceq : compOf y = compOf x := Subtype.ext (by
        change f '' connectedComponent y = f '' connectedComponent x
        rw [← connectedComponent_eq hyx])
      exact hceq ▸ hxS
    rw [heq]; exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hcomp_open x
  let toFun : X → ι × ℝ := fun x ↦
    (compOf x, eW (compOf x) ⟨f x, x, mem_connectedComponent, rfl⟩)
  have hinv_ex : ∀ p : ι × ℝ, ∃ x : X, f x = ((eW p.1).symm p.2).val ∧ compOf x = p.1 := by
    rintro ⟨c, r⟩; obtain ⟨x₀', hx₀'⟩ := c.property
    obtain ⟨x, hxC, hfx⟩ := (hx₀' ▸ ((eW c).symm r).property :
      ((eW c).symm r).val ∈ f '' connectedComponent x₀')
    refine ⟨x, hfx, Subtype.ext ?_⟩
    change f '' connectedComponent x = c.val
    rw [← connectedComponent_eq hxC, ← hx₀']
  let invFun : ι × ℝ → X := fun p ↦ (hinv_ex p).choose
  have hinv_f : ∀ p, f (invFun p) = ((eW p.1).symm p.2).val := fun p ↦ (hinv_ex p).choose_spec.1
  have hinv_c : ∀ p, compOf (invFun p) = p.1 := fun p ↦ (hinv_ex p).choose_spec.2
  have hto_cont : Continuous toFun := by
    refine hcompOf_cont.prodMk ?_
    rw [continuous_iff_continuousAt]; intro x
    let locMap : connectedComponent x → ℝ :=
      fun z ↦ eW (compOf x) ⟨f z.val, z.val, z.property, rfl⟩
    have hloc_cont : Continuous locMap :=
      (eW (compOf x)).continuous.comp ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
    have hU : connectedComponent x ∈ 𝓝 x := (hcomp_open x).mem_nhds mem_connectedComponent
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hca :=
      Metric.tendsto_nhds.1 (hloc_cont.continuousAt (x := ⟨x, mem_connectedComponent⟩)) ε hε
    rw [nhds_subtype_eq_comap] at hca
    obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 hca
    filter_upwards [Filter.inter_mem hU hV] with y ⟨hyC, hyV⟩
    have hceq : compOf y = compOf x := Subtype.ext (by
      change f '' connectedComponent y = f '' connectedComponent x
      rw [← connectedComponent_eq hyC])
    have hval_y : (toFun y).2 = locMap ⟨y, hyC⟩ := by
      dsimp only [toFun, locMap]
      have h1 : ∀ (c' : ι) (hc' : c' = compOf x) (hmem : f y ∈ c'.val),
          eW c' ⟨f y, hmem⟩ = eW (compOf x) ⟨f y, hc' ▸ hmem⟩ := by rintro _ rfl _; rfl
      exact h1 (compOf y) hceq _
    change dist (toFun y).2 (toFun x).2 < ε
    rw [hval_y]
    exact hVsub (show (⟨y, hyC⟩ : connectedComponent x).val ∈ V from hyV)
  have hinv_cont : Continuous invFun := by
    rw [hf.isInducing.continuous_iff, continuous_iff_continuousAt]
    rintro ⟨ci, r⟩
    have hslice : Continuous (fun t : ℝ ↦ ((eW ci).symm t).val) :=
      continuous_subtype_val.comp (eW ci).symm.continuous
    have heq : ∀ᶠ p : ι × ℝ in 𝓝 (ci, r), f (invFun p) = ((eW ci).symm p.2).val := by
      have hmem : ({ci} : Set ι) ×ˢ univ ∈ 𝓝 (ci, r) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod ((isOpen_discrete {ci}).mem_nhds rfl) univ_mem
      filter_upwards [hmem] with p hp
      have hpc : p.1 = ci := hp.1; rw [hinv_f p, hpc]
    exact (hslice.continuousAt.comp continuousAt_snd).congr (heq.mono fun _ h ↦ h.symm)
  refine ⟨ι, inferInstance, inferInstance, hι_ne, hι_cnt, ⟨
    { toFun := toFun, invFun := invFun
      left_inv := fun x ↦ hf.injective (by rw [hinv_f (toFun x)]; simp [toFun])
      right_inv := fun ⟨ci, r⟩ ↦ Prod.ext (hinv_c (ci, r)) (by
        dsimp only [toFun]
        have h1 : ∀ (c' : ι) (hc' : ci = c') (hmem : f (invFun (ci, r)) ∈ c'.val),
            eW c' ⟨f (invFun (ci, r)), hmem⟩ = r := by
          rintro _ rfl hmem
          have hsub : (⟨f (invFun (ci, r)), hmem⟩ : ci.val) = (eW ci).symm r :=
            Subtype.ext (hinv_f (ci, r))
          rw [hsub, Homeomorph.apply_symm_apply]
        exact h1 (compOf (invFun (ci, r))) (hinv_c (ci, r)).symm _)
      continuous_toFun := hto_cont, continuous_invFun := hinv_cont }⟩⟩

/-- Every homogeneous non-totally-disconnected space embeddable in `ℝ` is locally connected. -/
theorem embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyConnected
    [EmbeddableInRealLine X] [HomogeneousSpace X] (h : ¬TotallyDisconnectedSpace X) :
    LocallyConnectedSpace X := by
  obtain ⟨ι, tι, hdisc, _, _, ⟨e⟩⟩ :=
    homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod (X := X) h
  let _ : TopologicalSpace ι := tι
  have _ : DiscreteTopology ι := hdisc
  have _ : LocallyConnectedSpace (ι × ℝ) := by
    refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun ⟨c, r⟩ s hs ↦ ?_
    obtain ⟨U, hUs, hUo, hcrU⟩ := mem_nhds_iff.1 hs
    have hslice : {t : ℝ | (c, t) ∈ U} ∈ 𝓝 r :=
      (hUo.preimage (continuous_const.prodMk continuous_id)).mem_nhds hcrU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hslice
    let V : Set (ι × ℝ) := ({c} : Set ι) ×ˢ Metric.ball r ε
    refine ⟨V, fun ⟨c', t⟩ ⟨hc', ht⟩ ↦ hUs (by have : c' = c := hc'; rw [this]; exact hball ht),
      (isOpen_discrete {c}).prod Metric.isOpen_ball, ⟨rfl, Metric.mem_ball_self hε⟩,
      isConnected_singleton.prod ((convex_ball r ε).isConnected ⟨r, Metric.mem_ball_self hε⟩)⟩
  exact (Homeomorph.locallyConnectedSpace_iff e).2 inferInstance

/-- Every homogeneous non-totally-disconnected space embeddable in `ℝ` is locally compact. -/
theorem embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyCompact
    [EmbeddableInRealLine X] [HomogeneousSpace X] (h : ¬TotallyDisconnectedSpace X) :
    LocallyCompactSpace X := by
  obtain ⟨ι, tι, hdisc, _, _, ⟨e⟩⟩ :=
    homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod (X := X) h
  let _ : TopologicalSpace ι := tι
  have _ : DiscreteTopology ι := hdisc
  exact e.isOpenEmbedding.locallyCompactSpace

/-- No homogeneous non-totally-disconnected space embeddable in `ℝ` is compact. -/
theorem embeddableInRealLine_homogeneous_not_totallyDisconnected_not_compact
    [EmbeddableInRealLine X] [HomogeneousSpace X] (h : ¬TotallyDisconnectedSpace X) :
    ¬CompactSpace X := by
  intro _
  obtain ⟨ι, tι, _, ⟨c₀⟩, _, ⟨e⟩⟩ :=
    homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod (X := X) h
  let _ : TopologicalSpace ι := tι
  have _ : CompactSpace (ι × ℝ) := (Homeomorph.compactSpace_iff e).1 inferInstance
  have _ : CompactSpace ℝ := by
    have hsurj : Surjective (Prod.snd : ι × ℝ → ℝ) := fun r ↦ ⟨(c₀, r), rfl⟩
    rw [← isCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
    exact isCompact_univ.image continuous_snd
  exact not_compactSpace_iff.2 inferInstance ‹CompactSpace ℝ›

/-- Every homogeneous non-totally-disconnected space embeddable in `ℝ` admits a topological group
structure. -/
theorem admitsTopologicalGroupStructure_of_embeddableInRealLine_homogeneous
    [EmbeddableInRealLine X] [HomogeneousSpace X] (h : ¬TotallyDisconnectedSpace X) :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨ι, tι, hdisc, hne, hcnt, ⟨e⟩⟩ :=
    homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod (X := X) h
  let _ : TopologicalSpace ι := tι
  have _ : DiscreteTopology ι := hdisc
  have hι_grp : AdmitsTopologicalGroupStructure ι := by
    by_cases hfin : Finite ι
    · have _ : Fintype ι := Fintype.ofFinite ι
      let n : ℕ := Fintype.card ι
      have _ : NeZero n := ⟨Fintype.card_ne_zero⟩
      let _ : TopologicalSpace (ZMod n) := ⊥
      have _ : DiscreteTopology (ZMod n) := ⟨rfl⟩
      have _ : IsTopologicalAddGroup (ZMod n) :=
        { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }
      let eqv : ι ≃ ZMod n := (Fintype.equivFin ι).trans (ZMod.finEquiv n).toEquiv
      let h_homeo : ZMod n ≃ₜ ι :=
        { toEquiv := eqv.symm
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      have hZmod : AdmitsTopologicalGroupStructure (ZMod n) :=
        admitsTopologicalGroupStructure_of_addGroup
      exact (Homeomorph.admitsTopologicalGroupStructure_iff h_homeo).1 hZmod
    · have _ : Infinite ι := not_finite_iff_infinite.1 hfin
      let _ : Encodable ι := Encodable.ofCountable ι
      let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
      let eqv : ℤ ≃ ι := Equiv.intEquivNat.trans (Denumerable.eqv ι).symm
      let h_homeo : ℤ ≃ₜ ι :=
        { toEquiv := eqv
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      have hZ : AdmitsTopologicalGroupStructure ℤ := admitsTopologicalGroupStructure_of_addGroup
      exact (Homeomorph.admitsTopologicalGroupStructure_iff h_homeo).1 hZ
  obtain ⟨gι, hgι⟩ := hι_grp.out
  obtain ⟨gℝ, hgℝ⟩ := realLine_admitsTopologicalGroupStructure.out
  let _ : Group ι := gι
  have _ : IsTopologicalGroup ι := hgι
  let _ : Group ℝ := gℝ
  have _ : IsTopologicalGroup ℝ := hgℝ
  have hprod : AdmitsTopologicalGroupStructure (ι × ℝ) := ⟨inferInstance, inferInstance⟩
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).2 hprod

/-- Every homogeneous non-totally-disconnected space embeddable in `ℝ` is countable dense
homogeneous. -/
theorem embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous
    [EmbeddableInRealLine X] [HomogeneousSpace X] (h : ¬TotallyDisconnectedSpace X) :
    CountableDenseHomogeneousSpace X := by
  obtain ⟨ι, tι, hdisc, _, _, ⟨e⟩⟩ :=
    homogeneous_embeddableInRealLine_not_totallyDisconnected_homeomorph_prod (X := X) h
  let _ : TopologicalSpace ι := tι
  have _ : DiscreteTopology ι := hdisc
  have hprod : CountableDenseHomogeneousSpace (ι × ℝ) := by
    refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
    have hslice_c : ∀ (D : Set (ι × ℝ)), D.Countable → ∀ c : ι, {r : ℝ | (c, r) ∈ D}.Countable :=
      fun D hDc c ↦ hDc.preimage fun _ _ heq ↦ (Prod.mk.inj heq).2
    have hslice_d : ∀ (D : Set (ι × ℝ)), Dense D → ∀ c : ι, Dense {r : ℝ | (c, r) ∈ D} :=
      fun D hDd c ↦ by
        rw [dense_iff_inter_open]
        intro U hUo ⟨r₀, hr₀⟩
        obtain ⟨⟨c', r⟩, ⟨hc', hrU⟩, hmem⟩ := hDd.inter_open_nonempty (({c} : Set ι) ×ˢ U)
          ((isOpen_discrete {c}).prod hUo) ⟨(c, r₀), rfl, hr₀⟩
        have hce : c' = c := hc'
        exact ⟨r, hrU, hce ▸ hmem⟩
    have hex : ∀ c : ι, ∃ h : ℝ ≃ₜ ℝ, h '' {r : ℝ | (c, r) ∈ D₁} = {r : ℝ | (c, r) ∈ D₂} :=
      fun c ↦ realLine_countableDenseHomogeneous.out _ _ (hslice_c D₁ hD₁c c) (hslice_d D₁ hD₁d c)
        (hslice_c D₂ hD₂c c) (hslice_d D₂ hD₂d c)
    choose hc hhc using hex
    have hcont_fiber : ∀ (f : ι → ℝ → ℝ), (∀ c, Continuous (f c)) →
        Continuous (fun p : ι × ℝ ↦ (p.1, f p.1 p.2)) := by
      intro f hf
      refine continuous_fst.prodMk ?_
      rw [continuous_iff_continuousAt]
      rintro ⟨c, r⟩
      have heq : ∀ᶠ p : ι × ℝ in 𝓝 (c, r), f p.1 p.2 = f c p.2 := by
        have hmem : ({c} : Set ι) ×ˢ univ ∈ 𝓝 (c, r) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod ((isOpen_discrete {c}).mem_nhds rfl) univ_mem
        filter_upwards [hmem] with p hp
        have hpc : p.1 = c := hp.1
        rw [hpc]
      exact ((hf c).continuousAt.comp continuousAt_snd).congr (heq.mono fun _ h ↦ h.symm)
    let H : (ι × ℝ) ≃ₜ (ι × ℝ) :=
      { toFun := fun p ↦ (p.1, hc p.1 p.2)
        invFun := fun p ↦ (p.1, (hc p.1).symm p.2)
        left_inv := fun ⟨c, r⟩ ↦ Prod.ext rfl ((hc c).symm_apply_apply r)
        right_inv := fun ⟨c, r⟩ ↦ Prod.ext rfl ((hc c).apply_symm_apply r)
        continuous_toFun := hcont_fiber (fun c ↦ hc c) (fun c ↦ (hc c).continuous)
        continuous_invFun := hcont_fiber (fun c ↦ (hc c).symm) (fun c ↦ (hc c).symm.continuous) }
    refine ⟨H, ?_⟩
    ext ⟨c, r⟩
    simp only [mem_image, Prod.exists]
    constructor
    · rintro ⟨c', r', hmem, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have : hc c' r' ∈ hc c' '' {t : ℝ | (c', t) ∈ D₁} := ⟨r', hmem, rfl⟩
      rw [hhc c'] at this
      exact this
    · intro hmem
      have : r ∈ hc c '' {t : ℝ | (c, t) ∈ D₁} := (hhc c).symm ▸ hmem
      obtain ⟨r', hr', hrr'⟩ := this
      exact ⟨c, r', hr', Prod.ext rfl hrr'⟩
  exact (Homeomorph.countableDenseHomogeneousSpace_iff e).2 hprod

end TopologyByExample.PolishSpaces
