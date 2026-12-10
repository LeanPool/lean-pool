/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Order.CompleteLattice.PiLex
public import LeanPool.TopologyByExample.Spaces.AlexandroffSquare
import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.CompactSuslinInterval
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare
public import LeanPool.TopologyByExample.Spaces.DoubleArrow
public import LeanPool.TopologyByExample.Spaces.Helly
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
import LeanPool.TopologyByExample.Spaces.LexicographicSquare
import LeanPool.TopologyByExample.Spaces.LongCircle
import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffTransfers

/-!
# Harvesting Compact Hausdorff study properties on existing spaces

This file establishes missing Compact Hausdorff study properties on existing spaces in the
repository:

* `tychonoffPlank_not_radial`: the Tychonoff plank `(ω₁ + 1) × (ω + 1)` is not radial.
* `helly_not_hereditarilySeparable`: Helly space is not hereditarily separable.
* `cantorSet_linearlyOrderable`: the Cantor set `ℕ → Bool` is linearly orderable (via the
  lexicographic order).
* `alexandroffSquare_eberleinCompact`: the Alexandroff square is Eberlein compact.
* `longCircle_not_countablyTight`, `longCircle_radial`: the long circle is radial but not
  countably tight.
* `doubleArrow_not_corsonCompact`, `lexicographicSquare_not_corsonCompact`,
  `lexicographicHilbertCube_not_corsonCompact`, `coneLexicographicSquare_not_corsonCompact`:
  failure of Corson compactness via closed embeddings of the double arrow.
* `compactSuslinInterval_linearlyOrderable`, `compactSuslinInterval_cardinalityAtMostContinuum`,
  `compactSuslinInterval_weightAtMostContinuum`, `compactSuslinInterval_not_corsonCompact`:
  orderability, cardinality/weight bounds, and failure of Corson compactness (via a general
  retraction theorem `corsonCompact_connected_linearlyOrderable_separable`) for the compact
  Suslin interval.

This file was written by Gemini (Google's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function OnePoint

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### General transfer helpers -/

/-- A closed continuous surjection preserves radiality. -/
theorem radialSpace_of_isClosedMap_surjective {Y X : Type u} [TopologicalSpace Y]
    [TopologicalSpace X] [RadialSpace Y] {q : Y → X} (hq_cont : Continuous q)
    (hq_closed : IsClosedMap q) (hq_surj : Surjective q) : RadialSpace X := ⟨fun A x hx ↦ by
  have hsub : A ⊆ q '' closure (q ⁻¹' A) := fun a ha ↦ by
    obtain ⟨y, rfl⟩ := hq_surj a
    exact ⟨y, subset_closure ha, rfl⟩
  have hcl : closure A ⊆ q '' closure (q ⁻¹' A) :=
    closure_minimal hsub (hq_closed _ isClosed_closure)
  obtain ⟨y, hy_cl, rfl⟩ := hcl hx
  obtain ⟨S, _, _, _, hSA, hStend⟩ := RadialSpace.out (q ⁻¹' A) y hy_cl
  exact exists_wellOrdered_subset_of_net (I := S) (f := fun s ↦ q s.val)
    (fun s ↦ hSA s.property) ((hq_cont.tendsto y).comp hStend)⟩

/-- Any compact space that embeds into a Corson compact space is itself Corson compact. -/
theorem corsonCompactSpace_of_isEmbedding {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    [CompactSpace Y] [h : CorsonCompactSpace X] {f : Y → X} (hf : IsEmbedding f) :
    CorsonCompactSpace Y := by
  rcases h.out with ⟨_, _, Γ, e, he, hsupp⟩
  exact ⟨⟨inferInstance, hf.t2Space, Γ, e ∘ f, he.comp hf, fun y ↦ hsupp (f y)⟩⟩

/-! ### 1. Tychonoff plank is not radial -/

private theorem tychonoffPlank_onePoint_not_radial :
    ¬RadialSpace (OnePoint OmegaOne × OnePoint ℕ) := by
  intro ⟨hRad⟩
  let A : Set (OnePoint OmegaOne × OnePoint ℕ) := {p | p.1 ≠ ∞ ∧ p.2 ≠ ∞}
  have hcl : ((∞ : OnePoint OmegaOne), (∞ : OnePoint ℕ)) ∈ closure A := by
    rw [mem_closure_iff]
    intro U hUo hU
    obtain ⟨V, W, hVo, hWo, hVinf, hWinf, hVW⟩ := isOpen_prod_iff.1 hUo ∞ ∞ hU
    obtain ⟨b, hb⟩ := TychonoffPlank.exists_forall_lt_mem_of_mem_nhds_infty (hVo.mem_nhds hVinf)
    obtain ⟨j, hj⟩ := exists_gt b
    obtain ⟨n, hn⟩ := (TychonoffPlank.tendsto_coe_nat_infty.eventually (hWo.mem_nhds hWinf)).exists
    exact ⟨(j, n), hVW ⟨hb j hj, hn⟩, ⟨OnePoint.coe_ne_infty j, OnePoint.coe_ne_infty n⟩⟩
  obtain ⟨S, hSne, hSlo, hSwf, hSA, hStend⟩ := hRad A (∞, ∞) hcl
  let _ : LinearOrder S := hSlo
  have : WellFoundedLT S := hSwf
  have : Nonempty S := hSne
  have ha_ex : ∀ n : ℕ, ∃ a : S, ∀ t : S, a ≤ t → t.val.2 ∉ ((↑) : ℕ → OnePoint ℕ) '' Iic n := by
    intro n
    have hK : IsClosed (((↑) : ℕ → OnePoint ℕ) '' Iic n) :=
      ((Set.finite_Iic n).image _).isClosed
    have hUo : IsOpen ((Set.univ : Set (OnePoint OmegaOne)) ×ˢ
        (((↑) : ℕ → OnePoint ℕ) '' Iic n)ᶜ) :=
      isOpen_univ.prod hK.isOpen_compl
    have hinf : ((∞ : OnePoint OmegaOne), (∞ : OnePoint ℕ)) ∈
        (Set.univ : Set (OnePoint OmegaOne)) ×ˢ (((↑) : ℕ → OnePoint ℕ) '' Iic n)ᶜ := by
      refine ⟨trivial, ?_⟩
      rintro ⟨m, _, hm⟩
      exact OnePoint.coe_ne_infty m hm
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hStend) _ hUo hinf)
    exact ⟨a, fun t ht ↦ (ha t ht).2⟩
  choose a ha using ha_ex
  have ha_cof : ∀ t : S, ∃ n : ℕ, t ≤ a n := by
    intro t
    cases ht2 : t.val.2 with
    | infty => exact False.elim ((hSA t.property).2 ht2)
    | coe m =>
      refine ⟨m, ?_⟩
      by_contra hlt
      have hle : a m ≤ t := le_of_not_ge hlt
      exact ha m t hle ⟨m, mem_Iic.2 le_rfl, ht2.symm⟩
  have hx_ex : ∀ n : ℕ, ∃ x : OmegaOne, (a n).val.1 = (x : OnePoint OmegaOne) := by
    intro n
    cases h1 : (a n).val.1 with
    | infty => exact False.elim ((hSA (a n).property).1 h1)
    | coe x => exact ⟨x, rfl⟩
  choose x hx using hx_ex
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_countable (countable_range x)
  let e := onePointHomeomorphWithTop OmegaOne
  let V : Set (OnePoint OmegaOne) := e ⁻¹' Ioi (b : WithTop OmegaOne)
  have hVo : IsOpen V := isOpen_Ioi.preimage e.continuous
  have hVinf : (∞ : OnePoint OmegaOne) ∈ V := by
    change (b : WithTop OmegaOne) < e ∞
    rw [onePointHomeomorphWithTop_infty]
    exact WithTop.coe_lt_top b
  obtain ⟨u, hu⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hStend) (V ×ˢ Set.univ)
    (hVo.prod isOpen_univ) ⟨hVinf, trivial⟩)
  obtain ⟨n, hn⟩ := ha_cof u
  have hanV : (a n).val.1 ∈ V := (hu (a n) hn).1
  rw [hx n] at hanV
  change (b : WithTop OmegaOne) < e (x n) at hanV
  rw [onePointHomeomorphWithTop_coe] at hanV
  exact not_lt_of_ge (hb ⟨n, rfl⟩) (WithTop.coe_lt_coe.1 hanV)

/-- The Tychonoff plank `(ω₁ + 1) × (ω + 1)` is not radial: no well-ordered subset of `ω₁ × ω`
can converge to the corner `(ω₁, ω)`. -/
theorem tychonoffPlank_not_radial :
    ¬RadialSpace (OnePoint OmegaOne × Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0})) := fun h ↦
  tychonoffPlank_onePoint_not_radial
    ((Homeomorph.radialSpace_iff TychonoffPlank.onePointHomeomorph).2 h)

/-! ### 2. Helly space is not hereditarily separable -/

/-- Helly space is not hereditarily separable: its subspace of single-jump functions is discrete
and of cardinality continuum, hence not separable. -/
theorem helly_not_hereditarilySeparable : ¬HereditarilySeparableSpace Helly.Space := by
  intro ⟨hHS⟩
  have : SeparableSpace (range Helly.jump) := hHS (range Helly.jump)
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (range Helly.jump)
  have hD_eq : D = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨y, hy1, hy2⟩ := hDd.inter_open_nonempty {x} (isOpen_discrete {x}) ⟨x, rfl⟩
    exact (mem_singleton_iff.1 hy1) ▸ hy2
  have hcnt : Countable (range Helly.jump) := countable_univ_iff.1 (hD_eq ▸ hDc)
  exact Cardinal.aleph0_lt_continuum.not_ge (Helly.discrete_jumps.2 ▸ Cardinal.mk_le_aleph0)

/-! ### 3. The Cantor set is linearly orderable -/

private theorem bool_lt_iff {a b : Bool} : a < b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem cantor_lex_lt_iff (x y : ℕ → Bool) :
    toLex x < toLex y ↔ ∃ n : ℕ, (∀ i < n, x i = y i) ∧ x n = false ∧ y n = true := by
  constructor
  · rintro ⟨n, hn, hlt⟩
    exact ⟨n, hn, bool_lt_iff.1 hlt⟩
  · rintro ⟨n, hn, hf, ht⟩
    exact ⟨n, hn, bool_lt_iff.2 ⟨hf, ht⟩⟩

private theorem cantor_isOpen_Ioi_lex (a : Lex (ℕ → Bool)) :
    IsOpen {x : ℕ → Bool | a < toLex x} := by
  have hEq : {x : ℕ → Bool | a < toLex x} =
      ⋃ n : ℕ, {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ ofLex a n = false ∧ x n = true} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    have hlt := cantor_lex_lt_iff (ofLex a) x
    rw [toLex_ofLex] at hlt
    rw [hlt]
    constructor
    · rintro ⟨n, hn, ha, hx⟩
      exact ⟨n, fun i hi ↦ (hn i hi).symm, ha, hx⟩
    · rintro ⟨n, hn, ha, hx⟩
      exact ⟨n, fun i hi ↦ (hn i hi).symm, ha, hx⟩
  rw [hEq]
  refine isOpen_iUnion fun n ↦ ?_
  by_cases ha : ofLex a n = false
  · have hEq' : {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ ofLex a n = false ∧ x n = true} =
        (⋂ i ∈ Finset.range n, (fun x : ℕ → Bool ↦ x i) ⁻¹' {ofLex a i}) ∩
          (fun x : ℕ → Bool ↦ x n) ⁻¹' {true} := by
      ext x
      simp [ha]
    rw [hEq']
    exact (isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete _).preimage (continuous_apply i)).inter
      ((isOpen_discrete _).preimage (continuous_apply n))
  · have hEq' :
        {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ ofLex a n = false ∧ x n = true} = ∅ := by
      ext x
      simp [ha]
    rw [hEq']
    exact isOpen_empty

private theorem cantor_isOpen_Iio_lex (a : Lex (ℕ → Bool)) :
    IsOpen {x : ℕ → Bool | toLex x < a} := by
  have hEq : {x : ℕ → Bool | toLex x < a} =
      ⋃ n : ℕ, {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ x n = false ∧ ofLex a n = true} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    have hlt := cantor_lex_lt_iff x (ofLex a)
    rw [toLex_ofLex] at hlt
    exact hlt
  rw [hEq]
  refine isOpen_iUnion fun n ↦ ?_
  by_cases ha : ofLex a n = true
  · have hEq' : {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ x n = false ∧ ofLex a n = true} =
        (⋂ i ∈ Finset.range n, (fun x : ℕ → Bool ↦ x i) ⁻¹' {ofLex a i}) ∩
          (fun x : ℕ → Bool ↦ x n) ⁻¹' {false} := by
      ext x
      simp [ha]
    rw [hEq']
    exact (isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete _).preimage (continuous_apply i)).inter
      ((isOpen_discrete _).preimage (continuous_apply n))
  · have hEq' :
        {x : ℕ → Bool | (∀ i < n, x i = ofLex a i) ∧ x n = false ∧ ofLex a n = true} = ∅ := by
      ext x
      simp [ha]
    rw [hEq']
    exact isOpen_empty

private theorem cantor_cylinder_eq_Icc (x : ℕ → Bool) (N : ℕ) :
    {y : Lex (ℕ → Bool) | ∀ i < N, ofLex y i = x i} =
      Ici (toLex (fun i ↦ if i < N then x i else false)) ∩
        Iic (toLex (fun i ↦ if i < N then x i else true)) := by
  let lo : ℕ → Bool := fun i ↦ if i < N then x i else false
  let hi : ℕ → Bool := fun i ↦ if i < N then x i else true
  ext y
  obtain ⟨y, rfl⟩ := toLex.surjective y
  simp only [mem_ofPred_eq, ofLex_toLex, mem_inter_iff, mem_Ici, mem_Iic]
  constructor
  · intro hy
    constructor
    · by_contra hlt
      obtain ⟨n, _, hyn, hlon⟩ := (cantor_lex_lt_iff y lo).1 (lt_of_not_ge hlt)
      by_cases hnN : n < N
      · have h1 : lo n = x n := by simp [lo, hnN]
        rw [h1, ← hy n hnN, hyn] at hlon
        exact Bool.false_ne_true hlon
      · have h1 : lo n = false := by simp [lo, hnN]
        rw [h1] at hlon
        exact Bool.false_ne_true hlon
    · by_contra hlt
      obtain ⟨n, _, hhin, hyn⟩ := (cantor_lex_lt_iff hi y).1 (lt_of_not_ge hlt)
      by_cases hnN : n < N
      · have h1 : hi n = x n := by simp [hi, hnN]
        rw [h1, ← hy n hnN, hyn] at hhin
        exact Bool.false_ne_true hhin.symm
      · have h1 : hi n = true := by simp [hi, hnN]
        rw [h1] at hhin
        exact Bool.false_ne_true hhin.symm
  · rintro ⟨hlo, hhi⟩ i hiN
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_contra hne
      cases hyi : y i with
      | false =>
        have hxi : x i = true := by
          cases hxi' : x i with
          | false => exact False.elim (hne (hyi.trans hxi'.symm))
          | true => rfl
        have hlt : toLex y < toLex lo := (cantor_lex_lt_iff y lo).2
          ⟨i, fun j hj ↦ by simp [lo, hj.trans hiN, ih j hj (hj.trans hiN)],
            hyi, by simp [lo, hiN, hxi]⟩
        exact not_lt_of_ge hlo hlt
      | true =>
        have hxi : x i = false := by
          cases hxi' : x i with
          | false => rfl
          | true => exact False.elim (hne (hyi.trans hxi'.symm))
        have hlt : toLex hi < toLex y := (cantor_lex_lt_iff hi y).2
          ⟨i, fun j hj ↦ by simp [hi, hj.trans hiN, ih j hj (hj.trans hiN)],
            by simp [hi, hiN, hxi], hyi⟩
        exact not_lt_of_ge hhi hlt

private theorem cantor_Ici_lo_isOpen_order (x : ℕ → Bool) (N : ℕ) :
    let _ : TopologicalSpace (Lex (ℕ → Bool)) := Preorder.topology (Lex (ℕ → Bool))
    IsOpen (Ici (toLex (fun i ↦ if i < N then x i else false))) := by
  classical
  let _ : TopologicalSpace (Lex (ℕ → Bool)) := Preorder.topology (Lex (ℕ → Bool))
  have : OrderTopology (Lex (ℕ → Bool)) := ⟨rfl⟩
  let lo : ℕ → Bool := fun i ↦ if i < N then x i else false
  let F : Finset ℕ := (Finset.range N).filter fun i ↦ x i = true
  by_cases hF : F.Nonempty
  · let k : ℕ := F.max' hF
    have hkF : k ∈ F := Finset.max'_mem F hF
    have hkN : k < N := Finset.mem_range.1 (Finset.mem_filter.1 hkF).1
    have hxk : x k = true := (Finset.mem_filter.1 hkF).2
    have hkmax : ∀ i, k < i → lo i = false := by
      intro i hki
      by_cases hiN : i < N
      · simp only [lo, hiN, ite_true]
        cases hxi : x i with
        | false => rfl
        | true =>
          have hiF : i ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 hiN, hxi⟩
          exact False.elim (not_lt_of_ge (Finset.le_max' F i hiF) hki)
      · simp [lo, hiN]
    let pred : ℕ → Bool := fun i ↦ if i < k then x i else if i = k then false else true
    have hEq : Ici (toLex lo) = Ioi (toLex pred) := by
      ext y
      obtain ⟨y, rfl⟩ := toLex.surjective y
      simp only [mem_Ici, mem_Ioi]
      constructor
      · intro hle
        have hlt : toLex pred < toLex lo := (cantor_lex_lt_iff pred lo).2
          ⟨k, fun i hi ↦ by simp [pred, lo, hi, hi.trans hkN],
            by simp [pred], by simp [lo, hkN, hxk]⟩
        exact lt_of_lt_of_le hlt hle
      · intro hlt
        obtain ⟨m, hm, hpm, hym⟩ := (cantor_lex_lt_iff pred y).1 hlt
        by_contra hnot
        obtain ⟨n, _, hyn, hlon⟩ := (cantor_lex_lt_iff y lo).1 (lt_of_not_ge hnot)
        have hmk : m ≤ k := by
          by_contra hgt
          have hpm' : pred m = true := by
            have h1 : ¬m < k := by omega
            have h2 : m ≠ k := by omega
            simp [pred, h1, h2]
          rw [hpm'] at hpm
          exact Bool.false_ne_true hpm.symm
        rcases lt_or_eq_of_le hmk with hmlt | rfl
        · have hpre_lo : ∀ i < m, lo i = y i := fun i hi ↦ by
            have h1 : pred i = y i := hm i hi
            have h2 : pred i = lo i := by simp [pred, lo, hi.trans hmlt, (hi.trans hmlt).trans hkN]
            rw [← h2, h1]
          have hlom : lo m = false := by
            have h1 : pred m = lo m := by simp [pred, lo, hmlt, hmlt.trans hkN]
            rw [← h1, hpm]
          have hlt2 : toLex lo < toLex y := (cantor_lex_lt_iff lo y).2 ⟨m, hpre_lo, hlom, hym⟩
          exact lt_asymm hlt2 (lt_of_not_ge hnot)
        · have hpre_lo : ∀ i ≤ k, lo i = y i := by
            intro i hi
            rcases lt_or_eq_of_le hi with hilt | rfl
            · have h1 : pred i = y i := hm i hilt
              have h2 : pred i = lo i := by simp [pred, lo, hilt, hilt.trans hkN]
              rw [← h2, h1]
            · simp [lo, hkN, hxk, hym]
          have hkn : k < n := by
            by_contra hle
            have := hpre_lo n (le_of_not_gt hle)
            rw [hyn, hlon] at this
            exact Bool.false_ne_true this.symm
          rw [hkmax n hkn] at hlon
          exact Bool.false_ne_true hlon
    rw [hEq]
    exact isOpen_Ioi
  · have hEq : Ici (toLex lo) = Set.univ := by
      ext y
      obtain ⟨y, rfl⟩ := toLex.surjective y
      simp only [mem_Ici, mem_univ, iff_true]
      by_contra hlt
      obtain ⟨n, _, _, hlon⟩ := (cantor_lex_lt_iff y lo).1 (lt_of_not_ge hlt)
      by_cases hnN : n < N
      · have hxn : x n = true := by simpa [lo, hnN] using hlon
        exact hF ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, hxn⟩⟩
      · have h1 : lo n = false := by simp [lo, hnN]
        rw [h1] at hlon
        exact Bool.false_ne_true hlon
    rw [hEq]
    exact isOpen_univ

private theorem cantor_Iic_hi_isOpen_order (x : ℕ → Bool) (N : ℕ) :
    let _ : TopologicalSpace (Lex (ℕ → Bool)) := Preorder.topology (Lex (ℕ → Bool))
    IsOpen (Iic (toLex (fun i ↦ if i < N then x i else true))) := by
  classical
  let _ : TopologicalSpace (Lex (ℕ → Bool)) := Preorder.topology (Lex (ℕ → Bool))
  have : OrderTopology (Lex (ℕ → Bool)) := ⟨rfl⟩
  let hi : ℕ → Bool := fun i ↦ if i < N then x i else true
  let F : Finset ℕ := (Finset.range N).filter fun i ↦ x i = false
  by_cases hF : F.Nonempty
  · let k : ℕ := F.max' hF
    have hkF : k ∈ F := Finset.max'_mem F hF
    have hkN : k < N := Finset.mem_range.1 (Finset.mem_filter.1 hkF).1
    have hxk : x k = false := (Finset.mem_filter.1 hkF).2
    have hkmax : ∀ i, k < i → hi i = true := by
      intro i hki
      by_cases hiN : i < N
      · simp only [hi, hiN, ite_true]
        cases hxi : x i with
        | true => rfl
        | false =>
          have hiF : i ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 hiN, hxi⟩
          exact False.elim (not_lt_of_ge (Finset.le_max' F i hiF) hki)
      · simp [hi, hiN]
    let succ : ℕ → Bool := fun i ↦ if i < k then x i else if i = k then true else false
    have hEq : Iic (toLex hi) = Iio (toLex succ) := by
      ext y
      obtain ⟨y, rfl⟩ := toLex.surjective y
      simp only [mem_Iic, mem_Iio]
      constructor
      · intro hle
        have hlt : toLex hi < toLex succ := (cantor_lex_lt_iff hi succ).2
          ⟨k, fun i hi' ↦ by simp [succ, hi, hi', hi'.trans hkN],
            by simp [hi, hkN, hxk], by simp [succ]⟩
        exact lt_of_le_of_lt hle hlt
      · intro hlt
        obtain ⟨m, hm, hym, hsm⟩ := (cantor_lex_lt_iff y succ).1 hlt
        by_contra hnot
        obtain ⟨n, _, hhin, hyn⟩ := (cantor_lex_lt_iff hi y).1 (lt_of_not_ge hnot)
        have hmk : m ≤ k := by
          by_contra hgt
          have hsm' : succ m = false := by
            have h1 : ¬m < k := by omega
            have h2 : m ≠ k := by omega
            simp [succ, h1, h2]
          rw [hsm'] at hsm
          exact Bool.false_ne_true hsm
        rcases lt_or_eq_of_le hmk with hmlt | rfl
        · have hpre_hi : ∀ i < m, y i = hi i := fun i hi' ↦ by
            have h1 : y i = succ i := hm i hi'
            have h2 : succ i = hi i := by
              simp [succ, hi, hi'.trans hmlt, (hi'.trans hmlt).trans hkN]
            rw [h1, h2]
          have hhim : hi m = true := by
            have h1 : succ m = hi m := by simp [succ, hi, hmlt, hmlt.trans hkN]
            rw [← h1, hsm]
          have hlt2 : toLex y < toLex hi := (cantor_lex_lt_iff y hi).2 ⟨m, hpre_hi, hym, hhim⟩
          exact lt_asymm hlt2 (lt_of_not_ge hnot)
        · have hpre_hi : ∀ i ≤ k, y i = hi i := by
            intro i hi'
            rcases lt_or_eq_of_le hi' with hilt | rfl
            · have h1 : y i = succ i := hm i hilt
              have h2 : succ i = hi i := by simp [succ, hi, hilt, hilt.trans hkN]
              rw [h1, h2]
            · simp [hi, hkN, hxk, hym]
          have hkn : k < n := by
            by_contra hle
            have := hpre_hi n (le_of_not_gt hle)
            rw [hyn, hhin] at this
            exact Bool.false_ne_true this.symm
          rw [hkmax n hkn] at hhin
          exact Bool.false_ne_true hhin.symm
    rw [hEq]
    exact isOpen_Iio
  · have hEq : Iic (toLex hi) = Set.univ := by
      ext y
      obtain ⟨y, rfl⟩ := toLex.surjective y
      simp only [mem_Iic, mem_univ, iff_true]
      by_contra hlt
      obtain ⟨n, _, hhin, _⟩ := (cantor_lex_lt_iff hi y).1 (lt_of_not_ge hlt)
      by_cases hnN : n < N
      · have hxn : x n = false := by simpa [hi, hnN] using hhin
        exact hF ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hnN, hxn⟩⟩
      · have h1 : hi n = true := by simp [hi, hnN]
        rw [h1] at hhin
        exact Bool.false_ne_true hhin.symm
    rw [hEq]
    exact isOpen_univ

/-- The Cantor set `ℕ → Bool` is linearly orderable: its product topology coincides with the order
topology of the lexicographic linear order. -/
theorem cantorSet_linearlyOrderable :
    ∃ o : LinearOrder (ℕ → Bool), @OrderTopology (ℕ → Bool) _ o.toPreorder := by
  let _ : TopologicalSpace (Lex (ℕ → Bool)) := Preorder.topology (Lex (ℕ → Bool))
  have : OrderTopology (Lex (ℕ → Bool)) := ⟨rfl⟩
  let e : (ℕ → Bool) ≃ₜ Lex (ℕ → Bool) :=
    { toEquiv := toLex
      continuous_toFun := by
        rw [continuous_generateFrom_iff]
        rintro _ ⟨a, rfl | rfl⟩
        · exact cantor_isOpen_Ioi_lex a
        · exact cantor_isOpen_Iio_lex a
      continuous_invFun := by
        rw [continuous_def]
        intro U hUo
        rw [isOpen_iff_forall_mem_open]
        intro x hxU
        obtain ⟨x, rfl⟩ := toLex.surjective x
        obtain ⟨F, u, hux, hFU⟩ := isOpen_pi_iff.1 hUo x hxU
        let N : ℕ := F.sup (fun i ↦ i + 1)
        refine ⟨{y : Lex (ℕ → Bool) | ∀ i < N, ofLex y i = x i}, ?_, ?_, fun _ _ ↦ rfl⟩
        · intro y hy
          refine hFU fun i hiF ↦ ?_
          have hiN : i < N := Nat.lt_of_succ_le (Finset.le_sup (f := fun j ↦ j + 1) hiF)
          change ofLex y i ∈ u i
          rw [hy i hiN]
          exact (hux i hiF).2
        · rw [cantor_cylinder_eq_Icc x N]
          exact (cantor_Ici_lo_isOpen_order x N).inter (cantor_Iic_hi_isOpen_order x N) }
  exact (Homeomorph.linearlyOrderable_iff e).2 ⟨inferInstance, inferInstance⟩

/-! ### 4. Alexandroff square is Eberlein compact -/

/-- The Alexandroff square is Eberlein compact: the map `p ↦ (snd p, t ↦ 1_{fst p = t}(snd p - t))`
embeds it into `c₀(Option [0, 1])` with at most two nonzero coordinates at every point. -/
theorem alexandroffSquare_eberleinCompact : EberleinCompactSpace AlexandroffSquare := by
  classical
  let e : AlexandroffSquare → (Option unitInterval → ℝ) := fun p γ ↦
    match γ with
    | Option.none => (AlexandroffSquare.snd p : ℝ)
    | Option.some t =>
        if AlexandroffSquare.fst p = t then (AlexandroffSquare.snd p : ℝ) - (t : ℝ) else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun γ ↦ ?_
    cases γ with
    | none => exact continuous_subtype_val.comp AlexandroffSquare.continuous_snd
    | some t =>
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hft : AlexandroffSquare.fst p = t
      · by_cases hst : AlexandroffSquare.snd p = t
        · rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          let U : Set AlexandroffSquare :=
            AlexandroffSquare.snd ⁻¹' {y : unitInterval | |(y : ℝ) - (t : ℝ)| < ε}
          have hUo : IsOpen U := AlexandroffSquare.isOpen_snd_preimage <|
            isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
              continuous_const
          have hpU : p ∈ U := by
            change |(AlexandroffSquare.snd p : ℝ) - (t : ℝ)| < ε
            rw [hst, sub_self, abs_zero]
            exact hε
          filter_upwards [hUo.mem_nhds hpU] with q hq
          have hp0 : e p (Option.some t) = 0 := by simp [e, hft, hst]
          rw [Real.dist_eq, hp0, sub_zero]
          dsimp only [e]
          split_ifs
          · exact hq
          · rw [abs_zero]; exact hε
        · have hUo : IsOpen {q : AlexandroffSquare |
              AlexandroffSquare.fst q = t ∧ AlexandroffSquare.snd q ≠ t} :=
            AlexandroffSquare.isOpen_vertical t
          have hev : (fun q ↦ e q (Option.some t)) =ᶠ[𝓝 p]
              fun q ↦ (AlexandroffSquare.snd q : ℝ) - (t : ℝ) := by
            filter_upwards [hUo.mem_nhds ⟨hft, hst⟩] with q hq
            simp only [e, hq.1, ite_true]
          have hbase : Continuous fun q : AlexandroffSquare ↦
              (AlexandroffSquare.snd q : ℝ) - (t : ℝ) :=
            (continuous_subtype_val.comp AlexandroffSquare.continuous_snd).sub continuous_const
          exact hbase.continuousAt.congr hev.symm
      · have hev : (fun q ↦ e q (Option.some t)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(AlexandroffSquare.isOpen_fst_ne t).mem_nhds hft] with q hq
          simp only [e, hq, ite_false]
        exact continuousAt_const.congr hev.symm
  have he_inj : Injective e := by
    intro p q hpq
    have hsnd : AlexandroffSquare.snd p = AlexandroffSquare.snd q :=
      Subtype.ext (congrFun hpq Option.none)
    have hfst : AlexandroffSquare.fst p = AlexandroffSquare.fst q := by
      by_contra hne
      have hp_diag : AlexandroffSquare.snd p = AlexandroffSquare.fst p := by
        have hval := congrFun hpq (Option.some (AlexandroffSquare.fst p))
        simp only [e, ite_true, Ne.symm hne, ite_false] at hval
        exact Subtype.ext (sub_eq_zero.1 hval)
      have hq_diag : AlexandroffSquare.snd q = AlexandroffSquare.fst q := by
        have hval := congrFun hpq (Option.some (AlexandroffSquare.fst q))
        simp only [e, ite_true, hne, ite_false] at hval
        exact Subtype.ext (sub_eq_zero.1 hval.symm)
      exact hne (hp_diag.symm.trans (hsnd.trans hq_diag))
    exact AlexandroffSquare.ext_iff'.2 ⟨hfst, hsnd⟩
  have hc0 : ∀ (p : AlexandroffSquare) (ε : ℝ), 0 < ε →
      {γ : Option unitInterval | ε ≤ |e p γ|}.Finite := by
    intro p ε hε
    refine ((finite_singleton (Option.some (AlexandroffSquare.fst p))).insert Option.none).subset
      ?_
    rintro (_ | t) hγ
    · exact mem_insert _ _
    · by_contra hnot
      have hne : AlexandroffSquare.fst p ≠ t := fun h ↦
        hnot (mem_insert_of_mem _ (mem_singleton_iff.2 (congrArg Option.some h.symm)))
      have : ε ≤ |(0 : ℝ)| := by simpa only [mem_ofPred_eq, e, hne, ite_false] using hγ
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, Option unitInterval, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-! ### 5. Long circle: radial, not countably tight -/

/-- The long circle is not countably tight: `∞` lies in the closure of `[p, →)` in `OpenLongRay`,
but every countable subset of `[p, →)` is bounded above and therefore lies outside a basic
neighbourhood of `∞`. -/
theorem longCircle_not_countablyTight : ¬CountablyTightSpace (OnePoint OpenLongRay) := by
  intro ⟨hCT⟩
  let p : OpenLongRay := default
  let A : Set (OnePoint OpenLongRay) := ((↑) : OpenLongRay → OnePoint OpenLongRay) '' Ici p
  have hmem : (∞ : OnePoint OpenLongRay) ∈ closure A := LongCircle.infty_mem_closure_Ici p
  obtain ⟨C, hCA, hCc, hinfC⟩ := hCT A ∞ hmem
  let S : Set OpenLongRay := ((↑) : OpenLongRay → OnePoint OpenLongRay) ⁻¹' C
  have hSc : S.Countable := hCc.preimage OnePoint.coe_injective
  obtain ⟨b, hb⟩ := OpenLongRay.bddAbove_of_countable hSc
  have hnbhd : LongCircle.nbhd p b ∈ 𝓝 (∞ : OnePoint OpenLongRay) :=
    LongCircle.hasBasis_nhds_infty.mem_of_mem (i := (p, b)) trivial
  obtain ⟨z, hznb, hzC⟩ := mem_closure_iff_nhds.1 hinfC _ hnbhd
  obtain ⟨x, hxp, rfl⟩ := hCA hzC
  have hxb : x ≤ b := hb hzC
  rcases hznb with ⟨y, hy, hyx⟩ | hinf
  · exact hy (OnePoint.coe_injective hyx ▸ ⟨hxp, hxb⟩)
  · exact OnePoint.coe_ne_infty x hinf

/-- The long circle is radial: it is a closed continuous image of the closed long ray, which is
linearly orderable and hence radial. -/
theorem longCircle_radial : RadialSpace (OnePoint OpenLongRay) := by
  have : RadialSpace (OnePoint LongRay) := linearlyOrderable_radial ClosedLongRay.linearlyOrderable
  have hsurj : Surjective LongCircle.ofClosedLongRay := fun z ↦
    let ⟨x, hx⟩ := LongCircle.surjective_ofLongRay z
    ⟨x, hx⟩
  exact radialSpace_of_isClosedMap_surjective LongCircle.continuous_ofClosedLongRay
    LongCircle.continuous_ofClosedLongRay.isClosedMap hsurj

/-! ### 6. Failure of Corson compactness via the double arrow -/

/-- Alexandroff's double arrow is not Corson compact (it is separable and non-metrizable). -/
theorem doubleArrow_not_corsonCompact : ¬CorsonCompactSpace DoubleArrow := fun _ ↦
  DoubleArrow.not_metrizableSpace corsonCompact_separable_metrizable

/-- Embedding of `DoubleArrow` into `LexicographicSquare` sending `(x, 0) ↦ (x, 0)` and
`(x, 1) ↦ (x, 1)`. -/
private def doubleArrowToLexSquare (p : DoubleArrow) : LexicographicSquare :=
  toLex (DoubleArrow.proj p, if (ofLex (p : unitInterval ×ₗ Bool)).2 then 1 else 0)

private theorem doubleArrowToLexSquare_injective : Injective doubleArrowToLexSquare := by
  intro p q hpq
  have h1 : DoubleArrow.proj p = DoubleArrow.proj q := congrArg (fun z ↦ (ofLex z).1) hpq
  have h2 : (if (ofLex (p : unitInterval ×ₗ Bool)).2 then (1 : unitInterval) else 0) =
      (if (ofLex (q : unitInterval ×ₗ Bool)).2 then 1 else 0) :=
    congrArg (fun z ↦ (ofLex z).2) hpq
  apply Subtype.ext
  apply ofLex.injective
  refine Prod.ext h1 ?_
  cases hp : (ofLex (p : unitInterval ×ₗ Bool)).2 <;>
    cases hq : (ofLex (q : unitInterval ×ₗ Bool)).2
  · rfl
  · simp [hp, hq] at h2
  · simp [hp, hq] at h2
  · rfl

private theorem doubleArrowToLexSquare_continuous : Continuous doubleArrowToLexSquare := by
  rw [LexicographicSquare.instOrderTopology.topology_eq_generate_intervals,
    continuous_generateFrom_iff]
  rintro _ ⟨q, rfl | rfl⟩
  · obtain ⟨⟨y, t⟩, rfl⟩ := toLex.surjective q
    by_cases ht1 : t = 1
    · subst ht1
      by_cases hy1 : y = 1
      · subst hy1
        have hEq : doubleArrowToLexSquare ⁻¹' Ioi (toLex (1, 1)) = ∅ := by
          ext p
          simp only [mem_preimage, mem_Ioi, doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex,
            mem_empty_iff_false, iff_false, not_or, not_and]
          refine ⟨not_lt_of_ge unitInterval.le_one', fun _ ↦ ?_⟩
          split_ifs <;> simp
        rw [hEq]; exact isOpen_empty
      · have hy1' : y < 1 := lt_of_le_of_ne unitInterval.le_one' hy1
        have hEq : doubleArrowToLexSquare ⁻¹' Ioi (toLex (y, 1)) =
            Ioi (DoubleArrow.upper y hy1') := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex]
          | upper x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex]
        rw [hEq]; exact isOpen_Ioi
    · have ht1' : t < 1 := lt_of_le_of_ne unitInterval.le_one' ht1
      by_cases hy0 : y = 0
      · subst hy0
        have hEq : doubleArrowToLexSquare ⁻¹' Ioi (toLex (0, t)) = Set.univ := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex, hx]
          | upper x hx =>
            simp only [mem_preimage, mem_Ioi, doubleArrowToLexSquare, DoubleArrow.proj_upper,
              DoubleArrow.snd_upper, ite_true, Prod.Lex.toLex_lt_toLex, mem_univ, iff_true]
            rcases (unitInterval.nonneg' (t := x)).lt_or_eq with hx0 | rfl
            · exact Or.inl hx0
            · exact Or.inr ⟨rfl, ht1'⟩
        rw [hEq]; exact isOpen_univ
      · have hy0' : 0 < y := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hy0)
        have hEq : doubleArrowToLexSquare ⁻¹' Ioi (toLex (y, t)) =
            Ioi (DoubleArrow.lower y hy0') := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex,
              not_lt_of_ge unitInterval.nonneg']
          | upper x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex, ht1', le_iff_lt_or_eq]
        rw [hEq]; exact isOpen_Ioi
  · obtain ⟨⟨y, t⟩, rfl⟩ := toLex.surjective q
    by_cases ht0 : t = 0
    · subst ht0
      by_cases hy0 : y = 0
      · subst hy0
        have hEq : doubleArrowToLexSquare ⁻¹' Iio (toLex (0, 0)) = ∅ := by
          ext p
          simp only [mem_preimage, mem_Iio, doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex,
            mem_empty_iff_false, iff_false, not_or, not_and]
          refine ⟨not_lt_of_ge unitInterval.nonneg', fun _ ↦ ?_⟩
          split_ifs <;> simp
        rw [hEq]; exact isOpen_empty
      · have hy0' : 0 < y := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hy0)
        have hEq : doubleArrowToLexSquare ⁻¹' Iio (toLex (y, 0)) =
            Iio (DoubleArrow.lower y hy0') := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex]
          | upper x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex]
        rw [hEq]; exact isOpen_Iio
    · have ht0' : 0 < t := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ht0)
      by_cases hy1 : y = 1
      · subst hy1
        have hEq : doubleArrowToLexSquare ⁻¹' Iio (toLex (1, t)) = Set.univ := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp only [mem_preimage, mem_Iio, doubleArrowToLexSquare, DoubleArrow.proj_lower,
              DoubleArrow.snd_lower, Bool.false_eq_true, ite_false, Prod.Lex.toLex_lt_toLex,
              mem_univ, iff_true]
            rcases (unitInterval.le_one' (t := x)).lt_or_eq with hx1 | rfl
            · exact Or.inl hx1
            · exact Or.inr ⟨rfl, ht0'⟩
          | upper x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex, hx]
        rw [hEq]; exact isOpen_univ
      · have hy1' : y < 1 := lt_of_le_of_ne unitInterval.le_one' hy1
        have hEq : doubleArrowToLexSquare ⁻¹' Iio (toLex (y, t)) =
            Iio (DoubleArrow.upper y hy1') := by
          ext p
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex, ht0', le_iff_lt_or_eq]
          | upper x hx =>
            simp [doubleArrowToLexSquare, Prod.Lex.toLex_lt_toLex,
              not_lt_of_ge unitInterval.le_one']
        rw [hEq]; exact isOpen_Iio

/-- The lexicographically ordered unit square is not Corson compact: it contains a closed copy of
Alexandroff's double arrow. -/
theorem lexicographicSquare_not_corsonCompact : ¬CorsonCompactSpace LexicographicSquare := fun _ ↦
  doubleArrow_not_corsonCompact <| corsonCompactSpace_of_isEmbedding
    (doubleArrowToLexSquare_continuous.isClosedEmbedding
      doubleArrowToLexSquare_injective).isEmbedding

/-- The cone over the lexicographic square is not Corson compact: it contains a closed copy of
the lexicographic square at height `0`. -/
theorem coneLexicographicSquare_not_corsonCompact :
    ¬CorsonCompactSpace ConeLexicographicSquare := fun _ ↦ by
  let t0 : Iio (1 : unitInterval) := ⟨0, zero_lt_one⟩
  let f : LexicographicSquare → ConeLexicographicSquare := fun x ↦ OnePoint.some (x, t0)
  have hf_cont : Continuous f :=
    OnePoint.continuous_coe.comp (continuous_id.prodMk continuous_const)
  have hf_inj : Injective f := fun _ _ h ↦ (Prod.mk.inj (OnePoint.coe_injective h)).1
  exact lexicographicSquare_not_corsonCompact <|
    corsonCompactSpace_of_isEmbedding (hf_cont.isClosedEmbedding hf_inj).isEmbedding

/-- Embedding of `DoubleArrow` into `LexicographicHilbertCube` sending `(x, 0) ↦ (x, 0, 0, …)`
and `(x, 1) ↦ (x, 1, 1, …)`. -/
private def doubleArrowToLexHilbert (p : DoubleArrow) : LexicographicHilbertCube :=
  toLex fun n : ℕ ↦
    if n = 0 then DoubleArrow.proj p
    else if (ofLex (p : unitInterval ×ₗ Bool)).2 then 1 else 0

private theorem doubleArrowToLexHilbert_injective : Injective doubleArrowToLexHilbert := by
  intro p q hpq
  have h0 : DoubleArrow.proj p = DoubleArrow.proj q := by
    have := congrFun (congrArg ofLex hpq) 0
    simpa [doubleArrowToLexHilbert] using this
  have h1 : (if (ofLex (p : unitInterval ×ₗ Bool)).2 then (1 : unitInterval) else 0) =
      (if (ofLex (q : unitInterval ×ₗ Bool)).2 then 1 else 0) := by
    have := congrFun (congrArg ofLex hpq) 1
    simpa [doubleArrowToLexHilbert] using this
  apply Subtype.ext
  apply ofLex.injective
  refine Prod.ext h0 ?_
  cases hp : (ofLex (p : unitInterval ×ₗ Bool)).2 <;>
    cases hq : (ofLex (q : unitInterval ×ₗ Bool)).2
  · rfl
  · simp [hp, hq] at h1
  · simp [hp, hq] at h1
  · rfl

private theorem doubleArrowToLexHilbert_gt_iff (q : LexicographicHilbertCube) (p : DoubleArrow) :
    q < doubleArrowToLexHilbert p ↔
      ofLex q 0 < DoubleArrow.proj p ∨
        (ofLex q 0 = DoubleArrow.proj p ∧ (ofLex (p : unitInterval ×ₗ Bool)).2 = true ∧
          ∃ k : ℕ, 1 ≤ k ∧ ofLex q k < 1) := by
  classical
  have hlt_iff : ∀ a b : unitInterval,
      @LT.lt unitInterval instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT a b ↔ a < b :=
    fun a b ↦ by
      rw [@lt_iff_le_and_ne unitInterval instDistribLatticeOfLinearOrder.toPartialOrder]
  constructor
  · rintro ⟨n, hn, hlt⟩
    cases n with
    | zero =>
      left
      exact (hlt_iff _ _).1 hlt
    | succ m =>
      have h0 : ofLex q 0 = DoubleArrow.proj p := hn 0 (Nat.zero_lt_succ m)
      have hval : ofLex q (m + 1) <
          (if (ofLex (p : unitInterval ×ₗ Bool)).2 then (1 : unitInterval) else 0) :=
        (hlt_iff _ _).1 hlt
      cases hp : (ofLex (p : unitInterval ×ₗ Bool)).2 with
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false] at hval
        exact False.elim (not_lt_of_ge unitInterval.nonneg' hval)
      | true =>
        simp only [hp, ite_true] at hval
        exact Or.inr ⟨h0, rfl, m + 1, Nat.succ_le_succ (Nat.zero_le m), hval⟩
  · rintro (h0 | ⟨h0, hp, hex⟩)
    · exact ⟨0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi), (hlt_iff _ _).2 h0⟩
    · let k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => exact h0
        | succ m =>
          have hnot : ¬(1 ≤ m + 1 ∧ ofLex q (m + 1) < 1) := Nat.find_min hex hj
          have h1 : ofLex q (m + 1) = 1 :=
            le_antisymm unitInterval.le_one' (not_lt.1 fun h ↦ hnot ⟨by omega, h⟩)
          change ofLex q (m + 1) = _
          simp [doubleArrowToLexHilbert, hp, h1]
      · have hk0 : k ≠ 0 := by omega
        refine (hlt_iff _ _).2 ?_
        change ofLex q k < _
        simpa [doubleArrowToLexHilbert, hk0, hp] using hk.2

private theorem doubleArrowToLexHilbert_lt_iff (q : LexicographicHilbertCube) (p : DoubleArrow) :
    doubleArrowToLexHilbert p < q ↔
      DoubleArrow.proj p < ofLex q 0 ∨
        (DoubleArrow.proj p = ofLex q 0 ∧ (ofLex (p : unitInterval ×ₗ Bool)).2 = false ∧
          ∃ k : ℕ, 1 ≤ k ∧ 0 < ofLex q k) := by
  classical
  have hlt_iff : ∀ a b : unitInterval,
      @LT.lt unitInterval instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT a b ↔ a < b :=
    fun a b ↦ by
      rw [@lt_iff_le_and_ne unitInterval instDistribLatticeOfLinearOrder.toPartialOrder]
  constructor
  · rintro ⟨n, hn, hlt⟩
    cases n with
    | zero =>
      left
      exact (hlt_iff _ _).1 hlt
    | succ m =>
      have h0 : DoubleArrow.proj p = ofLex q 0 := hn 0 (Nat.zero_lt_succ m)
      have hval : (if (ofLex (p : unitInterval ×ₗ Bool)).2 then (1 : unitInterval) else 0) <
          ofLex q (m + 1) :=
        (hlt_iff _ _).1 hlt
      cases hp : (ofLex (p : unitInterval ×ₗ Bool)).2 with
      | true =>
        simp only [hp, ite_true] at hval
        exact False.elim (not_lt_of_ge unitInterval.le_one' hval)
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false] at hval
        exact Or.inr ⟨h0, rfl, m + 1, Nat.succ_le_succ (Nat.zero_le m), hval⟩
  · rintro (h0 | ⟨h0, hp, hex⟩)
    · exact ⟨0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi), (hlt_iff _ _).2 h0⟩
    · let k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => exact h0
        | succ m =>
          have hnot : ¬(1 ≤ m + 1 ∧ 0 < ofLex q (m + 1)) := Nat.find_min hex hj
          have h1 : ofLex q (m + 1) = 0 :=
            le_antisymm (not_lt.1 fun h ↦ hnot ⟨by omega, h⟩) unitInterval.nonneg'
          change _ = ofLex q (m + 1)
          simp [doubleArrowToLexHilbert, hp, h1]
      · have hk0 : k ≠ 0 := by omega
        refine (hlt_iff _ _).2 ?_
        change _ < ofLex q k
        simpa [doubleArrowToLexHilbert, hk0, hp] using hk.2

private theorem doubleArrowToLexHilbert_continuous : Continuous doubleArrowToLexHilbert := by
  rw [(inferInstance : OrderTopology LexicographicHilbertCube).topology_eq_generate_intervals,
    continuous_generateFrom_iff]
  rintro _ ⟨q, rfl | rfl⟩
  · let y : unitInterval := ofLex q 0
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ ofLex q k < 1
    · by_cases hy0 : y = 0
      · have hEq : doubleArrowToLexHilbert ⁻¹' Ioi q = Set.univ := by
          ext p
          simp only [mem_preimage, mem_Ioi, doubleArrowToLexHilbert_gt_iff, mem_univ, iff_true]
          induction p using DoubleArrow.induction with
          | lower x hx => exact Or.inl (by simpa [y, hy0] using hx)
          | upper x hx =>
            rcases (unitInterval.nonneg' (t := x)).lt_or_eq with hx0 | rfl
            · exact Or.inl (by simpa [y, hy0] using hx0)
            · exact Or.inr ⟨by simpa [y] using hy0, rfl, hex⟩
        rw [hEq]; exact isOpen_univ
      · have hy0' : 0 < y := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hy0)
        have hEq : doubleArrowToLexHilbert ⁻¹' Ioi q = Ioi (DoubleArrow.lower y hy0') := by
          ext p
          simp only [mem_preimage, mem_Ioi, doubleArrowToLexHilbert_gt_iff]
          induction p using DoubleArrow.induction with
          | lower x hx => simp [y]
          | upper x hx =>
            simp only [DoubleArrow.proj_upper, DoubleArrow.snd_upper, DoubleArrow.lower_lt_upper,
              y]
            rw [eq_true hex, and_true, and_true, le_iff_lt_or_eq]
        rw [hEq]; exact isOpen_Ioi
    · by_cases hy1 : y = 1
      · have hEq : doubleArrowToLexHilbert ⁻¹' Ioi q = ∅ := by
          ext p
          simp only [mem_preimage, mem_Ioi, doubleArrowToLexHilbert_gt_iff, mem_empty_iff_false,
            iff_false, not_or, not_and]
          exact ⟨not_lt_of_ge (by simpa [y, hy1] using unitInterval.le_one'), fun _ _ ↦ hex⟩
        rw [hEq]; exact isOpen_empty
      · have hy1' : y < 1 := lt_of_le_of_ne unitInterval.le_one' hy1
        have hEq : doubleArrowToLexHilbert ⁻¹' Ioi q = Ioi (DoubleArrow.upper y hy1') := by
          ext p
          simp only [mem_preimage, mem_Ioi, doubleArrowToLexHilbert_gt_iff]
          induction p using DoubleArrow.induction with
          | lower x hx => simp [y, hex]
          | upper x hx => simp [y, hex]
        rw [hEq]; exact isOpen_Ioi
  · let y : unitInterval := ofLex q 0
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ 0 < ofLex q k
    · by_cases hy1 : y = 1
      · have hEq : doubleArrowToLexHilbert ⁻¹' Iio q = Set.univ := by
          ext p
          simp only [mem_preimage, mem_Iio, doubleArrowToLexHilbert_lt_iff, mem_univ, iff_true]
          induction p using DoubleArrow.induction with
          | lower x hx =>
            rcases (unitInterval.le_one' (t := x)).lt_or_eq with hx1 | rfl
            · exact Or.inl (by simpa [y, hy1] using hx1)
            · exact Or.inr ⟨by simpa [y] using hy1.symm, rfl, hex⟩
          | upper x hx => exact Or.inl (by simpa [y, hy1] using hx)
        rw [hEq]; exact isOpen_univ
      · have hy1' : y < 1 := lt_of_le_of_ne unitInterval.le_one' hy1
        have hEq : doubleArrowToLexHilbert ⁻¹' Iio q = Iio (DoubleArrow.upper y hy1') := by
          ext p
          simp only [mem_preimage, mem_Iio, doubleArrowToLexHilbert_lt_iff]
          induction p using DoubleArrow.induction with
          | lower x hx =>
            simp only [DoubleArrow.proj_lower, DoubleArrow.snd_lower, DoubleArrow.lower_lt_upper,
              y]
            rw [eq_true hex, and_true, and_true, le_iff_lt_or_eq]
          | upper x hx => simp [y]
        rw [hEq]; exact isOpen_Iio
    · by_cases hy0 : y = 0
      · have hEq : doubleArrowToLexHilbert ⁻¹' Iio q = ∅ := by
          ext p
          simp only [mem_preimage, mem_Iio, doubleArrowToLexHilbert_lt_iff, mem_empty_iff_false,
            iff_false, not_or, not_and]
          exact ⟨not_lt_of_ge (by simp [y, hy0]), fun _ _ ↦ hex⟩
        rw [hEq]; exact isOpen_empty
      · have hy0' : 0 < y := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hy0)
        have hEq : doubleArrowToLexHilbert ⁻¹' Iio q = Iio (DoubleArrow.lower y hy0') := by
          ext p
          simp only [mem_preimage, mem_Iio, doubleArrowToLexHilbert_lt_iff]
          induction p using DoubleArrow.induction with
          | lower x hx => simp [y, hex]
          | upper x hx => simp [y, hex]
        rw [hEq]; exact isOpen_Iio

/-- The lexicographically ordered Hilbert cube is not Corson compact: it contains a closed copy of
Alexandroff's double arrow. -/
theorem lexicographicHilbertCube_not_corsonCompact :
    ¬CorsonCompactSpace LexicographicHilbertCube := fun _ ↦
  doubleArrow_not_corsonCompact <| corsonCompactSpace_of_isEmbedding
    (doubleArrowToLexHilbert_continuous.isClosedEmbedding
      doubleArrowToLexHilbert_injective).isEmbedding

/-! ### 7. Compact Suslin interval -/

/-- One step of the Corson-compact closure construction: enlarging a countable set `D₀` to a
countable set `D₁` whose image is dense in the projection onto the countable support of `D₀`. -/
private theorem exists_countable_corson_step {X Γ : Type u}
    (e : X → (Γ → ℝ)) (hsupp : ∀ x : X, {γ : Γ | e x γ ≠ 0}.Countable)
    (D₀ : Set X) (hD₀ : D₀.Countable) :
    ∃ D₁ : Set X, D₀ ⊆ D₁ ∧ D₁.Countable ∧
      ∀ (x : X) (F : Finset Γ), (F : Set Γ) ⊆ (⋃ d ∈ D₀, {γ : Γ | e d γ ≠ 0}) →
        ∀ (u : Γ → Set ℝ), (∀ γ ∈ F, IsOpen (u γ) ∧ e x γ ∈ u γ) →
          ∃ d ∈ D₁, ∀ γ ∈ F, e d γ ∈ u γ := by
  classical
  let Γ₀ : Set Γ := ⋃ d ∈ D₀, {γ : Γ | e d γ ≠ 0}
  have hΓ₀c : Γ₀.Countable := hD₀.biUnion fun d _ ↦ hsupp d
  have : Countable Γ₀ := hΓ₀c.to_subtype
  let π : X → (Γ₀ → ℝ) := fun x γ ↦ e x γ.val
  have : SecondCountableTopology (Γ₀ → ℝ) := inferInstance
  have : SeparableSpace (range π) := inferInstance
  obtain ⟨E, hEc, hEd⟩ := exists_countable_dense (range π)
  choose s hs using fun y : range π ↦ y.property
  refine ⟨D₀ ∪ (fun y : range π ↦ s y) '' E, subset_union_left, hD₀.union (hEc.image _), ?_⟩
  intro x F hF u hu
  let U : Set (Γ₀ → ℝ) :=
    ⋂ γ ∈ F.attach, (fun f : Γ₀ → ℝ ↦ f ⟨γ.val, hF γ.property⟩) ⁻¹' u γ.val
  have hUo : IsOpen U := isOpen_biInter_finset fun γ _ ↦
    (hu γ.val γ.property).1.preimage (continuous_apply _)
  have hxU : π x ∈ U := mem_iInter₂.2 fun γ _ ↦ (hu γ.val γ.property).2
  have hsub_open : IsOpen ((Subtype.val : range π → (Γ₀ → ℝ)) ⁻¹' U) :=
    hUo.preimage continuous_subtype_val
  obtain ⟨y, hyU, hyE⟩ :=
    hEd.inter_open_nonempty ((Subtype.val : range π → (Γ₀ → ℝ)) ⁻¹' U) hsub_open
      ⟨⟨π x, ⟨x, rfl⟩⟩, hxU⟩
  refine ⟨s y, Or.inr ⟨y, hyE, rfl⟩, fun γ hγF ↦ ?_⟩
  have hmem : y.val ⟨γ, hF hγF⟩ ∈ u γ :=
    mem_iInter₂.1 hyU ⟨γ, hγF⟩ (Finset.mem_attach F ⟨γ, hγF⟩)
  have hsy : π (s y) ⟨γ, hF hγF⟩ = y.val ⟨γ, hF hγF⟩ := congrFun (hs y) ⟨γ, hF hγF⟩
  simpa only [π, hsy] using hmem

/-- Every connected compact Corson compact linearly ordered space with endpoints is separable:
closing `{⊥, ⊤}` under countable supports and countable dense projections yields a continuous
retraction onto a separable closed subspace `M`, which must be all of `X` by connectedness. -/
theorem corsonCompact_connected_linearlyOrderable_separable {X : Type u} [TopologicalSpace X]
    [LinearOrder X] [OrderTopology X] [BoundedOrder X] [ConnectedSpace X]
    [hC : CorsonCompactSpace X] : SeparableSpace X := by
  classical
  rcases hC.out with ⟨hComp, hT2, Γ, e, he, hsupp⟩
  let Step := {S : Set X // S.Countable}
  let init : Step := ⟨{(⊥ : X), ⊤}, (countable_singleton ⊤).insert ⊥⟩
  let next : Step → Step := fun st ↦
    let h1 := exists_countable_corson_step e hsupp st.val st.property
    ⟨Classical.choose h1, (Classical.choose_spec h1).2.1⟩
  let Dseq : ℕ → Step := Nat.rec init fun _ st ↦ next st
  have hDsub : ∀ n : ℕ, (Dseq n).val ⊆ (Dseq (n + 1)).val := fun n ↦
    (Classical.choose_spec (exists_countable_corson_step e hsupp (Dseq n).val (Dseq n).property)).1
  have hDmono : ∀ {m n : ℕ}, m ≤ n → (Dseq m).val ⊆ (Dseq n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hDsub _)
  let D : Set X := ⋃ n : ℕ, (Dseq n).val
  have hDc : D.Countable := countable_iUnion fun n ↦ (Dseq n).property
  let Γn : ℕ → Set Γ := fun n ↦ ⋃ d ∈ (Dseq n).val, {γ : Γ | e d γ ≠ 0}
  let Γinf : Set Γ := ⋃ n : ℕ, Γn n
  have hΓmono : ∀ {m n : ℕ}, m ≤ n → Γn m ⊆ Γn n := fun hmn ↦
    biUnion_subset_biUnion_left (hDmono hmn)
  let M : Set X := closure D
  have hMc : IsClosed M := isClosed_closure
  have hzero : ∀ x ∈ M, ∀ γ : Γ, γ ∉ Γinf → e x γ = 0 := by
    intro x hxM γ hγ
    have hcl : IsClosed {y : X | e y γ = 0} :=
      isClosed_eq ((continuous_apply γ).comp he.continuous) continuous_const
    have hD_zero : D ⊆ {y : X | e y γ = 0} := fun d hd ↦ by
      rcases mem_iUnion.1 hd with ⟨n, hdn⟩
      by_contra hne
      exact hγ (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨d, hdn, hne⟩⟩)
    exact closure_minimal hD_zero hcl hxM
  let π : X → (Γinf → ℝ) := fun x γ ↦ e x γ.val
  have hπ_cont : Continuous π := continuous_pi fun γ ↦ (continuous_apply γ.val).comp he.continuous
  let πM : M → (Γinf → ℝ) := fun y ↦ π y.val
  have hπM_cont : Continuous πM := hπ_cont.comp continuous_subtype_val
  have hπM_inj : Injective πM := by
    intro y₁ y₂ hEq
    apply Subtype.ext
    apply he.injective
    funext γ
    by_cases hγ : γ ∈ Γinf
    · exact congrFun hEq ⟨γ, hγ⟩
    · rw [hzero y₁.val y₁.property γ hγ, hzero y₂.val y₂.property γ hγ]
  have : CompactSpace M := isCompact_iff_compactSpace.1 hMc.isCompact
  have hπM_emb : IsClosedEmbedding πM := hπM_cont.isClosedEmbedding hπM_inj
  have hπ_surj : ∀ x : X, ∃ y : M, πM y = π x := by
    intro x
    have hcl_im : IsClosed (range πM) := hπM_emb.isClosed_range
    have hmem_cl : π x ∈ closure (π '' D) := by
      rw [mem_closure_iff]
      intro W hWo hxW
      obtain ⟨F, u, hux, hFW⟩ := isOpen_pi_iff.1 hWo (π x) hxW
      have hidx : ∀ γ : Γinf, ∃ n : ℕ, γ.val ∈ Γn n := fun γ ↦ mem_iUnion.1 γ.property
      choose idx hidx using hidx
      let N : ℕ := F.sup idx
      let F' : Finset Γ := F.image Subtype.val
      have hF'sub : (F' : Set Γ) ⊆ Γn N := by
        intro γ hγ
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hγ) with ⟨g, hgF, rfl⟩
        exact hΓmono (Finset.le_sup (f := idx) hgF) (hidx g)
      let u' : Γ → Set ℝ := fun γ ↦
        if h : ∃ g ∈ F, g.val = γ then u (Classical.choose h) else Set.univ
      have hu' : ∀ γ ∈ F', IsOpen (u' γ) ∧ e x γ ∈ u' γ := by
        intro γ hγ
        rcases Finset.mem_image.1 hγ with ⟨g, hgF, rfl⟩
        have hex : ∃ g' ∈ F, g'.val = g.val := ⟨g, hgF, rfl⟩
        have hch_eq : Classical.choose hex = g := Subtype.ext (Classical.choose_spec hex).2
        have hu'eq : u' g.val = u g := by
          dsimp only [u']
          rw [dite_eq_left_of_eq_true (eq_true hex), hch_eq]
        rw [hu'eq]
        exact hux g hgF
      have hstep := (Classical.choose_spec
        (exists_countable_corson_step e hsupp (Dseq N).val (Dseq N).property)).2.2
      obtain ⟨d, hdN1, hdF'⟩ := hstep x F' hF'sub u' hu'
      refine ⟨π d, hFW fun g hgF ↦ ?_, ⟨d, mem_iUnion.2 ⟨N + 1, hdN1⟩, rfl⟩⟩
      have hgF' : g.val ∈ F' := Finset.mem_image.2 ⟨g, hgF, rfl⟩
      have h1 := hdF' g.val hgF'
      have hex : ∃ g' ∈ F, g'.val = g.val := ⟨g, hgF, rfl⟩
      have hch_eq : Classical.choose hex = g := Subtype.ext (Classical.choose_spec hex).2
      have hu'eq : u' g.val = u g := by
        dsimp only [u']
        rw [dite_eq_left_of_eq_true (eq_true hex), hch_eq]
      rwa [hu'eq] at h1
    have hsub_ran : π '' D ⊆ range πM := by
      rintro _ ⟨d, hd, rfl⟩
      exact ⟨⟨d, subset_closure hd⟩, rfl⟩
    exact closure_minimal hsub_ran hcl_im hmem_cl
  choose r hr using hπ_surj
  have hr_cont : Continuous r := by
    rw [hπM_emb.isInducing.continuous_iff]
    have hcomp : πM ∘ r = π := funext hr
    rw [hcomp]
    exact hπ_cont
  have hr_surj : Surjective r := fun y ↦ ⟨y.val, hπM_inj (hr y.val)⟩
  have hM_conn : IsPreconnected (Set.univ : Set M) := by
    rw [← hr_surj.range_eq, ← image_univ]
    exact isPreconnected_univ.image r hr_cont.continuousOn
  have hbotM : (⊥ : X) ∈ M := subset_closure (mem_iUnion.2 ⟨0, mem_insert ⊥ _⟩)
  have htopM : (⊤ : X) ∈ M := subset_closure (mem_iUnion.2 ⟨0, mem_insert_of_mem _ rfl⟩)
  have hM_univ : M = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    by_contra hxM
    have hbot_lt : (⊥ : X) < x := lt_of_le_of_ne bot_le (fun h ↦ hxM (h ▸ hbotM))
    have htop_gt : x < (⊤ : X) := lt_of_le_of_ne le_top (fun h ↦ hxM (h.symm ▸ htopM))
    let U : Set M := {y : M | y.val < x}
    let V : Set M := {y : M | x < y.val}
    have hUo : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
    have hVo : IsOpen V := isOpen_Ioi.preimage continuous_subtype_val
    have hcov : (Set.univ : Set M) ⊆ U ∪ V := fun y _ ↦
      lt_or_gt_of_ne fun h ↦ hxM (h ▸ y.property)
    obtain ⟨y, _, hyU, hyV⟩ :=
      hM_conn U V hUo hVo hcov ⟨⟨⊥, hbotM⟩, trivial, hbot_lt⟩ ⟨⟨⊤, htopM⟩, trivial, htop_gt⟩
    exact lt_asymm hyU hyV
  exact ⟨⟨D, hDc, dense_iff_closure_eq.2 hM_univ⟩⟩

/-- Every connected Corson compact linearly orderable space is separable (hence metrizable). -/
theorem corsonCompact_preconnected_linearlyOrderable_separable {X : Type u} [TopologicalSpace X]
    [hC : CorsonCompactSpace X] [PreconnectedSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    SeparableSpace X := by
  by_cases hne : Nonempty X
  · rcases hlo with ⟨o, ho⟩
    let : LinearOrder X := o
    let : OrderTopology X := ho
    have : ConnectedSpace X := ⟨hne⟩
    have : CompactSpace X := hC.out.1
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isLeast (Set.univ_nonempty (α := X))
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isGreatest (Set.univ_nonempty (α := X))
    let : BoundedOrder X :=
      { bot := b
        bot_le := fun x ↦ hb (mem_univ x)
        top := t
        le_top := fun x ↦ ht (mem_univ x) }
    exact corsonCompact_connected_linearlyOrderable_separable
  · rw [not_nonempty_iff] at hne
    infer_instance

/-- The compact Suslin interval is linearly orderable (it carries the order topology of its
inherited linear order). -/
theorem compactSuslinInterval_linearlyOrderable (h : SuslinLine.ExistsBinarySouslinTree) :
    ∃ o : LinearOrder (SuslinProductCone.Interval h),
      @OrderTopology (SuslinProductCone.Interval h) _ o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- The compact Suslin interval has cardinality at most `𝔠` (as a subset of the constructed Suslin
line of cardinality `𝔠`). -/
theorem compactSuslinInterval_cardinalityAtMostContinuum (h : SuslinLine.ExistsBinarySouslinTree) :
    #(SuslinProductCone.Interval h) ≤ 𝔠 :=
  (Cardinal.mk_subtype_le _).trans (SuslinLine.cardinality_continuum h).le

/-- The compact Suslin interval has weight at most `𝔠` (being compact Hausdorff of cardinality at
most `𝔠`). -/
theorem compactSuslinInterval_weightAtMostContinuum (h : SuslinLine.ExistsBinarySouslinTree) :
    WeightAtMostContinuum (SuslinProductCone.Interval h) :=
  compact_t2_cardinalityAtMostContinuum_weight (compactSuslinInterval_cardinalityAtMostContinuum h)

/-- The compact Suslin interval is not Corson compact: every connected compact Corson compact
linearly ordered space is separable, whereas the compact Suslin interval is non-separable. -/
theorem compactSuslinInterval_not_corsonCompact (h : SuslinLine.ExistsBinarySouslinTree) :
    ¬CorsonCompactSpace (SuslinProductCone.Interval h) := fun _ ↦
  SuslinProductCone.interval_not_separable h corsonCompact_connected_linearlyOrderable_separable

end TopologyByExample.CompactHausdorff
