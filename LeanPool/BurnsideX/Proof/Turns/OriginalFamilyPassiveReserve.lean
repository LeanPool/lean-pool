/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OriginalFaceLeftPort
public import LeanPool.BurnsideX.Proof.Turns.OriginalTwoEndedPortBudget
public import LeanPool.BurnsideX.Proof.Turns.PassiveReserveArithmetic
public import LeanPool.BurnsideX.Proof.Turns.FamilyRectangle

/-! # Bounds for passive occurrences in a family of turns -/

@[expose] public section
namespace BurnsideX.Proof
open ART

/-- Only the original-occurrence facts used by the passive reserve. The
upper field needed here is the ordinary Type-2 input, not the passive
degree-zero upper bound this argument proves. -/
structure BarePassiveSquareStage {m n r N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]
    (S : Finset (Fin N)) (lengths : Fin N → ℕ) (cores : Fin N → List (Fin m × Bool))
    (word : FreeGroup (Fin m))
    (occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Fin N → FreeGroup (Fin m)) (lCaps rCaps : Fin N → List (Fin m × Bool)) : Prop where
  canonical : word ∈ canonicalWords n (r - 1)
  symmetric : ∀ i j, E i j → E j i
  irrefl : ∀ j, ¬E j j
  degree_bound : ∀ j ∈ S, (S.filter (E j)).card ≤ 2
  maximal : ∀ j ∈ S, IsMaximalRankOccurrence n r word (occ j).1 (occ j).2.1 (occ j).2.2
  relator : ∀ j ∈ S, roots j ^ n ∈ relators n r
  fractional : ∀ j ∈ S, ∃ K : ℕ, (occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten
  period_length : ∀ j ∈ S, (roots j).toWord.length = lengths j
  ordered : ∀ i ∈ S, ∀ j ∈ S, i < j → (occ i).1.length < (occ j).1.length
  core_decomposition : ∀ j ∈ S, (occ j).2.1 = lCaps j ++ cores j ++ rCaps j
  sixteen_periods : ∀ {j}, j ∈ S → 16 * (roots j).toWord.length ≤ (occ j).2.1.length
  upper_le_n_sub_fortysix : ∀ {j}, j ∈ S → (occ j).2.1.length ≤ (n - 46) * (roots j).toWord.length
  fortyseven_periods_of_adj : ∀ {i j}, i ∈ S → j ∈ S → E i j →
    47 * (roots j).toWord.length ≤ (occ j).2.1.length

theorem bare_passive_square_stage_of_family {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} [DecidableRel E] {S : Finset (Fin N)}
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup
        (Fin m)}
    {word : FreeGroup (Fin m)}
    {occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Fin N → FreeGroup (Fin m)} {lCaps rCaps : Fin N → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots word occ roots lCaps rCaps) :
    BarePassiveSquareStage (m := m) (n := n) (r := r) E S lengths cores word occ roots lCaps
        rCaps :=
  ⟨h.canonical, h.symmetric, h.irrefl, h.degree_bound, h.maximal, h.relator, h.fractional,
    h.period_length, h.ordered, h.core_decomposition, h.sixteen_periods, h.upper_le_n_sub_fortysix,
    h.fortyseven_periods_of_adj⟩

section
variable {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
  {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {occ : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {roots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {lCaps rCaps : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  (hstage : ∀ U, BarePassiveSquareStage (m := m) (n := n) (r := r) E (Finset.univ \ U) lengths cores
     (words U) (occ U) (roots U) (lCaps U) (rCaps U))
  (hface : ∀ U, ∀ i ∈ Finset.univ \ U,
    words (insert i U) = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ U i).1 * (roots U i ^ n)⁻¹ *
        FreeGroup.mk (occ U i).2.1 * FreeGroup.mk (occ U i).2.2) ∧
    ∀ j ∈ (Finset.univ \ U).erase i,
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) (words (insert i U))
        (occ U j) (roots U j) (cores j) (lCaps U j) (rCaps U j)
        (occ (insert i U) j) (roots (insert i U) j)
        (lCaps (insert i U) j) (rCaps (insert i U) j))

include hm hn hbound hr hprev hstage hface in
private theorem bare_face_growth_port (U : Finset (Fin N)) (i j : Fin N)
    (hi : i ∉ U) (hj : j ∉ U) (hne : i ≠ j) (hAdj : E i j)
    (hGrow : (occ U j).2.1.length + 30 * lengths j < (occ (insert i U) j).2.1.length) :
    ∃ o : List (Fin m × Bool),
      (if i < j then o <+: (occ (insert i U) j).2.1 else o <:+ (occ (insert i U) j).2.1) ∧
      o.HasPeriod (lengths i) ∧ 15 * lengths j < o.length ∧
      lengths i < 15 * lengths j ∧ o.length < lengths j + lengths i ∧
      (occ (insert i U) j).2.1.length < (occ U j).2.1.length + (15 * lengths j + o.length) := by
  let V := insert i U
  have hiU : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
  have hjU : j ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
  have hjV' : j ∉ V := fun h => (Finset.mem_insert.mp h).elim (fun e => hne e.symm) hj
  have hjV : j ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hjV'⟩
  have hOld := hstage U
  have hNew := hstage V
  have hFace := hface U i hiU
  have hf := hFace.2 j (Finset.mem_erase.mpr ⟨hne.symm,hjU⟩)
  obtain ⟨K,hK⟩ := hOld.fractional i hiU
  obtain ⟨J,hJ⟩ := hOld.fractional j hjU
  obtain ⟨H,hH⟩ := hNew.fractional j hjV
  have hpl := hOld.period_length i hiU
  have hpj := hOld.period_length j hjU
  have hpn := hNew.period_length j hjV
  have hg : (occ U j).2.1.length + 30 * (roots V j).toWord.length < (occ V j).2.1.length :=
    hpn.symm ▸ hGrow
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := bare_left_growth_has_positioned_port hm hn hbound hr hprev
      (words U) (words V) (roots U i) (roots U j) (roots V j)
      (occ U i).1 (occ U i).2.1 (occ U i).2.2 (occ U j).1 (occ U j).2.1 (occ U j).2.2
      (occ V j).1 (occ V j).2.1 (occ V j).2.2 K J H
      hOld.canonical (hOld.relator i hiU) (hOld.relator j hjU) (hNew.relator j hjV)
      (hOld.maximal i hiU) (hOld.maximal j hjU) (hNew.maximal j hjV) hK hJ hH
      (hOld.sixteen_periods hiU) (hOld.upper_le_n_sub_fortysix hiU)
      (hOld.fortyseven_periods_of_adj hiU hjU hAdj) (hOld.ordered i hiU j hjU hlt)
      (hf.after_context hlt).1 (hpj.trans hpn.symm) hFace.1 hg
    simpa only [V, ite_eq_left hlt, hpl, hpn] using h
  · have h := bare_right_growth_has_positioned_port hm hn hbound hr hprev
      (words U) (words V) (roots U i) (roots U j) (roots V j)
      (occ U i).1 (occ U i).2.1 (occ U i).2.2 (occ U j).1 (occ U j).2.1 (occ U j).2.2
      (occ V j).1 (occ V j).2.1 (occ V j).2.2 K J H
      hOld.canonical (hOld.relator i hiU) (hOld.relator j hjU) (hNew.relator j hjV)
      (hOld.maximal i hiU) (hOld.maximal j hjU) (hNew.maximal j hjV) hK hJ hH
      (hOld.sixteen_periods hiU) (hOld.upper_le_n_sub_fortysix hiU)
      (hOld.fortyseven_periods_of_adj hiU hjU hAdj) (hOld.ordered j hjU i hiU hgt)
      (hf.before_context hgt).1 (hpj.trans hpn.symm) hFace.1 hg
    simpa only [V, ite_eq_right (not_lt_of_ge hgt.le), hpl, hpn] using h

include hm hn hbound hr hprev hstage hface in
/-- Actual original-only square. No signed side, passive observer profile,
or canonical winner table is an input. -/
theorem bare_two_neighbour_square_restores_passive_upper
    (U : Finset (Fin N)) (i j k : Fin N) (hij : i < j) (hjk : j < k)
    (hi : i ∉ U) (hj : j ∉ U) (hk : k ∉ U)
    (hLeftAdj : E i j) (hRightAdj : E k j)
    (hCap : (occ U j).2.1.length ≤ (n - 122) * lengths j) :
    (occ (insert i (insert k U)) j).2.1.length < (n - 61) * lengths j := by
  let UL := insert i U
  let UR := insert k U
  let W := insert i UR
  have hSwap : insert k UL = W := Finset.insert_comm k i U
  have act (x : Fin N) (V : Finset (Fin N)) (h : x ∉ V) :
      x ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  have stay (x y : Fin N) (V : Finset (Fin N)) (hnxy : x ≠ y) (h : x ∉ V) :
      x ∉ insert y V := fun hz => (Finset.mem_insert.mp hz).elim hnxy h
  have hij' := ne_of_lt hij
  have hjk' := ne_of_lt hjk
  have hik' := ne_of_lt (hij.trans hjk)
  have hiUR := stay i k U hik' hi
  have hkUL := stay k i U hik'.symm hk
  have hjUL := stay j i U hij'.symm hj
  have hjUR := stay j k U hjk' hj
  have hjW := stay j i UR hij'.symm hjUR
  have htfL := (hface U i (act i U hi)).2 j (Finset.mem_erase.mpr ⟨hij'.symm,act j U hj⟩)
  have htfR := (hface U k (act k U hk)).2 j (Finset.mem_erase.mpr ⟨hjk',act j U hj⟩)
  have htfWL := (hface UR i (act i UR hiUR)).2 j (Finset.mem_erase.mpr ⟨hij'.symm,act j UR hjUR⟩)
  have htfWR := (hface UL k (act k UL hkUL)).2 j (Finset.mem_erase.mpr ⟨hjk',act j UL hjUL⟩)
  rw [hSwap] at htfWR
  let corner : Bool → Bool → Finset (Fin N)
    | false, false => U
    | true, false => UL
    | false, true => UR
    | true, true => W
  have hRect := (rank_turn_family_length_rectangle m n r E i j k hij hjk (lengths j) (cores j)
    (fun b c => words (corner b c)) (fun b c => occ (corner b c) j)
    (fun b c => roots (corner b c) j) (fun b c => lCaps (corner b c) j) (fun b c => rCaps
        (corner b c) j)
    ((hstage U).core_decomposition j (act j U hj))
    htfL htfR htfWR htfWL).1
  have hsW := hstage W
  have hjA := act j W hjW
  obtain ⟨K,hK⟩ := hsW.fractional j hjA
  have hperiod := hsW.period_length j hjA
  have ⟨hPrim,hCyc⟩ := root_properties_of_pow_mem_relators n r
    ((Nat.succ_pos 490).trans_le hbound) hr (roots W j) (hsW.relator j hjA)
  have hd : 0 < lengths j := hperiod ▸
    List.length_pos_iff.mpr (fun he => hPrim.ne_one (FreeGroup.toWord_eq_nil_iff.mp he))
  apply wide_passive_degree_zero_strict_upper ((Nat.le_add_right 122 369).trans hbound) hd hCap
    (show (occ W j).2.1.length + (occ U j).2.1.length =
      (occ UL j).2.1.length + (occ UR j).2.1.length from
        (Nat.add_comm _ _).trans hRect)
    htfWR.length_upper_change htfWL.length_upper_change
  intro hGrowR hGrowL
  obtain ⟨oL,hOL,hPL,hLL,hSL,hFL,hBL⟩ :=
    bare_face_growth_port hm hn hbound hr hprev hstage hface UR i j hiUR hjUR hij' hLeftAdj hGrowL
  obtain ⟨oR,hOR,hPR,hLR,hSR,hFR,hBR⟩ :=
    bare_face_growth_port hm hn hbound hr hprev hstage hface UL k j hkUL hjUL hjk'.symm hRightAdj
      (by rw [hSwap]; exact hGrowR)
  rw [ite_eq_left hij] at hOL
  rw [ite_eq_right (not_lt_of_ge hjk.le), hSwap] at hOR
  rw [hSwap] at hBR
  obtain ⟨tL,tR,hTL,hTR,hSum⟩ := bare_two_growth_port_budget (roots W j) hPrim hCyc
    (occ W j).2.1 oL oR K hK hperiod hOL hOR hPL hPR hLL hLR hSL hSR hFL hFR hBL hBR
  exact ⟨tR,tL,hTR,hTL,(Nat.add_comm _ _).trans_le hSum⟩

include hface in
omit [DecidableRel E] in
private theorem bare_body_eq_of_turned_nonneighbours (j : Fin N) (U : Finset (Fin N))
    (hj : j ∉ U) (hU : ∀ i ∈ U, ¬E i j) :
    (occ U j).2.1 = (occ ∅ j).2.1 := by
  induction U using Finset.induction_on with
  | empty => rfl
  | @insert i T hi ih =>
    have hjT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
    have hne : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i T)
    have hiT : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    have hjT' : j ∈ (Finset.univ \ T).erase i :=
      Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hjT⟩⟩
    exact (((hface T i hiT).2 j hjT').noninteracting (hU i (Finset.mem_insert_self _ _))).1.trans
      (ih hjT (fun k hk => hU k (Finset.mem_insert_of_mem hk)))

include hm hn hbound hr hprev hstage hface in
/-- A surviving occurrence never needs the weaker passive degree-zero
cap. Delete all nonadjacent turned labels when evaluating its body,
and use the original-only two-neighbour square for the last case. -/
theorem bare_wide_passive_upper_at_any_corner
    (hGraph : ∀ i j : Fin N, E i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (j : Fin N) (T : Finset (Fin N)) (hj : j ∉ T)
    (hCap : (occ ∅ j).2.1.length ≤ (n - 122) * lengths j) :
    (occ T j).2.1.length ≤ (n - 61) * lengths j := by
  let D := T.filter (fun i => E i j)
  let U := T.filter (fun i => ¬E i j)
  have hjU : j ∉ U := fun hx => hj (Finset.mem_filter.mp hx).1
  have hNon (i : Fin N) (hi : i ∈ U) : ¬E i j := (Finset.mem_filter.mp hi).2
  have hAll : D ∪ U = T := by
    ext i
    constructor
    · intro h
      exact (Finset.mem_union.mp h).elim (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp h).1)
    · intro h
      by_cases hE : E i j
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,hE⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h,hE⟩))
  have hCapU : (occ U j).2.1.length ≤ (n - 122) * lengths j := by
    rw [bare_body_eq_of_turned_nonneighbours hface j U hjU hNon]
    exact hCap
  have h0 : j ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.notMem_empty _⟩
  have hSub : D ⊆ (Finset.univ \ (∅ : Finset (Fin N))).filter (E j) := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.notMem_empty _⟩,
      (hstage ∅).symmetric i j he⟩
  have hCard : D.card ≤ 2 := (Finset.card_le_card hSub).trans ((hstage ∅).degree_bound j h0)
  by_cases hD0 : D.card = 0
  · rw [Finset.card_eq_zero.mp hD0, Finset.empty_union] at hAll
    rw [← hAll]
    exact hCapU.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_add_right 61 61) n))
  by_cases hD1 : D.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hD1
    have hEi := (Finset.mem_filter.mp (show i ∈ D from hi ▸ Finset.mem_singleton_self i)).2
    have hiU : i ∉ U := fun h => hNon i h hEi
    have hji : j ≠ i := fun h => (hstage ∅).irrefl j (h ▸ hEi)
    have hiA : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiU⟩
    have hjA : j ∈ (Finset.univ \ U).erase i :=
      Finset.mem_erase.mpr ⟨hji,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hjU⟩⟩
    have hT : insert i U = T := by simpa only [hi,Finset.singleton_union] using hAll
    rw [← hT]
    have hSum : n - 122 + 31 = n - 91 := by
      symm
      apply (Nat.sub_eq_iff_eq_add ((Nat.le_add_right 91 400).trans hbound)).2
      rw [Nat.add_assoc, show 31 + 91 = 122 from rfl,
        Nat.sub_add_cancel ((Nat.le_add_right 122 369).trans hbound)]
    exact ((hface U i hiA).2 j hjA).length_upper_change.le.trans (calc
      _ ≤ (n - 122) * lengths j + 31 * lengths j := Nat.add_le_add_right hCapU _
      _ = (n - 91) * lengths j := by rw [← Nat.add_mul, hSum]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_add_right 61 30) n))
  have hD2 : D.card = 2 := le_antisymm hCard (Nat.succ_le_of_lt
    (lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hD0)) (Ne.symm hD1)))
  obtain ⟨x,y,hxy,hD⟩ := Finset.card_eq_two.mp hD2
  have solve (i k : Fin N) (hik : i < k) (hs : D = {i,k}) :
      (occ T j).2.1.length ≤ (n - 61) * lengths j := by
    have hi := (Finset.mem_filter.mp (show i ∈ D from hs ▸ Finset.mem_insert_self i {k})).2
    have hk := (Finset.mem_filter.mp (show k ∈ D from hs ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).2
    have h1 := (hGraph i j).mp hi
    have h2 := (hGraph k j).mp hk
    have hiV : i.val < k.val := hik
    have hOrder : i < j ∧ j < k := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ((Nat.ne_of_lt (Nat.succ_lt_succ hiV)) (h1.trans h2.symm)).elim
      · exact ⟨Nat.lt_of_succ_le h1.le, Nat.lt_of_succ_le h2.le⟩
      · have hc := Nat.lt_of_succ_le h1.le
        have hd := Nat.lt_of_succ_le h2.le
        exact (Nat.lt_asymm hiV (hd.trans hc)).elim
      · exact ((Nat.ne_of_lt hiV) (h1.symm.trans h2)).elim
    have hW : insert i (insert k U) = T := by
      simpa only [hs,Finset.insert_union,Finset.singleton_union] using hAll
    rw [← hW]
    exact (bare_two_neighbour_square_restores_passive_upper hm hn hbound hr hprev hstage hface
      U i j k hOrder.1 hOrder.2 (fun h => hNon i h hi) hjU (fun h => hNon k h hk) hi hk hCapU).le
  rcases lt_or_gt_of_ne hxy with hx | hy
  · exact solve x y hx hD
  · exact solve y x hy (hD.trans (Finset.pair_comm x y))

end
end BurnsideX.Proof
