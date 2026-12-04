/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PILatyshev
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting irreducible permutations

A permutation `σ ∈ S_m` whose word `List.ofFn σ` is not `d`-reducible (in the sense of
`DartLean.P51.Latyshev.Reducible`) has no strictly decreasing subsequence of length `d`: such a
subsequence is a sublist, and a sublist with strictly decreasing entries splits the word into `d`
blocks with strictly decreasing heads (`exists_blocks_of_sublist`).

Colour each position `t` by `col σ t`, the length of the longest strictly decreasing subsequence
ending at `t`; for an irreducible `σ` all colours are `< d`.  Positions of equal colour carry
increasing values, so `σ` is determined by the colouring of positions together with the colouring
of values `v ↦ col σ (σ⁻¹ v)` (`encode_injective`).  Hence there are at most `d^m · d^m`
irreducible permutations of `Fin m` — the exponential bound that drives Regev's theorem
(Giambruno–Zaicev, *Polynomial Identities and Asymptotic Methods*, §4.2).
-/

@[expose] public section



namespace DartLean

namespace P51

namespace Latyshev

open scoped List

section Blocks

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
/-- A sublist `s` of `w` cuts `w` into a prefix and blocks headed by the entries of `s`. -/
theorem exists_blocks_of_sublist : ∀ {s w : List α}, s <+ w →
    ∃ (u : List α) (bs : List (α × List α)), bs.map Prod.fst = s ∧
      w = u ++ bs.flatMap fun p => p.1 :: p.2
  | _, _, .slnil => ⟨[], [], rfl, rfl⟩
  | _, _, .cons a h => by
    obtain ⟨u, bs, h1, h2⟩ := exists_blocks_of_sublist h
    exact ⟨a :: u, bs, h1, by rw [h2]; rfl⟩
  | _, _, .cons_cons a h => by
    obtain ⟨u, bs, h1, h2⟩ := exists_blocks_of_sublist h
    exact ⟨[], (a, u) :: bs, by simp [h1], by rw [h2]; simp⟩

/-- A strictly decreasing sublist of length `d` makes a word `d`-reducible. -/
theorem reducible_of_sublist {s w : List α} (hs : s <+ w)
    (hdec : s.Pairwise (· > ·)) : Reducible s.length w := by
  obtain ⟨u, bs, h1, h2⟩ := exists_blocks_of_sublist hs
  have hbl : bs.length = s.length := by rw [← h1, List.length_map]
  have hget : ∀ (i : ℕ) (hi : i < s.length), (bs[i]'(by rw [hbl]; exact hi)).1 = s[i] := by
    intro i hi
    simp [← h1]
  refine ⟨u, fun i => (bs[i.val]'(by rw [hbl]; exact i.isLt)).1,
    fun i => (bs[i.val]'(by rw [hbl]; exact i.isLt)).2, ?_, ?_⟩
  · intro i j hij
    simp only [hget i.val i.isLt, hget j.val j.isLt]
    exact List.pairwise_iff_getElem.mp hdec i j i.isLt j.isLt hij
  · rw [h2, ← flatMap_ofFn_pair]
    congr 2
    apply List.ext_getElem (by simp [hbl])
    intro i h h'
    simp

end Blocks

section Colouring

variable {m : ℕ}

/-- `L` is a strictly decreasing subsequence of `τ` *ending at position `t`*, recorded backwards:
positions strictly decreasing, values strictly increasing, head `t`. -/
def IsChain (τ : Fin m → Fin m) (t : Fin m) (L : List (Fin m)) : Prop :=
  L.head? = some t ∧ L.Pairwise (· > ·) ∧ (L.map τ).Pairwise (· < ·)

open Classical in
/-- The colour of position `t`: the length of the longest strictly decreasing subsequence of `τ`
ending at `t`. -/
noncomputable def col (τ : Fin m → Fin m) (t : Fin m) : ℕ :=
  Nat.findGreatest (fun k => ∃ L, IsChain τ t L ∧ L.length = k) m

theorem IsChain.length_le {τ : Fin m → Fin m} {t : Fin m} {L : List (Fin m)}
    (h : IsChain τ t L) : L.length ≤ m := by
  have hnd : L.Nodup := h.2.1.imp fun h => h.ne'
  simpa using hnd.length_le_card

theorem isChain_single (τ : Fin m → Fin m) (t : Fin m) : IsChain τ t [t] := by
  simp [IsChain]

theorem exists_chain_col (τ : Fin m → Fin m) (t : Fin m) :
    ∃ L, IsChain τ t L ∧ L.length = col τ t := by
  classical
  unfold col
  exact Nat.findGreatest_spec (P := fun k => ∃ L, IsChain τ t L ∧ L.length = k) (m := 1)
    (Nat.one_le_iff_ne_zero.mpr (Fin.pos t).ne') ⟨[t], isChain_single τ t, rfl⟩

theorem le_col {τ : Fin m → Fin m} {t : Fin m} {L : List (Fin m)} (h : IsChain τ t L) :
    L.length ≤ col τ t := by
  classical
  unfold col
  exact Nat.le_findGreatest h.length_le ⟨L, h, rfl⟩

theorem IsChain.le_of_mem {τ : Fin m → Fin m} {t : Fin m} {L : List (Fin m)}
    (h : IsChain τ t L) : ∀ x ∈ L, x ≤ t ∧ τ t ≤ τ x := by
  obtain ⟨hh, hp, hv⟩ := h
  match L, hh with
  | a :: L', hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl, le_rfl⟩
    · rw [List.pairwise_cons] at hp
      rw [List.map_cons, List.pairwise_cons] at hv
      exact ⟨(hp.1 x hx).le, (hv.1 (τ x) (List.mem_map_of_mem hx)).le⟩

/-- Extending a chain ending at `s` by a later position with a smaller value raises the colour. -/
theorem col_lt_col {τ : Fin m → Fin m} {s t : Fin m} (hst : s < t) (hv : τ t < τ s) :
    col τ s < col τ t := by
  obtain ⟨L, hL, hlen⟩ := exists_chain_col τ s
  have hc : IsChain τ t (t :: L) := by
    refine ⟨rfl, List.pairwise_cons.mpr ⟨fun x hx => lt_of_le_of_lt (hL.le_of_mem x hx).1 hst,
      hL.2.1⟩, ?_⟩
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy => ?_, hL.2.2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact lt_of_lt_of_le hv (hL.le_of_mem x hx).2
  have := le_col hc
  simp only [List.length_cons, hlen] at this
  omega

/-- For a permutation, positions of the same colour carry increasing values. -/
theorem lt_of_col_eq (τ : Equiv.Perm (Fin m)) {s t : Fin m} (hst : s < t)
    (hc : col τ s = col τ t) : τ s < τ t := by
  rcases lt_or_gt_of_ne (τ.injective.ne hst.ne) with h | h
  · exact h
  · exact absurd hc (col_lt_col hst h).ne

/-- For an irreducible permutation, all colours are `< d`. -/
theorem col_lt_of_not_reducible {d : ℕ} (τ : Equiv.Perm (Fin m))
    (hg : ¬ Reducible d (List.ofFn τ)) (t : Fin m) : col τ t < d := by
  by_contra hle'
  have hle := not_lt.mp hle'
  obtain ⟨L, hL, hlen⟩ := exists_chain_col τ t
  set L' := L.take d with hL'
  have hp : L'.Pairwise (· > ·) := hL.2.1.sublist (List.take_sublist _ _)
  have hv : (L'.map τ).Pairwise (· < ·) :=
    hL.2.2.sublist ((List.take_sublist _ _).map τ)
  have hlen' : L'.length = d := by rw [hL', List.length_take]; omega
  have hr : L'.reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr hp
  have hsub : L'.reverse <+ List.finRange m := by
    refine List.sublist_of_subperm_of_sortedLE ?_ ?_ ?_
    · exact (hr.imp fun h => h.ne).nodup.subperm fun x _ => List.mem_finRange x
    · exact List.sortedLE_iff_pairwise.mpr (hr.imp le_of_lt)
    · exact List.sortedLE_iff_pairwise.mpr ((List.pairwise_lt_finRange m).imp le_of_lt)
  have hs : L'.reverse.map τ <+ List.ofFn τ := by
    rw [List.ofFn_eq_map]
    exact hsub.map τ
  have hdec : (L'.reverse.map τ).Pairwise (· > ·) := by
    rw [List.map_reverse]
    exact List.pairwise_reverse.mpr hv
  have := reducible_of_sublist hs hdec
  rw [List.length_map, List.length_reverse, hlen'] at this
  exact hg this

theorem encode_aux (σ σ' : Equiv.Perm (Fin m)) (hpos : ∀ t, col σ t = col σ' t)
    (hval : ∀ v, col σ (σ.symm v) = col σ' (σ'.symm v)) (t : Fin m)
    (hbelow : ∀ s < t, σ s = σ' s) (hlt : σ t < σ' t) : False := by
  set s := σ'.symm (σ t) with hs
  have hs' : σ' s = σ t := by rw [hs, Equiv.apply_symm_apply]
  have hcol : col σ' t = col σ' s := by
    rw [← hpos t, hs, ← hval (σ t), Equiv.symm_apply_apply]
  rcases lt_trichotomy s t with h | h | h
  · have := hbelow s h
    rw [hs'] at this
    exact h.ne (σ.injective this)
  · rw [h] at hs'
    exact hlt.ne hs'.symm
  · have := lt_of_col_eq σ' h hcol
    rw [hs'] at this
    exact lt_asymm hlt this

/-- A permutation is determined by the colouring of its positions and of its values. -/
theorem encode_injective (σ σ' : Equiv.Perm (Fin m)) (hpos : ∀ t, col σ t = col σ' t)
    (hval : ∀ v, col σ (σ.symm v) = col σ' (σ'.symm v)) : σ = σ' := by
  classical
  by_contra hne
  have hS : (Finset.univ.filter fun t => σ t ≠ σ' t).Nonempty := by
    by_contra h
    apply hne
    ext t
    by_contra ht
    exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ht (congrArg Fin.val e)⟩⟩
  set t := (Finset.univ.filter fun t => σ t ≠ σ' t).min' hS with ht
  have htS := Finset.min'_mem _ hS
  rw [← ht, Finset.mem_filter] at htS
  have hbelow : ∀ s < t, σ s = σ' s := by
    intro s hs
    by_contra h
    have := Finset.min'_le (Finset.univ.filter fun t => σ t ≠ σ' t) s (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    rw [← ht] at this
    exact absurd hs (not_lt.mpr this)
  rcases lt_or_gt_of_ne htS.2 with h | h
  · exact encode_aux σ σ' hpos hval t hbelow h
  · exact encode_aux σ' σ (fun t => (hpos t).symm) (fun v => (hval v).symm) t
      (fun s hs => (hbelow s hs).symm) h

open Classical in
/-- The permutations of `Fin m` whose word is not `d`-reducible. -/
noncomputable def goodSet (d m : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ => ¬ Reducible d (List.ofFn σ)

theorem mem_goodSet {d : ℕ} {σ : Equiv.Perm (Fin m)} :
    σ ∈ goodSet d m ↔ ¬ Reducible d (List.ofFn σ) := by
  classical
  simp [goodSet]

/-- **At most `d^m · d^m` permutations of `Fin m` are `d`-irreducible.** -/
theorem card_goodSet_le (d m : ℕ) : (goodSet d m).card ≤ d ^ m * d ^ m := by
  classical
  let f : goodSet d m → (Fin m → Fin d) × (Fin m → Fin d) := fun σ =>
    (fun t => ⟨col σ.val t, col_lt_of_not_reducible σ.val (mem_goodSet.mp σ.property) t⟩,
     fun v => ⟨col σ.val (σ.val.symm v), col_lt_of_not_reducible σ.val (mem_goodSet.mp σ.property)
       _⟩)
  have hf : Function.Injective f := by
    intro σ σ' h
    simp only [f, Prod.mk.injEq] at h
    apply Subtype.ext
    apply encode_injective
    · intro t
      exact congrArg Fin.val (congrFun h.1 t)
    · intro v
      exact congrArg Fin.val (congrFun h.2 v)
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_fun] using this

end Colouring

end Latyshev

end P51

end DartLean
