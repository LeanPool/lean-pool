/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Dual
public import LeanPool.SetsOfUniqueness.TreeLemma
public import LeanPool.SetsOfUniqueness.Game

/-!
# The splitting theorem: player II wins (PROOF.md, 9.4)

If player II has a winning strategy in the game of 9.2, then `S` is a limit of pseudofunctions
supported in closed subsets of `P \ E` (`exists_of_two_wins`): the tree lemma (9.1) is applied to
the positions that agree with the strategy. Before that come a few facts about positions and runs,
which the other case, in `Uniq/Splitting.lean`, uses too.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- Every initial segment of a legal position is legal. -/
theorem positions_prefix {s : GState} {l l' : List Move} (h : l' ∈ positions s) (hl : l <+: l') :
    l ∈ positions s := by
  obtain ⟨r, rfl⟩ := hl
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r m ih =>
    rw [← List.append_assoc] at h
    exact ih (mem_positions_of_append s _ m h)

/-- The limit of an increasing sequence of lists with unbounded lengths: an infinite sequence `y` of
which all the lists are initial segments. -/
theorem exists_limit {α : Type*} (L : ℕ → List α) (h : ∀ n, L n <+: L (n + 1))
    (hl : ∀ n, n ≤ (L n).length) : ∃ y : ℕ → α, ∀ n, seg y (L n).length = L n := by
  have hmono : ∀ m n, m ≤ n → L m <+: L n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (h _)
  refine ⟨fun i => (L (i + 1))[i]'(hl (i + 1)), fun n => ?_⟩
  refine List.ext_getElem (by simp [seg]) fun i h1 h2 => ?_
  have : (seg (fun i => (L (i + 1))[i]'(hl (i + 1))) (L n).length)[i] =
      (L (i + 1))[i]'(hl (i + 1)) := by simp [seg]
  rw [this]
  rcases le_total n (i + 1) with h3 | h3
  · exact ((hmono _ _ h3).getElem h2).symm
  · exact (hmono _ _ h3).getElem (hl (i + 1))

/-- For `m ≤ n` the first `m` moves of a sequence are an initial segment of its first `n` moves. -/
theorem seg_prefix {α : Type*} (y : ℕ → α) {m n : ℕ} (h : m ≤ n) : seg y m <+: seg y n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [Nat.succ_eq_add_one, seg_succ]; exact ih.trans (List.prefix_append _ _)

/-- Parity of the state of a legal position of the game that starts at `one`: player I is to move
after an even number of moves, player II after an odd number. -/
theorem run_parity {S : PF} {P : TopologicalSpace.Closeds 𝕋} (l : List Move) :
    ∀ t, run (.one 0 S P) l = some t →
      (Even l.length → ∃ k T D, t = .one k T D) ∧ (Odd l.length → ∃ k f D, t = .two k f D) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro t h; rw [run_nil] at h; cases h
    exact ⟨fun _ => ⟨_, _, _, rfl⟩, fun h => by simp at h⟩
  | append_singleton l m ih =>
    intro t h
    rw [run_concat] at h
    cases hr : run (.one 0 S P) l with
    | none => rw [hr] at h; cases h
    | some u =>
      rw [hr] at h
      have h : step u m = some t := h
      obtain ⟨h1, h2⟩ := ih u hr
      rw [List.length_append, List.length_singleton]
      constructor
      · intro he
        have : Odd l.length := by
          rcases Nat.even_or_odd l.length with h' | h'
          · exact absurd he (by simpa using h'.add_one)
          · exact h'
        obtain ⟨k, f, D, rfl⟩ := h2 this
        rcases m with f' | ⟨T', D'⟩
        · simp [step] at h
        · simp only [step] at h; split_ifs at h; cases h; exact ⟨_, _, _, rfl⟩
      · intro ho
        have : Even l.length := by
          rcases Nat.even_or_odd l.length with h' | h'
          · exact h'
          · exact absurd ho (by simpa using h'.add_one)
        obtain ⟨k, T, D, rfl⟩ := h1 this
        rcases m with f' | ⟨T', D'⟩
        · simp only [step] at h; split_ifs at h; cases h; exact ⟨_, _, _, rfl⟩
        · simp [step] at h

/-- The pseudofunction of a state in which player I is to move; `0` in all other cases. -/
noncomputable def stPF : Option GState → PF
  | some (.one _ T _) => T
  | _ => 0

/-- The closed set of a state, `∅` if there is no state. -/
noncomputable def stSet : Option GState → Set 𝕋 := fun o => o.elim ∅ GState.set

/-- The closed set of a state is closed, also if there is no state. -/
theorem isClosed_stSet (o : Option GState) : IsClosed (stSet o) := by
  cases o with
  | none => exact isClosed_empty
  | some t => exact isClosed_set t

/-- A point that lies in cofinally many of the sets of a legal run lies in all of them. -/
theorem mem_runSet_of_cofinal {s : GState} {y : ℕ → Move} (hy : ∀ n, seg y n ∈ positions s)
    {x : 𝕋} (h : ∀ n, ∃ m ≥ n, x ∈ runSet s y m) (n : ℕ) : x ∈ runSet s y n := by
  obtain ⟨m, hm, hx⟩ := h n
  exact runSet_antitone hy hm hx

/-- (9.4) If player II has a winning strategy, `S` is a limit of pseudofunctions supported in closed
subsets of `P \ E`. -/
theorem exists_of_two_wins (S : PF) (P : TopologicalSpace.Closeds 𝕋)
    (hS : SuppIn S P) (E : Set 𝕋) (τ : List Move → Move)
    (hτ : ∀ l ∈ positions (.one 0 S P), Odd l.length → l ++ [τ l] ∈ positions (.one 0 S P))
    (hwin : ∀ x : ℕ → Move, (∀ n, seg x n ∈ positions (.one 0 S P)) →
      (∀ n, Odd n → x n = τ (seg x n)) → x ∉ winningSet (.one 0 S P) E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : PF) (F : Set 𝕋), IsClosed F ∧ F ⊆ (P : Set 𝕋) \ E ∧ SuppIn T F ∧ ‖T - S‖ ≤ ε := by
  set s : GState := .one 0 S P with hs
  let X := {l : List Move // l ∈ positions s ∧ Even l.length ∧
    ∀ (l' : List Move) (m : Move), l' ++ [m] <+: l → Odd l'.length → m = τ l'}
  let val : X → PF := fun l => stPF (run s l.val)
  let H : X → Set 𝕋 := fun l => stSet (run s l.val)
  let succ : X → Set X := fun l => {l' | ∃ f : Wiener,
    l'.val = l.val ++ [Sum.inl f] ++ [τ (l.val ++ [Sum.inl f])]}
  let x₀ : X := ⟨[], nil_mem_positions s, by simp, fun l' m h _ => by
    have := h.length_le; simp at this⟩
  -- the state at an element of `X`
  have hst : ∀ l : X, ∃ k T D, run s l.val = some (.one k T D) := fun l => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s l.val).isSome from l.property.1)
    obtain ⟨k, T, D, rfl⟩ := (run_parity l.val t ht).1 l.property.2.1
    exact ⟨k, T, D, ht⟩
  have hsupp : ∀ l, SuppIn (val l) (H l) := by
    -- supports
    intro l
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s l.val).isSome from l.property.1)
    obtain ⟨k, T, D, h⟩ := hst l
    change SuppIn (stPF (run s l.val)) (stSet (run s l.val))
    -- invariant of the game
    have hinv : ∀ l : List Move, ∀ k T D, run s l = some (.one k T D) → SuppIn T D := by
      intro l
      rcases List.eq_nil_or_concat l with rfl | ⟨l', m, rfl⟩
      · intro k T D h; rw [run_nil] at h; have h := Option.some.inj h
        rw [hs] at h; cases h; exact hS
      · intro k T D h
        rw [List.concat_eq_append, run_concat] at h
        cases hr : run s l' with
        | none => rw [hr] at h; cases h
        | some u =>
          rw [hr] at h
          have h : step u m = some (.one k T D) := h
          rcases u with ⟨k', T', D'⟩ | ⟨k', f, D'⟩ <;> rcases m with f' | ⟨T'', D''⟩
          · simp only [step] at h; split_ifs at h; cases h
          · simp [step] at h
          · simp [step] at h
          · simp only [step] at h; split_ifs at h with hp; cases h; exact hp.2.2.1
    have := hinv l.val k T D h
    rw [h]; exact this
  have hmono : ∀ l, ∀ l' ∈ succ l, H l' ⊆ H l := by
    -- monotone
    rintro l l' ⟨f, hf⟩
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (show (run s l'.val).isSome from l'.property.1)
    change stSet (run s l'.val) ⊆ stSet (run s l.val)
    obtain ⟨k, T, D, h⟩ := hst l
    rw [ht', h]
    rw [hf, run_concat, run_concat, h] at ht'
    have ht' : (step (.one k T D) (Sum.inl f)).bind
        (fun t => step t (τ (l.val ++ [Sum.inl f]))) = some t' := ht'
    cases h1 : step (.one k T D) (Sum.inl f) with
    | none => rw [h1] at ht'; cases ht'
    | some u => rw [h1] at ht'; exact (step_set ht').trans (step_set h1)
  have happ : ∀ l, val l ∈ closure (Submodule.span ℂ (val '' succ l) : Set PF) := by
    -- the span condition
    intro l
    by_contra hcl
    obtain ⟨a, ha, ha0⟩ := exists_pair_ne_zero _ _ hcl
    obtain ⟨k, T, D, h⟩ := hst l
    have hvl : val l = T := by change stPF (run s l.val) = T; rw [h]; rfl
    rw [hvl] at ha
    have h1 : run s (l.val ++ [Sum.inl a]) = some (.two k a D) := by
      rw [run_concat, h]; change step (.one k T D) (Sum.inl a) = _
      simp only [step]; rw [ite_eq_left ha]
    have hpos : l.val ++ [Sum.inl a] ∈ positions s := by
      change (run s _).isSome; rw [h1]; rfl
    have hodd : Odd (l.val ++ [Sum.inl a]).length := by
      rw [List.length_append, List.length_singleton]; exact l.property.2.1.add_one
    have hpos2 := hτ _ hpos hodd
    let l' : X := ⟨l.val ++ [Sum.inl a] ++ [τ (l.val ++ [Sum.inl a])], hpos2, by
      rw [List.length_append, List.length_singleton]; exact hodd.add_one, by
      intro l'' m h hodd'
      rcases List.prefix_concat_iff.mp h with h3 | h3
      · obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
        cases h5; rw [h4]
      · rcases List.prefix_concat_iff.mp h3 with h3 | h3
        · obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
          rw [h4] at hodd'
          exact absurd l.property.2.1 (Nat.not_even_iff_odd.mpr hodd')
        · exact l.property.2.2 l'' m h3 hodd'⟩
    have hl' : l' ∈ succ l := ⟨a, rfl⟩
    obtain ⟨k', T', D', h'⟩ := hst l'
    have hvl' : val l' = T' := by change stPF (run s l'.val) = T'; rw [h']; rfl
    have h2 := ha0 (val l') (Submodule.subset_span (mem_image_of_mem val hl'))
    rw [hvl'] at h2
    have h' : run s (l.val ++ [Sum.inl a] ++ [τ (l.val ++ [Sum.inl a])]) = some (.one k' T' D') :=
        h'
    rw [run_concat, h1] at h'
    have h' : step (.two k a D) (τ (l.val ++ [Sum.inl a])) = some (.one k' T' D') := h'
    rcases hm : τ (l.val ++ [Sum.inl a]) with f' | ⟨T'', D''⟩
    · rw [hm] at h'; simp [step] at h'
    · rw [hm] at h'
      simp only [step] at h'
      split_ifs at h' with hp
      cases h'
      exact hp.2.2.2 h2
  obtain ⟨T, F, hF, hTF, hTS, hpath⟩ :=
    tree_lemma val H succ (fun l => isClosed_stSet _) hsupp hmono happ x₀ ε hε
  refine ⟨T, F, hF, fun x hx => ?_, hTF, hTS⟩
  obtain ⟨p, hp0, hp1, hp2⟩ := hpath x hx
  have hxP : x ∈ (P : Set 𝕋) := by have := hp2 0; rw [hp0] at this; exact this
  refine ⟨hxP, fun hxE => ?_⟩
  have hlen : ∀ n, (p n).val.length = 2 * n := by
    intro n
    induction n with
    | zero => rw [hp0]; rfl
    | succ n ih => obtain ⟨f, hf⟩ := hp1 n; rw [hf]; simp [ih]; ring
  obtain ⟨y, hy⟩ := exists_limit (fun n => (p n).val) (fun n => by
    obtain ⟨f, hf⟩ := hp1 n
    show (p n).val <+: (p (n+1)).val
    rw [hf, List.append_assoc]; exact List.prefix_append _ _) (fun n => by
    show n ≤ (p n).val.length
    rw [hlen]; omega)
  have hy' : ∀ n, seg y (2 * n) = (p n).val := fun n => by have := hy n; rwa [hlen] at this
  have hyl : ∀ n, seg y n ∈ positions s := fun n =>
    positions_prefix (by rw [hy' n]; exact (p n).property.1) (seg_prefix y (by omega : n ≤ 2 * n))
  refine hwin y hyl (fun n hn => ?_) ⟨hyl, x, hxE, ?_⟩
  · refine (p (n + 1)).property.2.2 (seg y n) (y n) ?_ (by rwa [show (seg y n).length =
                                                             n by simp [seg]])
    rw [← hy', ← seg_succ]; exact seg_prefix y (by omega)
  · refine mem_runSet_of_cofinal hyl fun n => ⟨2 * n, by omega, ?_⟩
    have := hp2 n
    change x ∈ stSet (run s (seg y (2 * n)))
    rw [hy']; exact this

end Uniq
