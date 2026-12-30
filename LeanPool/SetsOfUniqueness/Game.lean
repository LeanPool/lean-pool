/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Pseudofunction
public import LeanPool.SetsOfUniqueness.Cutoff
public import LeanPool.SetsOfUniqueness.Determinacy

/-!
# The game (PROOF.md, 9.2 and 9.3)

Player I plays functions in the Wiener algebra, player II answers with pseudofunctions supported in
closed sets that shrink, and the pairing of neighbouring moves must not be `0`. An infinite legal
run determines one point of the circle, and player I wins if the point belongs to `E`. The file
proves that no legal position is terminal (9.2) and that the winning set is Borel if `E` is (9.3),
so that Borel determinacy (10) applies in `Uniq/Splitting.lean`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

open TopologicalSpace in
/-- A move: a function of player I, or a pseudofunction with a closed set of player II. -/
abbrev Move : Type := Wiener ⊕ (PF × Closeds 𝕋)

open TopologicalSpace in
/-- What the rules remember of a position: whose turn it is, the number of the round, the last
function of I (at II's turn), the last pseudofunction of II (at I's turn), the last closed set. -/
inductive GState : Type
  | one (k : ℕ) (T : PF) (D : Closeds 𝕋)
  | two (k : ℕ) (f : Wiener) (D : Closeds 𝕋)

open Classical in
/-- The rules: the next state after a move, `none` if the move is illegal. The players move in turn.
(R1) Player I must play `f` with `⟨f, T⟩ ≠ 0`. (R2) Player II must answer with `(T', D')`, where
`D' ⊆ D` has diameter at most `2 ^ (-k)`, `T'` is supported in `D'`, and `⟨f, T'⟩ ≠ 0`. -/
noncomputable def step : GState → Move → Option GState
  | .one k T D, .inl f => if pair f T ≠ 0 then some (.two k f D) else none
  | .two k f D, .inr (T, D') =>
      if D' ≤ D ∧ Metric.diam (D' : Set 𝕋) ≤ (2 : ℝ)⁻¹ ^ k ∧ SuppIn T D' ∧ pair f T ≠ 0
      then some (.one (k + 1) T D') else none
  | _, _ => none

/-- The state after a list of moves, `none` if a rule was broken. -/
noncomputable def run (s : GState) (l : List Move) : Option GState := l.foldlM step s

/-- The legal positions: the lists of moves from the state `s` on that break no rule. -/
def positions (s : GState) : Set (List Move) := {l | (run s l).isSome}

/-- The last closed set of a state. -/
noncomputable def GState.set : GState → Set 𝕋
  | .one _ _ D => D
  | .two _ _ D => D

/-- The closed set after `n` moves of an infinite run, `∅` if a rule was broken. -/
noncomputable def runSet (s : GState) (x : ℕ → Move) (n : ℕ) : Set 𝕋 :=
  (run s (seg x n)).elim ∅ GState.set

/-- The runs that player I wins: legal at every step, and the point common to all the closed sets
belongs to `E`. -/
def winningSet (s : GState) (E : Set 𝕋) : Set (ℕ → Move) :=
  {x | (∀ n, seg x n ∈ positions s) ∧ ∃ t ∈ E, ∀ n, t ∈ runSet s x n}

/-- The empty position is legal. -/
theorem nil_mem_positions (s : GState) : [] ∈ positions s := by
  simp [positions, run]

/-- If a position is legal, so is the position before its last move. -/
theorem mem_positions_of_append (s : GState) (l : List Move) (m : Move)
    (h : l ++ [m] ∈ positions s) : l ∈ positions s := by
  simp only [positions, run, mem_ofPred_eq, List.foldlM_append] at h ⊢
  cases hl : l.foldlM step s with
  | none => simp [hl] at h
  | some t => rfl

/-- Before the first move the state is the initial state. -/
theorem run_nil (s : GState) : run s [] = some s := rfl
/-- The state after `l ++ [m]` is what the rules make of the state after `l` and the move `m`. -/
theorem run_concat (s : GState) (l : List Move) (m : Move) :
    run s (l ++ [m]) = (run s l).bind (fun t => step t m) := by
  simp only [run, List.foldlM_append]
  cases List.foldlM step s l with
  | none => rfl
  | some t => simp [List.foldlM]
/-- The first `n + 1` moves of a run are its first `n` moves followed by `x n`. -/
theorem seg_succ {α : Type*} (x : ℕ → α) (n : ℕ) : seg x (n + 1) = seg x n ++ [x n] := by
  simp [seg, List.range_succ]
/-- The initial segment of length `0` is empty. -/
theorem seg_zero {α : Type*} (x : ℕ → α) : seg x 0 = [] := by simp [seg]
/-- The pairing with the pseudofunction `0` is `0`. -/
theorem pair_zero_right (f : Wiener) : pair f 0 = 0 := by
  rw [pair, smul_zero]; rfl
/-- A pseudofunction with a nonzero pairing is not `0`. -/
theorem ne_zero_of_pair {f : Wiener} {T : PF} (h : pair f T ≠ 0) : T ≠ 0 := by
  rintro rfl; exact h (pair_zero_right f)

/-- The set of a state is closed. -/
theorem isClosed_set (s : GState) : IsClosed s.set := by
  cases s <;> exact TopologicalSpace.Closeds.isClosed _

/-- A legal move does not enlarge the closed set. -/
theorem step_set {s t : GState} {m : Move} (h : step s m = some t) : t.set ⊆ s.set := by
  rcases s with ⟨k, T, D⟩ | ⟨k, f, D⟩ <;> rcases m with f' | ⟨T', D'⟩
  · simp only [step] at h
    split_ifs at h with hp
    cases h; exact subset_rfl
  · simp [step] at h
  · simp [step] at h
  · simp only [step] at h
    split_ifs at h with hp
    cases h; exact hp.1

/-- In a legal run the rules give the state after `n + 1` moves from the state after `n` moves. -/
theorem run_next {s : GState} {x : ℕ → Move} (hx : ∀ n, seg x n ∈ positions s) {n : ℕ} {t : GState}
    (ht : run s (seg x n) = some t) :
    ∃ u, step t (x n) = some u ∧ run s (seg x (n+1)) = some u := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (show (run s (seg x (n+1))).isSome from hx (n+1))
  refine ⟨u, ?_, hu⟩
  rw [seg_succ, run_concat, ht] at hu
  exact hu

/-- After `2 k` moves of a legal run player I is to move, and `k` rounds have been played. -/
theorem run_even {k₀ : ℕ} {S : PF} {P : TopologicalSpace.Closeds 𝕋} {x : ℕ → Move}
    (hx : ∀ n, seg x n ∈ positions (.one k₀ S P)) (k : ℕ) :
    ∃ T D, run (.one k₀ S P) (seg x (2*k)) = some (.one (k₀ + k) T D) := by
  induction k with
  | zero => exact ⟨S, P, by simp [seg_zero, run_nil]⟩
  | succ k ih =>
    obtain ⟨T, D, h⟩ := ih
    obtain ⟨u, hu, hu'⟩ := run_next hx h
    rcases hm : x (2*k) with f' | ⟨T', D'⟩
    · rw [hm] at hu
      simp only [step] at hu
      split_ifs at hu with hp
      cases hu
      obtain ⟨v, hv, hv'⟩ := run_next hx hu'
      rcases hm' : x (2*k+1) with f' | ⟨T', D'⟩
      · rw [hm'] at hv; simp [step] at hv
      · rw [hm'] at hv
        simp only [step] at hv
        split_ifs at hv with hp
        cases hv
        exact ⟨T', D', hv'⟩
    · rw [hm] at hu; simp [step] at hu

/-- After `2 k + 2` moves of a legal run the state has some `T ≠ 0`, supported in a closed set of
diameter at most `2 ^ (-k)`. -/
theorem run_even_succ {S : PF} {P : TopologicalSpace.Closeds 𝕋} {x : ℕ → Move}
    (hx : ∀ n, seg x n ∈ positions (.one 0 S P)) (k : ℕ) :
    ∃ T D, run (.one 0 S P) (seg x (2*k+2)) = some (.one (k + 1) T D) ∧ T ≠ 0 ∧ SuppIn T D ∧
      Metric.diam (D : Set 𝕋) ≤ (2:ℝ)⁻¹ ^ k := by
  obtain ⟨T, D, h⟩ := run_even hx k
  rw [zero_add] at h
  obtain ⟨u, hu, hu'⟩ := run_next hx h
  rcases hm : x (2*k) with f' | ⟨T', D'⟩
  · rw [hm] at hu
    simp only [step] at hu
    split_ifs at hu with hp
    cases hu
    obtain ⟨v, hv, hv'⟩ := run_next hx hu'
    rcases hm' : x (2*k+1) with f' | ⟨T', D'⟩
    · rw [hm'] at hv; simp [step] at hv
    · rw [hm'] at hv
      simp only [step] at hv
      split_ifs at hv with hp
      cases hv
      exact ⟨T', D', hv', ne_zero_of_pair hp.2.2.2, hp.2.2.1, hp.2.1⟩
  · rw [hm] at hu; simp [step] at hu

/-- The closed set of a run after `n` moves is the closed set of the state after `n` moves. -/
theorem runSet_eq {s : GState} {x : ℕ → Move} {n : ℕ} {t : GState}
    (ht : run s (seg x n) = some t) : runSet s x n = t.set := by
  rw [runSet, ht]; rfl

/-- The sets `runSet s x n` of a run are closed. -/
theorem isClosed_runSet (s : GState) (x : ℕ → Move) (n : ℕ) : IsClosed (runSet s x n) := by
  unfold runSet
  cases run s (seg x n) with
  | none => exact isClosed_empty
  | some t => exact isClosed_set t

/-- The closed sets of a legal run decrease. -/
theorem runSet_antitone {s : GState} {x : ℕ → Move} (hx : ∀ n, seg x n ∈ positions s) :
    Antitone (runSet s x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s (seg x n)).isSome from hx n)
  obtain ⟨u, hu, hu'⟩ := run_next hx ht
  rw [runSet_eq ht, runSet_eq hu']
  exact step_set hu

/-- The invariant of the game: at I's turn `T ≠ 0` is supported in `D`; at II's turn some `T` with
`⟨f, T⟩ ≠ 0` is supported in `D`, so that player II has an answer. -/
def Inv : GState → Prop
  | .one _ T D => T ≠ 0 ∧ SuppIn T D
  | .two _ f D => ∃ T, SuppIn T D ∧ pair f T ≠ 0

/-- A legal move preserves the invariant. -/
theorem step_inv {s t : GState} {m : Move} (hs : Inv s) (h : step s m = some t) : Inv t := by
  rcases s with ⟨k, T, D⟩ | ⟨k, f, D⟩ <;> rcases m with f' | ⟨T', D'⟩
  · simp only [step] at h
    split_ifs at h with hp
    cases h
    exact ⟨T, hs.2, hp⟩
  · simp [step] at h
  · simp [step] at h
  · simp only [step] at h
    split_ifs at h with hp
    cases h
    exact ⟨ne_zero_of_pair hp.2.2.2, hp.2.2.1⟩

/-- If the initial state satisfies the invariant, so does the state after every legal position. -/
theorem run_inv {s : GState} (hs : Inv s) (l : List Move) : ∀ t, run s l = some t → Inv t := by
  induction l using List.reverseRecOn with
  | nil => intro t h; rw [run_nil] at h; cases h; exact hs
  | append_singleton l m ih =>
    intro t h
    rw [run_concat] at h
    cases hr : run s l with
    | none => rw [hr] at h; cases h
    | some u => rw [hr] at h; exact step_inv (ih u hr) h

/-- In a state that satisfies the invariant there is a legal move. -/
theorem exists_step {s : GState} (hs : Inv s) : ∃ m, (step s m).isSome := by
  rcases s with ⟨k, T, D⟩ | ⟨k, f, D⟩
  · have : ∃ g : Wiener, pair g T ≠ 0 := by
      by_contra h; push Not at h; exact hs.1 (eq_zero_of_pair T h)
    obtain ⟨g, hg⟩ := this
    exact ⟨.inl g, by simp [step, hg]⟩
  · obtain ⟨T, hT, hf⟩ := hs
    have hfT : f • T ≠ 0 := by
      intro h; apply hf; rw [pair, h]; rfl
    obtain ⟨φ, K, hK, hd, hφ, hp⟩ := exists_localize (f • T) hfT ((2 : ℝ)⁻¹ ^ k) (by positivity)
    refine ⟨.inr (φ • T, D ⊓ ⟨K, hK⟩), ?_⟩
    have h1 : D ⊓ ⟨K, hK⟩ ≤ D := inf_le_left
    have hc : ((D ⊓ ⟨K, hK⟩ : TopologicalSpace.Closeds 𝕋) : Set 𝕋) = (D : Set 𝕋) ∩ K := rfl
    have h2 : Metric.diam ((D ⊓ ⟨K, hK⟩ : TopologicalSpace.Closeds 𝕋) : Set 𝕋) ≤ (2 : ℝ)⁻¹ ^ k := by
      rw [hc]
      exact (Metric.diam_mono inter_subset_right (hK.isCompact.isBounded)).trans hd
    have h3 : SuppIn (φ • T) ((D ⊓ ⟨K, hK⟩ : TopologicalSpace.Closeds 𝕋) : Set 𝕋) := by
      rw [hc]; exact hT.smul_inter hK φ hφ
    have h4 : pair f (φ • T) ≠ 0 := by rwa [pair_comm_smul]
    simp only [step]
    rw [ite_eq_left ⟨h1, h2, h3, h4⟩]; rfl

/-- (9.2) If `S ≠ 0` is supported in `P`, no legal position is terminal: there is a legal move. -/
theorem exists_append_mem_positions (S : PF) (P : TopologicalSpace.Closeds 𝕋) (hS0 : S ≠ 0)
    (hS : SuppIn S P) (l : List Move) (hl : l ∈ positions (.one 0 S P)) :
    ∃ m, l ++ [m] ∈ positions (.one 0 S P) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run (.one 0 S P) l).isSome from hl)
  have hi : Inv (.one 0 S P) := ⟨hS0, hS⟩
  obtain ⟨m, hm⟩ := exists_step (run_inv hi l t ht)
  refine ⟨m, ?_⟩
  change (run (.one 0 S P) (l ++ [m])).isSome
  rw [run_concat, ht]; exact hm

/-- (9.2) The closed sets of an infinite legal run have exactly one common point, the outcome. -/
theorem exists_outcome (S : PF) (P : TopologicalSpace.Closeds 𝕋) (x : ℕ → Move)
    (hx : ∀ n, seg x n ∈ positions (.one 0 S P)) :
    ∃ t : 𝕋, ∀ t', (∀ n, t' ∈ runSet (.one 0 S P) x n) ↔ t' = t := by
  set s : GState := .one 0 S P with hs
  have hanti := runSet_antitone hx
  have hne : ∀ n, (runSet s x n).Nonempty := by
    intro n
    obtain ⟨T, D, h1, h2, h3, h4⟩ := run_even_succ hx n
    have : (runSet s x (2*n+2)).Nonempty := by
      rw [runSet_eq h1]
      rw [← Set.ne_empty_iff_nonempty]
      intro h
      have h' : (D : Set 𝕋) = ∅ := h
      rw [h'] at h3
      exact h2 h3.eq_zero
    exact this.mono (hanti (by omega))
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (runSet s x) (fun n => hanti (Nat.le_succ n)) hne (isClosed_runSet s x 0).isCompact
    (isClosed_runSet s x)
  rw [mem_iInter] at ht
  refine ⟨t, fun t' => ⟨fun h => ?_, fun h => h ▸ ht⟩⟩
  have hd : ∀ k : ℕ, dist t' t ≤ (2:ℝ)⁻¹ ^ k := by
    intro k
    obtain ⟨T, D, h1, h2, h3, h4⟩ := run_even_succ hx k
    have a := h (2*k+2); have b := ht (2*k+2)
    rw [runSet_eq h1] at a b
    exact (Metric.dist_le_diam_of_mem (D.isClosed.isCompact.isBounded) a b).trans h4
  have hlim : Tendsto (fun k : ℕ => (2:ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have : dist t' t ≤ 0 := ge_of_tendsto' hlim hd
  exact dist_le_zero.mp this

/-- A condition on the first `n` moves is open for the product of the discrete topologies. -/
theorem isOpen_seg {α : Type} (n : ℕ) (p : List α → Prop) :
    IsOpen[@Pi.topologicalSpace ℕ (fun _ => α) fun _ => ⊥] {x : ℕ → α | p (seg x n)} := by
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  change IsOpen {x : ℕ → α | p (seg x n)}
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨Set.pi (Finset.range n : Set ℕ) (fun i => {x i}), ?_, ?_, ?_⟩
  · intro y hy
    have : seg y n = seg x n := by
      unfold seg
      refine List.map_congr_left fun i hi => ?_
      have := hy i (by simpa using hi)
      simpa using this
    change p (seg y n)
    rw [this]; exact hx
  · exact isOpen_set_pi (Finset.finite_toSet _) fun i _ => isOpen_discrete _
  · intro i _; exact rfl

/-- (9.3) If `E` is Borel, the winning set is Borel for the product of the discrete topologies. -/
theorem measurableSet_winningSet (S : PF) (P : TopologicalSpace.Closeds 𝕋) (E : Set 𝕋)
    (hE : MeasurableSet[borel 𝕋] E) :
    MeasurableSet[@borel _ (@Pi.topologicalSpace ℕ (fun _ => Move) fun _ => ⊥)]
      (winningSet (.one 0 S P) E) := by
  let tM : TopologicalSpace (ℕ → Move) := @Pi.topologicalSpace ℕ (fun _ => Move) fun _ => ⊥
  let mM : MeasurableSpace (ℕ → Move) := borel _
  have : BorelSpace (ℕ → Move) := ⟨rfl⟩
  set s : GState := .one 0 S P with hs
  have hopen : ∀ (n : ℕ) (p : List Move → Prop), IsOpen {x : ℕ → Move | p (seg x n)} :=
    fun n p => isOpen_seg n p
  have hL : MeasurableSet {x : ℕ → Move | ∀ n, seg x n ∈ positions s} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (hopen n (fun l => l ∈ positions s)).measurableSet
  change MeasurableSet (winningSet s E)
  refine MeasurableSpace.generateFrom_induction {A : Set 𝕋 | IsOpen A}
    (fun A _ => MeasurableSet (winningSet s A)) ?_ ?_ ?_ ?_ E hE
  · intro A hA _
    have : winningSet s A = {x : ℕ → Move | ∀ n, seg x n ∈ positions s} ∩
        ⋃ n, {x : ℕ → Move | runSet s x n ⊆ A} := by
      ext x
      constructor
      · rintro ⟨hx, t, htA, ht⟩
        refine ⟨hx, mem_iUnion.mpr ?_⟩
        obtain ⟨t', ht'⟩ := exists_outcome S P x hx
        have e : t = t' := (ht' t).mp ht
        have hsub : (⋂ n, runSet s x n) ⊆ A := by
          intro y hy
          rw [(ht' y).mp (mem_iInter.mp hy), ← e]; exact htA
        obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (V := runSet s x)
          ((runSet_antitone hx).directed_ge) (fun n => (isClosed_runSet s x n).isCompact)
          (U := A) ((IsOpen.mem_nhdsSet (show IsOpen A from hA)).mpr hsub)
        exact ⟨n, hn⟩
      · rintro ⟨hx, hx'⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
        obtain ⟨t', ht'⟩ := exists_outcome S P x hx
        have h1 := (ht' t').mpr rfl
        exact ⟨hx, t', hn (h1 n), h1⟩
    rw [this]
    exact hL.inter (MeasurableSet.iUnion fun n =>
      (hopen n (fun l => (run s l).elim ∅ GState.set ⊆ A)).measurableSet)
  · have : winningSet s ∅ = ∅ := by
      ext x; simp [winningSet]
    rw [this]; exact MeasurableSet.empty
  · intro A _ ih
    have : winningSet s Aᶜ = {x : ℕ → Move | ∀ n, seg x n ∈ positions s} \ winningSet s A := by
      ext x
      constructor
      · rintro ⟨hx, t, htA, ht⟩
        refine ⟨hx, ?_⟩
        rintro ⟨-, t2, ht2A, ht2⟩
        obtain ⟨t', ht'⟩ := exists_outcome S P x hx
        exact htA (((ht' t).mp ht).trans ((ht' t2).mp ht2).symm ▸ ht2A)
      · rintro ⟨hx, hn⟩
        obtain ⟨t', ht'⟩ := exists_outcome S P x hx
        have h1 := (ht' t').mpr rfl
        exact ⟨hx, t', fun hA => hn ⟨hx, t', hA, h1⟩, h1⟩
    rw [this]; exact hL.diff ih
  · intro A _ ih
    have : winningSet s (⋃ i, A i) = ⋃ i, winningSet s (A i) := by
      ext x
      simp only [winningSet, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, t, ⟨i, hi⟩, ht⟩; exact ⟨i, hx, t, hi, ht⟩
      · rintro ⟨i, hx, t, hi, ht⟩; exact ⟨hx, t, ⟨i, hi⟩, ht⟩
    rw [this]; exact MeasurableSet.iUnion ih

end Uniq
