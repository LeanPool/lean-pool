/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.FinCases

/-!
# Countability and Borel measurability of finite-state compression

Becher, Carton and Heiber, *Finite-state independence*, Theory of Computing Systems 62 (2018),
Theorem 5.1: the set of pairs of streams on which some compressor has compression ratio
strictly below one is Borel.

The proof codes each finite-state transducer by its finite state set, mask table, and
countable-valued transition table. For measurability, a run at time t is shown to depend only
on the first t letters of each input. Acceptance is then a countable combination of finite
configuration events, and the compression ratio is measurable as a liminf.
-/

@[expose] public section



namespace Agafonov.Becher

open MeasureTheory Filter
open scoped ENNReal

private abbrev StreamPair (b : ℕ) := (ℕ → Fin b) × (ℕ → Fin b)

/-- A code for a transducer: its size, initial state, mask table, and transition table. -/
private abbrev TransducerCode (b l : ℕ) :=
  Σ n : ℕ, Σ _ : Fin n, Σ m : Fin n → Finset (Fin l),
    ((Σ p : Fin n, (↥(m p) → Fin b)) → Option (Fin n × List (Fin b)))

private def transducerCode {b l : ℕ} (M : Transducer b l) : TransducerCode b l :=
  ⟨M.size, M.start, M.mask, fun z => M.step z.1 z.2⟩

private theorem countable_transducerCode (b l : ℕ) : Countable (TransducerCode b l) := by
  classical
  unfold TransducerCode
  infer_instance

private theorem transducerCode_injective {b l : ℕ} :
    Function.Injective (transducerCode (b := b) (l := l)) := by
  intro M N h
  cases M with
  | mk size start mask step _ =>
    cases N with
    | mk size' start' mask' step' _ =>
      change
        (⟨size, start, mask, fun z => step z.1 z.2⟩ : TransducerCode b l) =
          ⟨size', start', mask', fun z => step' z.1 z.2⟩ at h
      obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.mp h
      have hrestEq := eq_of_heq hrest
      obtain ⟨rfl, htail⟩ := Sigma.mk.inj_iff.mp hrestEq
      have htailEq := eq_of_heq htail
      obtain ⟨rfl, htable⟩ := Sigma.mk.inj_iff.mp htailEq
      have htableEq := eq_of_heq htable
      have hstep : step = step' := by
        funext p a
        exact congrFun htableEq ⟨p, a⟩
      cases hstep
      rfl

/-- Transducers over a fixed alphabet with a fixed number of tapes form a countable type. -/
theorem countable_transducer (b l : ℕ) : Countable (Transducer b l) := by
  let : Countable (TransducerCode b l) := countable_transducerCode b l
  exact (transducerCode_injective (b := b) (l := l)).countable

private theorem countable_config {b l : ℕ} (M : Transducer b l) :
    Countable (Config M) := by
  classical
  refine Function.Injective.countable
    (f := fun c : Config M => (c.state, c.pos, c.out))
    (by
      intro c d h
      cases c with
      | mk cstate cpos cout =>
        cases d with
        | mk dstate dpos dout =>
          change (cstate, cpos, cout) = (dstate, dpos, dout) at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl)

/-- At time t, no input cursor has advanced beyond t. -/
private theorem config_pos_le {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) :
    ∀ t c, M.config x t = some c → ∀ j, c.pos j ≤ t := by
  intro t
  induction t with
  | zero =>
      intro c hc j
      have hc' : M.init = c := Option.some.inj (by simpa [Transducer.config] using hc)
      subst c
      simp [Transducer.init]
  | succ t ih =>
      intro c hc j
      cases hprev : M.config x t with
      | none =>
          simp [Transducer.config, hprev] at hc
      | some d =>
          have hnext : M.next x d = some c := by
            simpa [Transducer.config, hprev] using hc
          have hd : d.pos j ≤ t := ih d hprev j
          change
            (M.step d.state (fun i => x i.val (d.pos i.val))).map
              (fun r => ⟨r.1, fun k =>
                if k ∈ M.mask d.state then d.pos k + 1 else d.pos k, d.out ++ r.2⟩) =
              some c at hnext
          cases hs : M.step d.state (fun i => x i.val (d.pos i.val)) with
          | none =>
              simp [hs] at hnext
          | some r =>
              have hcfg :
                  (⟨r.1, fun k =>
                    if k ∈ M.mask d.state then d.pos k + 1 else d.pos k,
                    d.out ++ r.2⟩ : Config M) = c :=
                Option.some.inj (by simpa [hs] using hnext)
              have hpos := congrArg (fun e : Config M => e.pos j) hcfg
              by_cases hj : j ∈ M.mask d.state
              · simp [hj] at hpos
                omega
              · simp [hj] at hpos
                omega

private def pairPrefix {b : ℕ} (t : ℕ) (p : StreamPair b) :
    (Fin t → Fin b) × (Fin t → Fin b) :=
  (fun i => p.1 i, fun i => p.2 i)

private theorem measurable_pairPrefix {b : ℕ} (t : ℕ) :
    Measurable (pairPrefix (b := b) t) := by
  refine (Measurable.of_eval (fun i => ?_)).prodMk
    (Measurable.of_eval (fun i => ?_))
  · exact (measurable_pi_apply (i : ℕ)).comp measurable_fst
  · exact (measurable_pi_apply (i : ℕ)).comp measurable_snd

private def configPrefixWitnesses {b : ℕ} (M : Transducer b 2) (t : ℕ)
    (c : Config M) :
    Set ((Fin t → Fin b) × (Fin t → Fin b)) :=
  {w | ∃ p : StreamPair b,
    M.config (input2 p.1 p.2) t = some c ∧ pairPrefix t p = w}

private theorem config_preimage_some {b : ℕ} (M : Transducer b 2) (t : ℕ)
    (c : Config M) :
    {p : StreamPair b | M.config (input2 p.1 p.2) t = some c} =
      pairPrefix t ⁻¹' configPrefixWitnesses M t c := by
  ext p
  constructor
  · intro hp
    exact ⟨p, hp, rfl⟩
  · rintro ⟨q, hq, hprefix⟩
    apply Transducer.config_congr M (input2 q.1 q.2) (input2 p.1 p.2) t c hq
    intro j i hi
    have hit : i < t :=
      lt_of_lt_of_le hi (config_pos_le M (input2 q.1 q.2) t c hq j)
    fin_cases j
    · simpa [input2, pairPrefix] using
        congrFun (congrArg Prod.fst hprefix) ⟨i, hit⟩
    · simpa [input2, pairPrefix] using
        congrFun (congrArg Prod.snd hprefix) ⟨i, hit⟩

private theorem measurableSet_configPrefixWitnesses {b : ℕ}
    (M : Transducer b 2) (t : ℕ) (c : Config M) :
    MeasurableSet (configPrefixWitnesses M t c) :=
  (Set.to_countable (configPrefixWitnesses M t c)).measurableSet

private theorem measurableSet_config_some {b : ℕ} (M : Transducer b 2) (t : ℕ)
    (c : Config M) :
    MeasurableSet {p : StreamPair b | M.config (input2 p.1 p.2) t = some c} := by
  rw [config_preimage_some M t c]
  exact measurable_pairPrefix t (measurableSet_configPrefixWitnesses M t c)

private theorem measurable_config {b : ℕ} (M : Transducer b 2) (t : ℕ)
    [MeasurableSpace (Option (Config M))] :
    Measurable (fun p : StreamPair b => M.config (input2 p.1 p.2) t) := by
  let : Countable (Config M) := countable_config M
  apply measurable_to_countable'
  intro z
  cases z with
  | none =>
      have hnone :
          (fun p : StreamPair b => M.config (input2 p.1 p.2) t) ⁻¹'
              ({none} : Set (Option (Config M))) =
            (⋃ c : Config M,
              {p : StreamPair b | M.config (input2 p.1 p.2) t = some c})ᶜ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        cases h : M.config (input2 p.1 p.2) t with
        | none => exact ⟨(fun _ i h' => nomatch h'), (fun _ => rfl)⟩
        | some d => exact ⟨(fun h' => nomatch h'), (fun h' => absurd rfl (h' d))⟩
      rw [hnone]
      exact (MeasurableSet.iUnion fun c => measurableSet_config_some M t c).compl
  | some c =>
      exact measurableSet_config_some M t c

private theorem measurableSet_config_defined {b : ℕ} (M : Transducer b 2)
    (t : ℕ) :
    MeasurableSet {p : StreamPair b | (M.config (input2 p.1 p.2) t).isSome} := by
  let : Countable (Config M) := countable_config M
  have hdefined :
      {p : StreamPair b | (M.config (input2 p.1 p.2) t).isSome} =
        ⋃ c : Config M,
          {p : StreamPair b | M.config (input2 p.1 p.2) t = some c} := by
    ext p
    cases h : M.config (input2 p.1 p.2) t <;> simp [h]
  rw [hdefined]
  exact MeasurableSet.iUnion fun c => measurableSet_config_some M t c

private theorem measurableSet_exists_config {b : ℕ} (M : Transducer b 2)
    (P : Config M → Prop) :
    MeasurableSet
      {p : StreamPair b | ∃ t c, M.config (input2 p.1 p.2) t = some c ∧ P c} := by
  classical
  let : Countable (Config M) := countable_config M
  have hset :
      {p : StreamPair b | ∃ t c, M.config (input2 p.1 p.2) t = some c ∧ P c} =
        ⋃ t, ⋃ c : Config M,
          if P c then
            {p : StreamPair b | M.config (input2 p.1 p.2) t = some c}
          else ∅ := by
    ext p
    constructor
    · rintro ⟨t, c, hc, hP⟩
      apply Set.mem_iUnion.mpr
      refine ⟨t, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩
      rw [ite_eq_left hP]
      exact hc
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨t, ht⟩
      rcases Set.mem_iUnion.mp ht with ⟨c, hc⟩
      by_cases hP : P c
      · rw [ite_eq_left hP] at hc
        exact ⟨t, c, hc, hP⟩
      · rw [ite_eq_right hP] at hc
        simp at hc
  rw [hset]
  exact MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun c => by
      by_cases hP : P c
      · rw [ite_eq_left hP]
        exact measurableSet_config_some M t c
      · rw [ite_eq_right hP]
        exact MeasurableSet.empty

private theorem measurableSet_accepts {b : ℕ} (M : Transducer b 2) :
    MeasurableSet {p : StreamPair b | M.Accepts (input2 p.1 p.2)} := by
  change MeasurableSet
    ({p : StreamPair b | ∀ t, (M.config (input2 p.1 p.2) t).isSome} ∩
      ({p : StreamPair b | ∀ j N,
          ∃ t c, M.config (input2 p.1 p.2) t = some c ∧ N ≤ c.pos j} ∩
        {p : StreamPair b | ∀ N,
          ∃ t c, M.config (input2 p.1 p.2) t = some c ∧ N ≤ c.out.length}))
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t => measurableSet_config_defined M t
  · apply MeasurableSet.inter
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun N =>
          measurableSet_exists_config M (fun c => N ≤ c.pos j)
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun N =>
        measurableSet_exists_config M (fun c => N ≤ c.out.length)

private theorem measurable_ratio {b : ℕ} (M : Transducer b 2) :
    Measurable (fun p : StreamPair b => M.ratio Nat.two_pos (input2 p.1 p.2)) := by
  let : MeasurableSpace (Option (Config M)) := ⊤
  have hmap : Measurable (fun o : Option (Config M) =>
      Option.elim o (0 : ℝ≥0∞) (fun c => M.ratioAt c Nat.two_pos)) :=
    measurable_from_top
  have hterm : ∀ t : ℕ, Measurable (fun p : StreamPair b =>
      Option.elim (M.config (input2 p.1 p.2) t) (0 : ℝ≥0∞)
        (fun c => M.ratioAt c Nat.two_pos)) :=
    fun t => hmap.comp (measurable_config M t)
  have heq : (fun p : StreamPair b => M.ratio Nat.two_pos (input2 p.1 p.2)) =
      fun p => liminf (fun t => Option.elim (M.config (input2 p.1 p.2) t)
        (0 : ℝ≥0∞) (fun c => M.ratioAt c Nat.two_pos)) atTop := by
    funext p
    unfold Transducer.ratio
    congr 1
    funext t
    cases h : M.config (input2 p.1 p.2) t <;> rfl
  rw [heq]
  exact Measurable.liminf hterm

private theorem measurableSet_ratio_lt_one {b : ℕ} (M : Transducer b 2) :
    MeasurableSet
      {p : StreamPair b | M.ratio Nat.two_pos (input2 p.1 p.2) < (1 : ℝ≥0∞)} :=
  (measurable_ratio M) measurableSet_Iio

private theorem rhoCond_lt_one_iff {b : ℕ} (x y : ℕ → Fin b) :
    rhoCond x y < (1 : ℝ≥0∞) ↔
      ∃ M : Transducer b 2, ∃ _ : Compressor M,
        ∃ _ : M.Accepts (input2 x y),
          M.ratio Nat.two_pos (input2 x y) < (1 : ℝ≥0∞) := by
  unfold rhoCond
  simp only [iInf_lt_iff]

/-- The set of pairs of streams on which some compressor accepts with ratio below one is
measurable (equivalently, it is the strict sublevel set of the conditional compression ratio). -/
theorem measurableSet_rhoCond_lt_one {b : ℕ} :
    MeasurableSet
      {p : (ℕ → Fin b) × (ℕ → Fin b) | rhoCond p.1 p.2 < (1 : ℝ≥0∞)} := by
  classical
  let : Countable (Transducer b 2) := countable_transducer b 2
  have hset :
      {p : StreamPair b | rhoCond p.1 p.2 < (1 : ℝ≥0∞)} =
        ⋃ M : {M : Transducer b 2 // Compressor M},
          {p : StreamPair b |
            M.val.Accepts (input2 p.1 p.2) ∧
              M.val.ratio Nat.two_pos (input2 p.1 p.2) < (1 : ℝ≥0∞)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      rcases (rhoCond_lt_one_iff p.1 p.2).mp hp with ⟨M, hM, hA, hR⟩
      exact ⟨⟨M, hM⟩, hA, hR⟩
    · rintro ⟨⟨M, hM⟩, hA, hR⟩
      exact (rhoCond_lt_one_iff p.1 p.2).mpr ⟨M, hM, hA, hR⟩
  rw [hset]
  exact MeasurableSet.iUnion fun M =>
    (measurableSet_accepts M.val).inter (measurableSet_ratio_lt_one M.val)


end Agafonov.Becher
