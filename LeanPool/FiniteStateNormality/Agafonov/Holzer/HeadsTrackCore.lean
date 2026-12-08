/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackMachine
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformStatement
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LemmaTwelveRouting
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-!
# Heads to logspace: the numeric track machine of a head machine

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Definition of the
registers (head positions, temporary, counter, clock), the labels and the
operation table of the numeric track machine that simulates a Holzer head
machine, together with its determinism.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

/-- Finite enumeration of the possible directions of an input head. -/
local instance : Fintype HolzerDir := derive_fintype% HolzerDir

/-- The register set for Hartmanis' forward simulation
(Holzer, Theorem 6). -/
inductive HeadsRegister (k q : ℕ)
  | pos (i : Fin k)
  | temp
  | count
  | clk (j : Fin (k + q))
  deriving DecidableEq, Fintype

/-- A finite buffered input view; the conversion to Holzer's marked
alphabet is made before computing the enabled actions. -/
abbrev HeadsView (k : ℕ) := Fin k → InputSymbol

/-- Convert an input symbol to the corresponding marked tape letter. -/
def headsMark : InputSymbol → HolzerTapeSym Bool
  | .leftEnd => .left
  | .rightEnd => .right
  | .bit b => .letter b

/-- Recover the input symbol represented by a marked tape letter. -/
def headsUnmark : HolzerTapeSym Bool → InputSymbol
  | .left => .leftEnd
  | .right => .rightEnd
  | .letter b => .bit b

/-- The extra cursor value is a phase terminator, not a register. -/
def headsCursor (m : ℕ) : Fin (m + 1) := ⟨0, Nat.succ_pos _⟩

/-- Successor index in the interval with one more position. -/
def headsAdvance {m : ℕ} (i : Fin m) : Fin (m + 1) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Control phases for the bounded track simulation of a multihead machine. -/
inductive HeadsLabel (k q : ℕ)
  | lengthScan
  | countInc
  | countGrow
  | rewind
  | initPos (j : Fin (k + 1))
  | ready (s : Fin q)
  | readPos (s : Fin q) (j : Fin (k + 1)) (v : HeadsView k)
  | readTest (s : Fin q) (i : Fin k) (v : HeadsView k)
  | readDec (s : Fin q) (i : Fin k) (v : HeadsView k)
  | readMove (s : Fin q) (i : Fin k) (v : HeadsView k)
  | readSample (s : Fin q) (i : Fin k) (v : HeadsView k)
  | readBack (s : Fin q) (i : Fin k) (v : HeadsView k)
  | dispatch (s : Fin q) (v : HeadsView k)
  | clock (s : Fin q) (v : HeadsView k) (j : Fin (k + q + 1))
  | select (s : Fin q) (v : HeadsView k)
  | moveHead (a : HolzerAction k q) (j : Fin (k + 1))
  | stop (b : Bool)
  deriving DecidableEq

instance (k q : ℕ) : Fintype (HeadsLabel k q) := by
  let e := proxy_equiv% (HeadsLabel k q)
  -- The proxy is a sum of the constructor argument types. Synthesize each summand separately.
  have sumFintype (α β : Type) (hα : Fintype α) (hβ : Fintype β) : Fintype (α ⊕ β) := by
    letI := hα
    letI := hβ
    infer_instance
  letI : Fintype (HeadsLabel.proxyType k q) := by
    repeat' first | apply sumFintype | infer_instance
  exact Fintype.ofEquiv _ e

/-- Configuration of the track machine simulating the input heads. -/
abbrev HeadsConfig (k q : ℕ) :=
  TrackConfig (HeadsRegister k q) (HeadsLabel k q)

/-- Transition to a phase label without changing the stored registers. -/
def headsJump {k q : ℕ} (l : HeadsLabel k q) :
    TrackOp (HeadsRegister k q) (HeadsLabel k q) :=
  .sense (fun _ => (.stay, l))

/-- Instructions available in a state at the currently observed tape symbols. -/
def headsEnabled {k q : ℕ} (M : HolzerMachine Bool k q)
    (s : Fin q) (v : HeadsView k) : Finset (HolzerAction k q) :=
  by
    classical
    exact (M.instruction s (fun i => headsMark (v i))).filter
      (fun a => HolzerLegal (fun i => headsMark (v i)) a.2)

theorem headsEnabled_mem {k q : ℕ} (M : HolzerMachine Bool k q)
    (s : Fin q) (v : HeadsView k) (a : HolzerAction k q) :
    a ∈ headsEnabled M s v ↔
      HolzerEnabled M.instruction s (fun i => headsMark (v i)) a := by
  classical
  simp only [headsEnabled, Finset.mem_filter, HolzerEnabled]

/-- The input-independent instruction table. The only choice
operation is the image of the filtered source action set. All
jumps are deterministic senses with a stationary input move. -/
def headsTrackOp {k q : ℕ} (M : HolzerMachine Bool k q) :
    HeadsLabel k q → TrackOp (HeadsRegister k q) (HeadsLabel k q)
  | .lengthScan => .sense (fun
      | .rightEnd => (.stay, .rewind)
      | _ => (.right, .countInc))
  | .countInc => .inc .count (fun b => if b then .countGrow else .lengthScan)
  | .countGrow => .extend .count .lengthScan
  | .rewind => .sense (fun
      | .leftEnd => (.stay, .initPos (headsCursor k))
      | _ => (.left, .rewind))
  | .initPos j =>
      if h : j.val < k then
        let i : Fin k := ⟨j.val, h⟩
        .inc (.pos i) (fun _ => .initPos (headsAdvance i))
      else headsJump (.ready M.start)
  | .ready s => headsJump (.readPos s (headsCursor k) (fun _ => .leftEnd))
  | .readPos s j v =>
      if h : j.val < k then
        let i : Fin k := ⟨j.val, h⟩
        .copy (.pos i) .temp (.readTest s i v)
      else headsJump (.dispatch s v)
  | .readTest s i v => .isZero .temp
      (fun b => if b then .readSample s i v else .readDec s i v)
  | .readDec s i v => .dec .temp (fun _ => .readMove s i v)
  | .readMove s i v => .sense (fun _ => (.right, .readTest s i v))
  | .readSample s i v =>
      .sense (fun b => (.stay, .readBack s i (Function.update v i b)))
  | .readBack s i v => .sense (fun
      | .leftEnd => (.stay, .readPos s (headsAdvance i) v)
      | _ => (.left, .readBack s i v))
  | .dispatch s v =>
      if (headsEnabled M s v).Nonempty then
        headsJump (.clock s v (headsCursor (k + q)))
      else headsJump (.stop (decide (s ∈ M.final)))
  | .clock s v j =>
      if h : j.val < k + q then
        let i : Fin (k + q) := ⟨j.val, h⟩
        .inc (.clk i) (fun b =>
          if b then .clock s v (headsAdvance i) else .select s v)
      else headsJump (.stop false)
  | .select s v => .choose ((headsEnabled M s v).image
      (fun a => .moveHead a (headsCursor k)))
  | .moveHead a j =>
      if h : j.val < k then
        let i : Fin k := ⟨j.val, h⟩
        let l : HeadsLabel k q := .moveHead a (headsAdvance i)
        match a.2 i with
        | .left => .dec (.pos i) (fun _ => l)
        | .right => .inc (.pos i) (fun _ => l)
        | .stay => headsJump l
      else headsJump (.ready a.1)
  | .stop b => .halt b

/-- Track machine implementing the multihead transition rules. -/
def headsTrackMachine {k q : ℕ} (M : HolzerMachine Bool k q) :
    TrackMachine (HeadsRegister k q) (HeadsLabel k q) :=
  ⟨.lengthScan, headsTrackOp M⟩

theorem headsTrack_det {k q : ℕ} (M : HolzerMachine Bool k q)
    (hM : HolzerDeterministic M.instruction) :
    (headsTrackMachine M).Deterministic := by
  classical
  intro l S h
  change headsTrackOp M l = .choose S at h
  cases l with
  | select s v =>
      change TrackOp.choose ((headsEnabled M s v).image
        (fun a => HeadsLabel.moveHead a (headsCursor k))) = .choose S at h
      have he := TrackOp.choose.inj h
      rw [← he]
      apply Finset.card_image_le.trans
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hM s (fun i => headsMark (v i)) a b
        ((headsEnabled_mem M s v a).mp ha) ((headsEnabled_mem M s v b).mp hb)
  | initPos j =>
      by_cases hj : j.val < k <;> simp [headsTrackOp, headsJump, hj] at h
  | readPos s j v =>
      by_cases hj : j.val < k <;> simp [headsTrackOp, headsJump, hj] at h
  | dispatch s v =>
      by_cases he : (headsEnabled M s v).Nonempty <;>
        simp [headsTrackOp, headsJump, he] at h
  | clock s v j =>
      by_cases hj : j.val < k + q <;> simp [headsTrackOp, headsJump, hj] at h
  | moveHead a j =>
      by_cases hj : j.val < k
      · simp only [headsTrackOp, dite_eq_left hj] at h
        cases hd : a.2 ⟨j.val, hj⟩ <;> simp [hd, headsJump] at h
      · simp [headsTrackOp, headsJump, hj] at h
  | _ => simp [headsTrackOp, headsJump] at h

/-- The common bit width, including the input of length zero. -/
def headsWidth (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

/-- Common radix of the simulated clock digits at the given input length. -/
def headsRadix (n : ℕ) : ℕ := 2 ^ headsWidth n

/-- Number of clock values available to the bounded simulation. -/
def headsCapacity (k q n : ℕ) : ℕ := headsRadix n ^ (k + q)

theorem headsWidth_pos (n : ℕ) : 0 < headsWidth n := Nat.succ_pos _

theorem headsRadix_bound (n : ℕ) : n + 2 ≤ headsRadix n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 1)
  exact h

theorem headsWidth_space (n : ℕ) : headsWidth n + 2 ≤ 4 * logBound n := by
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) :=
    Nat.log_mono_right (by omega)
  have hpos : 0 < Nat.log 2 (n + 2) :=
    Nat.log_pos (by decide) (by omega)
  unfold headsWidth logBound
  omega

theorem headsCapacity_bound (k q n : ℕ) :
    q * (n + 2) ^ k ≤ headsCapacity k q n := by
  have hb := headsRadix_bound n
  have hq : q ≤ headsRadix n ^ q := by
    have hbase : 2 ≤ headsRadix n := by omega
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hbase q)
  unfold headsCapacity
  rw [pow_add, Nat.mul_comm (headsRadix n ^ k)]
  exact Nat.mul_le_mul hq (Nat.pow_le_pow_left hb k)

/-- Uniformity removes the absolute time argument from local steps. -/
theorem heads_uniform_step {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (t : ℕ) (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerUniformExecution M) w t c d ↔
      ∃ a, HolzerLocalStep M.instruction w c a d := by
  constructor
  · rintro ⟨a, δ, hδ, ha⟩
    change some M.instruction = some δ at hδ
    have he := Option.some.inj hδ
    subst δ
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, M.instruction, rfl, ha⟩

theorem heads_uniform_retime {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (t u : ℕ) (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerUniformExecution M) w t c d ↔
      HolzerStep (HolzerUniformExecution M) w u c d :=
  (heads_uniform_step M w t c d).trans (heads_uniform_step M w u c d).symm

theorem heads_uniform_blocked {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length) :
    HolzerBlocked (HolzerUniformExecution M) w t c ↔
      ¬ ∃ a, HolzerEnabled M.instruction c.state (HolzerObserve w c) a := by
  constructor
  · intro h
    rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := HolzerLocalStep_exists M.instruction w c a ha
    exact h d ((heads_uniform_step M w t c d).mpr ⟨a, hd⟩)
  · intro h d hd
    obtain ⟨a, ha⟩ := (heads_uniform_step M w t c d).mp hd
    exact h ⟨a, ha.1⟩

private theorem heads_shortest_prefix {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerUniformExecution M) w t c)
    (hm : ∀ s, HolzerRun (HolzerUniformExecution M) w s c → t ≤ s) :
    ∀ i ≤ t, ∃ d : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w i d ∧
      ∀ s, HolzerRun (HolzerUniformExecution M) w s d → i ≤ s := by
  induction t generalizing c with
  | zero =>
      intro i hi
      have he : i = 0 := by omega
      subst i
      exact ⟨c, hr, hm⟩
  | succ t ih =>
      intro i hi
      by_cases he : i = t + 1
      · subst i
        exact ⟨c, hr, hm⟩
      · obtain ⟨p, hp, hs⟩ := hr
        have hmin (s : ℕ) (h : HolzerRun (HolzerUniformExecution M) w s p) :
            t ≤ s := by
          have hrun : HolzerRun (HolzerUniformExecution M) w (s + 1) c :=
            ⟨p, h, (heads_uniform_retime M w t s p c).mp hs⟩
          have hh := hm (s + 1) hrun
          omega
        exact ih p hp hmin i (by omega)

/-- A shortest path has no repeated configurations. The counting
type is the repository's ProgramSlot, rather than a new encoding. -/
theorem heads_run_short {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (c : HolzerConfig k q w.length)
    (hex : ∃ t, HolzerRun (HolzerUniformExecution M) w t c) :
    ∃ t < q * (w.length + 2) ^ k,
      HolzerRun (HolzerUniformExecution M) w t c := by
  classical
  let t := Nat.find hex
  have hr : HolzerRun (HolzerUniformExecution M) w t c := Nat.find_spec hex
  have hm (s : ℕ) (hs : HolzerRun (HolzerUniformExecution M) w s c) : t ≤ s :=
    Nat.find_min' hex hs
  have hprefix (i : Fin (t + 1)) :
      ∃ d : HolzerConfig k q w.length,
        HolzerRun (HolzerUniformExecution M) w i.val d ∧
        ∀ s, HolzerRun (HolzerUniformExecution M) w s d → i.val ≤ s :=
    heads_shortest_prefix M w t c hr hm i.val (by have h := i.isLt; omega)
  let f : Fin (t + 1) → HolzerConfig k q w.length :=
    fun i => Classical.choose (hprefix i)
  have hf (i : Fin (t + 1)) :
      HolzerRun (HolzerUniformExecution M) w i.val (f i) ∧
      ∀ s, HolzerRun (HolzerUniformExecution M) w s (f i) → i.val ≤ s :=
    Classical.choose_spec (hprefix i)
  have hinj : Function.Injective (fun i : Fin (t + 1) => programSlot (f i)) := by
    intro i j hij
    have he : f i = f j := (programSlotEquiv k q w.length).injective hij
    apply Fin.ext
    apply le_antisymm
    · apply (hf i).2 j.val
      rw [he]
      exact (hf j).1
    · apply (hf j).2 i.val
      rw [← he]
      exact (hf i).1
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, programSlot_card] at hc
  exact ⟨t, by omega, hr⟩

theorem heads_accepts_short {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (h : HolzerUniformAccepts M w) :
    ∃ t < q * (w.length + 2) ^ k, ∃ c : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w t c ∧
      HolzerBlocked (HolzerUniformExecution M) w t c ∧ c.state ∈ M.final := by
  obtain ⟨u, c, ⟨hr, hb⟩, hf⟩ := h
  obtain ⟨t, ht, hrun⟩ := heads_run_short M w c ⟨u, hr⟩
  exact ⟨t, ht, c, hrun, (heads_uniform_blocked M w t c).mpr
    ((heads_uniform_blocked M w u c).mp hb), hf⟩


end

end Agafonov.Holzer.Logspace
