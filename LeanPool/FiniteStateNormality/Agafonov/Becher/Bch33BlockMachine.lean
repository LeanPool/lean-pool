/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Agafonov/Becher/Bch33BlockMachine.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Stream
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

/-!
# Synchronous block-code transducers

Becher, Carton and Heiber, *Finite-state independence*,
Theory Comput. Syst. 62 (2018), Sections 3.3 and 4.2.

All tapes advance synchronously; the finite control remembers the
current block and emits its code at the block boundary. Decoding with
a fixed oracle uses the prefix code associated to each successive
oracle block, rather than requiring a prefix code on all pairs.
-/

@[expose] public section



namespace Agafonov.Becher

open scoped ENNReal

/-- The aligned block number j of length k of a stream. -/
def blockAt {b : ℕ} (k : ℕ) (x : ℕ → Fin b) (j : ℕ) : Fin k → Fin b :=
  fun i => x (j * k + i.val)

/-- The output after t steps: the code words of the first t / k complete blocks. -/
def blockOut {b ℓ : ℕ} (k : ℕ) (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) : List (Fin b) :=
  (List.range (t / k)).flatMap (fun j => code (fun l => blockAt k (x l) j))

private theorem blockTime_split (k t : ℕ) :
    t / k * k + t % k = t := by
  rw [Nat.mul_comm (t / k) k, Nat.div_add_mod]

private theorem blockClock_continue (k t : ℕ) (hk : 1 ≤ k)
    (h : t % k + 1 < k) :
    (t+1)/k = t/k ∧ (t+1)%k = t%k+1 := by
  have ht : t % k + 1 + t / k * k = t+1 := by
    calc
      _ = (t / k * k + t % k) + 1 := by omega
      _ = _ := by rw [blockTime_split]
  constructor
  · calc
      (t+1)/k = (t%k+1+t/k*k)/k := congrArg (fun n : ℕ => n/k) ht.symm
      _ = t/k := by
        rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt h, Nat.zero_add]
  · calc
      (t+1)%k = (t%k+1+t/k*k)%k := congrArg (fun n : ℕ => n%k) ht.symm
      _ = t%k+1 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem blockClock_carry (k t : ℕ) (hk : 1 ≤ k)
    (h : t % k + 1 = k) :
    (t+1)/k = t/k+1 ∧ (t+1)%k = 0 := by
  have ht : (t/k+1)*k = t+1 := by
    calc
      _ = t/k*k+k := Nat.succ_mul _ _
      _ = t/k*k+(t%k+1) := congrArg (fun n : ℕ => t/k*k+n) h.symm
      _ = _ := by rw [← Nat.add_assoc, blockTime_split]
  constructor
  · rw [← ht, Nat.mul_div_cancel _ hk]
  · rw [← ht, Nat.mul_mod_left]

/-- Realize a finite total synchronous control using numbered states. -/
noncomputable def synchronousMachine {b ℓ : ℕ} {S : Type} [Fintype S]
    (hℓ : 1 ≤ ℓ) (s : S) (f : S → (Fin ℓ → Fin b) → S × List (Fin b)) :
    Transducer b ℓ where
  size := Fintype.card S
  start := Fintype.equivFin S s
  mask := fun _ => Finset.univ
  step := fun p a =>
    let r := f ((Fintype.equivFin S).symm p) (fun l => a ⟨l,Finset.mem_univ l⟩)
    some (Fintype.equivFin S r.1,r.2)
  mask_nonempty := fun _ _ _ => ⟨⟨0,hℓ⟩,Finset.mem_univ _⟩

private noncomputable def synchronousConfig {b ℓ : ℕ} {S : Type} [Fintype S]
    (hℓ : 1 ≤ ℓ) (s : S) (f : S → (Fin ℓ → Fin b) → S × List (Fin b))
    (p : S) (t : ℕ) (w : List (Fin b)) : Config (synchronousMachine hℓ s f) :=
  ⟨Fintype.equivFin S p,fun _ => t,w⟩

private theorem synchronous_next {b ℓ : ℕ} {S : Type} [Fintype S]
    (hℓ : 1 ≤ ℓ) (s : S) (f : S → (Fin ℓ → Fin b) → S × List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) (w : List (Fin b))
    (p p' : S) (v : List (Fin b)) (he : f p (fun l => x l t) = (p', v)) :
    (synchronousMachine hℓ s f).next x (synchronousConfig hℓ s f p t w) =
      some (synchronousConfig hℓ s f p' (t+1) (w++v)) := by
  simp only [Transducer.next,synchronousConfig,synchronousMachine,Equiv.symm_apply_apply,
    he,Option.map_some,Finset.mem_univ,ite_true]

/-- Current position and buffered letters in an aligned block. -/
abbrev BlockControl (b ℓ k : ℕ) :=
  Fin k × (Fin ℓ → Fin k → Fin b)

/-- Initial block control with all buffer entries set to zero. -/
def blockZero {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    BlockControl b ℓ k :=
  (⟨0,hk⟩,fun _ _ => ⟨0,hb⟩)

/-- Write one column of simultaneous tape reads into the block buffers. -/
def blockWrite {b ℓ k : ℕ} (s : BlockControl b ℓ k) (a : Fin ℓ → Fin b) :
    Fin ℓ → Fin k → Fin b :=
  fun l i => if i.val = s.1.val then a l else s.2 l i

/-- Fill the next column and emit the code at a block boundary. -/
def blockStep {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (s : BlockControl b ℓ k) (a : Fin ℓ → Fin b) :
    BlockControl b ℓ k × List (Fin b) :=
  if h : s.1.val+1 < k then
    ((⟨s.1.val+1,h⟩,blockWrite s a),[])
  else
    (blockZero k hb hk,code (blockWrite s a))

/-- The block transducer: the control stores the number of letters read in the current
block (below k) and the letters read so far from every tape (a finite control: use
Fintype.equivFin of a finite type to name its states); every tape is read at every
step (mask = Finset.univ); after the k-th letter of the block it outputs the code word of
the block tuple and resets, otherwise it outputs the empty list. -/
noncomputable def blockTransducer {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b)) : Transducer b ℓ :=
  synchronousMachine hℓ (blockZero k hb hk) (blockStep k hb hk code)

/-- Canonical contents of the unfinished block, with zero letters
in every slot which has not yet been read. -/
private def blockStateAt {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) : BlockControl b ℓ k :=
  (⟨t%k,Nat.mod_lt t hk⟩,fun l i =>
    if i.val < t%k then blockAt k (x l) (t/k) i else ⟨0,hb⟩)

private theorem blockState_zero {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (x : Fin ℓ → ℕ → Fin b) :
    blockStateAt k hb hk x 0 = blockZero k hb hk := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.zero_mod k
  · funext l i
    change (if i.val < 0%k then blockAt k (x l) (0/k) i else ⟨0,hb⟩) = ⟨0,hb⟩
    rw [Nat.zero_mod,ite_eq_right (Nat.not_lt_zero _)]

private theorem blockWrite_at {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) :
    blockWrite (blockStateAt k hb hk x t) (fun l => x l t) =
      fun l i => if i.val < t%k+1 then blockAt k (x l) (t/k) i else ⟨0,hb⟩ := by
  funext l i
  change (if i.val = t%k then x l t else
      if i.val < t%k then x l (t/k*k+i.val) else ⟨0,hb⟩) =
    if i.val < t%k+1 then x l (t/k*k+i.val) else ⟨0,hb⟩
  by_cases he : i.val = t%k
  · have hi : i.val < t%k+1 := by omega
    rw [ite_eq_left he,ite_eq_left hi,he,blockTime_split]
  · rw [ite_eq_right he]
    by_cases hi : i.val < t%k
    · have hi' : i.val < t%k+1 := by omega
      rw [ite_eq_left hi,ite_eq_left hi']
    · have hi' : ¬ i.val < t%k+1 := by omega
      rw [ite_eq_right hi,ite_eq_right hi']

private theorem blockStep_continue {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) (h : t % k + 1 < k) :
    blockStep k hb hk code (blockStateAt k hb hk x t) (fun l => x l t) =
      (blockStateAt k hb hk x (t+1),[]) := by
  have hd := blockClock_continue k t hk h
  unfold blockStep
  rw [dite_eq_left (show (blockStateAt k hb hk x t).1.val+1 < k from h)]
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      exact hd.2.symm
    · change blockWrite (blockStateAt k hb hk x t) (fun l => x l t) =
        (blockStateAt k hb hk x (t+1)).2
      rw [blockWrite_at]
      funext l i
      change (if i.val < t%k+1 then blockAt k (x l) (t/k) i else ⟨0,hb⟩) =
        if i.val < (t+1)%k then blockAt k (x l) ((t+1)/k) i else ⟨0,hb⟩
      rw [hd.1,hd.2]
  · rfl

private theorem blockStep_carry {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) (h : t % k + 1 = k) :
    blockStep k hb hk code (blockStateAt k hb hk x t) (fun l => x l t) =
      (blockStateAt k hb hk x (t+1),code (fun l => blockAt k (x l) (t/k))) := by
  have hd := blockClock_carry k t hk h
  have hnot : ¬ t%k+1 < k := by omega
  unfold blockStep
  rw [dite_eq_right (show ¬ (blockStateAt k hb hk x t).1.val+1 < k from hnot)]
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      exact hd.2.symm
    · funext l i
      change (⟨0,hb⟩ : Fin b) =
        if i.val < (t+1)%k then blockAt k (x l) ((t+1)/k) i else ⟨0,hb⟩
      rw [hd.2,ite_eq_right (Nat.not_lt_zero _)]
  · change code (blockWrite (blockStateAt k hb hk x t) (fun l => x l t)) =
      code (fun l => blockAt k (x l) (t/k))
    apply congrArg code
    rw [blockWrite_at]
    funext l i
    have hi : i.val < t%k+1 := by rw [h]; exact i.isLt
    rw [ite_eq_left hi]

private theorem blockOut_continue {b ℓ : ℕ} (k : ℕ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) (h : (t + 1) / k = t / k) :
    blockOut k code x (t+1) = blockOut k code x t := by
  unfold blockOut
  rw [h]

private theorem blockOut_carry {b ℓ : ℕ} (k : ℕ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) (h : (t + 1) / k = t / k + 1) :
    blockOut k code x (t+1) =
      blockOut k code x t ++ code (fun l => blockAt k (x l) (t/k)) := by
  unfold blockOut
  rw [h,List.range_succ,List.flatMap_append,List.flatMap_singleton]

private noncomputable def blockConfig {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) : Config (blockTransducer k hb hk hℓ code) :=
  synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
    (blockStateAt k hb hk x t) t (blockOut k code x t)

private theorem blockConfig_exact {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (t : ℕ) :
    (blockTransducer k hb hk hℓ code).config x t =
      some (blockConfig k hb hk hℓ code x t) := by
  induction t with
  | zero =>
      have ho : blockOut k code x 0 = [] := by
        simp [blockOut]
      change some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
          (blockZero k hb hk) 0 []) =
        some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
          (blockStateAt k hb hk x 0) 0 (blockOut k code x 0))
      rw [blockState_zero,ho]
  | succ t ih =>
      rw [Transducer.config,ih,Option.bind_some]
      have hlt : t%k < k := Nat.mod_lt t hk
      by_cases h : t%k+1 < k
      · have ho := blockOut_continue k code x t (blockClock_continue k t hk h).1
        calc
          _ = some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
              (blockStateAt k hb hk x (t+1)) (t+1) (blockOut k code x t ++ [])) :=
            synchronous_next hℓ (blockZero k hb hk) (blockStep k hb hk code) x t
              (blockOut k code x t) _ _ [] (blockStep_continue k hb hk code x t h)
          _ = _ := by
            change some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
                (blockStateAt k hb hk x (t+1)) (t+1) (blockOut k code x t ++ [])) =
              some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
                (blockStateAt k hb hk x (t+1)) (t+1) (blockOut k code x (t+1)))
            rw [List.append_nil,ho]
      · have he : t%k+1 = k := by omega
        have ho := blockOut_carry k code x t (blockClock_carry k t hk he).1
        calc
          _ = some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
              (blockStateAt k hb hk x (t+1)) (t+1)
              (blockOut k code x t ++ code (fun l => blockAt k (x l) (t/k)))) :=
            synchronous_next hℓ (blockZero k hb hk) (blockStep k hb hk code) x t
              (blockOut k code x t) _ _ _ (blockStep_carry k hb hk code x t he)
          _ = _ := by
            change some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
                (blockStateAt k hb hk x (t+1)) (t+1)
                (blockOut k code x t ++ code (fun l => blockAt k (x l) (t/k)))) =
              some (synchronousConfig hℓ (blockZero k hb hk) (blockStep k hb hk code)
                (blockStateAt k hb hk x (t+1)) (t+1) (blockOut k code x (t+1)))
            rw [ho]

/-- The exact run: after t steps all cursors are at t and the output is blockOut. -/
theorem blockTransducer_config {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b)) (x : Fin ℓ → ℕ → Fin b) (t : ℕ) :
    ∃ c, (blockTransducer k hb hk hℓ code).config x t = some c ∧ (∀ l, c.pos l = t) ∧
      c.out = blockOut k code x t :=
  ⟨blockConfig k hb hk hℓ code x t,blockConfig_exact k hb hk hℓ code x t,fun _ => rfl,rfl⟩

private theorem range_flatMap_length_ge {β : Type*} (f : ℕ → List β)
    (hne : ∀ j, f j ≠ []) (n : ℕ) :
    n ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
      have hpos := List.length_pos_iff.mpr (hne n)
      omega

private theorem blockOut_length_ge {b ℓ : ℕ} (k : ℕ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (hne : ∀ u, code u ≠ []) (x : Fin ℓ → ℕ → Fin b) (t : ℕ) :
    t/k ≤ (blockOut k code x t).length :=
  range_flatMap_length_ge (fun j => code (fun l => blockAt k (x l) j))
    (fun _ => hne _) (t/k)

/-- If every code word is nonempty, the machine accepts every input tuple. -/
theorem blockTransducer_accepts {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b)) (hne : ∀ u, code u ≠ [])
    (x : Fin ℓ → ℕ → Fin b) : (blockTransducer k hb hk hℓ code).Accepts x := by
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [blockConfig_exact k hb hk hℓ code x t]
    rfl
  · intro j N
    obtain ⟨c,hc,hpos,_⟩ := blockTransducer_config k hb hk hℓ code x N
    exact ⟨N,c,hc,(hpos j).symm.le⟩
  · intro N
    obtain ⟨c,hc,_,ho⟩ := blockTransducer_config k hb hk hℓ code x (N*k)
    refine ⟨N*k,c,hc,?_⟩
    have H := blockOut_length_ge k code hne x (N*k)
    rw [Nat.mul_div_cancel N hk] at H
    rw [ho]
    exact H

/-- The ratio is the liminf of the output length over the time. -/
theorem blockTransducer_ratio {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b)) (x : Fin ℓ → ℕ → Fin b) :
    (blockTransducer k hb hk hℓ code).ratio hℓ x =
      Filter.liminf (fun t : ℕ => if t = 0 then (0 : ℝ≥0∞)
        else ((blockOut k code x t).length : ℝ≥0∞) / (t : ℝ≥0∞)) Filter.atTop := by
  unfold Transducer.ratio
  apply Filter.liminf_congr
  apply Filter.Eventually.of_forall
  intro t
  obtain ⟨c,hc,hpos,ho⟩ := blockTransducer_config k hb hk hℓ code x t
  rw [hc]
  change (if c.pos ⟨0,hℓ⟩ = 0 then (0 : ℝ≥0∞)
    else (c.out.length : ℝ≥0∞)/(c.pos ⟨0,hℓ⟩ : ℝ≥0∞)) = _
  rw [hpos ⟨0,hℓ⟩,ho]

private theorem blockOut_computes_prefix {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x : Fin ℓ → ℕ → Fin b) (y : ℕ → Fin b)
    (hx : (blockTransducer k hb hk hℓ code).Computes x y) (t : ℕ) :
    blockOut k code x t = prefixList y (blockOut k code x t).length := by
  obtain ⟨c,hc,_,ho⟩ := blockTransducer_config k hb hk hℓ code x t
  have H := hx.2 t c hc
  rw [ho] at H
  exact H

private theorem prefixList_mono_length {β : Type*} (y : ℕ → β) {m n : ℕ}
    (h : m ≤ n) : (prefixList y m).IsPrefix (prefixList y n) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,prefix_add]
  exact List.prefix_append _ _

private theorem stream_prefix_comparable {β : Type*} (y : ℕ → β) (u v : List β)
    (hu : u = prefixList y u.length) (hv : v = prefixList y v.length) :
    u.IsPrefix v ∨ v.IsPrefix u := by
  rcases le_total u.length v.length with h | h
  · left
    have H := prefixList_mono_length y h
    rw [← hu,← hv] at H
    exact H
  · right
    have H := prefixList_mono_length y h
    rw [← hv,← hu] at H
    exact H

private theorem blockOut_comparable {b ℓ : ℕ} (k : ℕ) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (code : (Fin ℓ → Fin k → Fin b) → List (Fin b))
    (x x' : Fin ℓ → ℕ → Fin b) (y : ℕ → Fin b)
    (hx : (blockTransducer k hb hk hℓ code).Computes x y)
    (hx' : (blockTransducer k hb hk hℓ code).Computes x' y) (t : ℕ) :
    (blockOut k code x t).IsPrefix (blockOut k code x' t) ∨
      (blockOut k code x' t).IsPrefix (blockOut k code x t) :=
  stream_prefix_comparable y _ _
    (blockOut_computes_prefix k hb hk hℓ code x y hx t)
    (blockOut_computes_prefix k hb hk hℓ code x' y hx' t)

/-- Concatenation with a possibly different code at each block. -/
private def codedBlocks {b : ℕ} {U : Type*} (f : ℕ → U → List (Fin b))
    (a : ℕ → U) (n : ℕ) : List (Fin b) :=
  (List.range n).flatMap (fun j => f j (a j))

private theorem codedBlocks_succ {b : ℕ} {U : Type*} (f : ℕ → U → List (Fin b))
    (a : ℕ → U) (n : ℕ) :
    codedBlocks f a (n+1) = codedBlocks f a n ++ f n (a n) := by
  unfold codedBlocks
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]

private theorem prefixCode_letter_eq {b : ℕ} {U : Type*} (f : U → List (Fin b))
    (hp : PrefixFree f) (hne : ∀ a, f a ≠ []) {u v : U}
    (h : (f u).IsPrefix (f v)) : u = v := by
  have H : ([u].flatMap f).IsPrefix ([v].flatMap f) := by
    simpa only [List.flatMap_singleton] using h
  exact List.singleton_prefix_cons_iff.mp (flatMap_cancel b f hp hne [u] [v] H)

/-- With a fixed code at each rank, comparable concatenations for
every common block cutoff determine every input block. -/
private theorem codedBlocks_decode {b : ℕ} {U : Type*} (f : ℕ → U → List (Fin b))
    (hp : ∀ j, PrefixFree (f j)) (hne : ∀ j u, f j u ≠ [])
    (a a' : ℕ → U)
    (hc : ∀ n, (codedBlocks f a n).IsPrefix (codedBlocks f a' n) ∨
      (codedBlocks f a' n).IsPrefix (codedBlocks f a n)) :
    a = a' := by
  have H : ∀ n, codedBlocks f a n = codedBlocks f a' n ∧ ∀ i < n, a i = a' i := by
    intro n
    induction n with
    | zero =>
        refine ⟨rfl,?_⟩
        intro i hi
        exact (Nat.not_lt_zero i hi).elim
    | succ n ih =>
        have hc' := hc (n+1)
        rw [codedBlocks_succ,codedBlocks_succ,ih.1] at hc'
        have he : a n = a' n := by
          rcases hc' with h | h
          · exact prefixCode_letter_eq (f n) (hp n) (hne n)
              ((List.prefix_append_right_inj (codedBlocks f a' n)).mp h)
          · exact (prefixCode_letter_eq (f n) (hp n) (hne n)
              ((List.prefix_append_right_inj (codedBlocks f a' n)).mp h)).symm
        refine ⟨?_,?_⟩
        · rw [codedBlocks_succ,codedBlocks_succ,ih.1,he]
        · intro i hi
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
          · rw [hi']
            exact he
          · exact ih.2 i hi'
  funext i
  exact (H (i+1)).2 i (Nat.lt_succ_self i)

private theorem blockAt_stream_eq {b : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (x x' : ℕ → Fin b) (h : blockAt k x = blockAt k x') : x = x' := by
  funext t
  have H := congrFun (congrFun h (t/k)) (⟨t%k,Nat.mod_lt t hk⟩ : Fin k)
  change x (t/k*k+t%k) = x' (t/k*k+t%k) at H
  rw [blockTime_split] at H
  exact H

/-- One input: a prefix-free code with nonempty words gives a one-to-one transducer. -/
theorem blockTransducer_oneToOne {b : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (code : (Fin 1 → Fin k → Fin b) → List (Fin b)) (hp : PrefixFree code)
    (hne : ∀ u, code u ≠ []) : OneToOne (blockTransducer k hb hk Nat.one_pos code) := by
  intro x x' y hx hx'
  let f : ℕ → (Fin k → Fin b) → List (Fin b) := fun _ u => code (fun _ => u)
  have hf (j : ℕ) : PrefixFree (f j) := by
    intro u v huv H
    apply hp (fun _ => u) (fun _ => v) _ H
    intro he
    exact huv (congrFun he 0)
  have hne' (j : ℕ) (u : Fin k → Fin b) : f j u ≠ [] := hne _
  have hout (u : ℕ → Fin b) (n : ℕ) :
      blockOut k code (input1 u) (n*k) = codedBlocks f (blockAt k u) n := by
    unfold blockOut codedBlocks
    rw [Nat.mul_div_cancel n hk]
    rfl
  apply blockAt_stream_eq k hk
  apply codedBlocks_decode f hf hne'
  intro n
  have H := blockOut_comparable k hb hk Nat.one_pos code
    (input1 x) (input1 x') y hx hx' (n*k)
  rw [hout x n,hout x' n] at H
  exact H

private theorem inputPair_block {b : ℕ} (k : ℕ) (x y : ℕ → Fin b) (j : ℕ) :
    (fun l => blockAt k (input2 x y l) j) = ![blockAt k x j,blockAt k y j] := by
  funext l
  fin_cases l <;> rfl

/-- Two inputs: a code that is prefix-free in the first block for each fixed second block
gives a compressor (the oracle is the second tape). -/
theorem blockTransducer_compressor {b : ℕ} (k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (code : (Fin 2 → Fin k → Fin b) → List (Fin b))
    (hp : ∀ v : Fin k → Fin b, PrefixFree (fun u : Fin k → Fin b => code ![u, v]))
    (hne : ∀ u, code u ≠ []) : Compressor (blockTransducer k hb hk Nat.two_pos code) := by
  intro x x' y z hx hx'
  let f : ℕ → (Fin k → Fin b) → List (Fin b) :=
    fun j u => code ![u,blockAt k y j]
  have hf (j : ℕ) : PrefixFree (f j) := hp (blockAt k y j)
  have hne' (j : ℕ) (u : Fin k → Fin b) : f j u ≠ [] := hne _
  have hout (u : ℕ → Fin b) (n : ℕ) :
      blockOut k code (input2 u y) (n*k) = codedBlocks f (blockAt k u) n := by
    unfold blockOut codedBlocks
    rw [Nat.mul_div_cancel n hk]
    simp only [inputPair_block,f]
  apply blockAt_stream_eq k hk
  apply codedBlocks_decode f hf hne'
  intro n
  have H := blockOut_comparable k hb hk Nat.two_pos code
    (input2 x y) (input2 x' y) z hx hx' (n*k)
  rw [hout x n,hout x' n] at H
  exact H

end Agafonov.Becher
