/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot

/-! # Small copies, words and the four cases (Section 2 and 4.1 of the paper)

`TuningData` is an ABSTRACT interface: it records the facts (A), (B) the paper cites about
tuning maps; fact (C) is the class `TuningData.Quarter`. Nothing here proves that the actual
tuning maps satisfy it.
-/

@[expose] public section

open Set Filter Topology

namespace MLC

/-- The disjoint prime copies with continuous injective tuning maps and recorded periods. -/
structure TuningData where
  /-- prime small copies -/
  P : Type
  /-- The tuning map of each prime copy. -/
  τ : P → M → M
  cont : ∀ i, Continuous (τ i)
  inj : ∀ i, Function.Injective (τ i)
  /-- The return period of each prime copy. -/
  period : P → ℕ
  two_le_period : ∀ i, 2 ≤ period i
  /-- The predicate identifying the satellite copies. -/
  satellite : P → Prop
  /-- (A), for prime copies -/
  disj : ∀ i j, i ≠ j → Disjoint (range (τ i)) (range (τ j))

namespace TuningData
variable (T : TuningData)

/--
(C): `1/4` lies in no small copy. This is a statement of [Jas26a, proof of Lemma 5.1], NOT an
accepted fact, so it is no field of `TuningData`. The older top theorems take it as an instance
argument; `MLC.quarter_of_small` (`MLC/TopRest.lean`) proves it from ACCEPTED hypotheses of the
last top theorems.
-/
class Quarter : Prop where
  quarter_notMem : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4

lemma quarter_notMem [T.Quarter] : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4 := Quarter.quarter_notMem

/-- The tuning map of a word. -/
def comp : List T.P → M → M
  | [] => id
  | i :: w => T.τ i ∘ comp w

/-- The small copy with a given word (`M` itself for the empty word). -/
def copy (w : List T.P) : Set M := range (T.comp w)

lemma comp_append (v w : List T.P) : T.comp (v ++ w) = T.comp v ∘ T.comp w := by
  induction v with
  | nil => rfl
  | cons i v ih => simp [comp, ih, Function.comp_assoc]

lemma comp_injective (w : List T.P) : Function.Injective (T.comp w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons i w ih => exact (T.inj i).comp ih

lemma copy_append_subset (v w : List T.P) : T.copy (v ++ w) ⊆ T.copy v := by
  rw [copy, comp_append]; exact range_comp_subset_range _ _

/-- Lemma 2.1(a): the words of two copies containing `c` are comparable. -/
theorem prefix_or_prefix : ∀ {v w : List T.P} {c : M}, c ∈ T.copy v → c ∈ T.copy w →
    v <+: w ∨ w <+: v
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | i :: v, j :: w, c, ⟨x, hx⟩, ⟨y, hy⟩ => by
    have hij : i = j := by
      by_contra h
      exact Set.disjoint_left.1 (T.disj i j h) ⟨_, hx⟩ ⟨_, hy⟩
    subst hij
    have hxy : T.comp v x = T.comp w y := T.inj i (hx.trans hy.symm)
    rcases prefix_or_prefix (v := v) (w := w) ⟨x, rfl⟩ ⟨y, hxy.symm⟩ with h | h
    · exact Or.inl ((List.prefix_cons_inj i).2 h)
    · exact Or.inr ((List.prefix_cons_inj i).2 h)

/-- The first `n` letters of a sequence. -/
def pre (l : ℕ → T.P) (n : ℕ) : List T.P := (List.range n).map l

@[simp] lemma pre_length (l : ℕ → T.P) (n : ℕ) : (T.pre l n).length = n := by simp [pre]

lemma pre_add (l : ℕ → T.P) (m n : ℕ) :
    T.pre l (m + n) = T.pre l m ++ T.pre (fun k => l (m + k)) n := by
  simp [pre, List.range_add, Function.comp_def]

/-- `l` is the sequence of letters of the levels of `c`. -/
def Itin (c : M) (l : ℕ → T.P) : Prop := ∀ n, c ∈ T.copy (T.pre l n)

/-- `c` lies in infinitely many small copies. -/
def InfRen (c : M) : Prop := {w | c ∈ T.copy w}.Infinite

lemma InfRen.exists_long {c : M} (h : T.InfRen c) (n : ℕ) :
    ∃ w, c ∈ T.copy w ∧ n ≤ w.length := by
  by_contra hcon
  push Not at hcon
  refine h (Set.Finite.of_finite_image (f := List.length)
    ((Set.finite_lt_nat n).subset ?_) ?_)
  · rintro _ ⟨w, hw, rfl⟩; exact hcon w hw
  · intro v hv w hw hvw
    rcases T.prefix_or_prefix hv hw with h | h
    · exact h.eq_of_length hvw
    · exact (h.eq_of_length hvw.symm).symm

/-- An infinitely renormalizable parameter has a sequence of levels. -/
theorem InfRen.exists_itin {c : M} (h : T.InfRen c) : ∃ l, T.Itin c l := by
  choose W hW hlen using fun n => h.exists_long T (n + 1)
  refine ⟨fun n => (W n)[n]'(hlen n), fun n => ?_⟩
  have key : T.pre (fun n => (W n)[n]'(hlen n)) n <+: W n := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · have := hlen n; simp; omega
    · intro k hk hk'
      have hkn : k < n := by simpa using hk
      have h1 := hlen n
      have h2 := hlen k
      simp only [pre, List.getElem_map, List.getElem_range, List.getElem_take]
      rcases T.prefix_or_prefix (hW k) (hW n) with hp | hp
      · exact hp.getElem _
      · exact (hp.getElem _).symm
  obtain ⟨t, ht⟩ := key
  exact T.copy_append_subset _ t (ht ▸ hW n)

/-- First half of Lemma 4.1: `c` is the root of none of its levels. -/
theorem Itin.ne_root [T.Quarter] {c : M} {l : ℕ → T.P} (h : T.Itin c l) (n : ℕ) :
    c ≠ T.comp (T.pre l n) ⟨1 / 4, quarter_mem_M⟩ := by
  intro hc
  obtain ⟨x, hx⟩ := h (n + 1)
  rw [pre_add, comp_append] at hx
  have := T.comp_injective _ (hx.trans hc)
  exact T.quarter_notMem (l n) x (by simpa [pre, comp] using congrArg Subtype.val this)

/-- The period of the `n`-th level, `pₙ` (Lemma 2.1(c)). -/
def lvlPeriod (l : ℕ → T.P) (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, T.period (l k)

lemma lvlPeriod_succ (l : ℕ → T.P) (n : ℕ) :
    T.lvlPeriod l (n + 1) = T.lvlPeriod l n * T.period (l n) := Finset.prod_range_succ _ _

lemma lvlPeriod_lt (l : ℕ → T.P) (n : ℕ) : T.lvlPeriod l n < T.lvlPeriod l (n + 1) := by
  have h0 : 0 < T.lvlPeriod l n :=
    Finset.prod_pos fun k _ => by have := T.two_le_period (l k); omega
  have := T.two_le_period (l n)
  rw [lvlPeriod_succ]; nlinarith

/-- `R` (periods of all renormalizations) is of Feigenbaum type `b`: from 1 and from each period
the next one is at most `b` times larger. -/
def FeigType (R : Set ℕ) (b : ℕ) : Prop := ∀ m ∈ insert 1 R, ∃ m' ∈ R, m < m' ∧ m' ≤ b * m

/-- First claim of Lemma 4.2. -/
theorem feigType_of_bounded {l : ℕ → T.P} {R : Set ℕ} {b : ℕ}
    (hR : ∀ n, 1 ≤ n → T.lvlPeriod l n ∈ R) (hb : ∀ n, T.period (l n) ≤ b)
    (hpos : ∀ m ∈ R, 1 ≤ m) : FeigType R b :=
  by
  intro m hm
  have hm1 : 1 ≤ m := by rcases hm with rfl | hm; exacts [le_rfl, hpos m hm]
  have hmono : StrictMono (T.lvlPeriod l) := strictMono_nat_of_lt_succ (T.lvlPeriod_lt l)
  have hex : ∃ n, m < T.lvlPeriod l n :=
    ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hmono.id_le _)⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, m < T.lvlPeriod l n ∧ ∀ k < n, T.lvlPeriod l k ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_lt.1 (Nat.find_min hex hk)⟩
  cases n with
  | zero => simp [lvlPeriod] at hn; omega
  | succ n =>
    refine ⟨_, hR (n + 1) (by omega), hn, ?_⟩
    rw [lvlPeriod_succ, mul_comm]
    exact Nat.mul_le_mul (hb n) (hmin n (Nat.lt_succ_self n))

end TuningData
end MLC
