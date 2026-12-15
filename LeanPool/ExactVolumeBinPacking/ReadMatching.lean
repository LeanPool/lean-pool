/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.TripleLift
public import LeanPool.ExactVolumeBinPacking.PathDecode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Read Matching
-/

@[expose] public section

open Finset Function

namespace ReadMatching

private theorem augment {P Q : Type*} [Fintype P] [Fintype Q]
    (a : P → ℚ) (s : Q → ℚ) (present : P → Prop) [DecidablePred present]
    (f : {p : P // present p} → Q) (hf : Injective f)
    (hfSize : ∀ p, s (f p) = a p.val) (ha : ∀ p, a p ≤ 1) (hs : ∀ q, 0 ≤ s q)
    {k n : ℕ} (place : Q → Fin k)
    (hplace : ∀ b, ∑ q ∈ univ.filter (fun q => place q = b), s q ≤ 1)
    (hc : k + Fintype.card {p : P // ¬present p} ≤ n) :
    ∃ alloc : P → Fin n, ∀ b, ∑ p ∈ univ.filter (fun p => alloc p = b), a p ≤ 1 := by
  classical
  let Good := {p : P // present p}
  let Bad := {p : P // ¬present p}
  let e : Good ⊕ Bad ≃ P := Equiv.sumCompl present
  let aux : Good ⊕ Bad → Fin k ⊕ Bad := Sum.elim (fun p => Sum.inl (place (f p))) Sum.inr
  let p' : P → Fin k ⊕ Bad := aux ∘ e.symm
  have haux (b : Fin k ⊕ Bad) :
      ∑ p ∈ univ.filter (fun p => p' p = b), a p ≤ 1 := by
    rw [sum_filter]
    have hreindex := Fintype.sum_equiv e
      (fun x => if aux x = b then a (e x) else 0)
      (fun p => if p' p = b then a p else 0)
      (by intro x; simp [p'])
    rw [← hreindex, Fintype.sum_sum_type]
    cases b with
    | inl b =>
        simp only [aux, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq,
          ↓reduceIte, sum_const_zero, add_zero]
        rw [← sum_filter]
        refine le_trans (sum_le_sum_of_injOn f hf.injOn ?_ ?_ ?_) (hplace b)
        · rintro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
        · intro p _
          rw [hfSize]
          rfl
        · intro q _ _
          exact hs q
    | inr b =>
        simp only [aux, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
          sum_const_zero, zero_add, Sum.inr.injEq]
        rw [Finset.sum_ite_eq']
        simp only [mem_univ, ite_true]
        exact ha _
  have cardbins : Fintype.card (Fin k ⊕ Bad) ≤ n := by
    simpa [Bad, Fintype.card_sum] using hc
  let embed : (Fin k ⊕ Bad) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb cardbins)
  refine ⟨embed ∘ p', ?_⟩
  intro b
  by_cases hb : ∃ c, embed c = b
  · obtain ⟨c, rfl⟩ := hb
    simp only [comp_apply, embed.injective.eq_iff]
    exact haux c
  · have empty : univ.filter (fun p : P => (embed ∘ p') p = b) = ∅ := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hb ⟨p' p, h⟩
    rw [empty, sum_empty]
    norm_num

private def jobWeight {α : Type*} {B : ℕ} (size : α → ℚ)
    (label : (α ⊕ Fin B) × Bool) : ℚ :=
  if label.2 then Sum.elim size (fun _ => -1) label.1 else 0

private def Pack {P : Type*} [Fintype P] (a : P → ℚ) (k : ℕ) : Prop :=
  ∃ alloc : P → Fin k,
    ∀ b, ∑ p ∈ univ.filter (fun p => alloc p = b), a p ≤ 1

private theorem pack_jobs {α V T : Type*} [Fintype α] [Fintype V] [Finite T]
    {B : ℕ} (size : α → ℚ) (pre : V → ℚ)
    (u v : T → V) (j : T → (α ⊕ Fin B) × Bool)
    (huInj : Injective u) (hvInj : Injective v) (hjInj : Injective j)
    (hn : ∀ a, 0 ≤ size a) (hcap : ∀ a, size a ≤ 1)
    (hpre0 : ∀ x, 0 ≤ pre x) (hpre1 : ∀ x, pre x ≤ 1)
    (step : ∀ t, pre (u t) + jobWeight size (j t) ≤ pre (v t))
    (hcard : Fintype.card ((α ⊕ Fin B) × Bool) = Fintype.card V) :
    Pack (fun a : {a : α // 0 < size a} => size a.val)
      (B + 2 * (Fintype.card V - Nat.card T)) := by
  let _ := Fintype.ofFinite T
  classical
  rw [Nat.card_eq_fintype_card (α := T)]
  let weight (t : T) : ℚ := jobWeight size (j t)
  let reset (t : T) : Prop := ∃ r : Fin B, j t = (Sum.inr r, true)
  let E := {t : T // ¬reset t}
  let R := {t : T // reset t}
  have weight_nonneg (t : E) : 0 ≤ weight t.val := by
    cases he : j t.val with
    | mk label active =>
      cases label with
      | inl a => cases active <;> simp [weight, jobWeight, he, hn]
      | inr r =>
          cases active with
          | false => simp [weight, jobWeight, he]
          | true => exact (t.property ⟨r, he⟩).elim
  let resetLabel : R → Fin B := fun t => Classical.choose t.property
  have resetSpec (t : R) : j t.val = (Sum.inr (resetLabel t), true) :=
    Classical.choose_spec t.property
  have reset_inj : Injective resetLabel := by
    intro a b h
    apply Subtype.ext
    apply hjInj
    rw [resetSpec a, resetSpec b, h]
  have hReset : Fintype.card R ≤ B := by
    simpa using Fintype.card_le_of_injective resetLabel reset_inj
  have hSplit : Fintype.card R + Fintype.card E = Fintype.card T := by
    have h := Fintype.card_congr (Equiv.sumCompl reset)
    rw [Fintype.card_sum] at h
    exact h
  let d := Fintype.card V - Fintype.card T
  have hMissingPaths : Fintype.card V - Fintype.card E ≤ B + d := by
    dsimp [d]
    omega
  obtain ⟨place, hplace⟩ :=
    PathDecode.pack_positive pre (u ∘ Subtype.val) (v ∘ Subtype.val)
      (weight ∘ Subtype.val) (huInj.comp Subtype.val_injective)
      (hvInj.comp Subtype.val_injective) hpre0 hpre1 weight_nonneg
      (fun t => step t.val) (B + d) hMissingPaths
  let P := {a : α // 0 < size a}
  let activeJob (a : P) : ((α ⊕ Fin B) × Bool) := (Sum.inl a.val, true)
  let present (a : P) : Prop := ∃ t : T, j t = activeJob a
  let Matched := {a : P // present a}
  let Missing := {a : P // ¬present a}
  let witness (a : Matched) : T := Classical.choose a.property
  have witnessSpec (a : Matched) : j (witness a) = activeJob a.val :=
    Classical.choose_spec a.property
  have active_inj : Injective activeJob := by
    intro x y h
    apply Subtype.ext
    exact Sum.inl.inj (congrArg Prod.fst h)
  have witnessKeep (a : Matched) : ¬reset (witness a) := by
    rintro ⟨r, hr⟩
    rw [witnessSpec a] at hr
    simp [activeJob] at hr
  have witnessWeight (a : Matched) : weight (witness a) = size a.val.val := by
    simp [weight, jobWeight, witnessSpec, activeJob]
  let finish : Matched → {t : E // 0 < (weight ∘ Subtype.val) t} :=
    fun a => ⟨⟨witness a, witnessKeep a⟩, by
      change 0 < weight (witness a)
      rw [witnessWeight]
      exact a.val.property⟩
  have finishInj : Injective finish := by
    intro x y h
    apply Subtype.ext
    apply active_inj
    have ht : witness x = witness y := congrArg (fun z => z.val.val) h
    rw [← witnessSpec x, ← witnessSpec y, ht]
  let allJobs : T ⊕ Missing → ((α ⊕ Fin B) × Bool) := Sum.elim j (fun a => activeJob a.val)
  have allJobsInj : Injective allJobs := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hjInj h)
    · exact (b.property ⟨a, h⟩).elim
    · exact (a.property ⟨b, h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (active_inj h))
  have hcount : Fintype.card T + Fintype.card Missing ≤ Fintype.card ((α ⊕ Fin B) × Bool) := by
    simpa only [Fintype.card_sum] using Fintype.card_le_of_injective allJobs allJobsInj
  have hd : Fintype.card Missing ≤ d := by
    rw [hcard] at hcount
    dsimp [d]
    omega
  let Q := {t : E // 0 < (weight ∘ Subtype.val) t}
  have hlimit : (B + d) + Fintype.card Missing ≤ B + 2 * d := by omega
  exact augment (P := P) (Q := Q) (k := B + d) (n := B + 2 * d)
    (fun a : P => size a.val) (fun t : Q => weight t.val.val) present
    finish finishInj witnessWeight (fun a => hcap a.val) (fun t => weight_nonneg t.val)
    place hplace hlimit

open scoped Classical in
/-- Decode a disjoint collection of typed nonpositive triples into a packing of all
positive source items. Discarding active reset labels costs at most one bin per original
pair of rows. Each unavailable active item can occupy its own additional bin. -/
theorem pack_of_triples {α : Type*} [Fintype α] {B : ℕ} (w : TripleLift.Witness α B)
    (K : ℚ) (hn : ∀ a, 0 ≤ w.size a) (hcap : ∀ a, w.size a ≤ 1)
    (G : Finset (Finset w.Target))
    (hdis : ∀ A ∈ G, ∀ C ∈ G, A ≠ C → Disjoint A C)
    (hshape : ∀ T ∈ G, ∃ (u v : w.Vertex) (j : w.Job),
      T = {(Sum.inl u : w.Target), (Sum.inr (Sum.inl v) : w.Target), (Sum.inr (Sum.inr j) :
      w.Target)})
    (hsum : ∀ T ∈ G, ∑ x ∈ T, w.score K x ≤ 0) :
    ∃ alloc : {a : α // 0 < w.size a} → Fin (B + 2 * (Fintype.card w.Vertex - G.card)),
      ∀ b, ∑ a ∈ univ.filter (fun a => alloc a = b), w.size a.val ≤ 1 := by
  classical
  let T := {t : Finset w.Target // t ∈ G}
  have ht : ∀ t : T, ∃ (u v : w.Vertex) (j : w.Job),
      t.val = {(Sum.inl u : w.Target), (Sum.inr (Sum.inl v) : w.Target),
        (Sum.inr (Sum.inr j) : w.Target)} :=
    fun t => hshape t.val t.property
  choose u v j hu using ht
  have inj_role (f : T → w.Target) (hm : ∀ t, f t ∈ t.val) : Injective f := by
    intro a b he
    by_contra h
    have ha : a.val ≠ b.val := fun hh => h (Subtype.ext hh)
    exact (disjoint_left.mp (hdis a.val a.property b.val b.property ha))
      (hm a) (he ▸ hm b)
  have huInj : Injective u := by
    intro a b he
    apply inj_role (fun t => Sum.inl (u t))
    · intro t
      rw [hu t]
      exact mem_insert_self _ _
    · exact congrArg (fun x => (Sum.inl x : w.Target)) he
  have hvInj : Injective v := by
    intro a b he
    apply inj_role (fun t => Sum.inr (Sum.inl (v t)))
    · intro t
      rw [hu t]
      simp
    · exact congrArg (fun x => (Sum.inr (Sum.inl x) : w.Target)) he
  have hjInj : Injective j := by
    intro a b he
    apply inj_role (fun t => Sum.inr (Sum.inr (j t)))
    · intro t
      rw [hu t]
      simp
    · exact congrArg (fun x => (Sum.inr (Sum.inr x) : w.Target)) he
  let weight (t : T) : ℚ := jobWeight w.size (j t)
  have step (t : T) : w.prefix (u t) + weight t ≤ w.prefix (v t) := by
    have h := hsum t.val t.property
    rw [hu t] at h
    rw [sum_insert (by simp), sum_pair (by simp)] at h
    change (-3 * K + w.prefix (u t)) + ((K - w.prefix (v t)) + (2 * K + weight t)) ≤ 0 at h
    linarith
  have hpre0 (x : w.Vertex) : 0 ≤ w.prefix x := by
    unfold TripleLift.Witness.«prefix»
    exact sum_nonneg fun i _ => by split <;> simp [hn]
  have hpre1 (x : w.Vertex) : w.prefix x ≤ 1 := by
    rw [← w.full x.1]
    unfold TripleLift.Witness.«prefix»
    exact sum_le_sum fun i _ => by split <;> simp [hn]
  have hT : Nat.card T = G.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe G)
  change Pack (fun a : {a : α // 0 < w.size a} => w.size a.val)
    (B + 2 * (Fintype.card w.Vertex - G.card))
  rw [← hT]
  exact pack_jobs w.size w.prefix u v j huInj hvInj hjInj
    hn hcap hpre0 hpre1 step w.card_job

end ReadMatching
