/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.MonotoneContinuity
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongRay
import LeanPool.TopologyByExample.Theorems.OmegaBounded
public import LeanPool.TopologyByExample.Theorems.OrderSeqCompact

/-!
# A long lexicographic sum of pathless continua

This file was written by Claude (Anthropic's AI model) and Codex (OpenAI's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function
open Prod.Lex

namespace TopologyByExample

/-- The lexicographic Hilbert cube with its greatest point removed. -/
def LongLexicographicBlock : Type := Iio (⊤ : LexicographicHilbertCube)

namespace LongLexicographicBlock

instance : Coe LongLexicographicBlock LexicographicHilbertCube := ⟨Subtype.val⟩

noncomputable instance : LinearOrder LongLexicographicBlock :=
  inferInstanceAs (LinearOrder (Iio (⊤ : LexicographicHilbertCube)))

/-- The least point of a block. -/
noncomputable instance : OrderBot LongLexicographicBlock where
  bot := ⟨(⊥ : LexicographicHilbertCube),
    show (⊥ : LexicographicHilbertCube) < ⊤ from bot_lt_top⟩
  bot_le _ := show (⊥ : LexicographicHilbertCube) ≤ _ from bot_le

instance : DenselyOrdered LongLexicographicBlock :=
  inferInstanceAs (DenselyOrdered (Iio (⊤ : LexicographicHilbertCube)))

instance : NoMaxOrder LongLexicographicBlock :=
  inferInstanceAs (NoMaxOrder (Iio (⊤ : LexicographicHilbertCube)))

end LongLexicographicBlock

/-- The long lexicographic sum, including its first point. -/
def LongLexicographicRay := OmegaOne ×ₗ LongLexicographicBlock

namespace LongLexicographicRay

noncomputable instance : LinearOrder LongLexicographicRay :=
  inferInstanceAs (LinearOrder (OmegaOne ×ₗ LongLexicographicBlock))

/-- The topology of the long sum is its order topology. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LongLexicographicRay :=
  Preorder.topology _

instance : OrderTopology LongLexicographicRay := ⟨rfl⟩

/-- The minimum of the half-open block. -/
noncomputable def blockMin : LongLexicographicBlock := ⊥

/-- The minimum of a block is below every point of that block. -/
theorem blockMin_le (t : LongLexicographicBlock) : blockMin ≤ t := bot_le

noncomputable instance : OrderBot LongLexicographicRay where
  bot := toLex (⊥, blockMin)
  bot_le _ := toLex_le_toLex'.2 ⟨bot_le, fun _ => blockMin_le _⟩

instance : NoMaxOrder LongLexicographicRay :=
  inferInstanceAs (NoMaxOrder (OmegaOne ×ₗ LongLexicographicBlock))

instance : DenselyOrdered LongLexicographicRay :=
  inferInstanceAs (DenselyOrdered (OmegaOne ×ₗ LongLexicographicBlock))

/-- Every nonempty bounded subset has a least upper bound. -/
theorem exists_isLUB (s : Set LongLexicographicRay) (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ x, IsLUB s x := by
  set A : Set OmegaOne := (fun p : LongLexicographicRay ↦ (ofLex p).1) '' s
  have hAne : A.Nonempty := hs.image _
  have hAb : BddAbove A := by
    obtain ⟨u, hu⟩ := hb
    exact ⟨(ofLex u).1, by rintro _ ⟨p, hp, rfl⟩; exact monotone_fst _ _ (hu hp)⟩
  set a := sSup A
  have hle (p) (hp : p ∈ s) : (ofLex p).1 ≤ a := le_csSup hAb ⟨p, hp, rfl⟩
  have hge (v : LongLexicographicRay) (hv : v ∈ upperBounds s) : a ≤ (ofLex v).1 :=
    csSup_le hAne (by rintro _ ⟨p, hp, rfl⟩; exact monotone_fst _ _ (hv hp))
  by_cases haA : a ∈ A
  · set T : Set LexicographicHilbertCube :=
      {r | ∃ p ∈ s, (ofLex p).1 = a ∧ ((ofLex p).2 : LexicographicHilbertCube) = r}
    obtain ⟨p₀, hp₀, hp₀a⟩ := haA
    have hTne : T.Nonempty := ⟨_, p₀, hp₀, hp₀a, rfl⟩
    have hTb : BddAbove T := ⟨⊤, by rintro _ ⟨p, -, -, rfl⟩; exact (ofLex p).2.property.le⟩
    have hτ1 : sSup T ≤ ⊤ :=
      csSup_le hTne (by rintro _ ⟨p, -, -, rfl⟩; exact (ofLex p).2.property.le)
    -- an upper bound with first coordinate `a` has second coordinate at least `sup T`
    have hτv (w : LongLexicographicBlock) (hv : toLex (a, w) ∈ upperBounds s) : sSup T ≤ w := by
      refine csSup_le hTne ?_
      rintro _ ⟨p, hp, hpa, rfl⟩
      obtain ⟨⟨x, t⟩, rfl⟩ := toLex.surjective p
      rcases toLex_le_toLex.1 (hv hp) with h | ⟨-, h⟩
      · exact absurd hpa h.ne
      · exact h
    rcases hτ1.lt_or_eq with hτ1 | hτ1
    · refine ⟨toLex (a, ⟨sSup T, hτ1⟩), fun p hp ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨⟨x, t⟩, rfl⟩ := toLex.surjective p
        rcases (hle _ hp).lt_or_eq with h | h
        · exact toLex_le_toLex.2 (Or.inl h)
        · exact toLex_le_toLex.2 (Or.inr ⟨h, le_csSup hTb ⟨_, hp, h, rfl⟩⟩)
      · obtain ⟨⟨y, w⟩, rfl⟩ := toLex.surjective v
        rcases (hge _ hv).lt_or_eq with h | h
        · exact toLex_le_toLex.2 (Or.inl h)
        · change a = y at h
          subst h
          exact toLex_le_toLex.2 (Or.inr ⟨rfl, hτv w hv⟩)
    · refine ⟨toLex (Order.succ a, blockMin), fun p hp ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨⟨x, t⟩, rfl⟩ := toLex.surjective p
        exact toLex_le_toLex.2 (Or.inl ((hle _ hp).trans_lt (Order.lt_succ a)))
      · obtain ⟨⟨y, w⟩, rfl⟩ := toLex.surjective v
        rcases (hge _ hv).lt_or_eq with h | h
        · exact toLex_le_toLex'.2 ⟨Order.succ_le_of_lt h, fun _ ↦ blockMin_le w⟩
        · change a = y at h
          subst h
          exact absurd (hτv w hv) (not_le.2 (by rw [hτ1]; exact w.property))
  · refine ⟨toLex (a, blockMin), fun p hp ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨⟨x, t⟩, rfl⟩ := toLex.surjective p
      refine toLex_le_toLex.2 (Or.inl ((hle _ hp).lt_of_ne ?_))
      rintro rfl
      exact haA ⟨_, hp, rfl⟩
    · obtain ⟨⟨y, w⟩, rfl⟩ := toLex.surjective v
      exact toLex_le_toLex'.2 ⟨hge _ hv, fun _ ↦ blockMin_le w⟩

/-- The long ray is a conditionally complete linear order with a least element. -/
noncomputable instance instConditionallyCompleteLinearOrderBot :
    ConditionallyCompleteLinearOrderBot LongLexicographicRay :=
  conditionallyCompleteLinearOrderBotOfExistsIsLUB LongLexicographicRay exists_isLUB


/-- Every countable subset of the long sum is bounded above. -/
theorem bddAbove_of_countable {s : Set LongLexicographicRay} (hs : s.Countable) : BddAbove s := by
  obtain ⟨c, hc⟩ := OmegaOne.bddAbove_of_countable
    (hs.image fun p : LongLexicographicRay => (ofLex p).1)
  refine ⟨toLex (Order.succ c, blockMin), fun p hp => ?_⟩
  exact toLex_le_toLex.2 (Or.inl ((hc ⟨_, hp, rfl⟩).trans_lt (Order.lt_succ c)))

/-- The closure of each countable subset of the long sum is compact. -/
theorem omegaBounded : ∀ s : Set LongLexicographicRay, s.Countable → IsCompact (closure s) :=
  omegaBounded_of_countable_bddAbove fun _ => bddAbove_of_countable

instance : ConnectedSpace LongLexicographicRay where
  toNonempty := inferInstance

instance : LocallyConnectedSpace LongLexicographicRay := locallyConnectedSpace_of_orderTopology

/-- The long sum is weakly locally compact: its closed intervals are compact. -/
instance instWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace LongLexicographicRay :=
  weaklyLocallyCompactSpace_of_compactIccSpace

/-- The long sum is countably compact, since the closure of each countable set is compact. -/
instance instCountablyCompactSpace : CountablyCompactSpace LongLexicographicRay :=
  countablyCompactSpace_of_omegaBounded omegaBounded

/-- The long sum is sequentially compact, being countably compact and linearly ordered. -/
instance instSeqCompactSpace : SeqCompactSpace LongLexicographicRay :=
  seqCompactSpace_of_exists_linearOrder ⟨inferInstance, inferInstance⟩

end LongLexicographicRay

/-- The long sum with a final endpoint adjoined. -/
def LongLexicographicClosedRay := WithTop LongLexicographicRay

namespace LongLexicographicClosedRay

noncomputable instance : CompleteLinearOrder LongLexicographicClosedRay :=
  inferInstanceAs (CompleteLinearOrder (WithTop LongLexicographicRay))

noncomputable instance : TopologicalSpace LongLexicographicClosedRay := Preorder.topology _

instance : OrderTopology LongLexicographicClosedRay := ⟨rfl⟩

instance : DenselyOrdered LongLexicographicClosedRay :=
  inferInstanceAs (DenselyOrdered (WithTop LongLexicographicRay))

instance : CompactSpace LongLexicographicClosedRay := inferInstance

instance : ConnectedSpace LongLexicographicClosedRay where
  toNonempty := inferInstance

instance : LocallyConnectedSpace LongLexicographicClosedRay :=
  locallyConnectedSpace_of_orderTopology

/-- The extended sum is sequentially compact, being compact and linearly ordered. -/
instance instSeqCompactSpace : SeqCompactSpace LongLexicographicClosedRay :=
  seqCompactSpace_of_exists_linearOrder ⟨inferInstance, inferInstance⟩

/-- The final point `⊤` of the extended sum has no countable neighbourhood base. Otherwise some
sequence would tend to `⊤` from below, so it would eventually lie in the long sum. The countably
many terms in the long sum have an upper bound `b` there, yet the sequence would eventually enter
the neighbourhood `(b, ⊤]` of `⊤`. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology LongLexicographicClosedRay := by
  intro _
  have : (𝓝[<] (⊤ : LongLexicographicClosedRay)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨((⊥ : LongLexicographicRay) : WithTop _), WithTop.coe_lt_top _⟩
  obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝[<] (⊤ : LongLexicographicClosedRay))
  obtain ⟨b, hb⟩ := LongLexicographicRay.bddAbove_of_countable
    ((countable_range x).preimage (WithTop.coe_injective (α := LongLexicographicRay)))
  have hb' : Ioi ((b : WithTop LongLexicographicRay) : LongLexicographicClosedRay) ∈
      𝓝[<] (⊤ : LongLexicographicClosedRay) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (WithTop.coe_lt_top b))
  obtain ⟨n, h₁, h₂⟩ :=
    ((hx.eventually_mem hb').and (hx.eventually_mem self_mem_nhdsWithin)).exists
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (mem_Iio.1 h₂))
  have hpb : p ≤ b := hb (show (p : WithTop LongLexicographicRay) ∈ range x from ⟨n, hp.symm⟩)
  have hbp : (b : WithTop LongLexicographicRay) < p := hp ▸ h₁
  exact (WithTop.coe_lt_coe.1 hbp).not_ge hpb

end LongLexicographicClosedRay
end TopologyByExample
