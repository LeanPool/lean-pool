/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-! # Positive compact tubes around exact word prefixes

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280.
DAG node: `G11_ExactPrefixTubes`. These tubes do not impose a self-map condition.
-/

@[expose] public section

namespace Hilbert16.PositiveWord
open Set

/-- All exact prefixes of a legal word have strict positive compact margins.

Source: §2.4, lines 269–280. Every segment is continuous, since its exponent is
positive, and list induction gives continuity of every prefix. Each prefix attains
a positive minimum m and a finite maximum M on the nonempty input interval. Take
the tube endpoints m/2 and M+1. The same argument covers singleton intervals and
the empty word. Extend the endpoint arrays arbitrarily beyond the word length.
-/
theorem exists_prefix_tubes (W : PositiveWord) (a b : ℝ)
    (h : W.LegalOnInterval a b) :
    ∃ l u : ℕ → ℝ, ∀ k ≤ W.length,
      0 < l k ∧ l k < u k ∧ MapsTo (W.prefixEval k) (Icc a b) (Ioo (l k) (u k)) := by
  classical
  have hc (V : PositiveWord) : Continuous V.eval := by
    induction V with
    | nil => exact continuous_id
    | cons v V ih =>
      exact ih.comp (continuous_const.add
        ((Real.continuous_rpow_const v.nu_pos.le).const_mul v.c))
  have hex (k : ℕ) (hk : k ≤ W.length) : ∃ l u : ℝ,
      0 < l ∧ l < u ∧ MapsTo (W.prefixEval k) (Icc a b) (Ioo l u) := by
    have hne : (Icc a b).Nonempty := nonempty_Icc.mpr h.2.1
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn hne (hc (W.take k)).continuousOn
    obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn hne (hc (W.take k)).continuousOn
    have hp := h.2.2 x hx k hk
    have hxy : eval (W.take k) x ≤ eval (W.take k) y := hymax hx
    refine ⟨W.prefixEval k x / 2, W.prefixEval k y + 1, by linarith, ?_, ?_⟩
    · change eval (W.take k) x / 2 < eval (W.take k) y + 1
      change 0 < eval (W.take k) x at hp
      linarith
    · intro z hz
      have hlo : eval (W.take k) x ≤ eval (W.take k) z := hxmin hz
      have hhi : eval (W.take k) z ≤ eval (W.take k) y := hymax hz
      change 0 < eval (W.take k) x at hp
      change eval (W.take k) x / 2 < eval (W.take k) z ∧
        eval (W.take k) z < eval (W.take k) y + 1
      constructor <;> linarith
  choose l u hl hu hm using hex
  refine ⟨fun k ↦ if hk : k ≤ W.length then l k hk else 1,
    fun k ↦ if hk : k ≤ W.length then u k hk else 2, ?_⟩
  intro k hk
  simp only [dite_eq_left hk]
  exact ⟨hl k hk, hu k hk, hm k hk⟩

end Hilbert16.PositiveWord
