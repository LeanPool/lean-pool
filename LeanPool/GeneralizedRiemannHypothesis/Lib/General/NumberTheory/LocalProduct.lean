/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdditiveCharDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Topology.LocalDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: A finite product of completions is an instance of `SemilocalField`. -/

@[expose] public section

namespace GRH

attribute [-simp] Subtype.forall

variable {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}

/-- The product of the completions E_w over the places w in P. -/
abbrev LocProd (P : Finset (FinPlace E)) := ∀ w : P, LocField w.val

open Valued

noncomputable instance :
  SemilocalField (LocProd P) := by refine ⟨.copy (⨅ i, v.integer.comap (Pi.evalRingHom _ i)) _
  (by aesop), MulEquiv.piUnits.symm (uniformizer ·.val), (Subring.copy_eq ..).ge ?_,
  isCompact_univ_pi
  (isCompact_LocInt ·.val), (MeasureTheory.volume_pi_pi _).trans ?_, isOpen_set_pi ?_ fun _ _ ↦
  isOpen_integer _, tendsto_pi_nhds.2 fun _ ↦ tendsto_zero_pow_of_v_lt_one ?_, fun _ _ ↦ by
  simpa [funext_iff, Classical.skolem, forall_and] using! fun _ ↦
  isValuationPair_valuationSubring (LocInt _) ..⟩ <;> simp +decide [v.mem_integer_iff]

lemma mem_O_locProd {x : LocProd P} : x ∈ SemilocalField.O ↔ ∀ i, v (x i) ≤ 1 := Set.mem_univ_pi

end GRH
