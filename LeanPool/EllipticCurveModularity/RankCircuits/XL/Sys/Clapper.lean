/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Bell
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Chime
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Frames
import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Current
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Scouts

/-! # Cyclotomic Frobenius values and supply for bays -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

lemma knows : Knows := fun h => North.cycl_frob h.symm

lemma chi_Fr {q} (h : q ≠ p) : chi p (Fr q) = q.val := knows h

lemma Bay.diagnostic (b : Bay p) :
    Diagnostic p b.seed.trFr := b.clangs knows

lemma Bay.supply (V : GRep p) (hp : 2 < p.val) (hi : V.Irred) :
    ∃ b : Bay p, b.seed = V ∧ b.anchor.Fits V.bar := by
  obtain ⟨a,f⟩ := V.bar.exists_anchor hp hi
  exact ⟨⟨a,V,fun g => (f.tr g).symm⟩,rfl,f⟩

instance bell : Bell where
  diagnostic V hp hi := by
    obtain ⟨b,rfl,-⟩ := Bay.supply V hp hi
    exact b.diagnostic

end OAI.NumberTheory.RankCircuits.XL.Sys
