/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Sheet
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.One
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Central
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Hecke

/-! At full determinant level, lift classical forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open CongruenceSubgroup

theorem scalar (f : Music) (u : ℚˣ) : irat (QG.scalar u) • f = f :=
  Sect.scalar_fix f Tone.scalar_smul u

variable {N : ℕ} {t : Tone}

theorem Flagged.center {f : Music} (h : Flagged N f) : Centered f :=
  ((fixed_gamma0_iff (scalar f) N).mp h).2

theorem Sheet.flag {f : Music} (h : Sheet N f)
    (hz : ∀ᶠ q in cofinite, Zq q • f = f) : Flagged N f :=
  (fixed_gamma0_iff (scalar f) N).mpr ⟨h, centered_of_Zq (scalar f) hz⟩

theorem detectSheet {f} (hf : Sheet N f) (h : f 1 = 0) : f = 0 :=
  Sect.ext_one (Level.fullDet_gamma1 N) hf Fixed.zero h

variable [NeZero N]

theorem liftSheet (h : t.At (Gamma1 N)) : ∃ f, Sheet N f ∧ f 1 = t :=
  Sect.exists_one (Level.fullDet_gamma1 N) fun γ hγ =>
    (t.at_iff).mp h γ ((sgK_mem_gamma1 ..).mp hγ)

theorem liftFlag (h : t.At (Gamma0 N)) : ∃ f, Flagged N f ∧ f 1 = t :=
  Sect.exists_one (Level.fullDet_gamma0 N) fun γ hγ =>
    (t.at_iff).mp h γ ((sgK_mem_gamma0 ..).mp hγ)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
