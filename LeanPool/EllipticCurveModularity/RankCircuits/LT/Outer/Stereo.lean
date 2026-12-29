/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Playback
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.WidthAPI
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Width
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.WidthAPI.Consequences

/-! # Stereo congruences from symmetric classes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Classic Auto Filter

/-- Existence of finitely many classes and functionals whose Hecke pairings give `t q` and `t l * t
q` times the coin. -/
def Stereo (p : Primes) (t : Primes → ℤ_[p]) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → SymH p t)
      (d : ι → SymH p t →ₗ[ℤ_[p]] Divs p),
    ∀ᶠ q in cofinite,
      (∑ i, d i (Hec q (x i))) = t q • Divs.coin p r ∧
      ∀ᶠ l in cofinite,
        (∑ i, d i (Hec l (Hec q (x i)))) = (t l * t q) • Divs.coin p r

open Music

variable {p : Primes} {t : Primes → ℤ_[p]} {N r : ℕ}

lemma stereo_verse [NeZero N] (s : Verse p N r t)
    (hd : Diagnostic p t) : Stereo p t r := by
  have hs : Purify.Small p (Level.gamma0 N) :=
    ⟨fun _ _ => Width.torsion_symbol _ _, Width.finite_symbol _ (Level.good_gamma0 _)⟩
  obtain ⟨ι, fin, x, d, -, -, pairings⟩ := s.localized_pairings hd hs
  exact ⟨ι, fin, x, d, pairings⟩

lemma stereo_bud [NeZero N] (h : Bud p N t)
    (hd : Diagnostic p t) (r : ℕ) : Stereo p t r :=
  let ⟨_,step⟩ := h r
  stereo_verse step.verse.some hd

end OAI.NumberTheory.RankCircuits.LT.Outer
