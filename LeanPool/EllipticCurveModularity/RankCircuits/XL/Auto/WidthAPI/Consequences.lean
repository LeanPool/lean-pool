/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SymH
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.WidthAPI
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Ihara
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Width

/-! # Consequences of `Ihara`, `Width` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

lemma SymH.torsion {p : Primes} {t} (x : SymH p t) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  obtain ⟨n,e⟩ := Width.torsion_symbol _ x.val
  exact ⟨n, SymH.val_injective (by rw [map_nsmul,e,map_zero])⟩

lemma SymH.finite (p : Primes) (t) {L : Level} (h : L.Good) (n : ℕ) :
    {x : SymH p t | Fixed L x ∧ (p.val ^ n : ℕ) • x = 0}.Finite := by
  refine ((Width.finite_symbol p h n).preimage
    (SymH.val_injective (t := t)).injOn).subset ?_
  rintro x ⟨u,e⟩
  exact ⟨(SymH.fixed_val ..).mpr u, by rw [← map_nsmul,e,map_zero]⟩

lemma SymH.ihara {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    (e : x + Wq q 1 • y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b⟩ := Ihara.inject d q x.localized_val
    ((x.sph_val q).mpr hx) ((y.sph_val q).mpr hy)
    (by rw [← SymH.val_shift, ← map_add, e, map_zero])
  exact ⟨SymH.val_injective (by simp [a]), SymH.val_injective (by simp [b])⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
