/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Current
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Typhoon
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Diamond
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.TyphoonLaw
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.DL.Tempest
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Current.Consequences

/-! # Consequences of `TyphoonLaw` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

namespace Bay

variable {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}

lemma Eigen.ur (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : Sph q y) : V.Ur q :=
  (TyphoonLaw.crosswind h n e).ur hy

lemma Eigen.st (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : New q 1 y) : V.St q :=
  (TyphoonLaw.crosswind h n e).st hy

lemma Eigen.jewel_add (e : b.Eigen V y) (h : q ≠ p) (hy : Stable q (ball q 1) y)
    (u : hereK q (GL2.upper 1) • y = y) :
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y := by
  rcases eq_or_ne y 0 with rfl|n
  · simp
  exact (TyphoonLaw.crosswind h n e).jewel_add hy u

lemma Hears.ur {L} (o : b.Hears L V) (h : q ≠ p) (l : L q = ⊤) : V.Ur q := by
  obtain ⟨_,f,n,e⟩ := hears_iff.mp o
  exact e.ur h n (f.sph l)

end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
