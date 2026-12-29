/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Spot
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Post

/-! # Primes of a number field attached to places -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

namespace Spot

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : Spot K (some p))

open scoped Classical in
/-- The prime of `K` corresponding to the finite place `v`. -/
def prime : V K := Seed.post p v.rep

open scoped Classical in
@[simp] lemma prime_of (p : Nat.Primes) (a : Emb K) :
    (of (some p) a).prime = Seed.post p a :=
  ((post_spec p).fiber ..).mpr (of_eq.mp (of_rep (of (some p) a)))

open scoped Classical in
@[simp] lemma prime_p : v.prime.p = p := post_p ..

open scoped Classical in
lemma prime_injective :
    Function.Injective (prime (K := K) (p := p)) := by
  intro v w h
  rw [← v.of_rep, ← w.of_rep]
  exact of_eq.mpr (((post_spec p).fiber ..).mp h)

open scoped Classical in
lemma prime_onto {v : V K} (hv : v.p = p) :
    ∃ w : Spot K (some p), w.prime = v := by
  obtain ⟨a, rfl⟩ := Seed.send hv
  exact ⟨_, prime_of ..⟩

open scoped Classical in
lemma deg_prime : v.deg = v.prime.e * v.prime.f := by
  rw [← (post_spec p).count _ v.prime_p, deg, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.mem_coe, mem_fiber, Set.mem_ofPred_eq, ← prime_of]
  exact prime_injective.eq_iff.symm

open scoped Classical in
lemma prime_norm {x : K} (hx : x ≠ 0) :
    ‖v.diag x‖ = v.prime.digit ^ v.prime.ord x := by
  rw [← norm_embed, embed_diag]
  exact post_norm p v.rep hx

end Spot

end OAI.NumberTheory.RankCircuits.LT
