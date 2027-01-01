/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.Headroom
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Dense.GridOps
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Handling

/-! # Mixing of encoded lines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems DeskTheory Real

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

open Glaze

open scoped Classical in
/-- Integer-coordinate matrix action on lines; descends to strut on recordings. -/
def mix (M : z.Beam) : p.Line →+ p.Line where
  toFun x j v := z.decode (M.mulVec (z.encode (x j v)))
  map_zero' := by funext j v; simp
  map_add' x y := by funext j v; simp [Matrix.mulVec_add]

open scoped Classical in
lemma mix_encode (M : z.Beam) (x j v) :
    z.encode (p.mix M x j v) = M.mulVec (z.encode (x j v)) :=
  z.encode.apply_symm_apply _

open scoped Classical in
lemma mix_track (A : Matrix z.L z.L z.K) (x j v) :
    p.mix (z.kit.table A) x j v = Track.act A (x j v) :=
  z.encode.injective (by rw [mix_encode,Kit.table_coord])

open scoped Classical in
lemma mix_nat (m : ℕ) (x) : p.mix (m • 1) x = m • x := by
  funext j v
  apply z.encode.injective
  rw [mix_encode,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact (map_nsmul ..).symm

open scoped Classical in
lemma mix_record (M : z.Beam) (x i) :
    p.record (p.mix M x) i = p.strut M (p.record x i) := by
  apply p.ext
  intro j
  rw [strut_ear,record_ear,record_ear]
  apply (z.Raw z.shard).coord.injective
  funext a
  obtain ⟨s,r⟩ := a
  rw [Scenery.strut_coord]
  simp only [z.record_coord _ (i,s), mix_encode, finsum_eq_sum_of_fintype]
  simp [Matrix.mulVec,dotProduct]

variable {p}
variable {w u : ℝ} {M : z.Beam}

open scoped Classical in
/-- Uniform log-radius shift bound when mixing lines. -/
def Budgeted (p : z.Panel S) (M : z.Beam) (u : ℝ) :=
  ∀ w x, p.Box w x → p.Box (w+u) (p.mix M x)

open scoped Classical in
lemma Box.mix {x} (h : p.Box w x) (b : p.Budgeted M u) :
    p.Box (w+u) (p.mix M x) := b _ _ h

open scoped Classical in
lemma Timbre.mix {c : z.StageDoor} {x} (h : p.Timbre c x) (M : z.Beam) :
    p.Timbre c (p.mix M ∘ x) :=
  fun j v => (h j v).by_eq fun _ _ =>
    congrArg (fun t => z.decode (M.mulVec (z.encode t)))

open scoped Classical in
lemma Blend.mix {c : z.StageDoor} {x} (h : p.Blend c w x) (b : p.Budgeted M u) :
    p.Blend c (w+u) (p.mix M ∘ x) :=
  ⟨fun t => (h.range t).mix b, h.timbre.mix M⟩

variable (p)

open scoped Classical in
lemma budgeted_guard (g : Guard u (pushZ M)) : p.Budgeted M u := by
  intro w x h j v i
  rw [mix_encode]
  exact g.box _ (h j v) _

open scoped Classical in
lemma budgeted_track {A : Matrix z.L z.L z.K} (ok : Integral A) :
    p.Budgeted (z.kit.table A) (rowHt A + 2*z.kit.surcharge) := by
  intro w x h j v i
  rw [mix_track,← add_assoc]
  exact z.kit.size_act ok (h j v) _

open scoped Classical in
lemma strut_nat (m : ℕ) (x) : p.strut (m • 1) x = m • x := by
  apply p.ext
  intro j
  rw [strut_ear,map_nsmul]
  apply (z.Raw z.shard).coord.injective
  funext a
  obtain ⟨s,r⟩ := a
  rw [Scenery.strut_coord,map_nsmul]
  simp [finsum_eq_sum_of_fintype,Matrix.one_apply]

open scoped Classical in
lemma strut_nil : p.strut ((2^z.dial.k : ℕ) • 1) = 0 := by
  apply LinearMap.ext
  intro x
  rw [strut_nat,LinearMap.zero_apply]
  apply p.ext
  intro j
  rw [map_nsmul,map_zero]
  apply (z.Raw z.shard).coord.injective
  funext a
  rw [map_nsmul,map_zero]
  change (2^z.dial.k : ℕ) • _ = (0 : ZMod (2^z.dial.k : ℕ))
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

end Production.Panel
end OAI.NumberTheory.EllipticRank.Casting
