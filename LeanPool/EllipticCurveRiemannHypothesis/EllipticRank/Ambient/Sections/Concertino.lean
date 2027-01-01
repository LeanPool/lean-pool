/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.Polyphony
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.Audition
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.ZipNotes

/-! # Twin sockets and linked spools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems DeskTheory Real

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

open FQ

open scoped Classical in
/-- Two ticket inputs together. -/
abbrev duo (k l : z.U) := (p.lot k).prod (p.lot l)
open scoped Classical in
/-- The product `p.Sock.prod p.Sock` of two copies of the socket. -/
abbrev Twin := p.Sock.prod p.Sock

open scoped Classical in
/-- The homomorphism from the twin to `S` given by the spool of the path `a` composed with the first
projection. -/
def linkLeft (a : z.Path) : p.Twin.Hom S :=
  (p.spool a).comp (LinearMap.fst ..)

open scoped Classical in
/-- The homomorphism from the twin to `S` given by the spool of the path `b` composed with the
second projection. -/
def linkRight (b : z.Path) : p.Twin.Hom S :=
  (p.spool b).comp (LinearMap.snd ..)

open scoped Classical in
/-- First plus mixed second. -/
def zip (a b : z.Path) (M : z.Beam) : p.Twin.Hom S :=
  p.linkLeft a + (p.strut M).comp (p.linkRight b)

open scoped Classical in
/-- Replay response in line coordinates. -/
abbrev stems (k l : z.U) (s : p.Twin.Hom S) := p.replay ∘ z.hear (p.duo k l) s

variable {k l : z.U} {f g : Flyer z.toScenery}
variable (x : f.Print (z.item k).sku z.tix) (y : g.Print (z.item l).sku z.tix)
  (h : z.Curtained)

open scoped Classical in
include h x in
lemma blendLeft (a : z.Path) :
    p.Blend (z.floor (p.duo k l)) (z.n * (f.span a - z.fold))
      (p.stems k l (p.linkLeft a)) :=
  p.released_blend (Projects.fst ..) x h a

open scoped Classical in
include h y in
lemma blendRight (b : z.Path) :
    p.Blend (z.floor (p.duo k l)) (z.n * (g.span b - z.fold))
      (p.stems k l (p.linkRight b)) :=
  p.released_blend (Projects.snd ..) y h b

open scoped Classical in
/-- Zip response is recording of mixed sum of replayed spool responses. -/
lemma hear_zip (a b M) (t : (z.floor (p.duo k l)).Ω) :
    z.hear (p.duo k l) (p.zip a b M) t =
      p.record (p.stems k l (p.linkLeft a) t + p.mix M (p.stems k l (p.linkRight b) t)) := by
  funext i
  simp only [stems,Function.comp_apply,map_add,Pi.add_apply,mix_record,record_replay]
  rfl

include x y h

open scoped Classical in
/-- Entropy cap through timbre and range of that mixed sum. -/
lemma hear_cap [Laws z.theater.P] (a b) {u : ℝ} {M} (B : p.Budgeted M u)
    (nn : 0 ≤ f.span a) :
    (z.floor (p.duo k l)).ent (z.hear _ (p.zip a b M)) / z.stage.E z.shard ≤
      Nat.card p.T * (max (f.span a) (g.span b + u/z.n) + 3/z.n) := by
  have n := z.stage.n_pos
  change 0 < (z.n : ℝ) at n
  let w := max (f.span a) (g.span b + u/z.n)
  have wn := nn.trans (le_max_left (b := g.span b + u/z.n) _)
  have r : z.n * (f.span a - z.fold) ≤ z.n * w :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ z.fold_pos.le).trans (le_max_left _ _)) n.le
  have s : z.n * (g.span b - z.fold) + u ≤ z.n * w := by
    rw [← div_le_iff₀' n,add_div,mul_div_cancel_left₀ _ n.ne']
    exact (add_le_add_left (sub_le_self _ z.fold_pos.le) _).trans (le_max_right _ _)
  have c := ((p.blendLeft x h a).add ((p.blendRight y h b).mix B)).mono
    (add_le_add_left (max_le r s) 1)
  rw [funext (p.hear_zip a b M)]
  apply (c.record_cap (by positivity)).trans
  rw [add_assoc,add_div,mul_div_cancel_left₀ _ n.ne']
  norm_num [w]

open scoped Classical in
/-- Single-active-spool case: radix packing recovers full messages.
Separate the active spool pair; others have negative log-radius so vanish. -/
lemma hear_recover (a : z.Path) (m : ℕ) (pos : 0 < m)
    (empty : ∀ i, i ≠ a → f.span i = 0 ∧ g.span i = 0)
    (lo : z.n * (f.span a - z.fold) + 4 ≤ log m)
    (hi : max (z.n * (f.span a - z.fold)) (z.n * (g.span a - z.fold) + log m) + 4 ≤
      z.dial.k * log 2) :
    Function.Injective (z.hear (p.duo k l) (p.zip a a (m • 1))) := by
  intro t s e
  rw [p.hear_zip,p.hear_zip,p.mix_nat,p.mix_nat] at e
  suffices E : ∀ i, p.stems k l (p.linkLeft i) t = p.stems k l (p.linkLeft i) s ∧
      p.stems k l (p.linkRight i) t = p.stems k l (p.linkRight i) s by
    apply z.call_injective
    funext j
    apply Prod.ext
    · apply p.spool_ext
      intro i
      have h := congrArg p.record (E i).1
      simp only [stems,Function.comp_apply,record_replay] at h
      exact congrFun h j
    · apply p.spool_ext
      intro i
      have h := congrArg p.record (E i).2
      simp only [stems,Function.comp_apply,record_replay] at h
      exact congrFun h j
  intro i
  have L := (p.blendLeft (l := l) x h i).range
  have R := (p.blendRight (k := k) y h i).range
  by_cases eq : i = a
  · subst i
    exact separate pos lo hi (L t) (R t) (L s) (R s) e
  rw [(empty i eq).1] at L
  rw [(empty i eq).2] at R
  have neg : z.n * (0 - z.fold) < 0 :=
    mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr z.fold_pos)
  rw [(L t).zero neg,(L s).zero neg,(R t).zero neg,(R s).zero neg]
  exact ⟨rfl,rfl⟩

end Production.Panel
end OAI.NumberTheory.EllipticRank.Casting
