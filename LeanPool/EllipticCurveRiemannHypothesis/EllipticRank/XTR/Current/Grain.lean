/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Current.Flip

/-! # Grain flips on vertices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

open scoped Classical in
/-- The internal permutation of vertices flipping column `i` by the packet `p` on the rows of piece
`j`. -/
@[internal] def grain (i : Col) (j : Piece) (p : Packet Depth) : HPerm Vertex :=
  ★(Core.flip fun r k => if k = i ∧ r.1 = j then p r.2 else false)

open scoped Classical in
/-- The internal permutation of vertices flipping column `i` by `p r` on the rows whose piece
satisfies `s`. -/
@[internal] def isolate (i : Col) (s : IPred Piece) (p : Packet Row) : HPerm Vertex :=
  ★(Core.flip fun r k => if k = i ∧ s r.1 then p r else false)

open scoped Classical in
/-- The packet on depths `d ↦ p (j, d)`, the part of `p` at piece `j`. -/
@[internal] def strip (j : Piece) (p : Packet Row) : Packet Depth := ★(fun d => p (j,d))

variable {X : Vertex → V.Flag} (lx : Legal X)
include lx

open scoped Classical in
theorem grain_mean (i j p) :
    cost X (grain i j p) ≤ 4 * ravg (fun q => cost X (grain i j q)) := by
  obtain ⟨r,h⟩ : ∃ r : HPerm (Packet Depth),
      ∀ q, grain i j (r q) = grain i j p * grain i j q := by
    standardize
    refine ⟨Function.Involutive.toPerm (fun x k => xor (p k) (x k)) (by intro; funext; simp), ?_⟩
    intro q; ext x d k
    simp [Function.Involutive.toPerm]
    grind
  exact cost_shift lx _ _ _ h

open IPred hiding cost

open scoped Classical in
omit lx in
theorem flatten {I : NSA.Obj.{0}} [Nonempty I] [G.Small I] [HFinite I]
    (f : I → G.R) (l : Legal f := by legal) :
    G.res (hcard I) * ravg f = Scale.sum f := by
  rw [ravg, rexpect_unif l]; field_simp [(G.small_card_pos I).ne']

open scoped Classical in
theorem grain_total [G.Small Piece] (i : Col) (p : Packet Row) :
    cost X (single i p) ≤
      4 * (G.res chunks * ravg (fun j => ravg fun q => cost X (grain i j q))) := by
  rw [← Piece_card, flatten _, show single i p = isolate i fullP p from by
    standardize; congr 1; funext _ j; by_cases h : j = i <;> simp [h]]
  have b := cost_sections lx (fun s => isolate i s p) (fun j => grain i j (strip j p)) ?_ ?_ ?_
  · apply b.trans; focus_sum; intro; exact grain_mean lx _ _ _
  · apply HEquiv.ext; intro; standardize; funext; simp
  · intro; standardize; intro; funext; simp
  · intro s j m x; standardize with m
    constructor <;> funext ⟨k,d⟩ u <;> by_cases e : k = j <;> simp [e,m]

end OAI.NumberTheory.RankCircuits.XTR.Current
