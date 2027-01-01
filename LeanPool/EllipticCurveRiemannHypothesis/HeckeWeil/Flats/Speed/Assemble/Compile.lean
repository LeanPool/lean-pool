/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Tickets
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Finish
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Pair

/-!
# Merging grids into a new representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

namespace Compile

variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}
  (g : Spliced π s r)

open scoped Classical in
/-- A bank element of `g` chosen for every row. -/
@[oom_inline] abbrev Guess := Row c → g.bank.α

open scoped Classical in
lemma size_guess : width (Guess g) ≤ s.dst.mass := by oom

open scoped Classical in
/-- Run the constituent grids, combine, and squeeze to new slot capacity -/
def execute (p : Frame s.dst (key s r) × Guess g) :
    Finish s.focus.b s.focus.w (Fin s.dst.calls) :=
  squeeze s.dst.calls (combine 1 (fun i =>
    g.run ((p.1.1 i).1, gather s r p.1 i, p.2 i)))

open scoped Classical in
lemma gates : Gates (execute g) s.dst.cost := by
  wire [execute]; oom

open scoped Classical in
/-- Exact evaluation within load bound (squeeze preserves weights).
This suffices since the bound holds for retained reports with our dealing. -/
lemma execute_eq (y : Frame s.dst (key s r))
    (load : ∑ i, (aggregate (y.1 i).1).room.val ≤ s.dst.calls) :
    (∑ u, weight (execute g (y, u))) = ∏ i, g.coeff (y.1 i).1 (gather s r y i) := by
  let f := fun i u => g.run ((y.1 i).1, gather s r y i, u)
  calc
    _ = ∑ u : Guess g, weight (combine 1 (fun i => f i (u i))) :=
      Finset.sum_congr rfl fun _ _ =>
        weight_squeeze _ _ fun nz =>
          le_trans (visits_combine_le _ _ _ (fun _ => g.visited _ _ _) nz) load
    _ = _ := by
      rw [sum_weight_combine, SignType.coe_one, one_mul]
      simp only [f, ← g.spec]

open scoped Classical in
/-- New representation for the retained sum -/
abbrev rep : Rep s.dst where
  index := { α := s.Index r }
  key := key s r
  bank := { α := Guess g }
  small := s.index_small r
  size_key := size_key s r
  size_bank := size_guess g
  issue := issue s r
  gates_issue := gates_issue s r
  run := execute g
  gates := gates g

variable (p : Ticket s.src r.key) (a : s.Report) (x : Tape c)

open scoped Classical in
lemma block_eq (light : s.Light (s.total a)) (b : s.dst.Block) :
    (rep g).block ((command s r p a b).frame x) =
      ∏ i, g.coeff (a (s.deal a b i))
        (fun h => (p.cmd (s.cell (s.deal a b i, h))).frame x) := by
  refine (execute_eq g ((command s r p a b).frame x) (s.load a light b)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gather_frame]
  rfl

open scoped Classical in
lemma prod_block (light : s.Light (s.total a)) :
    ∏ b, (rep g).block ((command s r p a b).frame x) =
      g.product p a x := by
  simp_rw [block_eq g p a x light]
  exact (Fintype.prod_prod_type _).symm.trans ((s.dealEquiv a).prod_comp
    (fun j => g.coeff (a j) (fun h => (p.cmd (s.cell (j, h))).frame x)))

open scoped Classical in
lemma term_eq :
    (rep g).term (ticket s r p a) x =
      if s.Keep (s.total a) then g.term p a x else 0 := by
  by_cases keep : s.Keep (s.total a)
  · simp [Rep.term, ticket, keep, Spliced.term, ← prod_block g p a x keep.2]
  · simp [Rep.term, ticket, keep]

open scoped Classical in
lemma rep_eval (y : Tape c) : (rep g).eval y = g.part s.Keep y :=
  Finset.sum_congr (s₁ := Finset.univ (α := s.Index r)) rfl fun i _ =>
    term_eq g (r.issue i.1) i.2 y

end Compile
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
