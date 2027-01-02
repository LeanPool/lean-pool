/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCoverage

/-! # Soundness of pruning square-sum labels

The module is preserved from the author's first public artifact snapshot.
https://github.com/RuochengYan20/A273568-Lean/blob/342d0b3cd8c3cdbe09a157b0a2bcc626577f29b9/project/A273568QuadPrune.lean
-/

@[expose] public section

namespace Sun273568.Quad
open Geo Mark OddGrid Sun273568.Field Lines

/-- Every label outside the current live layer satisfies the rejection property. -/
def SafeLayer (F : Family) (live : Label → Prop) : Prop :=
  ∀ a, ¬ live a → AllReject F a

theorem advanceLayer {F : Family} {old next : Label → Prop}
    (safe : SafeLayer F old)
    (removed : ∀ a, old a → ¬ next a → AllReject F a) :
    SafeLayer F next := by
  intro a hn
  by_cases ho : old a
  · exact removed a ho hn
  · exact safe a ho

theorem rejectOfJump {F : Family} {src dst : Label} {q : ℤ} {d b c : Vec}
    {M : Mat} {K : Bundle}
    (move : jump (modulus F) q src.x dst.x (bundle F src) K d b c M = true)
    (sub : ∀ a ∈ bundle F dst, a ∈ (q,b) :: K)
    (h : AllReject F dst) : AllReject F src := by
  apply bans.mp
  apply propagate move
  intro z hz hp
  exact bans.mpr h z hz (fun a ha => hp a (sub a ha))

theorem rejectOfSplitJump {F : Family} {src : Label} {p : ℕ} {D : List Vec}
    {y d b c : Vec} {M : Mat} {K : Bundle}
    (move : jump (modulus F) p src.x y (bundle F src) K d b c M = true)
    (hs : (p, true) ∈ Projective.spec F) (hp : p.Prime) (ht : table p D = true)
    (all : ∀ e ∈ D, e ≠ b → Banned F y ((p,e)::(p,b)::K)) :
    AllReject F src :=
  bans.mp (propagate move (Lines.complete hs hp ht all))

theorem residualOfLayer {F : Family} {q : ℕ} {D E : List Vec} {x : Vec}
    {B : Exceptions} {live : Label → Prop}
    (safe : SafeLayer F live) (retained : ∀ a, live a → Twins.Retained F a) :
    Residual F q D E x B := by
  intro u hu v hv d f hdf e g heg he
  let a : Label := ⟨x, auxLines q u v e g, d, f⟩
  change Twins.Retained F a ∨ AllReject F a
  by_cases hl : live a
  · exact .inl (retained a hl)
  · exact .inr (safe a hl)

/-- The initial layer retains a label unless its directions and geometry
    supply a checked reason to exclude it. -/
def GeometricCut (q : ℕ) (D E : List Vec) (B : Vec → Exceptions) (a : Label) : Prop :=
  ∃ u ∈ dirs3, ∃ v ∈ dirs5, ∃ d f, [d,f].Sublist D ∧
    ∃ e g, [e,g].Sublist E ∧ a = ⟨a.x,auxLines q u v e g,d,f⟩ ∧
      ¬ Exceptional D E (B a.x) u v d f e g

theorem initialLayer {F : Family} {p q : ℕ} {D E : List Vec}
    {B : Vec → Exceptions} (hs : Shape F p q D E)
    (faces : ∀ x, Six p q D E x (B x) ∨ ∀ a : Label, a.x = x → ¬ GeometricCut q D E B a) :
    SafeLayer F (fun a => ¬ GeometricCut q D E B a) := by
  classical
  intro a ha
  have cut := not_not.mp ha
  rcases faces a.x with hf | absent
  · obtain ⟨u,hu,v,hv,d,f,hdf,e,g,heg,eq,ok⟩ := cut
    have h := eliminate hs hf hu hv hdf heg ok
    exact eq ▸ h
  · exact (absent a rfl cut).elim

end Sun273568.Quad
