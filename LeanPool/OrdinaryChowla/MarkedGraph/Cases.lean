/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Branches
public import LeanPool.OrdinaryChowla.MarkedGraph.Many
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The three cases for a large family of terminal orbit tests -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ}

/-- Data for the last (one-dimensional center) case. All edge
comparisons use the same observables as the original vertex scores. -/
structure VerticalGraph (D : Scene) (G : Geometry s d) (K A : ℕ) : Prop where
  step : 2 ≤ s
  nonabelian : ¬ ∀ x y : G.L, ⁅x, y⁆ = 0
  center : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1
  geometry : G.model.GeometryComplexityLE (log (rate D.x K))
  adapted : ∃ w : Fin d → ℕ, ∀ j,
    G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})
  data : ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ rate D.x K * V.card ∧
    (∀ i : V, D.Large (rate D.x K) i.val (f i)) ∧
    (∀ i : V, Native G D.h (log (rate D.x K)) i.val (f i) (T i)) ∧
    (∀ i, VerticalTest (T i)) ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (K + 2)) ∧
    Comparisons D G (fun i : V => i.val) T E ((K + 3) * A)

/-- On an adapted geometry the abelian, smaller-dimension and
nonabelian cases all have an explicit exponent. -/
theorem adapted_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A F k : ℕ) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Bad D G k →
      ScalarBlocks D s ((k + 1) * F) ∨ Drop D d s ((k + 1) * F) ∨ VerticalGraph D G
        ((k + 1) * F) A := by
  have hbranches := vertical_blocks a b B C j s F k hF hred
  by_cases hs : 1 ≤ s
  · have hK : 1 ≤ (k + 1) * F := Nat.mul_pos (Nat.succ_pos _) (by omega)
    filter_upwards [hbranches, many_comparisons_of ha hb hB hC j s A ((k + 1) * F)
      hs hK hc hdet] with D hbranch hg
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna, hcent, hgeom, hvert⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · exact .inr (.inr ⟨step_two_of_nonabelian (G:=G) hna, hna, hcent, hgeom, ⟨w, hw⟩,
        hg (G:=G) w hw (VerticalTest (G:=G)) (fun _ h => h) hvert⟩)
  · filter_upwards [hbranches] with D hbranch
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna, _⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · have := step_two_of_nonabelian (G:=G) hna
      omega

/-- This version first replaces the model by an adapted one, without
changing the step or dimension. -/
theorem vertical_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s d A F k : ℕ) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    let K := ((k + 1) * 12 + 1) * F
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ScalarBlocks D s K ∨ Drop D d s K ∨ ∃ G' : Geometry s d, VerticalGraph D G' K A := by
  dsimp only
  filter_upwards [Adapted.eventually_bad a b B C j s d k,
    adapted_cases ha hb hB hC j s A F ((k + 1) * 12) hF hred hc hdet]
    with D ht hg
  intro G h
  obtain ⟨G', ⟨w, hw⟩, h'⟩ := ht G h
  exact (hg (G:=G') w hw h').imp_right (Or.imp_right (fun h => ⟨G', h⟩))

end Chowla.Terminal
