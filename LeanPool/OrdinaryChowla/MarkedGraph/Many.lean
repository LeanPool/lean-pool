/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Passing from many vertically nontrivial tests to comparison data -/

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

/-- The subgroup comparison is simultaneous for the chosen tests.
Any additional property of the selected observables passes through unchanged. -/
theorem many_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      ∀ (P : Nil G → Prop), (∀ T, P T → VerticalTest T) →
      D.Many (rate D.x k)
        (fun u f => ∃ t : Nil G, Native G D.h (log (rate D.x k)) u f t ∧ P t) →
      ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
        Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ rate D.x k * V.card ∧
        (∀ i : V, D.Large (rate D.x k) i.val (f i)) ∧
        (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) ∧
        (∀ i, P (T i)) ∧
        Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) ∧
        Comparisons D G (fun i : V => i.val) T E ((k + 3) * A) := by
  filter_upwards [native_comparisons_of ha hb hB hC j s A k hs hk hc hdet] with D h
  intro d G w hw P hv hm
  obtain ⟨V, hV, hy, ht⟩ := hm.data
  choose f hf using fun i : V => ht i.val i.property
  choose T hT using fun i => (hf i).1
  have hlarge := fun i => (hf i).2
  have hnative := fun i => (hT i).1
  have hP := fun i => (hT i).2
  obtain ⟨E, hg, he⟩ := h (G:=G) V f T w hw hV hy hlarge hnative (fun i => hv _ (hP i))
  exact ⟨V, f, T, E, hV, hy, hlarge, hnative, hP, hg, he⟩

end Chowla.Terminal
