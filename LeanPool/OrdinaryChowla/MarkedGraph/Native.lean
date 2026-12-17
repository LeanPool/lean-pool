/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Compare
public import LeanPool.OrdinaryChowla.Direct.Product
public import LeanPool.OrdinaryChowla.Direct.Operations
public import LeanPool.OrdinaryChowla.Direct.NativeDetector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform graph estimates for native orbit tests -/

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

theorem native_detector (s : ℕ) : NativeDetector s := by
  obtain ⟨c, _, hdet⟩ := Direct.exists_cyclic_native s
  obtain ⟨A, hA, hprod⟩ := NativeWord.exists_mul
  refine ⟨c, A, hA, ?_⟩
  intro p q hp hpq u v hu hv a b x
  have hp' : 0 ≤ p := by linarith only [hp]
  exact hdet q ((show 0 ≤ (p + A) ^ A by positivity).trans hpq) _
    ((hprod hp _ _ (hu.affine b (b * x : ℕ)).conj (hv.affine a (a * x : ℕ))).mono hpq)

theorem native_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (rate D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) :=
  native_graph_of ha hb hB hC j s k t hs hk (native_detector s)

theorem native_graphical (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x t))) →
        D.Graphical (rate D.x k) (1 / rate D.x (k + 2))
          (NativeTest G D.h (log (rate D.x t))) := by
  filter_upwards [native_graph ha hb hB hC j s k t hs hk] with D hg
  intro d G h
  exact h.graphical (hg (G:=G))

theorem native_comparisons (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k + 3) * A) :=
  native_comparisons_of ha hb hB hC j s A k hs hk hc (native_detector s)

end Chowla.Terminal
