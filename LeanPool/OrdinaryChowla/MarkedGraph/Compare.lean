/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Orbit
public import LeanPool.OrdinaryChowla.MarkedGraph.Rates
public import LeanPool.OrdinaryChowla.Pair.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous subgroup comparisons on the terminal graph -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The same comparison budget works on every edge. It remains valid
after arbitrary edge deletions. -/
def Comparisons {s d : ℕ} {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p, q) ∈ E i n →
    Pair.Compared G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (rate D.x l))

theorem Comparisons.sub {s d l : ℕ} {ι : Type*} {G : Geometry s d}
    {z : ι → ℕ} {T : ι → Nil G} {E E' : Lift.Edges ι}
    (h : Comparisons D G z T E l) (he : E' ≤ E) :
    Comparisons D G z T E' l :=
  fun {i n _ _} h' => h (he i n h')

theorem graph_comparisons (hb : 0 < b) (j s A k : ℕ) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} {ι : Type*} [Fintype ι]
      {z : ι → ℕ} {f : ι → Word} {E : Lift.Edges ι} (T : ι → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      (∀ i, Native G D.h (log (rate D.x k)) (z i) (f i) (T i)) →
      (∀ i, VerticalTest (T i)) → Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
        Comparisons D G z T E ((k + 1) * A) := by
  filter_upwards [scene_scale, comparison_budget hb A k hk] with D hs hbudget
  obtain ⟨hl, he, hw, ht⟩ := hbudget
  intro d G ι _ z f E T w hadapt hn hv hg i n p q hed
  have hq := (hg.positions.band q (hg.positions.labels hed).2).1
  have hp := hc w hadapt (hn i) (hn n) (hv i) (hv n) hs.qpos hq hl he hw (hg.large hed)
  exact hp.mono (zero_lt_one.trans_le hs.wide) ht

/-- Combine vertex extraction and the comparison on every retained edge.
The graph threshold and comparison budget are independent of dimension. -/
theorem native_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k + 3) * A) := by
  filter_upwards [native_graph_of ha hb hB hC j s k k hs hk hdet,
    graph_comparisons (show 0 < b by linarith only [hb]) j s A (k + 2) (by omega) hc,
    log_rad_tendsto.eventually_ge_atTop 1] with D hg ht hr
  intro d G V f T w hadapt hV hy hl hn hv
  obtain ⟨E, hE⟩ := hg (G:=G) V f hV hy hl (fun i => ⟨T i, hn i⟩)
  have hmono := Real.log_le_log (rate_pos D.x k) (rate_mono hr (show k ≤ k + 2 by omega))
  exact ⟨E, hE, ht T w hadapt (fun i => (hn i).mono hmono) hv hE⟩

end Chowla.Terminal
