/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.FiberPinnedGraphCores.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Sum

/-!
# The 11-Vertex Grötzsch Graph `μ(C₅)`

This module constructs the Grötzsch graph (the Mycielskian of the 5-cycle `C₅`) on the vertex set
`{v_t : t ∈ ℤ/5ℤ} ⊔ {u_t : t ∈ ℤ/5ℤ} ⊔ {w}` and verifies the three hypotheses needed by Theorem 1
(`FiberPinning.theorem_fiberPinned_counterexample`):

* `grotzschVertex_card`: `|V(μ(C₅))| = 11`.
* `grotzsch_connected`: every vertex reaches the apex `w` in at most two steps.
* `grotzsch_triangleFree`: `μ(C₅)` is triangle-free.
* `grotzsch_not_three_colorable`: `χ(μ(C₅)) ≥ 4` via Mycielski's recolouring reduction to `C₅`.
-/

@[expose] public section

namespace OkrasaRzazewski1906

/-- Vertices of the 11-vertex Grötzsch graph `μ(C₅)`: the 5-cycle `cycle t` (`v_t`), the shadow
independent set `shadow t` (`u_t`), and the apex `apex` (`w`). -/
inductive GrotzschVertex : Type
  | cycle (t : ZMod 5)
  | shadow (t : ZMod 5)
  | apex
  deriving DecidableEq

/-- Explicit equivalence between `GrotzschVertex` and `(ZMod 5 ⊕ ZMod 5) ⊕ Unit`. -/
def grotzschVertexEquiv : GrotzschVertex ≃ (ZMod 5 ⊕ ZMod 5) ⊕ Unit where
  toFun
    | .cycle t => Sum.inl (Sum.inl t)
    | .shadow t => Sum.inl (Sum.inr t)
    | .apex => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl t) => .cycle t
    | Sum.inl (Sum.inr t) => .shadow t
    | Sum.inr () => .apex
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun x => by rcases x with (t | t) | ⟨⟩ <;> rfl

instance : Finite GrotzschVertex :=
  Finite.of_equiv _ grotzschVertexEquiv.symm

/-- The Grötzsch graph has `11` vertices. -/
theorem grotzschVertex_card : Nat.card GrotzschVertex = 11 := by
  rw [Nat.card_congr grotzschVertexEquiv]
  simp [Nat.card_eq_fintype_card]

/-- Adjacency on the 5-cycle `C₅` indexed by `ZMod 5`. -/
def c5Adj (t t' : ZMod 5) : Prop :=
  t' = t + 1 ∨ t = t' + 1

private lemma c5Adj_no_triangle :
    ∀ x y z : ZMod 5, c5Adj x y → c5Adj y z → c5Adj x z → False := by
  unfold c5Adj
  decide

/-- Adjacency relation of the Grötzsch graph `μ(C₅)`: `v_t ~ v_{t+1}`, `u_t ~ v_{t±1}`, and
`w ~ u_t`. -/
def grotzschAdj : GrotzschVertex → GrotzschVertex → Prop
  | .cycle t, .cycle t' => c5Adj t t'
  | .shadow t, .cycle t' => c5Adj t t'
  | .cycle t, .shadow t' => c5Adj t t'
  | .apex, .shadow _ => True
  | .shadow _, .apex => True
  | _, _ => False

/-- The 11-vertex Grötzsch graph `μ(C₅)`. -/
def grotzschGraph : SimpleGraph GrotzschVertex where
  Adj := grotzschAdj
  symm := ⟨fun x y h => by
    cases x <;> cases y
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨fun x h => by
    cases x with
    | cycle t =>
        have hne : ∀ a : ZMod 5, a ≠ a + 1 := by decide
        rcases h with h' | h' <;> exact hne t h'
    | shadow _ => exact h
    | apex => exact h⟩

/-- The Grötzsch graph is connected: every vertex reaches the apex in at most two steps. -/
theorem grotzsch_connected : grotzschGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.apex, fun v => ?_⟩
  cases v with
  | apex => exact SimpleGraph.Reachable.refl GrotzschVertex.apex
  | shadow t =>
      exact SimpleGraph.Adj.reachable (show grotzschGraph.Adj .apex (.shadow t) from trivial)
  | cycle t =>
      have h1 : grotzschGraph.Adj .apex (.shadow (t + 1)) := trivial
      have h2 : grotzschGraph.Adj (.shadow (t + 1)) (.cycle t) := Or.inr rfl
      exact h1.reachable.trans h2.reachable

/-- The Grötzsch graph is triangle-free. -/
theorem grotzsch_triangleFree :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g grotzschGraph) := by
  rintro ⟨f⟩
  have h01 : grotzschGraph.Adj (f 0) (f 1) := f.map_rel (by decide)
  have h12 : grotzschGraph.Adj (f 1) (f 2) := f.map_rel (by decide)
  have h02 : grotzschGraph.Adj (f 0) (f 2) := f.map_rel (by decide)
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
    rw [h0, h1] at h01 <;> rw [h1, h2] at h12 <;> rw [h0, h2] at h02
  all_goals
    first
    | exact h01.elim
    | exact h12.elim
    | exact h02.elim
    | exact c5Adj_no_triangle _ _ _ h01 h12 h02

/-- The Grötzsch graph is not 3-colourable (Mycielski's recolouring reduction to `C₅`). -/
theorem grotzsch_not_three_colorable :
    ¬ Nonempty (grotzschGraph →g (⊤ : SimpleGraph (Fin 3))) := by
  rintro ⟨f⟩
  let g : ZMod 5 → Fin 3 := fun t =>
    if f (.cycle t) = f .apex then f (.shadow t) else f (.cycle t)
  have hg_ne : ∀ t : ZMod 5, g t ≠ f .apex := by
    intro t
    by_cases h : f (.cycle t) = f .apex
    · simp only [g, h, ↓reduceIte]
      exact f.map_rel (show grotzschGraph.Adj (.shadow t) .apex from trivial)
    · simp only [g, h, ↓reduceIte]
      exact h
  have hg_adj : ∀ t : ZMod 5, g t ≠ g (t + 1) := by
    intro t
    have hcc : f (.cycle t) ≠ f (.cycle (t + 1)) :=
      f.map_rel (show grotzschGraph.Adj (.cycle t) (.cycle (t + 1)) from Or.inl rfl)
    by_cases h1 : f (.cycle t) = f .apex
    · have h2 : f (.cycle (t + 1)) ≠ f .apex := fun h2 => hcc (h1.trans h2.symm)
      simp only [g, h1, h2, ↓reduceIte]
      exact f.map_rel (show grotzschGraph.Adj (.shadow t) (.cycle (t + 1)) from Or.inl rfl)
    · by_cases h2 : f (.cycle (t + 1)) = f .apex
      · simp only [g, h1, h2, ↓reduceIte]
        exact f.map_rel (show grotzschGraph.Adj (.cycle t) (.shadow (t + 1)) from Or.inl rfl)
      · simp only [g, h1, h2, ↓reduceIte]
        exact hcc
  have htwo : ∀ c x y z : Fin 3, x ≠ c → y ≠ c → z ≠ c → x ≠ y → y ≠ z → x = z := by
    intro c x y z h1 h2 h3 h4 h5
    have h1' : x.val ≠ c.val := fun h => h1 (Fin.ext h)
    have h2' : y.val ≠ c.val := fun h => h2 (Fin.ext h)
    have h3' : z.val ≠ c.val := fun h => h3 (Fin.ext h)
    have h4' : x.val ≠ y.val := fun h => h4 (Fin.ext h)
    have h5' : y.val ≠ z.val := fun h => h5 (Fin.ext h)
    exact Fin.ext (by omega)
  have h02 : g 0 = g 2 :=
    htwo (f .apex) (g 0) (g 1) (g 2) (hg_ne 0) (hg_ne 1) (hg_ne 2) (hg_adj 0) (hg_adj 1)
  have h24 : g 2 = g 4 :=
    htwo (f .apex) (g 2) (g 3) (g 4) (hg_ne 2) (hg_ne 3) (hg_ne 4) (hg_adj 2) (hg_adj 3)
  have h40 : g 4 ≠ g 0 := by
    have h41 : (4 : ZMod 5) + 1 = 0 := by decide
    simpa [h41] using hg_adj 4
  exact h40 (h02.trans h24).symm

end OkrasaRzazewski1906

end
