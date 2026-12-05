/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.Interface
import LeanPool.WeightedClockIdentifiability.Headline.C109Headline

/-! The kernel proof of the general fixed-table theorem on the source model. -/

namespace C109Palomar

/-- The proof uses the same endpoints and labels in the larger ambient graph. -/
def proofLayout {n N : ℕ} {E : Type*} (T : Topology n N E) :
    C109ControlledOrigin.Layout (n := n) T.src T.dst :=
  ⟨T.vertex,T.label,T.source,T.target⟩

/-- Interpret the exact Challenge experiment in the proof library. -/
def proofModel {n N : ℕ} {E : Type*} (x : Model n N E) :
    C109PhysicalReadout.Model n N E :=
  ⟨x.graph.src,x.graph.dst,proofLayout x.graph,x.f,x.r,x.gain,x.hf,x.hr,x.hg,x.graph.connected⟩

end C109Palomar

@[expose] public section

namespace C109Palomar

universe v

/-- Theorem 1 of the v0.4 manuscript for every cycle length n + 3, a fixed
connected simple reference graph, and any fixed positive weight vector. -/
theorem generic_fixed_table_identification {n N : ℕ} {E : Type*} [Fintype E]
    (T : Topology n N E) (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    ∃ G : MvPolynomial (E × Bool) ℝ,
      let S : Set (E × Bool → ℝ) := {z | (∀ q, 0 < z q) ∧ MvPolynomial.eval z G ≠ 0}
      IsOpen S ∧ S.Nonempty ∧ {z | ∀ q, 0 < z q} ⊆ closure S ∧
      ∀ (f r : E → ℝ) (R : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
        (hR : 0 < R ∧ R ≤ W 0),
        rates f r ∈ S →
        ∀ {M : ℕ} {F : Type v} [Fintype F] [DecidableEq F]
          (y : Model n M F) (V : Fin (M + 1) → ℝ), (∀ i, 0 < V i) → y.gain ≤ V 0 →
          let x : Model n N E := ⟨T,f,r,R,hf,hr,hR.1⟩
          SameTable x y W V →
          (∀ d, (∀ i, 0 < 1 + d i) → read x W d = read y V d) ∧ affinity x = affinity y := by
  obtain ⟨G,hO,hN,hD,hU⟩ := C109Headline.theorem1 (proofLayout T) T.connected W hW
  refine ⟨G,hO,hN,hD,?_⟩
  intro f r R hf hr hR hx M F _ _ y V hV _
  dsimp only
  intro hobs
  exact hU f r R hf hr hR.1 hx (proofModel y) V hV hobs

end C109Palomar

end
