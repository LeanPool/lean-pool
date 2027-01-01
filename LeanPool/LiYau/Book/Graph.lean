/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Lipschitz
public import LeanPool.LiYau.Form.Core

/-! # The Sobolev graph obtained by closing compact Lipschitz functions on the book -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

/-- The real L² space for the book reference measure. -/
abbrev H (N d : ℕ) := Lp ℝ 2 (μ N d)
/-- The L² space of Euclidean page gradients over the book. -/
abbrev V (N d : ℕ) := Lp (Flat d) 2 (μ N d)
/-- The Hilbert product of the values and gradients of functions on the book. -/
abbrev Ambient (N d : ℕ) := WithLp 2 (H N d × V N d)

/-- The graph of the page gradient on compactly supported Lipschitz functions. -/
def core (N d : ℕ) : Submodule ℝ (Ambient N d) where
  carrier := {a | ∃ f : Point N d → ℝ, (∃ K, LipschitzWith K f) ∧ HasCompactSupport f ∧
    ⇑a.fst =ᵐ[μ N d] f ∧ ⇑a.snd =ᵐ[μ N d] grad f}
  zero_mem' := by
    refine ⟨0,⟨0,LipschitzWith.const 0⟩,HasCompactSupport.zero,Lp.coeFn_zero _ _ _,?_⟩
    apply (Lp.coeFn_zero (Flat d) 2 (μ N d)).trans
    filter_upwards with x
    exact (norm_le_zero_iff.mp (grad_bound (LipschitzWith.const 0) x)).symm
  add_mem' := by
    rintro a b ⟨u,⟨K,c⟩,k,e,h⟩ ⟨v,⟨L,l⟩,m,q,w⟩
    exact ⟨u+v,⟨_,c.add l⟩,k.add m,(Lp.coeFn_add _ _).trans (e.add q),
      (Lp.coeFn_add _ _).trans ((h.add w).trans (grad_add c l).symm)⟩
  smul_mem' := by
    rintro r a ⟨u,⟨K,c⟩,k,e,h⟩
    refine ⟨r • u,⟨_,(r • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp c⟩,k.smul_left,?_,?_⟩
    · exact (Lp.coeFn_smul r _).trans (e.const_smul r)
    exact (Lp.coeFn_smul r _).trans ((h.const_smul r).trans (grad_smul c r).symm)

/-- The closure of the Lipschitz gradient graph in the Hilbert product. -/
abbrev graph (N d : ℕ) := (core N d).topologicalClosure
/-- The Hilbert space obtained by viewing the closed gradient graph as a subtype. -/
abbrev Space (N d : ℕ) := ↥(graph N d)

instance : CompleteSpace (Space N d) := (core N d).isClosed_topologicalClosure.completeSpace_coe

/-- Project an element of the closed gradient graph onto its L² function. -/
def value (N d : ℕ) : Space N d →L[ℝ] H N d :=
  (fstL 2 ℝ (H N d) (V N d)).comp (graph N d).subtypeL

/-- Project an element of the closed gradient graph onto its L² gradient. -/
def slopeL (N d : ℕ) : Space N d →L[ℝ] V N d :=
  (sndL 2 ℝ (H N d) (V N d)).comp (graph N d).subtypeL

theorem seq (a : Space N d) : ∃ u : ℕ → Space N d,
    (∀ n, (u n).val ∈ core N d) ∧ Tendsto u atTop (𝓝 a) := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show a.val ∈ closure (core N d : Set (Ambient N d)) from a.property)
  exact ⟨fun n => ⟨w n,(core N d).le_topologicalClosure (m n)⟩,m,tendsto_subtype_rng.mpr t⟩

/-- The book form whose energy pairs the weak page gradients in L². -/
def form (N d : ℕ) : FormData (μ N d) (Space N d) where
  j := value N d
  energy := (innerSL ℝ).bilinearComp (slopeL N d) (slopeL N d)

theorem pairing (a b : Space N d) : (form N d).energy a b =
    inner ℝ (slopeL N d a) (slopeL N d b) := rfl

theorem energy_self (a : Space N d) : (form N d).energy a a = ‖slopeL N d a‖ ^ 2 := by
  rw [pairing,real_inner_self_eq_norm_sq]

theorem graph_norm (a : Space N d) :
    ‖a‖^2 = ‖(form N d).j a‖^2 + (form N d).energy a a := by
  rw [energy_self]
  exact prod_norm_sq_eq_of_L2 a.val

end
end LiYau.Book
