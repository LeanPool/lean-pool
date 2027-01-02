/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Strip.Corner
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Backing.Make

/-! # Mean bounds for laws with backing -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

namespace Strip

variable {K : Type} [Field K] {C : Tariff K}
variable {s : Finset Plane} {k : ℕ}

variable {I O B D : Type} [Finite I] [Finite O] [Finite B] [Finite D]

variable {g : Gen K (I ⊕ O)} {h : Gen K (B ⊕ D)}

open scoped Classical in
lemma mean_bound (r : ℝ) (A : Law Site C) (hb : ∀ P ∈ A.support, Nonempty (Backing P))
    (hg : g.Full) (hh : h.Full) (ig : g.In s) (ih : h.In s)
    (card : Nat.card h.X = Nat.card (B ⊕ D)) (tile : h.Tiled k) :
    μ B * A.total r g + μ D * A.total r (g.rows Sum.inl) +
      μ I * A.total r h + μ O * A.total r (h.rows Sum.inl) -
      1000 * fog C r s k * μ (I ⊕ O) * μ (B ⊕ D) ≤
    A.total r (corner g h) := by
  rw [← A.const (1000 * _ * _ * _)]
  simp only [← A.avg_total, ← A.avg_const_mul, ← A.avg_add, ← A.avg_sub]
  refine A.mono ?_ (Price.total_bnd r (corner_full hg hh)) ?_
  · apply Bounded.sub _ (.const _)
    apply Bounded.add
    · apply Bounded.add
      · exact .add (.mul (.const _) (Price.total_bnd r hg))
          (.mul (.const _) (Price.total_bnd r (hg.rows Sum.inl_injective)))
      · exact .mul (.const _) (Price.total_bnd r hh)
    · exact .mul (.const _) (Price.total_bnd r (hh.rows Sum.inl_injective))
  · intro P hp
    obtain ⟨back⟩ := hb P hp
    exact backed r back hg hh ig ih card tile

end Strip

open scoped Classical in
lemma Law.good_of_backing {K : Type} [Field K] {C : Tariff K} (A : Law Site C)
    (hb : ∀ P ∈ A.support, Nonempty (Backing P))
    (ht : ∀ {X : Type} [Finite X] {V : View Site X} {s : X → ℝ}
      (_ : V.Separates) (_ : V.Score s) (T : X → K) (e : Site),
      A.score (V.map (· + e)) s T = A.score V s T) :
    A.Good where
  transl := ht
  strip hg hh ig ih card _ tile r := by
    have h := Strip.mean_bound r A hb hg hh ig ih card tile
    simp only [Strip.μ, Strip.fog, Strip.corner, Nat.card_sum, Nat.cast_add] at *
    linear_combination h

open scoped Classical in
instance : StripAPI where
  good_of_nonarch A hc := by
    refine A.good_of_backing (fun P _ => ⟨P.backingNonarch hc⟩) ?_
    intro X _ V s hv hs T e
    simp only [Law.score, Price.scoreReal, Price.sc_transl _ hc hv hs]
  strip_left hl _ _ _ _ _ _ _ _ _ _ _ hg hh ig ih card _ tile r := by
    have h := hl.strip hh hg ih ig card tile r
    rw [← Strip.corner, Strip.corner_swap, Strip.corner]
    simp only [Nat.card_sum, Nat.cast_add] at *
    linear_combination h

end OAI.NumberTheory.HeckeWeil.T
