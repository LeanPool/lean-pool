/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.Exploration.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2

/-! Ordered offers, switch witnesses, and first-request copy data for the power argument
(power.tex l.359–367, 463–467 and intrinsic.tex l.273–292). -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- Ordered competing offer domains with the required Lipschitz price bounds. -/
@[expose] def PowOrderedOffers (μ : PtNorm 1) (κ : ℝ)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) : Prop :=
  (∀ a b : ℤ, |f a - f b| ≤ (μ.val (pt2 0 1) - κ) * |(a : ℝ) - b|) ∧
  ((∃ i j : ℤ, i < j ∧ I₁ = {i} ∧ I₂ = {j}) ∨
    (∃ i j : ℤ, i ≤ j ∧ I₁ = Finset.Icc i j ∧ I₂ = I₁ ∧
      StrictMonoOn (fun a => g₁ a - g₂ a) (↑I₁ : Set ℤ) ∧
      (∀ a b : ℤ, |g₁ a - g₁ b| ≤ (μ.val (pt2 0 1) - κ) * |(a : ℝ) - b|) ∧
      (∀ a b : ℤ, |g₂ a - g₂ b| ≤ (μ.val (pt2 0 1) - κ) * |(a : ℝ) - b|)))

/-- Strip competition with the two entry offers and the shared terminal prices. -/
@[expose] def powCompetition (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) :
    StripCompetition :=
  ⟨n, I₁, I₂, g₁, g₂, f⟩

/-- Local move charge given by ten plus the weights of the selected nearby strip edges. -/
@[expose] noncomputable def powMoveCharge (n : ℕ) (m : ℕ) (x : Vertex 1) (ω : Config 1) : ℝ :=
  open scoped Classical in
  10 + ∑' e : Edge 1,
    if e ∈ stripEdgeSet 0 n ∧
        ∃ u v : Vertex 1, |u.1 - x.1| ≤ 3 ∧ |u.2 0 - x.2 0| ≤ (m : ℤ) + 3 ∧
          e.val = Sym2.mk u v then (ω e : ℝ) else 0

/-- The first offer has strictly smaller arrival cost at `x` after accounting for the lag. -/
@[expose] def PowStrictFirst (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ)
    (lag : ℝ) (ω : Config 1) (x : Vertex 1) : Prop :=
  famArrival n ω I₁ g₁ x < famArrival n ω I₂ g₂ x + (lag : EReal)

/-- The second offer has strictly smaller arrival cost at `x` after accounting for the lag. -/
@[expose] def PowStrictSecond (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ)
    (lag : ℝ) (ω : Config 1) (x : Vertex 1) : Prop :=
  famArrival n ω I₂ g₂ x + (lag : EReal) < famArrival n ω I₁ g₁ x

/-- Fill the destination with its copied weight when present and its fresh weight otherwise. -/
@[expose] def powFill (copy : Edge 1 → Option (Edge 1)) (ω ξ : Config 1) : Config 1 :=
  fun e => (copy e).elim (ξ e) ω

/-- A copy map realizes the first qualifying donor at each destination in an injective edge
order. -/
@[expose] def PowCopyTrace (n m : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ)
    (lag : ℝ) (ω : Config 1) (copy : Edge 1 → Option (Edge 1)) : Prop :=
  ∃ rank : Edge 1 → ℕ, Function.Injective rank ∧
    (∀ e d : Edge 1, copy d = some e ↔
      let proposes := fun e : Edge 1 => e ∈ stripEdgeSet 0 n ∧
        d = shiftDest (-(m : ℤ)) (edgeLabel 0 n ω
          (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
          (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag) e) e
      proposes e ∧ ∀ e', proposes e' → rank e ≤ rank e')

/-- Positive difference between the replacement and original weights of a moved dart. -/
@[expose] noncomputable def powEdgeExcess (move : Bool) (m : ℕ) (ω ξ : Config 1)
    (u v : Vertex 1) : ℝ≥0∞ :=
  let step := if move then vtx 0 (-(m : ℤ)) else 0
  ∑' e : Edge 1, ∑' d : Edge 1,
    if e.val = Sym2.mk u v ∧ d.val = Sym2.mk (u + step) (v + step) then
      ENNReal.ofReal ((ξ d : ℝ) - ω e) else 0

/-- The two-offer minimum after translating the first family and the corresponding prices. -/
@[expose] noncomputable def powShiftedTwoMin (n m : ℕ) (ω : Config 1)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (lag : ℝ) : EReal :=
  min (famMin n ω (I₁.image (fun i => i - (m : ℤ)))
    (fun i => g₁ (i + m)) (fun y => f (y + m)))
    (famMin n ω I₂ g₂ f + (lag : EReal))

/-- The cost separation and order conditions for switching between the two offers. -/
@[expose] def PowSwitch (n : ℕ) (sep : ℝ) (ω : Config 1)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (lag : ℝ) : Prop :=
  let u₁ := famMin n ω I₁ g₁ f
  let u₂ := famMin n ω I₂ g₂ f
  u₁ + 1 < u₂ + lag ∧ u₂ + lag < u₁ + 2 ∧
  ∃ (i j y : ℤ) (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ),
    i ∈ I₁ ∧ j ∈ I₂ ∧ sep ≤ (j : ℝ) - i ∧ r < q.length ∧
    IsStripWalk 0 n q ∧ q.IsPath ∧ walkCost ω q = stripTime 0 n ω (vtx 0 j) (vtx n y) ∧
    ((g₂ j + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤ u₂ + 1 ∧
    (∀ v ∈ q.support, famArrival n ω I₂ g₂ v =
      (stripTime 0 n ω (vtx 0 j) v : EReal) + ↑(g₂ j)) ∧
    (∀ l : ℕ, l ≤ r → PowStrictSecond n I₁ I₂ g₁ g₂ lag ω (q.getVert l)) ∧
    (∀ l : ℕ, r < l → l ≤ q.length → PowStrictFirst n I₁ I₂ g₁ g₂ lag ω (q.getVert l)) ∧
    famArrival n ω I₁ g₁ (q.getVert (r + 1)) =
      (stripTime 0 n ω (vtx 0 i) (q.getVert (r + 1)) : EReal) + ↑(g₁ i)

end FPPLattice
