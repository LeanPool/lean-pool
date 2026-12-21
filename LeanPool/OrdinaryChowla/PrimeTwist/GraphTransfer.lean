/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.RawGraph
public import LeanPool.OrdinaryChowla.PrimeTwist.ChartGraph
public import LeanPool.OrdinaryChowla.CentralLift.Terminal

/-!
# Transferring the actual iterated lift

The support condition keeps the mass unchanged upon restriction to
the retained vertices. The comparison correction supplies exactly
the coefficient divisibility consumed by rational clearance.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}

omit [Fintype α] [DecidableEq ι] in
theorem support_count {E : Edges ι} {V : Finset ι}
    (h : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → x ∈ V ∧ y ∈ V) :
    countEdges E univ univ = countEdges E V V := by
  have he : ∀ x y, x ∉ V ∨ y ∉ V → (E x y).card = 0 := by
    intro x y hx
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p, q⟩, hpq⟩
    exact hx.elim (fun h' => h' (h hpq).1) (fun h' => h' (h hpq).2)
  unfold countEdges
  congr 1
  symm
  calc
    _ = ∑ x ∈ V, ∑ y : ι, (E x y).card :=
      sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ hy => he x y (.inr hy)
    _ = _ := sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => he x y (.inl hx)

omit [Fintype α] in
theorem terminal_mass (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q) (hp : 0 < ((dyadicPrimes F.pos.Q).card : ℝ)) :
    CentralLift.sideSize d ^ 2 * Y ≤ edgeMass F.pos.Q G V := by
  have h := g.mass
  rw [support_count g.support] at h
  change CentralLift.sideSize d ^ 2 * (Y * (F.pos.P.card : ℝ) ^ 2) ≤ countEdges G V V at h
  rw [hP] at h
  rw [edgeMass, le_div_iff₀ (by positivity), mul_assoc]
  exact h

/-- Each labelled edge admits integral corrections and a polynomial comparison. -/
def OriginalEdges (F : CentralLift.Geometry ι α) (B : Bracket α)
    (K h : ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) : Prop :=
  ∀ ⦃i j p q⦄, (p, q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B F.pos.d (v i) (v j) (z i) (z j) p q c D K
        (h * F.pos.X i / q) (h / F.pos.Q)) ∧ F.Comp F.base (i, p) (j, q) c D

theorem terminal_raw (g : CentralLift.Terminal F Y d E G V M τ)
    {B : Bracket α} {W : α → ℝ} {A : ℕ} {K h : ℝ}
    {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d A K h Y (F.pos.X i) (v i)) :
    RawGraph B W F.pos.d A M K h Y F.pos.Q F.pos.X v z τ G V := by
  refine ⟨g.support, hv, ?_⟩
  intro i j p q hpq
  obtain ⟨c, D, hh, hc⟩ := he (g.sub i j hpq)
  have hl := g.correction.2 hpq hc
  exact ⟨c, D, hh, fun s hs hs' => hl s hs hs'⟩

end Chowla.PrimeTwist.Spectrum
