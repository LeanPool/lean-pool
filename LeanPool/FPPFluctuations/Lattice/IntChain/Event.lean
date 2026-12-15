/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Costs
import LeanPool.FPPFluctuations.Lattice.IntEpiProps
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp

/-!
Closed finite-chain events in the strip epigraph space. The endpoint can vary in the ambient
space so that rounding errors in the discrete terminal coordinate can be sent to zero.
-/

public section

namespace FPPLattice

open Set
open scoped BigOperators

/-- A chain from zero back to zero with nonnegative tilted costs and a variation budget. -/
@[expose] noncomputable def intEpiChainEvent (k : ℕ) (γ A D : ℝ) :
    Set (Fin k → intEpiSpace) :=
  {E | ∃ (x : Fin (k + 1) → ℝ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
    x 0 = 0 ∧ x (Fin.last k) = 0 ∧ a 0 = 0 ∧
    intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
    (∀ i, 0 ≤ z i ∧ intEpiReach (E i) (x i.castSucc) (x i.succ)
      (z i + γ * (x i.succ - x i.castSucc))) ∧
    ∑ i : Fin k, z i ≤ A * Real.sqrt k}

/-- The bounded-cost version of a chain with the terminal coordinate alongside the layers. -/
@[expose] def intEpiIntervalChain (k : ℕ) (γ S V l U : ℝ) :
    Set (ℝ × (Fin k → intEpiSpace)) :=
  {p | ∃ (x : Fin (k + 1) → ℝ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
    x 0 = 0 ∧ x (Fin.last k) = p.1 ∧ a 0 = 0 ∧ intEpiChainInCells a x ∧
    intVariation a ≤ V ∧
    (∀ i, z i ∈ Icc l U ∧ intEpiReach (p.2 i) (x i.castSucc) (x i.succ)
      (z i + γ * (x i.succ - x i.castSucc))) ∧ ∑ i, z i ≤ S}

private theorem int_chain_label_abs_le {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : a 0 = 0)
    (i : Fin (k + 1)) : |(a i : ℝ)| ≤ (i : ℕ) * (intVariation a : ℝ) := by
  induction i using Fin.induction with
  | zero => simp [ha]
  | succ i ih =>
    have hstep : |(a i.succ : ℝ) - a i.castSucc| ≤ (intVariation a : ℝ) := by
      have h := Finset.single_le_sum
        (f := fun j : Fin k => (a j.succ - a j.castSucc).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change (a i.succ - a i.castSucc).natAbs ≤ intVariation a at h
      have hInt : |a i.succ - a i.castSucc| ≤ (intVariation a : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h
      exact_mod_cast hInt
    calc
      |(a i.succ : ℝ)| ≤ |(a i.succ : ℝ) - a i.castSucc| + |(a i.castSucc : ℝ)| := by
        simpa only [sub_add_cancel] using
          abs_add_le ((a i.succ : ℝ) - a i.castSucc) (a i.castSucc : ℝ)
      _ ≤ (intVariation a : ℝ) + (i : ℕ) * (intVariation a : ℝ) := add_le_add hstep ih
      _ = _ := by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem int_chain_finite_labels (k : ℕ) (V : ℝ) :
    {a : Fin (k + 1) → ℤ | a 0 = 0 ∧ (intVariation a : ℝ) ≤ V}.Finite := by
  let M : ℤ := ⌈(k : ℝ) * max V 0⌉
  refine (Set.Finite.pi (fun _ : Fin (k + 1) => finite_Icc (-M) M)).subset ?_
  rintro a ⟨ha, hV⟩ i _
  have hi : (i.val : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hM : (k : ℝ) * max V 0 ≤ M := Int.le_ceil _
  have h := (int_chain_label_abs_le a ha i).trans
    ((mul_le_mul hi (hV.trans (le_max_left _ _)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hM)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem int_chain_isClosed_fixed_labels {k : ℕ} (a : Fin (k + 1) → ℤ)
    (γ S l U : ℝ) :
    IsClosed {p : ℝ × (Fin k → intEpiSpace) |
      ∃ (x : Fin (k + 1) → ℝ) (z : Fin k → ℝ),
        x 0 = 0 ∧ x (Fin.last k) = p.1 ∧ intEpiChainInCells a x ∧
        (∀ i, z i ∈ Icc l U ∧ intEpiReach (p.2 i) (x i.castSucc) (x i.succ)
          (z i + γ * (x i.succ - x i.castSucc))) ∧ ∑ i, z i ≤ S} := by
  let X := Set.pi univ (fun j => Icc (a j : ℝ) (a j + 1 : ℝ))
  let Z := Set.pi univ (fun _ : Fin k => Icc l U)
  let W := X ×ˢ Z
  have hW : IsCompact W :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let T := (ℝ × (Fin k → intEpiSpace)) × W
  let x (p : T) := p.2.val.1
  let z (p : T) := p.2.val.2
  have hx (i : Fin (k + 1)) : Continuous fun p : T => x p i := by
    exact (continuous_apply i).comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))
  have hz (i : Fin k) : Continuous fun p : T => z p i := by
    exact (continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))
  have hreach (i : Fin k) :
      IsClosed {p : T | intEpiReach (p.1.2 i) (x p i.castSucc) (x p i.succ)
        (z p i + γ * (x p i.succ - x p i.castSucc))} := by
    let f (p : T) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
      (p.1.2 i, ((x p i.castSucc, x p i.succ,
        z p i + γ * (x p i.succ - x p i.castSucc)) : ℝ × ℝ × ℝ))
    have hf : Continuous f :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
        (OnePoint.continuous_coe.comp ((hx i.castSucc).prodMk ((hx i.succ).prodMk
          ((hz i).add (continuous_const.mul ((hx i.succ).sub (hx i.castSucc)))))))
    exact int_isClosed_epiIncidence.preimage hf
  have hall : IsClosed {p : T | ∀ i, intEpiReach (p.1.2 i) (x p i.castSucc) (x p i.succ)
      (z p i + γ * (x p i.succ - x p i.castSucc))} := by
    simpa only [ofPred_forall] using isClosed_iInter hreach
  let C : Set T := {p | x p 0 = 0 ∧ x p (Fin.last k) = p.1.1 ∧
    (∀ i, intEpiReach (p.1.2 i) (x p i.castSucc) (x p i.succ)
      (z p i + γ * (x p i.succ - x p i.castSucc))) ∧ ∑ i, z p i ≤ S}
  have hC : IsClosed C :=
    (isClosed_eq (hx 0) continuous_const).inter
      ((isClosed_eq (hx (Fin.last k)) (continuous_fst.comp continuous_fst)).inter
        (hall.inter
          (isClosed_le (continuous_finsetSum Finset.univ (fun i _ => hz i)) continuous_const)))
  have hproj := isClosedMap_fst_of_compactSpace (Y := W) C hC
  convert hproj using 1
  ext p
  constructor
  · rintro ⟨x', z', hstart, hend, hcells, hstep, hsum⟩
    exact ⟨(p, ⟨(x', z'), fun i _ => hcells i, fun i _ => (hstep i).1⟩),
      ⟨hstart, hend, fun i => (hstep i).2, hsum⟩, rfl⟩
  · rintro ⟨⟨p', w⟩, ⟨hstart, hend, hstep, hsum⟩, rfl⟩
    exact ⟨w.val.1, w.val.2, hstart, hend, fun i => w.prop.1 i (mem_univ i),
      fun i => ⟨w.prop.2 i (mem_univ i), hstep i⟩, hsum⟩

/-- Bounded tilted costs permit compact projection for each of the finitely many label lists. -/
theorem int_isClosed_epiIntervalChain (k : ℕ) (γ S V l U : ℝ) :
    IsClosed (intEpiIntervalChain k γ S V l U) := by
  let fixed (a : Fin (k + 1) → ℤ) : Set (ℝ × (Fin k → intEpiSpace)) :=
    {p | ∃ (x : Fin (k + 1) → ℝ) (z : Fin k → ℝ),
      x 0 = 0 ∧ x (Fin.last k) = p.1 ∧ intEpiChainInCells a x ∧
      (∀ i, z i ∈ Icc l U ∧ intEpiReach (p.2 i) (x i.castSucc) (x i.succ)
        (z i + γ * (x i.succ - x i.castSucc))) ∧ ∑ i, z i ≤ S}
  have heq : intEpiIntervalChain k γ S V l U =
      ⋃ a ∈ {a | a 0 = 0 ∧ (intVariation a : ℝ) ≤ V}, fixed a := by
    ext p
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨x, z, a, hstart, hend, ha, hcells, hvar, hstep, hsum⟩
      exact ⟨a, ⟨ha, hvar⟩, x, z, hstart, hend, hcells, hstep, hsum⟩
    · rintro ⟨a, ⟨ha, hvar⟩, x, z, hstart, hend, hcells, hstep, hsum⟩
      exact ⟨x, z, a, hstart, hend, ha, hcells, hvar, hstep, hsum⟩
  rw [heq]
  exact (int_chain_finite_labels k V).isClosed_biUnion
    (fun a _ => int_chain_isClosed_fixed_labels a γ S l U)

theorem int_isClosed_epiChainEvent (k : ℕ) (γ A D : ℝ) :
    IsClosed (intEpiChainEvent k γ A D) := by
  let S := A * Real.sqrt k
  have heq : intEpiChainEvent k γ A D =
      (fun E : Fin k → intEpiSpace => ((0 : ℝ), E)) ⁻¹'
        intEpiIntervalChain k γ S (D * k) 0 S := by
    ext E
    constructor
    · rintro ⟨x, z, a, hstart, hend, ha, hcells, hvar, hstep, hsum⟩
      refine ⟨x, z, a, hstart, hend, ha, hcells, hvar, fun i => ?_, hsum⟩
      have hi : z i ≤ ∑ j, z j :=
        Finset.single_le_sum (fun j _ => (hstep j).1) (Finset.mem_univ i)
      exact ⟨⟨(hstep i).1, hi.trans hsum⟩, (hstep i).2⟩
    · rintro ⟨x, z, a, hstart, hend, ha, hcells, hvar, hstep, hsum⟩
      exact ⟨x, z, a, hstart, hend, ha, hcells, hvar,
        fun i => ⟨(hstep i).1.1, (hstep i).2⟩, hsum⟩
  rw [heq]
  exact (int_isClosed_epiIntervalChain k γ S (D * k) 0 S).preimage
    (continuous_const.prodMk continuous_id)

end FPPLattice
