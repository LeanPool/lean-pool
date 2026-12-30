/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import Mathlib.Basic.Real.Basic
public import LeanPool.FPPFluctuations.Lattice.CorCover.Tube
import LeanPool.FPPFluctuations.Lattice.IntSparseCount.Dividers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Hom.PowersetCard

/-! Enumeration of rounded chords and integer radius lists with bounded total. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Size bound for the grid in the finite cover at resolution `η`. -/
@[expose] noncomputable def corCoverGridBound (L η : ℝ) : ℕ := ⌈(L + 2) / η⌉₊

private def GridWalk (m B : ℕ) :=
  {x : Fin (m + 1) → ℤ // x 0 = 0 ∧ ∀ i : Fin m,
    x i.succ - x i.castSucc ∈ Finset.Icc (-(B : ℤ)) B}

private def gridIncrements {m B : ℕ} (x : GridWalk m B) (i : Fin m) :
    Finset.Icc (-(B : ℤ)) B :=
  ⟨x.val i.succ - x.val i.castSucc, x.prop.2 i⟩

private theorem gridIncrements_injective (m B : ℕ) :
    Function.Injective (gridIncrements (m := m) (B := B)) := by
  intro x y he
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => rw [x.prop.1, y.prop.1]
  | succ i ih =>
    have h := congrArg (fun p => (p i : ℤ)) he
    change x.val i.succ - x.val i.castSucc = y.val i.succ - y.val i.castSucc at h
    linarith only [h, ih]

private noncomputable instance (m B : ℕ) : Fintype (GridWalk m B) :=
  Fintype.ofInjective gridIncrements (gridIncrements_injective m B)

private theorem card_gridWalk (m B : ℕ) : Fintype.card (GridWalk m B) ≤ (2 * B + 1) ^ m := by
  have h := Fintype.card_le_of_injective _ (gridIncrements_injective m B)
  have hc : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hc] using h

private def RadiusList (m : ℕ) := {ρ : Fin m → ℕ // (∑ i, ρ i) ≤ 2 * m}

private def radiusDividers {m : ℕ} (r : RadiusList m) : Finset (Fin (2 * m + m)) :=
  Finset.univ.map (intSparseDividers (l := m) (D := 2 * m) r).toEmbedding

private theorem radiusDividers_injective (m : ℕ) :
    Function.Injective (radiusDividers (m := m)) := by
  intro a b hab
  apply intSparse_dividers_injective m (2 * m)
  have he (r : RadiusList m) :
      intSparseDividers r = (radiusDividers r).orderEmbOfFin (by simp [radiusDividers]) := by
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [he a, he b]
  congr 1

private noncomputable instance (m : ℕ) : Fintype (RadiusList m) :=
  Fintype.ofInjective radiusDividers (radiusDividers_injective m)

private theorem card_radiusList (m : ℕ) : Fintype.card (RadiusList m) ≤ 2 ^ (3 * m) := by
  have h := Fintype.card_le_of_injective _ (radiusDividers_injective m)
  simpa only [Fintype.card_finset, Fintype.card_fin, show 2 * m + m = 3 * m by omega] using h

/-- All the edges in the sampled square neighborhoods of a rounded chord list. -/
noncomputable def corCoverEdges (k : ℤ) (L η s : ℝ) {m : ℕ}
    (x y : Fin (m + 1) → ℤ) (ρ : Fin m → ℕ) : Finset (Edge 1) := by
  classical
  exact Finset.univ.biUnion fun i =>
    corCoverTube k (η * s * x i.castSucc) (η * s * y i.castSucc)
      (η * s * x i.succ) (η * s * y i.succ) ((L + 3) * s) (((ρ i : ℝ) + 3) * (η * s))

theorem mem_corCoverEdges {k : ℤ} {L η s : ℝ} {m : ℕ}
    {x y : Fin (m + 1) → ℤ} {ρ : Fin m → ℕ} (i : Fin m) {e : Edge 1}
    (h : e ∈ corCoverTube k (η * s * x i.castSucc) (η * s * y i.castSucc)
      (η * s * x i.succ) (η * s * y i.succ) ((L + 3) * s) (((ρ i : ℝ) + 3) * (η * s))) :
    e ∈ corCoverEdges k L η s x y ρ := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩

/-- The family contains the finite image of all valid rounded records. -/
noncomputable def corCoverFamily (k : ℤ) (L η s : ℝ) (m : ℕ) : Finset (Finset (Edge 1)) := by
  classical
  let B := corCoverGridBound L η
  exact ((Finset.univ : Finset ((GridWalk m B × GridWalk m B) × RadiusList m)).filter
    (fun p => ∀ i, ((p.2.val i : ℝ) + 3) * η ≤ 2 * L + 4)).image
      (fun p => corCoverEdges k L η s p.1.1.val p.1.2.val p.2.val)

theorem corCoverEdges_mem_family {k : ℤ} {L η s : ℝ} {m : ℕ}
    {x y : Fin (m + 1) → ℤ} {ρ : Fin m → ℕ}
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 0)
    (hx : ∀ i : Fin m, x i.succ - x i.castSucc ∈
      Finset.Icc (-(corCoverGridBound L η : ℤ)) (corCoverGridBound L η))
    (hy : ∀ i : Fin m, y i.succ - y i.castSucc ∈
      Finset.Icc (-(corCoverGridBound L η : ℤ)) (corCoverGridBound L η))
    (hρ : (∑ i, ρ i) ≤ 2 * m) (hρ' : ∀ i, ((ρ i : ℝ) + 3) * η ≤ 2 * L + 4) :
    corCoverEdges k L η s x y ρ ∈ corCoverFamily k L η s m := by
  classical
  unfold corCoverFamily
  exact Finset.mem_image.mpr
    ⟨((⟨x, hx₀, hx⟩, ⟨y, hy₀, hy⟩), ⟨ρ, hρ⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ'⟩, rfl⟩

theorem corCoverFamily_card_le (k : ℤ) {L η C s : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1) (hC₁ : 8 ≤ C) (hC₂ : 2 * L + 7 ≤ C)
    (m : ℕ) :
    ((corCoverFamily k L η s m).card : ℝ) ≤ Real.exp (C * m * Real.log (C / η)) := by
  classical
  let B := corCoverGridBound L η
  let G := GridWalk m B
  have hg : (2 * (B : ℝ) + 1) ≤ C / η := by
    have hceil : (B : ℝ) < (L + 2) / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith only [hL]) hη.le)
    have h := (lt_div_iff₀ hη).mp (show (B : ℝ) < (L + 2 + η) / η by
      rwa [add_div, div_self hη.ne'])
    rw [le_div_iff₀ hη]
    linarith only [h, hC₂, hη₁]
  have hcount : (corCoverFamily k L η s m).card ≤ Fintype.card G * Fintype.card G *
      Fintype.card (RadiusList m) := by
    unfold corCoverFamily
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]))
  have hgrid : (Fintype.card G : ℝ) ≤ (C / η) ^ m := by
    refine (show (Fintype.card G : ℝ) ≤ (2 * (B : ℝ) + 1) ^ m by
      exact_mod_cast card_gridWalk m B).trans ?_
    exact pow_le_pow_left₀ (by positivity) hg m
  have hR : (Fintype.card (RadiusList m) : ℝ) ≤ (C / η) ^ m := by
    have hc : (8 : ℝ) ≤ C / η := (le_div_iff₀ hη).mpr (by linarith only [hC₁, hη₁])
    refine (show (Fintype.card (RadiusList m) : ℝ) ≤ (2 : ℝ) ^ (3 * m) by
      exact_mod_cast card_radiusList m).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact hc) m
  have hCη : 0 < C / η := div_pos (by linarith only [hC₁]) hη
  have hlog : 0 ≤ Real.log (C / η) :=
    Real.log_nonneg ((le_div_iff₀ hη).mpr (by linarith only [hC₁, hη₁]))
  calc
    _ ≤ (Fintype.card G : ℝ) * Fintype.card G * Fintype.card (RadiusList m) := by
      exact_mod_cast hcount
    _ ≤ (C / η) ^ m * (C / η) ^ m * (C / η) ^ m := by gcongr
    _ = Real.exp (3 * m * Real.log (C / η)) := by
      rw [show (3 : ℝ) * m * Real.log (C / η) = (m : ℝ) * (3 * Real.log (C / η)) by ring,
        Real.exp_natCast_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log hCη, ← pow_mul, Nat.mul_comm, pow_mul]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC₁])
        (Nat.cast_nonneg _)) hlog)

theorem corCoverFamily_edge_card_le {k : ℤ} {L η s : ℝ} {m : ℕ} {A : Finset (Edge 1)}
    (hL : 0 ≤ L) (hη : 0 < η) (hs : 0 < s) (hmesh : 1 ≤ η * s)
    (hA : A ∈ corCoverFamily k L η s m) :
    (A.card : ℝ) ≤ (500 * (5 * L + 11)) * (m * η * s ^ 2) := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
  have hrad := (Finset.mem_filter.mp hp).2
  let r (i : Fin m) : ℝ := ((p.2.val i : ℝ) + 3) * (η * s)
  have hr (i : Fin m) : 1 ≤ r i := by
    refine hmesh.trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (p.2.val i : ℝ) + 3 by linarith only [(Nat.cast_nonneg (p.2.val i) : (0 : ℝ)
        ≤ (p.2.val i : ℝ))]) (mul_nonneg hη.le hs.le)
  have hr' (i : Fin m) : r i ≤ (2 * L + 4) * s := by
    dsimp only [r]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrad i) hs.le
  have hsum : ∑ i, r i ≤ 5 * m * (η * s) := by
    have hρ : (∑ i, (p.2.val i : ℝ)) ≤ 2 * m := by exact_mod_cast p.2.prop
    dsimp only [r]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hη.le hs.le)
    linarith only [hρ]
  unfold corCoverEdges
  calc
    _ ≤ ∑ i : Fin m, ((corCoverTube k (η * s * p.1.1.val i.castSucc)
        (η * s * p.1.2.val i.castSucc) (η * s * p.1.1.val i.succ)
        (η * s * p.1.2.val i.succ) ((L + 3) * s) (r i)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ ∑ i : Fin m, (100 * (((L + 3) * s) + 2 * r i) * r i) :=
      Finset.sum_le_sum fun i _ => corCoverTube_card_le k _ _ _ _
        (mul_nonneg (by linarith only [hL]) hs.le) (hr i)
    _ ≤ ∑ i : Fin m, (100 * (5 * L + 11) * s) * r i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ ((by norm_num : (0 : ℝ) ≤ 1).trans (hr i))
      linarith only [hr' i]
    _ ≤ (100 * (5 * L + 11) * s) * (5 * m * (η * s)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end FPPLattice
