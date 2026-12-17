/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPunctureDecision
public import LeanPool.NoisyCubicShell.U1.CubicHaarFourierCoordinates
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Data.Nat.Bitwise

/-! # Cubic Quadrant Profile -/

@[expose] public section

namespace U1.N5

open Finset Filter U1.Chi U1.OpenFace
open scoped Topology
noncomputable section

/-- The distinct corner-relative readings in [−n,0]² at height zero. -/
def quadrantSites (n : ℕ) : Finset Site :=
  let axis := Finset.Icc (-(n : ℤ)) 0
  (axis ×ˢ axis ×ˢ ({0} : Finset ℤ)).erase 0

@[simp]
theorem origin_not_mem_quadrantSites (n : ℕ) : (0 : Site) ∉ quadrantSites n := by
  simp [quadrantSites]

theorem quadrantSites_mono : Monotone quadrantSites :=
  by
  intro n m h p hp
  have hi : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast h
  simp only [quadrantSites, mem_erase, mem_product, mem_Icc, mem_singleton] at hp ⊢
  exact
    ⟨hp.1, ⟨(neg_le_neg hi).trans hp.2.1.1, hp.2.1.2⟩,
      ⟨(neg_le_neg hi).trans hp.2.2.1.1, hp.2.2.1.2⟩, hp.2.2.2⟩

/-- The site `(-l, -l, 0)` on the negative horizontal diagonal. -/
def diagonalSite (l : ℕ) : Site :=
  (-(l : ℤ), -(l : ℤ), 0)

theorem diagonalSite_mem_quadrantSites {n l : ℕ} (hl : 0 < l) (hn : l ≤ n) :
    diagonalSite l ∈ quadrantSites n :=
  by
  have hi : (l : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hpos : (0 : ℤ) < l := by exact_mod_cast hl
  have hne : diagonalSite l ≠ 0 := by
    intro h
    have hh : -(l : ℤ) = 0 := congrArg Prod.fst h
    omega
  simp [quadrantSites, diagonalSite, show (-(l : ℤ), -(l : ℤ), (0 : ℤ)) ≠ (0 : Site) from hne,
    hpos.le, hi]

/-- Only positive submask offsets below the cutoff contribute a clean sign. -/
def truncatedSubmasks (L a : ℕ) : Finset ℕ :=
  (range L).filter fun l => l ≠ 0 ∧ Nat.land l a = l

theorem truncatedSubmasks_mod_two_pow (s a : ℕ) :
    truncatedSubmasks (2 ^ s) (a % 2 ^ s) = truncatedSubmasks (2 ^ s) a :=
  by
  ext l
  by_cases hl : l < 2 ^ s
  · have hland : l &&& (a % 2 ^ s) = l &&& a :=
      by
      rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_assoc]
      apply Nat.and_two_pow_sub_one_of_lt_two_pow
      rw [Nat.and_comm]
      exact Nat.and_lt_two_pow _ hl
    simp [truncatedSubmasks, hl, hland]
  · simp [truncatedSubmasks, hl]

/-- Sum the diagonal site labels at positive submask offsets of `a` below the cutoff `L`. -/
def truncatedDiagonalLabel (L a : ℕ) : RF :=
  ∑ l ∈ truncatedSubmasks L a, siteM (diagonalSite l)

theorem truncatedDiagonalLabel_mem_groundSpan {L n : ℕ} (a : ℕ) (h : L ≤ n) :
    truncatedDiagonalLabel L a ∈ GroundSpan (puncturePacket (quadrantSites n)) :=
  by
  apply Submodule.sum_mem
  intro l hl
  have hm := mem_filter.mp hl
  exact
    siteM_mem_groundSpan
      (mem_insert_of_mem
        (diagonalSite_mem_quadrantSites (Nat.pos_of_ne_zero hm.2.1)
          ((mem_range.mp hm.1).le.trans h)))

/-- Reading the summed label is exactly the product of the specified clean diagonal signs. -/
theorem truncatedDiagonalLabel_sign (L a : ℕ) {O : Finset Site} (g : CubicGroundDual O) :
    bitSign (cubicHaarExtend O g (truncatedDiagonalLabel L a)) =
      ∏ l ∈ truncatedSubmasks L a, bitSign (cubicHaarExtend O g (siteM (diagonalSite l))) :=
  by rw [truncatedDiagonalLabel, map_sum, bitSign_sum]

/-- Finite value with cutoff L. The actual side length L+n already contains
every retained target label. The two integers specify the two submask lists. -/
def quadrantCutoffDecision (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (n : ℕ) : ℝ :=
  punctureDecision (quadrantSites (L + n)) u hu hs δ (truncatedDiagonalLabel L a)
    (truncatedDiagonalLabel L b)

theorem quadrantCutoffDecision_monotone (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ : 0 ≤ δ) : Monotone (quadrantCutoffDecision L a b u hu hs δ) :=
  by
  intro n m h
  apply punctureDecision_refine (quadrantSites_mono (Nat.add_le_add_left h L)) u hu hs δ hδ
  · exact truncatedDiagonalLabel_mem_groundSpan a (Nat.le_add_right L n)
  · exact truncatedDiagonalLabel_mem_groundSpan b (Nat.le_add_right L n)

theorem quadrantCutoffDecision_mem_Icc (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    quadrantCutoffDecision L a b u hu hs δ n ∈ Set.Icc (0 : ℝ) 1 :=
  punctureDecision_mem_Icc _ _ _ _ _ hδ₀ hδ₁ _ _

/-- Fixed-cutoff value for the punctured quadrant, defined by the finite values. -/
def quadrantCutoffLimit (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) : ℝ :=
  ⨆ n, quadrantCutoffDecision L a b u hu hs δ n

theorem quadrantCutoffLimit_mem_Icc (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    quadrantCutoffLimit L a b u hu hs δ ∈ Set.Icc (0 : ℝ) 1 :=
  by
  have h := quadrantCutoffDecision_mem_Icc L a b u hu hs δ hδ₀ hδ₁
  have hBd : BddAbove (Set.range (quadrantCutoffDecision L a b u hu hs δ)) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (h n).2⟩
  exact ⟨(h 0).1.trans (le_ciSup hBd 0), ciSup_le fun n => (h n).2⟩

theorem quadrantCutoffDecision_tendsto (L a b : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (quadrantCutoffDecision L a b u hu hs δ) atTop
      (𝓝 (quadrantCutoffLimit L a b u hu hs δ)) :=
  by
  apply tendsto_atTop_ciSup (quadrantCutoffDecision_monotone L a b u hu hs δ hδ₀)
  exact
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (quadrantCutoffDecision_mem_Icc L a b u hu hs δ hδ₀ hδ₁ n).2⟩

/-- For the first s digits the doubled list uses doubling in the same residue ring. -/
def quadrantDigitDecision (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) : ℕ → ℝ :=
  quadrantCutoffDecision (2 ^ s) a.val (2 * a).val u hu hs δ

/-- The fixed-cutoff quadrant value for the residues of `a` and `2 * a` modulo `2 ^ s`. -/
def quadrantDigitLimit (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) : ℝ :=
  quadrantCutoffLimit (2 ^ s) a.val (2 * a).val u hu hs δ

/-- For ordinary digits the paired physical lists agree with the digit model
after reducing both the radius and its double. -/
theorem quadrantDigitDecision_natCast (s a : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) :
    quadrantDigitDecision s (a : ZMod (2 ^ s)) u hu hs δ =
      quadrantCutoffDecision (2 ^ s) a (2 * a) u hu hs δ :=
  by
  have h2 : (2 : ZMod (2 ^ s)) * (a : ZMod (2 ^ s)) = ((2 * a : ℕ) : ZMod (2 ^ s)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  unfold quadrantDigitDecision
  rw [h2, ZMod.val_natCast, ZMod.val_natCast]
  funext n
  unfold quadrantCutoffDecision truncatedDiagonalLabel
  rw [truncatedSubmasks_mod_two_pow, truncatedSubmasks_mod_two_pow]

theorem quadrantDigitDecision_monotone (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) :
    Monotone (quadrantDigitDecision s a u hu hs δ) :=
  quadrantCutoffDecision_monotone _ _ _ u hu hs δ hδ₀

theorem quadrantDigitDecision_mem_Icc (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    quadrantDigitDecision s a u hu hs δ n ∈ Set.Icc (0 : ℝ) 1 :=
  quadrantCutoffDecision_mem_Icc _ _ _ u hu hs δ hδ₀ hδ₁ n

theorem quadrantDigitDecision_tendsto (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (quadrantDigitDecision s a u hu hs δ) atTop
      (𝓝 (quadrantDigitLimit s a u hu hs δ)) :=
  quadrantCutoffDecision_tendsto _ _ _ u hu hs δ hδ₀ hδ₁

theorem quadrantDigitLimit_mem_Icc (s : ℕ) (a : ZMod (2 ^ s)) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    quadrantDigitLimit s a u hu hs δ ∈ Set.Icc (0 : ℝ) 1 :=
  quadrantCutoffLimit_mem_Icc _ _ _ u hu hs δ hδ₀ hδ₁

end
end U1.N5
