/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanEssentialEdges
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationHighScan

/-! # Source-prefix consequences of an actual longer-family scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N M : ℕ} {lengths : Fin M → ℕ}
    {words : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M lengths signedOcc otherCost)
    (cost : Fin N → Bool → Bool → Bool → ℚ) (hNM : N ≤ M) (anchor : Fin N)
    {t : ℕ} {haM : anchor.val + 1 < M} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin M)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n s M lengths words signedOcc signedRoots
      anchor.val t haM b threshold g mask W)
    (hRange : N ≤ anchor.val + t + 1)
    (hRows : ∀ i : Fin N, i.val + 1 < N → ∀ l own q,
      cost i l own q = otherCost (Fin.castLE hNM i) l own q)

include hOtherTables hScan hRange hRows

/-- A scan in the actual longer family forces essential edges throughout
the matched source prefix. Only proper source rows are compared, so the
last source BODY and its absent right boundary may differ. -/
theorem rank_prefix_essential_edges_of_actual_ambient_scan
    (interacts : Fin N → Fin N → Prop)
    (hIrrelevant : ∀ i k, i ⋖ k → ¬interacts i k → ∀ l own q,
      cost i l own q = cost i l own false)
    (hFirst : ∀ k, anchor ⋖ k → interacts anchor k) :
    ∀ i k : Fin N, i ⋖ k → anchor.val ≤ i.val → interacts i k := by
  classical
  let extended := fun i k : Fin M => ∀ i₀ k₀ : Fin N,
    Fin.castLE hNM i₀ = i → Fin.castLE hNM k₀ = k →
      i₀.val + 1 < N → interacts i₀ k₀
  have hCast (i k : Fin N) : (Fin.castLE hNM i ⋖ Fin.castLE hNM k) ↔ i ⋖ k := by
    constructor
    · intro hik
      have hv := Fin.covBy_iff.mp hik
      change i.val ⋖ k.val at hv
      exact Fin.covBy_iff.mpr hv
    · intro hik
      apply Fin.covBy_iff.mpr
      change i.val ⋖ k.val
      exact Fin.covBy_iff.mp hik
  have hOtherRows (i k : Fin M) (hik : i ⋖ k) (hNot : ¬extended i k) (l own q : Bool) :
      otherCost i l own q = otherCost i l own false := by
    dsimp only [extended] at hNot
    push Not at hNot
    obtain ⟨i₀, k₀, hi, hk, hProper, hNot⟩ := hNot
    have hSourceEdge : i₀ ⋖ k₀ := (hCast i₀ k₀).mp (by simpa only [hi, hk] using hik)
    have hEqual := (hRows i₀ hProper l own q).symm.trans
      ((hIrrelevant i₀ k₀ hSourceEdge hNot l own q).trans (hRows i₀ hProper l own false))
    simpa only [hi] using hEqual
  have hOtherFirst (k : Fin M) (hik : Fin.castLE hNM anchor ⋖ k) :
      extended (Fin.castLE hNM anchor) k := by
    intro i₀ k₀ hi hk _hProper
    have hi₀ : i₀ = anchor := by
      apply Fin.ext
      simpa only [Fin.val_castLE] using congrArg (fun z : Fin M => z.val) hi
    subst i₀
    exact hFirst k₀ ((hCast anchor k₀).mp (by simpa only [hk] using hik))
  intro i k hik hStart
  have hProper : i.val + 1 < N := by
    have := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    have := k.isLt
    omega
  have hEssential := rank_certification_scan_essential_edges_of_initial_edge hOtherTables
    extended hOtherRows (Fin.castLE hNM anchor) hScan hOtherFirst
      (Fin.castLE hNM i) (Fin.castLE hNM k) ((hCast i k).mpr hik) hStart
      (by change k.val ≤ anchor.val + t; have := k.isLt; omega)
  exact hEssential i k rfl rfl hProper

/-- Proper matched source labels inherit the actual ambient scan's
nonmarginality in all eight configurations. The usual threshold interval
is needed only for this quantitative conclusion. -/
theorem rank_prefix_rows_ge_seventyeight_of_actual_ambient_scan
    (hLow : ∀ q, 1 ≤ q → q < t → 140 ≤ threshold q)
    (hHigh : ∀ q, 1 ≤ q → q < t → threshold q ≤ (n : ℚ) - 169)
    (i : Fin N) (hStart : anchor.val < i.val) (hProper : i.val + 1 < N)
    (l own right : Bool) : 78 ≤ cost i l own right := by
  let q := i.val - anchor.val
  have hq : 1 ≤ q := by dsimp only [q]; omega
  have hqt : q < t := by dsimp only [q]; omega
  have hIndex : (⟨anchor.val + q, by have := hScan.end_bound; omega⟩ : Fin M) = Fin.castLE hNM i :=
    Fin.ext (by change anchor.val + q = i.val; dsimp only [q]; omega)
  have hBound := rank_certification_scan_interior_not_marginal hOtherTables hScan
    q hq hqt (hLow q hq hqt) (hHigh q hq hqt) l own right
  rw [hRows i hProper]
  simpa only [hIndex] using hBound

end

end BurnsideX.Proof
