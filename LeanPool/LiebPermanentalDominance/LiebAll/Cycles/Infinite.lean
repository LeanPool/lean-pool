/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Tiers
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000

/-! # The cycle comparison for every order above 960 -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb YoungDiagram Real Bands

theorem immanant_le_infinite {n h : ℕ} (p : Nat.Partition n)
    (he : (ofPartition p).colLen 0 = h) (hn : 961 ≤ n)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hw : 1000 * (ofPartition p).rowLen 0 ≤ widthFactor n * h)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n)) :
    (normImmanant p A).re ≤ exp (H + envelope n x) := by
  unfold widthFactor at hw
  by_cases h1100 : n ≤ 1100
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier961.w * h := by
      rw [ite_eq_left (show n ≤ 1295 by omega)] at hw
      exact hw
    have hs := valid961.shape p he hn (by change 961 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked961 front961 hdiag hH hx hsigned
      (by decide +kernel) (by change 961 ≤ n; omega) (fun _ => h1100) (fun _ => short961)
  by_cases h1295 : n ≤ 1295
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier961.w * h := by
      rw [ite_eq_left h1295] at hw
      exact hw
    have hs := valid961.shape p he hn (by change 961 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked961 front1101 hdiag hH hx hsigned
      (by decide +kernel) (by change 1101 ≤ n; omega) (fun _ => h1295) (fun _ => short1101)
  by_cases h1700 : n ≤ 1700
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier1296.w * h := by
      rw [ite_eq_right h1295, ite_eq_left (show n ≤ 2400 by omega)] at hw
      exact hw
    have hs := valid1296.shape p he hn (by change 1296 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked1296 front1296 hdiag hH hx hsigned
      (by decide +kernel) (by change 1296 ≤ n; omega) (fun _ => h1700) (fun _ => short1296)
  by_cases h2400 : n ≤ 2400
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier1296.w * h := by
      rw [ite_eq_right h1295, ite_eq_left h2400] at hw
      exact hw
    have hs := valid1296.shape p he hn (by change 1296 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked1296 front1701 hdiag hH hx hsigned
      (by decide +kernel) (by change 1701 ≤ n; omega) (fun _ => h2400) (fun _ => short1701)
  by_cases h6399 : n ≤ 6399
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier2401.w * h := by
      rw [ite_eq_right h1295, ite_eq_right h2400, ite_eq_left h6399] at hw
      exact hw
    have hs := valid2401.shape p he hn (by change 2401 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked2401 front2401 hdiag hH hx hsigned
      (by decide +kernel) (by change 2401 ≤ n; omega) (fun _ => h6399) (fun _ => short2401)
  by_cases h19999 : n ≤ 19999
  · have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier6400.w * h := by
      rw [ite_eq_right h1295, ite_eq_right h2400, ite_eq_right h6399] at hw
      exact hw
    have hs := valid6400.shape p he hn (by change 6400 ≤ n; omega) hrow hw'
    exact compare_of_checks hs checked6400 front6400 hdiag hH hx hsigned
      (by decide +kernel) (by change 6400 ≤ n; omega) (fun _ => h19999) (fun _ => short6400)
  have hw' : 1000 * (ofPartition p).rowLen 0 ≤ tier6400.w * h := by
    rw [ite_eq_right h1295, ite_eq_right h2400, ite_eq_right h6399] at hw
    exact hw
  have hs := valid6400.shape p he hn (by change 6400 ≤ n; omega) hrow hw'
  exact compare_of_checks hs checked6400 front20000 hdiag hH hx hsigned
    (by decide +kernel) (by change 20000 ≤ n; omega)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)

end LiebAll.Cycles.Mesh
