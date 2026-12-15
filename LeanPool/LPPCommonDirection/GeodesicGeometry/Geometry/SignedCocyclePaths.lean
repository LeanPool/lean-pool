/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.ArrowCalibration
public import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPaths
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath
import Mathlib.Logic.Function.Iterate

/-!
# Signed cocycle paths are geodesics

The plus path takes east steps at ties, and the minus path takes north steps. Recovery
calibrates their steps, and additivity makes every finite segment maximizing, giving the
geodesic conclusion explained after (2.14) in Section 2.3 of arXiv:1908.09040v3.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.GeodesicGeometry

/-- Successor map underlying the signed paths. The right/left convention is the
one in (2.12), Section 2.3 of arXiv:1908.09040v3. -/
noncomputable def signedCocycleSuccessor
    (B : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice) : Lattice :=
  if right then rightmostCocycleSuccessor B x
  else (rightmostCocycleSuccessor (fun u v => B u.swap v.swap) x.swap).swap

private theorem recovers_environment_swap
    (ω : Environment) (B : Lattice → Lattice → ℝ)
    (hrec : recoversEnvironment ω B) :
    recoversEnvironment (fun x => ω x.swap)
      (fun x y => B x.swap y.swap) := by
  intro x
  have he : (x + ((1 : ℤ), (0 : ℤ))).swap =
      x.swap + ((0 : ℤ), (1 : ℤ)) := by
    apply Prod.ext <;> simp
  have hn : (x + ((0 : ℤ), (1 : ℤ))).swap =
      x.swap + ((1 : ℤ), (0 : ℤ)) := by
    apply Prod.ext <;> simp
  change min (B x.swap ((x + ((1 : ℤ), (0 : ℤ))).swap))
      (B x.swap ((x + ((0 : ℤ), (1 : ℤ))).swap)) = ω x.swap
  rw [he, hn]
  calc
    min (B x.swap (x.swap + ((0 : ℤ), (1 : ℤ))))
        (B x.swap (x.swap + ((1 : ℤ), (0 : ℤ)))) =
        min (B x.swap (x.swap + ((1 : ℤ), (0 : ℤ))))
          (B x.swap (x.swap + ((0 : ℤ), (1 : ℤ)))) := min_comm _ _
    _ = ω x.swap := hrec x.swap

/-- The chosen signed successor is an up-right unit step, with the signed
tie rule of (2.12), Section 2.3 of arXiv:1908.09040v3. -/
theorem signedCocycleSuccessor_step
    (B : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice) :
    signedCocycleSuccessor B right x = x + ((1 : ℤ), (0 : ℤ)) ∨
      signedCocycleSuccessor B right x = x + ((0 : ℤ), (1 : ℤ)) := by
  cases right with
  | true =>
      simpa [signedCocycleSuccessor] using rightmostCocycleSuccessor_step B x
  | false =>
      rcases rightmostCocycleSuccessor_step
        (fun u v => B u.swap v.swap) x.swap with he | hn
      · right
        change (rightmostCocycleSuccessor
          (fun u v => B u.swap v.swap) x.swap).swap =
            x + ((0 : ℤ), (1 : ℤ))
        rw [he]
        apply Prod.ext <;> simp [Prod.swap]
      · left
        change (rightmostCocycleSuccessor
          (fun u v => B u.swap v.swap) x.swap).swap =
            x + ((1 : ℤ), (0 : ℤ))
        rw [hn]
        apply Prod.ext <;> simp [Prod.swap]

/-- Recovery calibrates either signed successor, including its prescribed
tie choice, by recovery (2.8) and the path rule (2.12) of arXiv:1908.09040v3. -/
theorem signedCocycleSuccessor_calibrated
    (ω : Environment) (B : Lattice → Lattice → ℝ)
    (hrec : recoversEnvironment ω B) (right : Bool) (x : Lattice) :
    B x (signedCocycleSuccessor B right x) = ω x := by
  cases right with
  | true =>
      simpa [signedCocycleSuccessor] using
        rightmostCocycleSuccessor_calibrated ω B hrec x
  | false =>
      have hrec' := recovers_environment_swap ω B hrec
      have hcal := rightmostCocycleSuccessor_calibrated
        (fun y => ω y.swap) (fun u v => B u.swap v.swap) hrec' x.swap
      simpa [signedCocycleSuccessor, Prod.swap] using hcal

private theorem iterate_conjugate
    (f : Lattice → Lattice) (x : Lattice) (n : ℕ) :
    (fun z => (f z.swap).swap)^[n] x = (f^[n] x.swap).swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih]
      rfl

/-- Each signed path is the iterate sequence of its chosen successor. This
supports the successor-path step in the proof of Theorem A.4(c), based on Theorem 4.6 of
arXiv:1510.00860v1 and its stationary extension in Remark A.5
(arXiv:1908.09040v3). -/
theorem signedCocyclePath_eq_iterate
    (B : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice) (n : ℕ) :
    signedCocyclePath B right x n = (signedCocycleSuccessor B right)^[n] x := by
  cases right with
  | true =>
      rfl
  | false =>
      change ((rightmostCocycleSuccessor
          (fun u v => B u.swap v.swap))^[n] x.swap).swap =
        (signedCocycleSuccessor B false)^[n] x
      exact (iterate_conjugate
        (rightmostCocycleSuccessor (fun u v => B u.swap v.swap)) x n).symm

private theorem iterate_add_ray
    (s : Lattice → Lattice) (x : Lattice) (m n : ℕ) :
    s^[n] (s^[m] x) = s^[m + n] x := by
  rw [Nat.add_comm m n, Function.iterate_add_apply]

/-- Under additivity and recovery, every signed cocycle path is a
semi-infinite geodesic, at every root and for either tie convention. This is
the deterministic geodesic conclusion explained after (2.14) in Section 2.3
of arXiv:1908.09040v3, supporting Theorem A.4(a). -/
theorem isSemiInfiniteGeodesic_signedCocyclePath
    (ω : Environment) (B : Lattice → Lattice → ℝ)
    (hB : isAdditive B) (hrec : recoversEnvironment ω B)
    (right : Bool) (x : Lattice) :
    IsSemiInfiniteGeodesic ω x (signedCocyclePath B right x) := by
  let s : Lattice → Lattice := signedCocycleSuccessor B right
  have hs : ∀ z, s z = z + ((1 : ℤ), (0 : ℤ)) ∨
      s z = z + ((0 : ℤ), (1 : ℤ)) := by
    intro z
    simpa [s] using signedCocycleSuccessor_step B right z
  have hcal : ∀ z, B z (s z) = ω z := by
    intro z
    simpa [s] using signedCocycleSuccessor_calibrated ω B hrec right z
  have hpath : ∀ n : ℕ,
      signedCocyclePath B right x n = s^[n] x := by
    intro n
    simpa [s] using signedCocyclePath_eq_iterate B right x n
  refine ⟨?_, ?_, ?_⟩
  · rw [hpath 0]
    simp
  · intro n
    rw [hpath (n + 1), hpath n]
    simpa only [Function.iterate_succ_apply'] using hs (s^[n] x)
  · intro m N _hN
    let u : Lattice := signedCocyclePath B right x m
    obtain ⟨q, htrace, _hpotential, hmax⟩ :=
      exists_calibrated_arrow_iterate_path ω B hB hrec s hs hcal u N
    let d : ℕ × ℕ := (q.1.val, N - q.1.val)
    have hlength : d.1 + d.2 = N := by
      dsimp [d]
      have hbound : q.1.val ≤ N := Nat.le_of_lt_succ q.1.isLt
      omega
    refine ⟨d, q.2, hlength, ?_, ?_⟩
    · intro i
      have hqi : i.val < q.1.val + (N - q.1.val) + 1 := by
        simpa [d] using i.isLt
      have hindex :
          (⟨i.val, hqi⟩ : Fin (q.1.val + (N - q.1.val) + 1)) = i := by
        apply Fin.ext
        rfl
      have hprefix := htrace i.val hqi
      rw [hindex] at hprefix
      calc
        q.2.vertex i = s^[i.val] u := hprefix
        _ = s^[i.val] (s^[m] x) := by
          change s^[i.val] (signedCocyclePath B right x m) = _
          rw [hpath m]
        _ = s^[m + i.val] x := iterate_add_ray s x m i.val
        _ = signedCocyclePath B right x (m + i.val) := (hpath _).symm
    · simpa [d, u] using hmax

end LPP.GeodesicGeometry
