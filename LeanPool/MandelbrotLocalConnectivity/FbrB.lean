/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSA
public import LeanPool.MandelbrotLocalConnectivity.WakeDC

/-! # Small lemmas for the fibers

Used in FbrC to FbrJ (notes-review/Fibers-proof.md). Lemma A of Section 4 of the note, that in the
wake of a root the portrait is there, is `Tn.wp_sub`, `Tn.sector` in `MLC/TnAA.lean`.
-/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.WakeD MLC.MilS
open MLC.Crossing (rayG cut ExtMap)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands Portrait)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}
  {c r x y w z l : ℂ} {n p q : ℕ} {s t t' : ℝ}

/-- the multiplier is constant on a cycle -/
lemma deriv_shift (hn : 0 < n) (h : (f c)^[n] z = z) (j : ℕ) :
    deriv (f c)^[n] ((f c)^[j] z) = deriv (f c)^[n] z :=
  by
  have h1 : Function.IsPeriodicPt (f c) n z := h
  have D :
    IsCycle c (Function.minimalPeriod (f c) z) z
      (deriv (f c)^[Function.minimalPeriod (f c) z] z) :=
    ⟨h1.minimalPeriod_pos hn, rfl, rfl⟩
  obtain ⟨k, hk⟩ := h1.minimalPeriod_dvd
  have D' := SatRoot.isCycle_shift D j
  rw [hk, RootP.mult_pow D.fix, RootP.mult_pow D'.fix, D'.mult]

/-- an angle fixed by `2^n` is fixed by its powers -/
lemma pow_per {α : ℝ} (h : ∃ m : ℤ, 2 ^ n * α = α + m) (j : ℕ) :
    ∃ m : ℤ, (2 ^ n) ^ j * α = α + m :=
  by
  obtain ⟨m, hm⟩ := h
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    exact
      ⟨2 ^ n * k + m, by push_cast; rw [pow_succ]; linear_combination (2 : ℝ) ^ n * hk + hm⟩

/-- the wake of a portrait in terms of the point `0` -/
lemma not_zero (I : Itf Φ Y R) (P : Pair n t t') (l1 : PLands Φ t r) (h : x ∈ To Y n t t') :
    x ∉ cut Φ t t' r ∧ x ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 :=
  by
  obtain ⟨r', -, h1, -, -, h3, h4, -⟩ := WakeD.core I.boe I.ext I.dh I.jan P h
  obtain rfl : r' = r := tendsto_nhds_unique h1 l1
  exact ⟨h3, h4⟩

end MLC.Fbr
