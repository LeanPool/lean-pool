/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZB

/-! # True arcs, VI: **the hypotheses of `Rnds` hold for the bush at the critical value**

* `exists_access`: the ray `t + x` at the base point of the hole `0` in the first part of the
  sector;
* `last_arc`: the sheet of the whole sector in a strip of the hole `0`, and the access at its end;
* `arcs_mark`: **the common marks of all arcs**, with one constant. -/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt MLC.Rg
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Bus

variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma rayG_shift {σ : ℂ → ℂ} {θ θ' : ℝ} {κ : ℝ → ℂ} (hc : c ∈ M) (h : RayG c σ θ κ) {z : ℤ}
    (hz : θ = θ' + z) : RayG c σ θ' κ :=
  by
  obtain ⟨k0, ε, e0, k1, k2⟩ := h
  exact
    ⟨k0, ε, e0, k1, fun s hs =>
      ⟨(k2 s hs).1, by rw [(k2 s hs).2, hz, Btt.fam.add_int hc _ hs.1]⟩⟩

lemma neg_cast {q i : ℕ} (hi : i ≤ q) : (-(i : ZMod q)) = ((q - i : ℕ) : ZMod q) := by
  rw [Nat.cast_sub hi, ZMod.natCast_self, zero_sub]

end MLC.Bus
