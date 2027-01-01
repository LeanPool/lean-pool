/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase

/-!
# Flat56Sound Base

Kepler.Nli.Engines.RestCompact.Flat56SoundBase — Mathlib-side Soundness Constants for
`RestCompact.Flat56Sound`.

Proves `fqiMem` containment for the 4 Ox-specific `oxLit7S56` constants (`8*mm1`, `4*mm1/pi`,
`gchi0R`, `gchi1R`) and re-exports `fPi2_mem` / `fPi4_mem` from `LpCompact.FlatCoreSoundBase`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (gchi0R gchi1R pi_bounds_real mm1_bounds_real mm2_bounds_real)
open Kepler.Nli.Engines.LpCompact


namespace Flat56SoundAux

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) := FlatCoreSoundAux.fPi2_mem

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) := FlatCoreSoundAux.fPi4_mem

theorem f8Mm1_mem : fqiMem ⟨583424877518364384, 583424912509532049⟩ (8 * mm1) := by
  obtain ⟨hm1, hm2⟩ := mm1_bounds_real
  exact ⟨by norm_num [pS56]; linarith, by norm_num [pS56]; linarith⟩

theorem f4Mm1Pi_mem : fqiMem ⟨92854953177363685, 92854958754621464⟩ (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hpi]; norm_num [pS56]; nlinarith
  · rw [div_le_iff₀ hpi]; norm_num [pS56]; nlinarith

theorem fGchi0_mem : fqiMem ⟨70255454806503499, 70255465132911015⟩ gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4
    * mm1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2
    / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi0R
  exact ⟨by norm_num [pS56] at h4a hm2pb ⊢; linarith,
         by norm_num [pS56] at h4b hm2pa ⊢; linarith⟩

theorem fGchi1_mem : fqiMem ⟨8968053024488273, 8968054909071502⟩ gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2
    / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi1R
  exact ⟨by norm_num [pS56] at hm2pa ⊢; linarith,
         by norm_num [pS56] at hm2pb ⊢; linarith⟩

end Flat56SoundAux

/-- Tag-7 real-number literal table matching `evalOxFun` / `oxLit7S56`. -/
noncomputable def oxEvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => 8 * mm1)
  | 3 => some (fun _ => 4 * mm1 / Real.pi)
  | 4 => some (fun _ => gchi0R)
  | 5 => some (fun _ => gchi1R)
  | _ => none

end Kepler.Nli.Engines.RestCompact
