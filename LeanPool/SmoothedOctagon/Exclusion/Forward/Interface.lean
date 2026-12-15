/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Period.Costate
public import LeanPool.SmoothedOctagon.Exclusion.Forward.Scalar
public import LeanPool.SmoothedOctagon.Exclusion.Forward.Wire

/-!
# Case F: the costate interface

The facts about the normal multiplier of a costate cycle that the all-forward exclusion consumes,
stated in the coordinates of `Period/Elliptic.lean` on a `CostateCycle`, and proved from its API
through `Exclusion/Forward/Wire.lean`. The definitions `ffMu`, `ffGam2`, `ffWt` are
definitionally `CostateCycle.mu`, `gam2`, `wt`.

## Coordinates

* `ffMu k j = μ_j = p_j(𝒰)` at the switch `k`, where `𝒰 = (1/√12) X⁻¹ Λ₁ X` is the normal
  multiplier `U = (1/√12) Ad_{X₀⁻¹} Λ₁(0)` conjugated by the tangent frame:
  `μ_j = -α_j/(2√3) - (p₀ + p₁ + p₂) p_j/4 + 1/2`.
* `ffGam2 k = γ² = det 𝒰 = (μ₀μ₁ + μ₁μ₂ + μ₂μ₀)/4`.
* `ffWt k = w_k = -μ_{i_k}` (`= tr(U Z_k) = 2 (M_k)₁₁`); the switch norm after piece `k` is
  `d_k = (w_k + w_{k+1})/(2 s_k²)` and the cross pairing on piece `k` is `e_k = w_k/(2 K_k)`.
* The window coordinates at the piece `m`:
  `ffU m = u = 8 d_{m-1}`, `ffV m = v = 8 d_m`, `ffE m = E = 16 e_m`.

## The interface

For a costate cycle with every switch forward (`i_{k+1} = i_k + 1`), active margins
`(p, b, a, c, d) = (a_{m-2}, …, a_{m+2})`:
* `ff_rows`: the three stationarity rows (from `CostateCycle.stationarity` at the pieces `m - 1`,
  `m`, `m + 1` and the transport of the weights across the pieces `m` and `m + 1`, `wire_w_rel`).
* `ff_floors`: the exterior floors (from the missing-control inequality `σ ≤ 0` at the switches
  `m - 1` and `m + 2`, `wire_mc`).
* `ff_gram`: `γ² = (a² + 4)²(4uv - E²)/256` (`gram_pp`).
* `NormalPeriod.ff_gam2_eq`: `γ² = det Λ₁(0)/12` for the cycle of a normal period.
* `NormalPeriod.ff_cost_casimir`: negative ellipticity of `Λ₁` and the spectral cost–Casimir bound
  `C ≥ (π/3)(κ + 3/2)`, `κ² = det Λ₁(0)`.
-/

@[expose] public section

namespace SmoothedOctagon

open SmoothedPolygons Real

namespace CostateCycle

variable {N : ℕ} (C : CostateCycle N)

/-- `μ_j = p_j(𝒰)` at the switch `k` (`Period/Elliptic`: `CostateCycle.mu`). -/
noncomputable def ffMu (k : ℤ) (j : Fin 3) : ℝ :=
  -(C.α k j / (2 * √3)) - (C.m k 0 + C.m k 1 + C.m k 2) * C.m k j / 4 + 1 / 2

/-- `γ² = det 𝒰 = (μ₀μ₁ + μ₁μ₂ + μ₂μ₀)/4` at the switch `k` (`CostateCycle.gam2`). -/
noncomputable def ffGam2 (k : ℤ) : ℝ :=
  (C.ffMu k 0 * C.ffMu k 1 + C.ffMu k 1 * C.ffMu k 2 + C.ffMu k 2 * C.ffMu k 0) / 4

/-- `w_k = -μ_{i_k}` on piece `k` (`CostateCycle.wt`). -/
noncomputable def ffWt (k : ℤ) : ℝ := -C.ffMu k (C.lab k)

/-- `ffWt` is `Period/Elliptic`'s `CostateCycle.wt`. -/
private theorem ff_wt_eq (k : ℤ) : C.ffWt k = C.wt k := rfl

/-- `u = 8 d_{m-1} = 4 (w_{m-1} + w_m)/(a_{m-1} + a_m)²`. -/
noncomputable def ffU (m : ℤ) : ℝ := 4 * (C.ffWt (m - 1) + C.ffWt m) / (C.act (m - 1)
  + C.act m) ^ 2

/-- `v = 8 d_m = 4 (w_m + w_{m+1})/(a_m + a_{m+1})²`. -/
noncomputable def ffV (m : ℤ) : ℝ := 4 * (C.ffWt m + C.ffWt (m + 1)) / (C.act m + C.act (m
  + 1)) ^ 2

/-- `E = 16 e_m = 8 w_m/(a_m² + 4)`. -/
noncomputable def ffE (m : ℤ) : ℝ := 8 * C.ffWt m / (C.act m ^ 2 + 4)

/-- **The three stationarity rows at an all-forward window**: `CostateCycle.stationarity` at the
pieces `m - 1`, `m`, `m + 1`, with the transport of the weights across the pieces `m` and `m + 1`;
`wire_rows_alg`. -/
theorem ff_rows (hF : ∀ k, C.lab (k + 1) = C.lab k + 1) (m : ℤ) :
    let p := C.act (m - 2); let b := C.act (m - 1); let a := C.act m; let c := C.act (m + 1)
    let d := C.act (m + 2)
    (a + b) * C.ffU m + (a + c) * C.ffV m - a * C.ffE m = ffCph b a c ∧
      ffMn a b (ffFac p b a) * C.ffU m + ffMm a b (ffFac b a c) (ffFac p b a) * C.ffV m =
        ffMal a b (ffFac p b a) * ffCph b a c - ffCph p b a ∧
      ffMm a c (ffFac b a c) (ffFac a c d) * C.ffU m + ffMn a c (ffFac a c d) * C.ffV m =
        ffMal a c (ffFac a c d) * ffCph b a c - ffCph a c d := by
  intro p b a c d
  have hf : ∀ k, C.lab k = C.lab (k - 1) + 1 := fun k ↦ by
    have := hF (k - 1); rwa [sub_add_cancel] at this
  have hs : ∀ k, C.sgn (k - 1) = C.sgn k := fun k ↦ by
    rw [C.sgn_fwd (by rw [sub_add_cancel]; exact hf k), C.sgn_fwd (hF k)]
  have sL := C.wire_stat_w (hs (m - 1))
  have s0 := C.wire_stat_w (hs m)
  have sR := C.wire_stat_w (hs (m + 1))
  rw [show m - 1 - 1 = m - 2 by ring, sub_add_cancel] at sL
  rw [add_sub_cancel_right, show m + 1 + 1 = m + 2 by ring] at sR
  have rL := C.wire_w_rel (k := m) (by rw [show m - 2 = m - 1 - 1 by ring]; exact hf (m - 1))
    (hf m) (hF m)
  have rR := C.wire_w_rel (k := m + 1) (by
      rw [show m + 1 - 2 = m - 1 by ring, add_sub_cancel_right]; exact hf m) (hf (m
        + 1)) (hF (m + 1))
  rw [show m + 1 - 2 = m - 1 by ring, add_sub_cancel_right, show m + 1 + 1 = m + 2 by ring] at rR
  have fL := C.factor_pp (hf (m - 1)) (hF (m - 1))
  have f0 := C.factor_pp (hf m) (hF m)
  have fR := C.factor_pp (hf (m + 1)) (hF (m + 1))
  simp only [CostateCycle.sw, show m - 1 - 1 = m - 2 by ring, sub_add_cancel,
    add_sub_cancel_right, show m + 1 + 1 = m + 2 by ring, show m - 2 + 1 = m - 1
      by ring] at fL f0 fR
  simp only [ffU, ffV, ffE, ff_wt_eq]
  exact wire_rows_alg (C.act_pos _) (C.act_pos _) (C.act_pos _) (C.act_pos _) (C.act_pos _) fL f0 fR
    rL rR sL s0 sR

/-- **The two exterior floors**: the missing-control inequality `σ ≤ 0` at the exterior switches
`m - 1` and `m + 2` of five consecutive pieces with forward switches gives `u ≥ F_{b/(a+b)}(h)` and
`v ≥ F_{c/(a+c)}(k)` (`CostateCycle.wire_floor_out`, `wire_floor_in`). -/
theorem ff_floors (hF : ∀ k, C.lab (k + 1) = C.lab k + 1) (m : ℤ) :
    let p := C.act (m - 2); let b := C.act (m - 1); let a := C.act m; let c := C.act (m + 1)
    let d := C.act (m + 2)
    ffFloor (b / (a + b)) (ffFac p b a) ≤ C.ffU m ∧ ffFloor (c / (a + c)) (ffFac a c d)
      ≤ C.ffV m := by
  intro p b a c d
  have hf : ∀ k, C.lab k = C.lab (k - 1) + 1 := fun k ↦ by
    have := hF (k - 1); rwa [sub_add_cancel] at this
  have fo := C.wire_floor_out (hf (m - 1)) (hF (m - 1))
  have fi := C.wire_floor_in (hf (m + 1)) (hF (m + 1))
  rw [sub_add_cancel] at fo
  rw [add_sub_cancel_right] at fi
  have fL := C.factor_pp (hf (m - 1)) (hF (m - 1))
  have fR := C.factor_pp (hf (m + 1)) (hF (m + 1))
  simp only [CostateCycle.sw, show m - 1 - 1 = m - 2 by ring, sub_add_cancel,
    add_sub_cancel_right, show m + 1 + 1 = m + 2 by ring, show m - 2 + 1 = m - 1 by ring] at fL fR
  have hK1 : 0 < C.act (m - 1) ^ 2 + 4 := by positivity
  have hK2 : 0 < C.act (m + 1) ^ 2 + 4 := by positivity
  have hq1 : C.q (m - 1) = ffFac p b a := by
    simp only [ffFac, p, b, a]; field_simp; linarith
  have hq2 : C.q (m + 1) = ffFac a c d := by
    simp only [ffFac, a, c, d]; field_simp; linarith
  have h1 := C.act_pos (m - 1)
  have h2 := C.act_pos m
  have h3 := C.act_pos (m + 1)
  have eu : C.ffU m = 8 * C.swd (m - 1) := by
    simp only [ffU, ff_wt_eq, CostateCycle.swd, sub_add_cancel]; field_simp; ring
  have ev : C.ffV m = 8 * C.swd m := by
    simp only [ffV, ff_wt_eq, CostateCycle.swd]; field_simp; ring
  rw [eu, ev, ← hq1, ← hq2]
  refine ⟨?_, ?_⟩
  · rw [show a + b = b + a by ring]; exact fo
  · exact fi

/-- **The Gram identity at the central piece** (`gram_pp`): `d_{m-1} d_m - e_m² = γ²/K_m²`, i.e.
`γ² = (a² + 4)²(4uv - E²)/256` (`CostateCycle.gram_pp`). -/
theorem ff_gram (hF : ∀ k, C.lab (k + 1) = C.lab k + 1) (m : ℤ) :
    C.ffGam2 m = (C.act m ^ 2 + 4) ^ 2 * (4 * C.ffU m * C.ffV m - C.ffE m ^ 2) / 256 := by
  have hin : C.lab m = C.lab (m - 1) + 1 := by have := hF (m - 1); rwa [sub_add_cancel] at this
  have hg := C.gram_pp hin (hF m)
  have h1 := C.act_pos (m - 1)
  have h2 := C.act_pos m
  have h3 := C.act_pos (m + 1)
  have hK : 0 < C.act m ^ 2 + 4 := by positivity
  have eu : C.ffU m = 8 * C.swd (m - 1) := by
    simp only [ffU, ff_wt_eq, CostateCycle.swd, sub_add_cancel]; field_simp; ring
  have ev : C.ffV m = 8 * C.swd m := by
    simp only [ffV, ff_wt_eq, CostateCycle.swd]; field_simp; ring
  have eE : C.ffE m = 16 * C.cre m := by
    simp only [ffE, ff_wt_eq, CostateCycle.cre]; field_simp; ring
  have eg : C.ffGam2 m = C.gam2 m := rfl
  rw [eu, ev, eE, eg]
  field_simp at hg
  linear_combination (-1 : ℝ) * hg

end CostateCycle

namespace NormalPeriod

variable (P : NormalPeriod)

/-- **`γ² = det Λ₁(0)/12`** at every switch: `𝒰 = (1/√12) X⁻¹ Λ₁ X` and `Λ₁` is conserved up to
conjugation (`Λ₁_eq_conj`) and relabeled by the twist (`gam2_eq`, `det_Λ₁_zero`). -/
theorem ff_gam2_eq (k : ℤ) : P.costateCycle.ffGam2 k = (P.Λ₁ 0).det / 12 := by
  rw [P.det_Λ₁_zero, show P.costateCycle.ffGam2 k = P.costateCycle.gam2 k from rfl,
    P.costateCycle.gam2_eq]
  ring

/-- **Ellipticity and the spectral cost–Casimir bound.** For an all-forward normal period the
primary costate is negative elliptic; with `κ = √(det Λ₁(0))` the cost satisfies
`C ≥ (π/3)(κ + 3/2)`. Proof: `γ² > 0` by the projective argument of `gam2_pos_of_mixed`
(`wire_gam2_pos_of_allForward`), then `Λ₁_zero_neg` and the spectral winding bound
  `wire_spectral`. -/
theorem ff_cost_casimir (hF : P.rep.AllForward) :
    0 < (P.Λ₁ 0).det ∧ π / 3 * (√((P.Λ₁ 0).det) + 3 / 2) ≤ P.cost := by
  have hpos := P.wire_gam2_pos_of_allForward hF
  have hd : 0 < P.costateCycle.swd ((0 : ℕ) : ℤ) := by
    have := P.costateCycle.swd_fwd (k := 0) (hF 0)
    have := CostateCycle.elJ_ge _ _ (P.costateCycle.act_pos 0) (P.costateCycle.act_pos (0 + 1))
    push_cast; linarith
  obtain ⟨hdet, h10⟩ := P.wire_negEll hpos hd
  exact ⟨hdet, P.wire_spectral hdet h10⟩

end NormalPeriod

end SmoothedOctagon
