/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.SlowCertificate
public import LeanPool.C19KortewegDeVries.NativeQuadraticStep

/-! # Solvability of the forced live acoustic rows -/

@[expose] public section

namespace C19KdV

open C19Jeans C19Bogoliubov Complex
noncomputable section

/-- The exact co-rotating four-component row map used by the native centered mode. -/
def modalApply (b k d : ℝ) (f : ℂ) (u : Components ℂ) : Components ℂ :=
  let B : ℂ := (carrierCos b * d + matterSpatial b k : ℝ)
  let T : ℂ := ((carrier b).im : ℂ) * f
  ⟨(B + (2 * occupation b : ℝ)) * u.matterRadial - T * u.matterAngular +
      (realMix b k : ℂ) * u.chiRadial,
    T * u.matterRadial + B * u.matterAngular + (phaseMix b k : ℂ) * u.chiAngular,
    (realMix b k : ℂ) * u.matterRadial + (radialDiagonal b k d : ℂ) * u.chiRadial,
    (phaseMix b k : ℂ) * u.matterAngular + (phaseDiagonal b k d : ℂ) * u.chiAngular⟩

/-- The transpose null functional has the angular signs reversed.
This is an algebraic transpose in the complexified modal rows. -/
def leftProjection (e r : Components ℂ) : ℂ :=
  e.matterRadial * r.matterRadial - e.matterAngular * r.matterAngular +
    e.chiRadial * r.chiRadial - e.chiAngular * r.chiAngular

theorem transpose_rows (b k d : ℝ) (f : ℂ) (e u : Components ℂ) :
    leftProjection e (modalApply b k d f u) = leftProjection (modalApply b k d f e) u := by
  unfold leftProjection modalApply
  dsimp only
  ring

theorem null_projection {b k d : ℝ} {f : ℂ} {e : Components ℂ}
    (he : ModalRows b k d f e) (u : Components ℂ) :
    leftProjection e (modalApply b k d f u) = 0 := by
  rcases he with ⟨h1, h2, h3, h4⟩
  have h1' : (modalApply b k d f e).matterRadial = 0 := by
    unfold modalApply
    push_cast at h1 ⊢
    exact h1
  have h2' : (modalApply b k d f e).matterAngular = 0 := h2
  have h3' : (modalApply b k d f e).chiRadial = 0 := h3
  have h4' : (modalApply b k d f e).chiAngular = 0 := h4
  rw [transpose_rows]
  simp [leftProjection, h1', h2', h3', h4']

/-- The exact finite-pitch obstruction to forcing the native acoustic mode.
The regulator amplitude and phase contributions are part of the test. -/
theorem modal_forcing_iff {b k d : ℝ} {f : ℂ} {e : Components ℂ}
    (he : ModalRows b k d f e) (en : e.matterRadial = 1)
    (hb : Background b) (hr : radialDiagonal b k d ≠ 0)
    (hp : phaseDiagonal b k d ≠ 0) (hm : phaseMinor b k d ≠ 0) (r : Components ℂ) :
    (∃ u, modalApply b k d f u = r) ↔ leftProjection e r = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact null_projection he u
  · intro hz
    let V : ℂ := phaseMix b k
    let P : ℂ := phaseDiagonal b k d
    let R : ℂ := radialDiagonal b k d
    let D : ℂ := phaseMinor b k d
    let B : ℂ := (carrierCos b * d + matterSpatial b k : ℝ)
    have hR : R ≠ 0 := by
      change (radialDiagonal b k d : ℂ) ≠ 0
      exact_mod_cast hr
    have hP : P ≠ 0 := by
      change (phaseDiagonal b k d : ℂ) ≠ 0
      exact_mod_cast hp
    have hD : D ≠ 0 := by
      change (phaseMinor b k d : ℂ) ≠ 0
      exact_mod_cast hm
    have hminor : B * P - V^2 = D := by
      dsimp only [B, P, V, D]
      rw [← ofReal_mul, ← ofReal_pow, ← ofReal_sub, phaseMix_sq hb k]
      rfl
    let angular := (P * r.matterAngular - V * r.chiAngular) / D
    let u : Components ℂ := ⟨0, angular, r.chiRadial / R,
      (r.chiAngular - V * angular) / P⟩
    have ha : (modalApply b k d f u).matterAngular = r.matterAngular := by
      change _ * 0 + B * angular + V * ((r.chiAngular - V * angular) / P) = _
      dsimp only [angular]
      field_simp [hP, hD]
      linear_combination (P * r.matterAngular - V * r.chiAngular) * hminor
    have hc : (modalApply b k d f u).chiRadial = r.chiRadial := by
      change _ * 0 + R * (r.chiRadial / R) = _
      field_simp [hR]
      ring
    have hp' : (modalApply b k d f u).chiAngular = r.chiAngular := by
      change V * angular + P * ((r.chiAngular - V * angular) / P) = _
      field_simp [hP]
      ring
    have hm' := null_projection he u
    unfold leftProjection at hm' hz
    rw [en, ha, hc, hp'] at hm'
    rw [en] at hz
    have hψ : (modalApply b k d f u).matterRadial = r.matterRadial := by
      linear_combination hm' - hz
    refine ⟨u, ?_⟩
    cases r
    cases h : modalApply b k d f u
    simp_all

/-- The forced row test on the same periodic slow branch used for cubic dispersion. -/
theorem slow_periodic_forcing_test {s : ℝ} (hs : IsolatedSlope (64 / 1000) (65 / 1000) s) :
    ∀ᶠ n in Filter.atTop,
      let k := periodicSymbol n
      let p := periodicRoot (64/1000) (65/1000) s n
      let f := temporalOdd (-k*p) (tone k p)
      ∀ r : Components ℂ, (∃ u, modalApply seed k (-k*p) f u = r) ↔
        leftProjection (eigenComponents seed k (-k*p) f) r = 0 := by
  filter_upwards [periodic_root_exact hs, periodic_small_symbol] with n hn hk
  dsimp only
  obtain ⟨hr, hp, hm⟩ := mode_nonsingular hk (Or.inl hn.1) hn.2
  obtain ⟨hlo, hhi⟩ := small_temporal_band hk (Or.inl hn.1)
  obtain ⟨hz, -, -⟩ := unit_multiplier_law hlo hhi
  have hd : determinant seed (periodicSymbol n)
      (-periodicSymbol n * periodicRoot (64/1000) (65/1000) s n) = 0 := by
    rw [acoustic_native, hn.2, mul_zero]
  exact modal_forcing_iff (modal_rows_of_det seed_background hz hd hr hp hm) rfl
    seed_background hr hp hm

end

end C19KdV
