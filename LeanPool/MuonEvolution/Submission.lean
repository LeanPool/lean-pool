/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Attainment
public import LeanPool.MuonEvolution.Basic
public import LeanPool.MuonEvolution.Evolution
public import LeanPool.MuonEvolution.Falsification
public import LeanPool.MuonEvolution.Residual

/-! # Muon evolution exercises

Each exercise states one main result of the project
with its full quantified type. -/

open LeanPool.MuonEvolution


theorem problem_evolve_closed_form :
    ∀ (p : Params) (kappa : Rat) (t : Nat), evolve p kappa t = p.target + p.q ^ t *
    (kappa - p.target) :=
  evolve_closed_form

theorem problem_fixed_point_evolution :
    ∀ (p : Params), (∀ (t : Nat), evolve p p.target t = p.target ∧ shiftAt p p.target t
    = targetShift p) ∧ (p.q ≠ 1 → ∀ (kappa : Rat), step p kappa = kappa → kappa =
    p.target) :=
  fixed_point_evolution

theorem problem_evolve_add :
    ∀ (p : Params) (kappa : Rat) (s t : Nat), evolve p (evolve p kappa s) t = evolve p
    kappa (s + t) :=
  evolve_add

theorem problem_history_difference :
    ∀ (p : Params) (a b : Rat) (t : Nat), evolve p a t - evolve p b t = p.q ^ t * (a -
    b) ∧ shiftAt p a t - shiftAt p b t = p.q ^ t * (shiftOf p.eps a - shiftOf p.eps b) :=
  history_difference

theorem problem_contraction_bound :
    ∀ {p : Params}, 0 ≤ p.q → p.q ≤ 1 → ∀ (kappa : Rat) (t : Nat), absRat (deviationAt p
    kappa t) = p.q ^ t * absRat (kappa - p.target) ∧ absRat (deviationAt p kappa t) ≤
    absRat (kappa - p.target) ∧ absRat (shiftDeviationAt p kappa t) = p.q ^ t * absRat
    (shiftOf p.eps kappa - targetShift p) ∧ ∀ (s : Nat), t ≤ s → absRat (deviationAt p
    kappa s) ≤ absRat (deviationAt p kappa t) :=
  contraction_bound

theorem problem_residual_attainment_iff :
    ∀ {p : Params}, p.eps ≠ 0 → ∀ (kappa : Rat) (t : Nat), (shiftAt p kappa t = residual
    ↔ evolve p kappa t = kappaFor p.eps residual) ∧ (p.q ≠ 0 → (shiftAt p kappa t =
    residual ↔ kappa = p.target + (kappaFor p.eps residual - p.target) / p.q ^ t)) :=
  residual_attainment_iff

theorem problem_residual_attainment_construction :
    ∀ {p : Params}, p.eps ≠ 0 → p.q ≠ 0 → ∀ (t : Nat), ∃ kappa0, kappa0 = p.target +
    (kappaFor p.eps residual - p.target) / p.q ^ t ∧ shiftAt p kappa0 t = residual ∧
    evolve p kappa0 t = kappaFor p.eps residual :=
  residual_attainment_construction

theorem problem_driven_residual_attainment :
    ∀ {p : Params}, p.eps ≠ 0 → ∀ (kappa : Rat) {t : Nat}, geom p.q t ≠ 0 → ∃ G, G =
    (kappaFor p.eps residual - p.q ^ t * kappa) / geom p.q t ∧ drivenShiftAt p G kappa t
    = residual ∧ drivenEvolve p G kappa t = kappaFor p.eps residual :=
  driven_residual_attainment

theorem problem_attainment_nonunique :
    ∀ {p : Params}, p.eps ≠ 0 → p.q ≠ 0 → ∀ {kappa : Rat} {t : Nat}, geom p.q t ≠ 0 →
    kappa ≠ p.target + (kappaFor p.eps residual - p.target) / p.q ^ t → ∃ kappa0 G,
    shiftAt p kappa0 t = residual ∧ drivenShiftAt p G kappa t = residual ∧ kappa ≠
    kappa0 ∧ evolve p kappa0 t = drivenEvolve p G kappa t :=
  attainment_nonunique

theorem problem_kappa_one_evolution_overshoot :
    ∀ {p : Params}, p.target = 1 → epsLo ≤ p.eps → p.eps ≤ epsHi → ∀ (t : Nat), evolve p
    1 t = 1 ∧ 6931 / 50 ≤ shiftAt p 1 t ∧ shiftAt p 1 t ≤ 6931 / 20 ∧ residual < shiftAt
    p 1 t ∧ 18 / 5 * residual < shiftAt p 1 t ∧ shiftAt p 1 t < 46 / 5 * residual :=
  kappa_one_evolution_overshoot

theorem problem_residual_gap_evolution_disjoint :
    ∀ {p₁ p₂ : Params}, epsLo ≤ p₁.eps → p₁.eps ≤ epsHi → epsLo ≤ p₂.eps → p₂.eps ≤
    epsHi → ∀ {a b : Rat} {s t : Nat}, shiftAt p₁ a s = residual → shiftAt p₂ b t =
    methodGap → evolve p₁ a s ≤ 1900 / 6931 ∧ 4460 / 6931 ≤ evolve p₂ b t ∧ evolve p₁ a
    s < evolve p₂ b t ∧ evolve p₁ a s ≠ evolve p₂ b t :=
  residual_gap_evolution_disjoint

theorem problem_residual_band_iff :
    ∀ {p : Params}, 0 < p.eps → ∀ (kappa δ : Rat) (t : Nat), absRat (shiftAt p kappa t -
    residual) ≤ δ ↔ absRat (evolve p kappa t - kappaFor p.eps residual) ≤ δ / (hvp *
    p.eps) :=
  residual_band_iff

theorem problem_readout_threshold_iff :
    ∀ {p : Params}, 0 < p.eps → 0 < p.q → ∀ (kappa R : Rat) (t : Nat), shiftAt p kappa t
    ≤ R ↔ kappa ≤ p.target + (kappaFor p.eps R - p.target) / p.q ^ t :=
  readout_threshold_iff

theorem problem_jump_falsification :
    ∀ {p : Params}, 0 ≤ p.q → p.q ≤ 1 → ∀ (kappa : Rat) (t : Nat), absRat (shiftAt p
    kappa (t + 1) - shiftAt p kappa t) = (1 - p.q) * absRat (targetShift p - shiftAt p
    kappa t) ∧ absRat (shiftAt p kappa (t + 1) - shiftAt p kappa t) ≤ absRat
    (targetShift p - shiftAt p kappa t) ∧ (shiftAt p kappa t ≤ targetShift p → shiftAt p
    kappa t ≤ shiftAt p kappa (t + 1) ∧ shiftAt p kappa (t + 1) ≤ targetShift p) ∧
    (targetShift p ≤ shiftAt p kappa t → targetShift p ≤ shiftAt p kappa (t + 1) ∧
    shiftAt p kappa (t + 1) ≤ shiftAt p kappa t) :=
  jump_falsification

theorem problem_capstone_muon_evolution :
    ∀ {p : Params}, 0 < p.q → p.q ≤ 1 → 0 < p.eps → epsLo ≤ p.eps → p.eps ≤ epsHi → ∀
    (kappa : Rat) (t : Nat), (∀ (k : Rat), evolve p k t = p.target + p.q ^ t * (k -
    p.target)) ∧ (∃ kappa0, kappa0 = p.target + (kappaFor p.eps residual - p.target) /
    p.q ^ t ∧ shiftAt p kappa0 t = residual) ∧ (shiftAt p kappa t = residual ↔ kappa =
    p.target + (kappaFor p.eps residual - p.target) / p.q ^ t) ∧ absRat (deviationAt p
    kappa t) = p.q ^ t * absRat (kappa - p.target) ∧ absRat (shiftAt p kappa (t + 1) -
    shiftAt p kappa t) = (1 - p.q) * absRat (targetShift p - shiftAt p kappa t) ∧
    (shiftAt p kappa t ≤ residual ↔ kappa ≤ p.target + (kappaFor p.eps residual -
    p.target) / p.q ^ t) ∧ ∀ (s : Nat), shiftAt { q := p.q, target := 1, eps := p.eps }
    1 s ≠ residual ∧ residual < shiftAt { q := p.q, target := 1, eps := p.eps } 1 s :=
  capstone_muon_evolution
