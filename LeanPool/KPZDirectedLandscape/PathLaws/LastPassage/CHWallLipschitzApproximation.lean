/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Compact

/-! # CH wall lipschitz approximation -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace PathLaws.DL

/-- The continuous-wall envelopes in the construction of the same-floor comparison
(source plan, packet 5). -/
def chWallEnvelope {X : Type*} [MetricSpace X] (S : Set X) (f : X → ℝ)
    (K : ℝ≥0) (j : ℕ) (t : X) : ℝ :=
  ⨆ q : S, (f q - ((K : ℝ) + j + 1) * dist t q)

private theorem envelope_bdd {X : Type*} [MetricSpace X] (S : Set X) (f g : X → ℝ)
    (K : ℝ≥0) (hg : LipschitzWith K g) (hfg : ∀ q ∈ S, f q ≤ g q)
    (j : ℕ) (t : X) :
    BddAbove (range fun q : S => f q - ((K : ℝ) + j + 1) * dist t q) := by
  -- The Lipschitz majorant bounds every term of the supremum.
  refine ⟨g t, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h := hg.le_add_mul q t
  have hk : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hd : 0 ≤ dist t q := dist_nonneg
  rw [dist_comm (q : X) t] at h
  nlinarith [hfg q q.property, NNReal.coe_nonneg K]

/-- The envelope is bounded above by the Lipschitz majorant (source plan, packet 5). -/
theorem chWallEnvelope_le {X : Type*} [MetricSpace X] {S : Set X} (hS : S.Nonempty)
    {f g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hfg : ∀ q ∈ S, f q ≤ g q) (j : ℕ) (t : X) :
    chWallEnvelope S f K j t ≤ g t := by
  let : Nonempty S := hS.to_subtype
  apply ciSup_le
  intro q
  have h := hg.le_add_mul q t
  rw [dist_comm (q : X) t] at h
  have hd : 0 ≤ dist t q := dist_nonneg
  have hk : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  nlinarith [hfg q q.property, NNReal.coe_nonneg K]

/-- The envelope dominates the original floor on the time set (source plan, packet 5). -/
theorem le_chWallEnvelope {X : Type*} [MetricSpace X] {S : Set X}
    {f g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hfg : ∀ q ∈ S, f q ≤ g q) (j : ℕ) {t : X} (ht : t ∈ S) :
    f t ≤ chWallEnvelope S f K j t := by
  -- Select the term indexed by t itself.
  have h := le_ciSup (envelope_bdd S f g K hg hfg j t) ⟨t, ht⟩
  simpa only [chWallEnvelope, dist_self, mul_zero, sub_zero] using h

/-- Increasing the penalty decreases the envelope (source plan, packet 5). -/
theorem chWallEnvelope_antitone {X : Type*} [MetricSpace X] {S : Set X}
    (hS : S.Nonempty) {f g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hfg : ∀ q ∈ S, f q ≤ g q) {i j : ℕ} (hij : i ≤ j) (t : X) :
    chWallEnvelope S f K j t ≤ chWallEnvelope S f K i t := by
  let : Nonempty S := hS.to_subtype
  apply ciSup_le
  intro q
  calc
    _ ≤ f q - ((K : ℝ) + i + 1) * dist t q := by
      have h : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hd : 0 ≤ dist t q := dist_nonneg
      nlinarith
    _ ≤ chWallEnvelope S f K i t := le_ciSup (envelope_bdd S f g K hg hfg i t) q

/-- Each envelope is Lipschitz with its penalty constant (source plan, packet 5). -/
theorem chWallEnvelope_lipschitz {X : Type*} [MetricSpace X] {S : Set X}
    (hS : S.Nonempty) {f g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hfg : ∀ q ∈ S, f q ≤ g q) (j : ℕ) :
    LipschitzWith (K + j + 1) (chWallEnvelope S f K j) := by
  let : Nonempty S := hS.to_subtype
  apply LipschitzWith.of_le_add_mul
  intro x y
  change (⨆ q : S, f q - ((K : ℝ) + j + 1) * dist x q) ≤
    chWallEnvelope S f K j y + (↑(K + j + 1) : ℝ) * dist x y
  apply ciSup_le
  intro q
  -- Compare each term at x with its counterpart at y using the triangle inequality.
  have hq := le_ciSup (envelope_bdd S f g K hg hfg j y) q
  change f q - ((K : ℝ) + j + 1) * dist y q ≤ chWallEnvelope S f K j y at hq
  have hd := dist_triangle y x (q : X)
  rw [dist_comm y x] at hd
  have hc : 0 ≤ (K : ℝ) + j + 1 := by positivity
  simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  nlinarith

/-- Uniform clearance above the floor eventually gives strict clearance above the
continuous envelopes (source plan, packet 5). -/
theorem chWallEnvelope_eventually_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : Set X} (hS : S.Nonempty) {f g : X → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hfg : ∀ q ∈ S, f q ≤ g q)
    (p : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ t ∈ S, f t + δ ≤ p t) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ S, chWallEnvelope S f K j t < p t := by
  let : Nonempty S := hS.to_subtype
  let G : C(X, ℝ) := ⟨g, hg.continuous⟩
  -- Uniform continuity supplies a common radius; compactness bounds g and p.
  obtain ⟨ε, hε, huc⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous)) (δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖G‖ + ‖p‖ + δ) / ε)
  have hNε : ‖G‖ + ‖p‖ + δ < (N : ℝ) * ε := by
    apply (div_lt_iff₀ hε).mp at hN
    exact hN
  filter_upwards [eventually_ge_atTop N] with j hj
  intro t ht
  have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
  have htbound := p.norm_coe_le_norm t
  rw [Real.norm_eq_abs] at htbound
  have htlower := (abs_le.mp htbound).1
  -- Bound every term by the same strict margin before taking the supremum.
  have hsup : chWallEnvelope S f K j t ≤ p t - δ / 2 := by
    apply ciSup_le
    intro q
    by_cases hnear : dist t (q : X) < ε
    -- Nearby points retain half the original margin.
    · have hclose := huc hnear
      rw [Real.dist_eq] at hclose
      have hpq : p q - p t < δ / 2 := by
        have := (abs_lt.mp hclose).1
        linarith
      have hd : 0 ≤ dist t (q : X) := dist_nonneg
      have hc : 0 ≤ (K : ℝ) + j + 1 := by positivity
      nlinarith [hp q q.property]
    -- For distant points, the growing penalty exceeds the two uniform bounds.
    · have hfar : ε ≤ dist t (q : X) := le_of_not_gt hnear
      have hgbound := G.norm_coe_le_norm q
      rw [Real.norm_eq_abs] at hgbound
      have hgupper := (abs_le.mp hgbound).2
      change g q ≤ ‖G‖ at hgupper
      have hK : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
      have hd : 0 ≤ dist t (q : X) := dist_nonneg
      have hpen : (N : ℝ) * ε ≤ (j : ℝ) * dist t (q : X) :=
        mul_le_mul hjN hfar (le_of_lt hε) (by positivity)
      nlinarith [hfg q q.property]
  linarith

end PathLaws.DL
