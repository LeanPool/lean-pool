/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.FrequentStatement
public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryThreshold
public import LeanPool.OrdinaryChowla.Terminal.Bands
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph

/-!
# Applying the polynomial geometry on terminal scenes

For fixed horizontal dimension and polynomial degree one rate step
pays for the form, its accuracy and the reciprocal density of the
selected vertices. The graph scale is one hundred block lengths.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Lift Chowla.Terminal Chowla.Levels Chowla.MarkedGraph Chowla.Ladder
open Real

universe u v

variable {a b B C : ℝ} {j : ℕ}

/-- The polynomial data of a marked scene admit a common small integer form on many vertices. -/
def SceneGeometry (D : Scene) (r A k : ℕ) : Prop :=
  ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α]
    {E : Edges α} {z : α → ℕ} {f : α → Word} {M : Bracket ι} {b₀ : ℕ}
    {v : α → ℕ → ι → ℝ} {w : α → ℕ → ℝ},
    Fintype.card ι = r →
    Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
    0 < b₀ → (b₀ : ℝ) ≤ rate D.x k → M.Bounded (rate D.x k) →
    Poly.Raw M A b₀ E (fun i => position D.h (z i)) v w D.Q (100 * (D.h : ℝ)) (rate D.x k) →
    ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), D.Y ≤ rate D.x (k + 1) * S.card ∧
      0 < a ∧ (a : ℝ) ≤ rate D.x (k + 1) ∧ m ≠ 0 ∧
      (∀ t, |(m t : ℝ)| ≤ rate D.x (k + 1)) ∧
      ∀ i ∈ S, ∃ P : ℕ → ℤ, ∀ t : ℝ, |t - z i| ≤ 100 * (D.h : ℝ) →
        |(a : ℝ) * (∑ q, (m q : ℝ) * vectorEval A (v i) t q) - rightEval A P t| ≤
          rate D.x (k + 1)

theorem eventually_scene_geometry (hb : 1000000 ≤ b)
    (r A k : ℕ) (hk : 1 ≤ k) (hg : Frequent.{u, v} r A) :
    ∀ᶠ D in scenes a b B C j, SceneGeometry.{u, v} D r A k := by
  classical
  have hb' : 0 < b := by linarith
  obtain ⟨L, c, _, hc, hg⟩ := hg
  have hlog := logY_power_Q (a := a) (B := B) (C := C) (j := j) 1000000
    (by simpa using hb : ((1000000 : ℕ) : ℝ) ≤ b)
  filter_upwards [(Y_tendsto hb').eventually hg, hlog, Q_power 3, height_power 2,
    window, (Q_tendsto hb').eventually_ge_atTop 100, rate_card hb' k hc,
    (rate_tendsto hk).eventually_ge_atTop 2, log_rad_tendsto.eventually_ge_atTop (L : ℝ),
    rate_pow_card hb' k 1] with D hg hlog hq hy hw hQ ht ht₂ hL hU
  intro α ι _ _ E z f M b₀ v w hr hgraph hb₀ hbound hM he
  have hh : 100 ≤ (D.h : ℝ) := hQ.trans hw.1.Qh
  have hh₀ : 0 < (D.h : ℝ) := Nat.cast_pos.mpr hw.1.h_pos
  have hh₁ : (D.Q : ℝ) ^ 20 ≤ 100 * (D.h : ℝ) := hw.1.long.trans (by linarith)
  have hh₂ : 100 * (D.h : ℝ) ≤ D.Y :=
    (mul_le_mul_of_nonneg_right hh hh₀.le).trans (by simpa only [sq] using hy)
  have hmass : D.Y * (D.U.card : ℝ) ^ 2 ≤ rate D.x k * countEdges E univ univ := by
    have hi := hgraph.dense
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (rate_pos ..),
      mul_comm _ (rate _ _)] at hi
    exact hi
  have hp := hgraph.positions
  have hn : 0 < (D.U.card : ℝ) := (pow_pos (rate_pos ..) _).trans_le hU
  let _ := nonempty_positions hp hn hmass
  rw [D.dyadic] at hp ht hmass
  obtain ⟨S, a, m, hS, ha, ha', _, hm, hm', hE⟩ :=
    hg D.Q hlog hq hr hp hgraph.balanced ht₂ ht hh₁ hh₂ hmass hb₀ hbound hM he
  have hpay := rate_nat_pow hL ((Nat.cast_nonneg _).trans hL) k
  refine ⟨S, a, m, hS.trans (mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg _)),
    ha, ha'.trans hpay, hm, fun t => (hm' t).trans hpay, ?_⟩
  intro i hi
  obtain ⟨P, hP⟩ := hE i hi
  refine ⟨P, fun t ht => (hP t ?_).trans hpay⟩
  rwa [position, mul_div_cancel₀ _ (by positivity)]

theorem eventually_scene_geometries (hb : 1000000 ≤ b)
    (d A k : ℕ) (hk : 1 ≤ k) (hg : ∀ r ≤ d, Frequent.{u, v} r A) :
    ∀ᶠ D in scenes a b B C j, ∀ r ≤ d, SceneGeometry.{u, v} D r A k := by
  induction d with
  | zero =>
    filter_upwards [eventually_scene_geometry hb 0 A k hk (hg _ le_rfl)] with D h
    intro r hr
    rwa [Nat.eq_zero_of_le_zero hr]
  | succ d ih =>
    filter_upwards [ih (fun r hr => hg r (Nat.le_succ_of_le hr)),
      eventually_scene_geometry hb (d + 1) A k hk (hg _ le_rfl)] with D h h'
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact h'
    exact h _ (Nat.le_of_lt_succ hlt)

end Chowla.PrimeTwist.Spectrum
