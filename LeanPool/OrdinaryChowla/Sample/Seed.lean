/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Weights

/-! # Initial data at the precision needed by the paired prime iteration

A diagonal choice lets the prediction error and the discarded mass go to
zero simultaneously. No rate of approximation by exterior queries is needed.
-/

@[expose] public section
open Filter Real Finset Chowla.Divisors Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

/-- The initial dictionary at one scale, with precision ε for both the
prediction and the lost mass. -/
def Seed (u : Cut) (b : ℕ) (ε : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q ^ 2) → ℝ))
      (a : ℕ → ℕ → Fin (Q ^ 2) → ℝ),
    SeedWeights A U V ε Q ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2 * (book.card : ℝ)) ≤ (Q : ℝ) ^ 2 * rho₀ Q / (V / mass A) ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2 * Q * b ≤ B →
      risk u (Q * b) (Q ^ 2) f (fun n => W A U V n) a ≤
        (16 * δ + ε) * Q * (Q : ℝ) ^ 2

theorem seed_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := by
  obtain ⟨c, hc, h⟩ := initial_of_supply hs u b hε
  filter_upwards [h ε hε, stage_cap_eventually, stage_budget_eventually hc] with Q hi hcap hr
  obtain ⟨A, U, V, book, a, hQ, hA, hm, hU, hV, h0, h1, hl, ha, hv, hc', he⟩ := hi
  have hb : V / mass A ≤ cap₀ Q :=
    (Real.log_le_iff_le_exp (div_pos hV hm)).mp (h1.trans hcap)
  refine ⟨A, U, V, book, a, seedWeights_of_initial hQ hA hm hU hV h0 hb hl, ha, hv, ?_, he⟩
  apply hc'.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (div_pos hV hm).le

theorem seeds_of_supply (hs : Supply) (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let P := fun Q j : ℕ => Seed u b (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := seed_of_supply hs u b (show 0 < tol j by
    unfold tol
    positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

end Chowla.Sample
