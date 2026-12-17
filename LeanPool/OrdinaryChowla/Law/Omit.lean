/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Swap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Omitting finitely many sites from a near-optimal prediction -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap

variable {u : Cut} {b : ℕ} {f g : Obs} {δ ε η : ℝ}

/-- Squared error is Lipschitz on the cube. -/
theorem loss_le_dist (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g) :
    loss u b f ≤ loss u b g + 4 * I u b (fun X n => |g X n - f X n|) := by
  rw [← I_const_mul _ _ _ (hg.bdd.sub hf.bdd).abs]
  unfold loss sqerr
  have h := (bdd_const 4).mul (hg.bdd.sub hf.bdd).abs
  rw [← I_add _ _ (bdd_L.sub hg.bdd).sq h]
  apply I_mono _ _ (bdd_L.sub hf.bdd).sq ((bdd_L.sub hg.bdd).sq.add h)
  intro X n
  have t : |2 * L n - f X n - g X n| ≤ 4 := by
    obtain ⟨x, y⟩ := abs_le.mp (abs_L n)
    obtain ⟨a, c⟩ := abs_le.mp (hf X n)
    obtain ⟨p, q⟩ := abs_le.mp (hg X n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e := mul_le_mul_of_nonneg_right t (abs_nonneg (g X n - f X n))
  rw [← abs_mul] at e
  linarith only [(le_abs_self _).trans e]

theorem clip_scaled_le (u : Cut) (b : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hg : UnitBound g) (hf : Bdd f)
    (h : I u b (fun X n => |μ * g X n - f X n|) ≤ μ * η) :
    I u b (fun X n => |g X n - clip (f X n / μ)|) ≤ η := by
  apply le_of_mul_le_mul_left _ hμ
  have h₀ := (hg.bdd.sub (unit_clip (fun X n => f X n / μ)).bdd).abs
  rw [← I_const_mul _ _ _ h₀]
  refine (I_mono u b ((bdd_const μ).mul h₀) (((bdd_const μ).mul hg.bdd).sub hf).abs ?_).trans h
  intro X n
  apply (mul_le_mul_of_nonneg_left (clip_dist (hg X n) _) hμ.le).trans
  rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, mul_sub, mul_div_cancel₀ _ hμ.ne']

/-- A near-best fit can be chosen after any prescribed finite list of
signs has been hidden. Use one fixed fit first. The second fit can be
taken arbitrarily accurate once all prime pairs have been selected. -/
theorem exists_fit_away (u : Cut) (b : ℕ) (E : Finset ℚ) (hε : 0 < ε) :
    ∃ f : Obs, Fit u b f ε ∧ Exterior E f := by
  let η := ε / 16
  have hη : 0 < η := by unfold η; positivity
  let δ := min η (η ^ 2 / (4 * ((↑(2 * b : ℕ) : ℝ) + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f, hf⟩ := exists_fit u (2 * b) hδ
  obtain ⟨J, hJ, hfJ⟩ := hf.ext
  have hJ' : 0 ∉ J := by simpa using hJ
  obtain ⟨A, hA⟩ := exists_swap_bound J (insert 0 E) hJ'
  obtain ⟨s, hs, hd, hK⟩ := exists_prime_pairs A ((1 + 5 * b / η) ^ 2)
  let μ := ∑ a ∈ s, (a.1 : ℝ)⁻¹
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hK
  have hm : 5 * b*√μ ≤ μ * η := by
    have h1 : 1 + 5 * b / η ≤ √μ := le_of_sq_le_sq (by rw [Real.sq_sqrt hμ.le]; exact hK)
      (Real.sqrt_nonneg _)
    have h2 := (div_le_iff₀ hη).mp (show 5 * b / η ≤ √μ by linarith)
    apply (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ)).trans
    rw [mul_right_comm, ← sq, Real.sq_sqrt hμ.le]
  let τ := μ * η / ((s.card : ℝ) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hsτ : s.card * τ ≤ μ * η := by
    have ht : τ * ((s.card : ℝ) + 1) = μ * η := div_mul_cancel₀ _ (by positivity)
    linarith only [hτ, ht]
  let ξ := min δ (τ ^ 2 / (4 * ((b : ℝ) + 1)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξδ : ξ ≤ δ := min_le_left _ _
  have hδ' : 4 * (↑(2 * b : ℕ) : ℝ) * δ ≤ η ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * ((↑(2 * b : ℕ) : ℝ) + 1))).mp
      (show δ ≤ _ from min_le_right _ (η ^ 2 / (4 * ((↑(2 * b : ℕ) : ℝ) + 1))))
    linarith only [h, hδ]
  have hξ' : 4 * b * ξ ≤ τ ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * ((b : ℝ) + 1))).mp
      (show ξ ≤ _ from min_le_right _ (τ ^ 2 / (4 * ((b : ℝ) + 1))))
    linarith only [h, hξ]
  let B := 2 * b + s.sup (fun a => a.2 * b)
  have hb : 2 * b ≤ B := Nat.le_add_right _ _
  have hb' : b ≤ B := by omega
  have hB : ∀ a ∈ s, a.2 * b ≤ B := fun a ha =>
    (le_sup (f := fun a => a.2 * b) ha).trans (Nat.le_add_left _ _)
  obtain ⟨g, hg⟩ := exists_fit u B hξ
  have hc := ((hg.restrict hb).weaken hξδ).dist_le hf hη.le hδ'
  have he := I_substitute s hs hd hf.bound hg hB hτ.le hξ'
  have hclose : I u b (fun X n => |μ * g X n - substitute s f X n|) ≤ μ * (3 * η) := by
    have := mul_le_mul_of_nonneg_left hc hμ.le
    change _ ≤ μ * _ + 5 * b*√μ + s.card * τ at he
    linarith only [this, he, hsτ, hm]
  have ho : Exterior (insert 0 E) (substitute s f) := by
    apply substitute_avoids hfJ s
    intro a ha
    obtain ⟨hp, hq, hpA, hpq, _⟩ := hs a ha
    exact ⟨hp.pos, hq.pos, fun r hr => (hA _ _ hp hq hpA (hpA.trans hpq) hpq.ne r hr).1⟩
  let w : Obs := fun X n => clip (substitute s f X n / μ)
  have hw : UnitBound w := unit_clip _
  have hw' : Exterior (insert 0 E) w := ho.map (fun x => clip (x / μ))
  refine ⟨w, ⟨hw'.mono (by simp), hw, ?_⟩, hw'.mono (subset_insert ..)⟩
  intro k hk
  have d : I u b (fun X n => |g X n - w X n|) ≤ 3 * η :=
    clip_scaled_le u b hμ hg.bound (hf.bound.bdd.substitute s) hclose
  have loss_g := (hg.restrict hb').near k hk
  have bound := loss_le_dist u b hw hg.bound
  have hδη : δ ≤ η := min_le_left _ _
  have heη : 16 * η = ε := by dsimp [η]; ring
  linarith only [hξδ, hδη, loss_g, bound, d, heη, hη]

end Chowla.Law
