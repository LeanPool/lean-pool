/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.Explosive
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# The economy and the explosive region (Lemma 2.2, pathwise part)

Types live in a finite set `Z`. Each type `z` has its own life-cycle problem `L z` (the paper
uses common `T, β, σ, μ, A`; only the paper-form statements of Theorems 1 and 2 assume a common
`T`). The bequest function is `g a z`, and `P` is the transition matrix of types. The bequest
`a_n` of generation `n` follows `a_n = g(a_{n-1}, z_n)`.

## The standard part, taken as a hypothesis

`Economy.Assumptions` contains, besides the paper's assumptions, two hypotheses that the paper
calls standard: `g(·, z)` is a bequest function (`LifeCycle.IsBequestFunction`) and it is
measurable (the paper states that it is continuous).

## Main results

* `Assumptions.explosive` (Lemma 2.2, first part): if `a_0 > Mbar`, then the sequence `{a_n}` is
  strictly increasing and diverges to infinity for every realization of types `{z_n}`.
* `Assumptions.exists_iterate_gt_Mbar`: if `Y(z*) > L(z*)`, then `h_{z*}^N(0) > Mbar` for some `N`.
* `Assumptions.eventually_lower`: `g(a, z) ≥ (1 - ε) G(z) a` for all large `a`, uniformly in `z`.
-/

@[expose] public section

open Real Filter Topology Finset

namespace BBL

/-- The economy: life-cycle problems, bequest function, and transition matrix of types. -/
structure Economy (Z : Type*) where
  /-- The life-cycle problem of each type. -/
  L : Z → LifeCycle
  /-- The bequest function `g(a, z)`. -/
  g : ℝ → Z → ℝ
  /-- The transition matrix of types. -/
  P : Matrix Z Z ℝ

namespace Economy

variable {Z : Type*} [Fintype Z] [Nonempty Z] (E : Economy Z)

/-- The assumptions on the economy. `bequest` and `measurable` are the standard facts that the
paper does not prove. -/
structure Assumptions : Prop where
  life : ∀ z, (E.L z).Assumptions
  /-- **Standard hypothesis**: `g(·, z)` is the optimal bequest. -/
  bequest : ∀ z, (E.L z).IsBequestFunction fun a => E.g a z
  /-- **Standard hypothesis**: `g(·, z)` is measurable (the paper: continuous). -/
  measurable : ∀ z, Measurable fun a => E.g a z
  nonneg : ∀ i j, 0 ≤ E.P i j
  rowsum : ∀ i, ∑ j, E.P i j = 1
  irreducible : E.P.IsIrreducible

/-- Lifetime gross return `G(z) = R(z)^T`. -/
def G (z : Z) : ℝ := (E.L z).G

/-- The threshold `Mbar = max_z Mbar(z)` of (5). -/
noncomputable def Mbar : ℝ := univ.sup' univ_nonempty fun z => (E.L z).Mbar

lemma le_Mbar (z : Z) : (E.L z).Mbar ≤ E.Mbar := le_sup' (fun z => (E.L z).Mbar) (mem_univ z)

lemma Mbar_nonneg : 0 ≤ E.Mbar :=
  le_trans (E.L (Classical.arbitrary Z)).Mbar_nonneg (E.le_Mbar _)

variable {E}

namespace Assumptions

variable (hE : E.Assumptions)
include hE

omit [Nonempty Z] in
lemma G_pos (z : Z) : 0 < E.G z := (hE.life z).G_pos
omit [Nonempty Z] in
lemma one_lt_G (z : Z) : 1 < E.G z := (hE.life z).one_lt_G

/-- `h(a) = min_z h_z(a)`. -/
noncomputable def hmin (a : ℝ) : ℝ := univ.inf' univ_nonempty fun z => (hE.life z).h a

lemma hmin_continuous : Continuous hE.hmin :=
  Continuous.finset_inf'_apply (f := fun z a => (hE.life z).h a) univ_nonempty
    fun z _ => (hE.life z).h_continuous

lemma hmin_monotone : Monotone hE.hmin := fun _ _ hab =>
  le_inf' _ _ fun z hz => (inf'_le _ hz).trans ((hE.life z).h_monotone hab)

lemma hmin_le (z : Z) (a : ℝ) : hE.hmin a ≤ (hE.life z).h a :=
  inf'_le (fun z => (hE.life z).h a) (mem_univ z)

lemma lt_hmin {a : ℝ} (ha : E.Mbar < a) : a < hE.hmin a := by
  rw [hmin, lt_inf'_iff]
  intro z _
  exact (hE.life z).lt_h_of_Mbar_lt (lt_of_le_of_lt (E.le_Mbar z) ha)

omit [Nonempty Z] in
lemma g_pos {a : ℝ} (ha : 0 < a) (z : Z) : 0 < E.g a z :=
  (LifeCycle.bequest_bounds' (hE.life z) (hE.bequest z) ha).1

omit [Nonempty Z] in
lemma g_le {a : ℝ} (ha : 0 < a) (z : Z) : E.g a z ≤ E.G z * a + (E.L z).Y :=
  (LifeCycle.bequest_bounds' (hE.life z) (hE.bequest z) ha).2.2

omit [Nonempty Z] in
lemma h_le_g {a : ℝ} (ha : 0 < a) (z : Z) : (hE.life z).h a ≤ E.g a z :=
  (hE.life z).le_bequest (hE.bequest z) ha

lemma hmin_le_g {a : ℝ} (ha : 0 < a) (z : Z) : hE.hmin a ≤ E.g a z :=
  (hE.hmin_le z a).trans (hE.h_le_g ha z)

/-- Above `Mbar`, the bequest exceeds initial wealth for every type. -/
lemma lt_g {a : ℝ} (ha : E.Mbar < a) (z : Z) : a < E.g a z :=
  lt_of_lt_of_le (hE.lt_hmin ha) (hE.hmin_le_g (lt_of_le_of_lt E.Mbar_nonneg ha) z)

/-- **Lemma 2.2** (first part). If `a_0 > Mbar`, then the sequence `{a_n}` is strictly increasing
and diverges to infinity for every realization of types `{z_n}`. -/
theorem explosive {a : ℕ → ℝ} {zs : ℕ → Z} (hrec : ∀ n, a (n + 1) = E.g (a n) (zs (n + 1)))
    (h0 : E.Mbar < a 0) : StrictMono a ∧ Tendsto a atTop atTop := by
  obtain ⟨-, hiter⟩ := tendsto_iterate_atTop hE.hmin_continuous (x₀ := a 0)
    fun x hx => hE.lt_hmin (lt_of_lt_of_le h0 hx)
  have key : ∀ n, hE.hmin^[n] (a 0) ≤ a n ∧ E.Mbar < a n := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, h0⟩
    | succ n ih =>
      have hpos : 0 < a n := lt_of_le_of_lt E.Mbar_nonneg ih.2
      have h1 : hE.hmin (a n) ≤ a (n + 1) := by rw [hrec n]; exact hE.hmin_le_g hpos _
      have h2 : a n < hE.hmin (a n) := hE.lt_hmin ih.2
      refine ⟨?_, by linarith [ih.2]⟩
      rw [Function.iterate_succ_apply']
      exact (hE.hmin_monotone ih.1).trans h1
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, tendsto_atTop_mono (fun n => (key n).1) hiter⟩
  rw [hrec n]
  exact hE.lt_g (key n).2 _

/-- Wealth stays above `Mbar` once it is there. -/
lemma Mbar_lt_g {a : ℝ} (ha : E.Mbar < a) (z : Z) : E.Mbar < E.g a z :=
  lt_trans ha (hE.lt_g ha z)

/-- Under (7), `h_{z*}^N(0) > Mbar` for some `N`. -/
theorem exists_iterate_gt_Mbar {zs : Z} (hL : (E.L zs).Lc < (E.L zs).Y) :
    ∃ N, E.Mbar < (hE.life zs).h^[N] 0 := by
  obtain ⟨-, hiter⟩ := tendsto_iterate_atTop (hE.life zs).h_continuous (x₀ := 0)
    fun x hx => (hE.life zs).lt_h_of_Lc_lt_Y hL hx
  exact (hiter.eventually_gt_atTop E.Mbar).exists

omit [Nonempty Z] in
/-- `g(a, z) ≥ (1 - ε) G(z) a` for all large `a`, uniformly in `z` (Lemma 2.1). -/
theorem eventually_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ H, 0 < H ∧ ∀ a, H ≤ a → ∀ z, (1 - ε) * E.G z * a ≤ E.g a z := by
  have h : ∀ᶠ a in atTop, ∀ z, (1 - ε) * E.G z < E.g a z / a := by
    rw [eventually_all]
    intro z
    have ht := LifeCycle.tendsto_bequest_div (hE.life z) (hE.bequest z)
    have hlt : (1 - ε) * E.G z < (E.L z).G := by
      have := hE.G_pos z; simp only [G] at this ⊢; nlinarith
    exact (tendsto_order.1 ht).1 _ hlt
  obtain ⟨H, hH⟩ := eventually_atTop.1 h
  refine ⟨max H 1, by positivity, fun a ha z => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ha)
  have := hH a (le_trans (le_max_left _ _) ha) z
  rw [lt_div_iff₀ ha0] at this
  exact this.le

end Assumptions

end Economy

end BBL
