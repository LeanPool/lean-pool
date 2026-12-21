/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Paths.Choices
public import LeanPool.OrdinaryChowla.Paths.PrimeBudget
public import LeanPool.OrdinaryChowla.Paths.Spread
public import LeanPool.OrdinaryChowla.PrimeTwist.Majorant

/-! # Iterating the lifted graph at the arithmetic scales

This module joins the dyadic-prime comparison, the four-step path theorem,
the two choices of endpoint cutoff, and the labelled pruning iteration.
The single-lift hypothesis is left in a form shared by both applications.
-/

@[expose] public section
noncomputable section

/-! ## The four-step graph construction for labelled dyadic-prime edges

The ambient threshold is independent of the finite vertex set, the
placement of the vertices, the prescribed edge set and the choice of σ.
-/

section

open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {Y Q d A a : ℝ}

theorem density_kernel {α : Type*} [Fintype α] (hY : 0 < Y)
    {P : Finset ℕ} (hp : 0 < P.card) {E : Edges α}
    (hd : 8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ) :
    8 * d * mass (1 / Y) (univ : Finset α) ≤
      edges (1 / Y) (kernel Y P E) univ univ := by
  classical
  rw [kernel_edges hY, mass, card_univ, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  field_simp

/-- Stable data on the induced labelled graph. -/
def Prepared {α : Type*} [Fintype α] [DecidableEq α] (Y : ℝ) (P : Finset ℕ)
    (E : Edges α) (d σ : ℝ) (U W : Finset α) (V : ℕ → Finset α) : Prop :=
  Stable (1 / Y) arithmeticConst (spectralError P.card)
    (side arithmeticConst d) (floorDeg arithmeticConst d σ)
    (width arithmeticConst d σ) (totalLoss P.card) σ (beta arithmeticConst d σ)
    (kernel Y P (induced E (V 4))) U W V

/-- Direct input from the prime expansion theorem to the uniform construction.
Here 8d is the input edge density. A common lower bound A dᵏ is
permitted for all test-set thresholds used in the applications. -/
theorem eventually_prepare_primes (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (hA : 0 < A) (k : ℕ) (ha : a * ((48 + 16 * k : ℕ) : ℝ) < 1 / 40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {X : α → ℝ} {E : Edges α} {d σ : ℝ},
      Positions E X P Y Q → Balanced E → Range A k d σ →
      (P.card : ℝ) ^ (-a) ≤ 8 * d →
      8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d σ U W V := by
  filter_upwards [eventually_dyadic_budget hGRH arithmeticConst_pos hA k ha,
    eventually_majorant hGRH, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
      with Y hb hmaj hy
  intro Q hQ hQY
  let P := dyadicPrimes Q
  obtain ⟨hN, _, hsteps, hadm⟩ := hb Q hQ hQY
  have hP : 0 < P.card := Nat.cast_pos.mp hN
  refine ⟨hP, hsteps, ?_⟩
  intro α inst dec ne X E d σ hpos hsym hr hdens hcount
  have hY := hpos.ypos
  have hw : 0 < 1 / Y := by positivity
  have h₁ : Real.log Y ^ 44 ≤ Q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log Y) (show 44 ≤ 1000000 by decide)).trans hQ
  have h₂ : Q ≤ Y :=
    (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.hQ (show 1 ≤ 3 by decide)).trans hQY
  have hm : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E) := by
    apply hmaj Q h₁ h₂ X E _ hpos.sep hpos.labels
    · intro x y p q h
      exact (hpos.loc h).trans (by linarith [hpos.hQ])
    · intro x
      constructor <;> linarith [(hpos.scale x).1, (hpos.scale x).2]
  have hm0 : 0 < mass (1 / Y) (univ : Finset α) := by
    rw [mass, card_univ]
    exact mul_pos hw (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨U, W, hs⟩ := prepare (hpos.bounds hsym hP) hw hm hm0 hpos.mass_bound
    (density_kernel hY hP hcount) (hadm d σ hr hdens)
  refine ⟨U, W, layer (1 / Y) (kernel Y P E) (floorDeg arithmeticConst d σ) (U ∪ W), ?_⟩
  rw [Prepared, kernel_induced]
  exact hs

end Chowla.Paths

end

/-! ## Returning the stable-kernel iteration to the labelled graphs -/

section

open Finset
namespace Chowla.Paths

open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Y Q C ε t d b B e σ β : ℝ} {U W : Finset α} {V : ℕ → Finset α}
  {P : Finset ℕ} {X : α → ℝ} {E : Edges α}

/-- The geometric or frequency data can depend on the actual retained labels.
The hypothesis is one lift on an admissible graph with the current data.
The resulting data must persist on subgraphs. -/
theorem Stable.iterate_labelled
    (h : Stable (1 / Y) C ε t d b B σ β (kernel Y P E) U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G → ∀ R,
      Design (1 / Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤ e * (Y * (P.card : ℝ) ^ 2) ∧
        F (j + 1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧ ∃ R,
      State (1 / Y) d b (n * e) (kernel Y P E) (kernel Y P G) R ∧
      d * mass (1 / Y) R ≤ 8 * (n * e) ∧
      Design (1 / Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) := by
  let L := fun j (T : α → α → ℝ) (_ : Finset α) =>
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F j G ∧ T = kernel Y P G
  have hL : L 0 (kernel Y P E) ∅ := ⟨E, le_rfl, hsym, h₀, rfl⟩
  have hY := hpos.ypos
  suffices ∃ T R, L n T R ∧ State (1 / Y) d b (n * e) (kernel Y P E) T R ∧
      d * mass (1 / Y) R ≤ 8 * (n * e) ∧ Design (1 / Y) T (U \ R) (W \ R)
        (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) by
    obtain ⟨T, R, ⟨G, hg, hgs, hfg, rfl⟩, st, hcost, hd⟩ := this
    exact ⟨G, hg, hgs, hfg, R, st, hcost, hd⟩
  apply h.iterate L hL n he hn
  intro j hj T R hT hd
  obtain ⟨G, hg, hgs, hfg, rfl⟩ := hT
  obtain ⟨H, hh, hhs, hl, hr⟩ := lift j hj G hg hgs hfg R hd
  have hHE := hh.trans hg
  refine ⟨kernel Y P H, (hpos.sub hHE).bounds hhs hP, kernel_mono hY.le hh P, ?_, ?_⟩
  · rw [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ (by positivity)]
    exact hl
  · intro S _
    refine ⟨induced H (univ \ S), (induced_le _ _).trans hHE, hhs.induced _,
      hsub hr (induced_le _ _), ?_⟩
    rw [kernel_induced]
    rfl

end Chowla.Paths

end

open Finset Filter
namespace Chowla.Paths
open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : Finset ℕ} {Y Q d σ c a : ℝ} {X : α → ℝ} {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α}

/-- The uniform interface for one geometric step and for the terminal graph. -/
structure Ready (Y : ℝ) (P : Finset ℕ) (E : Edges α) (d σ : ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design (1 / Y) (kernel Y P E) U W V (side arithmeticConst d / 2)
    (floorDeg arithmeticConst d σ / 2) σ (beta arithmeticConst d σ / 2)
  majorant : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E)

/-- The retained kernel is induced on the original labelled graph, so all
external deletions can be specified by actual subcollections of labels. -/
theorem Prepared.iterate (h : Prepared Y P E d σ U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (hn : n * stageLoss P.card ≤ totalLoss P.card)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G →
      ∀ U' W' V', Ready Y P G d σ U' W' V' →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ) ^ 2) ∧ F (j + 1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧
      ∃ U' W' V', Ready Y P G d σ U' W' V' := by
  unfold Prepared at h
  have hle := induced_le E (V 4)
  have hs : 0 ≤ stageLoss P.card := by unfold stageLoss; positivity
  have hl (j : ℕ) (hj : j < n) (G : Edges α) (hg : G ≤ induced E (V 4))
      (hgs : Balanced G) (hfg : F j G) (R : Finset α)
      (hD : Design (1 / Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
          (side arithmeticConst d / 2) (floorDeg arithmeticConst d σ / 2)
          σ (beta arithmeticConst d σ / 2)) :
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ) ^ 2) ∧ F (j + 1) H :=
    lift j hj G (hg.trans hle) hgs hfg _ _ _
      ⟨hD, h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩
  obtain ⟨G, hg, hgs, hfg, R, _, _, hD⟩ := h.iterate_labelled
    (hpos.sub hle) (hsym.induced _) hP F (hsub h₀ hle) hsub n hs hn hl
  exact ⟨G, hg.trans hle, hgs, hfg, _, _, _, hD, h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩

/-- Given an ordinary labelled graph of density at least 8d, supply all
estimates needed for the adaptive lifting iteration. J = 0 is allowed.
The displayed scale gap controls the allowed density exponent. -/
theorem eventually_ready (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (hc : 0 < c) (ha : a * 512 < 1 / 40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {X : ι → ℝ} {E : Edges ι} {d J : ℝ},
      Positions E X P Y Q → Balanced E → 0 < d → d ≤ 1 →
      0 ≤ J → (1 + J) * d ≤ 1 → (P.card : ℝ) ^ (-a) ≤ 8 * d →
      8 * d * (Fintype.card ι : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d (testCut arithmeticConst c d J) U W V := by
  obtain ⟨A, hA, hcut⟩ := testCut_range arithmeticConst_pos hc
  have ha' : a * ((48 + 16 * 29 : ℕ) : ℝ) < 1 / 40000 := by norm_num; exact ha
  filter_upwards [eventually_prepare_primes hGRH hA 29 ha'] with Y hy
  intro Q hlo hup
  obtain ⟨hp, hl, h⟩ := hy Q hlo hup
  refine ⟨hp, hl, ?_⟩
  intro ι inst dec ne X E d J hpos hsym hd hd1 hj hj1
  exact h hpos hsym (hcut d J hd hd1 hj hj1)

end Chowla.Paths
