/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.GammaLimit
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalk
import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalkLaw
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# The exponential walk against block data

The walk only moves to the left, so against data that are constant on a block it can hit only at
the first row of the block. `klHit X0 F m x = E_x[F(τ, B_τ) 1_{τ < m}]` is therefore `F(0, x)` if
`x` lies above the first block (`klHit_start`), and otherwise the free `m`-step transition
`klGamma m` followed by the same functional for the data after the block (`klHit_block`); it
vanishes if there is no further block (`klHit_last`).
-/

public section

open Filter MeasureTheory Set

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula

/-- `E_x[F(τ, B_τ) 1_{τ < m}]` for the exponential walk. -/
@[expose] noncomputable def klHit (X0 : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∫ ω, rbmHitPayoff X0 F x ω ∂rbmExpSteps m

theorem integrable_klGamma {m : ℕ} (hm : 1 ≤ m) : Integrable (klGamma m) := by
  have h := (Real.GammaIntegral_convergent (s := m) (by exact_mod_cast hm)).const_mul
    (((m - 1).factorial : ℝ)⁻¹)
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr h
  refine hi.congr (Eventually.of_forall fun y => ?_)
  simp only [indicator, mem_Ioi, klGamma]
  split_ifs with hy
  · rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
      Real.rpow_natCast]
    ring
  · rfl

theorem measurable_klHit {X0 : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (hF : ∀ j, Measurable (F j)) (m : ℕ) :
    Measurable (klHit X0 F m) :=
  ((measurable_rbmHitPayoff m X0 F hF).stronglyMeasurable.integral_prod_right'
    (ν := rbmExpSteps m)).measurable

private theorem abs_klHit_le {X0 : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hb : ∀ j < m, ∀ y, |F j y| ≤ M) (hM : 0 ≤ M) (x : ℝ) : |klHit X0 F m x| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := rbmExpSteps m) (C := M)
    (f := fun ω => rbmHitPayoff X0 F x ω)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_rbmHitPayoff_le hb hM x ω)
  simpa [klHit] using h

private theorem klHit_succ {X0 : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hF : ∀ j, Measurable (F j)) (hb : ∀ j < m + 1, ∀ y, |F j y| ≤ M) (hM : 0 ≤ M) {x : ℝ}
    (hx : x < X0 1) :
    klHit X0 F (m + 1) x =
      ∫ s, klGamma 1 s * klHit (fun i => X0 (i + 1)) (fun j => F (j + 1)) m (x - s) := by
  rw [klHit, integral_rbmHitPayoff_succ X0 F hF hb hM x, ite_eq_right (not_le.mpr hx),
    integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [indicator, mem_Ioi, klGamma, klHit]
  split_ifs <;> simp

/-- `∫ p_1(s) p_{m+1}(y − s) ds = p_{m+2}(y)`. -/
private theorem integral_klGamma_one_mul (m : ℕ) (y : ℝ) :
    ∫ s, klGamma 1 s * klGamma (m + 1) (y - s) = klGamma (m + 2) y := by
  have h := integral_rbmInvDeriv_sub m y 0
  have e1 := exp_mul_rbmInvDeriv (m + 2) y 0
  rw [sub_zero, zero_sub] at e1
  rw [← e1, ← h, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have e2 := exp_mul_rbmInvDeriv (m + 1) (y - s) 0
  rw [sub_zero] at e2
  simp only [indicator, mem_Ioi]
  rw [← e2]
  unfold klGamma
  split_ifs with hs
  · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [zero_mul]

private theorem klHit_block_bdd (N : ℕ) : ∀ (m : ℕ) (X0 : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (c M x : ℝ),
    (∀ j, Measurable (F j)) → (∀ j < m + 1 + N, ∀ y, |F j y| ≤ M) → 0 ≤ M →
    (∀ r, 1 ≤ r → r ≤ m + 1 → X0 r = c) → x < c →
    klHit X0 F (m + 1 + N) x = ∫ y, klGamma (m + 1) (x - y) *
      klHit (fun i => X0 (i + (m + 1))) (fun j => F (j + (m + 1))) N y := by
  intro m
  induction m with
  | zero =>
    intro X0 F c M x hF hb hM hX hx
    rw [zero_add, Nat.add_comm 1 N] at *
    rw [klHit_succ hF hb hM (by rwa [hX 1 le_rfl le_rfl]),
      ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel]
  | succ m ih =>
    intro X0 F c M x hF hb hM hX hx
    have hidx : m + 1 + 1 + N = m + 1 + N + 1 := by omega
    rw [hidx] at hb ⊢
    rw [klHit_succ hF hb hM (by rwa [hX 1 le_rfl (by omega)])]
    set G := klHit (fun i => X0 (i + (m + 1 + 1))) (fun j => F (j + (m + 1 + 1))) N with hG
    have hGm : Measurable G := measurable_klHit (fun j => hF _) N
    have hGb (y : ℝ) : |G y| ≤ M := abs_klHit_le (fun j hj => hb _ (by omega)) hM y
    have hstep (s : ℝ) : klGamma 1 s *
        klHit (fun i => X0 (i + 1)) (fun j => F (j + 1)) (m + 1 + N) (x - s) =
        ∫ y, klGamma 1 s * klGamma (m + 1) (x - y - s) * G y := by
      by_cases hs : 0 < s
      · rw [ih (fun i => X0 (i + 1)) (fun j => F (j + 1)) c M (x - s) (fun j => hF _)
          (fun j hj => hb _ (by omega)) hM (fun r h1 h2 => hX _ (by omega) (by omega))
          (by linarith), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hG, mul_assoc, show x - s - y = x - y - s by ring, Nat.add_assoc]
      · have h0 : klGamma 1 s = 0 := ite_eq_right hs
        simp only [h0, zero_mul, integral_zero]
    simp_rw [hstep]
    have hconv : Integrable (fun p : ℝ × ℝ => klGamma 1 p.2 * klGamma (m + 1) (p.1 - p.2))
        (volume.prod volume) :=
      (integrable_klGamma le_rfl).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_klGamma (by omega))
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (x - p.1, p.2)) (volume.prod volume)
        (volume.prod volume) :=
      (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
    have hconv' := hmp.integrable_comp_of_integrable hconv
    have hint : Integrable (fun p : ℝ × ℝ => klGamma 1 p.2 * klGamma (m + 1) (x - p.1 - p.2) *
        G p.1) (volume.prod volume) :=
      hconv'.mul_bdd (c := M) (hGm.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb _)
    rw [← integral_integral_swap (f := fun y s =>
      klGamma 1 s * klGamma (m + 1) (x - y - s) * G y) hint]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [integral_mul_const, integral_klGamma_one_mul]

private theorem klHit_last_bdd (N : ℕ) : ∀ (X0 : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (c M x : ℝ),
    (∀ j, Measurable (F j)) → (∀ j < N, ∀ y, |F j y| ≤ M) → 0 ≤ M →
    (∀ r, 1 ≤ r → r ≤ N → X0 r = c) → x < c → klHit X0 F N x = 0 := by
  induction N with
  | zero =>
    intro X0 F c M x _ _ _ _ _
    simp only [klHit, rbmHitPayoff_zero, integral_zero]
  | succ N ih =>
    intro X0 F c M x hF hb hM hX hx
    rw [klHit_succ hF hb hM (by rwa [hX 1 le_rfl (by omega)])]
    rw [integral_congr_ae (g := fun _ => 0) (Eventually.of_forall fun s => ?_), integral_zero]
    simp only
    by_cases hs : 0 < s
    · rw [ih _ _ c M (x - s) (fun j => hF _) (fun j hj => hb _ (by omega)) hM
        (fun r h1 h2 => hX _ (by omega) (by omega)) (by linarith), mul_zero]
    · rw [klGamma, ite_eq_right hs, zero_mul]

/-- Only the values of the payoff above the data matter. -/
private theorem klHit_clamp {X0 : ℕ → ℝ} (F : ℕ → ℝ → ℝ) {m : ℕ} {L : ℝ}
    (hL : ∀ r, 1 ≤ r → r ≤ m → L ≤ X0 r) (x : ℝ) :
    klHit X0 F m x = klHit X0 (fun j y => F j (max y L)) m x := by
  unfold klHit
  congr 1
  funext ω
  unfold rbmHitPayoff
  split_ifs with h
  · have := (hL _ (by omega) (by omega)).trans (rbmHitTime_spec X0 x ω h)
    beta_reduce
    rw [max_eq_left this]
  · rfl

section Unbounded

variable {X0 : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {c L M x : ℝ}

/-- A hit in the first row. -/
theorem klHit_start {m : ℕ} (hx : X0 1 ≤ x) : klHit X0 F (m + 1) x = F 0 x := by
  have h (ω : Fin (m + 1) → ℝ) : rbmHitPayoff X0 F x ω = F 0 x := by
    rw [← Fin.cons_self_tail ω, rbmHitPayoff_cons, ite_eq_left hx]
  simp only [klHit, h, integral_const, probReal_univ, one_smul]

/-- Below a block of `m ≥ 1` rows the walk crosses the block freely. -/
theorem klHit_block {m N : ℕ} (hm : 1 ≤ m) (hF : ∀ j, Measurable (F j))
    (hL : ∀ r, 1 ≤ r → r ≤ m + N → L ≤ X0 r)
    (hb : ∀ j < m + N, ∀ y, L ≤ y → |F j y| ≤ M)
    (hX : ∀ r, 1 ≤ r → r ≤ m → X0 r = c) (hx : x < c) :
    klHit X0 F (m + N) x = ∫ y, klGamma m (x - y) *
      klHit (fun i => X0 (i + m)) (fun j => F (j + m)) N y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 (by omega) L le_rfl)
  rw [klHit_clamp F hL, klHit_block_bdd N m X0 (fun j y => F j (max y L)) c M x
    (fun j => (hF j).comp (measurable_id.max measurable_const))
    (fun j hj y => hb j hj _ (le_max_right _ _)) hM hX hx]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [klHit_clamp (X0 := fun i => X0 (i + (m + 1))) (fun j => F (j + (m + 1)))
    (fun r h1 h2 => hL _ (by omega) (by omega))]

/-- Below the last block the walk never hits. -/
theorem klHit_last {N : ℕ} (hF : ∀ j, Measurable (F j))
    (hb : ∀ j < N, ∀ y, c ≤ y → |F j y| ≤ M) (hM : 0 ≤ M)
    (hX : ∀ r, 1 ≤ r → r ≤ N → X0 r = c) (hx : x < c) : klHit X0 F N x = 0 := by
  rw [klHit_clamp F (L := c) fun r h1 h2 => (hX r h1 h2).ge]
  exact klHit_last_bdd N X0 _ c M x (fun j => (hF j).comp (measurable_id.max measurable_const))
    (fun j hj y => hb j hj _ (le_max_right _ _)) hM hX hx

end Unbounded

end KPZIdentification.RBM.KernelLimit

end
