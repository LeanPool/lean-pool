/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import LeanPool.FigureEight.Soundness.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Regularized

(section `Core` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Filter Topology

namespace Figure8

/-- pairwise separation by `ρ` -/
def Sep (ρ : ℝ) (q : Fin 3 → ℂ) : Prop := ∀ i j, i ≠ j → ρ ≤ ‖q j - q i‖

lemma accel_eq_sum (q : Fin 3 → ℂ) (i : Fin 3) :
    accel q i = ∑ j, (q j - q i) / ((‖q j - q i‖ ^ 3 : ℝ) : ℂ) := by
  unfold accel
  rw [Finset.sum_erase]
  simp

lemma accel_lip {ρ : ℝ} (hρ : 0 < ρ) {q q' : Fin 3 → ℂ} (hq : Sep ρ q) (hq' : Sep ρ q') :
    ‖accel q - accel q'‖ ≤ 8 / ρ ^ 3 * ‖q - q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply]
  unfold accel
  rw [← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ Finset.univ.erase i,
      ‖(q j - q i) / ((‖q j - q i‖ ^ 3 : ℝ) : ℂ) - (q' j - q' i) / ((‖q' j - q' i‖ ^ 3 : ℝ) : ℂ)‖
        ≤ 4 / ρ ^ 3 * ‖q - q'‖ := by
    intro j hj
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    refine (Fig8.force_lip hρ (hq i j hij.symm) (hq' i j hij.symm)).trans ?_
    have h1 : ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 * ‖q - q'‖ := by
      have e : (q j - q i) - (q' j - q' i) = (q - q') j - (q - q') i := by simp; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_pi_norm (q - q') j
      have := norm_le_pi_norm (q - q') i
      linarith
    calc 2 / ρ ^ 3 * ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 / ρ ^ 3 * (2 * ‖q - q'‖) := by gcongr
      _ = 4 / ρ ^ 3 * ‖q - q'‖ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  apply le_of_eq; ring

/-- Positions and velocities of three bodies. -/
abbrev PS := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- The first-order Newton field on positions and velocities. -/
noncomputable def F (p : PS) : PS := (p.2, accel p.1)

lemma F_lip {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzOnWith (Real.toNNReal (max 1 (8 / ρ ^ 3))) F {p | Sep ρ p.1} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp p' hp'
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)]
  simp only [F]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := accel_lip hρ hp hp'
  have hK : 0 ≤ max 1 (8 / ρ ^ 3) := le_max_of_le_left zero_le_one
  apply max_le
  · calc ‖p.2 - p'.2‖ ≤ max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ := le_max_right _ _
      _ ≤ max 1 (8 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _)
  · calc ‖accel p.1 - accel p'.1‖ ≤ 8 / ρ ^ 3 * ‖p.1 - p'.1‖ := h1
      _ ≤ max 1 (8 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK

/-- `y` solves Newton's equations (collision-free, `C²`) at time `t` -/
def IsSolAt (y : ℝ → Fin 3 → ℂ) (t : ℝ) : Prop :=
  (∀ i j, i ≠ j → y t i ≠ y t j) ∧ (∀ i, ContDiffAt ℝ 2 (fun s => y s i) t) ∧
    (∀ i, deriv (deriv fun s => y s i) t = accel (y t) i)

/-- The position and velocity of a trajectory at time `t`. -/
noncomputable def lift (y : ℝ → Fin 3 → ℂ) (t : ℝ) : PS :=
  (y t, fun i => deriv (fun s => y s i) t)

lemma hasDerivAt_lift {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    HasDerivAt (lift y) (F (lift y t)) t := by
  have h1 : HasDerivAt (fun s => y s) (fun i => deriv (fun s => y s i) t) t := by
    rw [hasDerivAt_pi]
    intro i
    exact ((h.2.1 i).differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (fun s i => deriv (fun s => y s i) s) (accel (y t)) t := by
    rw [hasDerivAt_pi]
    intro i
    have hd : DifferentiableAt ℝ (deriv fun s => y s i) t :=
      ((h.2.1 i).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [← h.2.2 i]
    exact hd.hasDerivAt
  exact h1.prodMk h2

lemma continuousAt_of_sol {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    ContinuousAt y t := (hasDerivAt_lift h).continuousAt.fst

/-- minimum pairwise distance (for `Fin 3`) -/
noncomputable def mind (q : Fin 3 → ℂ) : ℝ :=
  min (min ‖q 1 - q 0‖ ‖q 2 - q 0‖) ‖q 2 - q 1‖

lemma sep_mind (q : Fin 3 → ℂ) : Sep (mind q) q := by
  intro i j hij
  unfold mind
  have h10 := norm_sub_rev (q 1) (q 0)
  have h20 := norm_sub_rev (q 2) (q 0)
  have h21 := norm_sub_rev (q 2) (q 1)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [h10, h20, h21]

lemma mind_pos {q : Fin 3 → ℂ} (h : ∀ i j, i ≠ j → q i ≠ q j) : 0 < mind q := by
  unfold mind
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr (h 1 0 (by decide)))
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr (h 2 0 (by decide)))
  have c := norm_pos_iff.mpr (sub_ne_zero.mpr (h 2 1 (by decide)))
  exact lt_min (lt_min a b) c

lemma continuous_mind : Continuous mind := by
  unfold mind; fun_prop

lemma sep_mono {ρ ρ' : ℝ} {q : Fin 3 → ℂ} (h : Sep ρ q) (hρ : ρ' ≤ ρ) : Sep ρ' q :=
  fun i j hij => hρ.trans (h i j hij)

/-- on a compact interval of solution times the separation is uniform -/
lemma exists_sep {y : ℝ → Fin 3 → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, IsSolAt y t) : ∃ ρ > 0, ∀ t ∈ Icc a b, Sep ρ (y t) := by
  have hc : ContinuousOn (fun t => mind (y t)) (Icc a b) := fun t ht =>
    (continuous_mind.continuousAt.comp (continuousAt_of_sol (hy t ht))).continuousWithinAt
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  refine ⟨mind (y t0), mind_pos (hy t0 ht0).1, fun t ht => sep_mono (sep_mind _) (hmin ht)⟩

theorem sol_unique {y z : ℝ → Fin 3 → ℂ} {a b t₀ : ℝ}
    (hy : ∀ t ∈ Ioo a b, IsSolAt y t) (hz : ∀ t ∈ Ioo a b, IsSolAt z t)
    (ht₀ : t₀ ∈ Ioo a b) (h0 : lift y t₀ = lift z t₀) :
    ∀ t ∈ Ioo a b, lift y t = lift z t := by
  intro t ht
  -- an interval [a', b'] ⊂ (a,b) with t₀, t in its interior
  set a' := (a + min t₀ t) / 2
  set b' := (b + max t₀ t) / 2
  have hmin : a < min t₀ t := lt_min ht₀.1 ht.1
  have hmax : max t₀ t < b := max_lt ht₀.2 ht.2
  have ha' : a < a' := by simp only [a']; linarith
  have hb' : b' < b := by simp only [b']; linarith
  have ha'' : a' < min t₀ t := by simp only [a']; linarith
  have hb'' : max t₀ t < b' := by simp only [b']; linarith
  have hsub : Icc a' b' ⊆ Ioo a b := Icc_subset_Ioo ha' hb'
  have hab' : a' ≤ b' := by linarith [min_le_max (a := t₀) (b := t)]
  obtain ⟨ρ1, hρ1, hs1⟩ := exists_sep hab' (fun s hs => hy s (hsub hs))
  obtain ⟨ρ2, hρ2, hs2⟩ := exists_sep hab' (fun s hs => hz s (hsub hs))
  set ρ := min ρ1 ρ2
  have hρ : 0 < ρ := lt_min hρ1 hρ2
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => {p | Sep ρ p.1})
    (K := Real.toNNReal (max 1 (8 / ρ ^ 3))) (a := a') (b := b') (t₀ := t₀) (f := lift y)
    (g := lift z) (fun _ _ => F_lip hρ)
    ⟨lt_of_lt_of_le ha'' (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb''⟩
    (fun s hs => (hasDerivAt_lift (hy s (hsub hs))).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_lift (hy s (hsub (Ioo_subset_Icc_self hs))))
    (fun s hs => sep_mono (hs1 s (Ioo_subset_Icc_self hs)) (min_le_left _ _))
    (fun s hs => (hasDerivAt_lift (hz s (hsub hs))).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_lift (hz s (hsub (Ioo_subset_Icc_self hs))))
    (fun s hs => sep_mono (hs2 s (Ioo_subset_Icc_self hs)) (min_le_right _ _)) h0
  exact key ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩

end Figure8
