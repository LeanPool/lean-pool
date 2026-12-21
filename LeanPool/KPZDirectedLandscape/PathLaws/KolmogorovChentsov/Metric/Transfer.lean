/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Modification
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# KC-21a: transfer from a dense set, Hölder constants, and a cofinal order sequence

Interface of helper item KC-21a. Deterministic.
-/

@[expose] public section

namespace PathLaws

open scoped ENNReal

/-- Continuity transfers the supremum of the increment ratio from a dense set
to the whole space (Krätschmer–Urusov, Theorem 1.1, extension step). -/
theorem iSup_dist_rpow_div_le_of_dense {Θ S : Type*} [MetricSpace Θ] [MetricSpace S]
    {D : Set Θ} (hD : Dense D) {y : Θ → S} (hy : Continuous y) {ν p : ℝ} (hν : 0 < ν) :
    (⨆ (u : Θ) (v : Θ) (_ : u ≠ v), ENNReal.ofReal (dist (y u) (y v) ^ ν / dist u v ^ p)) ≤
      ⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
        ENNReal.ofReal (dist (y u) (y v) ^ ν / dist (u : Θ) v ^ p) := by
  classical
  refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
  let U : Set (Θ × Θ) := {z | z.1 ≠ z.2}
  let F : Θ × Θ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (dist (y z.1) (y z.2) ^ ν / dist z.1 z.2 ^ p)
  have hnum : Continuous (fun z : Θ × Θ => dist (y z.1) (y z.2) ^ ν) :=
    ((hy.comp continuous_fst).dist (hy.comp continuous_snd)).rpow_const
      (fun _ => Or.inr hν.le)
  have hden : ContinuousOn (fun z : Θ × Θ => dist z.1 z.2 ^ p) U :=
    (continuous_fst.dist continuous_snd).continuousOn.rpow_const
      (fun z hz => Or.inl (dist_ne_zero.mpr hz))
  have hF : ContinuousOn F U := ENNReal.continuous_ofReal.comp_continuousOn
    (hnum.continuousOn.div hden (fun z hz =>
      (Real.rpow_pos_of_pos (dist_pos.mpr hz) p).ne'))
  apply le_of_continuousOn_of_dense
    (isOpen_ne_fun continuous_fst continuous_snd) (hD.prod hD) hF
    (x := (u, v)) (hx := huv)
  rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
  exact le_iSup_of_le ⟨a, ha⟩ (le_iSup_of_le ⟨b, hb⟩
    (le_iSup_of_le (fun he => hab (congrArg Subtype.val he)) le_rfl))

/-- A finite increment-ratio supremum gives a Hölder bound at every smaller
positive exponent (Krätschmer–Urusov, Theorem 1.1, extension step). -/
theorem exists_holder_of_iSup_ne_top {Θ S : Type*} [MetricSpace Θ] [MetricSpace S]
    {y : Θ → S} {ν θ θ' Δ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hθθ' : θ ≤ θ')
    (hΔ : ∀ u v : Θ, dist u v ≤ Δ)
    (h : (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
        ENNReal.ofReal (dist (y u) (y v) ^ ν / dist u v ^ (θ' * ν))) ≠ ⊤) :
    ∃ K : ℝ, ∀ u v : Θ, dist (y u) (y v) ≤ K * dist u v ^ θ := by
  let Z := (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
    ENNReal.ofReal (dist (y u) (y v) ^ ν / dist u v ^ (θ' * ν)))
  let A := Z.toReal ^ (1 / ν)
  let B := (max Δ 1) ^ (θ' - θ)
  refine ⟨A * B, fun u v => ?_⟩
  by_cases huv : u = v
  · subst v
    simp only [dist_self, Real.zero_rpow hθ.ne', mul_zero, le_refl]
  have hd : 0 < dist u v := dist_pos.mpr huv
  have hZ : dist (y u) (y v) ^ ν / dist u v ^ (θ' * ν) ≤ Z.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).mp
      (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl)))
  have hpow : dist (y u) (y v) ^ ν ≤ (A * dist u v ^ θ') ^ ν := by
    have hA : A ^ ν = Z.toReal := by
      dsimp [A]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hν.ne', Real.rpow_one]
    rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg hd.le _), hA, ← Real.rpow_mul hd.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hZ
  have hroot : dist (y u) (y v) ≤ A * dist u v ^ θ' :=
    (Real.rpow_le_rpow_iff dist_nonneg
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hd.le _)) hν).mp hpow
  have hb : dist u v ^ (θ' - θ) ≤ B :=
    Real.rpow_le_rpow hd.le ((hΔ u v).trans (le_max_left _ _)) (sub_nonneg.mpr hθθ')
  have hexp : dist u v ^ θ' = dist u v ^ (θ' - θ) * dist u v ^ θ := by
    rw [← Real.rpow_add hd]; congr 1; ring
  rw [hexp] at hroot
  exact hroot.trans (by
    calc
      A * (dist u v ^ (θ' - θ) * dist u v ^ θ) ≤ A * (B * dist u v ^ θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd.le _))
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = A * B * dist u v ^ θ := (mul_assoc _ _ _).symm)

/-- A positive interval admits a countable cofinal sequence of exponents
(Krätschmer–Urusov, Theorem 1.1, simultaneous-exponent step). -/
theorem exists_seq_Ioo_cofinal {c : ℝ} (hc : 0 < c) :
    ∃ θ : ℕ → ℝ, (∀ j, θ j ∈ Set.Ioo 0 c) ∧ ∀ t ∈ Set.Ioo 0 c, ∃ j, t ≤ θ j := by
  refine ⟨fun j => c - c / ((j : ℝ) + 2), ?_, ?_⟩
  · intro j
    have hj : 1 < (j : ℝ) + 2 := by have hn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    have hdiv : c / ((j : ℝ) + 2) < c := (div_lt_self hc hj)
    exact ⟨sub_pos.mpr hdiv, sub_lt_self _ (div_pos hc (by positivity))⟩
  · intro t ht
    obtain ⟨j, hj⟩ := exists_nat_gt (c / (c - t))
    refine ⟨j, ?_⟩
    have hct : 0 < c - t := sub_pos.mpr ht.2
    have hmul : c < (j : ℝ) * (c - t) := (div_lt_iff₀ hct).mp hj
    have hdiv : c / ((j : ℝ) + 2) ≤ c - t :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith

end PathLaws

end
