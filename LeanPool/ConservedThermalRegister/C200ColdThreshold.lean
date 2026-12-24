/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdAtRate

/-! # Every rate below the original K-report threshold, with explicit computable rational rate
constants -/

@[expose] public section

namespace C200.Coding
open C200.Physical C200.Entropy.Pulse U3 Resource Resource.Binary InnerScan
open Real Filter Finset
open scoped ENNReal Topology
noncomputable section

/-- All constants are fixed independently of original length; the two rates
are rational so the schedule floors are computable arithmetic, not a real oracle. -/
def ColdAttain {R k : ℕ} (names : Fin R → ℕ → Box) (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (target : ℝ) : Prop :=
  ∃ ri ro : ℚ,
    0 < ri ∧
      0 < ro ∧
        ri < 1 ∧
          ro < 1 ∧
            ∃ M prec num den : ℕ,
              0 < M ∧
                0 < prec ∧
                  0 < den ∧
                    ∃ c : ℝ,
                      0 < c ∧
                        ∀ᶠ d : ℕ in atTop,
                          ColdAt names u T blank read target ri ro c M prec num den d

/-- For actual Gaussian parameter names, every strictly sub-threshold rate on
a fixed raw read pattern uses the named cold constructor at every large depth.
The rational design choices need be made only once, not with a real-valued
entropy comparison or search over codes during construction. -/
theorem cold_native_threshold {R k : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (name : Fin R → ℕ → Box) (valid : ∀ j p, (name j p).Valid (u j) (T j) ((1 / 2 : ℚ) ^ p))
    (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    ∃ hj hd : ℝ,
      Tendsto (fun d => shannon (directLaw R (k + 1) d u T (shared blank read)) / d) atTop
          (𝓝 hj) ∧
        Tendsto (fun d => shannon (directLaw R k d u T (sideProfile read)) / d) atTop (𝓝 hd) ∧
          hd ≤ hj ∧
            ∀ rate : ℝ,
              0 < rate →
                rate < 1 - (hj - hd) / Real.log 2 → ColdAttain name u T blank read rate :=
  by
  obtain ⟨hj, hd, jt, dt, typ⟩ := actual_typical_parameters u T hT blank read
  have dom : hd ≤ hj :=
    le_of_tendsto_of_tendsto' dt jt
      (fun d =>
        div_le_div_of_nonneg_right (side_entropy_le u T hT blank read d) (Nat.cast_nonneg d))
  refine ⟨hj, hd, jt, dt, dom, ?_⟩
  intro rate rp upper
  obtain ⟨ri, hri, hri'⟩ := exists_rat_btwn upper
  have rich : 0 < (ri : ℝ) := rp.trans hri
  obtain ⟨ro, hro, hro'⟩ := exists_rat_btwn ((div_lt_one rich).mpr hri)
  have ropos : 0 < (ro : ℝ) := (div_pos rp rich).trans hro
  have mult : rate < (ri : ℝ) * ro := by rw [mul_comm]; exact (div_lt_iff₀ rich).mp hro
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have slack : hj - hd < (1 - (ri : ℝ)) * Real.log 2 :=
    (div_lt_iff₀ lp).mp (by linarith only [hri'])
  obtain ⟨num, den, dp, bl, bh⟩ := exists_integer_threshold (sub_nonneg.mpr dom) slack
  let B : ℝ := (num : ℝ) / den * Real.log 2
  obtain ⟨P⟩ := typ B bl
  let τ : ℝ := (Real.log 2 - (ri : ℝ) * Real.log 2 - B) / 4
  have tp : 0 < τ := by dsimp [τ, B]; nlinarith only [bh]
  have gap : (ri : ℝ) * Real.log 2 + B + 2 * τ ≤ Real.log 2 := by
    dsimp [τ, B]
    nlinarith only [bh]
  obtain ⟨M, prec, mp, pp, c, cp, go⟩ :=
    cold_at_rate hT name valid num den dp P rich ropos hro' mult tp gap
  have rii : (ri : ℝ) < 1 :=
    hri'.trans_le (by have := div_nonneg (sub_nonneg.mpr dom) lp.le; linarith)
  exact
    ⟨ri, ro, by exact_mod_cast rich, by exact_mod_cast ropos, by exact_mod_cast rii, by
      exact_mod_cast hro', M, prec, num, den, mp, pp, dp, c, cp, go⟩

end
end C200.Coding
