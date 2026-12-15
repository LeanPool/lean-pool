/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Increment
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strength-rule schedule and its tracking bound (v:target, pl:4524–4528). -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice

variable {T : TubeSetup}

/-- Strength rule list for the tube at target `σ` and the indicated prefix length. -/
@[expose] noncomputable def tubesRuleList (T : TubeSetup) (σ : ℝ) : ℕ → List (Fin 2) :=
  strengthRule T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K T.f T.w T.R T.W σ T.ω T.fresh

/-- Strength assigned to site `j` by the rule on the prefix through that site. -/
noncomputable def tubesRuleSchedule (T : TubeSetup) (σ : ℝ) (j : ℕ) : Fin 2 :=
  (T.tubesRuleList σ (j + 1)).getD j 0

private theorem tubes_rule_length (T : TubeSetup) (σ : ℝ) (j : ℕ) :
    (T.tubesRuleList σ j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [tubesRuleList, strengthRule, List.length_append, List.length_singleton]
    exact congrArg (· + 1) ih

private theorem tubes_rule_getD (T : TubeSetup) (σ : ℝ) {j n : ℕ} (hj : j < n) :
    (T.tubesRuleList σ n).getD j 0 = T.tubesRuleSchedule σ j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · rfl
    · let str := T.tubesRuleList σ n
      change (str ++ [_]).getD j 0 = _
      rw [List.getD_append _ _ _ _ (by rw [show str.length = n from tubes_rule_length T σ n]; exact
        hlt)]
      exact ih hlt

theorem tubes_rule_choices (T : TubeSetup) (σ : ℝ) (j : ℕ) :
    T.tubesChoices (T.tubesRuleSchedule σ) j =
      curveChoice T.α T.K T.f T.w T.W (T.tubesRuleList σ j) := by
  let str := T.tubesRuleList σ j
  have hlen : str.length = j := tubes_rule_length T σ j
  ext c
  simp only [tubesChoices, Finset.mem_image, Finset.mem_range, curveChoice, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    let i' : Fin str.length := ⟨i, hlen.symm ▸ hi⟩
    refine ⟨i', List.mem_finRange _, ?_⟩
    have hh := tubes_rule_getD T σ hi
    rw [← hh]
    exact congrArg (fun z => (i, T.grid i, z)) (List.getD_eq_get str 0 i').symm
  · rintro ⟨i, _, rfl⟩
    have hi' : (i : ℕ) < str.length := i.isLt
    have hi : (i : ℕ) < j := hi'.trans_le hlen.le
    refine ⟨i, hi, ?_⟩
    have hh := tubes_rule_getD T σ hi
    rw [← hh]
    exact congrArg (fun z => ((i : ℕ), T.grid i, z)) (List.getD_eq_get str 0 i)

theorem tubes_rule_decision (T : TubeSetup) (σ : ℝ) (j : ℕ) :
    T.tubesRuleSchedule σ j =
      (if T.value (T.tubesRuleSchedule σ) j ≤ ((σ * j / T.K : ℝ) : EReal) then 0 else 1) := by
  let str := T.tubesRuleList σ j
  have hlen : str.length = j := tubes_rule_length T σ j
  let test := tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K j T.f
    (gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R T.ω T.fresh
      (curveChoice T.α T.K T.f T.w T.W str)) ≤ ((σ * j / T.K : ℝ) : EReal)
  change (str ++ [if test then 0 else 1]).getD j 0 = _
  rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
  change (if test then 0 else 1) = _
  unfold test value field
  rw [tubes_rule_choices]

theorem tubes_rule_target (h : T.Fits) (hL : 2 ≤ T.L)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK) (hQs : 0 ≤ T.Qs)
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    (hUnit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs)
    (hH : 10 * T.PK ≤ T.H₁) (hB₁ : T.H₁ ≤ T.B₁) (hB₂ : 20 * T.B₁ ≤ T.B₂)
    (σ : ℝ) (hσlo : 3 * T.B₁ * T.Qs ≤ -σ / T.K) (hσhi : -σ / T.K ≤ 5 * T.B₁ * T.Qs)
    (j : ℕ) (hj : j ≤ T.K) :
    ∃ u : ℝ, T.value (T.tubesRuleSchedule σ) j = (u : EReal) ∧
      |u - σ * j / T.K| ≤ 3 * T.B₂ * T.Qs := by
  let s := T.tubesRuleSchedule σ
  let u := fun j => (T.value s j).toReal
  have hB (i : Fin 2) : 0 ≤ T.charge i := by
    unfold charge
    split <;> linarith only [hPK, hH, hB₁, hB₂]
  have hben (i : Fin 2) : 3 * T.PK ≤ T.benefit i := by
    unfold benefit
    split <;> linarith only [hPK, hH, hB₁]
  obtain ⟨hfin, hstep⟩ := tubes_increments h hL hs h₁ hPK hQs hQm hUnit hB hben s
  refine ⟨u j, hfin j hj, ?_⟩
  let e := fun j => u j - σ * j / T.K
  have hZ := mul_nonneg hPK hQs
  have hX := mul_le_mul_of_nonneg_right (show 10 * T.PK ≤ T.B₁ by linarith only [hH, hB₁]) hQs
  have hY := mul_le_mul_of_nonneg_right hB₂ hQs
  have hH' := mul_le_mul_of_nonneg_right hH hQs
  change |e j| ≤ _
  induction j with
  | zero =>
    have hu : u 0 = 0 := by
      change (T.value s 0).toReal = 0
      rw [T.tubes_value_zero h s, ← EReal.coe_zero, EReal.toReal_coe]
    simp only [e, hu, Nat.cast_zero, mul_zero, zero_div, sub_self, abs_zero]
    nlinarith only [hZ, hX, hY]
  | succ j ih =>
    have hj' : j < T.K := hj
    have hprev := abs_le.mp (ih hj'.le)
    have hdec : s j = (if e j ≤ 0 then 0 else 1) := by
      have hd := tubes_rule_decision T σ j
      change s j = (if T.value s j ≤ ((σ * j / T.K : ℝ) : EReal) then 0 else 1) at hd
      rw [hfin j hj'.le] at hd
      have hh : ((u j : ℝ) : EReal) ≤ ((σ * j / T.K : ℝ) : EReal) ↔ e j ≤ 0 :=
        EReal.coe_le_coe_iff.trans sub_nonpos.symm
      exact hd.trans (if_congr hh rfl rfl)
    have he : e (j + 1) = e j + (u (j + 1) - u j) + (-σ / T.K) := by
      dsimp only [e]
      push_cast
      ring
    obtain ⟨hl, hh⟩ := hstep j hj'
    rw [hdec] at hl hh
    by_cases hsgn : e j ≤ 0
    · rw [ite_eq_left hsgn] at hl hh
      change -(T.B₁ + 5 * T.PK) * T.Qs ≤ u (j + 1) - u j at hl
      change u (j + 1) - u j ≤ -(T.H₁ - 2 * T.PK) * T.Qs at hh
      rw [abs_le, he]
      constructor <;> nlinarith only [hl, hh, hprev.1, hprev.2, hsgn, hX, hY, hZ, hH', hσlo, hσhi]
    · rw [ite_eq_right hsgn] at hl hh
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [charge, benefit, ite_eq_right h10] at hl hh
      change -(T.B₂ + 5 * T.PK) * T.Qs ≤ u (j + 1) - u j at hl
      change u (j + 1) - u j ≤ -(20 * T.B₁ - 2 * T.PK) * T.Qs at hh
      rw [abs_le, he]
      have hpos : 0 < e j := lt_of_not_ge hsgn
      constructor <;> nlinarith only [hl, hh, hprev.1, hprev.2, hpos, hX, hY, hZ, hσlo, hσhi]

end FPPCurvature.TubeSetup
