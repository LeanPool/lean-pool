/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Bridge.Endpoint
public import LeanPool.YuHalfStability.YuHalf.Duality.Check4
public import LeanPool.YuHalfStability.YuHalf.Induction.Check3
public import LeanPool.YuHalfStability.QStab.Stage1.Compression
public import LeanPool.YuHalfStability.QStab.Stage2.Coordinate

/-!
# `YuHalf.Induction.Main`: Dimension Induction & Monotone Rearrangement Assembly (`9/10 ≤ ρ < 1`)

Assembles the full `[9/10, 1)` Boolean theorem (`highRho_boolean_pos :
YuHalf.Bridge.HighRhoBooleanPosContract`):
1. **Theorem 4.23 (`gm_invariant_monotone`)**: By strong induction on `k = (QStab.Sec9.activeSet
g).card`:
   * For `k ≤ 3`, apply `base_case_le_three` (`YuHalf.Induction.Check3`).
   * For `k ≥ 4`:
     - If `E g = -1` or `E g = 1`, `g` is constant and both sides vanish.
     - If `E g > 0` (`c = (1 + E g)/2 > 1/2`), pass to the monotone dual `fDual g` (`E (fDual g) =
     -E g < 0`),
       which preserves `(activeSet).card`, swaps `y_gm ↔ z_gm`, preserves `S_iso ((1 + E)/2)` by
       `S_iso_symm`,
       and preserves constants and dictators.
     - For `-1 < E g ≤ 0` (`c ∈ (0, 1/2]`): `QStab.Sec9.exists_active_coord_le_bcap` chooses an
     active
       coordinate `i ∈ activeSet g` with `0 < fc g {i} ≤ bcap (E g)`. By
       `QStab.Sec9.card_activeSet_sec_lt`,
       both sections `secPlus i g` and `secMinus i g` have `< k` active coordinates, so the
       induction
       hypothesis and `inductive_step_pos` (`YuHalf.Duality.Check4`) yield strict inequality
       `S_iso c < √(y_gm d g * z_gm d g)`!
2. **Main `[9/10, 1)` Assembly (`highRho_boolean_pos`)**:
   Given balanced Boolean `f : (Fin N → Bool) → ℝ` and `ρ ∈ [9/10, 1)` (`d = (1 - ρ)/2 ∈ (0,
   1/20]`):
   * Apply `QStab.compression_main` to obtain monotone balanced Boolean `g` with
     `E (D ∘ T_ρ g) ≤ E (D ∘ T_ρ f)` and coordinate-reflection rigidity on equality.
   * Combine `yz_avg_eq_D`, `sqrt_yz_le_avg`, `gm_invariant_monotone`, and `S_iso_half` (`S_iso
   (1/2) = 1`)
     to obtain `0 ≤ deficit ρ f`.
   * If `deficit ρ f = 0`, equality holds at every step: `g` is balanced (so non-constant), hence a
     dictator by `gm_invariant_monotone`; and by `QStab.compression_main`'s equality rigidity
     (`g x = f (reflectMask m x)`), `f` itself is a dictator (`YuHalf.Spec.IsDictator f`)!
-/

@[expose] public section

namespace YuHalf.Induction

open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality

universe u

private lemma update_comp_not {ι : Type u} [DecidableEq ι] (x : ι → Bool) (i : ι) (b : Bool) :
    (fun j => !(Function.update x i b j)) = Function.update (fun j => !x j) i (!b) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma isActive_fDual_iff {ι : Type u} [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (i : ι) :
    QStab.Sec9.IsActive (fDual g) i ↔ QStab.Sec9.IsActive g i := by
  unfold QStab.Sec9.IsActive fDual
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not x i true, update_comp_not x i false] at hx
    simp only [Bool.not_true, Bool.not_false] at hx
    exact fun h => hx (congr_arg Neg.neg h.symm)
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not (fun j => !x j) i true, update_comp_not (fun j => !x j) i false]
    have hnx : (fun j => !(!x j)) = x := by funext j; simp
    rw [hnx]
    simp only [Bool.not_true, Bool.not_false]
    intro h; apply hx; linarith

private lemma activeSet_fDual {ι : Type u} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    QStab.Sec9.activeSet (fDual g) = QStab.Sec9.activeSet g := by
  classical
  ext i
  simp only [QStab.Sec9.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isActive_fDual_iff g i

private lemma strict_of_ge_four_le_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hmono : Monotone g)
    (h4 : 4 ≤ (QStab.Sec9.activeSet g).card) (hEg_le : QStab.E g ≤ 0)
    (hih : ∀ h : (ι → Bool) → ℝ, (QStab.Sec9.activeSet h).card < (QStab.Sec9.activeSet g).card →
      QStab.IsBoolean h → Monotone h →
      SIso ((1 + QStab.E h) / 2) ≤ Real.sqrt (yGm d h * zGm d h)) :
    SIso ((1 + QStab.E g) / 2) < Real.sqrt (yGm d g * zGm d g) := by
  obtain ⟨coord, hcoord, hxPos, hxCap, _, _⟩ :=
    QStab.Sec9.exists_active_coord_le_bcap hg hmono h4
  have hlt1 : |QStab.E g| < 1 := by
    have hcap := hxCap.trans (QStab.Sec9.bcap_le_one_sub_abs (QStab.E g))
    linarith
  have hcPos : -1 < QStab.E g := (abs_lt.mp hlt1).1
  obtain ⟨hcardM, hcardP⟩ := QStab.Sec9.card_activeSet_sec_lt hcoord
  have hSubM := hih (QStab.Sec9.secMinus coord g) hcardM
    (QStab.Sec9.isBoolean_secMinus coord hg) (QStab.Sec9.monotone_secMinus coord hmono)
  have hSubP := hih (QStab.Sec9.secPlus coord g) hcardP
    (QStab.Sec9.isBoolean_secPlus coord hg) (QStab.Sec9.monotone_secPlus coord hmono)
  exact inductive_step_pos g hg hmono hcPos hEg_le coord hxPos hxCap
    hd0 hd1 hSubM hSubP

/-- **Theorem 4.23 (`gm_invariant_monotone`):** Inductive geometric-mean inequality with strictness
for all monotone Boolean functions on any finite hypercube `ι → Bool` and all `d ∈ (0, 1/20]`. -/
theorem gm_invariant_monotone {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hmono : Monotone g) :
    SIso ((1 + QStab.E g) / 2) ≤ Real.sqrt (yGm d g * zGm d g) ∧
    (Real.sqrt (yGm d g * zGm d g) = SIso ((1 + QStab.E g) / 2) →
      QStab.Sec9.IsConst g ∨ QStab.IsDictator g) := by
  suffices H : ∀ n : ℕ, ∀ g : (ι → Bool) → ℝ, (QStab.Sec9.activeSet g).card = n →
      QStab.IsBoolean g → Monotone g →
      SIso ((1 + QStab.E g) / 2) ≤ Real.sqrt (yGm d g * zGm d g) ∧
      (Real.sqrt (yGm d g * zGm d g) = SIso ((1 + QStab.E g) / 2) →
        QStab.Sec9.IsConst g ∨ QStab.IsDictator g) from
    H (QStab.Sec9.activeSet g).card g rfl hg hmono
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hcard hgB hgM
    by_cases h3 : n ≤ 3
    · rw [← hcard] at h3
      exact base_case_le_three hd0 hd1 hgB hgM h3
    · have h4 : 4 ≤ (QStab.Sec9.activeSet g).card := by omega
      have hlt : SIso ((1 + QStab.E g) / 2) < Real.sqrt (yGm d g * zGm d g) := by
        rcases le_or_gt (QStab.E g) 0 with hle0 | hgt0
        · exact strict_of_ge_four_le_zero hd0 hd1 hgB hgM h4 hle0
            (fun h hh hB hM => (ih (QStab.Sec9.activeSet h).card (hcard ▸ hh) h rfl hB hM).1)
        · have hcardD : (QStab.Sec9.activeSet (fDual g)).card = (QStab.Sec9.activeSet g).card := by
            rw [activeSet_fDual]
          have h4D : 4 ≤ (QStab.Sec9.activeSet (fDual g)).card := by omega
          have hED_le : QStab.E (fDual g) ≤ 0 := by
            rw [E_fDual]; linarith
          have hltD := strict_of_ge_four_le_zero hd0 hd1
            (isBoolean_fDual hgB) (monotone_fDual hgM) h4D hED_le fun h hh hB hM =>
              (ih (QStab.Sec9.activeSet h).card (by omega) h rfl hB hM).1
          have hSL : SIso ((1 + QStab.E (fDual g)) / 2) = SIso ((1 + QStab.E g) / 2) := by
            rw [E_fDual, show (1 + -QStab.E g) / 2 = 1 - (1 + QStab.E g) / 2 by ring, S_iso_symm]
          rw [hSL, y_gm_fDual, z_gm_fDual, mul_comm] at hltD
          exact hltD
      exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩

private lemma isDictator_of_reflectMask {ι : Type u}
    {f g : (ι → Bool) → ℝ} {m : ι → Bool}
    (hm : ∀ x, g x = f (QStab.reflectMask m x))
    (hd : QStab.IsDictator g) : QStab.IsDictator f := by
  have hfx : ∀ x, f x = g (QStab.reflectMask m x) := fun x => by
    have := hm (QStab.reflectMask m x)
    rw [QStab.reflectMask_reflectMask] at this
    exact this.symm
  have hsgn_xor : ∀ a b : Bool, QStab.sgn (xor a b) = if b then -QStab.sgn a else QStab.sgn a := by
    intro a b; cases a <;> cases b <;> simp [QStab.sgn]
  rcases hd with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp

/-- **Core `[9/10, 1)` Boolean Theorem (`highRho_boolean_pos`):** Discharges
`YuHalf.Bridge.HighRhoBooleanPosContract`. -/
theorem highRho_boolean_pos : YuHalf.Bridge.HighRhoBooleanPosContract := by
  intro N f ρ hbal hfB h90 hlt1
  have hfBQ : QStab.IsBoolean f := hfB
  have hEf : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hbal
  have hρ0 : 0 < ρ := by linarith
  set d : ℝ := (1 - ρ) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 20 := by dsimp [d]; linarith
  have hρ_eq : 1 - 2 * d = ρ := by dsimp [d]; ring
  have hs_pos : 0 < sReal d := s_real_pos hd0 (by linarith)
  have hdef_eq : YuHalf.Spec.deficit ρ f =
      QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) - QStab.Spec.D ρ := by
    rw [YuHalf.Bridge.deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq, abs_of_pos hρ0]
    simp_rw [QStab.spec_noiseOp_eq]
  obtain ⟨g, hgB, hgM, hgE_f, hgle, hgeq⟩ := QStab.compression_main hfBQ hρ0.le hlt1.le
  have hgE : QStab.E g = 0 := hgE_f.trans hEf
  obtain ⟨hgm_le, hgm_eq⟩ := gm_invariant_monotone hd0 hd1 hgB hgM
  have hS_g : SIso ((1 + QStab.E g) / 2) = 1 := by
    rw [hgE, show (1 + (0 : ℝ)) / 2 = 1 / 2 by ring, S_iso_half]
  have hsqrt_ge : 1 ≤ Real.sqrt (yGm d g * zGm d g) := by
    rwa [hS_g] at hgm_le
  have havg_ge : Real.sqrt (yGm d g * zGm d g) ≤ (yGm d g + zGm d g) / 2 :=
    sqrt_yz_le_avg (y_gm_nonneg hd0 hd1 hgB) (z_gm_nonneg hd0 hd1 hgB)
  have hyzD := yz_avg_eq_D hd0 hd1 hgB
  rw [hρ_eq] at hyzD
  have hg_nonneg : 0 ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) - QStab.Spec.D ρ := by
    rw [hyzD]
    exact mul_nonneg (by positivity) (by linarith)
  rw [hdef_eq]
  refine ⟨by linarith, fun hdef0 => ?_⟩
  have heq_comp : QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) =
      QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) := by linarith
  have heq_yz : (sReal d / 2) * ((yGm d g + zGm d g) / 2 - 1) = 0 := by linarith
  have hs2_ne : sReal d / 2 ≠ 0 := by positivity
  have havg_eq : (yGm d g + zGm d g) / 2 = 1 := by
    rcases mul_eq_zero.mp heq_yz with h | h
    · exact absurd h hs2_ne
    · linarith
  have hsqrt_eq : Real.sqrt (yGm d g * zGm d g) = SIso ((1 + QStab.E g) / 2) := by
    rw [hS_g]; linarith
  have hnot_const : ¬ QStab.Sec9.IsConst g := by
    intro hc
    let x0 : Fin N → Bool := fun _ => false
    have hgc : g = fun _ => g x0 := funext fun x => hc x x0
    have hEg_val : QStab.E g = g x0 := by rw [hgc, QStab.E_const]
    rcases hgB x0 with h1 | h1 <;> linarith
  have hg_dict : QStab.IsDictator g := (hgm_eq hsqrt_eq).resolve_left hnot_const
  obtain ⟨m, hm⟩ := hgeq hρ0 hlt1 heq_comp
  have hf_dict : QStab.IsDictator f := isDictator_of_reflectMask hm hg_dict
  exact (YuHalf.Bridge.isDictator_iff_qstab f).mpr ((QStab.spec_isDictator_iff f).mpr hf_dict)

end YuHalf.Induction
