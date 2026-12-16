/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Induction
public import LeanPool.YuHalfStability.QStab.Stage2.PairReduction
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Assembly
public import LeanPool.YuHalfStability.QStab.Cert.Closure
public import LeanPool.YuHalfStability.QStab.Cert.Base
public import LeanPool.YuHalfStability.QStab.Cert.Linkage
public import LeanPool.YuHalfStability.QStab.Stage1.Assembly

/-!
# Proof of Theorem 9.1 ((M) Section 9.6, (C) Proposition `induction`)

Assembles the cell conditions (S1)-(S6) (`cellConds_cell`) from the four certificate modules and
proves
(M) Theorem 9.1 (l. 2169-2175, 2538-2561) with the cells of (C) Proposition `induction` (l. 444-450,
486-488):
for every balanced Boolean function `f : (ι → Bool) → ℝ` and every `ρ` with `13/25 ≤ |ρ| ≤ R_old`,
`D(|ρ|) ≤ E D(T_ρ f)`, with equality if and only if `f` is a dictator.

Also provides the specialization at `ρ₀ = 27/50` (`boolean_at_27_50_ineq`, `boolean_at_27_50_eq`)
used as the
starting point (10.1) of the Section 10 continuation argument ((M) l. 3224-3228).

This file contains no `sorry`.

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2169-2183, 2538-2561, 3224-3228.
* `refs/check/corrections_and_improvements.tex` lines 444-450, 486-488.
-/

@[expose] public section

namespace QStab.Sec9

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## Assembly of (S1)-(S6) for all ten cells ((M) Lemma 9.5, (C) Prop. `induction`) -/

/-- (M) Lemma 9.5 (l. 2384-2421) and (C) Proposition `induction` (l. 447-450): all scalar conditions
(S1)-(S6)
hold for each of the ten cells `cell k`. -/
theorem cellConds_cell (k : Fin 10) : CellConds.{u} (cell k) where
  sane := cellSane_cell k
  s1 := pairInequality_of_pairBoxCert (cellSane_cell k) (pairBoxCert_cell k)
  s2 := profilePos_cell k
  s3 := closure_cell k
  s4 := baseCase_cell k
  s5 := rootMono_cell k
  s6 := linkageCell_cell k

/-! ## Dual functions and reflections ((M) Sec. 9.6, l. 2543-2560) -/

/-- The dual function `f*(x) = -f(-x)` ((M) l. 2543). -/
def dualFun (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun i => !x i)

omit [Fintype ι] [DecidableEq ι] in
private lemma isBoolean_dualFun {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : IsBoolean (dualFun f)
  := by
  intro x
  unfold dualFun
  rcases hB (fun i => !x i) with h | h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
private lemma monotone_dualFun {f : (ι → Bool) → ℝ} (hmono : Monotone f) : Monotone (dualFun f)
  := by
  intro x y hxy
  unfold dualFun
  have hnyx : (fun i => !y i) ≤ (fun i => !x i) := by
    intro i
    have hi : x i ≤ y i := hxy i
    revert hi
    change x i ≤ y i → (!y i) ≤ (!x i)
    cases x i <;> cases y i <;> simp
  linarith [hmono hnyx]

private lemma E_dualFun (f : (ι → Bool) → ℝ) : E (dualFun f) = -E f := by
  have h1 : E (dualFun f) = E (fun x => (-1 : ℝ) * f (fun i => !x i)) := by
    congr 1; funext x; unfold dualFun; ring
  rw [h1, E_smul, E_comp_not]
  ring

private lemma T_dualFun (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (dualFun f) x = -T ρ f (fun i => !x i) := by
  have h1 : dualFun f = fun y => (-1 : ℝ) * f (reflectMask (fun _ => true) y) := by
    funext y
    unfold dualFun reflectMask
    simp
  rw [h1, T_smul, T_comp_reflectMask]
  unfold reflectMask
  simp

private lemma E_G_dualFun (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    E (fun x => G ((1 + T ρ (dualFun f) x) / 2)) =
      E (fun x => G (1 - (1 + T ρ f x) / 2)) := by
  have h : ∀ x, (1 + T ρ (dualFun f) x) / 2 = 1 - (1 + T ρ f (fun i => !x i)) / 2 := by
    intro x
    rw [T_dualFun]
    ring
  simp_rw [h]
  exact E_comp_not (fun y => G (1 - (1 + T ρ f y) / 2))

private lemma not_isConst_of_isBoolean_balanced {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f
  = 0) :
    ¬ IsConst f := by
  intro hc
  have hne : Nonempty ι := by
    by_contra hne
    have : IsEmpty ι := not_nonempty_iff.mp hne
    have hE : E f = f default := by
      simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
      exact congrArg f (Subsingleton.elim _ _)
    rcases hB default with h1 | h1 <;> rw [hE, h1] at hbal <;> norm_num at hbal
  inhabit ι
  have hfeq : f = fun _ => f default := funext fun x => hc x default
  have hE : E f = f default := by
    conv_lhs => rw [hfeq]
    exact E_const (f default)
  rcases hB default with h1 | h1 <;> rw [hE, h1] at hbal <;> norm_num at hbal

omit [Fintype ι] [DecidableEq ι] in
private lemma isDictator_of_reflectMask {f g : (ι → Bool) → ℝ} (m : ι → Bool)
    (hg : IsDictator g) (hfg : ∀ x, g x = f (reflectMask m x)) : IsDictator f := by
  have hf : ∀ x, f x = g (reflectMask m x) := by
    intro x
    have h := hfg (reflectMask m x)
    rw [reflectMask_reflectMask] at h
    exact h.symm
  obtain ⟨i, hi | hi⟩ := hg
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · left
      intro x
      rw [hf x, hi (reflectMask m x)]
      simp [reflectMask, hmi]
    · right
      intro x
      rw [hf x, hi (reflectMask m x)]
      simp only [reflectMask, hmi, Bool.xor_true]
      cases x i <;> simp [sgn]
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · right
      intro x
      rw [hf x, hi (reflectMask m x)]
      simp [reflectMask, hmi]
    · left
      intro x
      rw [hf x, hi (reflectMask m x)]
      simp only [reflectMask, hmi, Bool.xor_true]
      cases x i <;> simp [sgn]

private lemma E_psi_eq_E_D_sub_one (h : (ι → Bool) → ℝ) :
    E (fun x => psi (h x)) = E (fun x => Spec.D (h x)) - 1 := by
  have e : (fun x => psi (h x)) = fun x => Spec.D (h x) + (-1 : ℝ) := by
    funext x; unfold psi; ring
  rw [e, E_add, E_const]
  ring

/-! ## Theorem 9.1 in a single cell ((M) Sec. 9.6, l. 2539-2561) -/

/-- (M) Section 9.6 (l. 2539-2561): for a cell `c` satisfying `CellConds c`, `ρ` in `c`, and a
balanced Boolean
function `f`, `D(ρ) ≤ E D(T_ρ f)`, and equality implies `IsDictator f`. -/
theorem theorem91_cell {c : Cell} (hc : CellConds.{u} c) {ρ : ℝ} (hρ : InCell c ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (E (fun x => Spec.D (T ρ f x)) = Spec.D ρ → IsDictator f) := by
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ := compression_main hB hρ.1.le hρ.2.1.le
  have hgbal : E g = 0 := hgE.trans hbal
  have hdB : IsBoolean (dualFun g) := isBoolean_dualFun hgB
  have hdM : Monotone (dualFun g) := monotone_dualFun hgM
  have hdbal : E (dualFun g) = 0 := by rw [E_dualFun, hgbal, neg_zero]
  have hp1 := prop96 hc hρ hgB hgM
  have hp2 := prop96 hc hρ hdB hdM
  rw [hgbal, Bhat_zero, mul_one] at hp1
  rw [hdbal, Bhat_zero, mul_one, E_G_dualFun] at hp2
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ.1]; exact hρ.2.1.le
  have hg_bd : IsBounded g := isBounded_of_isBoolean_A hgB
  have hsum_G : E (fun x => G ((1 + T ρ g x) / 2)) + E (fun x => G (1 - (1 + T ρ g x) / 2)) =
      2 * (E (fun x => Spec.D (T ρ g x)) - 1) := by
    rw [← E_add]
    have hpt : (fun x => G ((1 + T ρ g x) / 2) + G (1 - (1 + T ρ g x) / 2)) =
        fun x => 2 * psi (T ρ g x) := by
      funext x
      have hTx := abs_le.mp (abs_T_le_one hρabs hg_bd x)
      have hG := G_add_symm (p := (1 + T ρ g x) / 2) (by linarith) (by linarith)
      have e : 2 * ((1 + T ρ g x) / 2) - 1 = T ρ g x := by ring
      rw [e] at hG
      exact hG
    rw [hpt, E_smul, E_psi_eq_E_D_sub_one]
  have hpsi_def : psi ρ = Spec.D ρ - 1 := rfl
  have hD_le_g : Spec.D ρ ≤ E (fun x => Spec.D (T ρ g x)) := by
    linarith [hp1.1, hp2.1]
  refine ⟨hD_le_g.trans hgle, fun heq => ?_⟩
  have hg_eq_D : E (fun x => Spec.D (T ρ g x)) = Spec.D ρ := le_antisymm (heq ▸ hgle) hD_le_g
  have hGp_eq : E (fun x => G ((1 + T ρ g x) / 2)) = psi ρ := by
    linarith [hp1.1, hp2.1]
  have hnc : ¬ IsConst g := not_isConst_of_isBoolean_balanced hgB hgbal
  have hdict_g : IsDictator g := by
    by_contra hnd
    exact (hp1.2 hnc hnd).ne' hGp_eq
  obtain ⟨m, hm⟩ := hgeq hρ.1 hρ.2.1 (hg_eq_D.trans heq.symm)
  exact isDictator_of_reflectMask m hdict_g hm

/-! ## Theorem 9.1 on `13/25 ≤ |ρ| ≤ R_old` ((M) Theorem 9.1, (C) Prop. `induction`) -/

/-- **(M) Theorem 9.1 / (C) Proposition `induction`, inequality** (l. 2169-2175, 2539-2554; (C) l.
447-450):
for balanced Boolean `f` and `13/25 ≤ |ρ| ≤ R_old`, `D(|ρ|) ≤ E D(T_ρ f)`. -/
theorem boolean_section9_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hlo : 13 / 25 ≤ |ρ|) (hhi : |ρ| ≤ Spec.ROld) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rw [E_D_T_abs]
  obtain ⟨k, hk⟩ := cells_cover hlo hhi
  exact (theorem91_cell (cellConds_cell k) hk hB hbal).1

/-- **(M) Theorem 9.1 / (C) Proposition `induction`, equality case** (l. 2175, 2555-2561; (C) l.
447-450):
for balanced Boolean `f` and `13/25 ≤ |ρ| ≤ R_old`, if `E D(T_ρ f) = D(|ρ|)` then `f` is a dictator.
-/
theorem boolean_section9_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hlo : 13 / 25 ≤ |ρ|) (hhi : |ρ| ≤ Spec.ROld)
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rw [E_D_T_abs] at heq
  obtain ⟨k, hk⟩ := cells_cover hlo hhi
  exact (theorem91_cell (cellConds_cell k) hk hB hbal).2 heq

/-- **(M) Theorem 9.1 / (C) Proposition `induction`**, combined inequality and equality iff dictator
((M) (9.1), l. 2169-2175; (C) l. 447-450). -/
theorem theorem91 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hlo : 13 / 25 ≤ |ρ|) (hhi : |ρ| ≤ Spec.ROld) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ| ↔ IsDictator f) := by
  have hR_le_one : Spec.ROld ≤ 1 := by
    unfold Spec.ROld
    rw [Real.sqrt_le_one]
    norm_num
  refine ⟨boolean_section9_ineq hB hbal hlo hhi, ⟨boolean_section9_eq hB hbal hlo hhi, fun hd =>
    ?_⟩⟩
  exact dictator_eq hd (hhi.trans hR_le_one)

/-! ## Specialization at `ρ₀ = 27/50` for Section 10 continuation ((M) (10.1), l. 3224-3228) -/

/-- `13/25 ≤ 27/50 ≤ R_old` ((M) l. 3225-3226). -/
theorem mem_section9_27_50 : (13 / 25 : ℝ) ≤ |(27 / 50 : ℝ)| ∧ |(27 / 50 : ℝ)| ≤ Spec.ROld := by
  rw [abs_of_pos (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  unfold Spec.ROld
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- **(M) Equation (10.1)** (l. 3224-3228): at the continuation starting point `ρ₀ = 27/50`,
`D(27/50) ≤ E D(T_{27/50} f)` for every balanced Boolean function `f`. -/
theorem boolean_at_27_50_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Spec.D (27 / 50) ≤ E (fun x => Spec.D (T (27 / 50) f x)) := by
  have h := boolean_section9_ineq hB hbal mem_section9_27_50.1 mem_section9_27_50.2
  rwa [D_abs] at h

/-- Equality case at `ρ₀ = 27/50`: `E D(T_{27/50} f) = D(27/50) ↔ IsDictator f` for balanced Boolean
`f`. -/
theorem boolean_at_27_50_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    E (fun x => Spec.D (T (27 / 50) f x)) = Spec.D (27 / 50) ↔ IsDictator f := by
  have h := (theorem91 hB hbal mem_section9_27_50.1 mem_section9_27_50.2).2
  rwa [D_abs] at h

end QStab.Sec9
