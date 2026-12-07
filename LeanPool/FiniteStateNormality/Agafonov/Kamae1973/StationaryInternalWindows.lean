/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import Mathlib.Tactic.FieldSimp

/-!
# Stationary internal-window averaging

The internal-window map and its two finite estimates used in the block-painting proof of
Kamae (1973), Theorem 3, p. 139.  The map averages all internal windows of a fixed block,
with the paper's normalization by the ambient block length.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The subprobability law obtained by averaging the internal `r`-windows of an
`L`-block law, normalized by `L`, as in Kamae (1973), Theorem 3, paper lemmas 13–14. -/
noncomputable def internalWindowLaw {C : Type*}
    [Fintype C] [DecidableEq C]
    (L r : ℕ) (lam : (Fin L → C) → ℝ) : (Fin r → C) → ℝ :=
  fun w =>
    (∑ j : Fin (L + 1 - r), ∑ u : Fin L → C,
      if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
      then lam u else 0) /
      (L : ℝ)

private def finiteWindow {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) : Fin r → C :=
  fun k => u ⟨j.val + k.val, by omega⟩

private theorem segment_eq_ofFn {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) :
    ((List.ofFn u).drop j.val).take r = List.ofFn (finiteWindow u j hrL) := by
  apply List.ext_get
  · simp [List.length_take, List.length_drop]
    omega
  · intro n hnLeft hnRight
    simp [finiteWindow]

private theorem internalWindowLaw_eq_finiteWindow {C : Type*}
    [Fintype C] [DecidableEq C]
    (L r : ℕ) (hrL : r ≤ L) (lam : (Fin L → C) → ℝ)
    (w : Fin r → C) :
    internalWindowLaw L r lam w =
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then lam u else 0))) / (L : ℝ) := by
  unfold internalWindowLaw
  apply congrArg (fun x : ℝ => x / (L : ℝ))
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  rw [segment_eq_ofFn u j hrL]
  simp only [List.ofFn_inj]

private theorem pointwise_internalWindow_diff_le {C : Type*}
    [Fintype C] [DecidableEq C]
    (L r : ℕ) (hL : 0 < L) (hrL : r ≤ L)
    (lam κ : (Fin L → C) → ℝ) (w : Fin r → C) :
    |internalWindowLaw L r lam w - internalWindowLaw L r κ w| ≤
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then |lam u - κ u| else 0))) /
        (L : ℝ) := by
  classical
  rw [internalWindowLaw_eq_finiteWindow L r hrL lam w,
    internalWindowLaw_eq_finiteWindow L r hrL κ w]
  have hdiv :
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then lam u else 0))) / (L : ℝ) -
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then κ u else 0))) / (L : ℝ) =
      ((Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then lam u else 0))) -
        (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then κ u else 0)))) / (L : ℝ) := by
    ring
  rw [hdiv, abs_div]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [abs_of_pos hLpos]
  apply (div_le_div_iff_of_pos_right hLpos).2
  have hsub :
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then lam u else 0))) -
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then κ u else 0))) =
      Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then lam u - κ u else 0)) := by
    calc
      (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then lam u else 0))) -
        (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then κ u else 0))) =
          Finset.univ.sum (fun j : Fin (L + 1 - r) =>
            (Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then lam u else 0)) -
            (Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then κ u else 0))) := by
              exact (Finset.sum_sub_distrib
                (fun j : Fin (L + 1 - r) =>
                  Finset.univ.sum (fun u : Fin L → C =>
                    if finiteWindow u j hrL = w then lam u else 0))
                (fun j : Fin (L + 1 - r) =>
                  Finset.univ.sum (fun u : Fin L → C =>
                    if finiteWindow u j hrL = w then κ u else 0))).symm
      _ = Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then lam u - κ u else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          (Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then lam u else 0)) -
            (Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then κ u else 0)) =
              Finset.univ.sum (fun u : Fin L → C =>
                (if finiteWindow u j hrL = w then lam u else 0) -
                (if finiteWindow u j hrL = w then κ u else 0)) := by
                  exact (Finset.sum_sub_distrib
                    (fun u : Fin L → C =>
                      if finiteWindow u j hrL = w then lam u else 0)
                    (fun u : Fin L → C =>
                      if finiteWindow u j hrL = w then κ u else 0)).symm
          _ = Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then lam u - κ u else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases h : finiteWindow u j hrL = w <;> simp [h]
  rw [hsub]
  calc
    |Finset.univ.sum (fun j : Fin (L + 1 - r) =>
      Finset.univ.sum (fun u : Fin L → C =>
        if finiteWindow u j hrL = w then lam u - κ u else 0))| ≤
        Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          |Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then lam u - κ u else 0)|) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          |if finiteWindow u j hrL = w then lam u - κ u else 0|)) :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then |lam u - κ u| else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : finiteWindow u j hrL = w <;> simp [h]

private theorem sum_internalWindow_error_kernel {C : Type*}
    [Fintype C] [DecidableEq C]
    (L r : ℕ) (hrL : r ≤ L) (d : (Fin L → C) → ℝ) :
    Finset.univ.sum (fun w : Fin r → C =>
      Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if finiteWindow u j hrL = w then d u else 0))) =
      ((L + 1 - r : ℕ) : ℝ) * Finset.univ.sum d := by
  classical
  rw [Finset.sum_comm]
  calc
    Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun w : Fin r → C =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0))) =
      Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          Finset.univ.sum (fun w : Fin r → C =>
            if finiteWindow u j hrL = w then d u else 0))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = Finset.univ.sum (fun _j : Fin (L + 1 - r) =>
        Finset.univ.sum d) := by
      simp
    _ = ((L + 1 - r : ℕ) : ℝ) * Finset.univ.sum d := by
      simp

/-- Averaging internal windows is an `L¹` contraction.  This is the contraction
step in Kamae (1973), Theorem 3, paper lemma 13. -/
theorem internalWindowMap_lOne_contraction {C : Type*}
    [Fintype C] [DecidableEq C]
    (L r : ℕ) (hL : 0 < L) (hr : 1 ≤ r) (hrL : r ≤ L)
    (lam κ : (Fin L → C) → ℝ) :
    finiteLOne (internalWindowLaw L r lam)
        (internalWindowLaw L r κ) ≤
      finiteLOne lam κ := by
  classical
  have _hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  unfold finiteLOne
  let d : (Fin L → C) → ℝ := fun u => |lam u - κ u|
  have hsumdiv :
      Finset.univ.sum (fun w : Fin r → C =>
        (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0))) / (L : ℝ)) =
      (Finset.univ.sum (fun w : Fin r → C =>
        Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0)))) / (L : ℝ) := by
    simp only [div_eq_mul_inv]
    exact (Finset.sum_mul
      (s := (Finset.univ : Finset (Fin r → C)))
      (f := fun w : Fin r → C =>
        Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0)))
      (a := (L : ℝ)⁻¹)).symm
  have hfactor :
      Finset.univ.sum (fun w : Fin r → C =>
        (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0))) / (L : ℝ)) =
      (((L + 1 - r : ℕ) : ℝ) / (L : ℝ)) * Finset.univ.sum d := by
    calc
      Finset.univ.sum (fun w : Fin r → C =>
          (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
            Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then d u else 0))) / (L : ℝ)) =
        (Finset.univ.sum (fun w : Fin r → C =>
          Finset.univ.sum (fun j : Fin (L + 1 - r) =>
            Finset.univ.sum (fun u : Fin L → C =>
              if finiteWindow u j hrL = w then d u else 0)))) / (L : ℝ) :=
          hsumdiv
      _ = (((L + 1 - r : ℕ) : ℝ) * Finset.univ.sum d) /
          (L : ℝ) := by
        rw [sum_internalWindow_error_kernel L r hrL d]
      _ = (((L + 1 - r : ℕ) : ℝ) / (L : ℝ)) *
          Finset.univ.sum d := by
        ring
  calc
    Finset.univ.sum (fun w : Fin r → C =>
        |internalWindowLaw L r lam w - internalWindowLaw L r κ w|) ≤
      Finset.univ.sum (fun w : Fin r → C =>
        (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
          Finset.univ.sum (fun u : Fin L → C =>
            if finiteWindow u j hrL = w then d u else 0))) / (L : ℝ)) :=
      Finset.sum_le_sum (fun w _ =>
        pointwise_internalWindow_diff_le L r hL hrL lam κ w)
    _ = (((L + 1 - r : ℕ) : ℝ) / (L : ℝ)) * Finset.univ.sum d :=
      hfactor
    _ ≤ Finset.univ.sum d := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hcast : ((L + 1 - r : ℕ) : ℝ) ≤ (L : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hratio : (((L + 1 - r : ℕ) : ℝ) / (L : ℝ)) ≤ 1 := by
        calc
          ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) ≤
              (L : ℝ) / (L : ℝ) :=
            (div_le_div_iff_of_pos_right hLpos).2 hcast
          _ = 1 := div_self (ne_of_gt hLpos)
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg (fun u _ => abs_nonneg _)) hratio

private def windowFrom {C : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → C) : Fin r → C :=
  fun k => u ⟨a + k.val, by omega⟩

private theorem windowFrom_snoc {C : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → C) (c : C) :
    windowFrom a (by omega : a + r ≤ L + 1) (Fin.snoc u c) =
      windowFrom a har u := by
  funext k
  have hk : a + k.val < L := by omega
  let i : Fin L := ⟨a + k.val, hk⟩
  have hi : (⟨a + k.val, by omega⟩ : Fin (L + 1)) = i.castSucc := by
    ext
    rfl
  simp only [windowFrom]
  rw [hi, Fin.snoc_castSucc]

private theorem windowFrom_cons_succ {C : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → C) (c : C) :
    windowFrom (a + 1) (by omega : (a + 1) + r ≤ L + 1) (Fin.cons c u) =
      windowFrom a har u := by
  funext k
  have hk : a + k.val < L := by omega
  let i : Fin L := ⟨a + k.val, hk⟩
  have hi :
      (⟨(a + 1) + k.val, by omega⟩ : Fin (L + 1)) = i.succ := by
    ext
    simp [i]
    omega
  simp only [windowFrom]
  rw [hi, Fin.cons_succ]

private theorem windowFrom_zero_same {C : Type*} {r : ℕ}
    (u : Fin r → C) :
    windowFrom 0 (by omega : 0 + r ≤ r) u = u := by
  funext k
  simp [windowFrom]

@[simp] private theorem snocEquiv_apply {C : Type*} (n : ℕ)
    (c : C) (v : Fin n → C) :
    (Fin.snocEquiv (fun _ : Fin (n + 1) => C)) (c, v) = Fin.snoc v c := by
  rfl

@[simp] private theorem consEquiv_apply {C : Type*} (n : ℕ)
    (c : C) (v : Fin n → C) :
    (Fin.consEquiv (fun _ : Fin (n + 1) => C)) (c, v) = Fin.cons c v := by
  rfl

private theorem prefix_mass_succ_step {C : Type*}
    [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) {n r : ℕ} (hrn : r ≤ n) (w : Fin r → C)
    (ih : Finset.univ.sum (fun u : Fin n → C =>
      if windowFrom 0 (by omega : 0 + r ≤ n) u = w then μ.law n u else 0) =
        μ.law r w) :
    Finset.univ.sum (fun u : Fin (n + 1) → C =>
      if windowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
      then μ.law (n + 1) u else 0) = μ.law r w := by
  classical
  let hzero : 0 + r ≤ n := by omega
  calc
    Finset.univ.sum (fun u : Fin (n + 1) → C =>
        if windowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
        then μ.law (n + 1) u else 0) =
      Finset.univ.sum (fun cv : C × (Fin n → C) =>
        if windowFrom 0 (by omega : 0 + r ≤ n + 1)
            ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)) cv) = w
        then μ.law (n + 1) ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)) cv)
        else 0) := by
      exact ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)).sum_comp
        (fun u => if windowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
          then μ.law (n + 1) u else 0)).symm
    _ = Finset.univ.sum (fun v : Fin n → C =>
        Finset.univ.sum (fun c : C =>
          if windowFrom 0 hzero v = w
          then μ.law (n + 1) (Fin.snoc v c) else 0)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro c _
      simp only [snocEquiv_apply]
      rw [windowFrom_snoc 0 hzero v c]
    _ = Finset.univ.sum (fun v : Fin n → C =>
        if windowFrom 0 hzero v = w then μ.law n v else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : windowFrom 0 hzero v = w
      · simp only [h, ite_eq_left]
        exact μ.prefix_consistent n v
      · simp [h]
    _ = μ.law r w := by
      simpa [hzero] using ih

private theorem prefix_window_mass {C : Type*}
    [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) {n r : ℕ} (hrn : r ≤ n) (w : Fin r → C) :
    Finset.univ.sum (fun u : Fin n → C =>
      if windowFrom 0 (by omega : 0 + r ≤ n) u = w then μ.law n u else 0) =
      μ.law r w := by
  induction n generalizing r with
  | zero =>
      have hrzero : r = 0 := by omega
      subst r
      have hw : w = default := Subsingleton.elim _ _
      subst w
      rw [Fintype.sum_unique]
      simp [windowFrom_zero_same]
  | succ n ih =>
      by_cases hre : r = n + 1
      · subst r
        simp_rw [windowFrom_zero_same]
        simp
      · have hrn' : r ≤ n := by omega
        exact prefix_mass_succ_step μ hrn' w (ih hrn' w)

private theorem window_mass {C : Type*}
    [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) {n r : ℕ} (a : ℕ) (har : a + r ≤ n)
    (w : Fin r → C) :
    Finset.univ.sum (fun u : Fin n → C =>
      if windowFrom a har u = w then μ.law n u else 0) = μ.law r w := by
  induction a generalizing n with
  | zero =>
      exact prefix_window_mass μ (by omega) w
  | succ a ih =>
      cases n with
      | zero => omega
      | succ n =>
          have har' : a + r ≤ n := by omega
          calc
            Finset.univ.sum (fun u : Fin (n + 1) → C =>
                if windowFrom (a + 1) har u = w then μ.law (n + 1) u else 0) =
              Finset.univ.sum (fun cv : C × (Fin n → C) =>
                if windowFrom (a + 1) har
                    ((Fin.consEquiv (fun _ : Fin (n + 1) => C)) cv) = w
                then μ.law (n + 1)
                  ((Fin.consEquiv (fun _ : Fin (n + 1) => C)) cv)
                else 0) := by
              exact ((Fin.consEquiv (fun _ : Fin (n + 1) => C)).sum_comp
                (fun u => if windowFrom (a + 1) har u = w
                  then μ.law (n + 1) u else 0)).symm
            _ = Finset.univ.sum (fun v : Fin n → C =>
                Finset.univ.sum (fun c : C =>
                  if windowFrom a har' v = w
                  then μ.law (n + 1) (Fin.cons c v) else 0)) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro v _
              apply Finset.sum_congr rfl
              intro c _
              simp only [consEquiv_apply]
              rw [windowFrom_cons_succ a har' v c]
            _ = Finset.univ.sum (fun v : Fin n → C =>
                if windowFrom a har' v = w then μ.law n v else 0) := by
              apply Finset.sum_congr rfl
              intro v _
              by_cases h : windowFrom a har' v = w
              · simp only [h, ite_eq_left]
                exact μ.shift_invariant n v
              · simp [h]
            _ = μ.law r w := ih har'

private theorem segment_eq_windowFrom {C : Type*} {L r : ℕ}
    (u : Fin L → C) (a : ℕ) (har : a + r ≤ L) :
    ((List.ofFn u).drop a).take r = List.ofFn (windowFrom a har u) := by
  apply List.ext_get
  · simp [List.length_take, List.length_drop]
    omega
  · intro n hnLeft hnRight
    simp [windowFrom]

private theorem stationary_window_mass {C : Type*}
    [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (L r : ℕ) (hrL : r ≤ L)
    (j : Fin (L + 1 - r)) (w : Fin r → C) :
    Finset.univ.sum (fun u : Fin L → C =>
      if ((List.ofFn u).drop j.val).take r = List.ofFn w
      then μ.law L u else 0) = μ.law r w := by
  have hj : j.val + r ≤ L := by omega
  calc
    Finset.univ.sum (fun u : Fin L → C =>
        if ((List.ofFn u).drop j.val).take r = List.ofFn w
        then μ.law L u else 0) =
      Finset.univ.sum (fun u : Fin L → C =>
        if windowFrom j.val hj u = w then μ.law L u else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [segment_eq_windowFrom u j.val hj]
      simp only [List.ofFn_inj]
    _ = μ.law r w := window_mass μ j.val hj w

/-- For a stationary block family, every allowed internal position has the same
`r`-block marginal.  Averaging therefore gives the edge factor
`(L + 1 - r) / L`, as in Kamae (1973), Theorem 3, paper lemma 14. -/
theorem stationary_internalWindow_average {C : Type*}
    [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (L r : ℕ)
    (hL : 0 < L) (hr : 1 ≤ r) (hrL : r ≤ L) :
    internalWindowLaw L r (μ.law L) =
      fun w =>
        ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) * μ.law r w := by
  have _hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have _hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  funext w
  unfold internalWindowLaw
  calc
    (Finset.univ.sum (fun j : Fin (L + 1 - r) =>
        Finset.univ.sum (fun u : Fin L → C =>
          if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
          then μ.law L u else 0))) / (L : ℝ) =
      (Finset.univ.sum (fun _j : Fin (L + 1 - r) => μ.law r w)) /
        (L : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact stationary_window_mass μ L r hrL j w
    _ = ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) * μ.law r w := by
      simp
      ring

end Agafonov.Kamae1973
