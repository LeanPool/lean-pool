/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3AlphabetStatements
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3MixedDefect
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3MixedRecordCost
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3MixedSelectionNormal
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RowClock

/-!
# The characterization on two alphabet sizes

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 1, the three clauses for possibly unequal
alphabets. Conditional output lengths are in primary-letter units.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter
open scoped ENNReal

private def alternatingCopier (a b : ℕ) : SerialTransducer a b a (Fin 2) where
  driver := ⟨0, fun p => if p = 0 then .inl (fun _ => some 1) else .inr (fun _ => some 0)⟩
  emit _ c := c.elim (fun v => [v]) (fun _ => [])

private theorem copy_run_at {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) (n : ℕ) :
    (alternatingCopier a b).run x y (n+n) =
      some ⟨⟨0,n,n⟩,prefixList x n⟩ ∧
    (alternatingCopier a b).run x y (n+n+1) =
      some ⟨⟨1,n+1,n⟩,prefixList x (n+1)⟩ := by
  have odd_of_even (k : ℕ)
      (he : (alternatingCopier a b).run x y (k+k) =
        some ⟨⟨0,k,k⟩,prefixList x k⟩) :
      (alternatingCopier a b).run x y (k+k+1) =
        some ⟨⟨1,k+1,k⟩,prefixList x (k+1)⟩ := by
    have hw : prefixList x (k+1) = prefixList x k ++ [x k] := by
      rw [prefix_add]
      simp [prefixList]
    rw [SerialTransducer.run, he, Option.bind_some, hw]
    rfl
  induction n with
  | zero =>
    have he : (alternatingCopier a b).run x y (0+0) =
        some ⟨⟨0,0,0⟩,prefixList x 0⟩ := rfl
    exact ⟨he,odd_of_even 0 he⟩
  | succ n ih =>
    have he : (alternatingCopier a b).run x y ((n+1)+(n+1)) =
        some ⟨⟨0,n+1,n+1⟩,prefixList x (n+1)⟩ := by
      rw [show (n+1)+(n+1) = (n+n+1)+1 by omega,
        SerialTransducer.run, ih.2, Option.bind_some]
      simp [SerialTransducer.next, alternatingCopier, SerialDriver.next,
        SerialDriver.readLabel]
    exact ⟨he,odd_of_even _ he⟩

private theorem copy_accepts {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) :
    (alternatingCopier a b).Accepts x y := by
  constructor
  · intro t
    have h : t = t/2+t/2 ∨ t = t/2+t/2+1 := by omega
    rcases h with h | h
    · rw [h, (copy_run_at x y _).1]
      rfl
    · rw [h, (copy_run_at x y _).2]
      rfl
  · intro n
    exact ⟨n+n, _, (copy_run_at x y n).1, le_rfl, le_rfl,
      (prefix_length x n).symm.le⟩

private theorem copy_slice {a b : ℕ} : (alternatingCopier a b).SliceCompressor := by
  intro x x' y z h h'
  funext i
  have h₁ := h.2 ((i+1)+(i+1)) _ (copy_run_at x y (i+1)).1
  have h₂ := h'.2 ((i+1)+(i+1)) _ (copy_run_at x' y (i+1)).1
  change prefixList x (i+1) = prefixList z (prefixList x (i+1)).length at h₁
  change prefixList x' (i+1) = prefixList z (prefixList x' (i+1)).length at h₂
  rw [prefix_length] at h₁ h₂
  have he := congrArg (fun w : List (Fin a) => w[i]?) (h₁.trans h₂.symm)
  simp only [prefixList, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_self i)] at he
  exact Option.some.inj he

private theorem copy_rate {a b : ℕ} (ha : 2 ≤ a)
    (x : ℕ → Fin a) (y : ℕ → Fin b) :
    (alternatingCopier a b).normalizedRatio ha ha x y = 1 := by
  classical
  have hlog : Real.log (a : ℝ) ≠ 0 := (Real.log_pos
    (by exact_mod_cast (show 1 < a by omega))).ne'
  unfold SerialTransducer.normalizedRatio
  rw [ite_eq_left (copy_accepts x y)]
  refine (Filter.liminf_congr ?_).trans (Filter.liminf_const (1 : ℝ≥0∞))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  let n := t/2
  have h : t = n+n ∨ t = n+n+1 := by dsimp [n]; omega
  rcases h with he | he
  · have hn : n ≠ 0 := by omega
    rw [he, (copy_run_at x y n).1]
    simp only [ite_eq_right hn, div_self hlog, ENNReal.ofReal_one, one_mul, prefix_length]
    exact ENNReal.div_self (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
  · rw [he, (copy_run_at x y n).2]
    simp only [ite_eq_right (Nat.succ_ne_zero n), div_self hlog, ENNReal.ofReal_one, one_mul,
      prefix_length]
    exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top (n+1))

private theorem typed_ratio_le {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (x : ℕ → Fin a) (y : ℕ → Fin b)
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor) (hacc : C.Accepts x y) :
    serialRhoCond ha hb x y ≤ C.normalizedRatio ha hd x y := by
  unfold serialRhoCond
  apply iInf_le_of_le d
  apply iInf_le_of_le hd
  apply iInf_le_of_le q
  apply iInf_le_of_le C
  apply iInf_le_of_le hC
  exact iInf_le _ hacc

private theorem balanced_ratio_eq_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hB : UniversalLocalBalance x y) :
    serialRhoCond ha hb x y = 1 := by
  apply le_antisymm
  · exact (typed_ratio_le ha hb ha x y _ copy_slice (copy_accepts x y)).trans_eq
      (copy_rate ha x y)
  · unfold serialRhoCond
    exact le_iInf (fun d => le_iInf (fun hd => le_iInf (fun _q =>
      le_iInf (fun C => le_iInf (fun hC => le_iInf (fun hacc =>
        mixed_balanced_coding ha hb hd x y hB C hC hacc))))))

private theorem left_balanced_of_ratio_one {a b q : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (M : CompleteDriver a b (Fin q)) (hprod : M.toSerial.Productive x y)
    (hrho : serialRhoCond ha hb x y = 1) (p : Fin q) (hp : M.leftSide p) (c : Fin a) :
    Tendsto (fun t => M.edgeFrequency x y p (.inl c) t -
      M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (nhds 0) := by
  by_contra hn
  obtain ⟨r,hr,g,hg,hgain⟩ := coding_primary_defect_score ha M x y p c hp hn
  obtain ⟨s,C,hC,hacc,hshort⟩ :=
    row_gain_of_clock_typed row_clock_run_holds ha x y M p r g hprod hp hr hg hgain
  have H := typed_ratio_le ha hb ha x y C hC hacc
  rw [hrho] at H
  exact (not_lt_of_ge H) hshort

/-- Finite-state independence, universal state fairness, and accepted
oblivious-selection normality are equivalent on the two normal marginals. -/
theorem mixedAlphabetCharacterizationStatement_holds : mixedAlphabetCharacterizationStatement := by
  intro a b ha hb x y hx hy
  have hrx := normal_rho_eq_one ha x hx
  have hry := normal_rho_eq_one hb y hy
  have hlocal : TypedIndependent ha hb x y ↔ UniversalLocalBalance x y := by
    constructor
    · intro h q M
      by_contra hn
      have hp := mixed_defect_productive ha hb M x y hx hy hn
      exact hn (localBalance_of_primary_rows M x y
        (left_balanced_of_ratio_one ha hb x y M hp (h.1.trans hrx))
        (left_balanced_of_ratio_one hb ha y x M.exchange
          (exchange_productive M x y hp) (h.2.1.trans hry)))
    · intro h
      exact ⟨(balanced_ratio_eq_one ha hb x y h).trans hrx.symm,
        (balanced_ratio_eq_one hb ha y x (localBalance_exchange h)).trans hry.symm,
        by rw [hrx]; exact one_ne_zero, by rw [hry]; exact one_ne_zero⟩
  have hstate : UniversalStateFair x y ↔ UniversalLocalBalance x y :=
    (stateEdgeFairStatement_holds a b ha hb x y).1.trans
      (universalEdgeFair_iff_localBalance ha hb x y)
  have hsel : UniversalLocalBalance x y ↔ (AllSelectionsNormal x y ∧ AllSelectionsNormal y x) :=
    ⟨fun h => ⟨mixed_selections_of_balance ha hb x y h,
      mixed_selections_of_balance hb ha y x (localBalance_exchange h)⟩,
      mixed_balance_of_selections ha hb x y hx hy⟩
  exact ⟨hlocal.trans hstate.symm,hlocal.trans hsel⟩


end Agafonov.Becher.A3
