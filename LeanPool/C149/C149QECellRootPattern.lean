/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QECellGeometry

/-! Root locations and interval patterns in the cells of a polynomial sign table. -/

@[expose] public section


open Set Polynomial

namespace C149.QEIntervalGeometry

open C149.PolynomialSignTable

variable {k : ℕ} {r s : Fin k → ℝ} {p q : ℝ[X]}

theorem mono_or_anti_on_matching_cells
    (hr : StrictMono r) (hs : StrictMono s) (j : Fin (k + 1))
    (hrootfree : ∀ t, Cell r j t → p.derivative.eval t ≠ 0)
    (hderiv : ∀ t u, Cell r j t → Cell s j u →
      SignType.sign (p.derivative.eval t) = SignType.sign (q.derivative.eval u)) :
    (StrictMonoOn p.eval {t | Cell r j t} ∧ StrictMonoOn q.eval {u | Cell s j u}) ∨
    (StrictAntiOn p.eval {t | Cell r j t} ∧ StrictAntiOn q.eval {u | Cell s j u}) := by
  obtain ⟨t, ht⟩ := cell_nonempty hr j
  obtain ⟨u, hu⟩ := cell_nonempty hs j
  rcases lt_or_gt_of_ne (hrootfree t ht) with hneg | hpos
  · have hq : ∀ u, Cell s j u → q.derivative.eval u < 0 := by
      intro u hu
      rw [← sign_eq_neg_one_iff, ← hderiv t u ht hu]
      exact sign_neg hneg
    have hp : ∀ t, Cell r j t → p.derivative.eval t < 0 := by
      intro t ht
      rw [← sign_eq_neg_one_iff, hderiv t u ht hu]
      exact sign_neg (hq u hu)
    exact Or.inr ⟨strictAntiOn_eval_cell_of_derivative_neg j hp,
      strictAntiOn_eval_cell_of_derivative_neg j hq⟩
  · have hq : ∀ u, Cell s j u → 0 < q.derivative.eval u := by
      intro u hu
      rw [← sign_eq_one_iff, ← hderiv t u ht hu]
      exact sign_pos hpos
    have hp : ∀ t, Cell r j t → 0 < p.derivative.eval t := by
      intro t ht
      rw [← sign_eq_one_iff, hderiv t u ht hu]
      exact sign_pos (hq u hu)
    exact Or.inl ⟨strictMonoOn_eval_cell_of_derivative_pos j hp,
      strictMonoOn_eval_cell_of_derivative_pos j hq⟩

theorem sign_sub_eq_of_matching_sides {t u a b : ℝ}
    (hleft : t < a ↔ u < b) (hright : a < t ↔ b < u) :
    SignType.sign (t - a) = SignType.sign (u - b) := by
  simp only [sign_apply, sub_pos, sub_neg, hleft, hright]

/-- The exact local data needed by the combinatorial paired insertion step.
An active cell contains a genuinely constructed unique zero on each side.
Inactive cells have equal constant signs.  On active cells all three ordered
pieces have matching signs, including the inserted zero itself. -/
theorem paired_cell_root_data
    (hr : StrictMono r) (hs : StrictMono s)
    (hrootfree : ∀ j t, Cell r j t → p.derivative.eval t ≠ 0)
    (hderiv : ∀ j t u, Cell r j t → Cell s j u →
      SignType.sign (p.derivative.eval t) = SignType.sign (q.derivative.eval u))
    (hpoints : ∀ i, SignType.sign (p.eval (r i)) = SignType.sign (q.eval (s i))) :
    ∃ (active : Fin (k + 1) → Prop) (a b : Fin (k + 1) → ℝ),
      (∀ j, active j ↔ ∃ t, Cell r j t ∧ p.eval t = 0) ∧
      (∀ j, active j → Cell r j (a j) ∧ p.eval (a j) = 0 ∧
        Cell s j (b j) ∧ q.eval (b j) = 0) ∧
      (∀ j t, Cell r j t → p.eval t = 0 → active j ∧ a j = t) ∧
      (∀ j u, Cell s j u → q.eval u = 0 → active j ∧ b j = u) ∧
      (∀ j t u, Cell r j t → Cell s j u →
        (active j → ((t < a j ↔ u < b j) ∧ (a j < t ↔ b j < u))) →
        SignType.sign (p.eval t) = SignType.sign (q.eval u)) := by
  classical
  have hsign j := exists_cell_sign_iff_of_matching_derivative_signs hr hs j
    (hrootfree j) (hderiv j) hpoints
  have hzero (j : Fin (k + 1)) :
      (∃ t, Cell r j t ∧ p.eval t = 0) ↔ ∃ u, Cell s j u ∧ q.eval u = 0 := by
    simpa only [sign_eq_zero_iff] using hsign j 0
  have hma j := mono_or_anti_on_matching_cells hr hs j (hrootfree j) (hderiv j)
  let active (j : Fin (k + 1)) := ∃ t, Cell r j t ∧ p.eval t = 0
  let a (j : Fin (k + 1)) : ℝ := if h : active j then Classical.choose h else 0
  let b (j : Fin (k + 1)) : ℝ :=
    if h : active j then Classical.choose ((hzero j).mp h) else 0
  have ha (j) (h : active j) : Cell r j (a j) ∧ p.eval (a j) = 0 := by
    simp only [a, dite_eq_left h]
    exact Classical.choose_spec h
  have hb (j) (h : active j) : Cell s j (b j) ∧ q.eval (b j) = 0 := by
    simp only [b, dite_eq_left h]
    exact Classical.choose_spec ((hzero j).mp h)
  refine ⟨active, a, b, fun _ => Iff.rfl,
    fun j hj => ⟨(ha j hj).1, (ha j hj).2, (hb j hj).1, (hb j hj).2⟩, ?_, ?_, ?_⟩
  · intro j t ht hpt
    have hj : active j := ⟨t, ht, hpt⟩
    refine ⟨hj, ?_⟩
    rcases hma j with ⟨hpm, hqm⟩ | ⟨hpa, hqa⟩
    · exact eq_of_zero_of_strictMonoOn hpm (ha j hj).1 ht (ha j hj).2 hpt
    · exact eq_of_zero_of_strictAntiOn hpa (ha j hj).1 ht (ha j hj).2 hpt
  · intro j u hu hqu
    have hj : active j := (hzero j).mpr ⟨u, hu, hqu⟩
    refine ⟨hj, ?_⟩
    rcases hma j with ⟨hpm, hqm⟩ | ⟨hpa, hqa⟩
    · exact eq_of_zero_of_strictMonoOn hqm (hb j hj).1 hu (hb j hj).2 hqu
    · exact eq_of_zero_of_strictAntiOn hqa (hb j hj).1 hu (hb j hj).2 hqu
  · intro j t u ht hu hsides
    by_cases hj : active j
    · have hsub := sign_sub_eq_of_matching_sides (hsides hj).1 (hsides hj).2
      rcases hma j with ⟨hpm, hqm⟩ | ⟨hpa, hqa⟩
      · rw [sign_eq_sign_sub_of_strictMonoOn_zero hpm ht (ha j hj).1 (ha j hj).2,
          sign_eq_sign_sub_of_strictMonoOn_zero hqm hu (hb j hj).1 (hb j hj).2]
        exact hsub
      · rw [sign_eq_neg_sign_sub_of_strictAntiOn_zero hpa ht (ha j hj).1 (ha j hj).2,
          sign_eq_neg_sign_sub_of_strictAntiOn_zero hqa hu (hb j hj).1 (hb j hj).2]
        exact congrArg Neg.neg hsub
    · apply cell_sign_eq_of_no_zero j (hsign j) ?_ ht hu
      intro v hv hpv
      exact hj ⟨v, hv, hpv⟩

end C149.QEIntervalGeometry
