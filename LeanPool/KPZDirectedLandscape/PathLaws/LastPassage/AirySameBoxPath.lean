/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Airy same box path -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

private theorem extended_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  -- The first and last coordinates are endpoints; interior coordinates are bounded jumps.
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (γ.property.1.1 j) (γ.property.1.2 j)

private theorem extended_monotone {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) :
    Monotone (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val) := by
  -- Endpoint bounds extend the monotone interior tuple.
  intro i j hij
  revert hij
  refine Fin.cases (fun _ => (extended_bounds γ j).1) (fun a => ?_) i
  refine Fin.lastCases (fun _ => ?_) (fun b => ?_) j
  · simpa only [Simplex.withEndpoints, Fin.cons_last, Fin.snoc_last] using
      (extended_bounds γ a.succ).2
  refine Fin.cases ?_ (fun c => ?_) b
  · intro h
    have : a.val + 1 ≤ 0 := h
    omega
  · refine Fin.lastCases ?_ (fun d => ?_) a
    · intro h
      have := c.isLt
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h
      omega
    · intro h
      simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        ← Fin.succ_castSucc] using γ.property.2 (by simpa only [Fin.le_iff_val_le_val,
        Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right] using h)

private theorem clamp_increment (f : ℝ → ℝ) (a b x y : ℝ) (hab : a ≤ b) (hxy : x ≤ y) :
    f (min y (max x b)) - f (min y (max x a)) =
      f (min b (max a y)) - f (min b (max a x)) := by
  -- The checked clamp argument separates disjoint intervals and overlapping intervals.
  rcases le_total y a with h | h
  · have h₁ : min y (max x b) = y := min_eq_left (le_trans (h.trans hab) (le_max_right _ _))
    have h₂ : min y (max x a) = y := min_eq_left (le_trans h (le_max_right _ _))
    have h₃ : max a y = a := max_eq_left h
    have h₄ : max a x = a := max_eq_left (hxy.trans h)
    rw [h₁, h₂, h₃, h₄, sub_self, sub_self]
  · rcases le_total b x with hbx | hxb
    · have h₁ : max x b = x := max_eq_left hbx
      have h₂ : max x a = x := max_eq_left (hab.trans hbx)
      have h₃ : min b (max a y) = b := min_eq_left (le_trans (hbx.trans hxy) (le_max_right _ _))
      have h₄ : min b (max a x) = b := min_eq_left (le_trans hbx (le_max_right _ _))
      rw [h₁, h₂, h₃, h₄, sub_self, sub_self]
    · have hx : min y (max x a) = max x a := min_eq_right (max_le hxy h)
      have hy : min b (max a x) = max a x := min_eq_right (max_le hab hxb)
      have hz : min y (max x b) = min y b := by rw [max_eq_right hxb]
      have hw : min b (max a y) = min b y := by rw [max_eq_right h]
      rw [hx, hy, hz, hw, max_comm x a, min_comm b y]

/-- DOV T:airy-lp, Step 3 E:Xk: clamping an actual path to a time cell
produces a literal path on the selected consecutive rows, whose length is the
sum of the original row-clipped increments. The clamp identity is the checked
row-clamp/time-clamp calculation. -/
theorem sameBox_path {N : ℕ} (f : RowProfiles N) (xy : TimeInterval)
    (γ : jumpSimplex N xy) (l r : Fin (N + 1)) (hlr : l ≤ r)
    (a b : ℝ) (hab : a ≤ b) :
    let u := Simplex.withEndpoints N xy.val.1 xy.val.2 γ.val
    let c := fun t : ℝ => min b (max a t)
    ∃ (h : c (u ⟨l.val, by omega⟩) ≤ c (u ⟨r.val + 1, by omega⟩))
      (δ : jumpSimplex (r.val - l.val)
        ⟨(c (u ⟨l.val, by omega⟩), c (u ⟨r.val + 1, by omega⟩)), h⟩),
      (∀ j : Fin (r.val - l.val), δ.val j = c (u ⟨l.val + j.val + 1, by omega⟩)) ∧
      pathLength (rowSlice f l r hlr) _ δ =
        ∑ j : Fin (r.val - l.val + 1),
          (f ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
            (min (u ⟨l.val + j.val + 1, by omega⟩)
              (max (u ⟨l.val + j.val, by omega⟩) b)) -
           f ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
            (min (u ⟨l.val + j.val + 1, by omega⟩)
              (max (u ⟨l.val + j.val, by omega⟩) a))) := by
  dsimp only
  let u := Simplex.withEndpoints N xy.val.1 xy.val.2 γ.val
  let c : ℝ → ℝ := fun t => min b (max a t)
  have hm : Monotone (c ∘ u) := fun i j hij =>
    min_le_min_left b (max_le_max_left a (extended_monotone γ hij))
  have h : c (u ⟨l.val, by omega⟩) ≤ c (u ⟨r.val + 1, by omega⟩) :=
    hm (by simp only [Fin.le_def]; omega)
  let v : Fin (r.val - l.val) → ℝ := fun j => c (u ⟨l.val + j.val + 1, by omega⟩)
  -- The restricted clamped coordinates are bounded and monotone.
  have hv : v ∈ jumpSimplex (r.val - l.val)
      ⟨(c (u ⟨l.val, by omega⟩), c (u ⟨r.val + 1, by omega⟩)), h⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j; exact hm (by simp only [Fin.le_def]; omega)
    · intro j; exact hm (by simp only [Fin.le_def]; have := j.isLt; omega)
    · intro i j hij; exact hm (by simp only [Fin.le_def] at *; omega)
  let δ : jumpSimplex (r.val - l.val) ⟨(c (u ⟨l.val, by omega⟩), c (u ⟨r.val + 1, by omega⟩)),
    h⟩ := ⟨v, hv⟩
  refine ⟨h, δ, fun _ => rfl, ?_⟩
  -- Each extended slice coordinate is the corresponding ambient clamped time.
  have he (i : Fin (r.val - l.val + 2)) :
      Simplex.withEndpoints (r.val - l.val) (c (u ⟨l.val, by omega⟩))
        (c (u ⟨r.val + 1, by omega⟩)) δ.val i =
        c (u ⟨l.val + i.val, by omega⟩) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last,
          Fin.val_succ, Fin.val_last]
        congr 2
        apply Fin.ext
        simp only
        omega
      · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
          Fin.val_succ, Fin.val_castSucc, δ, v, Nat.add_assoc]
  -- The checked clamp identity converts every time-clamped increment.
  unfold pathLength
  apply Finset.sum_congr rfl
  intro j _
  rw [he j.succ, he j.castSucc]
  dsimp only [rowSlice, c]
  symm
  apply clamp_increment _ a b _ _ hab
  exact extended_monotone γ (by simp only [Fin.le_def]; omega)

/-- DOV T:airy-lp, Step 3 E:Xk: the clipped row sum is bounded by actual
last passage between the clamped entry and exit, using
`lastPassage_attained_ordinary`. -/
theorem sameBox_le_lastPassage {N : ℕ} (f : RowProfiles N) (xy : TimeInterval)
    (γ : jumpSimplex N xy) (l r : Fin (N + 1)) (hlr : l ≤ r)
    (a b : ℝ) (hab : a ≤ b) :
    let u := Simplex.withEndpoints N xy.val.1 xy.val.2 γ.val
    let c := fun t : ℝ => min b (max a t)
    ∃ h : c (u ⟨l.val, by omega⟩) ≤ c (u ⟨r.val + 1, by omega⟩),
      (∑ j : Fin (r.val - l.val + 1),
        (f ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
          (min (u ⟨l.val + j.val + 1, by omega⟩)
            (max (u ⟨l.val + j.val, by omega⟩) b)) -
         f ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
          (min (u ⟨l.val + j.val + 1, by omega⟩)
            (max (u ⟨l.val + j.val, by omega⟩) a)))) ≤
        lastPassage (rowSlice f l r hlr)
          ⟨(c (u ⟨l.val, by omega⟩), c (u ⟨r.val + 1, by omega⟩)), h⟩ := by
  -- The literal slice realizes the clipped sum.
  obtain ⟨h, δ, _, hlength⟩ := sameBox_path f xy γ l r hlr a b hab
  refine ⟨h, ?_⟩
  -- The attained last-passage maximum dominates this particular slice.
  obtain ⟨τ, hτ, hmax⟩ := lastPassage_attained_ordinary (rowSlice f l r hlr) _
  rw [← hlength, ← hτ]
  exact hmax δ

end PathLaws.DL

end
