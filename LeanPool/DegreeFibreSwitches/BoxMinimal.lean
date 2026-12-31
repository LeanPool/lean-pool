/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxMinimalMix

/-!
# Minimum disconnected differences and unused chords

Minimality ranges over all degree fibres of the fixed box. Each invocation
of the shorter-pair property allows a new common background. Only the
endpoints of each short path are specified by these decompositions.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {U R B R₁ R₂ B₁ B₂ : Graph n} {e : Edge n}

/-- Choose a disconnected difference of least full discrepancy within the budget. -/
theorem minimal_of_broken {k : Nat} (h : Broken (Fits c) k) :
    ∃ U R B, Minimal c U R B ∧ R.length + B.length ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lower : ∃ m, m < k ∧ Broken (Fits c) m
    · obtain ⟨m, lt, broke⟩ := lower
      obtain ⟨U, R, B, pair, bound⟩ := ih m lt broke
      exact ⟨U, R, B, pair, Nat.le_trans bound (Nat.le_of_lt lt)⟩
    obtain ⟨X, Y, hx, hy, same, bad, U, R, B, p, q, apart, bound⟩ := h
    have left := (fits_perm p).mp hx
    have right := (fits_perm q).mp hy
    refine ⟨U, R, B, ⟨left, right, ?_, apart, ?_, ?_⟩, bound⟩
    · intro v
      have eq := same v
      rw [deg_perm p, deg_perm q, deg_append, deg_append] at eq
      omega
    · intro path
      exact bad (.trans (.perm hx left p) (.trans path (.perm right hy q.symm)))
    · intro V A D a d eq lt
      apply Classical.byContradiction
      intro miss
      exact lower ⟨A.length + D.length, Nat.lt_of_lt_of_le lt bound,
        broken_of_pair V A D a d eq miss (Nat.le_refl _)⟩

namespace MinMix

/-- Use a common background after reordering both endpoints, then restore the order. -/
theorem route {m : Nat} {X Y : Graph n} (short : Shorter c m)
    (hx : Fits c X) (hy : Fits c Y) (V : Graph n) (s : Same R B)
    (p : X.Perm (V ++ R)) (q : Y.Perm (V ++ B)) (lt : R.length + B.length < m) :
    Reach (Fits c) X Y := by
  have left := (fits_perm p).mp hx
  have right := (fits_perm q).mp hy
  exact .trans (.perm hx left p)
    (.trans (short V R B left right s lt) (.perm right hy q.symm))

private theorem groupPart (U : Graph n) (p : R.Perm (R₁ ++ R₂)) :
    (U ++ R).Perm ((U ++ R₁) ++ R₂) := by
  rw [List.append_assoc]
  exact (List.Perm.refl _).append p

private theorem groupChord (e : Edge n) (U : Graph n) (p : R.Perm (R₁ ++ R₂)) :
    (e :: (U ++ R)).Perm ((U ++ R₁) ++ (e :: R₂)) := by
  apply List.perm_iff_count.mpr
  intro f
  have eq := p.count_eq f
  simp only [List.count_append, List.count_cons] at eq ⊢
  omega

end MinMix
open MinMix

/-- A nonempty balanced subcollection of a minimum difference uses every copy. -/
theorem Minimal.whole (h : Minimal c U R B)
    (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂)) (s : Same R₁ B₁)
    (hn : 0 < R₁.length + B₁.length) : R₂ = [] ∧ B₂ = [] := by
  have t : Same R₂ B₂ := by
    intro v
    have eq := h.same v
    have part := s v
    rw [deg_perm p, deg_perm q, deg_append, deg_append] at eq
    omega
  have lenR := p.length_eq
  have lenB := q.length_eq
  rw [List.length_append] at lenR lenB
  have zero : R₂.length + B₂.length = 0 := by
    apply Classical.byContradiction
    intro rest
    have mid := combine h (swap p) q
    have parts := List.Perm.refl (R₂ ++ B₁)
    exact h.bad (.trans
      (route h.shorter h.left mid (U ++ R₂) s
        (groupPart U (swap p)) (groupPart U parts) (by omega))
      (route h.shorter mid h.right (U ++ B₁) t
        (groupPart U (swap parts)) (groupPart U q) (by omega)))
  exact ⟨by simpa using (show R₂.length = 0 by omega),
    by simpa using (show B₂.length = 0 by omega)⟩

/-- An unused positive-width chord splitting the difference into two shorter
balanced changes is impossible, even when the background saturates that chord. -/
theorem Minimal.chord (h : Minimal c U R B)
    (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂))
    (he : e.1.val < e.2.val) (hc : 0 < c e) (hr : e ∉ R) (hb : e ∉ B)
    (s : Same R₁ (e :: B₁)) (t : Same (e :: R₂) B₂)
    (l : 3 ≤ R₁.length + B₁.length) (r : 3 ≤ R₂.length + B₂.length) : False := by
  have lenR := p.length_eq
  have lenB := q.length_eq
  rw [List.length_append] at lenR lenB
  have first : R₁.length + (e :: B₁).length < R.length + B.length := by
    rw [List.length_cons]
    omega
  have second : (e :: R₂).length + B₂.length < R.length + B.length := by
    rw [List.length_cons]
    omega
  by_cases room : U.count e < c e
  · -- There is room to insert one chord copy before removing it again.
    have mid := push h (swap p) q he hr hb room
    have parts := List.Perm.refl (R₂ ++ B₁)
    exact h.bad (.trans
      (route h.shorter h.left mid (U ++ R₂) s
        (groupPart U (swap p)) (groupChord e U parts) first)
      (route h.shorter mid h.right (U ++ B₁) t
        (groupChord e U (swap parts)) (groupPart U q) second))
  · -- At capacity remove an existing background copy first.
    have back := MinMix.take hc room
    let V := U.erase e
    have perm : (U ++ (R₁ ++ B₂)).Perm ([e] ++ (V ++ (R₁ ++ B₂))) :=
      back.append (List.Perm.refl _)
    have mid : Fits c (V ++ (R₁ ++ B₂)) :=
      fits_right ((fits_perm perm).mp (combine h p (swap q)))
    have parts := List.Perm.refl (R₁ ++ B₂)
    exact h.bad (.trans
      (route h.shorter h.left mid (V ++ R₁) t
        ((back.append (List.Perm.refl R)).trans (groupChord e V p))
        (groupPart V parts) second)
      (route h.shorter mid h.right (V ++ B₂) s
        (groupPart V (swap parts))
        ((back.append (List.Perm.refl B)).trans (groupChord e V (swap q))) first))

end DegreeBox
end
