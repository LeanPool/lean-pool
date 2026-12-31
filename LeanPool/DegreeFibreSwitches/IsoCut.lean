/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoRoute
public import LeanPool.DegreeFibreSwitches.BoxMinimalMix

/-!
# Two cuts of a walk exceeding its path budget

The intermediate states follow BoxMinimal.lean, lines 87–93 and 113–136.
Each shorter route now requires a single alternating walk and disjoint
colours. The path lengths charge the temporary chord only once per arc.
-/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n} {U R B R₁ R₂ B₁ B₂ : Graph n} {e : Edge n}

private theorem positive_size (h : One R B) : 0 < R.length + B.length := by
  obtain ⟨a, w, _, p, q⟩ := h
  rw [p.length_eq, q.length_eq, alt_length, walk_length]
  omega

private theorem apart_part (d : Apart R B) (p : R.Perm (R₁ ++ R₂))
    (q : B.Perm (B₁ ++ B₂)) : Apart R₁ B₁ :=
  fun f hr hb => d f (p.mem_iff.mpr (List.mem_append_left _ hr))
    (q.mem_iff.mpr (List.mem_append_left _ hb))

/-- An even return would give two shorter walks whose budgets already suffice. -/
theorem Gap.evenCut (h : Gap c U R B)
    (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂))
    (s : One R₁ B₁) (t : One R₂ B₂) : False := by
  have lenR := p.length_eq
  have lenB := q.length_eq
  rw [List.length_append] at lenR lenB
  have pos₁ := positive_size s
  have pos₂ := positive_size t
  have d₁ := apart_part h.apart p q
  have d₂ := apart_part h.apart (MinMix.swap p) (MinMix.swap q)
  have mid := mix h.left h.right h.apart (MinMix.swap p) q
  have parts := List.Perm.refl (R₂ ++ B₁)
  exact h.bad (join
    (route h.shorter h.left mid (groupPart U (MinMix.swap p)) (groupPart U parts)
      d₁ s (by omega))
    (route h.shorter mid h.right (groupPart U (MinMix.swap parts)) (groupPart U q)
      d₂ t (by omega))
    (by omega))

/-- Close both odd arcs by a fresh chord. If it is full in the background,
remove a copy first. Otherwise insert one first. Both orders fit the budget. -/
theorem Gap.chord (h : Gap c U R B)
    (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂))
    (he : e.1.val < e.2.val) (hc : 0 < c e) (hr : e ∉ R) (hb : e ∉ B)
    (s : One R₁ (e :: B₁)) (t : One (e :: R₂) B₂)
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
  have d₁ : Apart R₁ (e :: B₁) := by
    intro f hf mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hr (p.mem_iff.mpr (List.mem_append_left _ hf))
    · exact apart_part h.apart p q f hf tail
  have d₂ : Apart (e :: R₂) B₂ := by
    intro f mem hf
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hb (q.mem_iff.mpr (List.mem_append_right _ hf))
    · exact apart_part h.apart (MinMix.swap p) (MinMix.swap q) f tail hf
  apply h.bad
  by_cases room : U.count e < c e
  · have mid := push h.left h.right h.apart (MinMix.swap p) q he hr hb room
    have parts := List.Perm.refl (R₂ ++ B₁)
    exact join
      (route h.shorter h.left mid (groupPart U (MinMix.swap p)) (groupChord e U parts)
        d₁ s first)
      (route h.shorter mid h.right (groupChord e U (MinMix.swap parts)) (groupPart U q)
        d₂ t second)
      (by simp only [List.length_cons]; omega)
  · let V := U.erase e
    have back : U.Perm (e :: V) := MinMix.take hc room
    have perm : (U ++ (R₁ ++ B₂)).Perm ([e] ++ (V ++ (R₁ ++ B₂))) :=
      back.append (List.Perm.refl _)
    have mid : Fits c (V ++ (R₁ ++ B₂)) :=
      fits_right ((fits_perm perm).mp (mix h.left h.right h.apart p (MinMix.swap q)))
    have parts := List.Perm.refl (R₁ ++ B₂)
    exact join
      (route h.shorter h.left mid
        ((back.append (List.Perm.refl R)).trans (groupChord e V p))
        (groupPart V parts) d₂ t second)
      (route h.shorter mid h.right (groupPart V (MinMix.swap parts))
        ((back.append (List.Perm.refl B)).trans (groupChord e V (MinMix.swap q)))
        d₁ s first)
      (by simp only [List.length_cons]; omega)

end DegreeBox.Upper
