/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoUpperDef
public import LeanPool.DegreeFibreSwitches.BoxMinimalMix

/-!
# Transport and concatenation at a fixed switch budget

The coordinate and permutation lemmas adapt BoxMinimalMix and BoxMinimal
from the companion work on the first disconnected layer. There is no
minimality assumption on the endpoints of a partial path.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {X Y Z A B U V R R₁ R₂ B₁ B₂ : Graph n}
  {e : Edge n} {i j m : Nat} {P : Graph n → Prop}

/-- Reverse a path at unchanged cost. -/
theorem Path.symm (h : Path P X Y m) : Path P Y X m := by
  induction h with
  | perm hx hy eq => exact .perm hy hx eq.symm
  | step hx hy sw => exact .step hy hx (switch_symm sw)
  | trans _ _ ih1 ih2 =>
    rw [Nat.add_comm]
    exact ih2.trans ih1

/-- Change either ordering of copies at zero cost. -/
theorem Path.reorder (h : Path P X Y m) (hx : P A) (hy : P B)
    (a : A.Perm X) (b : B.Perm Y) : Path P A B m := by
  have states : P X ∧ P Y := by
    clear hx hy a b
    induction h with
    | perm x y _ | step x y _ => exact ⟨x, y⟩
    | trans _ _ l r => exact ⟨l.1, r.2⟩
  have t := (Path.perm hx states.1 a).trans (h.trans (Path.perm states.2 hy b.symm))
  simpa only [Nat.zero_add, Nat.add_zero] using t

namespace Upper

theorem route (ih : Below c m) (hx : Fits c X) (hy : Fits c Y)
    (p : X.Perm (V ++ R)) (q : Y.Perm (V ++ B))
    (apart : Apart R B) (one : One R B) (lt : R.length + B.length < m) :
    Fast c X Y (R.length + B.length) := by
  have l := (fits_perm p).mp hx
  have r := (fits_perm q).mp hy
  obtain ⟨k, h, bound⟩ := ih V R B l r apart one lt
  exact ⟨k, h.reorder hx hy p q, bound⟩

theorem join (l : Fast c X Z i) (r : Fast c Z Y j) (h : i + j ≤ m + 2) :
    Fast c X Y m := by
  obtain ⟨s, a, le⟩ := l
  obtain ⟨t, b, re⟩ := r
  exact ⟨s + t, a.trans b, by omega⟩

theorem Gap.reorder (h : Gap c U R B) (p : R.Perm R₁) (q : B.Perm B₁) :
    Gap c U R₁ B₁ := by
  have a := (List.Perm.refl U).append p
  have b := (List.Perm.refl U).append q
  refine ⟨(fits_perm a).mp h.left, (fits_perm b).mp h.right, ?_, ?_, ?_⟩
  · exact fun e hr hb => h.apart e (p.mem_iff.mpr hr) (q.mem_iff.mpr hb)
  · rintro ⟨k, path, bound⟩
    apply h.bad
    exact ⟨k, path.reorder h.left h.right a b, by rw [p.length_eq, q.length_eq]; exact bound⟩
  · rw [← p.length_eq, ← q.length_eq]
    exact h.shorter

theorem Gap.flip (h : Gap c U R B) : Gap c U B R := by
  refine ⟨h.right, h.left, apart_symm h.apart, ?_, ?_⟩
  · rintro ⟨k, path, bound⟩
    exact h.bad ⟨k, path.symm, by omega⟩
  · rw [Nat.add_comm]
    exact h.shorter

/-- Any independent choice of a red part and a blue part stays within the box. -/
theorem mix (left : Fits c (U ++ R)) (right : Fits c (U ++ B))
    (apart : Apart R B) (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂)) :
    Fits c (U ++ (R₁ ++ B₁)) := by
  have red (f : Edge n) (hf : f ∈ R₁) : f ∈ R :=
    p.mem_iff.mpr (List.mem_append.mpr (.inl hf))
  have blue (f : Edge n) (hf : f ∈ B₁) : f ∈ B :=
    q.mem_iff.mpr (List.mem_append.mpr (.inl hf))
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with base | either
    · exact left.1 f (List.mem_append.mpr (.inl base))
    rcases List.mem_append.mp either with r | b
    · exact left.1 f (List.mem_append.mpr (.inr (red f r)))
    · exact right.1 f (List.mem_append.mpr (.inr (blue f b)))
  · intro f
    by_cases r : f ∈ R₁
    · have none : f ∉ B₁ := fun b => apart f (red f r) (blue f b)
      have bound := left.2 f
      rw [List.count_append, p.count_eq f, List.count_append] at bound
      rw [List.count_append, List.count_append, List.count_eq_zero.mpr none]
      omega
    · have bound := right.2 f
      rw [List.count_append, q.count_eq f, List.count_append] at bound
      rw [List.count_append, List.count_append, List.count_eq_zero.mpr r]
      omega

/-- If the chord has a spare unit, add it to the mixed state. -/
theorem push (left : Fits c (U ++ R)) (right : Fits c (U ++ B))
    (apart : Apart R B) (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂))
    (he : e.1.val < e.2.val) (hr : e ∉ R) (hb : e ∉ B) (room : U.count e < c e) :
    Fits c (e :: (U ++ (R₁ ++ B₁))) := by
  have mix := mix left right apart p q
  have r : e ∉ R₁ := fun m => hr (p.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  have b : e ∉ B₁ := fun m => hb (q.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | tail
    · exact he
    · exact mix.1 f tail
  · intro f
    by_cases eq : e = f
    · subst f
      simp only [List.count_cons, List.count_append, List.count_eq_zero.mpr r,
        List.count_eq_zero.mpr b, beq_self_eq_true, ite_true]
      omega
    · simpa [List.count_cons, eq] using mix.2 f

theorem groupPart (U : Graph n) (p : R.Perm (R₁ ++ R₂)) :
    (U ++ R).Perm ((U ++ R₁) ++ R₂) := by
  rw [List.append_assoc]
  exact (List.Perm.refl _).append p

theorem groupChord (e : Edge n) (U : Graph n) (p : R.Perm (R₁ ++ R₂)) :
    (e :: (U ++ R)).Perm ((U ++ R₁) ++ (e :: R₂)) := by
  apply List.perm_iff_count.mpr
  intro f
  have eq := p.count_eq f
  simp only [List.count_append, List.count_cons] at eq ⊢
  omega

end Upper
end DegreeBox
