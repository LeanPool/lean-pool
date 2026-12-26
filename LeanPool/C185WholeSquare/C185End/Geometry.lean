/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Physical

/-!
# Geometry in end
-/

@[expose] public section
open MeasureTheory Set C185Screen
noncomputable section
namespace C185End
variable {k : ℕ} {I : Type*} (p : Fin (k + 22) ↪ I)
/-- Edge indices of a terminal segment with k edges before the omission and twenty after it. -/
abbrev E (k : ℕ) := Fin (k+21)
/-- The omitted edge at position k of the terminal segment. -/
def central (k : ℕ) : E k := ⟨k, by omega⟩
/-- The terminal segment edge indices other than the omitted edge. -/
abbrev Buf (k : ℕ) := {e : E k // e ≠ central k}
/-- The ternary edge code after capping each of the two adjacent site heights at one. -/
def loc (s : ℝ) (x : I → ℝ) (e : E k) : Fin 3 :=
  C185Square.code s (min (x (p e.castSucc)) 1) (min (x (p e.succ)) 1)
/-- The capped ternary word on the terminal segment with the omitted edge removed. -/
def dataW (s : ℝ) (x : I → ℝ) (e : Buf k) := loc p s x e.val
/-- The twenty consecutive sites just beyond the left endpoint of the omitted edge. -/
def bank : Fin 20 ↪ I := ⟨fun i => p ⟨k+1+i.val,by omega⟩,by
  intro i j eq; apply Fin.ext; have h := congrArg Fin.val (p.injective eq); dsimp at h; omega⟩
/-- Select a candidate cut whose two endpoints are at least s in both height samples. -/
def pick (s : ℝ) (z : Pair I) := chosen {j | safe (bank p) s z j}
/-- Pairs of height samples for which the safe-cut selection returns t. -/
def event (s : ℝ) (t : Fin 10) : Set (Pair I) := {z | pick p s z = some t}
/-- Position of the first vertex of candidate cut t in the terminal path. -/
def border (k : ℕ) (t : Fin 10) := k+1+2*t.val
/-- Sites on the terminal path up to and including the first vertex of candidate cut t. -/
def zone (t : Fin 10) (i : I) := ∃ j : Fin (k+22), p j=i ∧ j.val ≤ border k t
/-- Exchange the terminal prefix heights between the two samples through candidate cut t. -/
def swap (t : Fin 10) (z : Pair I) : Pair I := by classical exact splice (zone p t) z
/-- Sites outside the terminal path, together with the last vertex of the path. -/
def protect (i : I) := ∀ j : Fin (k+22), p j=i → j.val=k+21
/-- The exterior statistic is determined by the sites outside the path and its last vertex. -/
def freeExt {V : Type*} (v : (I → ℝ) → V) := ∀ x y, (∀ i, protect p i → x i=y i) → v x=v y
private theorem zone_at (t : Fin 10) (j : Fin (k + 22)) : zone p t (p j) ↔ j.val ≤ border k t := by
  simp [zone,p.injective.eq_iff]
theorem event_stays (s : ℝ) (t : Fin 10) (z : Pair I) (hz : z ∈ event p s t) :
    swap p t z ∈ event p s t := by
  classical
  have eq : {j | safe (bank p) s (swap p t z) j} = {j | safe (bank p) s z j} := by
    ext j; apply forall_congr'; intro e
    change (_ ≤ (if _ then _ else _) ∧ _ ≤ (if _ then _ else _)) ↔ _
    split_ifs <;> tauto
  exact (congrArg chosen eq).trans hz
theorem exterior_fixed {V : Type*} (v : (I → ℝ) → V) (he : freeExt p v) (t : Fin 10) (z : Pair I) :
    v (swap p t z).1 = v z.1 := by
  classical
  apply he; intro i hi
  have no : ¬ zone p t i := by rintro ⟨j,hj,h⟩; have := hi j hj; dsimp [border] at h; omega
  simp [swap,splice,no]
theorem center_swaps (s : ℝ) (t : Fin 10) (z : Pair I) :
    loc p s (swap p t z).1 (central k) = loc p s z.2 (central k) := by
  classical
  have h : zone p t (p (central k).castSucc) := (zone_at p t _).mpr (by
    simp [central, border]
    omega)
  have h' : zone p t (p (central k).succ) := (zone_at p t _).mpr (by simp [central,border])
  simp [loc,swap,splice,h,h']
private theorem inactive {s a b : ℝ} (hs : 0 ≤ s) (hm : s ≤ 1) (ha : s ≤ a) (hb : s ≤ b) :
    C185Square.code s (min a 1) (min b 1) = 0 := by
  have u := (mul_le_of_le_one_right hs (min_le_right b 1)).trans (le_min ha hm)
  have v := (mul_le_of_le_one_right hs (min_le_right a 1)).trans (le_min hb hm)
  simp [C185Square.code,not_lt.mpr u,not_lt.mpr v]
theorem buffer_preserved {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ 1) (t : Fin 10) (z : Pair I)
    (hz : z ∈ event p s t) (he : dataW p s z.1 = dataW p s z.2) :
    dataW p s (swap p t z).1 = dataW p s z.1 ∧ dataW p s (swap p t z).2 = dataW p s z.2 := by
  classical
  have step (e : Buf k) : dataW p s (swap p t z).1 e = dataW p s z.1 e ∧
      dataW p s (swap p t z).2 e = dataW p s z.2 e := by
    let a := e.val.castSucc
    let b := e.val.succ
    have eq : loc p s z.1 e.val = loc p s z.2 e.val := congrFun he e
    rcases lt_trichotomy e.val.val (border k t) with h|h|h
    · have A := (zone_at p t a).mpr (show a.val ≤ border k t by dsimp [a]; omega)
      have B := (zone_at p t b).mpr (show b.val ≤ border k t by dsimp [b]; omega)
      dsimp only [a,b] at A B
      simpa only [dataW,loc,swap,splice,A,B,↓reduceIte] using And.intro eq.symm eq
    · have ok : safe (bank p) s z t := chosen_spec hz
      have ax : bank p (endpt t false) = p a := by
        unfold bank
        apply congrArg p
        apply Fin.ext
        simp [endpt,a,border] at h ⊢
        omega
      have bx : bank p (endpt t true) = p b := by
        unfold bank
        apply congrArg p
        apply Fin.ext
        simp [endpt,b,border] at h ⊢
        omega
      have ha := ok false; have hb := ok true; rw [ax] at ha; rw [bx] at hb
      dsimp only [a,b] at ha hb
      simp only [dataW,loc,swap,splice]; split_ifs <;>
        simp only [inactive hs hm ha.1 hb.1,inactive hs hm ha.2 hb.1,inactive hs hm ha.1 hb.2,
          inactive hs hm ha.2 hb.2,and_self]
    · have A : ¬zone p t (p a) := fun ha => (not_le.mpr h) ((zone_at p t a).mp ha)
      have B : ¬zone p t (p b) := by
        intro hb
        have := (zone_at p t b).mp hb
        dsimp [b] at this
        omega
      dsimp only [a,b] at A B
      simp [dataW,loc,swap,splice,A,B]
  exact ⟨funext fun e => (step e).1,funext fun e => (step e).2⟩
end C185End
