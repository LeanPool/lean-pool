/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Barrier

/-!
# Screening windows

Choose safe cut pairs and show the splice preserves the buffer.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {I : Type*} (p : Fin 42 ↪ I)
/-- Cap a natural path index at the last site index, 41. -/
def ix (n : ℕ) : Fin 42 := ⟨min n 41, by omega⟩
/-- First path index for the left or right buffer. -/
def offset (b : Bool) : ℕ := if b then 21 else 0
/-- Embed the twenty sites used for candidate cuts on the selected side. -/
def side (b : Bool) : Fin 20 ↪ I := ⟨fun i => p (ix (offset b + i.val)),by
  intro i j h
  have hh := congrArg Fin.val (p.injective h)
  cases b <;> simp [ix, offset] at hh <;> omega⟩
/-- Encode a path edge after capping both endpoint heights at one. -/
def letter (s : ℝ) (x : I → ℝ) (e : ℕ) :=
  C185Square.code s (min (x (p (ix e))) 1) (min (x (p (ix (e+1)))) 1)
/-- Read the two twenty-letter buffers flanking the center edge, using capped heights. -/
def buf (s : ℝ) (x : I → ℝ) (b : Bool) (j : Fin 20) := letter p s x (offset b+j.val)
/-- Sites on the path strictly after the left cut and at or before the right cut. -/
def inside (l r : ℕ) (i : I) : Prop := ∃ j : Fin 42, p j=i ∧ l<j.val ∧ j.val≤r
private theorem inside_ix {e l r : ℕ} (he : e ≤ 41) :
    inside p l r (p (ix e)) ↔ l<e ∧ e≤r := by
  simp [inside,p.injective.eq_iff,ix,Nat.min_eq_left he]
/-- The global edge index of a candidate cut in the selected buffer. -/
def cut (b : Bool) (j : Fin 10) := offset b + 2*j.val
/-- The candidate cuts on the selected side that are safe in both replicas. -/
def ok (s : ℝ) (z : Pair I) (b : Bool) : Set (Fin 10) := {j | safe (side p b) s z j}
/-- Choose a cut from a nonempty set of candidates, returning none for the empty set. -/
def chosen (S : Set (Fin 10)) : Option (Fin 10) := by
  classical exact if h : S.Nonempty then some h.choose else none
theorem chosen_spec {S : Set (Fin 10)} {j} (h : chosen S = some j) : j ∈ S := by
  classical
  by_cases hs : S.Nonempty
  · have e : hs.choose = j := Option.some.inj (by simpa [chosen,hs] using h)
    exact e ▸ hs.choose_spec
  · simp [chosen,hs] at h
/-- Replica pairs for which the two chosen safe cuts have the given indices. -/
def piece (s : ℝ) (t : Fin 10 × Fin 10) : Set (Pair I) := {z |
  chosen (ok p s z false) = some t.1 ∧ chosen (ok p s z true) = some t.2}
/-- Swap replicas on the path sites between the specified pair of cuts. -/
def changePair (t : Fin 10 × Fin 10) (z : Pair I) : Pair I := by
  classical exact splice (inside p (cut false t.1) (cut true t.2)) z
private theorem good_zero {s a b : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) (ha : s ≤ a) (hb : s ≤ b) :
    C185Square.code s (min a 1) (min b 1) = 0 := by
  have aa : s * min b 1 ≤ min a 1 :=
    (mul_le_of_le_one_right hs (min_le_right ..)).trans (le_min ha h1)
  have bb : s * min a 1 ≤ min b 1 :=
    (mul_le_of_le_one_right hs (min_le_right ..)).trans (le_min hb h1)
  simp [C185Square.code,not_lt.mpr aa,not_lt.mpr bb]
theorem piece_stays (s : ℝ) (t : Fin 10 × Fin 10) (z : Pair I) (hz : z ∈ piece p s t) :
    changePair p t z ∈ piece p s t := by
  classical
  have same (b : Bool) : ok p s (changePair p t z) b = ok p s z b := by
    ext j
    apply forall_congr'; intro e
    change (_ ≤ (if _ then _ else _) ∧ _ ≤ (if _ then _ else _)) ↔ _
    split_ifs <;> tauto
  exact ⟨(congrArg chosen (same false)).trans hz.1,(congrArg chosen (same true)).trans hz.2⟩

theorem unchanged_buffer {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1)
    (t : Fin 10 × Fin 10) (z : Pair I) (hz : z ∈ piece p s t)
    (eqb : buf p s z.1 = buf p s z.2) :
    buf p s (changePair p t z).1 = buf p s z.1 ∧ buf p s (changePair p t z).2 = buf p s z.2 := by
  classical
  let l := cut false t.1
  let r := cut true t.2
  let D := inside p l r
  have atCut (b : Bool) (j : Fin 10) (hj : safe (side p b) s z j) :
      ∀ k : Bool, s ≤ z.1 (p (ix (cut b j + if k then 1 else 0))) ∧
        s ≤ z.2 (p (ix (cut b j + if k then 1 else 0))) := by
    intro k
    have h := hj k
    change s ≤ z.1 (p (ix (offset b + (2 * j.val + _)))) ∧
      s ≤ z.2 (p (ix (offset b + (2 * j.val + _)))) at h
    simpa only [cut,Nat.add_assoc] using h
  have Hl := atCut false t.1 (chosen_spec hz.1)
  have Hr := atCut true t.2 (chosen_spec hz.2)
  have one (b : Bool) (j : Fin 20) :
      buf p s (changePair p t z).1 b j = buf p s z.1 b j ∧
      buf p s (changePair p t z).2 b j = buf p s z.2 b j := by
    let e := offset b + j.val
    have he : e+1 ≤ 41 := by cases b <;> simp [e,offset] <;> omega
    have eq := congrFun (congrFun eqb b) j
    change letter p s z.1 e = letter p s z.2 e at eq
    change letter p s (changePair p t z).1 e = letter p s z.1 e ∧
      letter p s (changePair p t z).2 e = letter p s z.2 e
    have splitcase (h : D (p (ix e)) ↔ D (p (ix (e+1)) )) :
        letter p s (changePair p t z).1 e = letter p s z.1 e ∧
          letter p s (changePair p t z).2 e = letter p s z.2 e := by
      by_cases hh : D (p (ix e))
      · have hh' := h.mp hh
        dsimp only [D,l,r] at hh hh'
        simpa only [letter,changePair,splice,hh,hh',↓reduceIte] using And.intro eq.symm eq
      · have hh' := mt h.mpr hh
        dsimp only [D,l,r] at hh hh'
        simp [letter,changePair,splice,hh,hh']
    by_cases H : e=l ∨ e=r
    · have high (k : Bool) : s ≤ z.1 (p (ix (e + if k then 1 else 0))) ∧
          s ≤ z.2 (p (ix (e + if k then 1 else 0))) := by
        rcases H with h | h <;> rw [h]
        · exact Hl k
        · exact Hr k
      have h0 := high false
      have h' := high true
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0 h'
      simp only [letter,changePair,splice]
      split_ifs <;> simp only [good_zero hs h1 h0.1 h'.1,good_zero hs h1 h0.1 h'.2,
        good_zero hs h1 h0.2 h'.1,good_zero hs h1 h0.2 h'.2,and_self]
    · apply splitcase
      change inside p l r _ ↔ inside p l r _
      rw [inside_ix p (by omega : e≤41),inside_ix p he]; omega
  exact ⟨funext fun b => funext fun j => (one b j).1,funext fun b => funext fun j => (one b j).2⟩

end C185Screen
