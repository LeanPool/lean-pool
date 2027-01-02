/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.NewMember

/-!
# Adjoining a harmonic to an independent family without triple intersections
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian
open ForgetDB.Harmonics.Signed.Gichev
variable {ι : Type} [Finite ι] {d : ι → ℕ} {p q : ι → Form} {f : ι → V}
    {n : ℕ} {s : Finset ι} {i j k : ι}

/-- Indices in the selected family whose prescribed degree is `n`. -/
def block (d : ι → ℕ) (s : Finset ι) (n : ℕ) := { j | j ∈ s ∧ d j = n }
/-- The degree-`n` multiplicity fits in the dimension of the harmonic space. -/
def room (d : ι → ℕ) (n : ℕ) := { i | d i = n }.ncard ≤ 2 * n + 1

/-- Each degree block with enough room is linearly independent. -/
def Free (d : ι → ℕ) (p : ι → Form) (s : Finset ι) :=
  ∀ n, room d n → LinearIndepOn ℝ p (block d s n)

/-- No three distinct members of the selected family vanish at the same sphere point. -/
def NoTriple (p : ι → Form) (s : Finset ι) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
    ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0

lemma to_avoid (d : ι → ℕ) (p : ι → Form) (hi : i ∉ s) :
    ∃ A : Set Form, A.Finite ∧ A.ncard < 2 * d i + 1 ∧
        (room d (d i) → A = p '' (block d s (d i))) := by
  by_cases h : room d (d i)
  · have hs : block d s (d i) ⊂ { j | d j = d i } :=
      ⟨fun _ h => h.2, fun e => hi (e (show i ∈ { j | d j = d i } from rfl)).1⟩
    exact ⟨_, (Set.toFinite _).image p, lt_of_le_of_lt Set.ncard_image_le
      (lt_of_lt_of_le (Set.ncard_lt_ncard hs) h), fun _ => rfl⟩
  exact ⟨∅, Set.finite_empty, by simp, fun e => (h e).elim⟩

omit [Finite ι] in
lemma add_free [DecidableEq ι] (hi : i ∉ s) (h : Free d p s) (eq : ∀ j, j ≠ i → q j = p j)
    (out : room d (d i) → q i ∉ Submodule.span ℝ (p '' block d s (d i))) :
    Free d q (insert i s) := by
  intro n hn
  have E : Set.EqOn q p (block d s n) := fun j hj => eq j (fun he => hi (he ▸ hj.1))
  have L := (h n hn).congr E.symm
  by_cases e : d i = n
  · subst n
    have B : block d (insert i s) (d i) = insert i (block d s (d i)) := by
      ext j; simp only [block, Set.mem_ofPred, mem_insert, Set.mem_insert_iff]; aesop
    rw [B]
    apply L.insert
    rw [Set.image_congr E]
    exact out hn
  rw [show block d (insert i s) n = block d s n by
    ext j; simp only [block, Set.mem_ofPred, mem_insert];aesop]
  exact L

omit [Finite ι] in
lemma add_clean [DecidableEq ι] (hi : i ∉ s) (h : NoTriple p s) (eq : ∀ j, j ≠ i → q j = p j)
    (out : ∀ j k, j ≠ k → ∀ z, value (p j) z = 0 → value (p k) z = 0 → value (q i) z ≠ 0) :
    NoTriple q (insert i s) := by
  intro a ha b hb c hc ab ac bc z ra rb rc
  have E (j) (hj : j ∈ s) (v : value (q j) z = 0) : value (p j) z = 0 := by
    rwa [eq j (by intro he;exact hi (he ▸ hj))] at v
  by_cases r : a = i
  · subst a
    rw [eq b ab.symm] at rb; rw [eq c ac.symm] at rc
    exact out b c bc z rb rc ra
  by_cases t : b = i
  · subst b
    rw [eq a ab] at ra; rw [eq c bc.symm] at rc
    exact out a c ac z ra rc rb
  by_cases u : c = i
  · subst c
    rw [eq a ac] at ra; rw [eq b bc] at rb
    exact out a b ab z ra rb rc
  have xa := (mem_insert.mp ha).resolve_left r
  have xb := (mem_insert.mp hb).resolve_left t
  have xc := (mem_insert.mp hc).resolve_left u
  exact h a xa b xb c xc ab ac bc z (E a xa ra) (E b xb rb) (E c xc rc)

end SplitRoots.Joint
end
