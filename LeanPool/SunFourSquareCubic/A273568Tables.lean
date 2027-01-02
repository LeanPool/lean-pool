/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568OddGrid
public import LeanPool.SunFourSquareCubic.A273568TwinsProof

/-! # Tables -/

@[expose] public section

namespace Sun273568.OddGrid
open Mark Walk Geo Twins
open Sun273568.Field


/-- Perpendicularity tests at the primes dividing H. -/
def Incident (F : Family) (z : Vec) (a : Label) : Prop :=
  (∀ u ∈ a.lines, u.1 ∣ dot u.2 z) ∧
    (F.b.p : ℤ) ∣ dot a.back z ∧ (F.b.p : ℤ) ∣ dot a.go z

lemma line_div {F : Family} {H : ℤ} {v : Vec} {a : Label}
    (dh : Denom F H) (ha : Candidate F v a) (u : ℤ × Vec) (hu : u ∈ a.lines) :
    u.1 ∣ H := by
  rcases ha.2.2 with ⟨_,h,_⟩|⟨i,_,he⟩
  · rw [h,firstLines,List.mem_flatMap] at hu
    obtain ⟨e,he,hu⟩ := hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    exact dh.2.2.2.2 e he
  · have hl := congrArg (fun p => p.2.1) he
    change a.lines = F.b.other.flatMap (unpackLine (i / (F.b.p + 1))) at hl
    rw [hl,List.mem_flatMap] at hu
    obtain ⟨⟨p,s,k,d⟩,he,hu⟩ := hu
    have hp := dh.2.2.2.2 _ he
    simp only [unpackLine] at hu
    split at hu <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    · subst u; exact hp
    · rcases hu with rfl|rfl <;> exact hp

lemma pick_cut {F : Family} {H : ℤ} (dh : Denom F H) (v : Vec) :
    firstLines (cut H v) F = firstLines v F := by
  unfold firstLines
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  have e : hits a.1 (cut H v) a.2.2.2 = hits a.1 v a.2.2.2 := by
    unfold hits
    congr 1
    funext d
    have eq := (cut_right H d v).of_dvd (dh.2.2.2.2 a ha)
    unfold Int.ModEq at eq
    rw [eq]
  unfold chooseOther
  rw [e]

lemma reduce {F : Family} {H t : ℤ} {v : Vec} {a : Label}
    (dh : Denom F H) (ha : Candidate F v a) (h : Full F.b.p t a v) :
    Candidate F (cut H v) a ∧ Incident F (cut H v) a := by
  constructor
  · unfold Candidate at *
    rwa [pick_cut dh]
  · exact ⟨fun u hu => ((cut_right H u.2 v).of_dvd (line_div dh ha u hu)).dvd_iff.mpr
        (h.1.2.2.1 u hu),
      ((cut_right H a.back v).of_dvd dh.2.2.2.1).dvd_iff.mpr h.1.2.2.2,
      ((cut_right H a.go v).of_dvd dh.2.2.2.1).dvd_iff.mpr h.2⟩

/-- The modulus data for the tables construction. -/
def modulus (F : Family) : ℤ :=
  F.b.p * ((F.b.other.map (fun a => (a.1 : ℤ))).prod)

/-- Check the check modulus condition in the tables reduction. -/
def checkModulus (F : Family) : Bool :=
  let H := modulus F
  decide (0 < H) && decide (H ≤ 10005) && H.natAbs.gcd 2 == 1 &&
    H.natAbs.gcd 11 == 1 && decide ((F.b.p : ℤ) ∣ H) &&
    F.b.other.all (fun a => decide ((a.1 : ℤ) ∣ H))

theorem modulus_ok (F : Family) (hf : F ∈ allFamilies) :
    Denom F (modulus F) ∧ modulus F ≤ 10005 := by
  have h : checkModulus F = true := by
    simp only [allFamilies,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  simp only [checkModulus,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hpos,hmax⟩,h2⟩,h11⟩,hp⟩,ho⟩ := h
  exact ⟨⟨hpos,(Mark.cop (q:=modulus F) (p:=2) h2).symm,
    (Mark.cop (q:=modulus F) (p:=11) h11).symm,hp,ho⟩,hmax⟩

/-- No m, n, or unbounded norm occurs in the odd search obligation.
    For each family one can take H to be the product of its primes. -/
def OddTables : Prop :=
  ∀ F ∈ allFamilies, let H := modulus F;
    ∀ z : Vec, Admitted F H z → ∀ a : Label, Candidate F z a → Incident F z a →
      Retained F a ∨ Rejected F H a.x z

theorem cover (tabs : OddTables) : UnsignedCoverage := by
  intro F hf m N hr _ hn ht _ _ bad v hv a ha full
  have dh := (modulus_ok F hf).1
  have tab := tabs F hf
  obtain ⟨hz,hi⟩ := reduce dh ha full
  rcases tab _ (cut_admitted dh hr hv.1) a hz hi with ok|reject
  · exact ok
  exact (bad (sound dh hr (by omega) ht reject v hv.1 full.1.2.1 full.1.1 rfl)).elim

theorem conditional (even : Grid.RotationTables) (odd : OddTables) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Twins.conditional even (cover odd)

end Sun273568.OddGrid
