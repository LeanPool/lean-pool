/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Index0
public import LeanPool.SunFourSquareCubic.A273568Index1
public import LeanPool.SunFourSquareCubic.A273568Index2
public import LeanPool.SunFourSquareCubic.A273568Index3
public import LeanPool.SunFourSquareCubic.A273568Index4
public import LeanPool.SunFourSquareCubic.A273568Index5
public import LeanPool.SunFourSquareCubic.A273568Index6
public import LeanPool.SunFourSquareCubic.A273568Index7
public import LeanPool.SunFourSquareCubic.A273568Index8
public import LeanPool.SunFourSquareCubic.A273568Index9
public import LeanPool.SunFourSquareCubic.A273568WalkProof

/-! # Families -/

@[expose] public section

namespace Sun273568.Mark
open Walk

/-- The representatives and rotation data associated with a modulus family. -/
structure Family where
  /-- The distinguished output direction for the local check. -/
  b : Book
  /-- The states component of the family data. -/
  states : List Component
  /-- The index component of the family data. -/
  index : Index
  /-- The sub component of the family data. -/
  sub : ∀ g ∈ states, g ∈ catalog
  /-- The ok component of the family data. -/
  ok : states.all (valid b) = true
  /-- The idx component of the family data. -/
  idx : states.all (both b index) = true

/-- The representative and rotation tables for arithmetic family 0. -/
def set0 : Family := ⟨book0, family0,table0,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (hg))))))))),ok0,both0⟩

/-- The representative and rotation tables for arithmetic family 1. -/
def set1 : Family := ⟨book1, family1,table1,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hg)))))))),ok1,both1⟩

/-- The representative and rotation tables for arithmetic family 2. -/
def set2 : Family := ⟨book2, family2,table2,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hg))))))),ok2,both2⟩

/-- The representative and rotation tables for arithmetic family 3. -/
def set3 : Family := ⟨book3, family3,table3,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hg)))))),ok3,both3⟩

/-- The representative and rotation tables for arithmetic family 4. -/
def set4 : Family := ⟨book4, family4,table4,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inr hg))))),ok4,both4⟩

/-- The representative and rotation tables for arithmetic family 5. -/
def set5 : Family := ⟨book5, family5,table5,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr hg)))),ok5,both5⟩

/-- The representative and rotation tables for arithmetic family 6. -/
def set6 : Family := ⟨book6, family6,table6,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inl (.inr hg))),ok6,both6⟩

/-- The representative and rotation tables for arithmetic family 7. -/
def set7 : Family := ⟨book7, family7,table7,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inl (.inr hg)),ok7,both7⟩

/-- The representative and rotation tables for arithmetic family 8. -/
def set8 : Family := ⟨book8, family8,table8,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inl (.inr hg),ok8,both8⟩

/-- The representative and rotation tables for arithmetic family 9. -/
def set9 : Family := ⟨book9, family9,table9,by
  intro g hg
  simp only [catalog,List.mem_append]
  exact .inr hg,ok9,both9⟩

/-- The all families data for the families construction. -/
def allFamilies := [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9]

/-- The listed data for the families construction. -/
def Listed (F : Family) (k : ℕ) := ∃ g ∈ F.states, ∃ e ∈ g.incoming ++ g.loop, e.src = k

lemma unique (F : Family) (i j : ℕ) (hi : matchesKey F.b F.index i = true) (hj : Listed F j)
    (h : projection (decode F.b i) = projection (decode F.b j)) :
    (decode F.b i).go = (decode F.b j).go := by
  obtain ⟨g,hg,e,he,rfl⟩ := hj
  have ok := List.all_eq_true.mp F.idx g hg
  rw [both,List.all_eq_true] at ok
  have eq := ok e he
  rw [Bool.and_eq_true] at eq
  have t := eq.1
  rw [matchesKey,beq_iff_eq,h] at hi
  rw [matchesKey,beq_iff_eq] at t
  exact hi.symm.trans t

end Sun273568.Mark
