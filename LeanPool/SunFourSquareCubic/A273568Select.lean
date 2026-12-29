/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Supply
public import LeanPool.SunFourSquareCubic.A273568Static
public import LeanPool.SunFourSquareCubic.A273568Field3
public import LeanPool.SunFourSquareCubic.A273568Field5
public import LeanPool.SunFourSquareCubic.A273568Field17
public import LeanPool.SunFourSquareCubic.A273568Field19
public import LeanPool.SunFourSquareCubic.A273568Field23
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Select -/

@[expose] public section

namespace Sun273568.Field
open Mark Walk


theorem of_root {p m n N : ℕ} {s : Bool} (h : Root n m p s)
    (he : N + 4 * m ^ 6 = 22 * n) : Available p N s := by
  obtain ⟨j,hj,hne,hr⟩ := h
  refine ⟨j,?_,?_⟩
  · have eq : (N + j ^ 2 + 4 * m ^ 6) % p = (4 * m ^ 6) % p := by
      rwa [add_right_comm,he]
    have hh : N + j ^ 2 + 4 * m ^ 6 ≡ 4 * m ^ 6 [MOD p] := eq
    have hz : N + j ^ 2 ≡ 0 [MOD p] := by
      exact Nat.ModEq.add_right_cancel' (4 * m ^ 6) (by simpa using hh)
    exact_mod_cast (Nat.modEq_zero_iff_dvd.mp hz)
  · intro hs hd
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hne hs)) hj) (Int.natCast_dvd_natCast.mp
      hd)

lemma nonzero {p N : ℕ} (hp : p.Prime) (h : Available p N true) :
    ¬(p : ℤ) ∣ (N : ℤ) := by
  obtain ⟨a,hd,hn⟩ := h
  intro hz
  apply hn rfl
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_add_right hz).mp hd)

/-- The item data for the select construction. -/
abbrev Item := ℕ × ℕ × ℕ × List Vec

/-- The adequate condition used in the select argument. -/
def Adequate (N : ℕ) (p : ℕ) (D : List Vec) (k : ℕ) : Prop :=
  p.Prime ∧ table p D = true ∧ (k = 1 ∨ k = 2) ∧ Available p N (k == 2)

/-- A certified starting point for a residue-class progression. -/
def Ready (N : ℕ) (F : Family) : Prop :=
  Adequate N F.b.p F.b.dirs 2 ∧ ∀ a ∈ F.b.other, Adequate N a.1 a.2.2.2 a.2.2.1

lemma ready0 {N : ℕ} (h3 : Available 3 N true) (h5 : Available 5 N true) (h17 : Available 17 N
  true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set0, (by simp only [allFamilies, List.mem_cons]; exact .inl trivial), ⟨(by decide :
    Nat.Prime 3), ok3, .inr rfl, h3⟩, ?_⟩
  intro a ha
  simp only [set0,book0,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inr rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 17),ok17,.inr rfl,h17⟩

lemma ready1 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h17 : Available 17 N
  true) (h19 : Available 19 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set1, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inl trivial)), ⟨(by
    decide : Nat.Prime 17), ok17, .inr rfl, h17⟩, ?_⟩
  intro a ha
  simp only [set1,book1,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 19),ok19,.inr rfl,h19⟩

lemma ready2 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h17 : Available 17 N
  true) (h23 : Available 23 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set2, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inl trivial))),
    ⟨(by decide : Nat.Prime 17), ok17, .inr rfl, h17⟩, ?_⟩
  intro a ha
  simp only [set2,book2,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 23),ok23,.inr rfl,h23⟩

lemma ready3 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h17 : Available 17 N
  true) (h29 : Available 29 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set3, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inl
    trivial)))), ⟨(by decide : Nat.Prime 17), ok17, .inr rfl, h17⟩, ?_⟩
  intro a ha
  simp only [set3,book3,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 29),ok29,.inr rfl,h29⟩

lemma ready4 {N : ℕ} (h3 : Available 3 N true) (h5 : Available 5 N true) (h19 : Available 19 N
  true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set4, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl
    trivial))))), ⟨(by decide : Nat.Prime 3), ok3, .inr rfl, h3⟩, ?_⟩
  intro a ha
  simp only [set4,book4,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inr rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 19),ok19,.inr rfl,h19⟩

lemma ready5 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h19 : Available 19 N
  true) (h23 : Available 23 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set5, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
    (.inl trivial)))))), ⟨(by decide : Nat.Prime 19), ok19, .inr rfl, h19⟩, ?_⟩
  intro a ha
  simp only [set5,book5,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 23),ok23,.inr rfl,h23⟩

lemma ready6 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h19 : Available 19 N
  true) (h29 : Available 29 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set6, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
    (.inr (.inl trivial))))))), ⟨(by decide : Nat.Prime 19), ok19, .inr rfl, h19⟩, ?_⟩
  intro a ha
  simp only [set6,book6,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 29),ok29,.inr rfl,h29⟩

lemma ready7 {N : ℕ} (h3 : Available 3 N true) (h5 : Available 5 N true) (h23 : Available 23 N
  true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set7, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inl trivial)))))))), ⟨(by decide : Nat.Prime 3), ok3, .inr rfl, h3⟩, ?_⟩
  intro a ha
  simp only [set7,book7,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inr rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 23),ok23,.inr rfl,h23⟩

lemma ready8 {N : ℕ} (h3 : Available 3 N false) (h5 : Available 5 N false) (h23 : Available 23 N
  true) (h29 : Available 29 N true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set8, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inl trivial))))))))), ⟨(by decide : Nat.Prime 23), ok23, .inr rfl, h23⟩,
    ?_⟩
  intro a ha
  simp only [set8,book8,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨(by decide : Nat.Prime 3),ok3,.inl rfl,h3⟩
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inl rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 29),ok29,.inr rfl,h29⟩

lemma ready9 {N : ℕ} (h3 : Available 3 N true) (h5 : Available 5 N true) (h29 : Available 29 N
  true) :
    ∃ F ∈ allFamilies, Ready N F := by
  refine ⟨set9, (by simp only [allFamilies, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inl trivial)))))))))), ⟨(by decide : Nat.Prime 3), ok3, .inr rfl,
    h3⟩, ?_⟩
  intro a ha
  simp only [set9,book9,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨(by decide : Nat.Prime 5),ok5,.inr rfl,h5⟩
  · exact ⟨(by decide : Nat.Prime 29),ok29,.inr rfl,h29⟩

theorem select {n m N : ℕ} (he : N + 4 * m ^ 6 = 22 * n) (h : Pattern (Root n m)) :
    ∃ F ∈ allFamilies, Ready N F := by
  have a {p : ℕ} {s : Bool} (hh : Root n m p s) := of_root hh he
  rcases h with ⟨⟨b,c⟩,((d|d)|d)|d⟩|⟨⟨b,c⟩,((⟨d|d,e|e⟩|⟨d,e⟩)|⟨d,e⟩)⟩
  · exact ready0 (a b) (a c) (a d)
  · exact ready4 (a b) (a c) (a d)
  · exact ready7 (a b) (a c) (a d)
  · exact ready9 (a b) (a c) (a d)
  · exact ready2 (a b) (a c) (a d) (a e)
  · exact ready3 (a b) (a c) (a d) (a e)
  · exact ready5 (a b) (a c) (a d) (a e)
  · exact ready6 (a b) (a c) (a d) (a e)
  · exact ready1 (a b) (a c) (a d) (a e)
  · exact ready8 (a b) (a c) (a d) (a e)



/-- The choose other data for the select construction. -/
def chooseOther (v : Vec) (a : Item) : List (ℤ × Vec) :=
  (((hits a.1 v a.2.2.2).take a.2.2.1).reverse).map (fun d => ((a.1 : ℤ),d))

/-- The first lines data for the select construction. -/
def firstLines (v : Vec) (F : Family) := F.b.other.flatMap (chooseOther v)

lemma enough {p N k : ℕ} {D : List Vec} (h : Adequate N p D k)
    (v : Vec) (hv : dot v v = (N : ℤ)) :
    k ≤ (hits p v D).length ∧ (hits p v D).Nodup := by
  obtain ⟨hp,hd,hk,ha⟩ := h
  rcases hk with rfl|rfl
  · exact supply hp hd v hv ha
  · exact supply hp hd v hv ha

theorem length_other (v : Vec) {F : Family} {N : ℕ} (h : Ready N F)
    (hv : dot v v = (N : ℤ)) (a : Item) (ha : a ∈ F.b.other) :
    (chooseOther v a).length = a.2.2.1 := by
  have hc := (enough (h.2 a ha) v hv).1
  simp [chooseOther,min_eq_left hc]

lemma hit_member {p : ℕ} {v d : Vec} {D : List Vec} (h : d ∈ hits p v D) :
    d ∈ D ∧ (p : ℤ) ∣ dot d v := by
  rw [hits,List.mem_filter,beq_iff_eq] at h
  exact ⟨h.1,Int.dvd_of_emod_eq_zero h.2⟩

lemma other_ok (v : Vec) (F : Family) : ∀ z ∈ firstLines v F, z.1 ∣ dot z.2 v := by
  intro z hz
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  rw [List.mem_reverse] at hd
  exact (hit_member (List.mem_of_mem_take hd)).2

lemma pair {D : List Vec} {p N : ℕ} (h : Adequate N p D 2) (v : Vec)
    (hv : dot v v = (N : ℤ)) :
    ∃ a b : Vec, a ∈ D ∧ b ∈ D ∧ a ≠ b ∧ (p : ℤ) ∣ dot a v ∧ (p : ℤ) ∣ dot b v := by
  obtain ⟨hl,hd⟩ := enough h v hv
  generalize e : hits p v D = L at *
  rcases L with _|⟨a,_|⟨b,r⟩⟩
  · simp at hl
  · simp at hl
  have ha := hit_member (show a ∈ hits p v D by rw [e];simp)
  have hb := hit_member (show b ∈ hits p v D by rw [e];simp)
  exact ⟨a,b,ha.1,hb.1,fun eq => (List.nodup_cons.mp hd).1 (by simp [eq]),ha.2,hb.2⟩

/-- One unsigned list of allowed projections at each vector. The first
    alternative seeds the walk, the second completes a known projection. -/
def Candidate (F : Family) (v : Vec) (a : Label) : Prop :=
  a.go ∈ F.b.dirs ∧ a.go ≠ a.back ∧
  ((a.x ∈ book0.reps ∧ a.lines = firstLines v F ∧ a.back ∈ F.b.dirs) ∨
   ∃ i, Listed F i ∧ projection a = projection (Mark.decode F.b i))

/-- The survive condition used in the select argument. -/
def Survive (F : Family) (N : ℕ) (t : ℤ) : Prop :=
  ∀ v, Valid N v → ∀ a : Label, Candidate F v a → Full F.b.p t a v →
    ∃ j, Listed F j ∧ Mark.decode F.b j = a

theorem from_survival {F : Family} {N : ℕ} {t : ℤ} (ready : Ready N F) (h : Survive F N t) :
    Covers F N t := by
  have hp := ready.1.1
  have ha : Available F.b.p N true := ready.1.2.2.2
  refine ⟨hp,nonzero hp ha,?_,?_⟩
  · intro x hx v hv hpar hal
    obtain ⟨a,b,hda,hdb,hne,h1,h2⟩ := pair ready.1 v hv.1
    let l : Label := ⟨x,firstLines v F,b,a⟩
    have hf : Full F.b.p t l v := ⟨⟨hal,hpar,other_ok v F,h2⟩,h1⟩
    obtain ⟨i,hi,eq⟩ := h v hv l ⟨hda,hne,.inl ⟨hx,rfl,hdb⟩⟩ hf
    exact ⟨i,hi,by rwa [eq]⟩
  · intro i hi v hv hs
    let l := Mark.decode F.b i
    obtain ⟨a,b,hda,hdb,hne,h1,h2⟩ := pair ready.1 v hv.1
    have ex : ∃ d ∈ F.b.dirs, d ≠ l.back ∧ (F.b.p : ℤ) ∣ dot d v := by
      by_cases he : a = l.back
      · exact ⟨b,hdb,by rw [← he];exact Ne.symm hne,h2⟩
      · exact ⟨a,hda,he,h1⟩
    obtain ⟨d,hd,hdn,hdv⟩ := ex
    let z : Label := {l with go := d}
    have hf : Full F.b.p t z v := ⟨hs,hdv⟩
    obtain ⟨j,hj,eq⟩ := h v hv z ⟨hd,hdn,.inr ⟨i,hi,rfl⟩⟩ hf
    exact ⟨j,hj,by rw [eq];rfl,by rwa [eq]⟩

/-- The odd obligation is now a statement solely about keeping the
    required labels among the survivors of the finite search. -/
def LabelCoverage : Prop :=
  ∀ F ∈ allFamilies, ∀ m N : ℕ, Ready N F → m % 11 ≠ 0 →
    131205 < N → (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) →
    (N : ℤ) % 4 = 2 → ((N : ℤ) + (2 * (m : ℤ) ^ 3) ^ 2) % 11 = 0 →
    ¬ Fits N m → Survive F N (2 * (m : ℤ) ^ 3)

theorem to_static (h : LabelCoverage) : StaticCoverage := by
  intro n m N hn ho h1 h2 hm hpat hN ht he hf
  have eq : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by linear_combination he
  obtain ⟨F,hF,r⟩ := select (n:=n) (m:=m) (N:=N) (by exact_mod_cast eq) hpat
  exact ⟨F,hF,from_survival r (h F hF m N r hm hN ht (by omega) (by omega) hf)⟩

theorem conditional (even : EvenOne) (cover : LabelCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Mark.conditional even (to_static cover)

end Sun273568.Field
