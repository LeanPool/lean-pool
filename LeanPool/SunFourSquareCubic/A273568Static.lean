/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Families
public import LeanPool.SunFourSquareCubic.A273568OddNormalize
public import LeanPool.SunFourSquareCubic.A273568WalkAudit

/-! # Static -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.D Walk

/-- A purely static coverage condition on a fixed pruned list. -/
def Covers (F : Family) (N : ℕ) (t : ℤ) : Prop :=
  F.b.p.Prime ∧ ¬(F.b.p : ℤ) ∣ (N : ℤ) ∧
  (∀ x ∈ book0.reps, ∀ v : Vec, Valid N v → Represents 2 1 (0, 1, 1) v →
    Represents 11 t x v → ∃ i, Listed F i ∧ Full F.b.p t (decode F.b i) v) ∧
  (∀ i, Listed F i → ∀ v : Vec, Valid N v → Partial F.b.p t (decode F.b i) v →
    ∃ j, Listed F j ∧ projection (decode F.b i) = projection (decode F.b j) ∧
      Full F.b.p t (decode F.b j) v)

lemma chain_first (l : List Arc) (i j : ℕ) (h : chain i l j = true)
    (e : Arc) (he : e ∈ l) : ∃ a ∈ l, a.src = i := by
  cases l with
  | nil => simp at he
  | cons a l =>
    rw [chain,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨a,by simp,h.1.symm⟩

lemma chain_next (l : List Arc) (i j : ℕ) (h : chain i l j = true)
    (e : Arc) (he : e ∈ l) : e.dst = j ∨ ∃ a ∈ l, a.src = e.dst := by
  induction l generalizing i with
  | nil => simp at he
  | cons a l ih =>
    rw [chain,Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl|he
    · cases l with
      | nil => exact .inl (beq_iff_eq.mp h.2)
      | cons b l =>
        obtain ⟨c,hc,eq⟩ := chain_first _ _ _ h.2 b (by simp)
        exact .inr ⟨c,List.mem_cons_of_mem _ hc,eq⟩
    · rcases ih _ h.2 he with h|⟨b,hb,eq⟩
      · exact .inl h
      · exact .inr ⟨b,List.mem_cons_of_mem _ hb,eq⟩

lemma feeds_next (l r : List Arc) (h : feeds l r = true)
    (e : Arc) (he : e ∈ r) : ∃ a ∈ r ++ l, a.src = e.dst := by
  induction r with
  | nil => simp at he
  | cons b r ih =>
    rw [feeds,Bool.and_eq_true,List.any_eq_true] at h
    rcases List.mem_cons.mp he with rfl|he
    · obtain ⟨a,ha,eq⟩ := h.1
      exact ⟨a,List.mem_cons_of_mem _ ha,beq_iff_eq.mp eq⟩
    · obtain ⟨a,ha,eq⟩ := ih h.2 he
      exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

lemma dest_listed (F : Family) (g : Component) (hg : g ∈ F.states)
    (e : Arc) (he : e ∈ g.incoming ++ g.loop) : Listed F e.dst := by
  have h := List.all_eq_true.mp checked_all g (F.sub g hg)
  unfold test at h
  split at h
  · contradiction
  next c hc =>
    simp only [Bool.and_eq_true] at h
    have link := h.1.1.1.1
    have feed := h.1.1.1.2
    refine ⟨g,hg,?_⟩
    rcases List.mem_append.mp he with h1|h1
    · exact feeds_next _ _ feed e h1
    · rcases chain_next _ _ _ link e h1 with eq|⟨a,ha,eq⟩
      · obtain ⟨a,ha,h2⟩ := chain_first _ _ _ link e h1
        exact ⟨a,List.mem_append_right _ ha,h2.trans eq.symm⟩
      · exact ⟨a,List.mem_append_right _ ha,eq⟩

theorem entry (F : Family) (N : ℕ) (t : ℤ) (cover : Covers F N t)
    (x v : Vec) (hx : x ∈ book0.reps) (hv : Valid N v)
    (h2 : Represents 2 1 (0, 1, 1) v) (h11 : Represents 11 t x v) :
    ∃ g ∈ catalog, Enter N g := by
  obtain ⟨hp,hN,start,fill⟩ := cover
  obtain ⟨i,⟨g,hg,e,he,rfl⟩,hs⟩ := start x hx v hv h2 h11
  have checked := List.all_eq_true.mp F.ok g hg
  rw [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  have eqp := checked.1
  have hg' := F.sub g hg
  have orth := List.all_eq_true.mp checked_all g hg'
  have ho : ∀ a ∈ g.incoming ++ g.loop, Geo.orth a.mat g.p = true := by
    unfold test at orth
    split at orth
    · contradiction
    · simp only [Bool.and_eq_true,List.all_eq_true] at orth
      exact orth.1.1.2
  refine ⟨g,hg',by rwa [eqp],by rwa [eqp],fun j => Full F.b.p t (decode F.b j),
    ⟨e,he,v,hs,hv⟩,?_⟩
  intro a ha u hu hu'
  have hcheck := checked.2 a ha
  rw [eqp] at hcheck
  have hn : (F.b.p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨w,hpart,hw⟩ := transition hn hcheck hu
  have horth := ho a ha
  rw [eqp] at horth
  have hm := Geo.orth_ok horth
  have hw' : Valid N w :=
    ⟨(RotationStep.norm hn hm hw).trans hu'.1,
      RotationStep.primitive hp hm hw (by rw [hu'.1]; exact hN) hu'.2⟩
  obtain ⟨j,hj,heq,hjv⟩ := fill _ (dest_listed F g hg a ha) w hw' hpart
  have ok := List.all_eq_true.mp F.idx g hg
  rw [both,List.all_eq_true] at ok
  have hc := ok a ha
  rw [Bool.and_eq_true] at hc
  have key := unique F a.dst j hc.2 hj heq
  exact ⟨w,⟨hpart,by rw [key]; exact hjv.2⟩,by rwa [eqp]⟩

/-- The static coverage condition used in the static argument. -/
def StaticCoverage : Prop :=
  ∀ n m N : ℕ, 36000000 < n → n % 2 = 1 →
    1 ≤ m → m ≤ 45 → m % 11 ≠ 0 → Pattern (Root n m) →
    131205 < N → (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) →
    (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) → ¬ Fits N m →
      ∃ F ∈ allFamilies, Covers F N (2 * (m : ℤ) ^ 3)

theorem failed_entry (h : StaticCoverage) : FailedLiftEntry := by
  intro n m N u hn ho h1 h2 hm hp hN hb he hu hf
  obtain ⟨F,_,hF⟩ := h n m N hn ho h1 h2 hm hp hN hb he hf
  have hh := hu.1
  obtain ⟨x,v,hx,hv,hpar,hal⟩ := normalizeOdd N u hu _ (Geo.unit m hm) (by omega)
  exact entry F N _ hF x v hx hv hpar hal

theorem conditional (even : EvenOne) (cover : StaticCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Walk.conditional even (failed_entry cover)

end Sun273568.Mark
