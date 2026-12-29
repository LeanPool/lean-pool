/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568LineAudit
public import LeanPool.SunFourSquareCubic.A273568Tables

/-! # Lines -/

@[expose] public section

namespace Sun273568.Lines
open Mark Geo Twins OddGrid Sun273568.Field


/-- For each auxiliary prime take a subset of the required size in
    decreasing index order. The order of the primes stays fixed. -/
def bundles : List Part → List Bundle
  | [] => [[]]
  | a::tail =>
    (List.sublistsLen a.2.2.1 (tagged a)).flatMap fun u =>
      (bundles tail).map (fun t => u.reverse ++ t)

lemma ordered_mem {l : List Part} {b : Bundle} (h : ordered l b = true) : b ∈ bundles l := by
  induction l generalizing b with
  | nil => cases b <;> simp_all [ordered,bundles]
  | cons a l ih =>
    simp only [ordered,Bool.and_eq_true,beq_iff_eq,List.isSublist_iff_sublist] at h
    rw [bundles]
    refine List.mem_flatMap.mpr ⟨_,List.mem_sublistsLen.mpr ⟨h.1.2,?_⟩,
      List.mem_map.mpr ⟨_,ih h.2,?_⟩⟩
    · rw [List.length_reverse]; exact h.1.1
    · rw [List.reverse_reverse,List.take_append_drop]

theorem listed_order {F : Family} (hf : F ∈ allFamilies) {i : ℕ} (hi : Listed F i) :
    let a := Mark.decode F.b i
    a.x ∈ book0.reps ∧ a.back ∈ F.b.dirs ∧ a.lines ∈ bundles F.b.other := by
  have h : audit F.b F.states = true := by
    simp only [allFamilies,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Lines.ok0
    · exact Lines.ok1
    · exact Lines.ok2
    · exact Lines.ok3
    · exact Lines.ok4
    · exact Lines.ok5
    · exact Lines.ok6
    · exact Lines.ok7
    · exact Lines.ok8
    · exact Lines.ok9
  have ht := List.all_eq_true.mp h i (listed.mp hi)
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ht
  exact ⟨ht.1.1,ht.1.2,ordered_mem ht.2⟩

lemma seeds {N : ℕ} {F : Family} {v : Vec} (hr : Ready N F)
    (hv : dot v v = (N : ℤ)) : firstLines v F ∈ bundles F.b.other := by
  have aux (l : List Part) (hl : ∀ a ∈ l, a ∈ F.b.other) :
      l.flatMap (chooseOther v) ∈ bundles l := by
    induction l with
    | nil => simp [bundles]
    | cons a l ih =>
      have ha := hl a List.mem_cons_self
      have hlen := length_other v hr hv a ha
      have hs : (chooseOther v a).reverse.Sublist (tagged a) := by
        rw [chooseOther,List.map_reverse,List.reverse_reverse,tagged]
        exact ((List.take_sublist _ _).trans List.filter_sublist).map _
      rw [bundles,List.flatMap_cons]
      refine List.mem_flatMap.mpr ⟨_,List.mem_sublistsLen.mpr ⟨hs,by rwa [List.length_reverse]⟩,
        List.mem_map.mpr ⟨_,ih (fun t ht => hl _ (List.mem_cons_of_mem _ ht)),?_⟩⟩
      rw [List.reverse_reverse]
  exact aux _ (fun _ h => h)

lemma orientation {a b : Vec} {D : List Vec} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b) :
    [a,b].Sublist D ∨ [b,a].Sublist D := by
  induction D with
  | nil => contradiction
  | cons d D ih =>
    rcases List.mem_cons.mp ha with rfl|ha'
    · exact .inl ((List.singleton_sublist.mpr ((List.mem_cons.mp hb).resolve_left
        (Ne.symm hne))).cons_cons _)
    rcases List.mem_cons.mp hb with rfl|hb'
    · exact .inr ((List.singleton_sublist.mpr ha').cons_cons _)
    exact (ih ha' hb').imp (fun h => h.cons _) (fun h => h.cons _)

/-- The all reject condition used in the lines argument. -/
def AllReject (F : Family) (a : Label) : Prop :=
  ∀ z, Admitted F (modulus F) z → Incident F z a → Rejected F (modulus F) a.x z

/-- Each label up to reversal occurs just once in this obligation.
    The rejection alternative may certify all residues with these lines at once. -/
def LineTables : Prop :=
  ∀ F ∈ allFamilies, ∀ x ∈ book0.reps, ∀ L ∈ bundles F.b.other,
    ∀ b g : Vec, [b,g] ∈ List.sublistsLen 2 F.b.dirs →
      let a : Label := ⟨x,L,b,g⟩
      Retained F a ∨ AllReject F a

theorem solve_label (h : LineTables) {F : Family} (hf : F ∈ allFamilies) {a : Label}
    (hx : a.x ∈ book0.reps) (hl : a.lines ∈ bundles F.b.other)
    (hb : a.back ∈ F.b.dirs) (hg : a.go ∈ F.b.dirs) (hne : a.go ≠ a.back) :
    Retained F a ∨ AllReject F a := by
  rcases orientation hb hg (Ne.symm hne) with e|e
  · exact h F hf _ hx _ hl _ _ (List.mem_sublistsLen.mpr ⟨e,rfl⟩)
  rcases h F hf _ hx _ hl _ _ (List.mem_sublistsLen.mpr ⟨e,rfl⟩) with ⟨j,hj,hj'⟩|hr
  · exact .inl ⟨j,hj,hj'.symm⟩
  · exact .inr (fun z hz hi => hr z hz ⟨hi.1,hi.2.2,hi.2.1⟩)

theorem sufficient (h : LineTables) : UnsignedCoverage := by
  intro F hf m N hr _ hn ht _ _ bad v hv a ha full
  have dh := (modulus_ok F hf).1
  have hi := (reduce dh ha full).2
  obtain ⟨hg,hne,ha⟩ := ha
  have cond : a.x ∈ book0.reps ∧ a.back ∈ F.b.dirs ∧ a.lines ∈ bundles F.b.other := by
    rcases ha with ⟨hx,e,hb⟩|⟨i,hli,e⟩
    · exact ⟨hx,hb,by rw [e];exact seeds hr hv.1⟩
    · have hl := listed_order hf hli
      simp only [projection,Prod.mk.injEq] at e
      rw [e.1,e.2.2,e.2.1]
      exact hl
  rcases solve_label h hf cond.1 cond.2.2 cond.2.1 hg hne with ok|hrj
  · exact ok
  have reject := hrj _ (cut_admitted dh hr hv.1) hi
  exact (bad (OddGrid.sound dh hr (by omega) ht reject v hv.1 full.1.2.1 full.1.1 rfl)).elim

/-- The ways data for the lines construction. -/
def ways : List Part → ℕ
  | [] => 1
  | a::l => Nat.choose a.2.2.2.length a.2.2.1 * ways l

lemma count (l : List Part) : (bundles l).length = ways l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have aux (s : List Bundle) :
        (s.flatMap (fun u => (bundles l).map (fun t => u.reverse ++ t))).length =
        s.length * ways l := by
      induction s with
      | nil => simp
      | cons u s i =>
        rw [List.flatMap_cons,List.length_append,List.length_map,i,ih,List.length_cons,
          Nat.succ_mul,Nat.add_comm]
    rw [bundles,aux,List.length_sublistsLen,tagged,List.length_map,ways]

/-- The line counts data for the lines construction. -/
def lineCounts := allFamilies.map fun F =>
  book0.reps.length * (bundles F.b.other).length * (List.sublistsLen 2 F.b.dirs).length

theorem sizes : lineCounts = [165240, 8372160, 12161664, 19167840, 205200, 15102720, 23803200,
  298080, 34577280, 469800] := by
  simp only [lineCounts,allFamilies,List.map_cons,List.map_nil,count,List.length_sublistsLen]
  decide +kernel

theorem total : lineCounts.sum = 114323184 := by rw [sizes]; rfl

end Sun273568.Lines
