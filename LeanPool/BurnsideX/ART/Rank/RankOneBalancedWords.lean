/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Rank.RankOneNormalForms
public import LeanPool.BurnsideX.ART.Rank.BalancedExponents

/-!
# Bounded signed runs give balanced coproduct words

The reverse normal-form construction uses existing coproduct words and balanced
residue representatives. It introduces no new mathematical definition and does
not assume a canonical-word classification.
-/

@[expose] public section

namespace ART.RankOneBalancedWords

/-- A nonempty reduced word begins with a positive-length constant signed run;
the following letter, if present, has a different generator index. -/
theorem exists_head_run {ι : Type*}
    (i : ι) (b : Bool) (L : List (ι × Bool)) (hred : FreeGroup.IsReduced ((i, b) :: L)) :
    ∃ k : ℕ, ∃ R : List (ι × Bool), 0 < k ∧
      (i, b) :: L = List.replicate k (i, b) ++ R ∧
      ∀ y ∈ R.head?, y.1 ≠ i := by
  classical
  induction L generalizing i b with
  | nil =>
    exact ⟨1, [], by omega, rfl, by simp⟩
  | cons y L ih =>
    by_cases hy : y.1 = i
    · have hb : b = y.2 := (FreeGroup.isReduced_cons_cons.mp hred).1 hy.symm
      have heq : y = (i, b) := Prod.ext hy hb.symm
      subst y
      obtain ⟨k, R, hk, hword, hfirst⟩ :=
        ih i b (FreeGroup.isReduced_cons_cons.mp hred).2
      refine ⟨k + 1, R, by omega, ?_, hfirst⟩
      rw [List.replicate_succ, List.cons_append, ← hword]
    · refine ⟨1, y :: L, by omega, rfl, ?_⟩
      intro z hz
      simp only [List.head?_cons, Option.mem_some_iff] at hz
      subst z
      exact hy

/-- The first letter index of the literal balanced expansion equals the first
factor index in the existing coproduct normal form. -/
theorem head_index_balanced_expansion {ι : Type*} [DecidableEq ι] (n : ℕ)
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n))) :
    ((w.toList.map (fun l =>
      (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten).head?.map Prod.fst = w.fstIdx := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty => rfl
  | cons i a w _ hne _ =>
    have ha0 : a.toAdd.valMinAbs ≠ 0 := by
      intro hz
      apply hne
      apply Multiplicative.ext
      exact (ZMod.valMinAbs_eq_zero a.toAdd).mp hz
    have hblock := ART.RankOneNormalForms.generator_zpow_toWord_ne_nil i a.toAdd.valMinAbs ha0
    change ((FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten).head?.map
          Prod.fst = _
    rw [List.head?_append_of_ne_nil _ hblock, List.head?_eq_some_head hblock,
      Option.map_some, Monoid.CoprodI.Word.fstIdx_cons]
    congr 1
    exact ART.RankOneNormalForms.fst_eq_of_mem_generator_zpow i a.toAdd.valMinAbs _
      (List.head_mem hblock)

/-- Every reduced word with bounded constant signed runs is the literal
balanced expansion of an existing cyclic-coproduct normal form. -/
theorem exists_balanced_expansion {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : Odd n)
    (L : List (ι × Bool)) (hred : FreeGroup.IsReduced L)
    (hbound : ∀ i b k, List.replicate k (i, b) <:+: L → k ≤ n / 2) :
    ∃ w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)),
      (w.toList.map (fun l =>
        (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten = L := by
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    cases L with
    | nil => exact ⟨Monoid.CoprodI.Word.empty, rfl⟩
    | cons x L =>
      rcases x with ⟨i, b⟩
      obtain ⟨k, R, hk, hword, hfirst⟩ := exists_head_run i b L hred
      have hpref : List.replicate k (i, b) <+: (i, b) :: L := ⟨R, hword.symm⟩
      have hkbound := hbound i b k hpref.isInfix
      have hRinfix : R <:+: (i, b) :: L := by
        rw [hword]
        exact (List.suffix_append _ _).isInfix
      have hRred := hred.infix hRinfix
      have hRbound : ∀ j c t, List.replicate t (j, c) <:+: R → t ≤ n / 2 := by
        intro j c t ht
        exact hbound j c t (ht.trans hRinfix)
      have hlength := congrArg List.length hword
      simp only [List.length_cons, List.length_append, List.length_replicate] at hlength
      have hshort : R.length < ((i, b) :: L).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨w, hw⟩ := ih R hshort hRred hRbound
      let q : ℤ := if b then (k : ℤ) else -(k : ℤ)
      have hqlo : -((n / 2 : ℕ) : ℤ) ≤ q := by
        dsimp [q]
        split <;> omega
      have hqhi : q ≤ ((n / 2 : ℕ) : ℤ) := by
        dsimp [q]
        split <;> omega
      have hqval := ART.BalancedExponents.valMinAbs_intCast_of_balanced n hn q hqlo hqhi
      have hq0 : q ≠ 0 := by
        dsimp [q]
        split <;> omega
      let a : Multiplicative (ZMod n) := Multiplicative.ofAdd (q : ZMod n)
      have hane : a ≠ 1 := by
        intro haone
        have hazero := congrArg Multiplicative.toAdd haone
        change (q : ZMod n) = 0 at hazero
        have haval := (ZMod.valMinAbs_eq_zero (q : ZMod n)).mpr hazero
        rw [hqval] at haval
        exact hq0 haval
      have hwfirst : w.fstIdx ≠ some i := by
        intro heq
        have hhead : R.head?.map Prod.fst = some i := by
          rw [← hw]
          exact (head_index_balanced_expansion n w).trans heq
        obtain ⟨y, hy, hyi⟩ := Option.map_eq_some_iff.mp hhead
        exact hfirst y hy hyi
      have hblock : (FreeGroup.of i ^ a.toAdd.valMinAbs).toWord = List.replicate k (i, b) := by
        change (FreeGroup.of i ^ (q : ZMod n).valMinAbs).toWord = _
        rw [hqval, ART.RankOneNormalForms.toWord_generator_zpow]
        cases b <;> simp [q]
      refine ⟨Monoid.CoprodI.Word.cons a w hwfirst hane, ?_⟩
      change (FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
        (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten = _
      rw [hblock, hw]
      exact hword.symm

/-- A reduced free-group element with bounded signed runs is exactly the
balanced decoding of the normal form of its cyclic-coproduct image. -/
theorem balanced_prod_image_eq {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : Odd n)
    (φ : FreeGroup ι →* Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hφ : ∀ i : ι, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (x : FreeGroup ι)
    (hbound : ∀ i b k, List.replicate k (i, b) <:+: x.toWord → k ≤ n / 2) :
    (((Monoid.CoprodI.Word.equiv (φ x)).toList.map
      (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = x := by
  obtain ⟨w, hw⟩ := exists_balanced_expansion n hn x.toWord FreeGroup.isReduced_toWord hbound
  have hdecode : (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod = x := by
    apply FreeGroup.toWord_injective
    rw [ART.RankOneNormalForms.toWord_balanced_prod, hw]
  have hprod : w.prod = φ x := by
    rw [← ART.RankOneNormalForms.map_balanced_prod n φ hφ w, hdecode]
  have heq : Monoid.CoprodI.Word.equiv (φ x) = w := by
    rw [← hprod]
    exact Monoid.CoprodI.Word.equiv.apply_symm_apply w
  rw [heq]
  exact hdecode

end ART.RankOneBalancedWords
