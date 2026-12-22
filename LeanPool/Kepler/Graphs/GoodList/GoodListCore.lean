/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler/Graphs/GoodList/GoodListCore — Zero-Mathlib `GoodList` core definitions
  and linear-time bitmask Bool checker (`goodListFastB`) + pure-kernel soundness.

  Decoupled from `PlaneGraphIso` / Mathlib / `ArchiveData` so all archive
  `GoodListShard*` modules compile in `farm0` (Zero-Mathlib, < 0.4 GiB RSS)
  without loading Mathlib or all four archives.
-/
module

@[expose] public section

namespace Kepler.Assembly

/-! ### Core `list_hypermap` definitions (Zero-Mathlib, defeq to `fgraph ℕ := List (List ℕ)`) -/

/--
HOL `list_pairs`(list_hypermap-compiled.hl:19):`list_pairs list = zip list (rot 1 list)`,
Of which ssreflect `rot n s = drop n s ++ take n s` (inlined `n = 1`).
-/
def listPairsFast {α : Type _} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/--
HOL `list_of_darts`(list_hypermap-compiled.hl:20-21):
`foldr (λlist a. (list_pairs list) ++ a) [] L`, or `flatten (map list_pairs L)`.
-/
def listOfDartsFast (L : List (List Nat)) : List (Nat × Nat) := (L.map listPairsFast).flatten

/--
Flyspeck references: `good_list`, compiled.hl:62-65, `GoodList`.
-/
def GoodListProp (L : List (List Nat)) : Prop :=
  (listOfDartsFast L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
    ∀ d ∈ listOfDartsFast L, (d.2, d.1) ∈ listOfDartsFast L

/--
HOL `ALL good_list a` (copy of Zero-Mathlib, with `AllGoodList` defeq).
-/
def AllGoodListProp (a : List (List (List Nat))) : Prop := ∀ L ∈ a, GoodListProp L

/-! ### Linear-time Zero-Mathlib bitmask Bool checker (`goodListFastB`) -/

/-- Bit test `m[i]` using native C++ kernel `Nat` primitives. -/
@[inline] def glBitTest (m i : Nat) : Bool :=
  !Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0

/-- Bit set `m | (1 <<< i)` using native C++ kernel `Nat` primitives. -/
@[inline] def glBitSet (m i : Nat) : Nat :=
  Nat.lor m (Nat.shiftLeft 1 i)

/-- Pure `Bool` non-empty face check (no Prop `Decidable`). -/
def faceNonEmptyB : List (List Nat) → Bool
  | [] => true
  | [] :: _ => false
  | (_ :: _) :: rest => faceNonEmptyB rest

/-- Single linear pass over `ds = listOfDarts L` checking:
1. every vertex index `< 16` (all Flyspeck archive graphs have vertices in `0..14`),
2. no duplicate dart (`!glBitTest fwd (u*16 + v)`),
3. symmetry (`fwd == rev` at the end, where `rev` records `(v, u)`). -/
def insertDarts (ds : List (Nat × Nat)) (fwd rev : Nat) : Bool :=
  match ds with
  | [] => Nat.beq fwd rev
  | (u, v) :: rest =>
    if Nat.blt u 16 && Nat.blt v 16 then
      let kf := Nat.add (Nat.shiftLeft u 4) v
      if glBitTest fwd kf then false
      else
        let kr := Nat.add (Nat.shiftLeft v 4) u
        insertDarts rest (glBitSet fwd kf) (glBitSet rev kr)
    else false

/-- Fast Zero-Mathlib `GoodList` Bool checker (computes `listOfDarts L` once, O(|ds|) bit ops). -/
def goodListFastB (L : List (List Nat)) : Bool :=
  faceNonEmptyB L && insertDarts (listOfDartsFast L) 0 0

/-! ### Pure-kernel soundness (`goodListFastB L = true → GoodList L`) -/

private def dartKey (d : Nat × Nat) : Nat := Nat.add (Nat.shiftLeft d.1 4) d.2

private theorem dartKey_eq (d : Nat × Nat) : dartKey d = d.1 * 16 + d.2 := by
  change (d.1 <<< 4) + d.2 = d.1 * 16 + d.2
  rw [Nat.shiftLeft_eq]

private theorem dartKey_inj {a b : Nat × Nat}
    (ha2 : a.2 < 16) (hb2 : b.2 < 16) (h : dartKey a = dartKey b) : a = b := by
  rw [dartKey_eq, dartKey_eq] at h
  cases a; cases b
  simp only at ha2 hb2 h ⊢
  exact Prod.ext (by omega) (by omega)

private theorem glBitTest_eq_testBit (m i : Nat) : glBitTest m i = m.testBit i := by
  change (!(Nat.beq (m &&& (1 <<< i)) 0)) = m.testBit i
  have hsh : (1 <<< i : Nat) = 2 ^ i := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  cases h : m.testBit i with
  | true =>
    have hne : m &&& 2 ^ i ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit i) hz
      simp [Nat.testBit_and, Nat.testBit_two_pow_self, h] at htb
    cases hb : Nat.beq (m &&& 2 ^ i) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) hne
  | false =>
    have heq : m &&& 2 ^ i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hji : i = j
      · subst hji; simp [h]
      · simp [hji]
    rw [heq]; rfl

private theorem glBitTest_glBitSet (m i j : Nat) :
    glBitTest (glBitSet m i) j = (decide (i = j) || glBitTest m j) := by
  rw [glBitTest_eq_testBit, glBitTest_eq_testBit]
  change (m ||| (1 <<< i)).testBit j = (decide (i = j) || m.testBit j)
  have hsh : (1 <<< i : Nat) = 2 ^ i := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_comm]

private theorem faceNonEmptyB_sound :
    ∀ {L : List (List Nat)}, faceNonEmptyB L = true → ∀ l ∈ L, l ≠ []
  | [], _, _, h => by cases h
  | [] :: _, h, _, _ => by simp [faceNonEmptyB] at h
  | (_ :: _) :: rest, h, l, hl => by
    simp only [faceNonEmptyB] at h
    cases hl with
    | head => exact List.cons_ne_nil _ _
    | tail _ hmem => exact faceNonEmptyB_sound h l hmem

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, not_or] at hl hx ⊢
    exact ⟨⟨hl.1, fun h => hx.1 h.symm⟩, ih hl.2 hx.2⟩

private theorem insertDarts_sound :
    ∀ (ds seen : List (Nat × Nat)) (fwd rev : Nat),
      seen.Nodup →
      (∀ d ∈ seen, d.1 < 16 ∧ d.2 < 16) →
      (∀ d, d.1 < 16 → d.2 < 16 → (glBitTest fwd (dartKey d) = true ↔ d ∈ seen)) →
      (∀ d, d.1 < 16 → d.2 < 16 → (glBitTest rev (dartKey d) = true ↔ (d.2, d.1) ∈ seen)) →
      insertDarts ds fwd rev = true →
      (seen ++ ds).Nodup ∧ ∀ d ∈ seen ++ ds, (d.2, d.1) ∈ seen ++ ds
  | [], seen, fwd, rev, hnd, hlt, hfwd, hrev, hins => by
    simp only [insertDarts, Nat.beq_eq] at hins
    rw [List.append_nil]
    refine ⟨hnd, fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := hlt d hd
    have hf : glBitTest fwd (dartKey d) = true := (hfwd d h1 h2).mpr hd
    rw [hins] at hf
    exact (hrev d h1 h2).mp hf
  | (u, v) :: rest, seen, fwd, rev, hnd, hlt, hfwd, hrev, hins => by
    simp only [insertDarts] at hins
    split at hins
    · rename_i huv
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at huv
      obtain ⟨hu, hv⟩ := huv
      split at hins
      · cases hins
      · rename_i hnot
        have hnot_true : glBitTest fwd (dartKey (u, v)) = false := by
          cases hbt : glBitTest fwd (dartKey (u, v))
          · rfl
          · exact absurd hbt hnot
        have hnotmem : (u, v) ∉ seen := by
          intro hm
          have ht := (hfwd (u, v) hu hv).mpr hm
          rw [hnot_true] at ht
          cases ht
        have hnd' : (seen ++ [(u, v)]).Nodup := nodup_append_singleton hnd hnotmem
        have hlt' : ∀ d ∈ seen ++ [(u, v)], d.1 < 16 ∧ d.2 < 16 := by
          intro d hd
          rw [List.mem_append, List.mem_singleton] at hd
          cases hd with
          | inl hs => exact hlt d hs
          | inr heq => subst heq; exact ⟨hu, hv⟩
        have hfwd' : ∀ d, d.1 < 16 → d.2 < 16 →
            (glBitTest (glBitSet fwd (dartKey (u, v))) (dartKey d) = true ↔ d ∈ seen ++ [(u, v)]) := by
          intro d hd1 hd2
          rw [glBitTest_glBitSet, Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hkeq =>
              exact Or.inr (dartKey_inj hd2 hv hkeq.symm)
            | inr hold =>
              exact Or.inl ((hfwd d hd1 hd2).mp hold)
          · intro h
            cases h with
            | inl hs => exact Or.inr ((hfwd d hd1 hd2).mpr hs)
            | inr heq => subst heq; exact Or.inl rfl
        have hrev' : ∀ d, d.1 < 16 → d.2 < 16 →
            (glBitTest (glBitSet rev (dartKey (v, u))) (dartKey d) = true ↔ (d.2, d.1) ∈ seen ++ [(u, v)]) := by
          intro d hd1 hd2
          rw [glBitTest_glBitSet, Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hkeq =>
              have hdeq : d = (v, u) := dartKey_inj hd2 hu hkeq.symm
              subst hdeq
              exact Or.inr rfl
            | inr hold =>
              exact Or.inl ((hrev d hd1 hd2).mp hold)
          · intro h
            cases h with
            | inl hs => exact Or.inr ((hrev d hd1 hd2).mpr hs)
            | inr heq =>
              cases d with | mk d1 d2 =>
                simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl⟩ := heq
                exact Or.inl rfl
        have hres := insertDarts_sound rest (seen ++ [(u, v)])
          (glBitSet fwd (dartKey (u, v))) (glBitSet rev (dartKey (v, u)))
          hnd' hlt' hfwd' hrev' hins
        simpa [List.append_assoc] using hres
    · cases hins

/-- Pure-kernel soundness of `goodListFastB`: `goodListFastB L = true → GoodListProp L`. -/
theorem good_of_goodListFastB {L : List (List Nat)} (h : goodListFastB L = true) :
    GoodListProp L := by
  unfold goodListFastB at h
  rw [Bool.and_eq_true] at h
  have hne : ∀ l ∈ L, l ≠ [] := faceNonEmptyB_sound h.1
  have h0 : ∀ d : Nat × Nat, d.1 < 16 → d.2 < 16 → (glBitTest 0 (dartKey d) = true ↔ d ∈ ([] : List (Nat × Nat))) := by
    intro d _ _
    simp [glBitTest]
  have h0r : ∀ d : Nat × Nat, d.1 < 16 → d.2 < 16 → (glBitTest 0 (dartKey d) = true ↔ (d.2, d.1) ∈ ([] : List (Nat × Nat))) := by
    intro d _ _
    simp [glBitTest]
  have hds := insertDarts_sound (listOfDartsFast L) [] 0 0 List.nodup_nil
    (fun _ hm => by cases hm) h0 h0r h.2
  exact ⟨hds.1, hne, hds.2⟩

/-- Pure-kernel list soundness: `l.all goodListFastB = true → ∀ L ∈ l, GoodListProp L`. -/
theorem good_of_allFast {l : List (List (List Nat))} (h : l.all goodListFastB = true) :
    AllGoodListProp l :=
  fun L hL => good_of_goodListFastB ((List.all_eq_true.mp h) L hL)


/-! ### Kernel-specialized pure-`Nat` bit-packed checker (`goodListBK`) -/

/-- Pure `Init` fallback matching `GoodListDefs.goodListB` definitionally (Zero-Mathlib). -/
noncomputable def goodListSlowB (L : List (List Nat)) : Bool :=
  decide ((listOfDartsFast L).Nodup) &&
  decide (∀ l ∈ L, l ≠ []) &&
  decide (∀ d ∈ listOfDartsFast L, (d.2, d.1) ∈ listOfDartsFast L)

/-- Shared step combinator for `glFacesK` (exposed so kernel reduces directly). -/
@[inline] noncomputable def glStepMasksK (fwd rev fmask rmask bad' : Nat)
    (ih : Nat → Nat → Nat → Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) (nat_lit 2) (nat_lit 0)
      (Nat.beq (Nat.shiftRight bad' (nat_lit 4)) (nat_lit 0)))
    (ih (Nat.lor fwd fmask) (Nat.lor rev rmask) bad')
    (Nat.beq (Nat.land fwd fmask) (nat_lit 0))

/-- Check `good_list` on faces of length 3..6 with vertices `< 16` using raw `List.rec`/`Bool.rec`
and `Nat.lor` bitmasks. Returns `0` (definitely `false`), `1` (definitely `true`), or `2` (fallback). -/
noncomputable def glFacesK (L : List (List Nat)) : Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun fwd rev bad =>
      Bool.rec (motive := fun _ => Nat)
        (nat_lit 2)
        (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) (Nat.beq fwd rev))
        (Nat.beq (Nat.shiftRight bad (nat_lit 4)) (nat_lit 0)))
    (fun f _ ih fwd rev bad =>
      List.rec (motive := fun _ => Nat) (nat_lit 0) (fun a r1 _ =>
      List.rec (motive := fun _ => Nat) (nat_lit 2) (fun b r2 _ =>
      List.rec (motive := fun _ => Nat) (nat_lit 2) (fun c r3 _ =>
      List.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (let sa := Nat.shiftLeft a (nat_lit 4)
           let sb := Nat.shiftLeft b (nat_lit 4)
           let sc := Nat.shiftLeft c (nat_lit 4)
           let fmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sa b))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sb c)))
                                (Nat.shiftLeft (nat_lit 1) (Nat.lor sc a))
           let rmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sb a))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sc b)))
                                (Nat.shiftLeft (nat_lit 1) (Nat.lor sa c))
           let bad' := Nat.lor bad (Nat.lor (Nat.lor a b) c)
           glStepMasksK fwd rev fmask rmask bad' ih)
          (nat_lit 2)
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq b c) (Nat.beq a b)))
      (fun d r4 _ =>
      List.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (let sa := Nat.shiftLeft a (nat_lit 4)
           let sb := Nat.shiftLeft b (nat_lit 4)
           let sc := Nat.shiftLeft c (nat_lit 4)
           let sd := Nat.shiftLeft d (nat_lit 4)
           let fmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sa b))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sb c)))
                                (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sc d))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sd a)))
           let rmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sb a))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sc b)))
                                (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sd c))
                                         (Nat.shiftLeft (nat_lit 1) (Nat.lor sa d)))
           let bad' := Nat.lor bad (Nat.lor (Nat.lor a b) (Nat.lor c d))
           glStepMasksK fwd rev fmask rmask bad' ih)
          (nat_lit 2)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool) false (Nat.beq b d) (Nat.beq a c))
                  true (Nat.beq d a))
                true (Nat.beq c d))
              true (Nat.beq b c))
            true (Nat.beq a b)))
      (fun e r5 _ =>
      List.rec (motive := fun _ => Nat)
        (let pa := Nat.shiftLeft (nat_lit 1) a
         let pb := Nat.shiftLeft (nat_lit 1) b
         let pc := Nat.shiftLeft (nat_lit 1) c
         let pd := Nat.shiftLeft (nat_lit 1) d
         let pe := Nat.shiftLeft (nat_lit 1) e
         let p2 := Nat.lor pa pb
         let p3 := Nat.lor p2 pc
         let p4 := Nat.lor p3 pd
         Bool.rec (motive := fun _ => Nat)
           (nat_lit 2)
           (let sa := Nat.shiftLeft a (nat_lit 4)
            let sb := Nat.shiftLeft b (nat_lit 4)
            let sc := Nat.shiftLeft c (nat_lit 4)
            let sd := Nat.shiftLeft d (nat_lit 4)
            let se := Nat.shiftLeft e (nat_lit 4)
            let fmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sa b))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor sb c)))
                                 (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sc d))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor sd e)))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor se a)))
            let rmask := Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sb a))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor sc b)))
                                 (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sd c))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor se d)))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor sa e)))
            let bad' := Nat.lor bad (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) e)
            glStepMasksK fwd rev fmask rmask bad' ih)
           (Bool.rec (motive := fun _ => Bool) false
             (Bool.rec (motive := fun _ => Bool) false
               (Bool.rec (motive := fun _ => Bool) false
                 (Nat.beq (Nat.land p4 pe) (nat_lit 0))
                 (Nat.beq (Nat.land p3 pd) (nat_lit 0)))
               (Nat.beq (Nat.land p2 pc) (nat_lit 0)))
             (Nat.beq (Nat.land pa pb) (nat_lit 0))))
      (fun g r6 _ =>
      List.rec (motive := fun _ => Nat)
        (let pa := Nat.shiftLeft (nat_lit 1) a
         let pb := Nat.shiftLeft (nat_lit 1) b
         let pc := Nat.shiftLeft (nat_lit 1) c
         let pd := Nat.shiftLeft (nat_lit 1) d
         let pe := Nat.shiftLeft (nat_lit 1) e
         let pg := Nat.shiftLeft (nat_lit 1) g
         let p2 := Nat.lor pa pb
         let p3 := Nat.lor p2 pc
         let p4 := Nat.lor p3 pd
         let p5 := Nat.lor p4 pe
         Bool.rec (motive := fun _ => Nat)
           (nat_lit 2)
           (let sa := Nat.shiftLeft a (nat_lit 4)
            let sb := Nat.shiftLeft b (nat_lit 4)
            let sc := Nat.shiftLeft c (nat_lit 4)
            let sd := Nat.shiftLeft d (nat_lit 4)
            let se := Nat.shiftLeft e (nat_lit 4)
            let sg := Nat.shiftLeft g (nat_lit 4)
            let fmask := Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sa b))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor sb c)))
                                          (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sc d))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor sd e))))
                                 (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor se g))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor sg a)))
            let rmask := Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sb a))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor sc b)))
                                          (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sd c))
                                                   (Nat.shiftLeft (nat_lit 1) (Nat.lor se d))))
                                 (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.lor sg e))
                                          (Nat.shiftLeft (nat_lit 1) (Nat.lor sa g)))
            let bad' := Nat.lor bad (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) (Nat.lor e g))
            glStepMasksK fwd rev fmask rmask bad' ih)
           (Bool.rec (motive := fun _ => Bool) false
             (Bool.rec (motive := fun _ => Bool) false
               (Bool.rec (motive := fun _ => Bool) false
                 (Bool.rec (motive := fun _ => Bool) false
                   (Nat.beq (Nat.land p5 pg) (nat_lit 0))
                   (Nat.beq (Nat.land p4 pe) (nat_lit 0)))
                 (Nat.beq (Nat.land p3 pd) (nat_lit 0)))
               (Nat.beq (Nat.land p2 pc) (nat_lit 0)))
             (Nat.beq (Nat.land pa pb) (nat_lit 0))))
      (fun _ _ _ => nat_lit 2) r6) r5) r4) r3) r2) r1) f) L

/-- Kernel-specialized pure-`Nat` bit-packed `GoodList` checker (exact twin of `goodListB`). -/
noncomputable def goodListBK (L : List (List Nat)) : Bool :=
  let r := glFacesK L (nat_lit 0) (nat_lit 0) (nat_lit 0)
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (goodListSlowB L) true (Nat.beq r (nat_lit 1)))
    false
    (Nat.beq r (nat_lit 0))

/-- Raw `List.rec` list checker over `goodListBK`. -/
noncomputable def allGoodListBK (l : List (List (List Nat))) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun g _ ih => Bool.rec (motive := fun _ => Bool) false ih (goodListBK g)) l

theorem allGoodListBK_eq_all (l : List (List (List Nat))) :
    allGoodListBK l = l.all goodListBK := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    change Bool.rec false (allGoodListBK gs) (goodListBK g) = (goodListBK g && gs.all goodListBK)
    rw [ih]
    cases goodListBK g <;> rfl

/-! ### Pure-kernel equivalence (`goodListBK L = goodListSlowB L`) -/

private theorem lor_shift4_eq (u v : Nat) (hv : v < 16) :
    Nat.lor (Nat.shiftLeft u 4) v = u * 16 + v := by
  change (u <<< 4) ||| v = u * 16 + v
  have hsh : (u <<< 4 : Nat) = u * 16 := by rw [Nat.shiftLeft_eq]
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hv_hi : ∀ j, 4 ≤ j → v.testBit j = false := fun j hj => by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have hu_lo : ∀ j, j < 4 → (u * 16).testBit j = false := fun j hj => by
    have hmul : u * 16 = u <<< 4 := by rw [Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft]
    have : ¬ 4 ≤ j := by omega
    simp [this]
  by_cases hi : i < 4
  · rw [hu_lo i hi, Bool.false_or]
    have : u * 16 + v = 2 ^ 4 * u + v := by omega
    rw [this, Nat.testBit_two_pow_mul_add u (show v < 2 ^ 4 by omega)]
    have : ¬ (4 ≤ i) := by omega
    simp [this]
  · rw [hv_hi i (by omega), Bool.or_false]
    have hpow : 2 ^ i = 16 * 2 ^ (i - 4) := by
      have he : i = 4 + (i - 4) := by omega
      calc 2 ^ i = 2 ^ (4 + (i - 4)) := congrArg (2 ^ ·) he
        _ = 2 ^ 4 * 2 ^ (i - 4) := Nat.pow_add 2 4 (i - 4)
        _ = 16 * 2 ^ (i - 4) := rfl
    have hd : (u * 16 + v) / 2 ^ i = (u * 16) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h1 : (u * 16 + v) / 16 = u := by omega
      have h2 : (u * 16) / 16 = u := by omega
      rw [h1, h2]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]

private theorem shiftRight4_eq_zero_iff (x : Nat) :
    Nat.beq (Nat.shiftRight x 4) 0 = true ↔ x < 16 := by
  rw [Nat.beq_eq]
  change x >>> 4 = 0 ↔ x < 16
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem lor_lt_16_iff (x y : Nat) : (x ||| y) < 16 ↔ x < 16 ∧ y < 16 := by
  have h1 : ∀ z, z < 16 ↔ z >>> 4 = 0 := fun z => by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [h1, h1, h1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      have ht := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at ht
      rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
      exact ht.1
    · apply Nat.eq_of_testBit_eq; intro i
      have ht := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at ht
      rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
      exact ht.2
  · rintro ⟨hx, hy⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.zero_testBit]
    have htx := congrArg (fun n => n.testBit i) hx
    have hty := congrArg (fun n => n.testBit i) hy
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit] at htx hty
    simp [htx, hty]

private theorem testBit_shift_dart (u v j : Nat) (hv : v < 16) :
    (Nat.shiftLeft 1 ((Nat.shiftLeft u 4) ||| v)).testBit j = decide (dartKey (u, v) = j) := by
  change (Nat.shiftLeft 1 (Nat.lor (Nat.shiftLeft u 4) v)).testBit j = decide (dartKey (u, v) = j)
  rw [lor_shift4_eq u v hv]
  change (1 <<< (u * 16 + v)).testBit j = decide (dartKey (u, v) = j)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, dartKey_eq]

private theorem testBit_shift1 (x j : Nat) : (Nat.shiftLeft 1 x).testBit j = decide (x = j) := by
  change (1 <<< x).testBit j = decide (x = j)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem land_eq_zero_iff_disj (m k : Nat) :
    Nat.beq (Nat.land m k) 0 = true ↔ ∀ j, m.testBit j = true → k.testBit j = false := by
  rw [Nat.beq_eq]
  change m &&& k = 0 ↔ ∀ j, m.testBit j = true → k.testBit j = false
  constructor
  · intro h j hmj
    have ht := congrArg (fun n => n.testBit j) h
    rw [Nat.testBit_and, Nat.zero_testBit, hmj, Bool.true_and] at ht
    exact ht
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hm : m.testBit j
    · rfl
    · simp [h j hm]

private theorem ne_of_bit_land_zero {m x : Nat}
    (h : Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0 = true) : m.testBit x = false := by
  have hd := (land_eq_zero_iff_disj m (Nat.shiftLeft 1 x)).mp h
  cases hm : m.testBit x
  · rfl
  · have hf := hd x hm
    rw [testBit_shift1] at hf
    simp at hf

private theorem listOfDartsFast_cons (f : List Nat) (fs : List (List Nat)) :
    listOfDartsFast (f :: fs) = listPairsFast f ++ listOfDartsFast fs := rfl

private theorem nodup_append_iff_gl {α : Type} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or, ih]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, h1, h2, hd⟩
      exact ⟨⟨ha1, h1⟩, h2, fun x hx => by rcases hx with rfl | hx'; exact ha2; exact hd x hx'⟩
    · rintro ⟨⟨ha1, h1⟩, h2, hd⟩
      exact ⟨⟨ha1, hd a (Or.inl rfl)⟩, h1, h2, fun x hx => hd x (Or.inr hx)⟩

private theorem glFacesK_cons3 (a b c : Nat) (fs : List (List Nat)) (fwd rev bad : Nat) :
    glFacesK ([a, b, c] :: fs) fwd rev bad =
      Bool.rec (motive := fun _ => Nat)
        (let sa := Nat.shiftLeft a 4; let sb := Nat.shiftLeft b 4; let sc := Nat.shiftLeft c 4
         let fmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sa b)) (Nat.shiftLeft 1 (Nat.lor sb c))) (Nat.shiftLeft 1 (Nat.lor sc a))
         let rmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sb a)) (Nat.shiftLeft 1 (Nat.lor sc b))) (Nat.shiftLeft 1 (Nat.lor sa c))
         glStepMasksK fwd rev fmask rmask (Nat.lor bad (Nat.lor (Nat.lor a b) c)) (glFacesK fs))
        2
        (Bool.rec (motive := fun _ => Bool) false (Nat.beq b c) (Nat.beq a b)) := rfl

private theorem glFacesK_cons4 (a b c d : Nat) (fs : List (List Nat)) (fwd rev bad : Nat) :
    glFacesK ([a, b, c, d] :: fs) fwd rev bad =
      Bool.rec (motive := fun _ => Nat)
        (let sa := Nat.shiftLeft a 4; let sb := Nat.shiftLeft b 4; let sc := Nat.shiftLeft c 4; let sd := Nat.shiftLeft d 4
         let fmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sa b)) (Nat.shiftLeft 1 (Nat.lor sb c))) (Nat.lor (Nat.shiftLeft 1 (Nat.lor sc d)) (Nat.shiftLeft 1 (Nat.lor sd a)))
         let rmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sb a)) (Nat.shiftLeft 1 (Nat.lor sc b))) (Nat.lor (Nat.shiftLeft 1 (Nat.lor sd c)) (Nat.shiftLeft 1 (Nat.lor sa d)))
         glStepMasksK fwd rev fmask rmask (Nat.lor bad (Nat.lor (Nat.lor a b) (Nat.lor c d))) (glFacesK fs))
        2
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (Nat.beq b d) (Nat.beq a c))
                true (Nat.beq d a))
              true (Nat.beq c d))
            true (Nat.beq b c))
          true (Nat.beq a b)) := rfl

private theorem glFacesK_cons5 (a b c d e : Nat) (fs : List (List Nat)) (fwd rev bad : Nat) :
    glFacesK ([a, b, c, d, e] :: fs) fwd rev bad =
      let pa := Nat.shiftLeft 1 a; let pb := Nat.shiftLeft 1 b; let pc := Nat.shiftLeft 1 c
      let pd := Nat.shiftLeft 1 d; let pe := Nat.shiftLeft 1 e
      let p2 := Nat.lor pa pb; let p3 := Nat.lor p2 pc; let p4 := Nat.lor p3 pd
      Bool.rec (motive := fun _ => Nat) 2
        (let sa := Nat.shiftLeft a 4; let sb := Nat.shiftLeft b 4; let sc := Nat.shiftLeft c 4
         let sd := Nat.shiftLeft d 4; let se := Nat.shiftLeft e 4
         let fmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sa b)) (Nat.shiftLeft 1 (Nat.lor sb c)))
                              (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sc d)) (Nat.shiftLeft 1 (Nat.lor sd e))) (Nat.shiftLeft 1 (Nat.lor se a)))
         let rmask := Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sb a)) (Nat.shiftLeft 1 (Nat.lor sc b)))
                              (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sd c)) (Nat.shiftLeft 1 (Nat.lor se d))) (Nat.shiftLeft 1 (Nat.lor sa e)))
         glStepMasksK fwd rev fmask rmask (Nat.lor bad (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) e)) (glFacesK fs))
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (Nat.beq (Nat.land p4 pe) 0) (Nat.beq (Nat.land p3 pd) 0))
            (Nat.beq (Nat.land p2 pc) 0))
          (Nat.beq (Nat.land pa pb) 0)) := rfl

private theorem glFacesK_cons6 (a b c d e g : Nat) (fs : List (List Nat)) (fwd rev bad : Nat) :
    glFacesK ([a, b, c, d, e, g] :: fs) fwd rev bad =
      let pa := Nat.shiftLeft 1 a; let pb := Nat.shiftLeft 1 b; let pc := Nat.shiftLeft 1 c
      let pd := Nat.shiftLeft 1 d; let pe := Nat.shiftLeft 1 e; let pg := Nat.shiftLeft 1 g
      let p2 := Nat.lor pa pb; let p3 := Nat.lor p2 pc; let p4 := Nat.lor p3 pd; let p5 := Nat.lor p4 pe
      Bool.rec (motive := fun _ => Nat) 2
        (let sa := Nat.shiftLeft a 4; let sb := Nat.shiftLeft b 4; let sc := Nat.shiftLeft c 4
         let sd := Nat.shiftLeft d 4; let se := Nat.shiftLeft e 4; let sg := Nat.shiftLeft g 4
         let fmask := Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sa b)) (Nat.shiftLeft 1 (Nat.lor sb c)))
                                       (Nat.lor (Nat.shiftLeft 1 (Nat.lor sc d)) (Nat.shiftLeft 1 (Nat.lor sd e))))
                              (Nat.lor (Nat.shiftLeft 1 (Nat.lor se g)) (Nat.shiftLeft 1 (Nat.lor sg a)))
         let rmask := Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.lor sb a)) (Nat.shiftLeft 1 (Nat.lor sc b)))
                                       (Nat.lor (Nat.shiftLeft 1 (Nat.lor sd c)) (Nat.shiftLeft 1 (Nat.lor se d))))
                              (Nat.lor (Nat.shiftLeft 1 (Nat.lor sg e)) (Nat.shiftLeft 1 (Nat.lor sa g)))
         glStepMasksK fwd rev fmask rmask (Nat.lor bad (Nat.lor (Nat.lor (Nat.lor a b) (Nat.lor c d)) (Nat.lor e g))) (glFacesK fs))
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (Nat.beq (Nat.land p5 pg) 0) (Nat.beq (Nat.land p4 pe) 0))
              (Nat.beq (Nat.land p3 pd) 0))
            (Nat.beq (Nat.land p2 pc) 0))
          (Nat.beq (Nat.land pa pb) 0)) := rfl

private theorem glStepMasksK_bad_lt {fwd rev fmask rmask bad' : Nat} {ih : Nat → Nat → Nat → Nat}
    (hih : ∀ fw rv b, ih fw rv b = 1 ∨ ih fw rv b = 0 → b < 16)
    (hres : glStepMasksK fwd rev fmask rmask bad' ih = 1 ∨
            glStepMasksK fwd rev fmask rmask bad' ih = 0) : bad' < 16 := by
  unfold glStepMasksK at hres
  cases hl : Nat.beq (Nat.land fwd fmask) 0
  · rw [hl] at hres
    cases hb : Nat.beq (Nat.shiftRight bad' 4) 0
    · rw [hb] at hres; rcases hres with h | h <;> cases h
    · exact (shiftRight4_eq_zero_iff bad').mp hb
  · rw [hl] at hres
    exact hih _ _ _ hres

private theorem bool_rec2_bad_lt {x : Nat} {c : Bool}
    (h : Bool.rec (motive := fun _ => Nat) 2 x c = 1 ∨ Bool.rec (motive := fun _ => Nat) 2 x c = 0) :
    x = 1 ∨ x = 0 := by
  cases c
  · rcases h with h | h <;> cases h
  · exact h

private theorem glStepMasksK_eq1 {fwd rev fmask rmask bad' : Nat} {ih : Nat → Nat → Nat → Nat}
    (h : glStepMasksK fwd rev fmask rmask bad' ih = 1) :
    ih (Nat.lor fwd fmask) (Nat.lor rev rmask) bad' = 1 := by
  unfold glStepMasksK at h
  cases hl : Nat.beq (Nat.land fwd fmask) 0
  · rw [hl] at h
    cases hb : Nat.beq (Nat.shiftRight bad' 4) 0 <;> rw [hb] at h <;> cases h
  · rw [hl] at h; exact h

private theorem bool_rec2_eq1 {x : Nat} {c : Bool}
    (h : Bool.rec (motive := fun _ => Nat) 2 x c = 1) : x = 1 := by
  cases c
  · cases h
  · exact h

private theorem glFacesK_bad_lt_gen :
    ∀ (L : List (List Nat)) (fwd rev bad : Nat),
      (∀ l ∈ L, l ≠ []) →
      (glFacesK L fwd rev bad = 1 ∨ glFacesK L fwd rev bad = 0) → bad < 16 := by
  intro L
  induction L with
  | nil =>
    intro fwd rev bad _ h
    change Bool.rec 2 (Bool.rec 0 1 (Nat.beq fwd rev)) (Nat.beq (Nat.shiftRight bad 4) 0) = 1 ∨
           Bool.rec 2 (Bool.rec 0 1 (Nat.beq fwd rev)) (Nat.beq (Nat.shiftRight bad 4) 0) = 0 at h
    cases hb : Nat.beq (Nat.shiftRight bad 4) 0
    · rw [hb] at h; rcases h with h | h <;> cases h
    · exact (shiftRight4_eq_zero_iff bad).mp hb
  | cons f fs ih =>
    intro fwd rev bad hne h
    have hne_fs : ∀ l ∈ fs, l ≠ [] := fun l hl => hne l (List.mem_cons_of_mem _ hl)
    have hlo : ∀ {x y : Nat}, (x ||| y) < 16 → x < 16 := fun hxy => ((lor_lt_16_iff _ _).mp hxy).1
    have hgl : ∀ {a b c d e : Nat}, glStepMasksK a b c d e (glFacesK fs) = 1 ∨
        glStepMasksK a b c d e (glFacesK fs) = 0 → e < 16 :=
      fun hr => glStepMasksK_bad_lt (fun fw rv bb h01 => ih fw rv bb hne_fs h01) hr
    match f with
    | [] => exact absurd rfl (hne [] List.mem_cons_self)
    | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rcases h with h | h <;> cases h
    | [a, b, c] =>
      rw [glFacesK_cons3] at h
      cases hc : Bool.rec (motive := fun _ => Bool) false (Nat.beq b c) (Nat.beq a b) <;> rw [hc] at h
      · exact hlo (hgl h)
      · rcases h with h | h <;> cases h
    | [a, b, c, d] =>
      rw [glFacesK_cons4] at h
      cases hc : Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq b d) (Nat.beq a c)) true (Nat.beq d a)) true (Nat.beq c d)) true (Nat.beq b c)) true (Nat.beq a b) <;> rw [hc] at h
      · exact hlo (hgl h)
      · rcases h with h | h <;> cases h
    | [a, b, c, d, e] =>
      rw [glFacesK_cons5] at h; exact hlo (hgl (bool_rec2_bad_lt h))
    | [a, b, c, d, e, g] =>
      rw [glFacesK_cons6] at h; exact hlo (hgl (bool_rec2_bad_lt h))

private theorem glFacesK_eq1_ne :
    ∀ (M : List (List Nat)) (fw rv b : Nat), glFacesK M fw rv b = 1 → ∀ l ∈ M, l ≠ [] := by
  intro M; induction M with
  | nil => intro _ _ _ _ _ hm; cases hm
  | cons g gs ihg =>
    intro fw rv b hm l hl
    rcases List.mem_cons.mp hl with rfl | hlr
    · intro he; subst he; cases hm
    · match g with
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hm
      | [a, b', c] =>
        rw [glFacesK_cons3] at hm
        cases hc : Bool.rec (motive := fun _ => Bool) false (Nat.beq b' c) (Nat.beq a b') <;> rw [hc] at hm
        · exact ihg _ _ _ (glStepMasksK_eq1 hm) l hlr
        · cases hm
      | [a, b', c, d] =>
        rw [glFacesK_cons4] at hm
        cases hc : Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq b' d) (Nat.beq a c)) true (Nat.beq d a)) true (Nat.beq c d)) true (Nat.beq b' c)) true (Nat.beq a b') <;> rw [hc] at hm
        · exact ihg _ _ _ (glStepMasksK_eq1 hm) l hlr
        · cases hm
      | [a, b', c, d, e] =>
        rw [glFacesK_cons5] at hm; exact ihg _ _ _ (glStepMasksK_eq1 (bool_rec2_eq1 hm)) l hlr
      | [a, b', c, d, e, g'] =>
        rw [glFacesK_cons6] at hm; exact ihg _ _ _ (glStepMasksK_eq1 (bool_rec2_eq1 hm)) l hlr

private theorem glStepMasksK_spec
    (f : List Nat) (fs : List (List Nat)) (seen : List (Nat × Nat)) (fwd rev bad : Nat)
    (hnd : seen.Nodup)
    (hlt : ∀ d ∈ seen, d.1 < 16 ∧ d.2 < 16)
    (hfwd : ∀ j, fwd.testBit j = true ↔ ∃ d ∈ seen, dartKey d = j)
    (hrev : ∀ j, rev.testBit j = true ↔ ∃ d ∈ seen, dartKey (d.2, d.1) = j)
    (ih : ∀ (seen : List (Nat × Nat)) (fwd rev bad : Nat),
      seen.Nodup →
      (∀ d ∈ seen, d.1 < 16 ∧ d.2 < 16) →
      (∀ j, fwd.testBit j = true ↔ ∃ d ∈ seen, dartKey d = j) →
      (∀ j, rev.testBit j = true ↔ ∃ d ∈ seen, dartKey (d.2, d.1) = j) →
      (glFacesK fs fwd rev bad = 1 →
        (seen ++ listOfDartsFast fs).Nodup ∧ (∀ l ∈ fs, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast fs, (d.2, d.1) ∈ seen ++ listOfDartsFast fs) ∧
      (glFacesK fs fwd rev bad = 0 →
        ¬ ((seen ++ listOfDartsFast fs).Nodup ∧ (∀ l ∈ fs, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast fs, (d.2, d.1) ∈ seen ++ listOfDartsFast fs))) :
    ∀ (fmask rmask bad' : Nat),
      (listPairsFast f).Nodup → f ≠ [] →
      (∀ d ∈ listPairsFast f, d.1 ∈ f ∧ d.2 ∈ f) →
      (bad' < 16 ↔ bad < 16 ∧ ∀ x ∈ f, x < 16) →
      (∀ j, (∀ x ∈ f, x < 16) → (fmask.testBit j = true ↔ ∃ d ∈ listPairsFast f, dartKey d = j)) →
      (∀ j, (∀ x ∈ f, x < 16) → (rmask.testBit j = true ↔ ∃ d ∈ listPairsFast f, dartKey (d.2, d.1) = j)) →
      (glStepMasksK fwd rev fmask rmask bad' (glFacesK fs) = 1 →
        (seen ++ listOfDartsFast (f :: fs)).Nodup ∧ (∀ l ∈ f :: fs, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast (f :: fs), (d.2, d.1) ∈ seen ++ listOfDartsFast (f :: fs)) ∧
      (glStepMasksK fwd rev fmask rmask bad' (glFacesK fs) = 0 →
        ¬ ((seen ++ listOfDartsFast (f :: fs)).Nodup ∧ (∀ l ∈ f :: fs, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast (f :: fs), (d.2, d.1) ∈ seen ++ listOfDartsFast (f :: fs))) := by
  intro fmask rmask bad' hfnod hne hfverts hbad_iff hfmb hrmb
  have hprep : ∀ (hb' : bad' < 16) (hl : Nat.beq (Nat.land fwd fmask) 0 = true),
      (seen ++ listPairsFast f).Nodup ∧
      (∀ d ∈ seen ++ listPairsFast f, d.1 < 16 ∧ d.2 < 16) ∧
      (∀ j, (Nat.lor fwd fmask).testBit j = true ↔ ∃ d ∈ seen ++ listPairsFast f, dartKey d = j) ∧
      (∀ j, (Nat.lor rev rmask).testBit j = true ↔ ∃ d ∈ seen ++ listPairsFast f, dartKey (d.2, d.1) = j) := by
    intro hb' hl
    have ⟨_, hf16⟩ := hbad_iff.mp hb'
    have hdisj_b := (land_eq_zero_iff_disj fwd fmask).mp hl
    refine ⟨nodup_append_iff_gl.mpr ⟨hnd, hfnod, fun d hd hdf => ?_⟩, ?_, ?_, ?_⟩
    · have hf_t : fwd.testBit (dartKey d) = true := (hfwd _).mpr ⟨d, hd, rfl⟩
      have hfm_f := hdisj_b (dartKey d) hf_t
      have hfm_t := (hfmb (dartKey d) hf16).mpr ⟨d, hdf, rfl⟩
      rw [hfm_t] at hfm_f; cases hfm_f
    · intro d hd
      rw [List.mem_append] at hd
      rcases hd with hs | hf
      · exact hlt d hs
      · exact ⟨hf16 d.1 (hfverts d hf).1, hf16 d.2 (hfverts d hf).2⟩
    · intro j
      change (fwd ||| fmask).testBit j = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, hfwd, hfmb j hf16]
      constructor
      · rintro (⟨d, hd, hk⟩ | ⟨d, hd, hk⟩)
        · exact ⟨d, List.mem_append_left _ hd, hk⟩
        · exact ⟨d, List.mem_append_right _ hd, hk⟩
      · rintro ⟨d, hd, hk⟩
        rw [List.mem_append] at hd
        rcases hd with hs | hf
        · exact Or.inl ⟨d, hs, hk⟩
        · exact Or.inr ⟨d, hf, hk⟩
    · intro j
      change (rev ||| rmask).testBit j = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, hrev, hrmb j hf16]
      constructor
      · rintro (⟨d, hd, hk⟩ | ⟨d, hd, hk⟩)
        · exact ⟨d, List.mem_append_left _ hd, hk⟩
        · exact ⟨d, List.mem_append_right _ hd, hk⟩
      · rintro ⟨d, hd, hk⟩
        rw [List.mem_append] at hd
        rcases hd with hs | hf
        · exact Or.inl ⟨d, hs, hk⟩
        · exact Or.inr ⟨d, hf, hk⟩
  constructor
  · intro h1
    unfold glStepMasksK at h1
    cases hl : Nat.beq (Nat.land fwd fmask) 0
    · rw [hl] at h1; cases hb : Nat.beq (Nat.shiftRight bad' 4) 0 <;> rw [hb] at h1 <;> cases h1
    · rw [hl] at h1
      have hne_fs := glFacesK_eq1_ne fs _ _ _ h1
      have hb' := glFacesK_bad_lt_gen fs _ _ _ hne_fs (Or.inl h1)
      obtain ⟨hnd', hlt', hfwd', hrev'⟩ := hprep hb' hl
      have hres := (ih (seen ++ listPairsFast f) _ _ _ hnd' hlt' hfwd' hrev').1 h1
      have hres' : (seen ++ listOfDartsFast (f :: fs)).Nodup ∧ (∀ l ∈ fs, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast (f :: fs), (d.2, d.1) ∈ seen ++ listOfDartsFast (f :: fs) := by
        simpa only [listOfDartsFast_cons, List.append_assoc] using hres
      refine ⟨hres'.1, fun l hl' => ?_, hres'.2.2⟩
      rcases List.mem_cons.mp hl' with rfl | hlr
      · exact hne
      · exact hres'.2.1 l hlr
  · intro h0 ⟨hallnd, hallne, hallsym⟩
    have hne_fs : ∀ l ∈ fs, l ≠ [] := fun l hl' => hallne l (List.mem_cons_of_mem _ hl')
    have hb' : bad' < 16 :=
      glStepMasksK_bad_lt (fun fw rv b h01 => glFacesK_bad_lt_gen fs fw rv b hne_fs h01) (Or.inr h0)
    unfold glStepMasksK at h0
    cases hl : Nat.beq (Nat.land fwd fmask) 0
    · have ⟨_, hf16⟩ := hbad_iff.mp hb'
      change (seen ++ (listPairsFast f ++ listOfDartsFast fs)).Nodup at hallnd
      rw [← List.append_assoc] at hallnd
      have hdisj := (nodup_append_iff_gl.mp (nodup_append_iff_gl.mp hallnd).1).2.2
      have hfds16 : ∀ d ∈ listPairsFast f, d.2 < 16 := fun d hd => hf16 d.2 (hfverts d hd).2
      have hdisj_b := (land_eq_zero_iff_disj fwd fmask)
      have hnot_true : ∀ d ∈ listPairsFast f, fwd.testBit (dartKey d) = false := fun d hd => by
        cases hbit : fwd.testBit (dartKey d)
        · rfl
        · obtain ⟨d', hd', hkey⟩ := (hfwd _).mp hbit
          have hdeq : d' = d := dartKey_inj (hlt d' hd').2 (hfds16 d hd) hkey
          subst hdeq
          exact absurd hd (hdisj d' hd')
      have ht : Nat.beq (Nat.land fwd fmask) 0 = true := hdisj_b.mpr fun j hj => by
        cases hfm : fmask.testBit j
        · rfl
        · obtain ⟨d, hd, rfl⟩ := (hfmb j hf16).mp hfm
          rw [hnot_true d hd] at hj; cases hj
      rw [ht] at hl; cases hl
    · rw [hl] at h0
      obtain ⟨hnd', hlt', hfwd', hrev'⟩ := hprep hb' hl
      have hcontra := (ih (seen ++ listPairsFast f) _ _ _ hnd' hlt' hfwd' hrev').2 h0
      apply hcontra
      exact ⟨by simpa only [listOfDartsFast_cons, List.append_assoc] using hallnd, hne_fs,
        by simpa only [listOfDartsFast_cons, List.append_assoc] using hallsym⟩

private theorem glFacesK_spec :
    ∀ (L : List (List Nat)) (seen : List (Nat × Nat)) (fwd rev bad : Nat),
      seen.Nodup →
      (∀ d ∈ seen, d.1 < 16 ∧ d.2 < 16) →
      (∀ j, fwd.testBit j = true ↔ ∃ d ∈ seen, dartKey d = j) →
      (∀ j, rev.testBit j = true ↔ ∃ d ∈ seen, dartKey (d.2, d.1) = j) →
      (glFacesK L fwd rev bad = 1 →
        (seen ++ listOfDartsFast L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast L, (d.2, d.1) ∈ seen ++ listOfDartsFast L) ∧
      (glFacesK L fwd rev bad = 0 →
        ¬ ((seen ++ listOfDartsFast L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
          ∀ d ∈ seen ++ listOfDartsFast L, (d.2, d.1) ∈ seen ++ listOfDartsFast L)) := by
  intro L
  induction L with
  | nil =>
    intro seen fwd rev bad hnd hlt hfwd hrev
    change (Bool.rec 2 (Bool.rec 0 1 (Nat.beq fwd rev)) (Nat.beq (Nat.shiftRight bad 4) 0) = 1 → _) ∧
           (Bool.rec 2 (Bool.rec 0 1 (Nat.beq fwd rev)) (Nat.beq (Nat.shiftRight bad 4) 0) = 0 → _)
    cases hbad : Nat.beq (Nat.shiftRight bad 4) 0
    · constructor <;> (intro h; cases h)
    · cases hfeq : Nat.beq fwd rev
      · constructor
        · intro h; cases h
        · intro _ ⟨_, _, hsym⟩
          have hne : fwd ≠ rev := fun he => by rw [he, Nat.beq_refl] at hfeq; cases hfeq
          apply hne
          apply Nat.eq_of_testBit_eq; intro j
          have himp : ∀ d ∈ seen, (d.2, d.1) ∈ seen := fun d hd => by
            have := hsym d (List.mem_append_left _ hd)
            rw [List.mem_append] at this
            rcases this with hs | hf
            · exact hs
            · cases hf
          cases hf : fwd.testBit j <;> cases hr : rev.testBit j
          · rfl
          · obtain ⟨d, hd, rfl⟩ := (hrev j).mp hr
            have hd' : (d.2, d.1) ∈ seen := himp d hd
            have ht := (hfwd (dartKey (d.2, d.1))).mpr ⟨(d.2, d.1), hd', rfl⟩
            rw [ht] at hf; cases hf
          · obtain ⟨d, hd, rfl⟩ := (hfwd j).mp hf
            have hd' : (d.2, d.1) ∈ seen := himp d hd
            have ht := (hrev (dartKey d)).mpr ⟨(d.2, d.1), hd', by simp [dartKey]⟩
            rw [ht] at hr; cases hr
          · rfl
      · constructor
        · intro _
          have heq : fwd = rev := Nat.beq_eq.mp hfeq
          have hnil : listOfDartsFast [] = [] := rfl
          have he_app : seen ++ listOfDartsFast [] = seen := List.append_nil seen
          rw [he_app]
          refine ⟨hnd, fun _ hm => (List.not_mem_nil hm).elim, ?_⟩
          intro d hd
          have ⟨h1, h2⟩ := hlt d hd
          have hf : fwd.testBit (dartKey d) = true := (hfwd _).mpr ⟨d, hd, rfl⟩
          rw [heq] at hf
          obtain ⟨d', hd', hkey⟩ := (hrev _).mp hf
          have ⟨h1', h2'⟩ := hlt d' hd'
          have hdeq : (d'.2, d'.1) = d := dartKey_inj h1' h2 hkey
          have : d' = (d.2, d.1) := by cases d; cases d'; simp_all
          rw [← this]; exact hd'
        · intro h; cases h
  | cons f fs ih =>
    intro seen fwd rev bad hnd hlt hfwd hrev
    have hstep := glStepMasksK_spec f fs seen fwd rev bad hnd hlt hfwd hrev ih
    have hdisj_bit : ∀ {p x : Nat}, Nat.beq (Nat.land p (Nat.shiftLeft 1 x)) 0 = true → p.testBit x = false :=
      fun h => ne_of_bit_land_zero h
    have hne_of_bit : ∀ {u v : Nat}, (Nat.shiftLeft 1 u).testBit v = false → u ≠ v := fun h he => by
      subst he; rw [testBit_shift1] at h; simp at h
    have hlp3 : ∀ a b c : Nat, listPairsFast [a, b, c] = [(a, b), (b, c), (c, a)] := fun _ _ _ => rfl
    have hlp4 : ∀ a b c d : Nat, listPairsFast [a, b, c, d] = [(a, b), (b, c), (c, d), (d, a)] := fun _ _ _ _ => rfl
    have hlp5 : ∀ a b c d e : Nat, listPairsFast [a, b, c, d, e] = [(a, b), (b, c), (c, d), (d, e), (e, a)] := fun _ _ _ _ _ => rfl
    have hlp6 : ∀ a b c d e g : Nat, listPairsFast [a, b, c, d, e, g] = [(a, b), (b, c), (c, d), (d, e), (e, g), (g, a)] := fun _ _ _ _ _ _ => rfl
    match f with
    | [] =>
      constructor
      · intro h; cases h
      · intro _ ⟨_, hne, _⟩; exact hne [] List.mem_cons_self rfl
    | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      constructor <;> (intro h; cases h)
    | [a, b, c] =>
      rw [glFacesK_cons3]
      cases hc : Bool.rec (motive := fun _ => Bool) false (Nat.beq b c) (Nat.beq a b)
      · have hnd3 : ([(a, b), (b, c), (c, a)] : List (Nat × Nat)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
          cases hab : Nat.beq a b
          · have hneab : a ≠ b := fun he => by rw [he, Nat.beq_refl] at hab; cases hab
            exact ⟨⟨fun h => hneab h.1, fun h => hneab h.2.symm⟩, fun h => hneab (h.1.symm ▸ h.2.symm), id⟩
          · rw [hab] at hc
            have haeq : a = b := Nat.beq_eq.mp hab
            have hnebc : b ≠ c := fun he => by rw [he, Nat.beq_refl] at hc; cases hc
            exact ⟨⟨fun h => hnebc h.2, fun h => hnebc (haeq ▸ h.1)⟩, fun h => hnebc h.1, id⟩
        exact hstep _ _ _ (by rw [hlp3]; exact hnd3) (List.cons_ne_nil _ _)
          (by rw [hlp3]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
          (by simp only [Nat.lor_eq, lor_lt_16_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc])
          (by intro j hf16; rw [hlp3]; have ⟨ha, hb, hc'⟩ : a < 16 ∧ b < 16 ∧ c < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart a b j hb, testBit_shift_dart b c j hc', testBit_shift_dart c a j ha, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
          (by intro j hf16; rw [hlp3]; have ⟨ha, hb, hc'⟩ : a < 16 ∧ b < 16 ∧ c < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart b a j ha, testBit_shift_dart c b j hb, testBit_shift_dart a c j hc', decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
      · constructor <;> (intro h; cases h)
    | [a, b, c, d] =>
      rw [glFacesK_cons4]
      cases hc : Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq b d) (Nat.beq a c)) true (Nat.beq d a)) true (Nat.beq c d)) true (Nat.beq b c)) true (Nat.beq a b)
      · have hnd4 : ([(a, b), (b, c), (c, d), (d, a)] : List (Nat × Nat)).Nodup := by
          cases h1 : Nat.beq a b <;> cases h2 : Nat.beq b c <;> cases h3 : Nat.beq c d <;> cases h4 : Nat.beq d a <;>
            simp [h1, h2, h3, h4] at hc
          have hab : a ≠ b := fun he => by rw [he, Nat.beq_refl] at h1; cases h1
          have hbc : b ≠ c := fun he => by rw [he, Nat.beq_refl] at h2; cases h2
          have hcd : c ≠ d := fun he => by rw [he, Nat.beq_refl] at h3; cases h3
          have hda : d ≠ a := fun he => by rw [he, Nat.beq_refl] at h4; cases h4
          have hnotacbd : ¬(a = c ∧ b = d) := fun ⟨hac, hbd⟩ => by
            rw [hac, hbd, Nat.beq_refl, Nat.beq_refl] at hc; cases hc
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hab h.1, fun h => hnotacbd h, fun h => hab h.2.symm⟩,
            ⟨fun h => hbc h.1, fun h => hnotacbd ⟨h.2.symm, h.1⟩⟩,
            ⟨fun h => hcd h.1, id⟩⟩
        exact hstep _ _ _ (by rw [hlp4]; exact hnd4) (List.cons_ne_nil _ _)
          (by rw [hlp4]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
          (by simp only [Nat.lor_eq, lor_lt_16_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc])
          (by intro j hf16; rw [hlp4]; have ⟨ha, hb, hc', hd⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart a b j hb, testBit_shift_dart b c j hc', testBit_shift_dart c d j hd, testBit_shift_dart d a j ha, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
          (by intro j hf16; rw [hlp4]; have ⟨ha, hb, hc', hd⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart b a j ha, testBit_shift_dart c b j hb, testBit_shift_dart d c j hc', testBit_shift_dart a d j hd, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
      · constructor <;> (intro h; cases h)
    | [a, b, c, d, e] =>
      rw [glFacesK_cons5]; dsimp only
      let pa := Nat.shiftLeft 1 a; let pb := Nat.shiftLeft 1 b; let pc := Nat.shiftLeft 1 c
      let pd := Nat.shiftLeft 1 d; let pe := Nat.shiftLeft 1 e
      let p2 := Nat.lor pa pb; let p3 := Nat.lor p2 pc; let p4 := Nat.lor p3 pd
      cases hc : Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land p4 pe) 0) (Nat.beq (Nat.land p3 pd) 0)) (Nat.beq (Nat.land p2 pc) 0)) (Nat.beq (Nat.land pa pb) 0)
      · constructor <;> (intro h; cases h)
      · have ⟨h1, h2, h3, h4⟩ : Nat.beq (Nat.land pa pb) 0 = true ∧ Nat.beq (Nat.land p2 pc) 0 = true ∧
            Nat.beq (Nat.land p3 pd) 0 = true ∧ Nat.beq (Nat.land p4 pe) 0 = true := by
          cases hb1 : Nat.beq (Nat.land pa pb) 0 <;> rw [hb1] at hc
          · cases hc
          · cases hb2 : Nat.beq (Nat.land p2 pc) 0 <;> rw [hb2] at hc
            · cases hc
            · cases hb3 : Nat.beq (Nat.land p3 pd) 0 <;> rw [hb3] at hc
              · cases hc
              · cases hb4 : Nat.beq (Nat.land p4 pe) 0 <;> rw [hb4] at hc
                · cases hc
                · exact ⟨rfl, rfl, rfl, rfl⟩
        have hab : a ≠ b := hne_of_bit (hdisj_bit h1)
        have h2t := hdisj_bit h2; change (pa ||| pb).testBit c = false at h2t; rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2t
        have hac := hne_of_bit h2t.1; have hbc := hne_of_bit h2t.2
        have h3t := hdisj_bit h3; change ((pa ||| pb) ||| pc).testBit d = false at h3t; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h3t
        have had := hne_of_bit h3t.1.1; have hbd := hne_of_bit h3t.1.2; have hcd := hne_of_bit h3t.2
        have h4t := hdisj_bit h4; change (((pa ||| pb) ||| pc) ||| pd).testBit e = false at h4t; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h4t
        have hae := hne_of_bit h4t.1.1.1; have hbe := hne_of_bit h4t.1.1.2; have hce := hne_of_bit h4t.1.2; have hde := hne_of_bit h4t.2
        have hnd5 : ([(a, b), (b, c), (c, d), (d, e), (e, a)] : List (Nat × Nat)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hab h.1, fun h => hac h.1, fun h => had h.1, fun h => hae h.1⟩,
            ⟨fun h => hbc h.1, fun h => hbd h.1, fun h => hbe h.1⟩,
            ⟨fun h => hcd h.1, fun h => hce h.1⟩,
            ⟨fun h => hde h.1, id⟩⟩
        exact hstep _ _ _ (by rw [hlp5]; exact hnd5) (List.cons_ne_nil _ _)
          (by rw [hlp5]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by simp only [Nat.lor_eq, lor_lt_16_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc])
          (by intro j hf16; rw [hlp5]; have ⟨ha, hb, hc', hd, he⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 ∧ e < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp), hf16 e (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart a b j hb, testBit_shift_dart b c j hc', testBit_shift_dart c d j hd, testBit_shift_dart d e j he, testBit_shift_dart e a j ha, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
          (by intro j hf16; rw [hlp5]; have ⟨ha, hb, hc', hd, he⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 ∧ e < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp), hf16 e (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart b a j ha, testBit_shift_dart c b j hb, testBit_shift_dart d c j hc', testBit_shift_dart e d j hd, testBit_shift_dart a e j he, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
    | [a, b, c, d, e, g] =>
      rw [glFacesK_cons6]; dsimp only
      let pa := Nat.shiftLeft 1 a; let pb := Nat.shiftLeft 1 b; let pc := Nat.shiftLeft 1 c
      let pd := Nat.shiftLeft 1 d; let pe := Nat.shiftLeft 1 e; let pg := Nat.shiftLeft 1 g
      let p2 := Nat.lor pa pb; let p3 := Nat.lor p2 pc; let p4 := Nat.lor p3 pd; let p5 := Nat.lor p4 pe
      cases hc : Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land p5 pg) 0) (Nat.beq (Nat.land p4 pe) 0)) (Nat.beq (Nat.land p3 pd) 0)) (Nat.beq (Nat.land p2 pc) 0)) (Nat.beq (Nat.land pa pb) 0)
      · constructor <;> (intro h; cases h)
      · have ⟨h1, h2, h3, h4, h5⟩ : Nat.beq (Nat.land pa pb) 0 = true ∧ Nat.beq (Nat.land p2 pc) 0 = true ∧
            Nat.beq (Nat.land p3 pd) 0 = true ∧ Nat.beq (Nat.land p4 pe) 0 = true ∧ Nat.beq (Nat.land p5 pg) 0 = true := by
          cases hb1 : Nat.beq (Nat.land pa pb) 0 <;> rw [hb1] at hc
          · cases hc
          · cases hb2 : Nat.beq (Nat.land p2 pc) 0 <;> rw [hb2] at hc
            · cases hc
            · cases hb3 : Nat.beq (Nat.land p3 pd) 0 <;> rw [hb3] at hc
              · cases hc
              · cases hb4 : Nat.beq (Nat.land p4 pe) 0 <;> rw [hb4] at hc
                · cases hc
                · cases hb5 : Nat.beq (Nat.land p5 pg) 0 <;> rw [hb5] at hc
                  · cases hc
                  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hab : a ≠ b := hne_of_bit (hdisj_bit h1)
        have h2t := hdisj_bit h2; change (pa ||| pb).testBit c = false at h2t; rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2t
        have hac := hne_of_bit h2t.1; have hbc := hne_of_bit h2t.2
        have h3t := hdisj_bit h3; change ((pa ||| pb) ||| pc).testBit d = false at h3t; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h3t
        have had := hne_of_bit h3t.1.1; have hbd := hne_of_bit h3t.1.2; have hcd := hne_of_bit h3t.2
        have h4t := hdisj_bit h4; change (((pa ||| pb) ||| pc) ||| pd).testBit e = false at h4t; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h4t
        have hae := hne_of_bit h4t.1.1.1; have hbe := hne_of_bit h4t.1.1.2; have hce := hne_of_bit h4t.1.2; have hde := hne_of_bit h4t.2
        have h5t := hdisj_bit h5; change ((((pa ||| pb) ||| pc) ||| pd) ||| pe).testBit g = false at h5t; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h5t
        have hag := hne_of_bit h5t.1.1.1.1; have hbg := hne_of_bit h5t.1.1.1.2; have hcg := hne_of_bit h5t.1.1.2; have hdg := hne_of_bit h5t.1.2; have heg := hne_of_bit h5t.2
        have hnd6 : ([(a, b), (b, c), (c, d), (d, e), (e, g), (g, a)] : List (Nat × Nat)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hab h.1, fun h => hac h.1, fun h => had h.1, fun h => hae h.1, fun h => hag h.1⟩,
            ⟨fun h => hbc h.1, fun h => hbd h.1, fun h => hbe h.1, fun h => hbg h.1⟩,
            ⟨fun h => hcd h.1, fun h => hce h.1, fun h => hcg h.1⟩,
            ⟨fun h => hde h.1, fun h => hdg h.1⟩,
            ⟨fun h => heg h.1, id⟩⟩
        exact hstep _ _ _ (by rw [hlp6]; exact hnd6) (List.cons_ne_nil _ _)
          (by rw [hlp6]; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          (by simp only [Nat.lor_eq, lor_lt_16_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc])
          (by intro j hf16; rw [hlp6]; have ⟨ha, hb, hc', hd, he, hg⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 ∧ e < 16 ∧ g < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp), hf16 e (by simp), hf16 g (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart a b j hb, testBit_shift_dart b c j hc', testBit_shift_dart c d j hd, testBit_shift_dart d e j he, testBit_shift_dart e g j hg, testBit_shift_dart g a j ha, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])
          (by intro j hf16; rw [hlp6]; have ⟨ha, hb, hc', hd, he, hg⟩ : a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 ∧ e < 16 ∧ g < 16 := ⟨hf16 a (by simp), hf16 b (by simp), hf16 c (by simp), hf16 d (by simp), hf16 e (by simp), hf16 g (by simp)⟩
              simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_shift_dart b a j ha, testBit_shift_dart c b j hb, testBit_shift_dart d c j hc', testBit_shift_dart e d j hd, testBit_shift_dart g e j he, testBit_shift_dart a g j hg, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc])

private theorem goodListSlowB_eq_true_iff (L : List (List Nat)) :
    goodListSlowB L = true ↔ GoodListProp L := by
  unfold goodListSlowB GoodListProp
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Exact unconditional equivalence between `goodListBK` and `goodListSlowB` (defeq to `goodListB`). -/
theorem goodListBK_eq_slow (L : List (List Nat)) : goodListBK L = goodListSlowB L := by
  have hsp := glFacesK_spec L [] 0 0 0 List.nodup_nil (fun _ hm => by cases hm)
    (fun j => by simp) (fun j => by simp)
  unfold goodListBK
  dsimp only
  cases h0 : Nat.beq (glFacesK L 0 0 0) 0
  · cases h1 : Nat.beq (glFacesK L 0 0 0) 1
    · rfl
    · have hr1 : glFacesK L 0 0 0 = 1 := Nat.beq_eq.mp h1
      have hG : GoodListProp L := by unfold GoodListProp; simpa using hsp.1 hr1
      exact ((goodListSlowB_eq_true_iff L).mpr hG).symm
  · have hr0 : glFacesK L 0 0 0 = 0 := Nat.beq_eq.mp h0
    have hnG : ¬ GoodListProp L := by unfold GoodListProp; simpa using hsp.2 hr0
    cases hs : goodListSlowB L
    · rfl
    · exact absurd ((goodListSlowB_eq_true_iff L).mp hs) hnG

/-- Pure-kernel soundness of `goodListBK`. -/
theorem good_of_goodListBK {L : List (List Nat)} (h : goodListBK L = true) :
    GoodListProp L :=
  (goodListSlowB_eq_true_iff L).mp (goodListBK_eq_slow L ▸ h)

/-- Pure-kernel list soundness of `allGoodListBK`. -/
theorem good_of_allBK {l : List (List (List Nat))} (h : allGoodListBK l = true) :
    AllGoodListProp l := by
  rw [allGoodListBK_eq_all, List.all_eq_true] at h
  exact fun L hL => good_of_goodListBK (h L hL)

end Kepler.Assembly
