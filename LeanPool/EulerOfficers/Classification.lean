/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.Basic
public import LeanPool.EulerOfficers.Orthogonality
public import LeanPool.EulerOfficers.OrderSix
public import LeanPool.EulerOfficers.Existence
import Mathlib.Tactic.FinCases

/-!
# The orders of the orthogonal Latin squares

No one of the 22 squares of order `6` has an orthogonal mate (Tarry's theorem): the transversals of
each do not divide its cells. With the constructions this gives the theorem of Bose, Shrikhande and
Parker: there are two orthogonal Latin squares of order `n` exactly when `n` is neither `2` nor `6`.

Adapted from `PaperLib/Combinatorics/LatinSquare/EulerConjecture.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

public section

namespace EulerOfficers

namespace LatinSquare

section TarryOrderSix

private lemma ite_false' {α : Type*} {c : Prop} [Decidable c] {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by
  simp [h]

private lemma exists_orthogonal_of_isotopic {α β : Type*} {L₁ : LatinSquare α}
    {L₂ : LatinSquare β} (hiso : L₁.Isotopic L₂) (h : ∃ M₁ : LatinSquare α, L₁.Orthogonal M₁) :
    ∃ M₂ : LatinSquare β, L₂.Orthogonal M₂ := by
  obtain ⟨φ⟩ := hiso
  obtain ⟨M₁, hM⟩ := h
  refine ⟨⟨fun x y ↦ φ.symEquiv (M₁ (φ.rowEquiv.symm x) (φ.colEquiv.symm y)),
    fun x ↦ φ.symEquiv.bijective.comp
      ((M₁.row_bijective (φ.rowEquiv.symm x)).comp φ.colEquiv.symm.bijective),
    fun y ↦ φ.symEquiv.bijective.comp
      ((M₁.col_bijective (φ.colEquiv.symm y)).comp φ.rowEquiv.symm.bijective)⟩, ?_⟩
  have hL₂ : ∀ x y : β, L₂ x y = φ.symEquiv (L₁ (φ.rowEquiv.symm x) (φ.colEquiv.symm y)) := by
    intro x y
    calc
      L₂ x y = L₂ (φ.rowEquiv (φ.rowEquiv.symm x)) (φ.colEquiv (φ.colEquiv.symm y)) := by
        simp only [Equiv.apply_symm_apply]
      _ = φ.symEquiv (L₁ (φ.rowEquiv.symm x) (φ.colEquiv.symm y)) := (φ.map_apply _ _).symm
  have hcomp :
      (fun p : β × β ↦
          (L₂ p.1 p.2, φ.symEquiv (M₁ (φ.rowEquiv.symm p.1) (φ.colEquiv.symm p.2)))) =
        (φ.symEquiv.prodCongr φ.symEquiv) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, M₁ p.1 p.2)) ∘
          (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm) := by
    ext ⟨x, y⟩
    · exact hL₂ x y
    · rfl
  rw [orthogonal_iff]
  change Function.Bijective
      (fun p : β × β ↦
        (L₂ p.1 p.2, φ.symEquiv (M₁ (φ.rowEquiv.symm p.1) (φ.colEquiv.symm p.2))))
  rw [hcomp]
  exact (φ.symEquiv.prodCongr φ.symEquiv).bijective.comp
    (hM.comp (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm).bijective)

private lemma exists_orthogonal_of_equiv {α β : Type*} (e : α ≃ β)
    (h : ∃ L₁ L₂ : LatinSquare α, L₁.Orthogonal L₂) :
    ∃ M₁ M₂ : LatinSquare β, M₁.Orthogonal M₂ :=
  let ⟨L₁, L₂, hL⟩ := h
  ⟨L₁.congr e, L₂.congr e, hL.congr e⟩

private abbrev Trans6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def trans6Col (t : Trans6) : Fin 6 → Fin 6
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1
  | 3 => t.2.2.2.1 | 4 => t.2.2.2.2.1 | 5 => t.2.2.2.2.2

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_fin6List (x : Fin 6) : x ∈ fin6List := by
  fin_cases x <;> decide

private def searchTransversals (tbl : Fin 6 → Fin 6 → Fin 6) (j₀ : Fin 6) : List Trans6 :=
  let s0 := tbl 0 j₀
  fin6List.flatMap fun c1 ↦
    if c1 == j₀ || tbl 1 c1 == s0 then []
    else
      let s1 := tbl 1 c1
      fin6List.flatMap fun c2 ↦
        if c2 == j₀ || c2 == c1 || tbl 2 c2 == s0 || tbl 2 c2 == s1 then []
        else
          let s2 := tbl 2 c2
          fin6List.flatMap fun c3 ↦
            if c3 == j₀ || c3 == c1 || c3 == c2 ||
                tbl 3 c3 == s0 || tbl 3 c3 == s1 || tbl 3 c3 == s2 then []
            else
              let s3 := tbl 3 c3
              fin6List.flatMap fun c4 ↦
                if c4 == j₀ || c4 == c1 || c4 == c2 || c4 == c3 ||
                    tbl 4 c4 == s0 || tbl 4 c4 == s1 || tbl 4 c4 == s2 || tbl 4 c4 == s3 then []
                else
                  let s4 := tbl 4 c4
                  fin6List.filterMap fun c5 ↦
                    if c5 == j₀ || c5 == c1 || c5 == c2 || c5 == c3 || c5 == c4 ||
                        tbl 5 c5 == s0 || tbl 5 c5 == s1 || tbl 5 c5 == s2 ||
                        tbl 5 c5 == s3 || tbl 5 c5 == s4 then none
                    else some (j₀, c1, c2, c3, c4, c5)

private lemma mem_searchTransversals_of_isTransversal {k : Fin 22} {c : Fin 6 → Fin 6}
    (hc : (order6Rep k).IsTransversal c) :
    (c 0, c 1, c 2, c 3, c 4, c 5) ∈ searchTransversals (order6RepTable k) (c 0) := by
  have hcinj : Function.Injective c := hc.1.injective
  have hdinj : Function.Injective (fun x ↦ order6RepTable k x (c x)) := fun x y hxy ↦
    hc.2.injective (by simpa [order6Rep_apply] using hxy)
  have hne : ∀ {i j : Fin 6}, i ≠ j → c i ≠ c j := fun hij ↦ hcinj.ne hij
  have hds : ∀ {i j : Fin 6}, i ≠ j →
      order6RepTable k i (c i) ≠ order6RepTable k j (c j) := fun hij ↦ hdinj.ne hij
  dsimp only [searchTransversals]
  refine List.mem_flatMap.mpr ⟨c 1, mem_fin6List _, ?_⟩
  rw [ite_false' (by simp [Bool.or_eq_true, hne (by decide : (1 : Fin 6) ≠ 0),
    hds (by decide : (1 : Fin 6) ≠ 0)])]
  refine List.mem_flatMap.mpr ⟨c 2, mem_fin6List _, ?_⟩
  rw [ite_false' (by simp [Bool.or_eq_true, hne (by decide : (2 : Fin 6) ≠ 0),
    hne (by decide : (2 : Fin 6) ≠ 1), hds (by decide : (2 : Fin 6) ≠ 0),
    hds (by decide : (2 : Fin 6) ≠ 1)])]
  refine List.mem_flatMap.mpr ⟨c 3, mem_fin6List _, ?_⟩
  rw [ite_false' (by simp [Bool.or_eq_true, hne (by decide : (3 : Fin 6) ≠ 0),
    hne (by decide : (3 : Fin 6) ≠ 1), hne (by decide : (3 : Fin 6) ≠ 2),
    hds (by decide : (3 : Fin 6) ≠ 0), hds (by decide : (3 : Fin 6) ≠ 1),
    hds (by decide : (3 : Fin 6) ≠ 2)])]
  refine List.mem_flatMap.mpr ⟨c 4, mem_fin6List _, ?_⟩
  rw [ite_false' (by simp [Bool.or_eq_true, hne (by decide : (4 : Fin 6) ≠ 0),
    hne (by decide : (4 : Fin 6) ≠ 1), hne (by decide : (4 : Fin 6) ≠ 2),
    hne (by decide : (4 : Fin 6) ≠ 3), hds (by decide : (4 : Fin 6) ≠ 0),
    hds (by decide : (4 : Fin 6) ≠ 1), hds (by decide : (4 : Fin 6) ≠ 2),
    hds (by decide : (4 : Fin 6) ≠ 3)])]
  refine List.mem_filterMap.mpr ⟨c 5, mem_fin6List _, ?_⟩
  rw [ite_false' (by simp [Bool.or_eq_true, hne (by decide : (5 : Fin 6) ≠ 0),
    hne (by decide : (5 : Fin 6) ≠ 1), hne (by decide : (5 : Fin 6) ≠ 2),
    hne (by decide : (5 : Fin 6) ≠ 3), hne (by decide : (5 : Fin 6) ≠ 4),
    hds (by decide : (5 : Fin 6) ≠ 0), hds (by decide : (5 : Fin 6) ≠ 1),
    hds (by decide : (5 : Fin 6) ≠ 2), hds (by decide : (5 : Fin 6) ≠ 3),
    hds (by decide : (5 : Fin 6) ≠ 4)])]

private def disjointTrans (a b : Trans6) : Bool :=
  a.1 != b.1 && a.2.1 != b.2.1 && a.2.2.1 != b.2.2.1 &&
    a.2.2.2.1 != b.2.2.2.1 && a.2.2.2.2.1 != b.2.2.2.2.1 && a.2.2.2.2.2 != b.2.2.2.2.2

private lemma disjointTrans_of_ne {a b : Trans6}
    (h : ∀ x : Fin 6, trans6Col a x ≠ trans6Col b x) :
    disjointTrans a b = true := by
  simp only [disjointTrans, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private lemma list_isEmpty_eq_false_of_mem {α : Type*} {l : List α} {x : α} (hx : x ∈ l) :
    l.isEmpty = false := by
  cases l with
  | nil => cases hx
  | cons _ _ => rfl

private lemma list_any_of_mem {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true) : l.any p = true := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Or.inl hp
    · exact Or.inr (ih ht)

private def noMateBool (tbl : Fin 6 → Fin 6 → Fin 6) : Bool :=
  let l0 := searchTransversals tbl 0
  let l1 := searchTransversals tbl 1
  let l2 := searchTransversals tbl 2
  let l3 := searchTransversals tbl 3
  let l4 := searchTransversals tbl 4
  let l5 := searchTransversals tbl 5
  if l0.isEmpty || l1.isEmpty || l2.isEmpty || l3.isEmpty || l4.isEmpty || l5.isEmpty then true
  else
    !l2.any fun t2 ↦
      l3.any fun t3 ↦ disjointTrans t2 t3 &&
        l4.any fun t4 ↦ disjointTrans t2 t4 && disjointTrans t3 t4 &&
          l5.any fun t5 ↦ disjointTrans t2 t5 && disjointTrans t3 t5 && disjointTrans t4 t5 &&
            l0.any fun t0 ↦ disjointTrans t2 t0 && disjointTrans t3 t0 &&
                disjointTrans t4 t0 && disjointTrans t5 t0 &&
              l1.any fun t1 ↦ disjointTrans t2 t1 && disjointTrans t3 t1 &&
                  disjointTrans t4 t1 && disjointTrans t5 t1 && disjointTrans t0 t1

private lemma noMateBool_order6RepTable : ∀ k : Fin 22, noMateBool (order6RepTable k) = true := by
  decide

private lemma not_transversal_partition_order6Rep (k : Fin 22) :
    ¬ ∃ c : Fin 6 → Fin 6 → Fin 6,
        (∀ b, (order6Rep k).IsTransversal (c b)) ∧
          ∀ x, Function.Bijective (fun b ↦ c b x) := by
  rintro ⟨c, htrans, hpart⟩
  let bOf : Fin 6 → Fin 6 := fun j ↦ (Equiv.ofBijective (fun b ↦ c b 0) (hpart 0)).symm j
  have hbOf_zero : ∀ j : Fin 6, c (bOf j) 0 = j := fun j ↦
    (Equiv.ofBijective (fun b ↦ c b 0) (hpart 0)).apply_symm_apply j
  have hbOf_inj : Function.Injective bOf :=
    (Equiv.ofBijective (fun b ↦ c b 0) (hpart 0)).symm.injective
  let t : Fin 6 → Trans6 := fun j ↦
    (c (bOf j) 0, c (bOf j) 1, c (bOf j) 2, c (bOf j) 3, c (bOf j) 4, c (bOf j) 5)
  have ht_mem : ∀ j : Fin 6, t j ∈ searchTransversals (order6RepTable k) j := fun j ↦ by
    have hm := mem_searchTransversals_of_isTransversal (htrans (bOf j))
    rw [hbOf_zero j] at hm
    simpa only [t, hbOf_zero j] using hm
  have hdisj : ∀ {i j : Fin 6}, i ≠ j → disjointTrans (t i) (t j) = true := fun {i j} hij ↦ by
    refine disjointTrans_of_ne fun x hcol ↦ hbOf_inj.ne hij ((hpart x).injective ?_)
    fin_cases x <;> exact hcol
  have hno := noMateBool_order6RepTable k
  have hany :
      (searchTransversals (order6RepTable k) 2).any (fun t2 ↦
        (searchTransversals (order6RepTable k) 3).any fun t3 ↦ disjointTrans t2 t3 &&
          (searchTransversals (order6RepTable k) 4).any fun t4 ↦
            disjointTrans t2 t4 && disjointTrans t3 t4 &&
              (searchTransversals (order6RepTable k) 5).any fun t5 ↦
                disjointTrans t2 t5 && disjointTrans t3 t5 && disjointTrans t4 t5 &&
                  (searchTransversals (order6RepTable k) 0).any fun t0 ↦
                    disjointTrans t2 t0 && disjointTrans t3 t0 &&
                        disjointTrans t4 t0 && disjointTrans t5 t0 &&
                      (searchTransversals (order6RepTable k) 1).any fun t1 ↦
                        disjointTrans t2 t1 && disjointTrans t3 t1 &&
                            disjointTrans t4 t1 && disjointTrans t5 t1 && disjointTrans t0 t1) =
        true := by
    refine list_any_of_mem (ht_mem 2) (list_any_of_mem (ht_mem 3) ?_)
    simp only [Bool.and_eq_true, hdisj (by decide : (2 : Fin 6) ≠ 3), true_and]
    refine list_any_of_mem (ht_mem 4) ?_
    simp only [Bool.and_eq_true, hdisj (by decide : (2 : Fin 6) ≠ 4),
      hdisj (by decide : (3 : Fin 6) ≠ 4), true_and]
    refine list_any_of_mem (ht_mem 5) ?_
    simp only [Bool.and_eq_true, hdisj (by decide : (2 : Fin 6) ≠ 5),
      hdisj (by decide : (3 : Fin 6) ≠ 5), hdisj (by decide : (4 : Fin 6) ≠ 5), true_and]
    refine list_any_of_mem (ht_mem 0) ?_
    simp only [Bool.and_eq_true, hdisj (by decide : (2 : Fin 6) ≠ 0),
      hdisj (by decide : (3 : Fin 6) ≠ 0), hdisj (by decide : (4 : Fin 6) ≠ 0),
      hdisj (by decide : (5 : Fin 6) ≠ 0), true_and]
    exact list_any_of_mem (ht_mem 1) (by simp only [Bool.and_eq_true,
      hdisj (by decide : (2 : Fin 6) ≠ 1), hdisj (by decide : (3 : Fin 6) ≠ 1),
      hdisj (by decide : (4 : Fin 6) ≠ 1), hdisj (by decide : (5 : Fin 6) ≠ 1),
      hdisj (by decide : (0 : Fin 6) ≠ 1), and_self])
  have hne : ∀ j : Fin 6, (searchTransversals (order6RepTable k) j).isEmpty = false := fun j ↦
    list_isEmpty_eq_false_of_mem (ht_mem j)
  simp only [noMateBool, hne 0, hne 1, hne 2, hne 3, hne 4, hne 5, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hno
  exact Bool.false_ne_true (hno.symm.trans hany)

/-- None of the `22` canonical order-`6` isotopy representatives `order6Rep k` admits an orthogonal
mate. -/
theorem not_orthogonal_order6Rep (k : Fin 22) :
    ¬ ∃ L₂ : LatinSquare (Fin 6), (order6Rep k).Orthogonal L₂ := by
  rw [exists_orthogonal_iff_exists_transversal_partition]
  exact not_transversal_partition_order6Rep k

/-- Gaston Tarry's theorem on `Fin 6`: no two Latin squares of order `6` are orthogonal. -/
theorem not_exists_orthogonal_fin_six :
    ¬ ∃ L₁ L₂ : LatinSquare (Fin 6), L₁.Orthogonal L₂ := by
  rintro ⟨L₁, L₂, horth⟩
  obtain ⟨k, hk⟩ := exists_isotopic_order6Rep L₁
  exact not_orthogonal_order6Rep k (exists_orthogonal_of_isotopic hk ⟨L₂, horth⟩)

/-- Gaston Tarry's theorem (1900): on any finite carrier `α` of cardinality `6`, no two Latin
squares are orthogonal. -/
theorem not_orthogonal_of_card_eq_six {α : Type*} [Fintype α] (hcard : Fintype.card α = 6)
    (L₁ L₂ : LatinSquare α) : ¬ L₁.Orthogonal L₂ := fun h ↦
  not_exists_orthogonal_fin_six
    (exists_orthogonal_of_equiv (Fintype.equivFinOfCardEq hcard) ⟨L₁, L₂, h⟩)

end TarryOrderSix

section BoseShrikhandeParker

/-- Bose--Shrikhande--Parker theorem (1960) on `Fin n`: a pair of orthogonal Latin squares of
order `n` exists if and only if `n ≠ 2 ∧ n ≠ 6`. -/
theorem exists_orthogonal_fin_iff (n : ℕ) :
    (∃ L₁ L₂ : LatinSquare (Fin n), L₁.Orthogonal L₂) ↔ n ≠ 2 ∧ n ≠ 6 := by
  constructor
  · rintro ⟨L₁, L₂, horth⟩
    exact ⟨fun hn2 ↦ not_orthogonal_of_card_eq_two (by simp [hn2]) L₁ L₂ horth,
      fun hn6 ↦ not_orthogonal_of_card_eq_six (by simp [hn6]) L₁ L₂ horth⟩
  · rintro ⟨hn2, hn6⟩
    obtain ⟨L, hL⟩ := exists_orthogonal_latinSquare_of_ne_two_ne_six hn2 hn6
    exact ⟨L 0, L 1, hL (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Full Bose--Shrikhande--Parker theorem (1960): on an arbitrary finite carrier `α`, there exists a
pair of orthogonal Latin squares if and only if `Fintype.card α ≠ 2 ∧ Fintype.card α ≠ 6`. -/
theorem exists_orthogonal_iff {α : Type*} [Fintype α] :
    (∃ L₁ L₂ : LatinSquare α, L₁.Orthogonal L₂) ↔
      Fintype.card α ≠ 2 ∧ Fintype.card α ≠ 6 := by
  have hequiv :
      (∃ L₁ L₂ : LatinSquare α, L₁.Orthogonal L₂) ↔
        ∃ L₁ L₂ : LatinSquare (Fin (Fintype.card α)), L₁.Orthogonal L₂ :=
    ⟨fun h ↦ exists_orthogonal_of_equiv (Fintype.equivFin α) h,
      fun h ↦ exists_orthogonal_of_equiv (Fintype.equivFin α).symm h⟩
  exact hequiv.trans (exists_orthogonal_fin_iff (Fintype.card α))

end BoseShrikhandeParker

end LatinSquare

end EulerOfficers
