/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotBlock
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanMark
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pivot

/-!
# The free change of basis for the pivot words

Insert a power of the pivot letter at each end of a retained edge.
The successive powers cancel when a turn stays on one side of the
cut. A crossing leaves exactly the signed connecting edge. At the
cyclic seam the change in starting point conjugates the relation.
-/

@[expose] public section

open CyclicTowers.Counting
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

private def link (d : Fin m.dirs) : FreeGroup (Fin m.letters) :=
  if d ∈ H then signed m.X i else 1

private def power (d : Fin m.dirs) : ℤ :=
  if d ∈ H then (if (m.X.direction i).2 then 1 else -1) else 0

private theorem link_power (d : Fin m.dirs) :
    FreeGroup.of (m.X.letter i) ^ m.power i H d = m.link i H d := by
  unfold power link signed
  split_ifs <;> simp

private def exponent (b : Bool) (a : Fin m.letters) : ℤ :=
  if a = m.X.letter i then 0 else m.power i H (m.X.direction.symm (a, b))

private def basis : FreeGroup (Fin m.letters) ≃* FreeGroup (Fin m.letters) :=
  Pivot.whitehead (m.X.letter i) (-(m.exponent i H false)) (m.exponent i H true)
    (by simp [exponent]) (by simp [exponent])

private theorem basis_of (d : Fin m.dirs) (ne : m.X.letter d ≠ m.X.letter i) :
    m.basis i H (FreeGroup.of (m.X.letter d)) =
      (m.link i H (m.X.direction.symm (m.X.letter d, false)))⁻¹ *
        FreeGroup.of (m.X.letter d) * m.link i H (m.X.direction.symm (m.X.letter d, true)) := by
  rw [basis, Pivot.whitehead_of, Pi.neg_apply, exponent, exponent, ite_eq_right ne, ite_eq_right
    ne, zpow_neg,
    m.link_power, m.link_power]

private theorem inverse_signed (d : Fin m.dirs) :
    signed m.X (m.X.opp d) = (signed m.X d)⁻¹ := by
  simp only [signed, Diagram.opp, Diagram.letter, Equiv.apply_symm_apply]
  cases (m.X.direction d).2 <;> simp

private def retained (d : Fin m.dirs) : FreeGroup (Fin m.letters) :=
  if m.X.letter d ≠ m.X.letter i then signed m.X d else 1

private theorem basis_signed (hi : i ∈ H) (ho : m.X.opp i ∉ H) (d : Fin m.dirs) :
    m.basis i H (signed m.X d) =
      (m.link i H (m.X.opp d))⁻¹ * m.retained i d * m.link i H d := by
  by_cases eq : m.X.letter d = m.X.letter i
  · have fixed : m.basis i H (signed m.X i) = signed m.X i := by
      unfold signed
      split <;> simp [basis, exponent]
    rw [retained, ite_eq_right (not_not.mpr eq)]
    rcases m.X.same_or_opposite eq with h|h
    · subst d
      simp [fixed, link, hi, ho]
    · subst d
      have twice : m.X.opp (m.X.opp i) = i := by
        simp [Diagram.opp, Diagram.letter]
      rw [m.inverse_signed, map_inv, fixed, twice]
      simp [link, hi, ho]
  · have h : m.X.direction.symm (m.X.letter d, (m.X.direction d).2) = d :=
      m.X.direction.symm_apply_apply d
    rw [retained, ite_eq_left eq]
    unfold signed
    cases b : (m.X.direction d).2
    · rw [b] at h
      simp only [Bool.false_eq_true, ite_false, map_inv, m.basis_of i H d eq,
        mul_inv_rev, inv_inv, h, Diagram.opp, b, Bool.not_false, mul_assoc]
    · rw [b] at h
      simp only [ite_true, m.basis_of i H d eq, h, Diagram.opp, b, Bool.not_true]

private def rimFactor (p : Fin m.positions) : FreeGroup (Fin m.letters) :=
  m.link i H (m.X.other (m.W.start p) p)

private def blockProduct (l : List (Fin m.positions)) : FreeGroup (Fin m.letters) :=
  (((l.flatMap (m.pivotBlock i H)).map (m.pivotStart i H)).map Plan.letter).prod

private theorem block_signed (hi : i ∈ H) (ho : m.X.opp i ∉ H) (p : Fin m.positions) :
    (((m.pivotBlock i H p).map (m.pivotStart i H)).map Plan.letter).prod =
      m.rimFactor i H (m.W.next p) * m.basis i H (signed m.X (m.W.start p)) *
        (m.rimFactor i H p)⁻¹ := by
  rw [m.basis_signed i H hi ho, rimFactor, m.back, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
    one_mul,
    mul_assoc, pivotBlock, List.map_append, List.map_append, List.prod_append]
  apply congrArg₂ (· * ·)
  · unfold retained
    split
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pivotStart]
      rfl
    · rfl
  · have inv : Plan.letter (m.X.direction (m.X.opp i)) =
        (signed m.X i)⁻¹ := m.inverse_signed i
    have same : Plan.letter (m.X.direction i) = signed m.X i := rfl
    by_cases h : m.W.start p ∈ H <;> by_cases k : m.X.other (m.W.start p) p ∈ H <;>
      simp [crosses, pivotStart, h, k, same, inv, rimFactor, link]

private theorem product_cons (hi : i ∈ H) (ho : m.X.opp i ∉ H)
    (p : Fin m.positions) (v : List (Fin m.positions)) :
    m.blockProduct i H (p :: v) =
      m.rimFactor i H (m.W.next p) * m.basis i H (signed m.X (m.W.start p)) *
        (m.rimFactor i H p)⁻¹ * m.blockProduct i H v := by
  unfold blockProduct
  rw [List.flatMap_cons, List.map_append, List.map_append, List.prod_append,
    m.block_signed i H hi ho]

namespace Polygon
variable {m : Model.{u}} (P : Polygon m)
    (i : Fin m.dirs) (H : Finset (Fin m.dirs)) (hi : i ∈ H) (ho : m.X.opp i ∉ H)

include hi ho

private theorem pivotConj (j : Fin m.faces) :
    IsConj (m.basis i H (readWord m.X ((P.tgt.positions j).map m.W.start)))
      (m.blockProduct i H (P.tgt.positions j)) := by
  obtain ⟨a, l, h⟩ : ∃ a l, P.tgt.positions j = a :: l := by
    cases h : P.tgt.positions j with
    | nil =>
      obtain ⟨p, hp⟩ := m.W.nonempty j
      exact (List.ne_nil_of_mem ((P.tgt.owner j p).mpr hp) h).elim
    | cons a l => exact ⟨a, l, rfl⟩
  have last : ∃ x, P.tgt.positions j = x ++ [m.W.next a] := by
    let c : WordCycle P.tgt.positions m.X.owner :=
      ⟨m.W.next, P.tgt.owner, m.W.nonempty, m.W.same, m.W.cyclic, P.order⟩
    rcases c.adjacent j a [] l h with ⟨x, hx⟩|⟨_, x, hx⟩
    · simp at hx
    · exact ⟨x, h.trans hx⟩
  have telescopes (v : List (Fin m.positions)) :
      ∀ p u, P.tgt.positions j = u ++ p :: v →
        m.blockProduct i H (p :: v) =
          m.rimFactor i H (m.W.next p) *
            m.basis i H (readWord m.X ((p :: v).map m.W.start)) *
            (m.rimFactor i H (m.W.next a))⁻¹ := by
    induction v with
    | nil =>
      intro p u hw
      obtain ⟨x, hx⟩ := last
      have eq := congrArg List.getLast? (hx.symm.trans hw)
      rw [List.getLast?_concat, List.getLast?_concat, Option.some.injEq] at eq
      rw [m.product_cons i H hi ho, eq]
      simp only [blockProduct, List.flatMap_nil, List.map_nil, List.prod_nil, mul_one,
        readWord, List.map_cons, List.prod_cons]
    | cons q v ih =>
      intro p u hw
      have hw' : P.tgt.positions j = (u ++ [p]) ++ q :: v := by
        rw [List.append_assoc]; exact hw
      have next : m.W.next q = p := by
        rw [P.order _ _ _ _ hw', ← List.append_assoc, List.getLast?_concat]
        rfl
      rw [m.product_cons i H hi ho, ih q _ hw', next]
      simp only [readWord, List.map_cons, List.prod_cons, map_mul, mul_assoc, inv_mul_cancel_left]
  refine isConj_iff.mpr ⟨m.rimFactor i H (m.W.next a), ?_⟩
  rw [h, telescopes l a [] h]

theorem pivotAmbient : Ambient.{u} (fun j =>
    ((((P.tgt.positions j).flatMap (m.pivotBlock i H)).map (m.pivotStart i H)).map
      Plan.letter).prod) :=
  P.tgt.ambient.change_basis_conj (m.basis i H) (P.pivotConj i H hi ho)

end Polygon
end WhiteheadDirect.Model
