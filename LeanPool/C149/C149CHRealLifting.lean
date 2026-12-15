/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CHRealLiftingData
public import LeanPool.C149.C149PolynomialSignTableInsertion

/-!
Concrete Cohen–Hörmander lifting over the real numbers.  Retained roots are
observed by actual remainders; derivative signs and polynomial tails determine
the possible unique new root in every cell.  Paired insertion constructs a
common ordered sign table, then the derivative-only boundaries are deleted.
-/

@[expose] public section


open Set Polynomial

namespace C149.CohenHormander

open C149.PolynomialSignTable C149.QEIntervalGeometry

theorem root_cover_of_cell_zero_data
    (p : ℝ[X]) (ps : List ℝ[X]) (hp : p ≠ 0)
    {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r)
    (hbase : ∀ t, HasRoot ps t ↔ ∃ i, r i = t)
    (active : Fin (k + 1) → Prop) (a : Fin (k + 1) → ℝ)
    (ha : ∀ j, active j → Cell r j (a j) ∧ p.eval (a j) = 0)
    (hunique : ∀ j t, Cell r j t → p.eval t = 0 → active j ∧ a j = t) :
    ∀ t, HasRoot (p :: ps) t ↔ (∃ i, r i = t) ∨ ∃ j, active j ∧ a j = t := by
  intro t
  constructor
  · rintro ⟨v, hv, hv0, hvt⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · rcases point_or_cell hr t with hpoint | ⟨j, hj⟩
      · exact Or.inl hpoint
      · exact Or.inr ⟨j, hunique j t hj hvt⟩
    · exact Or.inl ((hbase t).mp ⟨v, hv, hv0, hvt⟩)
  · rintro (hpoint | ⟨j, hj, hval⟩)
    · rcases (hbase t).mpr hpoint with ⟨v, hv, hv0, hvt⟩
      exact ⟨v, List.mem_cons_of_mem p hv, hv0, hvt⟩
    · exact ⟨p, List.mem_cons_self, hp, hval ▸ (ha j hj).2⟩

/-- The concrete real kernel required by the symbolic CH induction.  There are
no generic-root, leading-coefficient, extra tail, or desired-realizability
hypotheses.  Both polynomial degrees are merely nonzero, as in the contract. -/
theorem chLifting : CHLifting := by
  classical
  intro p q rest rest' rs ss hpdeg hqdeg hlen hp hq h
  obtain ⟨k, r, s, hr, hs, hpr, hqs, hpSign, hqPoint, hrootfree, hderiv, hcell⟩ :=
    aligned_analytic_data p q rest rest' rs ss hpdeg hlen hp hq h
  obtain ⟨active, a, b, hactive, hab, huniqueP, huniqueQ, hsign⟩ :=
    paired_cell_root_data hr hs hrootfree hderiv hpSign
  have hp0 : p ≠ 0 := fun h0 => hpdeg (by simp [h0])
  have hq0 : q ≠ 0 := fun h0 => hqdeg (by simp [h0])
  have hrootP := root_cover_of_cell_zero_data p (lowerFamily p rest) hp0 hr hpr active a
    (fun j hj => ⟨(hab j hj).1, (hab j hj).2.1⟩) huniqueP
  have hrootQ := root_cover_of_cell_zero_data q (lowerFamily q rest') hq0 hs hqs active b
    (fun j hj => ⟨(hab j hj).2.2.1, (hab j hj).2.2.2⟩) huniqueQ
  have hpoint : ∀ i,
      row (p :: lowerFamily p rest) (r i) = row (q :: lowerFamily q rest') (s i) := by
    intro i
    exact congrArg₂ List.cons (hpSign i) (hqPoint i)
  have hcells : ∀ j t u, Cell r j t → Cell s j u →
      (active j → ((t < a j ↔ u < b j) ∧ (a j < t ↔ b j < u))) →
      row (p :: lowerFamily p rest) t = row (q :: lowerFamily q rest') u := by
    intro j t u ht hu hsides
    exact congrArg₂ List.cons (hsign j t u ht hu hsides) (hcell j t u ht hu)
  have hlift : SameTable (p :: lowerFamily p rest) (q :: lowerFamily q rest') :=
    paired_insert hr hs (fun j hj => (hab j hj).1)
      (fun j hj => (hab j hj).2.2.1) hrootP hrootQ hpoint hcells
  have haug : SameTable ((p :: rest) ++ [p.derivative])
      ((q :: rest') ++ [q.derivative]) := by
    simpa only [lowerFamily, List.cons_append] using hlift
  exact haug.delete_aux (by simpa using hlen)

end C149.CohenHormander
