/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FiniteTestHeadStep

/-! Degeneration-aware finite polynomial-sign tests, conditional on the explicit
concrete-real CH lifting theorem. This is a compositional induction theorem;
it does not assert CHLifting or quantifier elimination without that proof. -/

@[expose] public section

noncomputable section
open Polynomial
namespace C149.SymbolicDegreeBranches
open C149.PolynomialDegreeBranches C149.PolynomialSignTable C149.CohenHormander
variable {R : Type*} [CommRing R]

/-- Outer strict degree induction and inner maximal-degree-count induction.
A vanishing leading coefficient uses actual symbolic truncation; no generic
nonvanishing assumption appears in the result. -/
theorem hasFiniteTests_bounded_of_ch_kernel (hLift : CHLifting) (N : ℕ) :
    ∀ ps : List R[X], (∀ p ∈ ps, p.natDegree ≤ N) → HasFiniteTests ps := by
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro ps hps
    by_cases hN0 : N = 0
    · exact hasFiniteTests_constants ps (fun p hp => by
        have h := hps p hp
        omega)
    have hN : 0 < N := by omega
    have hcount : ∀ m : ℕ, ∀ qs : List R[X],
        (∀ p ∈ qs, p.natDegree ≤ N) → topCount N qs = m → HasFiniteTests qs := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro qs hqs hcm
        by_cases hz : topCount N qs = 0
        · apply ihN (N-1) (by omega) qs
          intro p hp
          have hb := hqs p hp
          have hn := (topCount_eq_zero_iff N qs).mp hz p hp
          omega
        obtain ⟨a, p, b, he, hp⟩ := exists_top_split N qs hz
        have hrest : ∀ q ∈ b ++ a, q.natDegree ≤ N := by
          intro q hq
          apply hqs q
          rw [he]
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_right a (List.mem_cons_of_mem p hq)
          · exact List.mem_append_left (p::b) hq
        have hm : 1 + topCount N (b++a) = m := by
          rw [he] at hcm
          simp only [topCount_append, topCount_cons, hp, ite_true] at hcm ⊢
          omega
        have hh : HasFiniteTests (p :: (b++a)) := by
          apply finiteTests_head_step hLift N hN p hp (b++a) hrest
          intro vs hvs hlt
          exact ihm (topCount N vs) (by omega) vs hvs rfl
        obtain ⟨ts, ht⟩ := hh
        refine ⟨ts, fun f g hs => ?_⟩
        have hhfg : SameTable (((p::b)++a).map (Polynomial.map f))
            (((p::b)++a).map (Polynomial.map g)) := by
          simpa only [List.cons_append] using ht f g hs
        have hrot := SameTable.rotate_append
          (by simpa only [List.map_append] using hhfg)
          (show ((p::b).map (Polynomial.map f)).length =
              ((p::b).map (Polynomial.map g)).length by simp)
          (show (a.map (Polynomial.map f)).length =
              (a.map (Polynomial.map g)).length by simp)
        simpa only [he, List.map_append] using hrot
    exact hcount (topCount N ps) ps hps rfl

/-- Every finite polynomial family over a commutative coefficient ring has
finitely many coefficient-ring sign tests, once the actual real CH lifting
kernel is furnished. The ring itself need not be a field or a domain. -/
theorem hasFiniteTests_of_ch_kernel (hLift : CHLifting) (ps : List R[X]) :
    HasFiniteTests ps := by
  let N := (ps.map Polynomial.natDegree).foldr max 0
  apply hasFiniteTests_bounded_of_ch_kernel hLift N ps
  intro p hp
  have hmem : p.natDegree ∈ ps.map Polynomial.natDegree := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hbound : ∀ ns : List ℕ, ∀ n ∈ ns, n ≤ ns.foldr max 0 := by
    intro ns
    induction ns with
    | nil => simp
    | cons a ns ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact le_max_left _ _
      · exact (ih n hn).trans (le_max_right a _)
  exact hbound _ _ hmem

end C149.SymbolicDegreeBranches
