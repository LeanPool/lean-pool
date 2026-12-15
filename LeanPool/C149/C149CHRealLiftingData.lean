/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QECellRootPattern
public import LeanPool.C149.C149CHKernelInterface

/-!
Sign observations that determine the polynomial signs used in real lifting.
-/

@[expose] public section

open Set Polynomial

namespace C149.CohenHormander

open C149.PolynomialSignTable C149.QEIntervalGeometry

theorem sign_get_eq_of_row_eq {ps qs : List ℝ[X]} {t u : ℝ}
    (hlen : ps.length = qs.length) (hrow : row ps t = row qs u) (i : Fin ps.length) :
    SignType.sign ((ps.get i).eval t) =
      SignType.sign ((qs.get (Fin.cast hlen i)).eval u) := by
  have hiq : i.val < qs.length := by simpa only [← hlen] using i.isLt
  have h := congrArg (fun v : List SignType => v[i.val]?) hrow
  simpa [row, List.getElem?_map, i.isLt, hiq] using h

/-- The remainder observations determine p's sign at every retained lower-family
root. Full augmented rows and zero-polynomial flags supply the paired observation. -/
theorem root_sign_eq_of_augmented_row_eq
    (p q : ℝ[X]) (ps qs : List ℝ[X]) (hlen : ps.length = qs.length)
    (rs : Fin ps.length → ℝ[X]) (ss : Fin qs.length → ℝ[X])
    (hp : RootRemainders p ps rs) (hq : RootRemainders q qs ss)
    (hz : List.Forall₂ (fun v w : ℝ[X] => v = 0 ↔ w = 0) ps qs)
    {t u : ℝ} (hrow : row (ps ++ List.ofFn rs) t = row (qs ++ List.ofFn ss) u)
    (ht : HasRoot ps t) : SignType.sign (p.eval t) = SignType.sign (q.eval u) := by
  have hsplit : row ps t = row qs u ∧ row (List.ofFn rs) t = row (List.ofFn ss) u :=
    List.append_inj (by simpa only [row_append] using hrow) (by simp [row, hlen])
  rcases ht with ⟨v, hv, hv0, hvt⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  let i' : Fin qs.length := Fin.cast hlen i
  have hps0 : ps.get i ≠ 0 := by simpa only [hi] using hv0
  have hpst : (ps.get i).eval t = 0 := by simpa only [hi] using hvt
  have hqs0 : qs.get i' ≠ 0 := fun h0 => hps0 ((hz.get i.isLt i'.isLt).mpr h0)
  have hcoord := sign_get_eq_of_row_eq hlen hsplit.1 i
  have hqsu : (qs.get i').eval u = 0 := by
    apply sign_eq_zero_iff.mp
    exact hcoord.symm.trans (sign_eq_zero_iff.mpr hpst)
  have hrem := sign_get_eq_of_row_eq
    (show (List.ofFn rs).length = (List.ofFn ss).length by simp [hlen])
    hsplit.2 (⟨i.val, by simp⟩ : Fin (List.ofFn rs).length)
  have hrem' : SignType.sign ((rs i).eval t) = SignType.sign ((ss i').eval u) := by
    simp only [List.get_ofFn, Fin.cast_mk] at hrem
    convert hrem using 1
    exact congrArg (fun j : Fin qs.length => SignType.sign ((ss j).eval u)) (Fin.ext rfl)
  exact (hp i hps0 t hpst).trans (hrem'.trans (hq i' hqs0 u hqsu).symm)

theorem lowerFamily_length_eq {p q : ℝ[X]} {rest rest' : List ℝ[X]}
    (h : rest.length = rest'.length) :
    (lowerFamily p rest).length = (lowerFamily q rest').length := by
  simp [lowerFamily, h]

/-- Concrete retained-boundary and open-cell data extracted from the augmented
CH table. This discharges the algebra-to-analysis interface without generic QE. -/
theorem aligned_analytic_data
    (p q : ℝ[X]) (rest rest' : List ℝ[X])
    (rs : Fin (lowerFamily p rest).length → ℝ[X])
    (ss : Fin (lowerFamily q rest').length → ℝ[X])
    (hpdeg : p.natDegree ≠ 0) (hlen : rest.length = rest'.length)
    (hp : RootRemainders p (lowerFamily p rest) rs)
    (hq : RootRemainders q (lowerFamily q rest') ss)
    (h : SameTable (lowerFamily p rest ++ List.ofFn rs)
      (lowerFamily q rest' ++ List.ofFn ss)) :
    ∃ (k : ℕ) (r s : Fin k → ℝ), StrictMono r ∧ StrictMono s ∧
      (∀ t, HasRoot (lowerFamily p rest) t ↔ ∃ i, r i = t) ∧
      (∀ t, HasRoot (lowerFamily q rest') t ↔ ∃ i, s i = t) ∧
      (∀ i, SignType.sign (p.eval (r i)) = SignType.sign (q.eval (s i))) ∧
      (∀ i, row (lowerFamily p rest) (r i) = row (lowerFamily q rest') (s i)) ∧
      (∀ j t, Cell r j t → p.derivative.eval t ≠ 0) ∧
      (∀ j t u, Cell r j t → Cell s j u →
        SignType.sign (p.derivative.eval t) = SignType.sign (q.derivative.eval u)) ∧
      (∀ j t u, Cell r j t → Cell s j u →
        row (lowerFamily p rest) t = row (lowerFamily q rest') u) := by
  have hlenQ := lowerFamily_length_eq (p := p) (q := q) hlen
  have hz := zero_flags_of_row_transfer hlenQ (prefix_row_transfer h hlenQ)
    (fun u => by
      obtain ⟨t, ht⟩ := prefix_row_transfer h.symm hlenQ.symm u
      exact ⟨t, ht.symm⟩)
  obtain ⟨k, r, s, hr, hs, hpr, hqs, hpoint, hcell⟩ := prefix_alignment h hlenQ
  refine ⟨k, r, s, hr, hs, hpr, hqs, ?_, ?_, ?_, ?_, hcell⟩
  · intro i
    exact root_sign_eq_of_augmented_row_eq p q _ _ hlenQ rs ss hp hq hz (hpoint i)
      ((hpr (r i)).mpr ⟨i, rfl⟩)
  · intro i
    exact prefix_row_eq hlenQ (hpoint i)
  · intro j t ht heval
    have hderiv : p.derivative ≠ 0 := derivative_ne_zero.mpr hpdeg
    apply cell_no_root ht
    exact (hpr t).mp ⟨p.derivative, by simp [lowerFamily], hderiv, heval⟩
  · intro j t u ht hu
    have hc := congrArg List.getLast? (hcell j t u ht hu)
    simpa [lowerFamily, row] using hc

end C149.CohenHormander
