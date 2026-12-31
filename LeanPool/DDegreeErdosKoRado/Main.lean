/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.DDegreeErdosKoRado.Existence

/-! # Proof of the main theorem -/

@[expose] public section

namespace HuangZhang240714091

private theorem exists_counterexample_of_eq (m : ℕ) (hm : m = 2000) :
    ∃ F : Finset (Finset (Fin (2 * m + 3))),
      IsUniform (m + 1) F ∧ IsIntersecting F ∧ 2004 ≤ minDegree (m - 1) F := by
  obtain ⟨G, hG_unif, hG_cov, hG_mult⟩ := exists_covering_G m 59999 150 hm rfl rfl
  obtain ⟨D, hD_unif, hC1, hC2, hD0⟩ := exists_colouring_D m 150 668 hm rfl rfl G hG_unif hG_mult
  obtain ⟨huniform, hintersecting, hdegree⟩ := compositeFamily_counterexample (m := m) (t₀ := 668)
    (by omega) (by omega) (by omega) hD_unif hG_unif hC1 hC2 hD0 hG_cov
  refine ⟨compositeFamily D G, huniform, hintersecting, ?_⟩
  have hbound : Nat.choose (2 * m + 3 - (m - 1) - 1) (m + 1 - (m - 1) - 1) = 2003 := by
    rw [show 2 * m + 3 - (m - 1) - 1 = 2003 by omega,
      show m + 1 - (m - 1) - 1 = 1 by omega, Nat.choose_one_right]
  rw [hbound] at hdegree
  exact hdegree

/-- An intersecting family of 2001-subsets of a 4003-element set with minimum
1999-degree at least 2004. -/
theorem exists_counterexample :
    ∃ F : Finset (Finset (Fin 4003)),
      IsUniform 2001 F ∧ IsIntersecting F ∧ 2004 ≤ minDegree 1999 F :=
  exists_counterexample_of_eq 2000 rfl

/-- Huang and Zhang’s d-degree Erdős–Ko–Rado conjecture is false. -/
theorem not_dDegreeEKRConjecture : ¬ DDegreeEKRConjecture := by
  intro hconj
  obtain ⟨F, hUniform, hIntersecting, hDegree⟩ := exists_counterexample
  have upper := hconj 4003 2001 1999 (by decide) (by decide) F hUniform hIntersecting
  rw [show 4003 - 1999 - 1 = 2003 by omega,
    show 2001 - 1999 - 1 = 1 by omega, Nat.choose_one_right] at upper
  omega

end HuangZhang240714091
