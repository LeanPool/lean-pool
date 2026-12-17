/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicWeightedRows

/-! # Cubic Weighted Mixed -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- For fixed coefficient and low-residue vectors, one finite row family works at
every high-scale realization. The rank-two conclusion is an actual shorter minimal
relation crossing each cut, in high-site labels with fixed new coefficients. -/
theorem weighted_mixed_descent {I : Type*} [Fintype I] (c : I → RF) (l : I → Site) {a b : I}
    (ha : c a * siteM (l a) = 1) (hb : c b * siteM (l b) ∉ Sq) :
    ∃ k ≤ Fintype.card I,
      ∃ row : Fin k → I → RF,
        ∀ p : I → Site,
          (∀ i, siteResidue 1 (p i) = l i) →
            MinimalBlock (fun i => c i * siteM (p i)) univ →
              ∀ t ⊂ (univ : Finset I),
                t.Nonempty →
                  ∃ j,
                    ∃ u ⊂ (univ : Finset I),
                      MinimalBlock (fun i => row j i * siteM (siteQuotient 1 (p i))) u ∧
                        (∃ i ∈ u, i ∈ t) ∧ (∃ i ∈ u, i ∉ t) :=
  by
  classical
  let v := fun i => c i * siteM (l i)
  obtain ⟨k, hk, row, hkill, hdet⟩ := weighted_low_rows v ha hb
  refine ⟨k, hk, row, ?_⟩
  intro p hp hm t ht htn
  let f := fun i => c i * siteM (p i)
  let g := fun i => hi (p i)
  let d := fun j i => row j i * siteM (siteQuotient 1 (p i))
  have identify (i : I) : (squareIso (g i) : RF) * v i = f i :=
    by
    rw [coe_squareIso]
    change hi (p i) ^ 2 * (c i * siteM (l i)) = c i * siteM (p i)
    rw [shell_label_dyadic_factor 1 (p i), hp]
    simp only [hi, pow_one]; ring
  have det (z : Finset I) : (∑ i ∈ z, f i) = 0 ↔ ∀ j, (∑ i ∈ z, d j i) = 0 :=
    by
    have D := hdet g z
    simp_rw [identify] at D
    simpa only [d, g, hi, mul_comm] using D
  obtain ⟨j, u, hus, hmu, hin, hout⟩ :=
    rows_cross f d hm ht htn ((det _).mp hm.2.1) ((det _).mpr)
  have pivot : ∃ i ∈ (univ : Finset I), d j i = 0 :=
    by
    obtain h | h := hkill j
    · exact ⟨a, mem_univ _, by simp [d, h]⟩
    · exact ⟨b, mem_univ _, by simp [d, h]⟩
  exact ⟨j, u, crossing_block_smaller _ hmu hus hin hout pivot, hmu, hin, hout⟩

end
end U1.Chi.Descent
