/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicLaurentSyndrome

/-! # Cubic Laurent Torus Transport -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Reduce finite Laurent configurations periodically, summing collisions in F₂.
This is the actual coordinate reduction, not a replacement observation law. -/
def cubicLaurentProject (N : ℕ) : CubicLaurent →+* AddMonoidAlgebra F₂ (TorusSite N) :=
  AddMonoidAlgebra.mapDomainRingHom F₂ (torusProject N)

/-- Invert coordinates back from the reflected Laurent convention to physical spins. -/
def cubicLaurentPhysical (N : ℕ) (x : CubicLaurent) : TorusSpin N := fun p =>
  (cubicLaurentProject N x).coeff (-p)

theorem cubicLaurentProject_shift (N : ℕ) (a : Site) :
    cubicLaurentProject N (cubicShift a) = AddMonoidAlgebra.single (torusProject N a) 1 := by
  simp [cubicLaurentProject, cubicShift]

/-- The projected fillings obey exactly the original two torus check formulae,
including the sign of the inverse coordinate shift. -/
theorem cubicLaurentPhysical_syndrome (N : ℕ) (q : CubicLaurent) :
    torusSyndrome N (cubicLaurentPhysical N q) =
      (cubicLaurentPhysical N (cubicLaurentF * q),
        cubicLaurentPhysical N (cubicLaurentG * q)) :=
  by
  apply Prod.ext <;> funext p
  · change
      cubicLaurentPhysical N q p + cubicLaurentPhysical N q (p + torusProject N (1, 0, 0)) +
          cubicLaurentPhysical N q (p + torusProject N (0, 1, 0)) =
        cubicLaurentPhysical N (cubicLaurentF * q) p
    simp [cubicLaurentPhysical, cubicLaurent_symbols.1, add_mul, map_add, map_mul,
      cubicLaurentProject_shift, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_add_rev, add_comm]
  · change
      cubicLaurentPhysical N q p + cubicLaurentPhysical N q (p + torusProject N (1, 1, 0)) +
          cubicLaurentPhysical N q (p + torusProject N (0, 0, 1)) =
        cubicLaurentPhysical N (cubicLaurentG * q) p
    simp [cubicLaurentPhysical, cubicLaurent_symbols.2, add_mul, map_add, map_mul,
      cubicLaurentProject_shift, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_add_rev, add_comm]

/-- A genuine compatible finite Laurent pair always transports to a realizable
physical periodic syndrome, independently of the radius chosen for the lift. -/
theorem cubicLaurent_pair_realizable_on_torus (N : ℕ) (A B : CubicLaurent)
    (h : cubicLaurentG * A = cubicLaurentF * B) :
    (cubicLaurentPhysical N A, cubicLaurentPhysical N B) ∈
      LinearMap.range (torusSyndrome N) :=
  by
  obtain ⟨q, ⟨hA, hB⟩, _⟩ := cubicLaurent_unique_filling A B h
  exact
    LinearMap.mem_range.mpr
      ⟨cubicLaurentPhysical N q, by rw [cubicLaurentPhysical_syndrome, ← hA, ← hB]⟩

end
end U1.Chi
