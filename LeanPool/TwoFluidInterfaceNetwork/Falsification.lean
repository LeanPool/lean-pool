/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Regimes

/-! # Sigma identification, obstruction, kill criteria, capstone.

Candidate model only. No added numbers.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

theorem sigma_identification_and_obstruction :
∀ {c s w t p q : Rat} (_hc : c ≠ 0) (_ht : t ≠ 0)
    (_hp : 0 < p) (_hq : 0 < q),
    (eqWidth c s = w ↔ s = c * w)
      ∧ eqWidth (t * c) (t * s) = eqWidth c s
      ∧ (w ≠ 0 → eqWidth c s = w → c = s / w)
      ∧ ratioOfRefl (refl p q) = q / p := by
  intro c s w t p q _hc _ht _hp _hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eqWidth; constructor <;> intro h <;> grind
  · unfold eqWidth; grind
  · intro _hw h
    unfold eqWidth at h; grind
  · exact (reflection_readout_and_inversion _hp _hq).2.2.2.2.1

theorem falsification_kill_criteria :
∀ {c s w p q f g : Rat} (_hc0 : 0 < c) (_hc2 : c < 2)
    (_hp : 0 < p) (_hq : 0 < q),
    widthStep c s (eqWidth c s) = eqWidth c s
      ∧ (w ≠ eqWidth c s → c ≠ 1 →
          absR (widthStep c s w - eqWidth c s)
            < absR (w - eqWidth c s))
      ∧ (velocity p q f g = 0 ↔ f = g)
      ∧ refl p q * refl p q + transmitted p q = 1 := by
  intro c s w p q f g _hc0 _hc2 _hp _hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (width_step_deviation (w := w) (by grind)).1
  · intro _hw hc1
    exact (compression_regimes (by grind) _hw).2.2.2.2.1
      _hc0 _hc2 hc1
  · exact (interface_velocity_law (f' := f) _hp _hq).2.2.2.1
  · exact (reflection_readout_and_inversion _hp _hq).2.2.2.2.2.2.2.2

theorem capstone_two_fluid_interface_network :
∀ {p q f g c s w x1 x2 eps : Rat}
    (_hp : 0 < p) (_hq : 0 < q) (_hc0 : 0 < c)
    (_hc2 : c < 2) (_heps : 0 < eps) (n : Nat),
    velocity p q f g * (p + q) = f - g
      ∧ (∃ m : Nat,
          absR (widthIter c s w m - eqWidth c s) < eps)
      ∧ gapIter x1 x2 (velocity p q f g)
            (velocity q p g f) n
          = (x2 - x1) + n * (-2 * velocity p q f g)
      ∧ refl p q * refl p q + transmitted p q = 1
      ∧ (eqWidth c s = w ↔ s = c * w) := by
  intro p q f g c s w x1 x2 eps _hp _hq _hc0 _hc2 _heps n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (interface_velocity_law (f' := f) _hp _hq).1
  · exact width_equilibrium_attainment _hc0 _hc2 _heps
  · have hswap : velocity q p g f
        = - velocity p q f g := by
      have h := (interface_velocity_law (f := f) (g := g)
        (f' := f) _hp _hq).2.2.2.2.2
      grind
    rw [(gap_evolution_closed_form n).1, hswap]; grind
  · exact (reflection_readout_and_inversion _hp _hq).2.2.2.2.2.2.2.2
  · exact (sigma_identification_and_obstruction
      (by grind) (by grind : (1 : Rat) ≠ 0) _hp _hq).1

end

end LeanPool.TwoFluidInterfaceNetwork
