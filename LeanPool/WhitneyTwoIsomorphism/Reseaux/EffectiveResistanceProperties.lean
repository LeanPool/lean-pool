/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EffectiveResistance

/-! # Basic properties of effective quantities

Conservation of total divergence, normalization, symmetry and the precise
zero-conductance criterion. All edges keep their indices; no simplicity or
planarity assumption is used.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Dividing the potential by a scalar divides its divergence by that scalar.
    This identity also holds for zero in the field convention. -/
theorem Network.divergence_div [Fintype E] (G : Network V E)
    (u : V → ℝ) (c : ℝ) (v : V) :
    G.divergence (fun a => u a / c) v = G.divergence u v / c := by
  classical
  unfold Network.divergence
  rw [sub_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases he : G.tail i = v <;> simp [he, Network.current, sub_div]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases he : G.head i = v <;> simp [he, Network.current, sub_div]

/-- The sum of the divergences over all vertices is zero. -/
theorem Network.sum_divergence_eq_zero [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    ∑ v : V, G.divergence u v = 0 := by
  simpa [Network.current] using G.sum_mul_divergence u (fun _ : V => (1 : ℝ))

/-- For a normalized harmonic potential, the pole fluxes are opposite. -/
theorem Network.divergence_poles_eq_neg [Finite V] [Fintype E]
    (G : Network V E) (a b : V) (hne : a ≠ b) (u : V → ℝ)
    (hu : G.IsUnitPotential a b u) :
    G.divergence u b = -G.divergence u a := by
  classical
  let := Fintype.ofFinite V
  have hsum : (∑ v : V, G.divergence u v) =
      G.divergence u a + G.divergence u b := by
    calc
      _ = ∑ v : V, ((if v = a then G.divergence u a else 0) +
          (if v = b then G.divergence u b else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hva : v = a
        · subst v
          simp [hne]
        · by_cases hvb : v = b
          · subst v
            simp [hva]
          · simp [hva, hvb, hu.2.2 v hva hvb]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hz := G.sum_divergence_eq_zero u
  rw [hsum] at hz
  linarith

/-- Reversing all potential differences preserves energy. -/
theorem Network.energy_const_sub [Fintype E] (G : Network V E)
    (u : V → ℝ) (c : ℝ) : G.energy (fun v => c - u v) = G.energy u := by
  unfold Network.energy
  apply Finset.sum_congr rfl
  intro e _
  unfold Network.current
  ring

variable [Fintype V] [Fintype E]

/-- Conductance is symmetric, by the variational characterization. -/
theorem Network.effectiveConductance_symm (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hr' : ∀ v : V, G.Reaches v b ∨ G.Reaches v a) :
    G.effectiveConductance a b hne hr = G.effectiveConductance b a hne.symm hr' := by
  let u := G.unitPotential a b hne hr
  let w := G.unitPotential b a hne.symm hr'
  have hu : G.IsUnitPotential a b u := G.unitPotential_spec a b hne hr
  have hw : G.IsUnitPotential b a w := G.unitPotential_spec b a hne.symm hr'
  have h1 : (1 : ℝ) - w a = 1 := by rw [hw.2.1, sub_zero]
  have h2 : (1 : ℝ) - w b = 0 := by rw [hw.1, sub_self]
  have h3 : (1 : ℝ) - u b = 1 := by rw [hu.2.1, sub_zero]
  have h4 : (1 : ℝ) - u a = 0 := by rw [hu.1, sub_self]
  apply le_antisymm
  · calc
      _ ≤ G.energy (fun v => 1 - w v) :=
        G.effectiveConductance_le_energy a b hne hr _ h1 h2
      _ = G.energy w := G.energy_const_sub w 1
      _ = _ := (G.effectiveConductance_eq_energy b a hne.symm hr').symm
  · calc
      _ ≤ G.energy (fun v => 1 - u v) :=
        G.effectiveConductance_le_energy b a hne.symm hr' _ h3 h4
      _ = G.energy u := G.energy_const_sub u 1
      _ = _ := (G.effectiveConductance_eq_energy a b hne hr).symm

/-- The real resistance is symmetric when the poles are connected. -/
theorem Network.effectiveResistance_symm (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hr' : ∀ v : V, G.Reaches v b ∨ G.Reaches v a)
    (hab : G.Reaches a b) (hba : G.Reaches b a) :
    G.effectiveResistance a b hne hr hab =
      G.effectiveResistance b a hne.symm hr' hba := by
  unfold Network.effectiveResistance
  rw [G.effectiveConductance_symm a b hne hr hr']

/-- Under access to the boundary, zero conductance is exactly disconnection
    of the two poles. The proof uses a zero-energy component indicator. -/
theorem Network.effectiveConductance_eq_zero_iff (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hr = 0 ↔ ¬ G.Reaches a b := by
  classical
  constructor
  · intro hz hab
    have hp := G.effectiveConductance_pos a b hne hr hab
    linarith
  · intro hn
    let w : V → ℝ := fun v => if G.Reaches v b then 0 else 1
    have hwa : w a = 1 := by simp [w, hn]
    have hbb : G.Reaches b b := Relation.ReflTransGen.refl
    have hwb : w b = 0 := by simp [w, hbb]
    have hz : ∀ e : E, G.current w e = 0 := by
      intro e
      have hs : G.Step (G.tail e) (G.head e) := ⟨e, rfl, rfl⟩
      have he : G.Reaches (G.tail e) b ↔ G.Reaches (G.head e) b := by
        constructor
        · intro ht
          exact Relation.ReflTransGen.head (show G.Adj (G.head e) (G.tail e) from Or.inr hs) ht
        · intro hh
          exact Relation.ReflTransGen.head (show G.Adj (G.tail e) (G.head e) from Or.inl hs) hh
      simp [Network.current, w, he]
    have hE := (G.energy_eq_zero_iff w).2 hz
    have hle := G.effectiveConductance_le_energy a b hne hr w hwa hwb
    rw [hE] at hle
    exact le_antisymm hle (G.effectiveConductance_nonneg a b hne hr)

end Theorie.Reseaux
