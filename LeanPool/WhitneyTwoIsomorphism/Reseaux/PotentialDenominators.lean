/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DeterminantDirichlet
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EffectiveResistanceProperties

/-! # Common integral multipliers of currents and potentials
A grounded potential has integral multiples exactly when its edge currents do,
provided all vertices reach the ground. No harmonicity is needed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*}

/-- A natural multiplier clears every real value in an indexed family. -/
def ClearsDenominators (D : ℕ) (u : V → ℝ) : Prop :=
  ∀ v, ∃ z : ℤ, (D : ℝ) * u v = (z : ℝ)

theorem clearsDenominators_zero (u : V → ℝ) : ClearsDenominators 0 u := by
  intro v
  exact ⟨0, by simp⟩

theorem clearsDenominators_iff_exists_vector (D : ℕ) (u : V → ℝ) :
    ClearsDenominators D u ↔ ∃ z : V → ℤ, ∀ v, (D : ℝ) * u v = (z v : ℝ) := by
  classical
  constructor
  · intro h
    choose z hz using h
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩ v
    exact ⟨z v,hz v⟩

theorem ClearsDenominators.of_dvd {D K : ℕ} {u : V → ℝ}
    (h : ClearsDenominators D u) (hd : D ∣ K) : ClearsDenominators K u := by
  obtain ⟨k,rfl⟩ := hd
  intro v
  obtain ⟨z,hz⟩ := h v
  refine ⟨(k : ℤ)*z,?_⟩
  calc
    ((D*k : ℕ) : ℝ) * u v = (k : ℝ) * ((D : ℝ) * u v) := by push_cast; ring
    _ = _ := by rw [hz, Int.cast_mul, Int.cast_natCast]

theorem Network.clearsDenominators_current (G : Network V E) (D : ℕ) (u : V → ℝ)
    (h : ClearsDenominators D u) : ClearsDenominators D (G.current u) := by
  have hh : ∀ v, ∃ z : ℤ, ((D : ℤ) : ℝ) * u v = (z : ℝ) := by
    simpa only [ClearsDenominators, Int.cast_natCast] using h
  simpa only [ClearsDenominators, Int.cast_natCast] using
    G.current_integral_of_potential_integral u (D : ℤ) hh

/-- Undirected propagation of integral multiples, including reverse traversals. -/
theorem Network.clearsPotential_of_reaches (G : Network V E) (D : ℕ) (u : V → ℝ)
    (he : ClearsDenominators D (G.current u)) {a b : V} (hr : G.Reaches a b)
    (hb : ∃ z : ℤ, (D : ℝ) * u b = (z : ℝ)) :
    ∃ z : ℤ, (D : ℝ) * u a = (z : ℝ) := by
  change Relation.ReflTransGen G.Adj a b at hr
  refine hr.head_induction_on hb ?_
  intro x y hxy _ ih
  obtain ⟨z,hz⟩ := ih
  change G.Step x y ∨ G.Step y x at hxy
  rcases hxy with ⟨e,ht,hh⟩ | ⟨e,ht,hh⟩
  · obtain ⟨k,hk⟩ := he e
    rw [Network.current, ht, hh, mul_sub] at hk
    refine ⟨k+z,?_⟩
    rw [Int.cast_add]
    linarith only [hk,hz]
  · obtain ⟨k,hk⟩ := he e
    rw [Network.current, ht, hh, mul_sub] at hk
    refine ⟨z-k,?_⟩
    rw [Int.cast_sub]
    linarith only [hk,hz]

theorem Network.clearsDenominators_grounded_iff (G : Network V E)
    (D : ℕ) (u : V → ℝ) (b : V) (hb : u b = 0)
    (hr : ∀ v, G.Reaches v b) :
    ClearsDenominators D u ↔ ClearsDenominators D (G.current u) := by
  constructor
  · exact G.clearsDenominators_current D u
  · intro h v
    exact G.clearsPotential_of_reaches D u h (hr v) ⟨0,by simp [hb]⟩

theorem Network.current_div_potential (G : Network V E)
    (u : V → ℝ) (c : ℝ) (e : E) :
    G.current (fun v => u v / c) e = G.current u e / c := by
  simp only [Network.current, sub_div]

variable [Fintype V] [Fintype E]

/-- Grounded potential carrying unit net current at a, zero net current
away from the terminals. The sink flux is not a separate assumption. -/
def Network.IsUnitCurrentPotential (G : Network V E) (a b : V) (u : V → ℝ) : Prop :=
  u b = 0 ∧ G.divergence u a = 1 ∧
    ∀ v, v ≠ a → v ≠ b → G.divergence u v = 0

omit [Fintype V] in
theorem Network.unitCurrentPotential_unique [Finite V] (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v b) (u w : V → ℝ)
    (hu : G.IsUnitCurrentPotential a b u) (hw : G.IsUnitCurrentPotential a b w) : u = w := by
  let := Fintype.ofFinite V
  apply G.dirichlet_unique ({b} : Set V) u w
  · intro v
    exact ⟨b,by simp,hr v⟩
  · intro v hv
    have he : v = b := by simpa using hv
    subst v
    exact hu.1.trans hw.1.symm
  · intro v hv
    have hb : v ≠ b := by simpa using hv
    by_cases ha : v = a
    · subst v
      exact hu.2.1.trans hw.2.1.symm
    · rw [hu.2.2 v ha hb,hw.2.2 v ha hb]

/-- The selected voltage potential divided by conductance gives unit current. -/
noncomputable def Network.unitCurrentPotential (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) : V → ℝ :=
  fun v =>
    G.unitPotential a b hne (fun x => Or.inr (hr x)) v /
      G.effectiveConductance a b hne (fun x => Or.inr (hr x))

theorem Network.unitCurrentPotential_spec (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.IsUnitCurrentPotential a b (G.unitCurrentPotential a b hne hr) := by
  let hacc : ∀ v, G.Reaches v a ∨ G.Reaches v b := fun v => Or.inr (hr v)
  let u := G.unitPotential a b hne hacc
  let c := G.effectiveConductance a b hne hacc
  have hu : G.IsUnitPotential a b u := G.unitPotential_spec a b hne hacc
  have hc : c ≠ 0 := (G.effectiveConductance_pos a b hne hacc (hr a)).ne'
  change G.IsUnitCurrentPotential a b (fun v => u v / c)
  refine ⟨?_,?_,?_⟩
  · change u b / c = 0
    rw [hu.2.1,zero_div]
  · rw [G.divergence_div]
    change c / c = 1
    exact div_self hc
  · intro v ha hb
    rw [G.divergence_div,hu.2.2 v ha hb,zero_div]

theorem Network.unitCurrentPotential_top (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.unitCurrentPotential a b hne hr a =
      G.effectiveResistance a b hne (fun v => Or.inr (hr v)) (hr a) := by
  unfold Network.unitCurrentPotential Network.effectiveResistance
  rw [(G.unitPotential_spec a b hne (fun v => Or.inr (hr v))).1,one_div]

end Theorie.Reseaux
