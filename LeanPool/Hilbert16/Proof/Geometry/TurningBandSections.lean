/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingRows

/-!
# Sampling sets on the two extreme B bands

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–222.
DAG node: `G04B_TurningBandSections`.

These identities separate the elementary sample filtering from the remaining
classification of connected edges and the number of crossings on each edge.
They use the original full sampling sets and require no sign or roof theorem.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- On a B edge only B samples occur. An A sample would be an A=B vertex;
the bottom sample would be a B=C vertex. Both are excluded by the definition
of an open edge. Source: §2.3, lines 217–222. -/
theorem b_edgeSamples_eq (s : ℕ) (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s .B E) :
    edgeSamples s E = E ∩ samplesB s := by
  have hsub : E ⊆ boundary s \ vertices s := by
    obtain ⟨p, hp⟩ := hE.1
    rw [← hp]
    exact connectedComponentIn_subset _ _
  ext p
  constructor
  · rintro ⟨hpE, (hpA | hpB) | hpC⟩
    · exact False.elim ((hsub hpE).2 ⟨(hsub hpE).1, Or.inl ⟨hpA.2, hE.2.2 hpE⟩⟩)
    · exact ⟨hpE, hpB⟩
    · have hp : p = (0, bottomLevel) := hpC
      have hc : C p = 0 := by simp [hp, C]
      exact False.elim ((hsub hpE).2
        ⟨(hsub hpE).1, Or.inr (Or.inr ⟨hE.2.2 hpE, hc⟩)⟩)
  · rintro ⟨hpE, hpB⟩
    exact ⟨hpE, Or.inl (Or.inr hpB)⟩

/-- Every B row except the last lies below the highest switching level.
This follows directly from the midpoint formula and the explicit ordered levels;
the endpoint row is 0.89. Source: §2.3, line 220. -/
theorem e_lt_top_level (s : ℕ) (hs : 2 ≤ s) (i : Fin (s + 1)) (hi : i.val < s) :
    e s i < level s ⟨2 * s - 1, by omega⟩ := by
  have hd : (0 : ℝ) < 40 * s + 20 := by positivity
  have ht : level s ⟨2 * s - 1, by omega⟩ =
      9 / 10 + (2 * (s : ℝ)) / (40 * s + 20) := by
    simp only [level, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [ht]
  by_cases h0 : i.val = 0
  · simp only [e, dite_eq_left h0]
    have hq : (0 : ℝ) ≤ (2 * s) / (40 * s + 20) := by positivity
    linarith
  · rw [e_formula s i h0 (by omega)]
    apply add_lt_add_of_le_of_lt le_rfl
    apply (div_lt_div_iff_of_pos_right hd).mpr
    have hi' : (i.val : ℝ) + 1 ≤ s := by exact_mod_cast hi
    linarith

/-- Every B row except the first lies above the lowest switching level.
The final row is 0.97, while each interior midpoint is above the first level.
Source: §2.3, line 220. -/
theorem first_level_lt_e (s : ℕ) (hs : 2 ≤ s) (i : Fin (s + 1)) (hi : i.val ≠ 0) :
    level s ⟨0, by omega⟩ < e s i := by
  have hd : (0 : ℝ) < 40 * s + 20 := by positivity
  have hlev : level s ⟨0, by omega⟩ = 9 / 10 + 1 / (40 * (s : ℝ) + 20) := by
    simp [level]
  rw [hlev]
  by_cases his : i.val = s
  · simp only [e, dite_eq_right hi, dite_eq_left his]
    have hq : (1 : ℝ) / (40 * s + 20) < 7 / 100 := by
      apply (div_lt_iff₀ hd).mpr
      have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    linarith
  · rw [e_formula s i hi his]
    apply add_lt_add_of_le_of_lt le_rfl
    apply (div_lt_div_iff_of_pos_right hd).mpr
    have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
    linarith

/-- The complete sample set of a B edge above the last switching level is
exactly its intersection with the final prescribed row. The other B rows lie
below that level and A/C samples are excluded by `b_edgeSamples_eq`.
Source: §2.3, line 220. -/
theorem b_top_edgeSamples (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : IsComponentEdge s .B E)
    (htop : ∀ p ∈ E, level s ⟨2 * s - 1, by omega⟩ < p.2) :
    edgeSamples s E = E ∩ {p | p.2 = e s ⟨s, by omega⟩} := by
  rw [b_edgeSamples_eq s E hE]
  ext p
  constructor
  · rintro ⟨hpE, ⟨i, hi⟩, _⟩
    have his : i.val = s := by
      by_contra hn
      have h := e_lt_top_level s hs i (by omega)
      have hp := htop p hpE
      rw [hi] at hp
      exact (not_lt_of_ge h.le) hp
    have he : i = ⟨s, by omega⟩ := Fin.ext his
    exact ⟨hpE, by simpa only [Set.mem_ofPred_eq, he] using hi⟩
  · rintro ⟨hpE, hp⟩
    exact ⟨hpE, ⟨⟨s, by omega⟩, hp⟩, hE.2.2 hpE⟩

/-- The complete sample set of a B edge below the first switching level is
exactly its intersection with the first prescribed row. This applies to both
valley and exterior edges; no endpoint or monotonicity assumption is needed.
Source: §2.3, line 220. -/
theorem b_lower_edgeSamples (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : IsComponentEdge s .B E)
    (hlow : ∀ p ∈ E, p.2 < level s ⟨0, by omega⟩) :
    edgeSamples s E = E ∩ {p | p.2 = e s ⟨0, by omega⟩} := by
  rw [b_edgeSamples_eq s E hE]
  ext p
  constructor
  · rintro ⟨hpE, ⟨i, hi⟩, _⟩
    have hi0 : i.val = 0 := by
      by_contra hn
      have h := first_level_lt_e s hs i hn
      have hp := hlow p hpE
      rw [hi] at hp
      exact (not_lt_of_ge h.le) hp
    have he : i = ⟨0, by omega⟩ := Fin.ext hi0
    exact ⟨hpE, by simpa only [Set.mem_ofPred_eq, he] using hi⟩
  · rintro ⟨hpE, hp⟩
    exact ⟨hpE, ⟨⟨0, by omega⟩, hp⟩, hE.2.2 hpE⟩

end Hilbert16.SamplingData
