/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingSigns

/-! Isolating the prescribed sampling row inside each interior band.
Source: §2.3, lines 219–222. DAG node `G04B_InteriorBandSampleRows`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- An A sample height lies strictly between its two switching levels. -/
theorem d_between_levels (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    level s ⟨2*i.val, by omega⟩ < d s i ∧
      d s i < level s ⟨2*i.val+1, by omega⟩ := by
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  have h := hm (show (⟨2*i.val, by omega⟩ : Fin (2*s)) <
    ⟨2*i.val+1, by omega⟩ from by simp)
  dsimp [d]
  constructor <;> linarith

/-- An interior B sample height lies strictly between its two switching levels. -/
theorem e_between_levels (s : ℕ) (hs : 2 ≤ s) (i : Fin (s + 1))
    (h0 : i.val ≠ 0) (hi : i.val ≠ s) :
    level s ⟨2*i.val-1, by omega⟩ < e s i ∧
      e s i < level s ⟨2*i.val, by omega⟩ := by
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  have h := hm (show (⟨2*i.val-1, by omega⟩ : Fin (2*s)) <
    ⟨2*i.val, by omega⟩ from by change 2*i.val-1 < 2*i.val; omega)
  simp only [e, dite_eq_right h0, dite_eq_right hi]
  constructor <;> linarith

/-- No other A sampling height occurs inside a specified A band. -/
theorem d_band_index (s : ℕ) (hs : 2 ≤ s) (i k : Fin s)
    (h : level s ⟨2 * i.val, by omega⟩ < d s k ∧
      d s k < level s ⟨2 * i.val + 1, by omega⟩) : k = i := by
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  have hk := d_between_levels s hs k
  rcases lt_trichotomy k i with hki | hki | hik
  · have ho := hm (show (⟨2*k.val+1, by omega⟩ : Fin (2*s)) <
      ⟨2*i.val, by omega⟩ from by change 2*k.val+1 < 2*i.val; omega)
    linarith [hk.2, h.1]
  · exact hki
  · have ho := hm (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) <
      ⟨2*k.val, by omega⟩ from by change 2*i.val+1 < 2*k.val; omega)
    linarith [hk.1, h.2]

/-- No endpoint B height or other interior B height occurs in a middle B band. -/
theorem e_band_index (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) (k : Fin (s + 1))
    (h : level s ⟨2 * i.val + 1, by omega⟩ < e s k ∧
      e s k < level s ⟨2 * i.val + 2, by omega⟩) : k.val = i.val + 1 := by
  have hl := (heightControl s hs).2.2.2.2.2.2.1
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  by_cases hk0 : k.val = 0
  · have hk : e s k = 89/100 := by simp [e, hk0]
    have := (hl ⟨2*i.val+1, by omega⟩).1
    linarith [h.1]
  by_cases hks : k.val = s
  · have hk : e s k = 97/100 := by
      simp only [e, dite_eq_right hk0, dite_eq_left hks]
    have := (hl ⟨2*i.val+2, by omega⟩).2
    linarith [h.2]
  have hk := e_between_levels s hs k hk0 hks
  rcases lt_trichotomy k.val (i.val+1) with hki | hki | hik
  · have ho := hm (show (⟨2*k.val, by omega⟩ : Fin (2*s)) <
      ⟨2*i.val+1, by omega⟩ from by change 2*k.val < 2*i.val+1; omega)
    linarith [hk.2, h.1]
  · exact hki
  · have ho := hm (show (⟨2*i.val+2, by omega⟩ : Fin (2*s)) <
      ⟨2*k.val-1, by omega⟩ from by change 2*i.val+2 < 2*k.val-1; omega)
    linarith [hk.1, h.2]

/-- On an A edge confined to its band, the full sample union is precisely the
intersection with the designated A row. Inactive sample types are excluded by signs. -/
theorem a_band_sample_row (s : ℕ) (hs : 2 ≤ s) (i : Fin s)
    (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s .A E)
    (hband : ∀ p ∈ E, level s ⟨2 * i.val, by omega⟩ < p.2 ∧
      p.2 < level s ⟨2 * i.val + 1, by omega⟩) :
    edgeSamples s E = E ∩ {p | p.2 = d s i} := by
  ext p
  constructor
  · rintro ⟨hp, (hA | hB) | hC⟩
    · obtain ⟨⟨k, hk⟩, _⟩ := hA
      have hki := d_band_index s hs i k (hk ▸ hband p hp)
      exact ⟨hp, hk.trans (congrArg (d s) hki)⟩
    · exact False.elim ((ne_of_lt ((sampling_signs s hs).2.1 p hB).2.1) (hE.2.2 hp))
    · exact False.elim ((ne_of_lt ((sampling_signs s hs).2.2 p hC).2.1) (hE.2.2 hp))
  · rintro ⟨hp, hy⟩
    exact ⟨hp, Or.inl (Or.inl ⟨⟨i, hy⟩, hE.2.2 hp⟩)⟩

/-- On a middle B edge, the full sample union is precisely the designated B row. -/
theorem b_band_sample_row (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1))
    (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s .B E)
    (hband : ∀ p ∈ E, level s ⟨2 * i.val + 1, by omega⟩ < p.2 ∧
      p.2 < level s ⟨2 * i.val + 2, by omega⟩) :
    edgeSamples s E = E ∩ {p | p.2 = e s ⟨i.val+1, by omega⟩} := by
  ext p
  constructor
  · rintro ⟨hp, (hA | hB) | hC⟩
    · exact False.elim ((ne_of_lt ((sampling_signs s hs).1 p hA).2.1) (hE.2.2 hp))
    · obtain ⟨⟨k, hk⟩, _⟩ := hB
      have hki : k = ⟨i.val+1, by omega⟩ :=
        Fin.ext (e_band_index s hs i k (hk ▸ hband p hp))
      exact ⟨hp, hk.trans (congrArg (e s) hki)⟩
    · exact False.elim ((ne_of_lt ((sampling_signs s hs).2.2 p hC).2.2) (hE.2.2 hp))
  · rintro ⟨hp, hy⟩
    exact ⟨hp, Or.inl (Or.inr ⟨⟨⟨i.val+1, by omega⟩, hy⟩, hE.2.2 hp⟩)⟩

end Hilbert16.SamplingData
