/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantProfile
public import LeanPool.NoisyCubicShell.U1.CubicMissingBitObservation

/-! # Cubic Puncture Decoder -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem quadrantSites_contains_diagonal_square {n l : ℕ} (h₀ : 0 < l) (hn : l ≤ n)
    (q : Site) (hq : missingBitNortheastSquare (diagonalSite l) (l / 2) q) :
    q ∈ quadrantSites n :=
  by
  simp only [missingBitNortheastSquare, diagonalSite] at hq
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz, _⟩ := hq
  have hhalf_nat : l / 2 < l := Nat.div_lt_self h₀ (by decide)
  have hhalf : ((l / 2 : ℕ) : ℤ) < (l : ℤ) := by exact_mod_cast hhalf_nat
  have hn' : (l : ℤ) ≤ n := by exact_mod_cast hn
  have hx : q.1 < 0 := by omega
  have hy : q.2.1 < 0 := by omega
  have hq0 : q ≠ 0 := by
    intro h
    subst q
    exact (lt_irrefl _ hx)
  simp only [quadrantSites, mem_erase, mem_product, mem_Icc, mem_singleton]
  exact ⟨hq0, ⟨by omega, hx.le⟩, ⟨by omega, hy.le⟩, hz⟩

/-- The actual joint risk averages the fixed-character risks over uniform finite Haar. -/
private theorem punctureBitRisk_haar_average (S : Finset Site) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (p : Site) (decode : (↥S → Bit) → Bit) :
    bitRisk (punctureMass S u hu hs δ) (fun z => decode (punctureData z))
        (fun z => cubicHaarExtend _ z.2.1 (siteM p)) =
      ∑ g : CubicGroundDual (puncturePacket S),
        cubicHaarMass _ g *
          bitRisk
            (spinDataProduct
              (selectedThermalAtom u hu hs (Subtype.val : ↥(puncturePacket S) → Site))
              (physicalDetectorMass δ))
            (fun z =>
              decode
                (missingBitRead Subtype.val inPuncturePacket (cubicHaarExtend _ g) z.1 z.2))
            (fun _ => cubicHaarExtend _ g (siteM p)) :=
  by
  let H := ↥(puncturePacket S) → Bit
  let G := CubicGroundDual (puncturePacket S)
  let E := ↥S → Bool
  let I (h : H) (g : G) (e : E) :=
    if decode (punctureData (h, g, e)) ≠ cubicHaarExtend _ g (siteM p) then (1 : ℝ) else 0
  let t (h : H) := selectedThermalAtom u hu hs (Subtype.val : ↥(puncturePacket S) → Site) h
  let w (g : G) := cubicHaarMass _ g
  let d (e : E) := physicalDetectorMass δ e
  have hl :
    bitRisk (punctureMass S u hu hs δ) (fun z => decode (punctureData z))
        (fun z => cubicHaarExtend _ z.2.1 (siteM p)) =
      ∑ h : H, ∑ g : G, ∑ e : E, w g * (t h * d e * I h g e) :=
    by
    unfold bitRisk finiteEventMass
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => sum_congr rfl fun e _ => ?_
    by_cases he : decode (punctureData (h, g, e)) = cubicHaarExtend _ g (siteM p)
    · simp [I, he]
    · simp [I, he, punctureMass, spinDataProduct, t, w, d]
      ring
  rw [hl, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  unfold bitRisk finiteEventMass
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr (by ext h; simp only [mem_univ]) fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hd :
    missingBitRead Subtype.val inPuncturePacket (cubicHaarExtend _ g) h e =
      punctureData (h, g, e) :=
    rfl
  simp only [hd]
  by_cases he : decode (punctureData (h, g, e)) = cubicHaarExtend _ g (siteM p)
  · simp [I, he]
  · simp [I, he, spinDataProduct, t, w, d]

/-- Uniform single-offset decoding in the actual finite punctured quadrant. -/
theorem punctureDiagonalDecoder_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ n l : ℕ,
          0 < l →
            l ≤ n →
              ∃ decode : (↥(quadrantSites n) → Bit) → Bit,
                bitRisk (punctureMass (quadrantSites n) u hu hs δ)
                    (fun z => decode (punctureData z))
                    (fun z => cubicHaarExtend _ z.2.1 (siteM (diagonalSite l))) ≤
                  D / (1 + (l : ℝ)) ^ k :=
  by
  obtain ⟨D, hD, hDall⟩ := missingBitObservation_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨D, hD, ?_⟩
  intro n l hl hn
  let S := quadrantSites n
  have hcover (q : Site) (hq : missingBitNortheastSquare (diagonalSite l) (l / 2) q) :
    ∃ i : ↥S, (inPuncturePacket i).val = q :=
    ⟨⟨q, quadrantSites_contains_diagonal_square hl hn q hq⟩, rfl⟩
  obtain ⟨decode, hdecode⟩ :=
    hDall (Subtype.val : ↥(puncturePacket S) → Site) inPuncturePacket (diagonalSite l) l
      hcover
  refine ⟨decode, ?_⟩
  rw [punctureBitRisk_haar_average]
  calc
    _ ≤
        ∑ g : CubicGroundDual (puncturePacket S),
          cubicHaarMass _ g * (D / (1 + (l : ℝ)) ^ k) :=
      by
      refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (cubicHaarMass_nonneg _ _)
      exact hdecode (cubicHaarExtend _ g)
    _ = _ := by rw [← sum_mul, cubicHaarMass_total, one_mul]

end
end U1.N5
