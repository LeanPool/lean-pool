/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostRowHeights
public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolationAffine

/-! # Affine positive weights with arbitrary selected corner values

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G03_ChebyshevAffineWeightValues`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set ChebyshevGeometry HostSourceFamily

/-- Assign the varying ratio to any one selected factor at each source corner.
Source: §2.2, lines 199–213. Use the `2s` upper abscissas on each upper row and all
four bottom intersections, including the unused A=C pair. Each row is nonempty and
has at most `2s` nodes. Every enumerated corner lies on this grid. At that point set
the selected factor's datum to its prescribed ratio, and set every other datum to one.
Injectivity of the enumeration makes this assignment well-defined. The last ratio
stays positive for the specified parameter radius. Apply squared interpolation and
its affine identity to obtain constant and linear coefficient polynomials. -/
theorem chebyshevAffineWeightValues (s : ℕ) (hs : 2 ≤ s) (g : Geometry s)
    (p : Fin (size s) → ℝ × ℝ) (hp : Function.Injective p)
    (hp_range : range p = range g.vertex)
    (ν : Fin (size s) → ℝ) (hν : ∀ k, 0 < ν k) (last : Fin (size s))
    (selected : Fin (size s) → Fin 3) :
    ∃ base slope : Fin 3 → MvPolynomial (Fin 2) ℝ,
      ∀ τ : ℝ, |τ| < ν last / 2 →
        let w := fun i ↦ base i + MvPolynomial.C τ * slope i
        (∀ (i : Fin 3) (z : Hilbert16Target.Plane), 0 < MvPolynomial.eval z (w i)) ∧
        (∀ i : Fin 3, (w i).totalDegree ≤ 8 * s - 2) ∧
        (∀ k i, MvPolynomial.eval ![(p k).1, (p k).2] (w i) =
          if i = selected k then ν k + (if k = last then τ else 0) else 1) := by
  classical
  obtain ⟨a, ha, _⟩ := g.unused_bottom_pair
  let c := rowHeight s
  let R : Fin (2 * s + 1) → Finset ℝ := fun j ↦
    if h : j.val = 0 then {-g.halfWidth, g.halfWidth, -a, a}
    else Finset.univ.image (g.upperX ⟨j.val - 1, by omega⟩)
  have hR (j : Fin (2 * s + 1)) : (R j).card ≤ 2 * s := by
    dsimp [R]
    split_ifs
    · have h1 := Finset.card_insert_le (-g.halfWidth) ({g.halfWidth, -a, a} : Finset ℝ)
      have h2 := Finset.card_insert_le g.halfWidth ({-a, a} : Finset ℝ)
      have h3 := Finset.card_insert_le (-a) ({a} : Finset ℝ)
      simp only [Finset.card_singleton] at h3
      omega
    · exact (Finset.card_image_le).trans (by simp)
  have hne (j : Fin (2 * s + 1)) : (R j).Nonempty := by
    dsimp [R]
    split_ifs
    · exact ⟨-g.halfWidth, by simp⟩
    · exact ⟨g.upperX _ ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, by simp, rfl⟩⟩
  have hgrid (k : Fin (size s)) : ∃ j : Fin (2 * s + 1),
      p k = ((p k).1, c j) ∧ (p k).1 ∈ R j := by
    have hv : p k ∈ range g.vertex := hp_range ▸ mem_range_self k
    rw [g.vertex_range] at hv
    rcases hv with hv | hv
    · obtain ⟨j, l, hj⟩ := (g.upper_iff _).mp hv
      let r : Fin (2 * s + 1) := ⟨j.val + 1, by omega⟩
      have hr : r.val ≠ 0 := by dsimp [r]; omega
      have hy : c r = ChebyshevData.level s j := by simp [c, rowHeight, r]
      refine ⟨r, ?_, ?_⟩
      · rw [hj, hy]
      · simp only [R, hr, ↓reduceDIte]
        rw [hj]
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp [r]⟩
    · rcases (g.bottom_iff _).mp hv with h | h
      · exact ⟨0, by simp [h, c, rowHeight], by simp [h, R]⟩
      · exact ⟨0, by simp [h, c, rowHeight], by simp [h, R]⟩
  let d (τ : ℝ) (i : Fin 3) (j : Fin (2 * s + 1)) (x : ℝ) : ℝ :=
    if h : ∃ k, p k = (x, c j) then
      if i = selected h.choose then ν h.choose + (if h.choose = last then τ else 0) else 1
    else 1
  have hd_aff (τ : ℝ) (i : Fin 3) (j : Fin (2 * s + 1)) (x : ℝ) :
      d τ i j x = d 0 i j x + τ * (d 1 i j x - d 0 i j x) := by
    dsimp [d]
    split_ifs <;> ring
  have hratio (τ : ℝ) (hτ : |τ| < ν last / 2) (k : Fin (size s)) :
      0 < ν k + (if k = last then τ else 0) := by
    split_ifs with h
    · subst k
      have ht := (abs_lt.mp hτ).1
      linarith [hν last]
    · simpa using hν k
  have hd_pos (τ : ℝ) (hτ : |τ| < ν last / 2) (i : Fin 3)
      (j : Fin (2 * s + 1)) (x : ℝ) : 0 < d τ i j x := by
    dsimp [d]
    split_ifs with h hi hk
    · simpa only [ite_eq_left hk] using hratio τ hτ h.choose
    · simpa using hν h.choose
    all_goals norm_num
  have hd_value (τ : ℝ) (i : Fin 3) (k : Fin (size s))
      (j : Fin (2 * s + 1)) (h : p k = ((p k).1, c j)) :
      d τ i j (p k).1 =
        if i = selected k then ν k + (if k = last then τ else 0) else 1 := by
    have hex : ∃ l, p l = ((p k).1, c j) := ⟨k, h⟩
    have heq : hex.choose = k := hp (hex.choose_spec.trans h.symm)
    simp only [d, dite_eq_left hex, heq]
  let base := fun i ↦ positiveInterpolant c R (d 0 i)
  let slope := fun i ↦ positiveInterpolant c R (fun j x ↦ d 1 i j x - d 0 i j x)
  have hid (τ : ℝ) (i : Fin 3) : positiveInterpolant c R (d τ i) =
      base i + MvPolynomial.C τ * slope i := by
    rw [← positiveInterpolant_affine c R hne]
    congr 1
    funext j x
    exact hd_aff τ i j x
  refine ⟨base, slope, ?_⟩
  intro τ hτ
  dsimp only
  have hw (i : Fin 3) := positiveInterpolation s hs c (rowHeight_injective s) R hR
    (d τ i) (fun j x _ ↦ hd_pos τ hτ i j x)
  dsimp only at hw
  simp only [hid] at hw
  refine ⟨fun i ↦ (hw i).1, fun i ↦ (hw i).2.2, ?_⟩
  intro k i
  obtain ⟨j, hj, hx⟩ := hgrid k
  have he := (hw i).2.1 j _ hx
  have hc : ![(p k).1, (p k).2] =
      (fun r : Fin 2 ↦ if r = 0 then (p k).1 else c j) := by
    have hy := congrArg Prod.snd hj
    ext r
    fin_cases r <;> simp [hy]
  rw [hc, he, hd_value τ i k j hj]

end Hilbert16
