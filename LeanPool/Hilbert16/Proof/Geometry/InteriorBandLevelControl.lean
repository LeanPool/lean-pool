/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingBoundary
public import LeanPool.Hilbert16.Proof.Geometry.EdgeHeightBands

/-! Regular levels and complete real-zero coverage in the interior switching bands.
Source: §2.1, lines 179–193, and §2.3, lines 217–222.
DAG node `G04B_InteriorBandLevelControl`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Throughout a closed interval between switching rows, an upper-factor zero has
Chebyshev level strictly between zero and one quarter. Hence every real abscissa
is inside (-1,1) and is regular. For B, use monotonicity of H and H(c_j)=c_j².
Source: §2.1, lines 179–193. -/
theorem interiorBand_zero_regular (s : ℕ) (hs : 2 ≤ s) (j k : Fin (2 * s))
    (F : PerturbationFamily.Component) (hF : F ≠ .C) (p : ℝ × ℝ)
    (hy : p.2 ∈ Icc (level s j) (level s k)) (hz : componentValue s F p = 0) :
    p.1 ∈ Ioo (-1 : ℝ) 1 ∧ deriv (q s) p.1 ≠ 0 := by
  have hj := (heightControl s hs).2.2.2.2.2.2.1 j
  have hk := (heightControl s hs).2.2.2.2.2.2.1 k
  have hb : (9/10 : ℝ) < p.2 ∧ p.2 < 19/20 :=
    ⟨lt_of_lt_of_le hj.1 hy.1, lt_of_le_of_lt hy.2 hk.2⟩
  have hq : 0 < q s p.1 ∧ q s p.1 < 1/4 := by
    cases F with
    | C => exact (hF rfl).elim
    | A =>
      change q s p.1 + p.2 ^ 2 - 1 = 0 at hz
      constructor <;> nlinarith [hb.1, hb.2]
    | B =>
      have hm := (heightControl s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 : H s (level s j) ≤ H s p.2 := hm.monotoneOn
        (by change (1/4 : ℝ) ≤ _; linarith [hj.1])
        (by change (1/4 : ℝ) ≤ _; linarith [hb.1]) hy.1
      have h1 : H s p.2 ≤ H s (level s k) := hm.monotoneOn
        (by change (1/4 : ℝ) ≤ _; linarith [hb.1])
        (by change (1/4 : ℝ) ≤ _; linarith [hk.1]) hy.2
      simp only [H, R_at_level, mul_zero, add_zero] at h0 h1
      change q s p.1 + H s p.2 - 1 = 0 at hz
      dsimp [H] at hz
      constructor <;> nlinarith [hj.1, hj.2, hk.1, hk.2]
  have hl := (chebyshev_levels s (by omega)).2.2.1 (q s p.1) hq.1 hq.2
  change {x | q s x = q s p.1}.Finite ∧ _ at hl
  exact ⟨(hl.2.2 p.1 rfl).1, (hl.2.2 p.1 rfl).2.1⟩

/-- In the odd interior bands every paired factor of R is positive: its two
roots are either both below or both above the given height.
Source: §2.3, lines 217–222. -/
theorem R_positive_in_odd_band (s : ℕ) (hs : 2 ≤ s) (j : Fin (2 * s))
    (hj : j.val + 1 < 2 * s) (ho : Odd j.val) (y : ℝ)
    (hy : y ∈ Ioo (level s j) (level s ⟨j.val + 1, hj⟩)) : 0 < (R s).eval y := by
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := ho
  rw [R_eval_pairs]
  apply Finset.prod_pos
  intro i _
  by_cases hi : i.val ≤ n
  · have h0 := hm.monotone
      (show (⟨2*i.val, by omega⟩ : Fin (2*s)) ≤ j from by change 2*i.val ≤ j.val; omega)
    have h1 := hm.monotone
      (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) ≤ j from
        by change 2*i.val+1 ≤ j.val; omega)
    exact mul_pos (by linarith [hy.1]) (by linarith [hy.1])
  · have h0 := hm.monotone
      (show (⟨j.val+1, hj⟩ : Fin (2*s)) ≤ ⟨2*i.val, by omega⟩ from
        by change j.val+1 ≤ 2*i.val; omega)
    have h1 := hm.monotone
      (show (⟨j.val+1, hj⟩ : Fin (2*s)) ≤ ⟨2*i.val+1, by omega⟩ from
        by change j.val+1 ≤ 2*i.val+1; omega)
    exact mul_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith [hy.2])

/-- All real zeros of the designated factor in an interior band are on the
vertex-deleted boundary. The alternating sign of R makes the other upper factor
negative; the regular-level theorem locates x and the existing roof criterion
then gives actual boundary membership. Source: §2.1 and §2.3, lines 179–222. -/
theorem interiorBand_zero_mem (s : ℕ) (hs : 2 ≤ s) (j : Fin (2 * s))
    (hj : j.val + 1 < 2 * s) (F : PerturbationFamily.Component)
    (hF : F = if Even j.val then .A else .B) (p : ℝ × ℝ)
    (hy : p.2 ∈ Ioo (level s j) (level s ⟨j.val + 1, hj⟩))
    (hz : componentValue s F p = 0) : p ∈ boundary s \ vertices s := by
  have hFC : F ≠ .C := by rw [hF]; split <;> decide
  have hx := (interiorBand_zero_regular s hs j ⟨j.val+1, hj⟩ F hFC p
    (Ioo_subset_Icc_self hy) hz).1
  have hjb := (heightControl s hs).2.2.2.2.2.2.1 j
  have hyb : bottomLevel < p.2 := by dsimp [bottomLevel]; linarith [hy.1, hjb.1]
  have hc : C p < 0 := sub_neg.mpr hyb
  have heps := (heightControl s hs).2.2.2.1
  by_cases he : Even j.val
  · have hFA : F = .A := by simp [hF, he]
    rw [hFA] at hz
    change A s p = 0 at hz
    obtain ⟨n, hn⟩ := he
    let i : Fin s := ⟨n, by omega⟩
    have hi0 : (⟨2*i.val, by omega⟩ : Fin (2*s)) = j := Fin.ext (by dsimp [i]; omega)
    have hi1 : (⟨2*i.val+1, by omega⟩ : Fin (2*s)) = ⟨j.val+1, hj⟩ :=
      Fin.ext (by dsimp [i]; omega)
    have hR := R_negative_in_band s hs i p.2 (by simpa only [hi0, hi1, Set.mem_Ioo] using hy)
    have hb : B s p < 0 := by
      have hm := mul_neg_of_pos_of_neg heps hR
      dsimp [A, B, H] at hz ⊢
      linarith
    refine ⟨upper_signs_mem_boundary s hs p hx hyb hz.le hb.le (Or.inl hz), ?_⟩
    rintro ⟨_, hab | hac | hbc⟩
    · exact (ne_of_lt hb) hab.2
    · exact (ne_of_lt hc) hac.2
    · exact (ne_of_lt hb) hbc.1
  · have hFB : F = .B := by simp [hF, he]
    rw [hFB] at hz
    change B s p = 0 at hz
    have hR := R_positive_in_odd_band s hs j hj (Nat.not_even_iff_odd.mp he) p.2 hy
    have ha : A s p < 0 := by
      have hm := mul_pos heps hR
      dsimp [A, B, H] at hz ⊢
      linarith
    refine ⟨upper_signs_mem_boundary s hs p hx hyb ha.le hz.le (Or.inr hz), ?_⟩
    rintro ⟨_, hab | hac | hbc⟩
    · exact (ne_of_lt ha) hab.1
    · exact (ne_of_lt ha) hac.1
    · exact (ne_of_lt hc) hbc.2

/-- The whole component through an interior-band zero has the same active factor
and stays between the same consecutive rows. This uses the existing active-factor
partition and connected-height confinement. Source: §2.3, lines 217–222. -/
theorem interiorBand_component_mem (s : ℕ) (hs : 2 ≤ s) (j : Fin (2 * s))
    (hj : j.val + 1 < 2 * s) (F : PerturbationFamily.Component)
    (hF : F = if Even j.val then .A else .B) (p : ℝ × ℝ)
    (hy : p.2 ∈ Ioo (level s j) (level s ⟨j.val + 1, hj⟩))
    (hz : componentValue s F p = 0) :
    let E := connectedComponentIn (boundary s \ vertices s) p
    IsComponentEdge s F E ∧ ∀ z ∈ E, level s j < z.2 ∧ z.2 < level s ⟨j.val+1, hj⟩ := by
  dsimp only
  let E := connectedComponentIn (boundary s \ vertices s) p
  have hp := interiorBand_zero_mem s hs j hj F hF p hy hz
  have hpE : p ∈ E := mem_connectedComponentIn hp
  have hE : E ∈ openEdges s := ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨G, hG, _⟩ := edge_unique_component s E hE
  have heq : F = G := by
    by_contra hne
    exact (ne_of_lt (edge_inactive_negative s G E hG p hpE F hne)) hz
  subst G
  have hFC : F ≠ .C := by rw [hF]; split <;> decide
  exact ⟨hG, fun z hz ↦
    ⟨(upperEdge_same_side s F hFC E hG p hpE j).1 hy.1 z hz,
      (upperEdge_same_side s F hFC E hG p hpE ⟨j.val+1, hj⟩).2 hy.2 z hz⟩⟩

end Hilbert16.SamplingData
