/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Transfer
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Edges and weight tests used by the channel list (pl:4431, 4463–4478). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem vmain_shortCut_top {i₀ : ℤ} {ℓ K : ℕ} (h : K ∣ ℓ) :
    shortCut i₀ ℓ K K = i₀ + ℓ := by
  unfold shortCut
  rw [Nat.mul_div_cancel' h]

private theorem vmain_layerBand_mono {L : ℕ} {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    layerBand L b c ⊆ layerBand L a d :=
  fun _ he => ⟨he.1, hab.trans he.2.1, he.2.2.trans_le hcd⟩

private theorem vmain_walk_cost_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b : ℤ}
    {ω η : Config 1} {u v : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hp : IsLayeredWalk L a b p) (h : ∀ e ∈ layerBand L a b, ω e = η e) :
    reducedCost μ t (deriv (slopeCost μ) t) ω p =
      reducedCost μ t (deriv (slopeCost μ) t) η p :=
  tubes_cost_eq_of_darts μ t p (fun d hd => h (tubesDartEdge d) (hp.1 d hd))

/-- The box lower bound reads only the layers of its short interval. -/
theorem vmain_boxLow_congr {μ : PtNorm 1} {t w R B : ℝ} {L ℓ K j : ℕ} {i₀ y₀ g : ℤ}
    {ω η : Config 1}
    (h : ∀ e ∈ layerBand L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)), ω e = η e) :
    BoxLow μ t L i₀ y₀ ℓ K j g w R B ω ↔ BoxLow μ t L i₀ y₀ ℓ K j g w R B η := by
  constructor
  · intro hb z hz z' hz' p hp
    rw [← vmain_walk_cost_congr hp h]
    exact hb z hz z' hz' p hp
  · intro hb z hz z' hz' p hp
    rw [vmain_walk_cost_congr hp h]
    exact hb z hz z' hz' p hp

/-- Agreement on the whole layer band preserves both original-weight tests. -/
theorem vmain_oldTests_congr {μ : PtNorm 1} {t D c₁ PK w R Qs W : ℝ} {L ℓ K : ℕ}
    {i₀ y₀ : ℤ} {Qm : ℕ → ℝ} {ω η : Config 1} (hdiv : K ∣ ℓ)
    (h : ∀ e ∈ layerBand L i₀ (i₀ + ℓ), ω e = η e) :
    ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W ω ↔
      ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W η := by
  have hm := tubes_shortCut_mono i₀ ℓ K
  have hsub {a b : ℕ} (hb : b ≤ K) :
      layerBand L (shortCut i₀ ℓ K a) (shortCut i₀ ℓ K b) ⊆ layerBand L i₀ (i₀ + ℓ) := by
    refine vmain_layerBand_mono ?_ ((hm hb).trans_eq (vmain_shortCut_top hdiv))
    simpa only [shortCut, zero_mul, Nat.cast_zero, add_zero] using hm (Nat.zero_le a)
  have imp (ω η : Config 1) (hag : ∀ e ∈ layerBand L i₀ (i₀ + ℓ), ω e = η e)
      (ho : ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W ω) :
      ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W η := by
    refine ⟨?_, ?_⟩
    · intro j hj g hg z hz
      obtain ⟨ha, hb⟩ := ho.1 j hj g hg z hz
      have hh := hsub (Nat.succ_le_of_lt hj) (a := j)
      constructor
      · intro a ha'
        obtain ⟨p, hp, hv, hc⟩ := ha a ha'
        exact ⟨p, hp, hv, (vmain_walk_cost_congr hp (fun e he => hag e (hh he))) ▸ hc⟩
      · intro b hb'
        obtain ⟨p, hp, hv, hc⟩ := hb b hb'
        exact ⟨p, hp, hv, (vmain_walk_cost_congr hp (fun e he => hag e (hh he))) ▸ hc⟩
    · intro m j hm hj u v p hp hu
      have hc := ho.2 m j hm hj u v p hp hu
      exact (vmain_walk_cost_congr hp (fun e he => hag e (hsub hj he))) ▸ hc
  exact ⟨imp ω η h, imp η ω (fun e he => (h e he).symm)⟩

/-- Every edge between selected box vertices belongs to the common region. -/
theorem vmain_union_edges_subset {μ : PtNorm 1} {t r w R D : ℝ} {L ℓ K : ℕ} {i₀ y₀ : ℤ}
    {A : Finset (ℕ × ℤ × Fin 2)} (hL : 1 ≤ L) (hs : 8 ≤ shortLen L ℓ K) (hdiv : K ∣ ℓ)
    (hA : A ⊆ channelCands K w (scaleW μ r t) D) (hW : 0 < scaleW μ r t)
    (hR : R ≤ scaleW μ r t / 2) :
    edgesWithin L (⋃ a ∈ A, candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R) ⊆
      channelRegion μ t r L i₀ ℓ y₀ D := by
  have hscol (j : ℕ) :
      shortCut i₀ ℓ K (j + 1) * L =
        shortCut i₀ ℓ K j * L + shortLen L ℓ K := by
    simp only [shortCut, shortLen, Nat.cast_add, Nat.cast_mul, add_mul, one_mul]
    ring
  have hv (z : Vertex 1) (hz : z ∈ ⋃ a ∈ A, candidateBox t L i₀ y₀ ℓ K a.1 a.2.1 w R) :
      i₀ * L ≤ z.1 ∧ z.1 < (i₀ + ℓ) * L ∧
        |chanOffset t L i₀ y₀ z| ≤ (D + 1) * scaleW μ r t := by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
    obtain ⟨hja, hga, _⟩ := Finset.mem_product.mp (hA ha) |>.imp_right Finset.mem_product.mp
    have hj := Finset.mem_range.mp hja
    have hgrid := (Finset.mem_filter.mp hga).2
    have hm := tubes_shortCut_mono i₀ ℓ K
    have hLo : i₀ ≤ shortCut i₀ ℓ K a.1 := by
      simpa only [shortCut, zero_mul, Nat.cast_zero, add_zero] using hm (Nat.zero_le a.1)
    have hHi : shortCut i₀ ℓ K (a.1 + 1) ≤ i₀ + ℓ :=
      (hm (Nat.succ_le_of_lt hj)).trans_eq (vmain_shortCut_top hdiv)
    have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg _
    refine ⟨(mul_le_mul_of_nonneg_right hLo hL₀).trans (le_trans ?_ hza.1),
      lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hHi hL₀), ?_⟩
    · simp only [boxLo, le_add_iff_nonneg_right, Int.natCast_nonneg]
    · have hhor := hza.2.1
      unfold boxHi at hhor
      rw [hscol]
      omega
    · have hb := hza.2.2
      have ht := abs_sub_abs_le_abs_sub (chanOffset t L i₀ y₀ z) ((a.2.1 : ℝ) * ⌊w⌋)
      linarith only [hR, hgrid, hb, ht]
  rintro ⟨e, heG⟩ he
  induction e using Sym2.ind with
  | mk u v =>
    obtain ⟨hul, huh, hu⟩ := hv u (he.2 u (Sym2.mem_mk_left _ _))
    obtain ⟨hvl, hvh, hv'⟩ := hv v (he.2 v (Sym2.mem_mk_right _ _))
    have hL' : 0 < (L : ℤ) := by exact_mod_cast hL
    refine ⟨⟨he.1, (Int.le_ediv_iff_mul_le hL').mpr (le_min hul hvl),
      (Int.ediv_lt_iff_lt_mul hL').mpr ((min_le_left _ _).trans_lt huh)⟩, ?_⟩
    let d : (latticeGraph 1).Dart := ⟨(u, v), heG⟩
    have hM := strict_midpoint_offset L i₀ y₀ t d
    have hm : (edgeMidpoint ⟨s(u, v), heG⟩).2 - y₀ -
        t * ((edgeMidpoint ⟨s(u, v), heG⟩).1 - (i₀ : ℝ) * L) =
          (chanOffset t L i₀ y₀ u + chanOffset t L i₀ y₀ v) / 2 := by
      change (edgeMidpoint ⟨s(u, v), heG⟩).2 -
        t * ((edgeMidpoint ⟨s(u, v), heG⟩).1 - (i₀ : ℝ) * L) =
        (y₀ : ℝ) + (chanOffset t L i₀ y₀ u + chanOffset t L i₀ y₀ v) / 2 at hM
      linarith only [hM]
    change |(_ : ℝ) / scaleW μ r t| ≤ D + 1
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW, hm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hu, hv', abs_add_le (chanOffset t L i₀ y₀ u) (chanOffset t L i₀ y₀ v)]

/-- A uniform candidate count from the ratio of the two transverse scales. -/
theorem vmain_channelCands_card_le {K J : ℕ} {w W D : ℝ} (hw : 1 ≤ w)
    (hwW : W ≤ K * 2 * w) (hD : 0 ≤ D) (hJ : 4 * (D + 1) ≤ J) :
    (channelCands K w W D).card ≤ 2 * K * (2 * J * K + 1) := by
  have hfloor : w ≤ 2 * (⌊w⌋ : ℝ) := by
    have hge : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by exact_mod_cast hw)
    have hg : (1 : ℝ) ≤ (⌊w⌋ : ℝ) := by exact_mod_cast hge
    linarith only [Int.lt_floor_add_one w, hg]
  have hfloor₀ : 0 < (⌊w⌋ : ℝ) := by linarith only [hw, hfloor]
  have hsub : candGrid w W D ⊆ Finset.Icc (-(J * K : ℤ)) (J * K : ℤ) := by
    intro g hg
    have hh := (Finset.mem_filter.mp hg).2
    rw [abs_mul, abs_of_pos hfloor₀] at hh
    have hmg : |(g : ℝ)| ≤ J * K := by
      apply le_of_mul_le_mul_right _ hfloor₀
      calc
        _ ≤ (D + 1 / 2) * W := hh
        _ ≤ (D + 1 / 2) * (K * 2 * w) :=
          mul_le_mul_of_nonneg_left hwW (by linarith only [hD])
        _ ≤ (D + 1 / 2) * (K * 2 * (2 * (⌊w⌋ : ℝ))) := by
          gcongr
        _ ≤ (J * K) * (⌊w⌋ : ℝ) := by
          have hg := mul_le_mul_of_nonneg_right
            (show 4 * (D + 1 / 2) ≤ (J : ℝ) by linarith only [hJ])
            (mul_nonneg (Nat.cast_nonneg K) hfloor₀.le)
          convert hg using 1 <;> ring
    obtain ⟨hlo, hhi⟩ := abs_le.mp hmg
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hint : (Finset.Icc (-(J * K : ℤ)) (J * K : ℤ)).card = 2 * J * K + 1 := by
    rw [Int.card_Icc, mul_assoc]
    omega
  have hb := (Finset.card_le_card hsub).trans hint.le
  unfold channelCands
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_univ,
    Fintype.card_fin]
  calc
    _ ≤ K * ((2 * J * K + 1) * 2) :=
      Nat.mul_le_mul_left K (Nat.mul_le_mul_right 2 hb)
    _ = _ := by ring

end FPPCurvature
