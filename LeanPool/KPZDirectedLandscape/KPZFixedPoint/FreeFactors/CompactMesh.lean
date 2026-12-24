/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.RootFactors
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.FreeMesh
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.FactorLp
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.ShiftBounds
import Mathlib.Tactic.Linarith

/-! Compact phase coordinates and weighted decay on the entire mesh half-line. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedFactors_time_rounding (ε : TASEP.Positive) (S : ℝ) (hS : 0 ≤ S) :
    let d := ⌊S / ε.val⌋.toNat
    ε.val * (d : ℝ) ≤ S ∧ S < ε.val * (d : ℝ) + ε.val := by
  dsimp only
  have hn := Int.floor_nonneg.mpr (div_nonneg hS ε.property.le)
  have he : (⌊S / ε.val⌋.toNat : ℝ) = (⌊S / ε.val⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [he]
  have hl := (le_div_iff₀ ε.property).mp (Int.floor_le (S / ε.val))
  have hu := (div_lt_iff₀ ε.property).mp (Int.lt_floor_add_one (S / ε.val))
  constructor <;> linarith only [hl, hu]

theorem packedFactors_remaining_pos (ε : TASEP.Positive) {n : ℕ} {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) (hn : T < ε.val * (n : ℝ)) :
    0 < n - ⌊S / ε.val⌋.toNat := by
  have hd := (packedFactors_time_rounding ε S hS).1
  have hlt : (⌊S / ε.val⌋.toNat : ℝ) < (n : ℝ) :=
    lt_of_mul_lt_mul_left (hd.trans_lt (hST.trans_lt hn)) ε.property.le
  exact Nat.sub_pos_of_lt (by exact_mod_cast hlt)

theorem packedFactors_phase_box {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ε : TASEP.Positive), Real.sqrt ε.val ≤ 1 →
      ∀ (i : Fin m) (z v S : ℝ) (n n' : ℕ+),
        (n.val : ℤ) = TASEP.observationLabel h ε r (ξ i) (b i) →
        |z| ≤ R → |v - b i| ≤ L → 0 ≤ S → S ≤ R →
        n'.val + ⌊S / ε.val⌋.toNat = n.val →
        let y := packedStart h ε z - 2 * (⌊S / ε.val⌋.toNat : ℤ)
        let p := packedCell h ε (ξ i) (b i) v
        |airySpatialCoord ε y p - (ξ i + h.time 0 + S)| ≤ K * Real.sqrt ε.val ∧
        |airyHeightCoord ε r n' y p - (z - v)| ≤ K * Real.sqrt ε.val ∧
        |airySpatialCoord ε y p| ≤ K ∧ |airyHeightCoord ε r n' y p| ≤ K := by
  let W := 5 + R + L + |h.height 0| + ∑ j, |h.height j|
  let V := ∑ j, (|ξ j + h.time 0| + |b j|)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg (b j))
  refine ⟨W + V + R + L + 3, by linarith only [hW, hV, hR, hL], ?_⟩
  intro ε hδ i z v S n n' hn hz hv hS hSR hrem
  dsimp only
  let δ := Real.sqrt ε.val
  have hd0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ' : ε.val ≤ δ := by
    nlinarith only [Real.sq_sqrt ε.property.le, mul_nonneg hd0 (sub_nonneg.mpr hδ)]
  have hi : |ξ i + h.time 0| + |b i| ≤ V :=
    Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (ξ j + h.time 0)) (abs_nonneg (b j)))
      (Finset.mem_univ i)
  have hb : |b i| ≤ V := by linarith only [hi, abs_nonneg (ξ i + h.time 0)]
  have hx : |ξ i + h.time 0| ≤ V := by linarith only [hi, abs_nonneg (b i)]
  have hv' : |v| ≤ L + V := calc
    |v| = |v - b i + b i| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hv hb)
  have he := packedFactors_spatial_error h ε (ξ i) (b i) z v hδ
  have he' : _ ≤ δ * W / 2 := he.trans (by
    dsimp only [W]
    gcongr)
  have hh := packedFactors_height_error h ε r (ξ i) (b i) z v n hn
  obtain ⟨hX, hH⟩ := airyCoords_remaining_label ε r n n' (packedStart h ε z)
    (packedCell h ε (ξ i) (b i) v) _ hrem
  rw [hX, hH]
  obtain ⟨hl, hu⟩ := packedFactors_time_rounding ε S hS
  have hd : |ε.val * (⌊S / ε.val⌋.toNat : ℝ) - S| ≤ δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hu, hδ']
  have heS : |airySpatialCoord ε (packedStart h ε z) (packedCell h ε (ξ i) (b i) v) +
      ε.val * (⌊S / ε.val⌋.toNat : ℝ) - (ξ i + h.time 0 + S)| ≤ δ * (W / 2 + 1) := by
    rw [show ∀ x a t s : ℝ, x + a - (t + s) = (x - t) + (a - s) from fun _ _ _ _ => by ring]
    exact (abs_add_le _ _).trans ((add_le_add he' hd).trans_eq (by ring))
  have hh' : |z - v| ≤ R + (L + V) := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      (abs_sub_le z 0 v).trans (add_le_add (by simpa only [sub_zero] using hz)
        (by simpa only [zero_sub, abs_neg] using hv'))
  have hx' : |ξ i + h.time 0 + S| ≤ V + R :=
    (abs_add_le _ _).trans (add_le_add hx (by rwa [abs_of_nonneg hS]))
  refine ⟨heS.trans ?_, hh.trans ?_, ?_, ?_⟩
  · have hhK : W / 2 + 1 ≤ W + V + R + L + 3 := by linarith only [hW, hV, hR, hL]
    simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left hhK hd0
  · exact mul_le_mul_of_nonneg_right (by linarith only [hW, hV, hR, hL]) hd0
  · have he1 : δ * (W / 2 + 1) ≤ W / 2 + 1 := mul_le_of_le_one_left (by positivity) hδ
    have H := (abs_add_le
      (airySpatialCoord ε (packedStart h ε z) (packedCell h ε (ξ i) (b i) v) +
        ε.val * (⌊S / ε.val⌋.toNat : ℝ) - (ξ i + h.time 0 + S)) (ξ i + h.time 0 + S)).trans
      (add_le_add (heS.trans he1) hx')
    rw [sub_add_cancel] at H
    linarith only [H, hW, hL]
  · have H := (abs_add_le
      (airyHeightCoord ε r n (packedStart h ε z) (packedCell h ε (ξ i) (b i) v) - (z - v))
      (z - v)).trans (add_le_add hh hh')
    rw [sub_add_cancel] at H
    linarith only [H, hδ, hW]

theorem packedFactors_round_exp {δ c t : ℝ} {j : ℕ}
    (hc : 0 ≤ c) (hδ : δ ≤ 1) (hj : t < δ * ((j : ℝ) + 1)) :
    Real.exp (-c * δ * (j : ℝ)) ≤ Real.exp c * Real.exp (-c * t) := by
  rw [← Real.exp_add]
  have hj' : t - δ * (j : ℝ) ≤ 1 := by nlinarith only [hj, hδ]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hj' hc]

theorem packedFactors_mesh_envelope {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ ε in positiveAtZero, ∀ p : HitPoint,
      |p.1| ≤ R → 0 ≤ p.2.1 → p.2.1 ≤ R → |p.2.2| ≤ R →
      ∀ u ∈ Fredholm.thresholdSet b,
        |packedFreeFactor h ε r ξ b p.1 u| ≤ C * packedFactorsEnvelope b c u ∧
        |packedHittingFactor h ε r ξ b p u| ≤ C * packedFactorsEnvelope b c u := by
  obtain ⟨K, hK, hbox⟩ := packedFactors_phase_box h r ξ b R 0 hR le_rfl
  obtain ⟨C, c, hC, hc, hentry⟩ := scaledDiscreteAiry_compact_decay r K hK.le
  refine ⟨C * Real.exp c, c, by positivity, hc, ?_⟩
  filter_upwards [hentry, packedFactors_labels_large h r ξ b R hR,
    packedHit_sqrt_mesh_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with ε he hn hδ p hz hS hSR hβ u hu
  let i := u.1
  let n₀ := packedLabel h ε r (ξ i) (b i)
  have hn₀ : 0 < n₀ := by
    unfold n₀ packedLabel
    have hi := (hn i).1
    omega
  let n : ℕ+ := ⟨n₀, hn₀⟩
  have hncast : (n.val : ℤ) = TASEP.observationLabel h ε r (ξ i) (b i) :=
    Int.toNat_of_nonneg (hn i).1.le
  let d := ⌊p.2.1 / ε.val⌋.toNat
  have hr : 0 < n₀ - d := packedFactors_remaining_pos ε hS hSR (hn i).2
  let n' : ℕ+ := ⟨n₀ - d, hr⟩
  have hrem : n'.val + d = n.val := by dsimp [n', n]; omega
  have hzero : ⌊(0 : ℝ) / ε.val⌋.toNat = 0 := by simp
  have hfree := hbox ε hδ i p.1 (b i) 0 n n hncast hz (by simp) le_rfl hR
    (by rw [hzero, add_zero])
  simp only [hzero, Nat.cast_zero, mul_zero, sub_zero] at hfree
  have hhit := hbox ε hδ i p.2.2 (b i) p.2.1 n n' hncast hβ (by simp) hS hSR hrem
  obtain ⟨hcell, _, hj⟩ := packedFactors_cell_floor h ε (ξ i) (b i) u.2 (le_of_lt hu)
  let j := ⌊(u.2 - b i) / Real.sqrt ε.val⌋.toNat
  have hround := packedFactors_round_exp hc.le hδ hj
  have hF := he false n (packedStart h ε p.1) (packedCell h ε (ξ i) (b i) (b i))
    hfree.2.2.1 hfree.2.2.2 j
  have hB := he true n' (packedStart h ε p.2.2 - 2 * (d : ℤ))
    (packedCell h ε (ξ i) (b i) (b i)) hhit.2.2.1 hhit.2.2.2 j
  let E := C * Real.exp c * Real.exp (-c * (u.2 - b i))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hshift : C * Real.exp (-c * Real.sqrt ε.val * (j : ℝ)) ≤ E := by
    dsimp only [E]
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left hround hC
  have hw := packedConjugatingWeight_pos ξ u
  have hw1 := packedConjugatingWeight_one_le ξ u
  have hwu := packedFactors_weight_le ξ u
  simp only [packedFactorsEnvelope, ← mul_assoc]
  change _ ≤ E * (1 + u.2 ^ 2) ^ (m + 1) ∧ _ ≤ E * (1 + u.2 ^ 2) ^ (m + 1)
  have hcell' : packedCell h ε (ξ i) (b i) u.2 =
      packedCell h ε (ξ i) (b i) (b i) - (j : ℤ) := hcell
  constructor
  · unfold packedFreeFactor
    dsimp only
    rw [dite_eq_left (show 0 < packedLabel h ε r (ξ u.1) (b u.1) from hn₀),
      abs_div, abs_of_pos hw, hcell']
    exact ((div_le_self (abs_nonneg _) hw1).trans (hF.trans hshift)).trans
      (le_mul_of_one_le_right hE (hw1.trans hwu))
  · unfold packedHittingFactor
    dsimp only
    rw [dite_eq_left (show 0 < packedLabel h ε r (ξ u.1) (b u.1) - ⌊p.2.1 / ε.val⌋.toNat from hr),
      abs_mul, abs_of_pos hw, hcell', mul_comm (packedConjugatingWeight ξ u)]
    exact mul_le_mul (hB.trans hshift) hwu hw.le hE

end KPZDirectedLandscape.KPZFixedPoint
