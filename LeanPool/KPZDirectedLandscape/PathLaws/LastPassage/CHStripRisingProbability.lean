/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallStripCoupling
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHRisingBridgeNoWallMass

/-! # CH strip rising probability -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.13, (46). Condition on strict order and clearance
of the original wall on `[0, 1] ∪ [T - 1, T]`. The bottom bridge strictly
exceeds both raised heights with one uniform positive probability bound.
Paper row `j` is Lean row `n + 1 - j`, so the bottom row is `0` and the top
row is `Fin.last n`.

In the approved Proposition 5.6 scope, `T = r - ℓ`, the separation
`sup I₁ + 3 ≤ inf I₂` gives `3 ≤ T`, and `U = sup I₂ - inf I₁` bounds `T`
above. The wall is written in elapsed time. The guards on `M` and the
endpoint range record Definition 5.3. The estimate uses endpoint order and
wall clearance regardless of the endpoint range and needs only `0 ≤ K`.
The coupling identifies the literal conditioning event almost surely with a
measurable representative using the Lipschitz majorant and endpoint
clearance, so wall measurability serves as a source guard. -/
theorem ch_strip_rising_probability (U : ℝ) (K : ℝ≥0) (n : ℕ) (_hK : 0 < K) :
    ∃ p : ℝ≥0∞, 0 < p ∧
      ∀ (T : ℝ) (hT : 3 ≤ T) (_hTU : T ≤ U) (M : ℝ) (_hM : 0 < M)
        (f : ℝ → ℝ) (_hf : Measurable (fun t : Icc (0 : ℝ) T => f t))
        (_hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) g ∧
          (∀ t ∈ Icc 0 T, f t ≤ g t) ∧
          (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) v →
            (∀ t ∈ Icc 0 T, f t ≤ v t) → ∀ t ∈ Icc 0 T, g t ≤ v t) ∧
          LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
        (x y : Fin (n + 1) → ℝ) (_hx : StrictMono x) (_hy : StrictMono y)
        (_hfx : f 0 < x 0) (_hfy : f T < y 0)
        (_hXYM : -M ≤ min (x 0) (y 0) ∧ min (x 0) (y 0) <
          max (x (Fin.last n)) (y (Fin.last n)) ∧
          max (x (Fin.last n)) (y (Fin.last n)) ≤ M),
        let hpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
        let I := Icc (0 : ℝ) T
        let t₁ : I := ⟨1, by constructor <;> linarith only [hT]⟩
        let t₂ : I := ⟨T - 1, by constructor <;> linarith only [hT]⟩
        let L := Fin (n + 1) → C(I, ℝ)
        let μ := Measure.pi (fun i =>
          (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure C(I, ℝ)))
        let A : Set L :=
          {P | (∀ t : I, (t.val ≤ 1 ∨ T - 1 ≤ t.val) → StrictMono (fun i => P i t)) ∧
            ∀ t : I, (t.val ≤ 1 ∨ T - 1 ≤ t.val) → f t < P 0 t}
        p < (cond μ A) {P : L | f 0 + (K : ℝ) < P 0 t₁ ∧ f T + (K : ℝ) < P 0 t₂} := by
  -- Fix the mass from (47) uniformly in the duration and corridor heights.
  obtain ⟨p, hp, hm⟩ := ch_rising_bridge_no_wall_mass U (K : ℝ) n K.coe_nonneg
  refine ⟨p, hp, ?_⟩
  intro T hT hTU M hM f hf hCM x y hx hy hfx hfy hXYM hpos I t₁ t₂ L μ A
  -- The endpoint slope bounds control the wall displacement in Figure 6.
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  have hWall : |f T - f 0| ≤ (K : ℝ) * T := by
    have h₀ := ch_leastConcaveMajorant_endpoint_bound hpos f g hg hfg hleast K hLip 0
      ⟨le_rfl, hpos.le⟩
    have hT' := ch_leastConcaveMajorant_endpoint_bound hpos f g hg hfg hleast K hLip T
      ⟨hpos.le, le_rfl⟩
    have hleft := h₀.trans (min_le_right _ _)
    have hright := hT'.trans (min_le_left _ _)
    simp only [sub_zero] at hleft hright
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Row i is lowered to f(endpoint) - 1/2 - (n - i), the corridor endpoint.
  let x' (i : Fin (n + 1)) : ℝ := f 0 - 1/2 - n + i.val
  let y' (i : Fin (n + 1)) : ℝ := f T - 1/2 - n + i.val
  have hIncreasing (a : ℝ) : StrictMono (fun i : Fin (n + 1) => a + (i.val : ℝ)) := by
    intro i j hij
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact add_lt_add_right hij' a
  have hLower (a : ℝ) (i : Fin (n + 1)) : a - 1/2 - n + i.val < a := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [hi]
  have hxx (i : Fin (n + 1)) : x' i ≤ x i :=
    ((hLower (f 0) i).trans (hfx.trans_le (hx.monotone (Fin.zero_le i)))).le
  have hyy (i : Fin (n + 1)) : y' i ≤ y i :=
    ((hLower (f T) i).trans (hfy.trans_le (hy.monotone (Fin.zero_le i)))).le
  let μ' : Measure L := Measure.pi (fun i =>
    (brownianBridgeLaw hpos (x' i) (y' i) standardWienerPathLaw : Measure C(I, ℝ)))
  let B : Set L := {P | ∀ t : I, (t.val ≤ 1 ∨ T - 1 ≤ t.val) →
    StrictMono (fun i => P i t)}
  let H : Set L := {P | f 0 + (K : ℝ) < P 0 t₁ ∧ f T + (K : ℝ) < P 0 t₂}
  -- Figure 6 and (47), via ch_rising_bridge_no_wall_mass, bound the normalized lower marginal.
  have hMass : p < (cond μ' B) H := (hm hT hTU (f 0) (f T) hWall).2.2.2
  -- Apply the proved two-strip, measurable-wall extension of the monotonicities in Lemmas 2.6–2.7.
  obtain ⟨Q, hfst, hsnd, hord⟩ :=
    brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_measurable_wall
      T hT n f K ⟨g, hg, hfg, hleast, hLip⟩ x' y' x y (hIncreasing _) (hIncreasing _)
      hx hy hfx hfy hxx hyy
  let ρ : Measure (L × L) := Q
  have hfst' : ρ.map Prod.fst = cond μ' B := hfst
  have hsnd' : ρ.map Prod.snd = cond μ A := hsnd
  have hEval (t : I) : Measurable (fun P : L => P 0 t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0)
  have hH : MeasurableSet H := (measurableSet_lt measurable_const (hEval t₁)).inter
    (measurableSet_lt measurable_const (hEval t₂))
  have hOrdered : ∀ᵐ Z ∂ρ, ∀ i t, Z.1 i t ≤ Z.2 i t := by
    apply (ae_iff_measure_eq
      (PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1)
        T).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hord
  -- On ordered pairs, the same two strict tests pass to the upper rows.
  have hCompare : (cond μ' B) H ≤ (cond μ A) H := by
    rw [← hfst', ← hsnd', Measure.map_apply measurable_fst hH,
      Measure.map_apply measurable_snd hH]
    apply measure_mono_ae
    filter_upwards [hOrdered] with Z hZ h
    change f 0 + (K : ℝ) < Z.1 0 t₁ ∧ f T + (K : ℝ) < Z.1 0 t₂ at h
    exact ⟨h.1.trans_le (hZ 0 t₁), h.2.trans_le (hZ 0 t₂)⟩
  exact hMass.trans_le hCompare

end PathLaws.DL
