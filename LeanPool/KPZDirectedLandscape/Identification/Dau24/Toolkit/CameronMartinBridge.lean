/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.CameronMartinWiener
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability

/-!
# Dau24 toolkit: Cameron–Martin for a bridge under a tent shift (DAU-L33)

Dau24 Lemma 3.3 (dau 858–895), for one line (`k = 1`). On `[s, t]` with interior times
`s < a ≤ b < t` (Dau24: `[-s, s]` with interior times `0 ≤ t`), the tent `dau24Tent` of height
`c` vanishes at `s` and `t`, equals `c` on `[a, b]` and is linear on `[s, a]` and `[b, t]`
(Dau24's `f^{α,β}` with `c = α + β`).

* `dau24_bridge_map_add_tent`: for the variance-`v` bridge `μ` from `x` to `y` on `[s, t]`,
  the law of `X + tent_c` is `μ` with density
  `exp ((c (X a - x) / (a - s) + c (X b - y) / (t - b)) / v
    - (c² / (a - s) + c² / (t - b)) / (2 v))`.
  With `c` replaced by `-c` and `v = 2` this is Dau24 (21).
* `dau24_bridge_tent_shift_lower`: the conditioned form (20): if `E` is closed under adding the
  tent (e.g. `NI(g, J)` with `c ≥ 0`, `dau24_avoid_add_tent`), then
  `μ(E ∩ {X - tent_c ∈ S}) ≥ (inf over S ∩ E of the density at -c) · μ(S ∩ E)`.

Proof: the tent is the bridge image of a Cameron–Martin shift of the Wiener path vanishing at
the terminal time, so `dau24_map_add_cmShift` transfers through the bridge map.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

/-- The tent on `[s, t]`: `0` at `s` and `t`, equal to `c` on `[a, b]`, linear in between. -/
@[expose] noncomputable def dau24Tent (s t a b c : ℝ) : C(Set.Icc s t, ℝ) :=
  ⟨fun u => c * min (min ((u.val - s) / (a - s)) 1) ((t - u.val) / (t - b)), by fun_prop⟩

theorem dau24Tent_apply (s t a b c : ℝ) (u : Set.Icc s t) :
    dau24Tent s t a b c u = c * min (min ((u.val - s) / (a - s)) 1) ((t - u.val) / (t - b)) := rfl

theorem dau24Tent_neg (s t a b c : ℝ) : dau24Tent s t a b (-c) = -dau24Tent s t a b c := by
  ext u
  simp [dau24Tent_apply]

/-- For `c ≥ 0` the tent is nonnegative on `[s, t]`. -/
theorem dau24Tent_nonneg {s t a b c : ℝ} (hsa : s < a) (hbt : b < t) (hc : 0 ≤ c)
    (u : Set.Icc s t) : 0 ≤ dau24Tent s t a b c u := by
  rw [dau24Tent_apply]
  apply mul_nonneg hc
  apply le_min (le_min (div_nonneg (by linarith [u.property.1]) (by linarith)) zero_le_one)
  exact div_nonneg (by linarith [u.property.2]) (by linarith)

/-- On the plateau `[a, b]` the tent equals `c`. -/
theorem dau24Tent_of_mem {s t a b c : ℝ} (hsa : s < a) (hbt : b < t) (u : Set.Icc s t)
    (hu : u.val ∈ Set.Icc a b) : dau24Tent s t a b c u = c := by
  rw [dau24Tent_apply, min_eq_right ((one_le_div (by linarith)).2 (by linarith [hu.1])),
    min_eq_left ((one_le_div (by linarith)).2 (by linarith [hu.2])), mul_one]

/-- The avoidance event of a wall `g` on a set `J` is closed under adding a tent of nonnegative
height. -/
theorem dau24_avoid_add_tent {s t a b c : ℝ} (hsa : s < a) (hbt : b < t) (hc : 0 ≤ c)
    (g : ℝ → ℝ) (J : Set ℝ) (X : C(Set.Icc s t, ℝ)) (hX : ∀ u : Set.Icc s t, u.val ∈ J → g u <
        X u) :
    ∀ u : Set.Icc s t, u.val ∈ J → g u < (X + dau24Tent s t a b c) u := fun u hu => by
  have := dau24Tent_nonneg hsa hbt hc u
  rw [add_apply]
  linarith [hX u hu]

/-- The density of the shifted bridge law in `dau24_bridge_map_add_tent`. -/
@[expose] noncomputable def dau24TentDensity {s t a b : ℝ} (ha : a ∈ Set.Icc s t)
    (hb : b ∈ Set.Icc s t) (v c x y : ℝ) (X : C(Set.Icc s t, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((c * (X ⟨a, ha⟩ - x) / (a - s) + c * (X ⟨b, hb⟩ - y) / (t - b)) / v -
    (c ^ 2 / (a - s) + c ^ 2 / (t - b)) / (2 * v)))

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {Φ : α → β} (hΦ : Measurable Φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ Φ)).map Φ = (μ.map Φ).withDensity f := by
  ext B hB
  rw [Measure.map_apply hΦ hB, withDensity_apply _ (hΦ hB), withDensity_apply _ hB,
    setLIntegral_map hB hf hΦ]
  rfl

/-- The tent, in elapsed time, as a Cameron–Martin shift with kinks at `a - s`, `b - s`, `t - s`. -/
private theorem tent_eq_cmShift {s t a b : ℝ} (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (c : ℝ) (u : Set.Icc s t) :
    dau24Tent s t a b c u = ∑ i : Fin 3,
      ![c / (a - s), c / (t - b), -(c / (t - b))] i *
        min (u.val - s) ((![(a - s).toNNReal, (b - s).toNNReal,
            (t - s).toNNReal] i : ℝ≥0) : ℝ) := by
  have h1 : (((a - s).toNNReal : ℝ≥0) : ℝ) = a - s := Real.coe_toNNReal _ (by linarith)
  have h2 : (((b - s).toNNReal : ℝ≥0) : ℝ) = b - s := Real.coe_toNNReal _ (by linarith)
  have h3 : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h1, h2, h3, dau24Tent_apply]
  obtain ⟨hu1, hu2⟩ := u.property
  have hA : 0 < a - s := by linarith
  have hB : 0 < t - b := by linarith
  rw [min_eq_left (show u.val - s ≤ t - s by linarith)]
  rcases le_total u.val a with hua | hua
  · rw [min_eq_left ((div_le_one hA).2 (by linarith)),
      min_eq_left ((div_le_div_iff_of_pos_right hA).2 (by linarith) |>.trans_eq
        (div_self hA.ne') |>.trans ((one_le_div hB).2 (by linarith))),
      min_eq_left (show u.val - s ≤ a - s by linarith),
      min_eq_left (show u.val - s ≤ b - s by linarith)]
    field_simp
    ring
  rcases le_total u.val b with hub | hub
  · rw [min_eq_right ((one_le_div hA).2 (by linarith)),
      min_eq_left ((one_le_div hB).2 (by linarith)),
      min_eq_right (show a - s ≤ u.val - s by linarith),
      min_eq_left (show u.val - s ≤ b - s by linarith)]
    field_simp
    ring
  · rw [min_eq_right ((one_le_div hA).2 (by linarith)),
      min_eq_right ((div_le_one hB).2 (by linarith)),
      min_eq_right (show a - s ≤ u.val - s by linarith),
      min_eq_right (show b - s ≤ u.val - s by linarith)]
    field_simp
    ring

theorem dau24_measurable_tentDensity {s t a b : ℝ} (ha : a ∈ Set.Icc s t)
    (hb : b ∈ Set.Icc s t) (v c x y : ℝ) : Measurable (dau24TentDensity ha hb v c x y) := by
  unfold dau24TentDensity
  exact (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- **DAU-L33 (Cameron–Martin for the bridge).** For the variance-`v` bridge from `x` to `y` on
`[s, t]` and `s < a ≤ b < t`, the law of `X + dau24Tent s t a b c` has density
`dau24TentDensity` with respect to the bridge law. -/
theorem dau24_bridge_map_add_tent (v : ℝ≥0) (hv : 0 < v) {s t a b : ℝ} (hst : s < t)
    (hsa : s < a) (hab : a ≤ b) (hbt : b < t) (c x y : ℝ) :
    (brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)).map (fun X => X + dau24Tent s t a b c) =
      (brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)).withDensity
          (dau24TentDensity ⟨hsa.le, hab.trans hbt.le⟩ ⟨hsa.le.trans hab, hbt.le⟩ v c x y) := by
  set r := Real.sqrt (v : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hrr : r * r = v := Real.mul_self_sqrt v.coe_nonneg
  set W := (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
  set τ : Fin 3 → ℝ≥0 := ![(a - s).toNNReal, (b - s).toNNReal, (t - s).toNNReal]
  set α : Fin 3 → ℝ := ![c / (a - s), c / (t - b), -(c / (t - b))]
  set α' : Fin 3 → ℝ := fun i => α i / r
  set Φ := fun w : C(ℝ≥0, ℝ) => brownianBridgePath hst x y (r • w)
  have mΦ : Measurable Φ := dau24_measurable_brownianBridgePath_smul hst x y r
  set ρ := dau24TentDensity ⟨hsa.le, hab.trans hbt.le⟩ ⟨hsa.le.trans hab, hbt.le⟩ v c x y
  have mρ : Measurable ρ := dau24_measurable_tentDensity _ _ v c x y
  have h1 : (((a - s).toNNReal : ℝ≥0) : ℝ) = a - s := Real.coe_toNNReal _ (by linarith)
  have h2 : (((b - s).toNNReal : ℝ≥0) : ℝ) = b - s := Real.coe_toNNReal _ (by linarith)
  have h3 : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  have hA : (a - s) ≠ 0 := by linarith
  have hD : (t - b) ≠ 0 := by linarith
  have hT : (t - s) ≠ 0 := by linarith
  -- Pathwise: the bridge of the shifted noise is the bridge plus the tent.
  have hpath (w : C(ℝ≥0, ℝ)) : Φ (w + dau24CMShift τ α') = Φ w + dau24Tent s t a b c := by
    simp only [Φ]
    rw [dau24_brownianBridgePath_eq_add_chord hst x y, smul_add,
      dau24_brownianBridgePath_zero_add, dau24_brownianBridgePath_eq_add_chord hst x y (r • w)]
    rw [add_right_comm]
    congr 1
    ext u
    have hu : (((u.val - s).toNNReal : ℝ≥0) : ℝ) = u.val - s :=
      Real.coe_toNNReal _ (by linarith [u.property.1])
    rw [tent_eq_cmShift hsa hab hbt c u, dau24_brownianBridgePath_apply]
    simp only [smul_apply, smul_eq_mul, dau24CMShift_apply, τ, α', α,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h1, h2, h3, hu, min_self]
    rw [min_eq_right (show a - s ≤ t - s by linarith),
      min_eq_right (show b - s ≤ t - s by linarith)]
    field_simp
    ring
  -- Pathwise: the Wiener density is the bridge density of the bridge path.
  have hdens (w : C(ℝ≥0, ℝ)) : ENNReal.ofReal (Real.exp (dau24CMFunctional τ α' w -
      dau24CMEnergy τ α' / 2)) = ρ (Φ w) := by
    simp only [ρ, dau24TentDensity, Φ]
    congr 2
    rw [dau24_brownianBridgePath_apply, dau24_brownianBridgePath_apply]
    simp only [smul_apply, smul_eq_mul, dau24CMFunctional, dau24CMEnergy, τ, α', α,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h1, h2, h3, min_self]
    rw [min_eq_left (show a - s ≤ b - s by linarith), min_eq_left (show a - s ≤ t - s by linarith),
      min_eq_right (show a - s ≤ b - s by linarith), min_eq_right (show a - s ≤ t - s by linarith),
      min_eq_left (show b - s ≤ t - s by linarith), min_eq_right (show b - s ≤ t - s by linarith),
      ← hrr]
    have hD' : t - b = (t - s) - (b - s) := by ring
    rw [hD']
    have hD'' : (t - s) - (b - s) ≠ 0 := by rw [← hD']; exact hD
    field_simp
    ring
  rw [dau24_brownianBridgeLaw_scaled_eq_map]
  change Measure.map _ (W.map Φ) = (W.map Φ).withDensity ρ
  have madd : Measurable (fun X : C(Set.Icc s t, ℝ) => X + dau24Tent s t a b c) :=
    (continuous_id.add continuous_const).measurable
  have maddW : Measurable (fun w : C(ℝ≥0, ℝ) => w + dau24CMShift τ α') :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_map madd mΦ]
  have hcomp : (fun X => X + dau24Tent s t a b c) ∘ Φ = Φ ∘ (fun w => w + dau24CMShift τ α') := by
    funext w
    exact (hpath w).symm
  rw [hcomp, ← Measure.map_map mΦ maddW,
    dau24_map_add_cmShift, ← map_withDensity_comp W mΦ mρ]
  congr 2
  funext w
  exact hdens w

/-- **DAU-L33 (conditioned form, Dau24 (20)).** Let `E` be closed under adding the tent of
height `c` (e.g. `NI(g, J)` and `c ≥ 0`). If the density `dau24TentDensity` at `-c` is at least
`m` on `S ∩ E`, then shifting by the tent loses at most the factor `m`:
`m · μ(S ∩ E) ≤ μ(E ∩ {X | X - tent_c ∈ S})`. -/
theorem dau24_bridge_tent_shift_lower (v : ℝ≥0) (hv : 0 < v) {s t a b : ℝ} (hst : s < t)
    (hsa : s < a) (hab : a ≤ b) (hbt : b < t) (c x y : ℝ)
    {E S : Set C(Set.Icc s t, ℝ)} (hEm : MeasurableSet E) (hSm : MeasurableSet S)
    (hE : ∀ X ∈ E, X + dau24Tent s t a b c ∈ E) (m : ℝ)
    (hm : ∀ X ∈ S ∩ E, ENNReal.ofReal m ≤
      dau24TentDensity ⟨hsa.le, hab.trans hbt.le⟩ ⟨hsa.le.trans hab, hbt.le⟩ v (-c) x y X) :
    ENNReal.ofReal m * (brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)) (S ∩ E) ≤
      (brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)) (E ∩ {X | X - dau24Tent s t a b c ∈ S}) := by
  set μ := (brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
    Measure C(Set.Icc s t, ℝ))
  set ρ := dau24TentDensity (s := s) (t := t) ⟨hsa.le, hab.trans hbt.le⟩
    ⟨hsa.le.trans hab, hbt.le⟩ v (-c) x y
  have mshift : Measurable (fun X : C(Set.Icc s t, ℝ) => X + dau24Tent s t a b (-c)) :=
    (continuous_id.add continuous_const).measurable
  set G := {Y : C(Set.Icc s t, ℝ) | Y + dau24Tent s t a b c ∈ E ∧ Y ∈ S}
  have hG : MeasurableSet G :=
    ((continuous_id.add continuous_const).measurable hEm).inter hSm
  have hpre : (fun X : C(Set.Icc s t, ℝ) => X + dau24Tent s t a b (-c)) ⁻¹' G =
      E ∩ {X | X - dau24Tent s t a b c ∈ S} := by
    ext X
    simp only [G, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, dau24Tent_neg,
      ← sub_eq_add_neg, sub_add_cancel]
  rw [← hpre, ← Measure.map_apply mshift hG,
    dau24_bridge_map_add_tent v hv hst hsa hab hbt (-c) x y, withDensity_apply _ hG]
  calc ENNReal.ofReal m * μ (S ∩ E) = ∫⁻ _ in S ∩ E, ENNReal.ofReal m ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ X in S ∩ E, ρ X ∂μ :=
        setLIntegral_mono (dau24_measurable_tentDensity _ _ _ _ _ _) hm
    _ ≤ _ := lintegral_mono_set (fun X (hX : X ∈ S ∩ E) => (⟨hE X hX.2, hX.1⟩ : X ∈ G))

end KPZIdentification.Dau24.Toolkit
