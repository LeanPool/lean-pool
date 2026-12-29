/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonBlockGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

import Mathlib.Tactic
/-! Affine transport of compact-window Brownian melon laws to the DOV scaling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace PathLaws.DL

/-- The DOV `T:airy-line` clock is eventually strictly positive uniformly on
any compact spatial set, strengthening `rescaledMelonTime_guard_on_compact`. -/
theorem rescaledMelonTime_pos_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ y ∈ K,
      0 < rescaledMelonTime ⟨m + 1, by omega⟩ y := by
  obtain ⟨R, _, hbound⟩ := hK.isBounded.exists_pos_norm_le
  -- A larger symmetric window yields a positive margin at every point of K.
  filter_upwards [rescaledMelonTime_guard_on_window (R + 1)] with m hm y hy
  have hyR : |y| ≤ R := hbound y hy
  have hleft : |y - 1| ≤ R + 1 := by
    calc
      |y - 1| ≤ |y| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ R + 1 := by simpa using add_le_add_right hyR 1
  have hguard := hm (y - 1) hleft
  have hpow : 0 < ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  -- The clock increases strictly between y - 1 and y.
  dsimp [rescaledMelonTime] at hguard ⊢
  push_cast at hguard ⊢
  push_cast at hpow
  nlinarith

/-- The squared DOV height scale times the clock slope is two, as in
DOV `T:airy-line`. -/
theorem rescaledMelon_variance_scale (n : ℕ+) :
    rescaledMelonScale n ^ 2 * (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) = 2 := by
  -- Combine the powers using positivity of the row count.
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  dsimp [rescaledMelonScale]
  rw [sq, ← Real.rpow_add hn, show (1 / 6 : ℝ) + 1 / 6 = 1 / 3 by norm_num]
  rw [show (n : ℝ) ^ (1 / 3 : ℝ) * (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) =
    2 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
  rw [← Real.rpow_add hn]
  norm_num

/-- Relative affine time identifies a spatial window with its positive-clock
time increment, as in DOV `T:airy-line`. -/
noncomputable def rescaledMelonWindowTime (L R c : ℝ) (hc : 0 < c) :
    Set.Icc L R ≃ₜ Set.Icc 0 (c * (R - L)) where
  toFun y := ⟨c * (y.val - L), mul_nonneg hc.le (sub_nonneg.mpr y.property.1),
    mul_le_mul_of_nonneg_left (sub_le_sub_right y.property.2 L) hc.le⟩
  invFun t := ⟨L + t.val / c, by linarith [div_nonneg t.property.1 hc.le], by
    have ht := t.property.2
    have h := (div_le_iff₀ hc).2 (by nlinarith : t.val ≤ (R - L) * c)
    linarith⟩
  left_inv y := by
    apply Subtype.ext
    dsimp
    field_simp
    simp
  right_inv t := by
    apply Subtype.ext
    dsimp
    field_simp
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A time homeomorphism and an invertible common affine height change give
a measurable bijection of path spaces, for the rescaling in DOV `T:airy-line`. -/
noncomputable def rescaledMelonPathEquiv (S T : Type*) [TopologicalSpace S] [TopologicalSpace T]
  [SecondCountableTopology S] [SecondCountableTopology T] [LocallyCompactSpace S]
  [LocallyCompactSpace T] (e : S ≃ₜ T)
    (k : ℝ) (hk : k ≠ 0) (g : C(S, ℝ)) : C(T, ℝ) ≃ᵐ C(S, ℝ) where
  toFun p := ⟨fun y => k * p (e y) + g y, by fun_prop⟩
  invFun p := ⟨fun t => (p (e.symm t) - g (e.symm t)) / k, by fun_prop⟩
  left_inv p := by
    ext t
    simp only [ContinuousMap.coe_mk]
    field_simp
    simp
  right_inv p := by
    ext y
    simp only [ContinuousMap.coe_mk]
    field_simp
    simp
  measurable_toFun := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    exact ((ContinuousMap.measurable_eval (e y)).const_mul k).add_const (g y)
  measurable_invFun := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (((ContinuousMap.measurable_eval (e.symm t)).sub_const (g (e.symm t))).div_const k)

/-- Apply the common path bijection to every selected row, as required by
`brownianMelon_block_gibbs`. -/
noncomputable def rescaledMelonSelectedEquiv {ι : Type*}
    (S T : Type*) [TopologicalSpace S] [TopologicalSpace T] [SecondCountableTopology S]
      [SecondCountableTopology T] [LocallyCompactSpace S] [LocallyCompactSpace T]
    (e : S ≃ₜ T) (k : ℝ) (hk : k ≠ 0) (g : C(S, ℝ)) :
    (ι → C(T, ℝ)) ≃ᵐ (ι → C(S, ℝ)) :=
  MeasurableEquiv.piCongrRight (fun _ => rescaledMelonPathEquiv S T e k hk g)

/-- Transport selected exterior paths and complementary full paths together,
using the observation product in `brownianMelon_block_gibbs`. -/
noncomputable def rescaledMelonObservationEquiv {ι κ : Type*}
    (S T U V : Type*) [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
      [TopologicalSpace V]
    [SecondCountableTopology S] [SecondCountableTopology T] [SecondCountableTopology U]
      [SecondCountableTopology V]
    [LocallyCompactSpace S] [LocallyCompactSpace T]
    [LocallyCompactSpace U] [LocallyCompactSpace V]
    (e : S ≃ₜ T) (f : U ≃ₜ V) (k : ℝ) (hk : k ≠ 0)
    (g : C(S, ℝ)) (h : C(U, ℝ)) :
    ((ι → C(T, ℝ)) × (κ → C(V, ℝ))) ≃ᵐ
      ((ι → C(S, ℝ)) × (κ → C(U, ℝ))) :=
  (rescaledMelonSelectedEquiv S T e k hk g).prodCongr
    (rescaledMelonSelectedEquiv U V f k hk h)

/-- Positive common height scaling transports strict row order pointwise, as
used by `melonBlockInteriorOrder`. -/
theorem rescaledMelonPathEquiv_lt {S T : Set ℝ}
    [LocallyCompactSpace S] [LocallyCompactSpace T] (e : S ≃ₜ T)
    (k : ℝ) (hk : 0 < k) (g : C(S, ℝ)) (p q : C(T, ℝ)) (y : S) :
    rescaledMelonPathEquiv S T e k (ne_of_gt hk) g p y <
      rescaledMelonPathEquiv S T e k (ne_of_gt hk) g q y ↔ p (e y) < q (e y) := by
  -- Cancel the common centering and positive multiplier.
  change k * p (e y) + g y < k * q (e y) + g y ↔ _
  constructor <;> intro h <;> nlinarith

/-- Dividing DOV heights by √2 gives the inverse square root of the clock
slope, the coefficient used by `affineBridgeRescale`. -/
theorem rescaledMelon_normalized_scale (n : ℕ+) :
    rescaledMelonScale n / Real.sqrt 2 =
      (Real.sqrt (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))))⁻¹ := by
  -- Both positive sides have the same square by the DOV variance relation.
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hs : 0 < rescaledMelonScale n := Real.rpow_pos_of_pos hn _
  have hc : 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hsqrt : 0 < Real.sqrt (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := Real.sqrt_pos.2 hc
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt hc.le
  have htwo_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv := rescaledMelon_variance_scale n
  have hprod : (rescaledMelonScale n * Real.sqrt (2 * (n : ℝ) ^ (-(1 / 3 : ℝ)))) ^ 2 = 2 := by
    rw [mul_pow, hsq]
    exact hv
  have heq : rescaledMelonScale n * Real.sqrt (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) =
      Real.sqrt 2 := by
    apply (sq_eq_sq₀ (mul_nonneg hs.le hsqrt.le) htwo.le).1
    rw [hprod, htwo_sq]
  field_simp
  nlinarith [heq]

/-- The DOV clock increment from L is its slope times the relative spatial
coordinate, as in `rescaledMelonTime`. -/
theorem rescaledMelonTime_sub (n : ℕ+) (L y : ℝ) :
    rescaledMelonTime n y - rescaledMelonTime n L =
      (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (y - L) := by
  -- The constant clock offset cancels.
  dsimp [rescaledMelonTime]
  ring

/-- The relative DOV window transformation is a measurable path bijection;
its height coefficient is identified by `rescaledMelon_normalized_scale`. -/
noncomputable def rescaledMelonWindowEquiv (n : ℕ+) (L R : ℝ) (u v : ℝ) :
    C(Set.Icc 0 ((2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (R - L)), ℝ) ≃ᵐ
      C(Set.Icc L R, ℝ) := by
  let c : ℝ := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : rescaledMelonScale n / Real.sqrt 2 ≠ 0 := by
    apply ne_of_gt
    apply div_pos
    · dsimp [rescaledMelonScale]; exact Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
    · exact Real.sqrt_pos.2 (by norm_num)
  exact rescaledMelonPathEquiv _ _ (rescaledMelonWindowTime L R c hc)
    (rescaledMelonScale n / Real.sqrt 2) hk ⟨fun y => u + v * y.val, by fun_prop⟩

/-- DOV `T:airy-line` normalized heights carry each free bridge to a standard
bridge, by `map_affineBridgeRescale_brownianBridgeLaw`. -/
theorem rescaledMelon_free_bridge (n : ℕ+) {L R : ℝ} (hLR : L < R)
    (e u v x z : ℝ) :
    let c : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)), by positivity⟩
    let hc : 0 < c := by exact_mod_cast (show (0 : ℝ) < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) by positivity)
    let H : e + (c : ℝ) * L < e + (c : ℝ) * R :=
      add_lt_add_right (mul_lt_mul_of_pos_left hLR (by exact_mod_cast hc)) e
    ((PathLaws.brownianBridgeLaw H x z standardWienerPathLaw :
      MeasureTheory.Measure C(Set.Icc (e + c * L) (e + c * R), ℝ)).map
        (PathLaws.BrownianBridgeGibbs.affineBridgeRescale c e u v)) =
      (PathLaws.brownianBridgeLaw hLR
        (rescaledMelonScale n / Real.sqrt 2 * x + u + v * L)
        (rescaledMelonScale n / Real.sqrt 2 * z + u + v * R)
        standardWienerPathLaw : MeasureTheory.Measure C(Set.Icc L R, ℝ)) := by
  -- Brownian scaling supplies the standard bridge, and the variance identity
  -- identifies its height coefficient with the normalized DOV coefficient.
  intro c hc H
  have h := PathLaws.BrownianBridgeGibbs.map_affineBridgeRescale_brownianBridgeLaw
    hLR c hc e u v x z standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  rw [rescaledMelon_normalized_scale]
  exact h

/-- Restriction of a normalized DOV row agrees with the relative-clock path
transformation from `rescaledBrownianMelonRow_apply_of_nonneg`. -/
theorem rescaledMelonWindowEquiv_row (n : ℕ+) {L R : ℝ} (hLR : L < R)
    (hL : 0 < rescaledMelonTime n L) (f : NonnegativePath) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    let s : ℝ≥0 := ⟨rescaledMelonTime n L, hL.le⟩
    let X : C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) :=
      ⟨fun t => f ⟨(s : ℝ) + t.val, add_nonneg s.val_nonneg t.property.1⟩, by fun_prop⟩
    let u := -(rescaledMelonScale n * (2 * Real.sqrt (n : ℝ))) / Real.sqrt 2
    let v := -(rescaledMelonScale n * (2 * rescaledMelonScale n)) / Real.sqrt 2
    ∀ y : Set.Icc L R,
      rescaledMelonWindowEquiv n L R u v X y =
        rescaledBrownianMelonRow n f y / Real.sqrt 2 := by
  intro c q s X u v y
  -- The relative clock plus the positive starting clock is the DOV clock.
  have ht : (s : ℝ) + c * (y.val - L) = rescaledMelonTime n y := by
    change rescaledMelonTime n L + (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (y.val - L) = _
    linarith [rescaledMelonTime_sub n L y]
  have hy : 0 ≤ rescaledMelonTime n y := by
    rw [← ht]
    exact add_nonneg hL.le (mul_nonneg (by dsimp [c]; positivity) (sub_nonneg.mpr y.property.1))
  rw [rescaledBrownianMelonRow_apply_of_nonneg n f y hy]
  -- The affine centering is common to all rows and gives the literal DOV formula.
  change (rescaledMelonScale n / Real.sqrt 2) * f ⟨(s : ℝ) + c * (y.val - L), _⟩ +
    (u + v * y.val) = _
  have heval : (⟨(s : ℝ) + c * (y.val - L), add_nonneg hL.le (mul_nonneg (by dsimp [c]; positivity)
    (sub_nonneg.mpr y.property.1))⟩ : ℝ≥0) =
      ⟨rescaledMelonTime n y, hy⟩ := NNReal.eq ht
  rw [heval]
  dsimp [u, v]
  ring

/-- Restrict every DOV row to a real compact window and divide its height by
√2, as required for the standard bridges in DOV `T:airy-line`. -/
noncomputable def rescaledMelonNormalizedWindow {n : ℕ} (L R : ℝ)
    (X : Fin n → C(ℝ, ℝ)) : Fin n → C(Set.Icc L R, ℝ) :=
  fun i => ⟨fun y => X i y / Real.sqrt 2, by fun_prop⟩

/-- The normalized DOV window restriction is measurable by coordinate
and time evaluation, using `rescaledMelonNormalizedWindow`. -/
theorem measurable_rescaledMelonNormalizedWindow {n : ℕ} (L R : ℝ) :
    Measurable (rescaledMelonNormalizedWindow (n := n) L R) := by
  -- Each window evaluation is a constant multiple of an original evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  exact ((ContinuousMap.measurable_eval y.val).comp (measurable_pi_apply i)).div_const _

/-- The normalized compact DOV law is the affine image of the actual relative
melon's positive-clock law, by `rescaledMelonWindowEquiv_row`. -/
theorem rescaledMelonNormalizedWindow_law (n : ℕ+) {L R : ℝ} (hLR : L < R)
    (hL : 0 < rescaledMelonTime n L) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    let s : ℝ≥0 := ⟨rescaledMelonTime n L, hL.le⟩
    let hs : 0 < s := by exact_mod_cast hL
    let u := -(rescaledMelonScale n * (2 * Real.sqrt (n : ℝ))) / Real.sqrt 2
    let v := -(rescaledMelonScale n * (2 * rescaledMelonScale n)) / Real.sqrt 2
    let Q := (brownianMelonLaw n : MeasureTheory.Measure (Fin n → NonnegativePath)).map
      (fun w => brownianChamberEntranceGlobalRestrict s q hs
        (brownianChamberEntrancePositiveRestrict w))
    ((rescaledBrownianMelonLaw n : MeasureTheory.Measure (Fin n → C(ℝ, ℝ))).map
      (rescaledMelonNormalizedWindow L R)) =
      Q.map (fun X i => rescaledMelonWindowEquiv n L R u v (X i)) := by
  intro c q s hs u v Q
  -- Both compact row maps are measurable coordinatewise.
  let F : (Fin n → NonnegativePath) → Fin n → C(ℝ, ℝ) :=
    fun w i => rescaledBrownianMelonRow n (w i)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (continuous_rescaledBrownianMelonRow n).measurable.comp (measurable_pi_apply i)
  let G := fun w : Fin n → NonnegativePath =>
    brownianChamberEntranceGlobalRestrict s q hs (brownianChamberEntrancePositiveRestrict w)
  have hG : Measurable G := (measurable_brownianChamberEntranceGlobalRestrict s q hs).comp
    (measurable_brownianChamberEntrancePositiveRestrict n)
  let H := fun X : Fin n → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) =>
    fun i => rescaledMelonWindowEquiv n L R u v (X i)
  have hH : Measurable H := Measurable.of_eval fun i =>
    (rescaledMelonWindowEquiv n L R u v).measurable.comp (measurable_pi_apply i)
  -- Map composition and the literal row formula identify the two laws.
  change ((brownianMelonLaw n : MeasureTheory.Measure (Fin n → NonnegativePath)).map F).map _ = _
  rw [MeasureTheory.Measure.map_map (measurable_rescaledMelonNormalizedWindow L R) hF,
    show Q = (brownianMelonLaw n : MeasureTheory.Measure (Fin n → NonnegativePath)).map G from rfl,
    MeasureTheory.Measure.map_map hH hG]
  congr 1
  funext w i
  ext y
  exact (rescaledMelonWindowEquiv_row n hLR hL (w i) y).symm

/-- DOV relative time identifies the two spatial endpoints with the exterior
of the full relative-clock window used by `chamberBlockObserve`. -/
noncomputable def rescaledMelonExteriorTime (L R c : ℝ) (hLR : L < R) (hc : 0 < c) :
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R) ≃ₜ
      PathLaws.Polymer.OCY.InteriorBlockExterior q 0 q := by
  intro q
  -- The increasing affine time map sends the two endpoints to 0 and q.
  refine {
    toFun := fun y => ⟨⟨c * (y.val - L), mul_nonneg hc.le (sub_nonneg.mpr y.property.2.1)⟩, ?_, ?_⟩
    invFun := fun t => ⟨L + (t.val : ℝ) / c, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · rcases y.property.1 with hy | hy
    · left
      apply NNReal.coe_le_coe.mp
      change c * (y.val - L) ≤ 0
      have : y.val = L := le_antisymm hy y.property.2.1
      simp [this]
    · right
      change c * (R - L) ≤ c * (y.val - L)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hy L) hc.le
  · change c * (y.val - L) ≤ c * (R - L)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right y.property.2.2 L) hc.le
  · rcases t.property.1 with ht | ht
    · left
      have ht0 : (t.val : ℝ) = 0 := by
        have h : (t.val : ℝ) ≤ 0 := by exact_mod_cast ht
        linarith [t.val.val_nonneg]
      simp [ht0]
    · right
      have htq : c * (R - L) ≤ (t.val : ℝ) := by exact_mod_cast ht
      have hh : R - L ≤ (t.val : ℝ) / c := (le_div_iff₀ hc).2 (by nlinarith)
      change R ≤ L + (t.val : ℝ) / c
      linarith
  · constructor
    · exact le_add_of_nonneg_right (div_nonneg t.val.val_nonneg hc.le)
    · have htq : (t.val : ℝ) ≤ c * (R - L) := by exact_mod_cast t.property.2
      have hh : (t.val : ℝ) / c ≤ R - L := (div_le_iff₀ hc).2 (by nlinarith)
      change L + (t.val : ℝ) / c ≤ R
      linarith
  · intro y
    apply Subtype.ext
    change L + (c * (y.val - L)) / c = y.val
    field_simp
    ring
  · intro t
    apply Subtype.ext
    apply NNReal.eq
    change c * (L + (t.val : ℝ) / c - L) = (t.val : ℝ)
    field_simp
    ring
  · fun_prop
  · fun_prop

/-- The affine DOV map gives the actual endpoint-and-complement observation
bijection for `brownianMelon_block_gibbs` on a compact window. -/
noncomputable def rescaledMelonWindowObservationEquiv (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    PathLaws.Polymer.OCY.InteriorBlockObservation I q 0 q ≃ᵐ
      (({i // i ∈ I} → C(↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R), ℝ)) ×
        ({i // i ∉ I} → C(Set.Icc L R, ℝ))) := by
  classical
  intro c q
  let S := ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R)
  let T := PathLaws.Polymer.OCY.InteriorBlockExterior q 0 q
  let U := ↥(Set.Icc L R)
  let V := ↥(Set.Icc (0 : ℝ) (q : ℝ))
  letI : LocallyCompactSpace S :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  letI : LocallyCompactSpace T :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : rescaledMelonScale n / Real.sqrt 2 ≠ 0 := by
    apply ne_of_gt
    apply div_pos
    · dsimp [rescaledMelonScale]; exact Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
    · exact Real.sqrt_pos.2 (by norm_num)
  let e : S ≃ₜ T := rescaledMelonExteriorTime L R c hLR hc
  let f : U ≃ₜ V := rescaledMelonWindowTime L R c hc
  let drift : C(ℝ, ℝ) := ⟨fun y => u + v * y, by fun_prop⟩
  let g : C(S, ℝ) := drift.restrict ((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R)
  let h : C(U, ℝ) := drift.restrict (Set.Icc L R)
  exact rescaledMelonObservationEquiv S T U V e f
    (rescaledMelonScale n / Real.sqrt 2) hk g h

/-- The literal spatial endpoint and complementary-row observation on `[L,R]`,
corresponding to `chamberBlockObserve`. -/
def rescaledMelonSpatialObserve {N : ℕ} (I : Finset (Fin (N + 1))) (L R : ℝ)
    (X : Fin (N + 1) → C(Set.Icc L R, ℝ)) :
    (({i // i ∈ I} → C(↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R), ℝ)) ×
      ({i // i ∉ I} → C(Set.Icc L R, ℝ))) :=
  (fun i => ⟨fun y => X i ⟨y.val, y.property.2⟩, by fun_prop⟩, fun i => X i)

/-- The affine change of clock and height commutes with the endpoint and
complementary-row observation of `chamberBlockObserve`. -/
theorem rescaledMelonWindowObservationEquiv_observe (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    ∀ X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ),
      rescaledMelonWindowObservationEquiv N I n hLR u v
          (PathLaws.chamberBlockObserve I q 0 q X) =
        rescaledMelonSpatialObserve I L R (fun i => rescaledMelonWindowEquiv n L R u v (X i)) := by
  intro c q X
  -- Exterior and complementary paths evaluate the same affine row at each time.
  apply Prod.ext
  · funext i
    ext y
    rfl
  · funext i
    ext y
    rfl

/-- The selected rows are transformed by the same DOV compact-window map,
as in `rescaledMelonWindowEquiv`. -/
noncomputable def rescaledMelonWindowSelectedEquiv (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) (L R u v : ℝ) (hLR : L < R) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    ({i // i ∈ I} → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ)) ≃ᵐ
      ({i // i ∈ I} → C(Set.Icc L R, ℝ)) := by
  intro c q
  exact MeasurableEquiv.piCongrRight (fun _ => rescaledMelonWindowEquiv n L R u v)

/-- Spatial endpoint and complementary-row observation is measurable, by
coordinate evaluation as in `measurable_chamberBlockObserve`. -/
theorem measurable_rescaledMelonSpatialObserve {N : ℕ}
    (I : Finset (Fin (N + 1))) (L R : ℝ) :
    Measurable (rescaledMelonSpatialObserve I L R) := by
  let S := ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R)
  let : LocallyCompactSpace S :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  -- Evaluate selected exterior coordinates and complementary full paths.
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    change Measurable (fun X : Fin (N + 1) → C(Set.Icc L R, ℝ) => X i.val ⟨y.val, y.property.2⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)
  · exact Measurable.of_eval fun i => measurable_pi_apply i.val

/-- Selected segments commute with the DOV window map, by
`chamberBlockSegment` and `rescaledMelonWindowEquiv`. -/
theorem rescaledMelonWindowSelectedEquiv_segment (N : ℕ)
    (I : Finset (Fin (N + 1))) (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    ∀ X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ),
      rescaledMelonWindowSelectedEquiv N I n L R u v hLR
          (PathLaws.chamberBlockSegment (a := 0) I (le_refl q) X) =
        (fun i : {i // i ∈ I} => rescaledMelonWindowEquiv n L R u v (X i.val)) := by
  intro c q X
  -- Both sides evaluate the same selected row at the same relative time.
  funext i
  ext y
  rfl

/-- The observed endpoints and complementary paths on a compact spatial window,
in the coordinates of `chamberBlockObserve`. -/
abbrev RescaledMelonSpatialObservation {N : ℕ} (I : Finset (Fin (N + 1))) (L R : ℝ) :=
  (({i // i ∈ I} → C(↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc L R), ℝ)) ×
    ({i // i ∉ I} → C(Set.Icc L R, ℝ)))

/-- Descending order of the assembled spatial rows, as in `melonBlockInteriorOrder`. -/
def rescaledMelonSpatialOrder {N : ℕ} {I : Finset (Fin (N + 1))} {L R : ℝ}
    (o : RescaledMelonSpatialObservation I L R) (z : {i // i ∈ I} → C(Set.Icc L R, ℝ)) :
    Prop :=
  ∀ y : Set.Icc L R, StrictAnti fun i : Fin (N + 1) =>
    if hi : i ∈ I then z ⟨i, hi⟩ y else o.2 ⟨i, hi⟩ y

/-- The affine window and observation bijections carry `melonBlockInteriorOrder`
exactly to descending order of the assembled spatial rows. -/
theorem rescaledMelonSpatialOrder_iff (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let q : ℝ≥0 := ⟨c * (R - L), by positivity⟩
    ∀ (o : Polymer.OCY.InteriorBlockObservation I q 0 q)
      (z : {i // i ∈ I} → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ)),
      rescaledMelonSpatialOrder (rescaledMelonWindowObservationEquiv N I n hLR u v o)
        (rescaledMelonWindowSelectedEquiv N I n L R u v hLR z) ↔
      melonBlockInteriorOrder (le_refl q) o z := by
  classical
  intro c q o z
  let e := rescaledMelonWindowTime L R c (by dsimp [c]; positivity)
  let k := rescaledMelonScale n / Real.sqrt 2
  have hk : 0 < k := by rw [show k = _ from rescaledMelon_normalized_scale n]; positivity
  -- A selected row and a complementary row use the same affine height change.
  have hrow (i : Fin (N + 1)) (y : Set.Icc L R) :
      (if hi : i ∈ I then rescaledMelonWindowSelectedEquiv N I n L R u v hLR z ⟨i, hi⟩ y
        else (rescaledMelonWindowObservationEquiv N I n hLR u v o).2 ⟨i, hi⟩ y) =
      k * Polymer.OCY.interiorBlockWindowPaths (le_refl q) o z i (e y) + (u + v * y.val) := by
    by_cases hi : i ∈ I
    · unfold Polymer.OCY.interiorBlockWindowPaths
      rw [dite_eq_left hi]
      erw [dite_eq_left hi]
      rfl
    · unfold Polymer.OCY.interiorBlockWindowPaths
      rw [dite_eq_right hi]
      erw [dite_eq_right hi]
      rfl
  -- Cancel the common height change and use surjectivity of relative time.
  simp only [rescaledMelonSpatialOrder, melonBlockInteriorOrder, StrictAnti, hrow,
    add_lt_add_iff_right, mul_lt_mul_iff_right₀ hk]
  exact (e.surjective.forall (p := fun t => StrictAnti fun i =>
    Polymer.OCY.interiorBlockWindowPaths (le_refl q) o z i t)).symm

/-- On the relative window from zero, `rescaledMelon_free_bridge` identifies the
image of the free bridge under the actual DOV window bijection. -/
theorem rescaledMelonWindowEquiv_bridge (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v x z : ℝ) :
    let q := (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (R - L)
    let hq : 0 < q := by positivity
    (brownianBridgeLaw hq x z standardWienerPathLaw : Measure C(Set.Icc 0 q, ℝ)).map
      (rescaledMelonWindowEquiv n L R u v) =
    (brownianBridgeLaw hLR (rescaledMelonScale n / Real.sqrt 2 * x + u + v * L)
      (rescaledMelonScale n / Real.sqrt 2 * z + u + v * R) standardWienerPathLaw :
      Measure C(Set.Icc L R, ℝ)) := by
  intro q hq
  let c : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)), by positivity⟩
  let e : ℝ := -(c : ℝ) * L
  let a := e + (c : ℝ) * L
  let b := e + (c : ℝ) * R
  have ha : 0 = a := by dsimp [a, e]; ring
  have hb : q = b := by change (c : ℝ) * (R - L) = -(c : ℝ) * L + c * R; ring
  -- Identify the interval carriers before applying the affine bridge law.
  have htransport (A B : ℝ) (hAB : A < B) (hA : A = a) (hB : B = b) :
      (brownianBridgeLaw hAB x z standardWienerPathLaw : Measure C(Set.Icc A B, ℝ)).map
        (fun p => BrownianBridgeGibbs.affineBridgeRescale (a := L) (b := R) c e u v
          (p.comp ⟨fun t => ⟨t.val, hA.symm ▸ hB.symm ▸ t.property⟩, by fun_prop⟩)) =
      (brownianBridgeLaw hLR (rescaledMelonScale n / Real.sqrt 2 * x + u + v * L)
        (rescaledMelonScale n / Real.sqrt 2 * z + u + v * R) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ)) := by
    subst A B
    exact rescaledMelon_free_bridge n hLR e u v x z
  rw [← htransport 0 q hq ha hb]
  -- Both path maps evaluate the bridge at the same elapsed time.
  congr 1
  funext p
  ext y
  have hc : 0 < (c : ℝ) := by change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)); positivity
  have ht : (rescaledMelonWindowTime L R (c : ℝ) hc y :
      Set.Icc 0 q) = ⟨e + (c : ℝ) * y, show e + (c : ℝ) * y.val ∈ Set.Icc 0 q from
      ha.symm ▸ hb.symm ▸
        (BrownianBridgeGibbs.affineIntervalTime c e y).property⟩ := by
    apply Subtype.ext
    change (c : ℝ) * (y.val - L) = e + c * y.val
    dsimp [e]
    ring
  change rescaledMelonScale n / Real.sqrt 2 * p (rescaledMelonWindowTime L R (c : ℝ) hc y) +
    (u + v * y.val) =
    (Real.sqrt c)⁻¹ * p _ + u + v * y.val
  rw [rescaledMelon_normalized_scale n, ht, add_assoc]
  rfl

/-- The window bijection maps the descending restricted product of
`brownianMelon_block_gibbs` to the spatial restricted standard bridge product. -/
theorem rescaledMelonRestrictedBridges (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let q : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (R - L), by positivity⟩
    let hq : 0 < q := by
      apply NNReal.coe_pos.mp
      change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (R - L)
      positivity
    ∀ o : Polymer.OCY.InteriorBlockObservation I q 0 q,
    let e := rescaledMelonWindowObservationEquiv N I n hLR u v
    let f := rescaledMelonWindowSelectedEquiv N I n L R u v hLR
    let F := Measure.pi fun i =>
      (brownianBridgeLaw (show (0 : ℝ) < q from hq)
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).1
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).2 standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (q : ℝ), ℝ))
    let G := Measure.pi fun i =>
      (brownianBridgeLaw hLR ((e o).1 i ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩)
        ((e o).1 i ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    (F.restrict {z | melonBlockInteriorOrder (le_refl q) o z}).map f =
      G.restrict {z | rescaledMelonSpatialOrder (e o) z} := by
  intro q hq o e f F G
  -- The spatial ordering event pulls back to the original descending event.
  have hpre : f ⁻¹' {z | rescaledMelonSpatialOrder (e o) z} =
      {z | melonBlockInteriorOrder (le_refl q) o z} := by
    ext z
    exact rescaledMelonSpatialOrder_iff N I n hLR u v o z
  erw [← hpre, ← MeasurableEquiv.restrict_map]
  congr 1
  -- Map the independent product coordinatewise and identify the endpoints.
  unfold F G
  change (Measure.pi _).map (fun z i => rescaledMelonWindowEquiv n L R u v (z i)) = _
  erw [Measure.pi_map_pi (hμ := fun i => @IsFiniteMeasure.toSigmaFinite _ _ _
    (@Measure.isFiniteMeasure_map _ _ _ _ _ ⟨(brownianBridgeLaw (show (0 : ℝ) < q from hq)
      (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).1
      (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).2
        standardWienerPathLaw).prop.measure_univ.trans_lt
        ENNReal.one_lt_top⟩ _))
    (fun _ => (rescaledMelonWindowEquiv n L R u v).measurable.aemeasurable)]
  · congr 1
    funext i
    erw [rescaledMelonWindowEquiv_bridge n hLR]
    apply congrArg₂ (fun x z => (brownianBridgeLaw hLR x z standardWienerPathLaw :
      Measure C(Set.Icc L R, ℝ)))
    · have hzero : 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (L - L) = 0 := by simp
      change _ + u + v * L = _ * o.1 i ⟨⟨_ * (L - L), _⟩,
        Or.inl (NNReal.coe_le_coe.mp hzero.le),
        NNReal.coe_le_coe.mp (hzero.trans_le q.coe_nonneg)⟩ + (u + v * L)
      simp only [add_assoc, sub_self, mul_zero]; rfl
    · erw [add_assoc]; rfl
end PathLaws.DL
