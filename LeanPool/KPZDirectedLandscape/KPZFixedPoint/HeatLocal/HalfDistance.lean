/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.LocalLimit
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.CenterCell
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds2

/-! The two exact label halves give the same physical time in reflected height coordinates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatLocal_label_cast {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (x b : ℝ) :
    ∀ᶠ ε in positiveAtZero, (packedLabel h ε r x b : ℤ) = TASEP.observationLabel h ε r x b := by
  have ht : 0 < r.val := r.property
  filter_upwards [(TASEP.packed_label_doubled_scaled_tendsto h r x b).eventually_const_lt ht]
    with ε hε
  have h₁ := pos_of_mul_pos_right hε (Real.sqrt_nonneg ε.val)
  have h₂ := pos_of_mul_pos_right h₁ ε.property.le
  have hpos : (0 : ℝ) ≤ (TASEP.observationLabel h ε r x b : ℝ) := by linarith
  exact Int.toNat_of_nonneg (by exact_mod_cast hpos)

private theorem heatLocal_half_length {D N : TASEP.Positive → ℕ} {s : ℝ}
    (hD : Tendsto (fun ε => ε.val * (D ε : ℝ)) positiveAtZero (𝓝 s))
    (hN : ∀ ε, |2 * (N ε : ℝ) - (D ε : ℝ)| ≤ 1) :
    Tendsto (fun ε => ε.val * (N ε : ℝ)) positiveAtZero (𝓝 (s / 2)) := by
  have hlo := (hD.sub heatLocal_mesh_tendsto).div_const 2
  have hhi := (hD.add heatLocal_mesh_tendsto).div_const 2
  simp only [sub_zero] at hlo
  simp only [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro ε
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hN ε)).1 ε.property.le
    linarith only [h]
  · intro ε
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hN ε)).2 ε.property.le
    linarith only [h]

/-- The nonnegative label difference splits exactly and both parts have the predicted time. -/
theorem heatLocal_packedLabel_halves {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) {x y : ℝ} (hxy : x < y) (b c : ℝ) :
    let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
    let a := fun ε => D ε / 2
    let a' := fun ε => D ε - a ε
    (∀ᶠ ε in positiveAtZero, packedLabel h ε r y c + a ε + a' ε = packedLabel h ε r x b) ∧
    Tendsto (fun ε => ε.val * (a ε : ℝ)) positiveAtZero (𝓝 ((y - x) / 2)) ∧
    Tendsto (fun ε => ε.val * (a' ε : ℝ)) positiveAtZero (𝓝 ((y - x) / 2)) := by
  let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
  have hraw := (TASEP.packed_label_diff_scaled_tendsto h r x y b c).div_const 2
  have hdiff : Tendsto (fun ε : TASEP.Positive => ε.val *
      ((TASEP.observationLabel h ε r x b : ℝ) - (TASEP.observationLabel h ε r y c : ℝ)))
      positiveAtZero (𝓝 (y - x)) := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hraw
    apply hraw.congr
    intro ε
    ring
  have horder : ∀ᶠ ε in positiveAtZero, packedLabel h ε r y c ≤ packedLabel h ε r x b := by
    filter_upwards [heatLocal_label_cast h r x b, heatLocal_label_cast h r y c,
      hdiff.eventually_const_lt (sub_pos.mpr hxy)] with ε hx hy hpos
    have hreal := pos_of_mul_pos_right hpos ε.property.le
    have hrawInt : TASEP.observationLabel h ε r y c ≤ TASEP.observationLabel h ε r x b := by
      exact_mod_cast (sub_pos.mp hreal).le
    omega
  have hD : Tendsto (fun ε => ε.val * (D ε : ℝ)) positiveAtZero (𝓝 (y - x)) := by
    apply hdiff.congr'
    filter_upwards [horder, heatLocal_label_cast h r x b, heatLocal_label_cast h r y c]
      with ε ho hx hy
    have hx' : (packedLabel h ε r x b : ℝ) = (TASEP.observationLabel h ε r x b : ℝ) := by
      exact_mod_cast hx
    have hy' : (packedLabel h ε r y c : ℝ) = (TASEP.observationLabel h ε r y c : ℝ) := by
      exact_mod_cast hy
    rw [show (D ε : ℝ) = (packedLabel h ε r x b : ℝ) - packedLabel h ε r y c from
      Nat.cast_sub ho, hx', hy']
  refine ⟨horder.mono (fun ε ho => ?_), heatLocal_half_length hD ?_, heatLocal_half_length hD ?_⟩
  · dsimp [D]
    omega
  · intro ε
    change |2 * ((D ε / 2 : ℕ) : ℝ) - (D ε : ℝ)| ≤ 1
    have hlo : (-1 : ℤ) ≤ 2 * ((D ε / 2 : ℕ) : ℤ) - (D ε : ℤ) := by omega
    have hhi : 2 * ((D ε / 2 : ℕ) : ℤ) - (D ε : ℤ) ≤ 1 := by omega
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · intro ε
    change |2 * ((D ε - D ε / 2 : ℕ) : ℝ) - (D ε : ℝ)| ≤ 1
    have hlo : (-1 : ℤ) ≤ 2 * ((D ε - D ε / 2 : ℕ) : ℤ) - (D ε : ℤ) := by omega
    have hhi : 2 * ((D ε - D ε / 2 : ℕ) : ℤ) - (D ε : ℤ) ≤ 1 := by omega
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private noncomputable def heatLocal_origin {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) : ℤ :=
  packedAnchor h ε + ⌊r.val / (ε.val * Real.sqrt ε.val)⌋

private theorem heatLocal_endpoint_error {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b u : ℝ)
    (hl : (packedLabel h ε r x b : ℤ) = TASEP.observationLabel h ε r x b) :
    |Real.sqrt ε.val * ((packedCell h ε x b u : ℝ) + 2 * (packedLabel h ε r x b : ℝ) -
      (heatLocal_origin h ε r : ℝ)) + u| ≤ 4 * Real.sqrt ε.val := by
  let d := Real.sqrt ε.val
  let C := r.val / (ε.val * d)
  let A := (packedAnchor h ε : ℝ)
  let L := (TASEP.latticeObservation h ε x : ℝ)
  let v := (A - L + C - b / d) / 2
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have hlabel : (packedLabel h ε r x b : ℝ) = (⌈v⌉ : ℝ) := by
    have hl' : (packedLabel h ε r x b : ℝ) = (TASEP.observationLabel h ε r x b : ℝ) := by
      exact_mod_cast hl
    rw [hl', TASEP.observationLabel, TASEP.packed_right_intercept_eq]
    rfl
  have hlo := Int.le_ceil v
  have hhi := Int.ceil_lt_add_one v
  have hClo := Int.floor_le C
  have hChi := Int.lt_floor_add_one C
  have hulo := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((u - b) / d))
  have huhi := (le_div_iff₀ hd).mp (Int.floor_le ((u - b) / d))
  have hv : d * (2 * v) = d * (A - L + C) - b := by
    dsimp only [v]
    field_simp [hd.ne']
  have hceilLo := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2 * d by positivity)
  have hceilHi := mul_lt_mul_of_pos_left hhi (show 0 < 2 * d by positivity)
  have hfloorLo := mul_le_mul_of_nonneg_left hClo hd.le
  have hfloorHi := mul_lt_mul_of_pos_left hChi hd
  rw [hlabel, packedCell, heatLocal_origin]
  push_cast
  change |d * (L - 1 - (⌊(u - b) / d⌋ : ℝ) + 2 * (⌈v⌉ : ℝ) -
    (A + (⌊C⌋ : ℝ))) + u| ≤ 4 * d
  apply abs_le.mpr
  constructor <;> linarith only [hv, hceilLo, hceilHi, hfloorLo, hfloorHi, hulo, huhi, hd]

private theorem heatLocal_endpoint_tendsto {α : Type*} {F : Filter α}
    {e : α → TASEP.Positive} (he : Tendsto e F positiveAtZero)
    {k : ℕ} (h : TASEP.PackedWedge k) (r : TASEP.Positive)
    (x b : ℝ) {u : α → ℝ} {u₀ : ℝ} (hu : Tendsto u F (𝓝 u₀)) :
    Tendsto (fun i => Real.sqrt (e i).val * ((packedCell h (e i) x b (u i) : ℝ) +
      2 * (packedLabel h (e i) r x b : ℝ) - (heatLocal_origin h (e i) r : ℝ)))
      F (𝓝 (-u₀)) := by
  let H := fun i => Real.sqrt (e i).val * ((packedCell h (e i) x b (u i) : ℝ) +
    2 * (packedLabel h (e i) r x b : ℝ) - (heatLocal_origin h (e i) r : ℝ))
  have hsmall : Tendsto (fun i => 4 * Real.sqrt (e i).val) F (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
      ((heatLocal_mesh_tendsto.comp he).sqrt.const_mul 4)
  have hzero : Tendsto (fun i => H i + u i) F (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hsmall
    exact (he.eventually (heatLocal_label_cast h r x b)).mono
      fun i hi => heatLocal_endpoint_error h (e i) r x b (u i) hi
  simpa only [add_sub_cancel_right, zero_sub] using hzero.sub hu

private theorem heatLocal_middle_tendsto {α : Type*} {F : Filter α}
    {e : α → TASEP.Positive} (he : Tendsto e F positiveAtZero)
    {k : ℕ} (h : TASEP.PackedWedge k) (r : TASEP.Positive)
    (n : α → ℕ) {z : α → ℝ} {z₀ : ℝ} (hz : Tendsto z F (𝓝 z₀)) :
    Tendsto (fun i => Real.sqrt (e i).val * ((heatMiddleCell h (e i) r (n i) (z i) : ℝ) +
      2 * (n i : ℝ) - (heatLocal_origin h (e i) r : ℝ))) F (𝓝 (-z₀)) := by
  let d := fun i => Real.sqrt (e i).val
  have hd (i : α) : 0 < d i := Real.sqrt_pos_of_pos (e i).property
  have hd₀ : Tendsto d F (𝓝 0) := by
    simpa only [d, Real.sqrt_zero, Function.comp_apply] using (heatLocal_mesh_tendsto.comp he).sqrt
  apply (heatLocal_scaled_floor_tendsto hd hd₀ hz).neg.congr
  intro i
  simp only [heatMiddleCell, heatLocal_origin, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, d]
  ring

private theorem heatLocal_reflected_tendsto {α : Type*} {F : Filter α}
    {e : α → TASEP.Positive} (he : Tendsto e F positiveAtZero)
    (t : TASEP.Positive) (s n : α → ℕ) (p q C : α → ℤ)
    (hlen : Tendsto (fun i => (e i).val * (n i : ℝ)) F (𝓝 t.val))
    {u v : ℝ}
    (hp : Tendsto (fun i => Real.sqrt (e i).val *
      ((p i : ℝ) + 2 * (s i : ℝ) - (C i : ℝ))) F (𝓝 (-u)))
    (hq : Tendsto (fun i => Real.sqrt (e i).val *
      ((q i : ℝ) + 2 * ((s i + n i : ℕ) : ℝ) - (C i : ℝ))) F (𝓝 (-v))) :
    Tendsto (fun i => (Real.sqrt (e i).val)⁻¹ * TASEP.qPower (n i) (p i) (q i))
      F (𝓝 (heatKernel t u v)) := by
  let d := fun i => Real.sqrt (e i).val
  have hd (i : α) : 0 < d i := Real.sqrt_pos_of_pos (e i).property
  have hd₀ : Tendsto d F (𝓝 0) := by
    simpa only [d, Real.sqrt_zero, Function.comp_apply] using (heatLocal_mesh_tendsto.comp he).sqrt
  have hn : Tendsto (fun i => d i ^ 2 * (n i : ℝ)) F (𝓝 t.val) := by
    apply hlen.congr
    intro i
    rw [show d i ^ 2 = (e i).val from Real.sq_sqrt (e i).property.le]
  have hw : Tendsto (fun i => d i * ((p i : ℝ) - q i - 2 * (n i : ℝ))) F
      (𝓝 (v - u)) := by
    have h := hp.sub hq
    rw [show -u - -v = v - u by ring] at h
    apply h.congr
    intro i
    push_cast
    ring
  have h := heatLocal_qPower_tendsto hd hd₀ t n p q (v - u) hn hw
  rwa [show (v - u) ^ 2 = (u - v) ^ 2 by ring] at h

/-- Uniform local limits for both factors of the packed geometric heat kernel. -/
theorem packedHeat_halfCell_local_limits {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) {x y : ℝ} (hxy : x < y) (b c : ℝ)
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    let t : TASEP.Positive := ⟨(y - x) / 2, div_pos (sub_pos.mpr hxy) two_pos⟩
    let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
    let a := fun ε => D ε / 2
    let a' := fun ε => D ε - a ε
    let l := fun ε => packedLabel h ε r y c + a ε
    ∀ᶠ ε in positiveAtZero, ∀ u v z : ℝ, |u| ≤ R → |v| ≤ R → |z| ≤ R →
      |(Real.sqrt ε.val)⁻¹ * TASEP.qPower (a ε) (packedCell h ε y c v)
        (heatMiddleCell h ε r (l ε) z) - heatKernel t v z| ≤ η ∧
      |(Real.sqrt ε.val)⁻¹ * TASEP.qPower (a' ε) (heatMiddleCell h ε r (l ε) z)
        (packedCell h ε x b u) - heatKernel t z u| ≤ η := by
  dsimp only
  let t : TASEP.Positive := ⟨(y - x) / 2, div_pos (sub_pos.mpr hxy) two_pos⟩
  let n₀ := fun ε => packedLabel h ε r y c
  let n₁ := fun ε => packedLabel h ε r x b
  let D := fun ε => n₁ ε - n₀ ε
  let a := fun ε => D ε / 2
  let a' := fun ε => D ε - a ε
  let l := fun ε => n₀ ε + a ε
  obtain ⟨hsplit, ha, ha'⟩ := heatLocal_packedLabel_halves h r hxy b c
  have hheat : Continuous (fun w : ℝ × ℝ => heatKernel t w.1 w.2) := by
    unfold heatKernel
    fun_prop
  have he (w : ℝ × ℝ) :
      Tendsto (Prod.fst : TASEP.Positive × (ℝ × ℝ) → TASEP.Positive)
        (positiveAtZero ×ˢ 𝓝 w) positiveAtZero := tendsto_fst
  have h₁ : ∀ᶠ ε in positiveAtZero, ∀ v z : ℝ, |v| ≤ R → |z| ≤ R →
      |(Real.sqrt ε.val)⁻¹ * TASEP.qPower (a ε) (packedCell h ε y c v)
        (heatMiddleCell h ε r (l ε) z) - heatKernel t v z| ≤ η := by
    refine heatLocal_uniform_box hheat (fun w => ?_) R η hR hη
    have hv := (continuous_fst.tendsto w).comp
      (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 w) (𝓝 w))
    have hz := (continuous_snd.tendsto w).comp
      (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 w) (𝓝 w))
    exact heatLocal_reflected_tendsto (he w) t (n₀ ∘ Prod.fst) (a ∘ Prod.fst) _ _
      (heatLocal_origin h ·.1 r) (ha.comp (he w))
      (heatLocal_endpoint_tendsto (he w) h r y c hv)
      (heatLocal_middle_tendsto (he w) h r (l ∘ Prod.fst) hz)
  have h₂ : ∀ᶠ ε in positiveAtZero, ∀ z u : ℝ, |z| ≤ R → |u| ≤ R →
      |(Real.sqrt ε.val)⁻¹ * TASEP.qPower (a' ε) (heatMiddleCell h ε r (l ε) z)
        (packedCell h ε x b u) - heatKernel t z u| ≤ η := by
    refine heatLocal_uniform_box hheat (fun w => ?_) R η hR hη
    have hz := (continuous_fst.tendsto w).comp
      (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 w) (𝓝 w))
    have hu := (continuous_snd.tendsto w).comp
      (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 w) (𝓝 w))
    have hend := heatLocal_endpoint_tendsto (he w) h r x b hu
    have hadd := (he w).eventually hsplit
    have hend' : Tendsto (fun i : TASEP.Positive × (ℝ × ℝ) =>
        Real.sqrt i.1.val * ((packedCell h i.1 x b i.2.2 : ℝ) +
          2 * ((l i.1 + a' i.1 : ℕ) : ℝ) - (heatLocal_origin h i.1 r : ℝ)))
        (positiveAtZero ×ˢ 𝓝 w) (𝓝 (-w.2)) := by
      apply hend.congr'
      filter_upwards [hadd] with i hi
      change l i.1 + a' i.1 = n₁ i.1 at hi
      rw [hi]
      rfl
    exact heatLocal_reflected_tendsto (he w) t (l ∘ Prod.fst) (a' ∘ Prod.fst) _ _
      (heatLocal_origin h ·.1 r) (ha'.comp (he w))
      (heatLocal_middle_tendsto (he w) h r (l ∘ Prod.fst) hz) hend'
  filter_upwards [h₁, h₂] with ε hε₁ hε₂ u v z hu hv hz
  exact ⟨hε₁ v z hv hz, hε₂ z u hz hu⟩

end KPZDirectedLandscape.KPZFixedPoint
