/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.LocalCoordinates
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.Stirling

/-! The local limit for geometric-walk masses at the diffusive scale. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatLocal_normalization {t : ℝ} (ht : 0 < t) (w : ℝ) :
    t / (2 * t) * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
      (Real.sqrt (2 * (2 * t)) / (Real.sqrt (2 * t) * Real.sqrt (2 * t))) *
      Real.exp (-(w ^ 2) / (4 * t)) =
      Real.exp (-(w ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) := by
  have hp := Real.pi_pos
  rw [show 4 * Real.pi * t = Real.pi * (2 * (2 * t)) by ring,
    Real.sqrt_mul hp.le, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * t)]
  have hp' : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs' : Real.sqrt (2 * (2 * t)) ≠ 0 := by positivity
  field_simp [ht.ne', hp', hs']
  exact Real.sq_sqrt (by positivity)

/-- A moving lattice displacement is allowed, provided its centered, scaled value converges. -/
theorem heatLocal_qPower_tendsto {α : Type*} {F : Filter α} {d : α → ℝ}
    (hd : ∀ i, 0 < d i) (hd₀ : Tendsto d F (𝓝 0))
    (t : TASEP.Positive) (a : α → ℕ) (p q : α → ℤ) (w : ℝ)
    (ha : Tendsto (fun i => d i ^ 2 * (a i : ℝ)) F (𝓝 t.val))
    (hw : Tendsto (fun i => d i * ((p i : ℝ) - q i - 2 * (a i : ℝ))) F (𝓝 w)) :
    Tendsto (fun i => (d i)⁻¹ * TASEP.qPower (a i) (p i) (q i)) F
      (𝓝 (Real.exp (-(w ^ 2) / (4 * t.val)) / Real.sqrt (4 * Real.pi * t.val))) := by
  let c : α → ℤ := fun i => p i - q i - (a i : ℤ)
  let b : α → ℕ := fun i => (c i).toNat
  let m : α → ℕ := fun i => a i + b i
  have ht : 0 < t.val := t.property
  have hd₂ := hd₀.pow 2
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd₂
  have hc : Tendsto (fun i => d i ^ 2 * (c i : ℝ)) F (𝓝 t.val) := by
    have h := ha.add (hd₀.mul hw)
    simp only [zero_mul, add_zero] at h
    apply h.congr
    intro i
    dsimp [c]
    push_cast
    ring
  have hcpos : ∀ᶠ i in F, 0 < c i := by
    filter_upwards [hc.eventually_const_lt ht] with i hi
    have hci := (mul_pos_iff_of_pos_left (pow_pos (hd i) 2)).mp hi
    exact_mod_cast hci
  have hcast : ∀ᶠ i in F, (b i : ℤ) = c i :=
    hcpos.mono fun _ hi => Int.toNat_of_nonneg hi.le
  have hb : Tendsto (fun i => d i ^ 2 * (b i : ℝ)) F (𝓝 t.val) := by
    apply hc.congr'
    filter_upwards [hcast] with i hi
    have hi' : (b i : ℝ) = (c i : ℝ) := by exact_mod_cast hi
    rw [hi']
  have hm : Tendsto (fun i => d i ^ 2 * (m i : ℝ)) F (𝓝 (2 * t.val)) := by
    simpa only [m, Nat.cast_add, mul_add, two_mul] using ha.add hb
  have hw' : Tendsto (fun i => d i * ((b i : ℝ) - a i)) F (𝓝 w) := by
    apply hw.congr'
    filter_upwards [hcast] with i hi
    have hi' : (b i : ℝ) = (c i : ℝ) := by exact_mod_cast hi
    rw [hi']
    dsimp [c]
    push_cast
    ring
  have hexp := (Real.continuous_exp.tendsto _).comp (heatStirling_exponent_tendsto hd
    (fun i => Nat.cast_nonneg (a i)) (fun i => Nat.cast_nonneg (b i)) ht hd₀
    (by simpa only [m, Nat.cast_add] using hm) hw')
  have haTop := heatLocal_length_tendsto (a := a) (fun i => sq_nonneg (d i)) hd₂ ht ha
  have hbTop := heatLocal_length_tendsto (a := b) (fun i => sq_nonneg (d i)) hd₂ ht hb
  have hmTop := heatLocal_length_tendsto (a := m) (fun i => sq_nonneg (d i)) hd₂ (by positivity) hm
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hratio := (hS.comp hmTop).div ((hS.comp haTop).mul (hS.comp hbTop)) (by positivity)
  have hroota := (ha.const_mul 2).sqrt
  have hrootb := (hb.const_mul 2).sqrt
  have hrootm := (hm.const_mul 2).sqrt
  have hroots := hrootm.div (hroota.mul hrootb) (by positivity)
  have halpha := ha.div hm (by positivity)
  have hlim := ((halpha.mul hratio).mul hroots).mul hexp
  rw [heatLocal_normalization ht] at hlim
  apply hlim.congr'
  filter_upwards [haTop.eventually_ge_atTop 1, hbTop.eventually_ge_atTop 1, hcast]
    with i hai hbi hi
  have hgap : p i - q i = (a i : ℤ) + (b i : ℤ) := by dsimp [c] at hi; omega
  have hmpos : 0 < (m i : ℝ) := by
    have : 0 < m i := by dsimp [m]; omega
    exact_mod_cast this
  have hα : d i ^ 2 * (a i : ℝ) / (d i ^ 2 * (m i : ℝ)) = (a i : ℝ) / (m i : ℝ) := by
    field_simp [(hd i).ne', hmpos.ne']
  change (d i ^ 2 * (a i : ℝ) / (d i ^ 2 * (m i : ℝ))) * _ * _ * _ =
    (d i)⁻¹ * TASEP.qPower (a i) (p i) (q i)
  rw [hα, heatLocal_qPower_binomial _ _ hai _ _ hgap, ← mul_assoc,
    heatStirling_binomial_eq _ (hd i) _ _ hai hbi]
  simp only [m, Nat.cast_add, Pi.div_apply, Function.comp_apply]

/-- Joint convergence when the two heights approach fixed heights with the mesh. -/
theorem heatLocal_centered_tendsto {α : Type*} {F : Filter α} {e : α → TASEP.Positive}
    (he : Tendsto e F positiveAtZero) (t : TASEP.Positive) {a : α → ℕ}
    (ha : Tendsto (fun i => (e i).val * (a i : ℝ)) F (𝓝 t.val))
    {u v : α → ℝ} {u₀ v₀ : ℝ} (hu : Tendsto u F (𝓝 u₀)) (hv : Tendsto v F (𝓝 v₀)) :
    Tendsto (fun i => centeredGeometricCell (e i) (a i) (u i) (v i)) F
      (𝓝 (heatKernel t u₀ v₀)) := by
  let d := fun i => Real.sqrt (e i).val
  have hd (i : α) : 0 < d i := Real.sqrt_pos_of_pos (e i).property
  have hd₀ : Tendsto d F (𝓝 0) := by
    simpa only [d, Function.comp_apply, Real.sqrt_zero] using (heatLocal_mesh_tendsto.comp he).sqrt
  have hscaled : Tendsto (fun i => d i ^ 2 * (a i : ℝ)) F (𝓝 t.val) := by
    apply ha.congr
    intro i
    rw [show d i ^ 2 = (e i).val from Real.sq_sqrt (e i).property.le]
  have hround := (heatLocal_scaled_floor_tendsto hd hd₀ hv).sub
    (heatLocal_scaled_floor_tendsto hd hd₀ hu)
  let p : α → ℤ := fun i => -⌊u i / d i⌋
  let q : α → ℤ := fun i => -⌊v i / d i⌋ - 2 * (a i : ℤ)
  have hw : Tendsto (fun i => d i * ((p i : ℝ) - q i - 2 * (a i : ℝ))) F (𝓝 (v₀ - u₀)) := by
    apply hround.congr
    intro i
    dsimp [p, q]
    push_cast
    ring
  have h := heatLocal_qPower_tendsto hd hd₀ t a p q (v₀ - u₀) hscaled hw
  rwa [show (v₀ - u₀) ^ 2 = (u₀ - v₀) ^ 2 by ring] at h

/-- Joint limits imply uniform convergence on compact boxes of heights. -/
theorem heatLocal_uniform_box {α : Type*} {F : Filter α} {f : α → ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun y : ℝ × ℝ => g y.1 y.2))
    (hf : ∀ y : ℝ × ℝ, Tendsto (fun z : α × (ℝ × ℝ) => f z.1 z.2.1 z.2.2)
      (F ×ˢ 𝓝 y) (𝓝 (g y.1 y.2)))
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ i in F, ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |f i u v - g u v| ≤ η := by
  let K := Icc (-R) R ×ˢ Icc (-R) R
  let P (z : α × (ℝ × ℝ)) := |f z.1 z.2.1 z.2.2 - g z.2.1 z.2.2| ≤ η
  have hwidth : -R ≤ R := by linarith
  have hc : IsCompact K := by
    simpa only [K, uIcc_of_le hwidth] using
      (isCompact_uIcc (a := -R) (b := R)).prod (isCompact_uIcc (a := -R) (b := R))
  have hlim (y : ℝ × ℝ) : ∀ᶠ z in F ×ˢ 𝓝 y, P z := by
    have herr := ((hf y).sub ((hg.tendsto y).comp tendsto_snd)).abs
    rw [sub_self, abs_zero] at herr
    exact herr.eventually_le_const hη
  have hall : ∀ᶠ z in F ×ˢ 𝓝ˢ K, P z :=
    hc.mem_prod_nhdsSet_of_forall (l := F) (s := {z | P z}) (fun y _ => hlim y)
  have hbox : ∀ᶠ i in F, ∀ y ∈ K, P (i, y) :=
    hall.curry.mono fun _ hs => hs.self_of_nhdsSet
  filter_upwards [hbox] with i hi u v hu hv
  exact hi (u, v) ⟨abs_le.mp hu, abs_le.mp hv⟩

theorem centeredGeometricCell_local_limit (t : TASEP.Positive) (n : TASEP.Positive → ℕ)
    (hn : Tendsto (fun ε => ε.val * (n ε : ℝ)) positiveAtZero (𝓝 t.val))
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ ε in positiveAtZero, ∀ u v : ℝ, |u| ≤ R → |v| ≤ R →
      |centeredGeometricCell ε (n ε) u v - heatKernel t u v| ≤ η := by
  refine heatLocal_uniform_box (g := heatKernel t) (by unfold heatKernel; fun_prop)
    (fun y => ?_) R η hR hη
  have hu := (continuous_fst.tendsto y).comp
    (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 y) (𝓝 y))
  have hv := (continuous_snd.tendsto y).comp
    (tendsto_snd : Tendsto Prod.snd (positiveAtZero ×ˢ 𝓝 y) (𝓝 y))
  exact heatLocal_centered_tendsto tendsto_fst t (hn.comp tendsto_fst) hu hv

end KPZDirectedLandscape.KPZFixedPoint
