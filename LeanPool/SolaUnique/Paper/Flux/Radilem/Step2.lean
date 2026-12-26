/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Record
public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Radilem: Step2 -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem grid_mass_finite {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (m : Radon.LocalSigned Q) (x₀ : Q) {R : ℝ}
    (hRQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) :
    m.pos (Radon.closedBallIn Q x₀ R) < ⊤ := by
  let _ := m.pos_lf
  apply IsCompact.measure_lt_top
  unfold Radon.closedBallIn
  rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact isCompact_euclidClosedBall (x₀ : Fin n → ℝ) R
  · intro y hy
    exact ⟨⟨y, hRQ hy⟩, rfl⟩

private theorem unbounded_record_values (a : ℕ → ℝ) (ha : ¬ BddAbove (Set.range a)) :
    let records := {k : ℕ | 1 ≤ k ∧ ∀ l < k, a l < a k}
    records.Infinite ∧ StrictMonoOn a records ∧
      Tendsto a (atTop ⊓ 𝓟 records) atTop := by
  classical
  have above (A : ℝ) : ∃ k, a k > A := by
    by_contra! h
    refine ha ⟨A, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact h k
  let records := {k : ℕ | 1 ≤ k ∧ ∀ l < k, a l < a k}
  change records.Infinite ∧ StrictMonoOn a records ∧
    Tendsto a (atTop ⊓ 𝓟 records) atTop
  have exceed (A : ℝ) : ∃ k ∈ records, A < a k := by
    have hex := above (max A (a 0))
    let k := Nat.find hex
    have hk : max A (a 0) < a k := Nat.find_spec hex
    have hk₀ : k ≠ 0 := by
      intro hk₀
      rw [hk₀] at hk
      exact (not_lt_of_ge (le_max_right _ _)) hk
    refine ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr hk₀, ?_⟩, (le_max_left _ _).trans_lt hk⟩
    intro l hl
    exact (le_of_not_gt (Nat.find_min hex hl)).trans_lt hk
  have hmono : StrictMonoOn a records := fun _ _ _ hk hl => hk.2 _ hl
  refine ⟨?_, hmono, tendsto_atTop.2 ?_⟩
  · intro hfin
    obtain ⟨A, hA⟩ := (hfin.image a).bddAbove
    obtain ⟨k, hk, hAk⟩ := exceed A
    exact (not_lt_of_ge (hA ⟨k, hk, rfl⟩)) hAk
  · intro A
    obtain ⟨j, hj, hAj⟩ := exceed A
    have hmem : ∀ᶠ k in 𝓟 records, k ∈ records := mem_principal_self records
    filter_upwards [(eventually_ge_atTop j).filter_mono inf_le_left,
      hmem.filter_mono inf_le_right] with k hjk hk
    exact hAj.le.trans (hmono.monotoneOn hj hk hjk)

private theorem wolff_lt_top_of_bounded_grid {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q) (x₀ : Q)
    {R₀ γ ϰ θ A : ℝ} (hR₀ : 0 < R₀)
    (hadm : {x | len (x - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ)))
    (hγ : 0 < γ) (hϰ : (n : ℝ) - p < ϰ) (hϰeq : ϰ = (n : ℝ) - p + (p - 1) * γ)
    (hθ : 0 < θ) (hθ₁ : θ < 1 / 4) (hA : 0 ≤ A)
    (hbound : ∀ k : ℕ, (θ ^ k * R₀) ^ (-ϰ) * m.pos.real
      (Radon.closedBallIn Q x₀ (θ ^ k * R₀)) ≤ A)
    (hB : (euclidBall (x₀ : Fin n → ℝ) R₀ : Set (Fin n → ℝ)) ⊆ Q) :
    let _ := m.pos_lf
    wolffPotential Q p hp hpn m.pos x₀ R₀ hR₀ hB < ⊤ := by
  classical
  let _ := m.pos_lf
  let R : ℕ → ℝ := fun k => θ ^ k * R₀
  let C := A * θ ^ (-ϰ)
  have hC : 0 ≤ C := mul_nonneg hA (Real.rpow_nonneg hθ.le _)
  have hp₁ : 0 < p - 1 := by linarith
  have hϰ₀ : 0 ≤ ϰ := by linarith
  have hθlt : θ < 1 := by linarith
  have hR (k : ℕ) : 0 < R k := mul_pos (pow_pos hθ _) hR₀
  have hRle (k : ℕ) : R k ≤ R₀ :=
    mul_le_of_le_one_left hR₀.le (pow_le_one₀ hθ.le hθlt.le)
  have hRsucc (k : ℕ) : R (k + 1) = θ * R k := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hRlim : Tendsto R atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθlt).mul_const R₀
  have integrable : IntegrableOn (fun ρ : ℝ => C ^ (1 / (p - 1)) * ρ ^ (γ - 1))
      (Set.Ioo 0 R₀) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hR₀).2 (by linarith)).const_mul _
  have hnonneg : ∀ᵐ ρ : ℝ ∂volume.restrict (Set.Ioo 0 R₀), 0 ≤
      C ^ (1 / (p - 1)) * ρ ^ (γ - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [] with ρ (hρ : ρ ∈ Set.Ioo 0 R₀)
    exact mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hρ.1.le _)
  have hdom := (lintegral_ofReal_ne_top_iff_integrable
    integrable.aestronglyMeasurable hnonneg).2 integrable
  unfold wolffPotential
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hdom)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [] with ρ hρ
  have hρ₀ : 0 < ρ := hρ.1
  have hex : ∃ k : ℕ, R (k + 1) < ρ := by
    obtain ⟨k, hk⟩ := (eventually_atTop.1 (hRlim (gt_mem_nhds hρ₀)))
    exact ⟨k, hk _ (Nat.le_succ _)⟩
  let k := Nat.find hex
  have hk : R (k + 1) < ρ := Nat.find_spec hex
  have hρk : ρ ≤ R k := by
    cases hk₀ : k with
    | zero => simpa [R, hk₀] using hρ.2.le
    | succ l =>
      have hl : l < k := by omega
      exact le_of_not_gt (hk₀ ▸ Nat.find_min hex hl)
  have hkρ : R k ≤ ρ / θ := by
    rw [le_div_iff₀ hθ, mul_comm, ← hRsucc]
    exact hk.le
  let B := Radon.closedBallIn Q x₀ (R k)
  have hBfin : m.pos B < ⊤ := grid_mass_finite m x₀
    (fun y hy => hadm (hy.trans ((hRle k).trans (by linarith))))
  have hmb : m.pos.real B ≤ A * R k ^ ϰ := by
    have hb := hbound k
    change R k ^ (-ϰ) * m.pos.real B ≤ A at hb
    rw [Real.rpow_neg (hR k).le, inv_mul_eq_div] at hb
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hR k) _)).1 hb
  have hmass : m.pos (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) ρ :
      Set (Fin n → ℝ))) ≤ ENNReal.ofReal (C * ρ ^ ϰ) := by
    calc
      _ ≤ m.pos B := measure_mono fun y hy =>
        (show len ((y : Fin n → ℝ) - (x₀ : Fin n → ℝ)) < ρ from hy).le.trans hρk
      _ = ENNReal.ofReal (m.pos.real B) := (ENNReal.ofReal_toReal hBfin.ne).symm
      _ ≤ ENNReal.ofReal (A * R k ^ ϰ) := ENNReal.ofReal_le_ofReal hmb
      _ ≤ ENNReal.ofReal (A * (ρ / θ) ^ ϰ) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hR k).le hkρ hϰ₀) hA)
      _ = ENNReal.ofReal (C * ρ ^ ϰ) := by
        dsimp [C]
        rw [Real.div_rpow hρ₀.le hθ.le, Real.rpow_neg hθ.le]
        ring_nf
  calc
    _ ≤ (ENNReal.ofReal (C * ρ ^ ϰ) / ENNReal.ofReal (ρ ^ ((n : ℝ) - p))) ^
          (1 / (p - 1)) / ENNReal.ofReal ρ :=
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
        (ENNReal.div_le_div_right hmass _) (by positivity)) _
    _ = ENNReal.ofReal (C ^ (1 / (p - 1)) * ρ ^ (γ - 1)) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hρ₀ _),
        ENNReal.ofReal_rpow_of_nonneg (p := 1 / (p - 1)) (div_nonneg
          (mul_nonneg hC (Real.rpow_nonneg hρ₀.le _))
          (Real.rpow_nonneg hρ₀.le _)) (by positivity),
        ← ENNReal.ofReal_div_of_pos hρ₀]
      congr 1
      rw [mul_div_assoc, ← Real.rpow_sub hρ₀, hϰeq, add_sub_cancel_left,
        Real.mul_rpow hC (Real.rpow_nonneg hρ₀.le _), ← Real.rpow_mul hρ₀.le]
      have he : (p - 1) * γ * (1 / (p - 1)) = γ := by field_simp
      rw [he, mul_div_assoc]
      congr 1
      calc
        ρ ^ γ / ρ = ρ ^ γ / ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ρ ^ (γ - 1) := (Real.rpow_sub hρ₀ _ _).symm

/-- `radilem#step2`: a divergent Wolff potential forces unbounded
grid densities. The strict records are infinite, and their densities strictly increase
and tend to infinity along the record indices. -/
theorem radilem.step2 {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q) (hm₀ : m.neg = 0)
    (x₀ : Q) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hadm : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ)))
    (γ ϰ θ : ℝ) (hγ : 0 < γ) (hϰ : (n : ℝ) - p < ϰ)
    (hϰeq : ϰ = (n : ℝ) - p + (p - 1) * γ) (hθ : 0 < θ) (hθ' : θ < 1 / 4)
    (hW : let _ := m.pos_lf
      wolffPotential Q p hp hpn m.pos x₀ R₀ hR₀
        (fun y hy => hadm ((show len (y - (x₀ : Fin n → ℝ)) < R₀ from hy).le.trans (by
            linarith))) = ⊤) :
    let a : ℕ → ℝ := fun k =>
      (θ ^ k * R₀) ^ (-ϰ) * (m.pos.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)) -
        m.neg.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)))
    let records : Set ℕ :=
      {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
    (⨆ k : ℕ, (a k : EReal)) = ⊤ ∧ records.Infinite ∧ StrictMonoOn a records ∧
      Tendsto a (atTop ⊓ 𝓟 records) atTop := by
  let a : ℕ → ℝ := fun k =>
    (θ ^ k * R₀) ^ (-ϰ) * (m.pos.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)) -
      m.neg.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)))
  have hunbounded : ¬ BddAbove (Set.range a) := by
    rintro ⟨A, hA⟩
    have hb : ∀ k : ℕ, (θ ^ k * R₀) ^ (-ϰ) *
        m.pos.real (Radon.closedBallIn Q x₀ (θ ^ k * R₀)) ≤ max 0 A := by
      intro k
      have hk : a k ≤ A := hA (Set.mem_range_self k)
      simpa only [a, hm₀, measureReal_zero, Pi.zero_apply, sub_zero] using hk.trans
          (le_max_right 0 A)
    have hfin := wolff_lt_top_of_bounded_grid hp hpn Q m x₀ hR₀ hadm hγ hϰ hϰeq
      hθ hθ' (le_max_left 0 A) hb (fun y hy => hadm ((show len (y - (x₀ : Fin n → ℝ)) < R₀ from
          hy).le.trans (by linarith)))
    exact hfin.ne hW
  refine ⟨?_, unbounded_record_values a hunbounded⟩
  by_contra htop
  have hne : (⨆ k : ℕ, (a k : EReal)) ≠ ⊥ :=
    ne_of_gt (EReal.bot_lt_coe (a 0) |>.trans_le (le_iSup (fun k => (a k : EReal)) 0))
  refine hunbounded ⟨(⨆ k : ℕ, (a k : EReal)).toReal, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact EReal.coe_le_coe_iff.mp
    ((le_iSup (fun k => (a k : EReal)) k).trans_eq (EReal.coe_toReal htop hne).symm)

end PLaplace.Paper

end
