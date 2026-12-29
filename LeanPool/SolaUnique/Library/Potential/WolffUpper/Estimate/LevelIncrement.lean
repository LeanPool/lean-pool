/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.LevelFlux
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# The one-scale level increment

The clipped flux and annular energy bounds control the increment
between two levels on a single scale.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ENNReal ContDiff

private theorem WU2_level_sobolev_from_cutoffs {n : ℕ} {p CS Mc Vb δ ρ a a' : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hCS : 0 < CS) (hMc : 0 < Mc)
    (hVb : 0 < Vb) (hδ0 : 0 < δ) (hρ : 0 < ρ) (hΔ : a < a')
    {x : Fin n → ℝ} {mm : ℕ} {v : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjet : MemSobolevLoc (euclidBall x (4 * ρ)) p hp1.le v Gv)
    (hSob : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ)
      (H : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolevLoc Q p hp1.le w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal CS * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))))
    {φ φ₂ : (Fin n → ℝ) → ℝ}
    (hφ0 : ∀ y, 0 ≤ φ y) (hφone : ∀ y, len (y - x) ≤ 7 * ρ / 6 → φ y = 1)
    (hφ₂s : ContDiff ℝ ∞ φ₂) (hφ₂c : HasCompactSupport φ₂)
    (hφ₂t : tsupport φ₂ ⊆ {y | len (y - x) ≤ 7 * ρ / 6})
    (hφ₂0 : ∀ y, 0 ≤ φ₂ y) (hφ₂1 : ∀ y, φ₂ y ≤ 1)
    (hφ₂one : ∀ y, len (y - x) ≤ ρ → φ₂ y = 1)
    (hφ₂L : ∀ y, len (fun i => fderiv ℝ φ₂ y (Pi.single i 1)) ≤ 6 * Mc / ρ)
    (hvol : ∀ s, 0 < s → volume.real (euclidBall x s : Set (Fin n → ℝ)) = s ^ n * Vb) :
    let P : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
    let α := p / P
    let c₀ := (Vb ^ (1 / P) / (2 * CS)) ^ p
    let T₁ := Vb ^ (1 / P) / (2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p))
    let B4 := euclidBall x (4 * ρ)
    let B2 := euclidBall x (2 * ρ)
    let B1 := euclidBall x ρ
    let _V : (Fin n → ℝ) → ℝ := fun y => (max (v y - a) 0 - max (v y - a') 0) / (a' - a)
    let GV : (Fin n → ℝ) → (Fin n → ℝ) := fun y => (1 / (a' - a)) •
      ((if a < v y then Gv y else 0) - (if a' < v y then Gv y else 0))
    let θ : (Fin n → ℝ) → ℝ := fun y => φ y ^ mm
    let J := ∫ y in (B4 : Set (Fin n → ℝ)), θ y * len (GV y) ^ p
    let E : Set (Fin n → ℝ) := {y | a' ≤ v y} ∩ (B1 : Set (Fin n → ℝ))
    let F : Set (Fin n → ℝ) := {y | a < v y} ∩ (B2 : Set (Fin n → ℝ))
    Integrable (fun y => θ y * len (GV y) ^ p) (volume.restrict (B4 : Set (Fin n → ℝ))) →
    MeasurableSet E → volume E < ⊤ → MeasurableSet F → volume F < ⊤ →
    volume.real F ≤ δ * volume.real (B2 : Set (Fin n → ℝ)) →
    δ * volume.real (B1 : Set (Fin n → ℝ)) ≤ volume.real E →
    δ ^ (1 / (n : ℝ)) ≤ T₁ → c₀ * δ ^ α * ρ ^ ((n : ℝ) - p) ≤ J := by
  intro P α c₀ T₁ B4 B2 B1 V GV θ J E F iF1 hEm hEfin hFm hFfin ha ha' hδT₁
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hΔ0 : 0 < a' - a := sub_pos.2 hΔ
  have hP0 : 0 < P := by dsimp [P]; positivity
  have hnP : (n : ℝ) / P = ((n : ℝ) - p) / p := by dsimp [P]; field_simp
  have hPinv : 1 / p - 1 / P = 1 / (n : ℝ) := by dsimp [P]; field_simp; ring
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => pow_nonneg (hφ0 y) _
  have hVjet := WU2_band_locJet hp1.le hjet a a'
  have hV01 : ∀ y, 0 ≤ V y ∧ V y ≤ 1 := fun y => WU2_band_bounds hΔ
  have hL0 : 0 < 6 * Mc / ρ := by positivity
  have hB1sub : (B1 : Set (Fin n → ℝ)) ⊆ B4 := PLaplace.euclidBall_mono x (by linarith)
  have hJ0 : 0 ≤ J := integral_nonneg fun y =>
    mul_nonneg (hθ0 y) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
  have hθφ₂ : ∀ y, φ₂ y ^ p ≤ θ y := by
    intro y
    by_cases hy : len (y - x) ≤ 7 * ρ / 6
    · rw [show θ y = 1 by simp only [θ, hφone y hy, one_pow]]
      exact Real.rpow_le_one (hφ₂0 y) (hφ₂1 y) hp0.le
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ₂t h)), Real.zero_rpow hp0.ne']
      exact hθ0 y
  have hφ₂B4 : tsupport φ₂ ⊆ (B4 : Set (Fin n → ℝ)) := fun y hy => by
    have : len (y - x) ≤ 7 * ρ / 6 := hφ₂t hy
    change len (y - x) < 4 * ρ
    linarith
  have hE1 : ∀ y ∈ E, 1 ≤ φ₂ y * V y := by
    rintro y ⟨hy1, hy2⟩
    have hy1' : a' ≤ v y := hy1
    have hy2' : len (y - x) < ρ := hy2
    rw [hφ₂one y hy2'.le, one_mul]
    change 1 ≤ (max (v y - a) 0 - max (v y - a') 0) / (a' - a)
    rw [max_eq_left (by linarith), max_eq_left (by linarith), le_div_iff₀ hΔ0]
    linarith
  have hF0 : ∀ y, y ∉ F → V y * len (fun i => fderiv ℝ φ₂ y (Pi.single i 1)) = 0 := by
    intro y hy
    by_cases hya : a < v y
    · have hyB : y ∉ (B2 : Set (Fin n → ℝ)) := fun h => hy ⟨hya, h⟩
      change ¬ len (y - x) < 2 * ρ at hyB
      have hD : (fun i => fderiv ℝ φ₂ y (Pi.single i 1)) = 0 := by
        funext i
        rw [PLaplace.fderiv_eq_zero_of_notMem hφ₂t (show ¬ len (y - x) ≤ 7 * ρ / 6 by
          intro h; linarith)]
        rfl
      rw [hD, PLaplace.len_zero, mul_zero]
    · have : V y = 0 := by
        change (max (v y - a) 0 - max (v y - a') 0) / (a' - a) = 0
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        simp
      rw [this, zero_mul]
  have hsob := WU2_sobolev_lower hp1 hpn hCS hSob hVjet (fun y => (hV01 y).1)
    (fun y => (hV01 y).2) hφ₂s hφ₂c hφ₂B4 hφ₂0 hL0.le hφ₂L hθφ₂ iF1 hEm
    (fun y hy => hB1sub hy.2) hEfin hE1 hFm hFfin hF0
  have hsob' : volume.real E ^ (1 / P) ≤
      CS * (J ^ (1 / p) + 6 * Mc / ρ * volume.real F ^ (1 / p)) := hsob
  have hEV : δ * (Vb * ρ ^ (n : ℝ)) ≤ volume.real E := by
    rw [Real.rpow_natCast]
    calc δ * (Vb * ρ ^ n) = δ * volume.real (B1 : Set (Fin n → ℝ)) := by
          simp only [B1, hvol _ hρ]; ring
      _ ≤ volume.real E := ha'
  have hFV' : volume.real F ≤ δ * (Vb * ((2 : ℝ) ^ (n : ℝ) * ρ ^ (n : ℝ))) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    calc volume.real F ≤ δ * volume.real (B2 : Set (Fin n → ℝ)) := ha
      _ = δ * (Vb * (2 ^ n * ρ ^ n)) := by
          change δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) = _
          rw [hvol _ (by positivity), mul_pow]; ring
  have hsmall : 2 * CS * (6 * Mc) * (Vb * (2 : ℝ) ^ (n : ℝ)) ^ (1 / p) * δ ^ (1 / p) ≤
      (δ * Vb) ^ (1 / P) := by
    rw [Real.rpow_natCast]
    have hsplit : δ ^ (1 / p) = δ ^ (1 / P) * δ ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_add hδ0]
      congr 1
      linarith [hPinv]
    have hK1 : 0 < 2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p) := by positivity
    have hT : 2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p) * T₁ = Vb ^ (1 / P) := by
      dsimp only [T₁]
      field_simp
    rw [hsplit, Real.mul_rpow hδ0.le hVb.le]
    calc 2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p) * (δ ^ (1 / P) * δ ^ (1 / (n : ℝ)))
        = δ ^ (1 / P) * (2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p) * δ ^ (1 / (n : ℝ))) := by
          ring
      _ ≤ δ ^ (1 / P) * (2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p) * T₁) := by
          gcongr
      _ = δ ^ (1 / P) * Vb ^ (1 / P) := by rw [hT]
  have halg := WU2_sobolev_algebra (n := (n : ℝ)) (L := 6 * Mc) hp1 hP0 hnP hCS
    (by positivity) hVb hδ0 hρ hJ0 hEV measureReal_nonneg hFV' hsob' hsmall
  refine le_trans (le_of_eq ?_) halg
  dsimp only [c₀, α]
  rw [Real.mul_rpow hδ0.le hVb.le, mul_div_assoc,
    Real.mul_rpow (Real.rpow_nonneg hδ0.le _) (by positivity), ← Real.rpow_mul hδ0.le]
  ring_nf

private theorem WU2_level_cutoffs {n : ℕ} {Mc : ℝ} (hMc : 0 < Mc)
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ Mc / (R - r))
    (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let B4 := euclidBall x (4 * ρ)
    let B2 := euclidBall x (2 * ρ)
    let K : Set (Fin n → ℝ) := {y | len (y - x) ≤ 4 * ρ / 3}
    let L : ℝ := 6 * Mc / ρ
    ∃ φ φ₂ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧
      tsupport φ ⊆ K ∧ (∀ y, 0 ≤ φ y) ∧ (∀ y, φ y ≤ 1) ∧
      (∀ y, len (y - x) ≤ 7 * ρ / 6 → φ y = 1) ∧
      (∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ L) ∧
      ContDiff ℝ ∞ φ₂ ∧ HasCompactSupport φ₂ ∧
      tsupport φ₂ ⊆ {y | len (y - x) ≤ 7 * ρ / 6} ∧
      (∀ y, 0 ≤ φ₂ y) ∧ (∀ y, φ₂ y ≤ 1) ∧
      (∀ y, len (y - x) ≤ ρ → φ₂ y = 1) ∧
      (∀ y, len (fun i => fderiv ℝ φ₂ y (Pi.single i 1)) ≤ L) ∧
      IsCompact K ∧ K ⊆ (B4 : Set (Fin n → ℝ)) ∧ K ⊆ (B2 : Set (Fin n → ℝ)) ∧
      (∀ y ∉ K, (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0) ∧
      (∀ y, len (y - x) < 7 * ρ / 6 → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0) := by
  intro B4 B2 K L
  -- the cutoffs
  obtain ⟨φ, hφs, hφc, hφt, hφ0, hφ1, hφone, hφD⟩ :=
    hcut x (7 * ρ / 6) (4 * ρ / 3) (by positivity) (by linarith)
  have hφL : ∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ L := fun y => by
    refine (hφD y).trans (le_of_eq ?_)
    dsimp only [L]
    field_simp
    ring
  obtain ⟨φ₂, hφ₂s, hφ₂c, hφ₂t, hφ₂0, hφ₂1, hφ₂one, hφ₂D⟩ :=
    hcut x ρ (7 * ρ / 6) hρ.le (by linarith)
  have hφ₂L : ∀ y, len (fun i => fderiv ℝ φ₂ y (Pi.single i 1)) ≤ L := fun y => by
    refine (hφ₂D y).trans (le_of_eq ?_)
    dsimp only [L]
    field_simp
    ring
  have hK : IsCompact K := PLaplace.isCompact_euclidClosedBall x _
  have hKB4 : K ⊆ (B4 : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 4 * ρ
    have : len (y - x) ≤ 4 * ρ / 3 := hy
    linarith
  have hKB2 : K ⊆ (B2 : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 2 * ρ
    have : len (y - x) ≤ 4 * ρ / 3 := hy
    linarith
  have hDφK : ∀ y, y ∉ K → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := fun y hy => by
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem hφt hy]
    rfl
  have hDφin : ∀ y, len (y - x) < 7 * ρ / 6 → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := by
    intro y hy
    have hev : φ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      have ho : IsOpen {z : Fin n → ℝ | len (z - x) < 7 * ρ / 6} :=
        isOpen_lt (PLaplace.continuous_len_sub x) continuous_const
      filter_upwards [ho.mem_nhds hy] with z hz
      exact hφone z (le_of_lt hz)
    funext i
    rw [WU2_fderiv_eq_zero_of_eventually hev]
    rfl
  exact ⟨φ, φ₂, hφs, hφt, hφ0, hφ1, hφone, hφL, hφ₂s, hφ₂c, hφ₂t, hφ₂0, hφ₂1,
    hφ₂one, hφ₂L, hK, hKB4, hKB2, hDφK, hDφin⟩

private theorem WU2_cutoff_integral_bound {n : ℕ} {p L a : ℝ}
    (hp0 : 0 < p) {B4 B2 K : Set (Fin n → ℝ)} (hKB2 : K ⊆ B2) (hB24 : B2 ⊆ B4)
    {v : (Fin n → ℝ) → ℝ} {Dφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφL : ∀ y, len (Dφ y) ≤ L) (hDφK : ∀ y ∉ K, Dφ y = 0) :
    let F : Set (Fin n → ℝ) := {y | a < v y} ∩ B2
    let F2 : (Fin n → ℝ) → ℝ := fun y => (if a < v y then (1 : ℝ) else 0) * len (Dφ y) ^ p
    MeasurableSet F → volume F < ⊤ → Integrable F2 (volume.restrict B4) →
    (∫ y in B4, F2 y) ≤ L ^ p * volume.real F := by
  intro F F2 hFm hFfin iF2
  have hFB4 : F ⊆ B4 := fun y hy => hB24 hy.2
  have hdom : ∀ y, F2 y ≤ F.indicator (fun _ => L ^ p) y := by
    intro y
    by_cases hy : y ∈ F
    · rw [Set.indicator_of_mem hy]
      simp only [F2, show a < v y from hy.1, ↓reduceIte, one_mul]
      exact Real.rpow_le_rpow (PLaplace.len_nonneg _) (hφL y) hp0.le
    · rw [Set.indicator_of_notMem hy]
      simp only [F2]
      by_cases hya : a < v y
      · have hyK : y ∉ K := fun h => hy ⟨hya, hKB2 h⟩
        rw [hDφK y hyK, PLaplace.len_zero, Real.zero_rpow hp0.ne', mul_zero]
      · simp [hya]
  have hint : Integrable (F.indicator fun _ => L ^ p) (volume.restrict B4) :=
    (integrable_indicator_iff hFm).2 (integrableOn_const
      ((Measure.restrict_apply hFm).trans_le (measure_mono Set.inter_subset_left)
        |>.trans_lt hFfin).ne)
  calc ∫ y in B4, F2 y
      ≤ ∫ y in B4, F.indicator (fun _ => L ^ p) y :=
        integral_mono iF2 hint hdom
    _ = L ^ p * volume.real F := by
        rw [integral_indicator hFm, setIntegral_const, smul_eq_mul, measureReal_def,
          Measure.restrict_apply hFm, Set.inter_eq_left.2 hFB4, ← measureReal_def, mul_comm]

private theorem WU2_shell_integral_bound {n : ℕ} {p κ ν Λ Mc Ac Cq CZ Vb δ ρ a a' M m : ℝ}
    (hp1 : 1 < p) (hν : 0 < ν) (hΛ : 0 < Λ) (hMc : 0 < Mc) (hAc : 0 < Ac)
    (hCq : 1 ≤ Cq) (hCZ : 1 ≤ CZ) (hVb : 0 < Vb) (hδ0 : 0 < δ)
    (hρ : 0 < ρ) (hΔ : a < a') (hm'0 : 0 ≤ m) (ha'M : M ≤ a')
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ Mc / (R - r))
    (hCacc : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), Positive.IsSubsolution Q p b v G →
      ∀ (k : ℝ) (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (if k < v x then G x else 0) ^ p) ≤
          Ac * ∫ x in (Q : Set (Fin n → ℝ)),
            max (v x - k) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqdef : q = p / (p + 1))
    (hsupb : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), Positive.IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
            ((Cq * (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) :
              ℝ) : EReal))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {mm : ℕ}
    {A : TopologicalSpace.Opens (Fin n → ℝ)}
    (hAB : (A : Set (Fin n → ℝ)) ⊆ (euclidBall x (4 * ρ) : Set (Fin n → ℝ)))
    (hAann : ∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ)))
    (hbA : Positive.StructureOn A p ν (κ * ν) b) {v : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hsubA : Positive.IsSubsolution A p b v Gv)
    (hjet : MemSobolevLoc (euclidBall x (4 * ρ)) p hp1.le v Gv)
    (hZint : IntegrableOn (fun y => max (v y - M) 0) (euclidBall x (2 * ρ) : Set (Fin n → ℝ))
      volume)
    (hm'avg : ⨍ y in (euclidBall x (2 * ρ) : Set (Fin n → ℝ)), max (v y - M) 0 ≤ CZ * m)
    (ha : volume.real ({y | a < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
      δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφL : ∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ 6 * Mc / ρ)
    (hDφK : ∀ y, ¬ len (y - x) ≤ 4 * ρ / 3 → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0)
    (hDφin : ∀ y, len (y - x) < 7 * ρ / 6 → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0)
    (hvol : ∀ s, 0 < s → volume.real (euclidBall x s : Set (Fin n → ℝ)) = s ^ n * Vb)
    (hfin : ∀ s, 0 < s → volume (euclidBall x s : Set (Fin n → ℝ)) < ⊤) :
    let KS := Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ
    let a1 := Ac * (36 * Mc) ^ p * (Vb * (3 / 2) ^ n)
    let a2 := (6 * Mc) ^ p * (Vb * 2 ^ n)
    let K₃ := Λ * mm * (a1 ^ ((p - 1) / p) * a2 ^ (1 / p) * KS ^ (p - 1))
    Λ * mm * (∫ y in (euclidBall x (4 * ρ) : Set (Fin n → ℝ)),
      len (if a' < v y then Gv y else 0) ^ (p - 1) * len (fun i => fderiv ℝ φ y (Pi.single i 1))) ≤
      K₃ * δ * ρ ^ ((n : ℝ) - p) * m ^ (p - 1) := by
  intro KS a1 a2 K₃
  let B4 := euclidBall x (4 * ρ)
  let B2 := euclidBall x (2 * ρ)
  let F : Set (Fin n → ℝ) := {y | a < v y} ∩ (B2 : Set (Fin n → ℝ))
  have hFfin : volume F < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (hfin _ (by positivity))
  let L : ℝ := 6 * Mc / ρ
  let F3 : (Fin n → ℝ) → ℝ := fun y => len (if a' < v y then Gv y else 0) ^ (p - 1) *
    len (fun i => fderiv ℝ φ y (Pi.single i 1))
  have hKS : 0 < KS := by dsimp [KS]; positivity
  -- the supremum bound on the closed annulus `13ρ/12 ≤ |y - x| ≤ 17ρ/12`
  have hvolS : volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
      δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) := by
    have h1 : volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
        volume.real F :=
      measureReal_mono (fun z hz => ⟨show a < v z by linarith [show a' < v z from hz.1],
        hz.2⟩) hFfin.ne
    exact h1.trans ha
  have hSb : ∀ᵐ z ∂(volume.restrict {y | 13 * ρ / 12 ≤ len (y - x) ∧
      len (y - x) ≤ 17 * ρ / 12}), max (v z - a') 0 ≤ KS * δ ^ (1 / p) * m := by
    have h := WU2_level_sup hq0 hq1 hCq hCZ hν hsupb hρ hAann hbA hvm hsubA hm'0 hδ0 ha'M
      hZint hm'avg hvolS
    have e : Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ * δ ^ ((1 - q) / q) * m =
        KS * δ ^ (1 / p) * m := by
      dsimp only [KS]
      rw [show (1 - q) / q = 1 / p by rw [hqdef]; field_simp; ring]
    rw [e] at h
    exact h
  -- the shell term
  have hφsh : ∀ y, (fun i => fderiv ℝ φ y (Pi.single i 1)) ≠ 0 →
      7 * ρ / 6 ≤ len (y - x) ∧ len (y - x) ≤ 4 * ρ / 3 := by
    intro y hy
    exact ⟨not_lt.1 fun h => hy (hDφin y h), not_lt.1 fun h => hy (hDφK y (not_le.2 h))⟩
  have hS0 : 0 ≤ KS * δ ^ (1 / p) * m := by
    have := Real.rpow_pos_of_pos hδ0 (1 / p)
    positivity
  have hT3 := WU2_level_shell hp1 hν hMc hcut hCacc hAc hρ hAB hAann
    (fun y hy => by change len (y - x) < 4 * ρ; linarith only [hy, hρ])
    (hfin _ (by positivity)) hbA hvm hsubA
    hjet hφs hφL hφsh hS0 hSb
  have hT3' : ∫ y in (B4 : Set (Fin n → ℝ)), F3 y ≤
      (Ac * (36 * Mc / ρ * (KS * δ ^ (1 / p) * m)) ^ p *
        volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ))) ^ ((p - 1) / p) *
      (L ^ p * volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))) ^
        (1 / p) := hT3
  have hVF : volume.real ({y | a' < v y} ∩ (B2 : Set (Fin n → ℝ))) ≤
      δ * ((2 * ρ) ^ n * Vb) := by
    have h1 : volume.real ({y | a' < v y} ∩ (B2 : Set (Fin n → ℝ))) ≤ volume.real F :=
      measureReal_mono (fun z hz => ⟨show a < v z by linarith [show a' < v z from hz.1],
        hz.2⟩) hFfin.ne
    have h2 : volume.real (B2 : Set (Fin n → ℝ)) = (2 * ρ) ^ n * Vb := hvol _ (by positivity)
    rw [← h2]
    exact h1.trans ha
  have hT3alg := WU2_shell_algebra (n := n) hp1 hAc.le hMc.le hρ hKS.le hδ0 hm'0 hVb.le
    measureReal_nonneg hVF (S := KS * δ ^ (1 / p) * m) rfl
  rw [hvol _ (by positivity)] at hT3'
  have hT3'' : Λ * mm * ∫ y in (B4 : Set (Fin n → ℝ)), F3 y ≤
      K₃ * δ * ρ ^ ((n : ℝ) - p) * m ^ (p - 1) := by
    have := mul_le_mul_of_nonneg_left (hT3'.trans hT3alg)
      (by positivity : (0 : ℝ) ≤ Λ * mm)
    refine this.trans (le_of_eq ?_)
    dsimp only [K₃, a1, a2]
    ring
  exact hT3''

/-- A lower bound of `v` on `B` is at most every level whose upper level set does not fill `B`. -/
private theorem WU2_le_level_of_volume {n : ℕ} {v : (Fin n → ℝ) → ℝ} {B : Set (Fin n → ℝ)}
    (hBm : MeasurableSet B) (hB0 : 0 < volume.real B) (hBfin : volume B ≠ ⊤) {a M δ : ℝ}
    (hδ : δ < 1) (hM : ∀ᵐ y ∂(volume.restrict B), M ≤ v y)
    (ha : volume.real ({y | a < v y} ∩ B) ≤ δ * volume.real B) : M ≤ a := by
  by_contra hlt
  push Not at hlt
  have h1 : volume B ≤ volume ({y | a < v y} ∩ B) := by
    refine measure_mono_ae ?_
    rw [ae_restrict_iff' hBm] at hM
    filter_upwards [hM] with y hy hyB
    exact ⟨show a < v y by linarith [hy hyB], hyB⟩
  have h2 : volume.real B ≤ volume.real ({y | a < v y} ∩ B) :=
    ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_right hBfin) h1
  have h4 := mul_lt_mul_of_pos_right hδ hB0
  linarith

private theorem WU2_small_absorb {K ν c δ α : ℝ} (hδ0 : 0 < δ) (hK : 0 < K)
    (h : δ ^ (1 - α) ≤ ν * c / (4 * K)) : K * δ ≤ ν / 4 * c * δ ^ α := by
  have h1 : δ = δ ^ (1 - α) * δ ^ α := by
    rw [← Real.rpow_add hδ0, sub_add_cancel, Real.rpow_one]
  calc K * δ = K * (δ ^ (1 - α) * δ ^ α) := by rw [← h1]
    _ = K * δ ^ (1 - α) * δ ^ α := by ring
    _ ≤ K * (ν * c / (4 * K)) * δ ^ α := by gcongr
    _ = ν / 4 * c * δ ^ α := by field_simp

/-- The cutoff and shell terms of the flux inequality, moved to the right-hand side. -/
private theorem WU2_flux_absorb {ν D J F₂ F₃ μ₀ K a δ R S : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (h : ν * D / 2 * J - K * D * F₂ - F₃ ≤ μ₀) (h₂ : F₂ ≤ a * δ * R) (h₃ : F₃ ≤ S) :
    ν * D / 2 * J ≤ μ₀ + K * a * D * δ * R + S := by
  have h' := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hD)
  have e : K * D * (a * δ * R) = K * a * D * δ * R := by ring
  linarith

/-- The level increment (Korte–Kuusi (3.4)–(3.18) at one scale `ρ`): for a supersolution `v ≥ M`
on `B(x, 4ρ)`, a solution on the annulus `ρ < |y - x| < 3ρ/2`, with the mass bound `μ₀` for tests
supported in `B̄(x, 4ρ/3)`, and levels `a < a'` with `|{v > a} ∩ B(x, 2ρ)| ≤ δ |B(x, 2ρ)|` and
`|{v ≥ a'} ∩ B(x, ρ)| ≥ δ |B(x, ρ)|`,
`a' - a ≤ C₁ (μ₀ / ρ^{n-p})^{1/(p-1)} + m/2` with `m = ess inf_{B(x, 2ρ)} (v - M)`. -/
theorem WU2_level_step {n : ℕ} (p ν Λ : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν)
    (hΛ : 0 < Λ) :
    ∃ C₁ δ : ℝ, 0 < C₁ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ρ : ℝ), 0 < ρ →
      Positive.StructureOn (euclidBall x (4 * ρ)) p ν Λ b →
      ∀ (A : TopologicalSpace.Opens (Fin n → ℝ)),
        (A : Set (Fin n → ℝ)) ⊆ (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) →
        (∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ))) →
      ∀ (v : (Fin n → ℝ) → ℝ) (Gv : (Fin n → ℝ) → (Fin n → ℝ)), Measurable v →
        Positive.IsSupersolution (euclidBall x (4 * ρ)) p b v Gv →
        Positive.IsSubsolution A p b v Gv →
      ∀ μ₀ : ℝ, 0 ≤ μ₀ →
        (∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)), (∀ y, 0 ≤ ψ y) →
          (∀ y, ψ y ≤ 1) → (∀ y, 4 * ρ / 3 < len (y - x) → ψ y = 0) →
          (∀ y, 4 * ρ / 3 < len (y - x) → Ψ y = 0) → LocallyIntegrable ψ volume →
          MemLp Ψ (ENNReal.ofReal p) volume → HasWeakGradient (euclidBall x (4 * ρ)) ψ Ψ →
          ∫ y in (euclidBall x (4 * ρ) : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤ μ₀) →
      ∀ a a' M m : ℝ,
        volume.real ({y | a < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
          δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) →
        δ * volume.real (euclidBall x ρ : Set (Fin n → ℝ)) ≤
          volume.real ({y | a' ≤ v y} ∩ (euclidBall x ρ : Set (Fin n → ℝ))) →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))), M ≤ v y) →
        essInf (fun y => ((v y - M : ℝ) : EReal))
          (volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) = (m : EReal) →
        a' - a ≤ C₁ * (μ₀ / ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) + m / 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  -- the structural constants
  set κ : ℝ := max Λ ν / ν with hκdef
  have hκ : 1 ≤ κ := by
    rw [hκdef, le_div_iff₀ hν, one_mul]
    exact le_max_right _ _
  have hκν : κ * ν = max Λ ν := by rw [hκdef]; field_simp
  obtain ⟨Mc, hMc, hcut⟩ := PLaplace.exists_cutoff n
  obtain ⟨CS, hCS, hSob⟩ := PLaplace.sobolev_mul hn2 hp1.le hpn
  obtain ⟨Ac, hAc, hCacc⟩ := Positive.upperLevel_energy_le n p κ ⟨hp, hpn⟩ hκ
  set q : ℝ := p / (p + 1) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by linarith)]; linarith
  obtain ⟨Cq, hCq, hsupb⟩ := WU2_essSup_le_rpow_mean n p κ q ⟨hp, hpn⟩ hκ ⟨hq0, hq1.le⟩
  have hZq : 0 < (1 : ℝ) ∧ (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    refine ⟨one_pos, ?_⟩
    rw [lt_div_iff₀ hnp]
    nlinarith
  obtain ⟨CZ, hCZ, hZ6⟩ := Positive.weakHarnack n p κ 1 ⟨hp, hpn⟩ hκ hZq
  set Vb : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hVbdef
  have hVb : 0 < Vb := WU2_unitBall_pos n
  set mm : ℕ := ⌈p⌉₊ with hmmdef
  have hpm : p ≤ mm := Nat.le_ceil p
  have hmm1 : 1 ≤ mm := by
    have : (1 : ℝ) ≤ mm := by linarith
    exact_mod_cast this
  set P : ℝ := (n : ℝ) * p / ((n : ℝ) - p) with hPdef
  set α : ℝ := p / P with hαdef
  have h1α : 1 - α = p / n := by
    rw [hαdef, hPdef]
    field_simp
    ring
  set KY : ℝ := (2 / ν) ^ (p - 1) * (Λ * mm) ^ p with hKYdef
  have hKY : 0 < KY := by positivity
  set c₀ : ℝ := (Vb ^ (1 / P) / (2 * CS)) ^ p with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set KS : ℝ := Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ with hKSdef
  have hKS : 0 < KS := by
    have : (1 : ℝ) ≤ Cq := hCq
    have : (1 : ℝ) ≤ CZ := hCZ
    positivity
  set a1 : ℝ := Ac * (36 * Mc) ^ p * (Vb * (3 / 2) ^ n) with ha1def
  set a2 : ℝ := (6 * Mc) ^ p * (Vb * 2 ^ n) with ha2def
  have ha1 : 0 < a1 := by positivity
  have ha2 : 0 < a2 := by positivity
  set K₃ : ℝ := Λ * mm * (a1 ^ ((p - 1) / p) * a2 ^ (1 / p) * KS ^ (p - 1)) with hK₃def
  have hK₃ : 0 < K₃ := by positivity
  set KY' : ℝ := KY * a2 with hKY'def
  have hKY' : 0 < KY' := by positivity
  set T₁ : ℝ := Vb ^ (1 / P) / (2 * CS * (6 * Mc) * (Vb * 2 ^ n) ^ (1 / p)) with hT₁def
  set T₂ : ℝ := ν * c₀ / (4 * KY') with hT₂def
  set T₃ : ℝ := 2 ^ (1 - p) * (ν * c₀) / (4 * K₃) with hT₃def
  obtain ⟨δ, hδ0, hδ1, hδT₁, hδT₂, hδT₃⟩ := WU2_exists_small (e := 1 / (n : ℝ))
    (f := 1 - α) (by positivity) (by rw [h1α]; positivity) (by positivity : 0 < T₁)
    (by positivity : 0 < T₂) (by positivity : 0 < T₃)
  set C₁ : ℝ := (4 / (ν * c₀) * δ ^ (-α)) ^ (1 / (p - 1)) with hC₁def
  have hC₁ : 0 < C₁ := by
    have := Real.rpow_pos_of_pos hδ0 (-α)
    positivity
  refine ⟨C₁, δ, hC₁, hδ0, hδ1, ?_⟩
  intro b x ρ hρ hb A hAB hAann v Gv hvm hsuper hsubA μ₀ hμ₀ hmass a a' M m ha ha' hM hm
  -- the balls
  set B4 := euclidBall x (4 * ρ) with hB4
  set B2 := euclidBall x (2 * ρ) with hB2
  set B1 := euclidBall x ρ with hB1
  have hmemB : ∀ (s : ℝ) (y : Fin n → ℝ), y ∈ (euclidBall x s : Set (Fin n → ℝ)) ↔
      len (y - x) < s := fun s y => Iff.rfl
  have hB24 : (B2 : Set (Fin n → ℝ)) ⊆ B4 := fun y hy => by
    rw [hmemB] at hy ⊢
    linarith
  have hbκ : Positive.StructureOn B4 p ν (κ * ν) b := by
    refine ⟨hb.1, hb.2.1, hb.2.2.mono fun y hy ξ => ⟨(hy ξ).1, (hy ξ).2.trans ?_⟩⟩
    rw [hκν]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
  have hbA : Positive.StructureOn A p ν (κ * ν) b := PLaplace.structureOn_mono hbκ hAB
  -- the weak Harnack inequality for `v - M` on `B(x, 2ρ)`
  have e4 : (2 : ℝ) * (2 * ρ) = 4 * ρ := by ring
  have hsuperM : Positive.IsSupersolution B4 p b (fun y => v y - M) Gv := by
    have := PLaplace.isSupersolution_add_const hsuper (-M)
    simpa [sub_eq_add_neg] using this
  obtain ⟨hZint, m', hm'0, hm'eq, hm'avg⟩ := hZ6 B4 b ν hν hbκ x (2 * ρ) (by positivity)
    (by rw [e4]) (fun y => v y - M) Gv (by rw [e4]; exact hsuperM)
    (by rw [e4]; filter_upwards [hM] with y hy; linarith)
  have hmm' : m = m' := by
    rw [hm'eq] at hm
    exact (EReal.coe_eq_coe_iff.1 hm).symm
  subst hmm'
  simp only [Real.rpow_one, div_one] at hm'avg hZint
  -- the trivial case
  by_cases hΔ : a' ≤ a
  · have : 0 ≤ C₁ * (μ₀ / ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) := by
      have := Real.rpow_pos_of_pos hρ ((n : ℝ) - p)
      positivity
    linarith
  push Not at hΔ
  set Δ := a' - a with hΔdef
  have hΔ0 : 0 < Δ := by rw [hΔdef]; linarith
  -- volumes of the balls
  have hvol : ∀ s, 0 < s → volume.real (euclidBall x s : Set (Fin n → ℝ)) = s ^ n * Vb :=
    fun s hs => PLaplace.volume_real_euclidBall x hs
  have hfin : ∀ s, 0 < s → volume (euclidBall x s : Set (Fin n → ℝ)) < ⊤ := fun s hs => by
    rw [PLaplace.volume_euclidBall x hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  -- `a ≥ M`
  have haM : M ≤ a :=
    WU2_le_level_of_volume B2.isOpen.measurableSet
      (by rw [hB2, hvol _ (by positivity)]; positivity) (hfin _ (by positivity)).ne hδ1
      (ae_restrict_of_ae_restrict_of_subset hB24 hM) ha
  have ha'M : M ≤ a' := by linarith
  let L : ℝ := 6 * Mc / ρ
  have hLdef : L = 6 * Mc / ρ := rfl
  have hL0 : 0 < L := by positivity
  let K : Set (Fin n → ℝ) := {y | len (y - x) ≤ 4 * ρ / 3}
  obtain ⟨φ, φ₂, hφs, hφt, hφ0, hφ1, hφone, hφL, hφ₂s, hφ₂c, hφ₂t, hφ₂0, hφ₂1,
      hφ₂one, hφ₂L, hK, hKB4, hKB2, hDφK, hDφin⟩ := WU2_level_cutoffs hMc hcut x hρ
  have hjet := hsuper.2.1
  -- the flux inequality
  obtain ⟨iF1, iF2, iF3, hflux0⟩ := WU2_level_flux hp1 hν hΛ hpm hb hK hKB4 hvm hjet
    (fun ψ Ψ h0 h1 hψK hΨK hl hm hW => hmass ψ Ψ h0 h1
      (fun y hy => hψK y (fun h => absurd (show len (y - x) ≤ 4 * ρ / 3 from h) (not_le.2 hy)))
      (fun y hy => hΨK y (fun h => absurd (show len (y - x) ≤ 4 * ρ / 3 from h) (not_le.2 hy)))
      hl hm hW) hφs hφt hφ0 hφ1 hφL hΔ
  set θ : (Fin n → ℝ) → ℝ := fun y => φ y ^ mm with hθdef
  set GV : (Fin n → ℝ) → (Fin n → ℝ) := fun y => (1 / (a' - a)) •
    ((if a < v y then Gv y else 0) - (if a' < v y then Gv y else 0)) with hGVdef
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ φ y (Pi.single i 1) with hDφdef
  set F1 : (Fin n → ℝ) → ℝ := fun y => θ y * len (GV y) ^ p with hF1def
  set F2 : (Fin n → ℝ) → ℝ := fun y => (if a < v y then (1 : ℝ) else 0) * len (Dφ y) ^ p
    with hF2def
  set F3 : (Fin n → ℝ) → ℝ := fun y => len (if a' < v y then Gv y else 0) ^ (p - 1) *
    len (Dφ y) with hF3def
  have hflux : ν * Δ ^ (p - 1) / 2 * (∫ y in (B4 : Set (Fin n → ℝ)), F1 y) -
      KY * Δ ^ (p - 1) * (∫ y in (B4 : Set (Fin n → ℝ)), F2 y) -
      Λ * mm * (∫ y in (B4 : Set (Fin n → ℝ)), F3 y) ≤ μ₀ := hflux0
  -- the sets `E` and `F`
  set E : Set (Fin n → ℝ) := {y | a' ≤ v y} ∩ (B1 : Set (Fin n → ℝ)) with hEdef
  set F : Set (Fin n → ℝ) := {y | a < v y} ∩ (B2 : Set (Fin n → ℝ)) with hFdef
  have hEm : MeasurableSet E :=
    (measurableSet_le measurable_const hvm).inter B1.isOpen.measurableSet
  have hFm : MeasurableSet F :=
    (measurableSet_lt measurable_const hvm).inter B2.isOpen.measurableSet
  have hEfin : volume E < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (hfin _ hρ)
  have hFfin : volume F < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (hfin _ (by positivity))
  -- the Sobolev lower bound for `J = ∫ θ |∇V|^p`
  set J := ∫ y in (B4 : Set (Fin n → ℝ)), F1 y with hJdef
  have hJlow : c₀ * δ ^ α * ρ ^ ((n : ℝ) - p) ≤ J :=
    WU2_level_sobolev_from_cutoffs hp1 hpn hCS hMc hVb hδ0 hρ hΔ hjet hSob
      hφ0 hφone hφ₂s hφ₂c hφ₂t hφ₂0 hφ₂1 hφ₂one hφ₂L hvol iF1 hEm hEfin hFm hFfin ha ha' hδT₁
  -- the cutoff term
  have hT2 : ∫ y in (B4 : Set (Fin n → ℝ)), F2 y ≤ a2 * δ * ρ ^ ((n : ℝ) - p) := by
    calc _ ≤ L ^ p * volume.real F :=
          WU2_cutoff_integral_bound hp0 hKB2 hB24 hφL hDφK hFm hFfin iF2
      _ ≤ L ^ p * (δ * volume.real (B2 : Set (Fin n → ℝ))) :=
          mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hL0.le _)
      _ = a2 * δ * ρ ^ ((n : ℝ) - p) := by
          rw [hB2, hvol _ (by positivity), hLdef, ha2def, Real.div_rpow (by positivity) hρ.le,
            Real.rpow_sub hρ, Real.rpow_natCast, mul_pow]
          field_simp
  have hT3'' : Λ * mm * ∫ y in (B4 : Set (Fin n → ℝ)), F3 y ≤
      K₃ * δ * ρ ^ ((n : ℝ) - p) * m ^ (p - 1) :=
    WU2_shell_integral_bound hp1 hν hΛ hMc hAc hCq hCZ hVb hδ0 hρ hΔ hm'0 ha'M
      hcut hCacc hq0 hq1 hqdef hsupb hAB hAann hbA hvm hsubA hjet hZint hm'avg ha
      hφs hφL hDφK hDφin hvol hfin
  -- the final algebra
  have hc2 : KY' * δ ≤ ν / 4 * c₀ * δ ^ α := WU2_small_absorb hδ0 hKY' hδT₂
  have hc3 : 4 * K₃ / (ν * c₀) * δ ^ (1 - α) ≤ 2 ^ (1 - p) := by
    calc 4 * K₃ / (ν * c₀) * δ ^ (1 - α) ≤ 4 * K₃ / (ν * c₀) * T₃ := by gcongr
      _ = 2 ^ (1 - p) := by rw [hT₃def]; field_simp
  have hflux' : ν * Δ ^ (p - 1) / 2 * J ≤ μ₀ + KY' * Δ ^ (p - 1) * δ * ρ ^ ((n : ℝ) - p) +
      K₃ * δ * ρ ^ ((n : ℝ) - p) * m ^ (p - 1) :=
    WU2_flux_absorb hKY.le (Real.rpow_nonneg hΔ0.le _) hflux hT2 hT3''
  have hfinal := WU2_level_algebra (p := p) hp.le hν hc₀ hδ0 (Real.rpow_pos_of_pos hρ _) hΔ0
    hμ₀ hK₃.le hm'0 hJlow hflux' hc2 hc3
  rw [← hC₁def] at hfinal
  exact hfinal

end PLaplace

end
