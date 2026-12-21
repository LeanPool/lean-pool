/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.DZLaws

/-!
# The two stationary-horizon constructions agree

`DZ.horizon` (dynamic-programming form `f[n+1 → x] = f₀(x) + sup_{y ≤ x}(f[n → y] - f₀(y))`,
Mathlib's `0`-convention for unbounded suprema) and `StationaryHorizon.dzHorizon` (DZ's literal
supremum over antitone paths, arXiv:2412.13032 §2.3 (16), junk `0` when discontinuous) agree
whenever every DZ weight set is bounded above: then the splitting `π₂ = y ≤ x` identifies the
two suprema level by level (`glueH_isLUB_lppValue`). For independent Brownian inputs with
strictly increasing slopes this holds almost surely (`isLUB_dzWeights`), so the two laws
coincide, and SH6(a)/(b) transfer to `DZ.horizonLaw`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace KPZIdentification.DZ

open StationaryHorizon
open KPZDirectedLandscape.Brownian (brownianLaw)

private theorem glueH_antitone_cons_iff {k : ℕ} (x : ℝ) (π : Fin (k + 1) → ℝ) :
    Antitone (Fin.cons x π : Fin (k + 2) → ℝ) ↔ Antitone π ∧ π 0 ≤ x := by
  rw [Fin.antitone_iff_succ_le, Fin.antitone_iff_succ_le]
  constructor
  · intro h
    refine ⟨fun i => ?_, by simpa using h 0⟩
    simpa [← Fin.succ_castSucc] using h i.succ
  · rintro ⟨h, h0⟩ i
    refine Fin.cases (by simpa using h0) (fun j => ?_) i
    simpa [← Fin.succ_castSucc] using h j

/-- The weight set of a single path is the singleton of its value. -/
theorem glueH_dzWeights_zero (f : Fin 1 → C(ℝ, ℝ)) (x : ℝ) : dzWeights f x = {f 0 x} := by
  ext w
  simp only [dzWeights, dzWeight, mem_image, mem_ofPred_eq, mem_singleton_iff,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero]
  constructor
  · rintro ⟨π, ⟨-, hπ⟩, rfl⟩; rw [hπ]
  · rintro rfl
    exact ⟨fun _ => x, ⟨fun _ _ _ => le_rfl, rfl⟩, rfl⟩

/-- Splitting off the second point `π₁ = y ≤ x` of a DZ path. -/
theorem glueH_mem_dzWeights_cons {k : ℕ} (f₀ : C(ℝ, ℝ)) (g : Fin (k + 1) → C(ℝ, ℝ))
    (x w : ℝ) :
    w ∈ dzWeights (Fin.cons f₀ g) x ↔ ∃ y ≤ x, ∃ v ∈ dzWeights g y, w = f₀ x - f₀ y + v := by
  constructor
  · rintro ⟨π, ⟨hπa, hπ0⟩, rfl⟩
    have hcons := (glueH_antitone_cons_iff x (Fin.tail π)).1
      (by rw [← hπ0, Fin.cons_self_tail]; exact hπa)
    refine ⟨Fin.tail π 0, hcons.2, dzWeight g (Fin.tail π), ⟨Fin.tail π, ⟨hcons.1, rfl⟩, rfl⟩, ?_⟩
    rw [← dzWeight_cons, ← hπ0, Fin.cons_self_tail]
  · rintro ⟨y, hyx, v, ⟨π', ⟨hπ'a, hπ'0⟩, rfl⟩, rfl⟩
    refine ⟨Fin.cons x π', ⟨(glueH_antitone_cons_iff x π').2 ⟨hπ'a, hπ'0 ▸ hyx⟩, rfl⟩, ?_⟩
    rw [dzWeight_cons, hπ'0]

/-- **Sup splitting.** If every DZ weight set of the first `n + 1` paths is bounded above, then
the dynamic-programming value `lppValue n f x` is their least upper bound. -/
theorem glueH_isLUB_lppValue : ∀ (n : ℕ) (f : ℕ → C(ℝ, ℝ)),
    (∀ x, BddAbove (dzWeights (fun j : Fin (n + 1) => f j) x)) →
    ∀ x, IsLUB (dzWeights (fun j : Fin (n + 1) => f j) x) (lppValue n f x)
  | 0, f, _, x => by
    rw [glueH_dzWeights_zero]
    exact isLUB_singleton
  | n + 1, f, hb, x => by
    set g : Fin (n + 1) → C(ℝ, ℝ) := fun j => f ((j : ℕ) + 1) with hg
    have hcons : (fun j : Fin (n + 1 + 1) => f j) = Fin.cons (f 0) g := by
      funext j
      refine Fin.cases rfl (fun j => ?_) j
      simp [g]
    have hgb : ∀ y, BddAbove (dzWeights g y) := by
      intro y
      obtain ⟨M, hM⟩ := hb y
      rw [hcons] at hM
      refine ⟨M, fun v hv => ?_⟩
      have := hM ((glueH_mem_dzWeights_cons _ _ _ _).2 ⟨y, le_rfl, v, hv, rfl⟩)
      linarith
    have ih := glueH_isLUB_lppValue n (fun j => f (j + 1)) hgb
    obtain ⟨M, hM⟩ := hb x
    rw [hcons] at hM ⊢
    have hbdd : BddAbove (range fun y : Iic x =>
        lppValue n (fun j => f (j + 1)) y - f 0 y) := by
      refine ⟨M - f 0 x, ?_⟩
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have : lppValue n (fun j => f (j + 1)) y ≤ M - f 0 x + f 0 y := (ih y).2 fun v hv => by
        have := hM ((glueH_mem_dzWeights_cons _ _ _ _).2 ⟨y, hy, v, hv, rfl⟩)
        linarith
      dsimp only
      linarith
    rw [lppValue_succ_apply]
    constructor
    · intro w hw
      obtain ⟨y, hy, v, hv, rfl⟩ := (glueH_mem_dzWeights_cons _ _ _ _).1 hw
      have h1 := (ih y).1 hv
      have h2 := le_ciSup hbdd ⟨y, hy⟩
      dsimp only at h1 h2
      linarith
    · intro b hb'
      have : (⨆ y : Iic x, (lppValue n (fun j => f (j + 1)) y - f 0 y)) ≤ b - f 0 x := by
        have : Nonempty (Iic x) := ⟨⟨x, le_rfl⟩⟩
        refine ciSup_le fun ⟨y, hy⟩ => ?_
        have : lppValue n (fun j => f (j + 1)) y ≤ b - f 0 x + f 0 y := (ih y).2 fun v hv => by
          have := hb' ((glueH_mem_dzWeights_cons _ _ _ _).2 ⟨y, hy, v, hv, rfl⟩)
          linarith
        dsimp only
        linarith
      linarith

/-- DZ's supremum equals the dynamic-programming value when the weight sets are bounded. -/
theorem glueH_dzLPP_eq_lppValue (n : ℕ) (f : ℕ → C(ℝ, ℝ))
    (hb : ∀ x, BddAbove (dzWeights (fun j : Fin (n + 1) => f j) x)) (x : ℝ) :
    dzLPP (fun j : Fin (n + 1) => f j) x = lppValue n f x :=
  (glueH_isLUB_lppValue n f hb x).csSup_eq ⟨_, fun _ => x, ⟨fun _ _ _ => le_rfl, rfl⟩, rfl⟩

/-- Deterministic agreement of the two horizon maps when the reflected inputs have strictly
increasing slopes. -/
theorem glueH_horizon_eq_dzHorizon {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (a : Fin k → ℝ)
    (ha : StrictMono a) (hB : ∀ j, HasSlope (reflectPath (B j)) (a j)) :
    horizon B = dzHorizon B := by
  funext i
  have hpre : (fun j : Fin (i + 1) => natExtend B j) = fun j => B (Fin.castLE i.2 j) := by
    funext j
    simp only [natExtend, lt_of_lt_of_le j.2 i.2, ↓reduceDIte]
    rfl
  have hb : ∀ x, BddAbove (dzWeights (fun j : Fin (i + 1) => natExtend B j) x) := by
    rw [hpre]
    obtain ⟨C, hC⟩ := isLUB_dzWeights (fun j : Fin (i + 1) => B (Fin.castLE i.2 j))
      (fun j => a (Fin.castLE i.2 j)) (ha.comp (Fin.strictMono_castLE i.2)) fun j => hB _
    exact fun x => (hC x).bddAbove
  have hfun : dzHorizonFun B i = horizon B i := by
    funext x
    rw [horizon_apply]
    unfold dzHorizonFun
    rw [← hpre, glueH_dzLPP_eq_lppValue _ _ hb, glueH_dzLPP_eq_lppValue _ _ hb]
  have hc : Continuous (dzHorizonFun B i) := by rw [hfun]; exact (horizon B i).continuous
  rw [dzHorizon, dite_eq_left hc]
  ext x
  exact (congrFun hfun x).symm

/-- Almost surely, `DZ.horizon` and DZ's literal tuple `dzHorizon` agree. -/
theorem ae_horizon_eq_dzHorizon {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∀ᵐ B ∂(brownianFamilyLaw a), horizon B = StationaryHorizon.dzHorizon B := by
  have hv : (0 : ℝ≥0) < 2 := by norm_num
  have hmp : MeasurePreserving (fun (B : Fin k → C(ℝ, ℝ)) j => reflectPath (B j))
      (Measure.pi fun i => bmLaw 2 (a i)) (Measure.pi fun i => bmLaw 2 (a i)) :=
    ⟨measurable_reflect_pi, map_reflect_pi hv a⟩
  change ∀ᵐ B ∂(Measure.pi fun i => bmLaw 2 (a i)), _
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pi_hasSlope hv a)] with B hB
  exact glueH_horizon_eq_dzHorizon B a ha hB

/-- The two stationary-horizon laws coincide. -/
theorem horizonLaw_eq_dzHorizonLaw {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    horizonLaw a = (StationaryHorizon.dzInputLaw a).map StationaryHorizon.dzHorizon :=
  Measure.map_congr (ae_horizon_eq_dzHorizon ha)

/-- **SH6(a) for `DZ.horizonLaw`**: each coordinate is a Brownian motion with diffusion
coefficient `2` and slope `a i`. -/
theorem horizonLaw_map_eval {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (i : Fin k) :
    (horizonLaw a).map (fun R => R i) = (brownianLaw 2 (a i) : Measure C(ℝ, ℝ)) := by
  rw [horizonLaw, Measure.map_map (measurable_pi_apply i) (measurable_horizon k)]
  refine (Measure.map_congr ?_).trans (dzHorizon_marginal a ha i)
  filter_upwards [ae_horizon_eq_dzHorizon ha] with B hB
  simp only [Function.comp_apply, hB]

/-- **SH6(b) for `DZ.horizonLaw`**: strictly increasing subtuples have the horizon law with the
corresponding slopes. -/
theorem horizonLaw_map_comp {k m : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {φ : Fin m → Fin k}
    (hφ : StrictMono φ) :
    (horizonLaw a).map (fun R j => R (φ j)) = horizonLaw (a ∘ φ) := by
  have hsel : Measurable (fun (R : Fin k → C(ℝ, ℝ)) j => R (φ j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [horizonLaw, Measure.map_map hsel (measurable_horizon k),
    horizonLaw_eq_dzHorizonLaw (ha.comp hφ), ← dzHorizon_projection a ha φ hφ]
  exact Measure.map_congr ((ae_horizon_eq_dzHorizon ha).mono fun B hB => by
    simp only [Function.comp_apply, hB])

end KPZIdentification.DZ

end
