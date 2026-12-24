/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs

import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn

/-!
# Dauvergne–Zhang §3.2: the interpolation and the statements of Propositions 3.8, 3.9 and
Lemma 3.10

For a pre-landscape `M` (a field law `μ` with `IsDLLaw μ`), the directed landscape `L`
(`dovFieldLaw P`) and the stationary horizon `R` (`horizonLaw a`), DZ (23) interpolates
`M_u = R ◇ L_{0,u} ◇ M_{u,1}` between `M_0 = R ◇ M_{0,1}` and `M_1 = R ◇ L_{0,1}`.

* `ExchangeCoupling μ P`: the conclusion of DZ Proposition 3.9;
* `InterpTail μ P`: the conclusion of DZ Lemma 3.10 (tails of `M_s - M_t` under any coupling);
* `StationaryAgree μ P`: the conclusion (22) of DZ Proposition 3.8.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- DZ (23): `M_u = R ◇ L_{0,u} ◇ M_{u,1}(y)` for `0 < u < 1`, with DZ's conventions
`M_0 = R ◇ M_{0,1}(y)` (`u ≤ 0`) and `M_1 = R ◇ L_{0,1}(y)` (`u ≥ 1`). -/
@[expose] noncomputable def interpValue (R : C(ℝ, ℝ)) (L M : Field) (u y : ℝ) : ℝ :=
  if hu0 : 0 < u then
    if hu1 : u < 1 then ⨆ p : ℝ × ℝ, R p.1 + fieldAt L 0 u hu0 p.1 p.2 + fieldAt M u 1 hu1 p.2 y
    else leftComp R (fieldSlab 0 1 zero_lt_one L) y
  else leftComp R (fieldSlab 0 1 zero_lt_one M) y

/-- DZ (23), all coordinates: `M_u = (R_i ◇ L_{0,u} ◇ M_{u,1}(y_i))_i`. -/
@[expose] noncomputable def interpVec {k : ℕ} (y : Fin k → ℝ) (u : ℝ)
    (ω : (Fin k → C(ℝ, ℝ)) × Field × Field) : Fin k → ℝ :=
  fun i => interpValue (ω.1 i) ω.2.1 ω.2.2 u (y i)

theorem measurable_interpVec {k : ℕ} (y : Fin k → ℝ) (u : ℝ) :
    Measurable (interpVec (k := k) y u) := by
  refine Measurable.of_eval fun i => ?_
  have hR : Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => ω.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  unfold interpVec interpValue
  by_cases hu0 : 0 < u
  · by_cases hu1 : u < 1
    · simp only [hu0, hu1, ↓reduceDIte]
      have hrat : ∀ ω : (Fin k → C(ℝ, ℝ)) × Field × Field,
          (⨆ p : ℝ × ℝ, ω.1 i p.1 + fieldAt ω.2.1 0 u hu0 p.1 p.2 + fieldAt ω.2.2 u 1 hu1 p.2 (y i))
            =
            ⨆ q : ℚ × ℚ, ω.1 i q.1 + fieldAt ω.2.1 0 u hu0 q.1 q.2 +
              fieldAt ω.2.2 u 1 hu1 q.2 (y i) := by
        intro ω
        refine (iSup_comp_eq_of_denseRange (φ := fun p : ℝ × ℝ => ω.1 i p.1 +
          fieldAt ω.2.1 0 u hu0 p.1 p.2 + fieldAt ω.2.2 u 1 hu1 p.2 (y i)) ?_
          (Rat.denseRange_cast.prodMap Rat.denseRange_cast)).symm
        exact (((ω.1 i).continuous.comp continuous_fst).add (fieldSlab 0 u hu0
          ω.2.1).continuous).add
          ((fieldColumn u 1 hu1 (y i) ω.2.2).continuous.comp continuous_snd)
      simp only [hrat]
      refine Measurable.iSup fun q => ?_
      exact (((continuous_eval_const (q.1 : ℝ)).measurable.comp hR).add
        ((continuous_eval_const _).measurable.comp (measurable_fst.comp measurable_snd))).add
        ((continuous_eval_const _).measurable.comp (measurable_snd.comp measurable_snd))
    · simp only [hu0, hu1, ↓reduceDIte]
      exact (measurable_leftComp (y i)).comp
        (hR.prodMk ((measurable_fieldSlab 0 1 zero_lt_one).comp (measurable_fst.comp
          measurable_snd)))
  · simp only [hu0, ↓reduceDIte]
    exact (measurable_leftComp (y i)).comp
      (hR.prodMk ((measurable_fieldSlab 0 1 zero_lt_one).comp (measurable_snd.comp measurable_snd)))

/-- **DZ Proposition 3.9's conclusion** for `μ` against `dovFieldLaw P`: for slopes `a`,
endpoints `y` and `θ ∈ (0, 1/4)` there are `δ > 0` and `C` such that for `θ ≤ s < t ≤ 1 - θ`
some coupling `γ` of `R ~ horizonLaw a`, `L ~ dovFieldLaw P`, `M ~ μ` gives `(R, M_s)` and
`(R, M_t)` their laws under independence (23), and `P[M_s ≠ M_t] ≤ C (t - s)^{2/3 + δ}`. -/
@[expose] def ExchangeCoupling (μ : FieldLaw)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ (y : Fin k → ℝ) (θ : ℝ), 0 < θ → θ < 1 / 4 →
    ∃ δ > 0, ∃ C : ℝ, ∀ s t : ℝ, θ ≤ s → s < t → t ≤ 1 - θ →
      ∃ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = horizonLaw a ∧
        γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) ∧
        γ.map (fun ω => ω.2.2) = (μ : Measure Field) ∧
        γ.map (fun ω => (ω.1, interpVec y s ω)) =
          (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y s ω)) ∧
        γ.map (fun ω => (ω.1, interpVec y t ω)) =
          (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y t ω)) ∧
        γ.real {ω | interpVec y s ω ≠ interpVec y t ω} ≤ C * (t - s) ^ ((2 : ℝ) / 3 + δ)

/-- **DZ Proposition 3.8's conclusion (22)** for `μ` against `dovFieldLaw P`: with `R`
independent of the field, `(R, (R_i ◇ K_{0,1}(y_i))_i)` has the same law for `K ~ μ` and
`K ~ dovFieldLaw P`. -/
@[expose] def StationaryAgree (μ : FieldLaw)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ y : Fin k → ℝ,
    ((horizonLaw a).prod (μ : Measure Field)).map
        (fun p => (p.1, fun i => leftComp (p.1 i) (fieldSlab 0 1 zero_lt_one p.2) (y i))) =
      ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map
        (fun p => (p.1, fun i => leftComp (p.1 i) (fieldSlab 0 1 zero_lt_one p.2) (y i)))

/-- **DZ Lemma 3.10's conclusion** for `μ` against `dovFieldLaw P`: for slopes `a` and endpoints
`y` there are constants `C` and `c > 0` such that under any coupling `γ` of
`R ~ horizonLaw a`, `L ~ dovFieldLaw P`, `M ~ μ`, for `0 ≤ s < t ≤ 1`, each `i` and `M > 0`,
`P[|M_s^i - M_t^i| > M (1 - log(t - s))² (t - s)^{1/3}] ≤ C exp(-c M)`. -/
@[expose] def InterpTail (μ : FieldLaw) (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ y : Fin k → ℝ, ∃ C c : ℝ, 0 < c ∧
    ∀ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ →
      γ.map Prod.fst = horizonLaw a → γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) →
      γ.map (fun ω => ω.2.2) = (μ : Measure Field) →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ (i : Fin k) (M : ℝ), 0 < M →
        γ.real {ω | M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) <
          |interpVec y s ω i - interpVec y t ω i|} ≤ C * Real.exp (-(c * M))

end KPZIdentification.DZ

end
