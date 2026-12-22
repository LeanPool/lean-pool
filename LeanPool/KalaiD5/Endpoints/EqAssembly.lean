/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Hanner.Standard

/-!
# Equality row contracts and the equality assembly

* `ResidualOfEq`: the statement of `CentralAt.residual_of_eq` as a proposition.
* `EqRow n m`: no residual centred five-polytope with `s(P) = 243`, `f₀ = n` and `f₄ = m`.
* `EqContracts`: the nineteen rows `n ≤ m` with `30 ≤ n + m ≤ 42`, in both orientations.
* `equality_centred_of_eqContracts`, `kalai_d5_equality_of_eqContracts`,
  `kalai_d5_equality_std_of_eqContracts`: the equality assembly in reduction form.

`CentralAt.residual_of_eq` enters here only as the hypothesis
`ResidualOfEq` of the reduction theorems, so this file does not import the row files. These are
reduction theorems, not targets: the final equality assembly discharges `ResidualOfEq` by
`residualOfEq` (from `CentralAt.residual_of_eq`) and `EqContracts` by `eqContracts` (from the row
theorems), both in `KalaiD5/Endpoints/EqContracts.lean`, and `kalai_d5_equality` in
`KalaiD5/Targets.lean` is `kalai_d5_equality_of_eqContracts residualOfEq eqContracts`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **The residual reduction on the equality branch, as a proposition**: the statement
of `CentralAt.residual_of_eq` as a `Prop`. A full-dimensional polytope `P` centred at `0` in a
five-dimensional space with `s(P) = 243` that is not Hanner is residual.

It is a hypothesis of the reduction theorems of this file only; the final equality assembly
discharges it by `residualOfEq` (`KalaiD5/Endpoints/EqContracts.lean`), from the proved
`CentralAt.residual_of_eq`. -/
def ResidualOfEq : Prop :=
  ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {P : Set F},
    PolytopeSet P → FullDim P → CentralAt 0 P → finrank ℝ F = 5 →
    faceCount P = 243 → ¬ Hanner P → Residual P

/-- **Equality row contract** `(n, m)` there is no full-dimensional
polytope `P` centred at `0` in a five-dimensional space that is residual, has `s(P) = 243`, `n`
vertices (`fv P 1 = n`) and `m` facets (`fv P 5 = m`). The binders are exactly those of
`StrictRow`, with `faceCount P = 243` in place of `faceCount P ≤ 239`. -/
def EqRow (n m : ℤ) : Prop :=
  ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {P : Set F},
    PolytopeSet P → FullDim P → CentralAt 0 P → finrank ℝ F = 5 → Residual P →
    faceCount P = 243 → fv P 1 = n → fv P 5 = m → False

/-- **The equality contracts**: the nineteen rows `n ≤ m` with `30 ≤ n + m ≤ 42`,
in both orientations: `(14, m)` (every `m`), `(16,16)`, `(16,18)`, `(16,20)`, `(16,22)`, `(16,24)`,
`(16,26)`, `(18,18)`, `(18,20)`, `(18,22)`, `(18,24)`, `(20,20)` and `(20,22)`. -/
def EqContracts : Prop :=
  (∀ m : ℤ, EqRow 14 m ∧ EqRow m 14) ∧
  EqRow 16 16 ∧
  EqRow 16 18 ∧ EqRow 18 16 ∧
  EqRow 16 20 ∧ EqRow 20 16 ∧
  EqRow 16 22 ∧ EqRow 22 16 ∧
  EqRow 16 24 ∧ EqRow 24 16 ∧
  EqRow 16 26 ∧ EqRow 26 16 ∧
  EqRow 18 18 ∧
  EqRow 18 20 ∧ EqRow 20 18 ∧
  EqRow 18 22 ∧ EqRow 22 18 ∧
  EqRow 18 24 ∧ EqRow 24 18 ∧
  EqRow 20 20 ∧
  EqRow 20 22 ∧ EqRow 22 20

/-! ### The equality assembly -/

/-- **Equality assembly, centred form** (reduction theorem, not a target).
Given `ResidualOfEq` and the equality contracts, a full-dimensional polytope `P` centred at `0` in
a five-dimensional space has `s(P) = 243` iff it is Hanner. (←) is `Hanner.faceCount_eq`. (→): if
`P` is not Hanner it is residual, so `f₀, f₄ ≥ 14` are even with `30 ≤ f₀ + f₄ ≤ 42`, and each
remaining pair `(f₀, f₄)` is excluded by one contract. -/
theorem equality_centred_of_eqContracts (hres : ResidualOfEq) (hrows : EqContracts) {E : Type}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    faceCount P = 243 ↔ Hanner P := by
  refine ⟨fun h243 ↦ ?_, fun hH ↦ by rw [hH.faceCount_eq, h5]; norm_num⟩
  by_contra hH
  have hR := hres hP hfull hc h5 h243 hH
  obtain ⟨h14, h1616, h1618, h1816, h1620, h2016, h1622, h2216, h1624, h2416, h1626, h2616,
    h1818, h1820, h2018, h1822, h2218, h1824, h2418, h2020, h2022, h2220⟩ := hrows
  have h42 : fv P 1 + fv P 5 ≤ 42 := by
    have := hP.le_forty_two_of_faceCount_le h5 (c := 0) (by simpa using hc.core_zero hP hfull)
      h243.le
    simp only [fv]
    exact_mod_cast this
  have h30 : 30 ≤ fv P 1 + fv P 5 := by
    have := hc.thirty_le_natCard_vertices_add_facets hP hfull h5
    simp only [fv]
    exact_mod_cast this
  have hd5 : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]
  obtain ⟨a, ha⟩ := hc.even_natCard_rank (k := 1) le_rfl (by omega)
  obtain ⟨b, hb⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  have he1 : fv P 1 % 2 = 0 := by simp only [fv]; omega
  have he5 : fv P 5 % 2 = 0 := by simp only [fv]; omega
  have hn14 := hR.primal.vertices
  have hm14 := hc.facets_ge_of_residual hP hfull h5 hR
  obtain ⟨n, hn⟩ : ∃ n, fv P 1 = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, fv P 5 = m := ⟨_, rfl⟩
  rw [hn] at hn14 he1 h42 h30
  rw [hm] at hm14 he5 h42 h30
  have hn28 : n ≤ 28 := by omega
  have hm28 : m ≤ 28 := by omega
  interval_cases n <;> interval_cases m <;>
    first
    | omega
    | exact (h14 _).1 hP hfull hc h5 hR h243 hn hm
    | exact (h14 _).2 hP hfull hc h5 hR h243 hn hm
    | exact h1616 hP hfull hc h5 hR h243 hn hm
    | exact h1618 hP hfull hc h5 hR h243 hn hm
    | exact h1816 hP hfull hc h5 hR h243 hn hm
    | exact h1620 hP hfull hc h5 hR h243 hn hm
    | exact h2016 hP hfull hc h5 hR h243 hn hm
    | exact h1622 hP hfull hc h5 hR h243 hn hm
    | exact h2216 hP hfull hc h5 hR h243 hn hm
    | exact h1624 hP hfull hc h5 hR h243 hn hm
    | exact h2416 hP hfull hc h5 hR h243 hn hm
    | exact h1626 hP hfull hc h5 hR h243 hn hm
    | exact h2616 hP hfull hc h5 hR h243 hn hm
    | exact h1818 hP hfull hc h5 hR h243 hn hm
    | exact h1820 hP hfull hc h5 hR h243 hn hm
    | exact h2018 hP hfull hc h5 hR h243 hn hm
    | exact h1822 hP hfull hc h5 hR h243 hn hm
    | exact h2218 hP hfull hc h5 hR h243 hn hm
    | exact h1824 hP hfull hc h5 hR h243 hn hm
    | exact h2418 hP hfull hc h5 hR h243 hn hm
    | exact h2020 hP hfull hc h5 hR h243 hn hm
    | exact h2022 hP hfull hc h5 hR h243 hn hm
    | exact h2220 hP hfull hc h5 hR h243 hn hm

/-- **Equality assembly** (reduction theorem, not a target). Given
`ResidualOfEq` and the equality contracts, the statement of `kalai_d5_equality` holds verbatim: a
centrally symmetric, full-dimensional polytope `P ⊆ E5` with centre `c` has `s(P) = 243` iff
`P - c` is Hanner. The proof translates the centre to `0` (`faceCount_image_affineEquiv`), as in
`kalai_d5_bound_of_strictContracts`. -/
theorem kalai_d5_equality_of_eqContracts (hres : ResidualOfEq) (hrows : EqContracts)
    (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt c P) :
    faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P) := by
  have hc0 : CentralAt 0 ((fun x => x - c) '' P) := centralAt_zero_image_sub_iff.2 hc
  have himg : (fun x => x - c) '' P = AffineEquiv.constVAdd ℝ E5 (-c) '' P := by
    ext y; simp [sub_eq_neg_add]
  rw [himg] at hc0 ⊢
  have hP' : PolytopeSet (AffineEquiv.constVAdd ℝ E5 (-c) '' P) :=
    hP.image (AffineEquiv.constVAdd ℝ E5 (-c)).toAffineMap
  have h := equality_centred_of_eqContracts hres hrows hP'
    (hfull.image (AffineEquiv.constVAdd ℝ E5 (-c))) hc0 (by simp)
  rwa [faceCount_image_affineEquiv] at h

/-- **Equality assembly, standard form** (reduction theorem, not a target). Given `ResidualOfEq` and
the equality contracts, the statement of
`kalai_d5_equality_std` holds verbatim: `s(P) = 243` iff `P - c` is the image of a standard Hanner
polytope under an invertible linear map. It is `kalai_d5_equality_of_eqContracts` composed with
`hanner_iff_exists_stdHanner_five`, as `kalai_d5_equality_std` is derived in `Targets.lean`. -/
theorem kalai_d5_equality_std_of_eqContracts (hres : ResidualOfEq) (hrows : EqContracts)
    (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt c P) :
    faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H :=
  (kalai_d5_equality_of_eqContracts hres hrows P c hP hfull hc).trans
    hanner_iff_exists_stdHanner_five

end KalaiD5
