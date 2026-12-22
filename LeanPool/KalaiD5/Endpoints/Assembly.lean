/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.Residual

/-!
# Strict row contracts and the bound assembly

* `StrictRow n m`: no residual centred five-polytope with `s(P) ≤ 239`, `f₀ = n` and `f₄ = m`.
* `StrictContracts`: the fifteen strict rows, in both orientations.
* `CentralAt.facets_ge_of_residual`: a residual `P` has at least fourteen facets (rank duality).
* `bound_centred_of_strictContracts`, `kalai_d5_bound_of_strictContracts`: the bound assembly.

The contracts are the single proposition `StrictContracts`, and the assembly is the implication
`StrictContracts → 243 ≤ s(P)`. These are reduction theorems, not targets. `StrictContracts` is
proved as `strictContracts` (`KalaiD5/Endpoints/StrictContracts.lean`), and `kalai_d5_bound` in
`KalaiD5/Targets.lean` is the one-line application
`kalai_d5_bound_of_strictContracts strictContracts`. The equality-side contracts and the equality
assembly are not part of this file: they are in `KalaiD5/Endpoints/EqContracts.lean` and
`KalaiD5/Endpoints/EqAssembly.lean`, and `CentralAt.residual_of_eq` is proved.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A residual centred five-polytope has at least fourteen facets: by rank duality
(`natCard_rank_polar`) its facets correspond to the vertices of `P°`, and `P°` has at least
fourteen vertices (field R1 of `hR.dual`). -/
theorem CentralAt.facets_ge_of_residual [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hR : Residual P) :
    14 ≤ fv P 5 := by
  have h := natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)
  have hv := hR.dual.vertices
  simp only [fv] at hv ⊢
  rw [h] at hv
  exact hv

/-! ### Strict row contracts -/

/-- **Strict row contract** `(n, m)`: there is no full-dimensional polytope
`P` centred at `0` in a five-dimensional space that is residual, has `s(P) ≤ 239`, `n` vertices
(`fv P 1 = n`) and `m` facets (`fv P 5 = m`). -/
def StrictRow (n m : ℤ) : Prop :=
  ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {P : Set F},
    PolytopeSet P → FullDim P → CentralAt 0 P → finrank ℝ F = 5 → Residual P →
    faceCount P ≤ 239 → fv P 1 = n → fv P 5 = m → False

/-- **The strict contracts**: the fifteen strict rows `(14, m)` (every `m`),
`(16,16)`, `(16,18)`, `(16,20)`, `(16,22)`, `(16,24)`, `(18,18)`, `(18,20)`, `(18,22)`, `(20,20)`,
each in both orientations. Once this proposition is proved, `kalai_d5_bound` follows from
`kalai_d5_bound_of_strictContracts`. -/
def StrictContracts : Prop :=
  (∀ m : ℤ, StrictRow 14 m ∧ StrictRow m 14) ∧
  StrictRow 16 16 ∧
  StrictRow 16 18 ∧ StrictRow 18 16 ∧
  StrictRow 16 20 ∧ StrictRow 20 16 ∧
  StrictRow 16 22 ∧ StrictRow 22 16 ∧
  StrictRow 16 24 ∧ StrictRow 24 16 ∧
  StrictRow 18 18 ∧
  StrictRow 18 20 ∧ StrictRow 20 18 ∧
  StrictRow 18 22 ∧ StrictRow 22 18 ∧
  StrictRow 20 20

/-! ### The bound assembly -/

/-- **Bound assembly, centred form** (reduction theorem, not a target).
Given the strict contracts, every full-dimensional polytope `P` centred at `0` in a
five-dimensional space has `243 ≤ s(P)`. Otherwise `s(P) ≤ 239` (`s ≡ 3 mod 4`), so `P` is residual
with `N = f₀ + f₄ ≤ 40`; with `N ≥ 30`, both counts even and at least `14`, each remaining pair
`(f₀, f₄)` is excluded by one contract. -/
theorem bound_centred_of_strictContracts (hrows : StrictContracts) {E : Type} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 243 ≤ faceCount P := by
  obtain ⟨h14, h1616, h1618, h1816, h1620, h2016, h1622, h2216, h1624, h2416, h1818, h1820, h2018,
    h1822, h2218, h2020⟩ := hrows
  by_contra hlt
  have hd5 : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]
  have hmod := hc.faceCount_mod_four hP hd5
  have h239 : faceCount P ≤ 239 := by omega
  have hR := hc.residual_of_strict hP hfull h5 h239
  have hN := hc.natCard_vertices_add_facets_le_forty_of_faceCount_le hP hfull h5 h239
  have h30 : 30 ≤ fv P 1 + fv P 5 := by
    have := hc.thirty_le_natCard_vertices_add_facets hP hfull h5
    simp only [fv]
    exact_mod_cast this
  obtain ⟨a, ha⟩ := hc.even_natCard_rank (k := 1) le_rfl (by omega)
  obtain ⟨b, hb⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  have he1 : fv P 1 % 2 = 0 := by simp only [fv]; omega
  have he5 : fv P 5 % 2 = 0 := by simp only [fv]; omega
  have hn14 := hR.primal.vertices
  have hm14 := hc.facets_ge_of_residual hP hfull h5 hR
  obtain ⟨n, hn⟩ : ∃ n, fv P 1 = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, fv P 5 = m := ⟨_, rfl⟩
  rw [hn] at hn14 he1 hN h30
  rw [hm] at hm14 he5 hN h30
  have hn26 : n ≤ 26 := by omega
  have hm26 : m ≤ 26 := by omega
  interval_cases n <;> interval_cases m <;>
    first
    | omega
    | exact (h14 _).1 hP hfull hc h5 hR h239 hn hm
    | exact (h14 _).2 hP hfull hc h5 hR h239 hn hm
    | exact h1616 hP hfull hc h5 hR h239 hn hm
    | exact h1618 hP hfull hc h5 hR h239 hn hm
    | exact h1816 hP hfull hc h5 hR h239 hn hm
    | exact h1620 hP hfull hc h5 hR h239 hn hm
    | exact h2016 hP hfull hc h5 hR h239 hn hm
    | exact h1622 hP hfull hc h5 hR h239 hn hm
    | exact h2216 hP hfull hc h5 hR h239 hn hm
    | exact h1624 hP hfull hc h5 hR h239 hn hm
    | exact h2416 hP hfull hc h5 hR h239 hn hm
    | exact h1818 hP hfull hc h5 hR h239 hn hm
    | exact h1820 hP hfull hc h5 hR h239 hn hm
    | exact h2018 hP hfull hc h5 hR h239 hn hm
    | exact h1822 hP hfull hc h5 hR h239 hn hm
    | exact h2218 hP hfull hc h5 hR h239 hn hm
    | exact h2020 hP hfull hc h5 hR h239 hn hm

/-- **Bound assembly** (reduction theorem, not a target). Given the strict
contracts, the statement of `kalai_d5_bound` holds: every centrally symmetric, full-dimensional
polytope `P ⊆ ℝ⁵` with centre `c` has at least `243` nonempty faces. The centre is translated to
`0` (`faceCount_image_affineEquiv`) and `bound_centred_of_strictContracts` applies. -/
theorem kalai_d5_bound_of_strictContracts (hrows : StrictContracts) (P : Set E5) (c : E5)
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt c P) : 243 ≤ faceCount P := by
  have hc0 : CentralAt 0 ((fun x => x - c) '' P) := centralAt_zero_image_sub_iff.2 hc
  have himg : (fun x => x - c) '' P = AffineEquiv.constVAdd ℝ E5 (-c) '' P := by
    ext y; simp [sub_eq_neg_add]
  rw [himg] at hc0
  have hP' : PolytopeSet (AffineEquiv.constVAdd ℝ E5 (-c) '' P) :=
    hP.image (AffineEquiv.constVAdd ℝ E5 (-c)).toAffineMap
  have h := bound_centred_of_strictContracts hrows hP'
    (hfull.image (AffineEquiv.constVAdd ℝ E5 (-c))) hc0 (by simp)
  rwa [faceCount_image_affineEquiv] at h

end KalaiD5
