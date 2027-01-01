/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# The polar half of the face-count ledger

Face numbers are written `f[X, k] = Nat.card {K : Face X // K.rank = k}`, so `f[P, 1]` counts
vertices, `f[P, 2]` edges and `f[P, 5]` facets of a five-polytope; all differences are taken in `ℤ`.
For a core point `c` of `P`, `Q = polar ((fun y ↦ y - c) '' P)` and `f[Q, k] = f[P, 6 - k]`
(`natCard_rank_polar_sub`). There are no new definitions: `n, m, N, x, y, E, q` are written
inline.

* `five_mul_natCard_rank_five_le`, `five_mul_natCard_rank_five_eq_iff`: `y ≥ 0`, and `y = 0` iff `Q`
  is simple, from the vertex-degree bound for the polytope `Q`.
* `CentralAt.even_natCard_rank_polar`: the polar of a centred centrally symmetric polytope has
  evenly many faces of each rank.
* `faceCount_eq_ledger`, `excess_eq_ledger`: `s(P) = 3 + 5N + E` and the two formulas for `E`.
* `CentralAt.excess_modEq_four`, `CentralAt.excess_eq_deficit`: `x ≡ n`, `y ≡ m`, `E ≡ N` mod 4,
  and `E = 240 - 5N - 4q` with `q = (243 - s(P)) / 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

omit [FiniteDimensional ℝ E] in
/-- The translate `P - c` is a polytope with core point `0` when `c` is a core point of `P`; its
polar `Q` is a polytope whose affine span is the whole dual. -/
private theorem polytopeSet_polar_sub (hP : PolytopeSet P) {c : E}
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    PolytopeSet (polar ((fun y ↦ y - c) '' P)) ∧
      finrank ℝ (vectorSpan ℝ (polar ((fun y ↦ y - c) '' P))) = finrank ℝ E := by
  have himg : (fun y ↦ y - c) '' P = AffineEquiv.constVAdd ℝ E (-c) '' P := by
    ext y
    simp [sub_eq_neg_add]
  have hT : PolytopeSet ((fun y ↦ y - c) '' P) :=
    himg ▸ hP.image (AffineEquiv.constVAdd ℝ E (-c)).toAffineMap
  refine ⟨hT.polytopeSet_polar (core_image_sub hcore), ?_⟩
  rw [vectorSpan_eq_top_of_core hT.core_polar, finrank_top, Subspace.dual_finrank_eq]

omit [FiniteDimensional ℝ E] in
/-- A polytope with a core point spans `E`, so its direction has dimension `finrank E`. -/
private theorem finrank_vectorSpan_of_core {c : E}
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by
  have hc : c ∈ P := by simpa using (hcore 0).choose_spec.2
  have : vectorSpan ℝ P = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨t, ht, htx⟩ := hcore x
    have h := vsub_mem_vectorSpan ℝ htx hc
    rw [vsub_eq_sub, add_sub_cancel_left] at h
    have := Submodule.smul_mem _ t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [this, finrank_top]

/-- The face-number identities between `P` and `Q = (P - c)°` for a five-polytope. -/
private theorem natCard_rank_polar_sub_five (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) {j k : ℕ} (hjk : j + k = 6) :
    f[polar ((fun y ↦ y - c) '' P), k] = f[P, j] :=
  natCard_rank_polar_sub hP hcore (by omega)

/-- **`y ≥ 0`**: for a full-dimensional five-polytope, `5 f_4 ≤ 2 f_3`
in the face numbers of `P`; this is `5 f_0(Q) ≤ 2 f_1(Q)`. -/
theorem PolytopeSet.five_mul_natCard_rank_five_le (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) : 5 * f[P, 5] ≤ 2 * f[P, 4] := by
  obtain ⟨c, -, hcore⟩ := hP.exists_core hfull
  obtain ⟨hQ, hdim⟩ := polytopeSet_polar_sub hP hcore
  have h := finrank_mul_ncard_le_two_mul_natCard hQ
  rw [hdim, h5, ← natCard_rank_eq_one hQ,
    natCard_rank_polar_sub_five hP h5 hcore (j := 5) (k := 1) rfl,
    natCard_rank_polar_sub_five hP h5 hcore (j := 4) (k := 2) rfl] at h
  exact h

/-- **`y = 0` iff `Q` is simple**: `5 f_4(P) = 2 f_3(P)` iff every vertex
of `Q = (P - c)°` lies in exactly five edges. -/
theorem PolytopeSet.five_mul_natCard_rank_five_eq_iff (hP : PolytopeSet P)
    (h5 : finrank ℝ E = 5) {c : E} (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    5 * f[P, 5] = 2 * f[P, 4] ↔
      ∀ φ ∈ Set.extremePoints ℝ (polar ((fun y ↦ y - c) '' P)),
        Nat.card {H : Face (polar ((fun y ↦ y - c) '' P)) //
          H.rank = 2 ∧ φ ∈ (H : Set (Module.Dual ℝ E))} = 5 := by
  obtain ⟨hQ, hdim⟩ := polytopeSet_polar_sub hP hcore
  have h := two_mul_natCard_eq_iff hQ
  rw [hdim, h5, ← natCard_rank_eq_one hQ,
    natCard_rank_polar_sub_five hP h5 hcore (j := 5) (k := 1) rfl,
    natCard_rank_polar_sub_five hP h5 hcore (j := 4) (k := 2) rfl] at h
  rw [eq_comm, h]

/-- **Evenness for the polar**: the polar of a centred centrally symmetric polytope has an
even number of faces of each rank `1 ≤ k ≤ d`. -/
theorem CentralAt.even_natCard_rank_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ E) :
    Even f[polar P, k] := by
  have h0 := hc.core_zero hP hfull
  have hd : finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top]
  rw [natCard_rank_polar hP h0 (j := finrank ℝ E + 1 - k) (by omega)]
  exact hc.even_natCard_rank (by omega) (by omega)

/-- **face ledger**: `s(P) = 3 + 5N + E` for a five-polytope with core point `c`, where
`N = f_0 + f_4`, and `E = x + y` is the sum of the excess `x = 2 f_1 - 5 f_0` of `P` and the
excess `y` of `Q = (P - c)°`. -/
theorem PolytopeSet.faceCount_eq_ledger (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    (faceCount P : ℤ) = 3 + 5 * ((f[P, 1] : ℤ) + f[P, 5]) +
      ((2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) -
          5 * f[polar ((fun y ↦ y - c) '' P), 1])) := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := (finrank_vectorSpan_of_core hcore).trans h5
  have hs := hP.faceCount_eq_of_finrank_eq_five hd
  have hE := hP.euler_five hd
  rw [natCard_rank_polar_sub_five hP h5 hcore (j := 5) (k := 1) rfl,
    natCard_rank_polar_sub_five hP h5 hcore (j := 4) (k := 2) rfl]
  omega

/-- **The formulas for the excess**: the excess `E` of a five-polytope
with core point `c` equals `2 (f_1 + f_3) - 5N` and `2 f_2 - 3N - 4`, where `f_i` are the
face numbers of `P` in dimension `i`, that is `f[P, i + 1]`. -/
theorem PolytopeSet.excess_eq_ledger (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    ((2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) -
          5 * f[polar ((fun y ↦ y - c) '' P), 1])) =
        2 * ((f[P, 2] : ℤ) + f[P, 4]) - 5 * ((f[P, 1] : ℤ) + f[P, 5]) ∧
      ((2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) -
          5 * f[polar ((fun y ↦ y - c) '' P), 1])) =
        2 * (f[P, 3] : ℤ) - 3 * ((f[P, 1] : ℤ) + f[P, 5]) - 4 := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := (finrank_vectorSpan_of_core hcore).trans h5
  have hE := hP.euler_five hd
  rw [natCard_rank_polar_sub_five hP h5 hcore (j := 5) (k := 1) rfl,
    natCard_rank_polar_sub_five hP h5 hcore (j := 4) (k := 2) rfl]
  omega

omit [Module ℝ E] [FiniteDimensional ℝ E] in
/-- For a centred centrally symmetric five-polytope the translate by `0` is `P` itself. -/
private theorem image_sub_zero (P : Set E) : (fun y ↦ y - (0 : E)) '' P = P := by
  simp

/-- The excesses of a centred centrally symmetric five-polytope are congruent mod `4` to the
numbers of vertices and of facets: `x ≡ n`, `y ≡ m` and `E ≡ N`. -/
theorem CentralAt.excess_modEq_four (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    (2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) ≡ f[P, 1] [ZMOD 4] ∧
      (2 * (f[polar P, 2] : ℤ) - 5 * f[polar P, 1]) ≡ f[P, 5] [ZMOD 4] ∧
      (2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) + (2 * (f[polar P, 2] : ℤ) - 5 * f[polar P, 1]) ≡
        (f[P, 1] : ℤ) + f[P, 5] [ZMOD 4] := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]
  have h1 := hc.even_natCard_rank (k := 1) (by norm_num) (by omega)
  have h2 := hc.even_natCard_rank (k := 2) (by norm_num) (by omega)
  have hq1 := hc.even_natCard_rank_polar hP hfull (k := 1) (by norm_num) (by omega)
  have hq2 := hc.even_natCard_rank_polar hP hfull (k := 2) (by norm_num) (by omega)
  have hQ1 : f[polar P, 1] = f[P, 5] := natCard_rank_polar hP (hc.core_zero hP hfull) (by omega)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨a', ha'⟩ := hq1
  obtain ⟨b', hb'⟩ := hq2
  simp only [Int.ModEq]
  rw [ha, hb, hb'] at *
  omega

/-- `4` divides `243 - s(P)`, and with `q = (243 - s(P)) / 4` the excess
`E = x + y` equals `240 - 5N - 4q`, for a centred centrally symmetric five-polytope. -/
theorem CentralAt.excess_eq_deficit (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    (4 : ℤ) ∣ 243 - (faceCount P : ℤ) ∧
      (2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) + (2 * (f[polar P, 2] : ℤ) - 5 * f[polar P, 1]) =
        240 - 5 * ((f[P, 1] : ℤ) + f[P, 5]) - 4 * ((243 - (faceCount P : ℤ)) / 4) := by
  have h0 := hc.core_zero hP hfull
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  have hmod := hc.faceCount_mod_four hP hd
  have hL := hP.faceCount_eq_ledger h5 (c := 0) (by simpa using h0)
  rw [image_sub_zero] at hL
  omega

end KalaiD5
