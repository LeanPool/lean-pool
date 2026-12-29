/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import LeanPool.KalaiD5.Counting.Flags
public import LeanPool.KalaiD5.Counting.Ledger
public import LeanPool.KalaiD5.Geometry.PolarFlags

/-!
# The polygon defect and the exact slack

Setting: `finrank ℝ E = 5`, `P` a polytope, `c` a core point of `P` (`∀ x, ∃ t, 0 < t ∧
c + t • x ∈ P`, the form used in `Counting/Ledger.lean`) and `Q = polar ((fun y ↦ y - c) '' P)`.
Face numbers are `f[X, k] = Nat.card {K : Face X // K.rank = k}` (so `f_i = f[X, i + 1]`), flags
`fl[X, a, b]` are written inline as in `Counting/FlagFibres.lean`, and facets are the faces of rank
`5`. For a `2`-face `C` (rank `3`) of `P`, `f_0(C) = (extremePoints ℝ C).ncard`,
`φ(C) = Nat.card {F : Face P // C ≤ F ∧ F.rank = 5}` and `C* = polarFace (P - c) (C - c)`.
Nothing is defined: `N = f_0 + f_4`, `E = (2 f_1(P) - 5 f_0(P)) + (2 f_1(Q) - 5 f_0(Q))` (as in
`faceCount_eq_ledger`) and the polygon defect `V = ∑ᶠ C, (f_0(C) - 3) (φ(C) - 3)` (the `φ`-form) are
written inline, in `ℤ`.

* The polygon defect: (a) `finsum_polygonDefect_polar_eq_sub` (the `C*`-form equals `V`, since
  `f_0(C*) = φ(C)`); (b) `three_le_ncard_extremePoints_twoFace`,
  `three_le_natCard_facets_ge_twoFace`, `polygonDefect_summand_pos_iff`,
  `finsum_polygonDefect_nonneg`; (c) `finsum_polygonDefect_eq_flags`; (d)
  `finsum_polygonDefect_polar` (the defect of `Q` with its own facets, through the bijection
  `C ↦ C*` of `2`-faces); (e) `CentralAt.even_finsum_polygonDefect` (antipodal pairing).
* the exact slack: (i) `excess_sub_add_twelve_eq`; (ii) `three_mul_excess_slack`; (iii)
  `natCard_flag_one_four_sub_eq_finsum`, `natCard_flag_zero_three_sub_eq_finsum_polar` and the
  nonnegative summands `natCard_edges_sub_two_mul_ncard_nonneg`; (iv) `sub_twelve_le_excess`;
  (v) `excess_eq_sub_twelve_iff`.
* The upper range: `six_mul_sub_nine_le_faceCount`, `le_forty_two_of_faceCount_le`.

Central symmetry enters only in (e).
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

namespace PolytopeSet

/-! ### Polytopes in any dimension -/

/-- **First half of positivity**: a `2`-face (a face of rank `3`) of a polytope has at least
three vertices. -/
theorem three_le_ncard_extremePoints_twoFace (hP : PolytopeSet P) (C : Face P)
    (hC : C.rank = 3) : 3 ≤ (extremePoints ℝ (C : Set E)).ncard := by
  have hne := C.nonempty_of_rank_eq_add_one (k := 2) hC
  have h2 := C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC
  have hC' : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have := hC'.finrank_vectorSpan_add_one_le_ncard hne
  omega

/-- **The summands of the slack (iii)**: a facet `F` (a face of rank `5`) of a polytope, a
four-polytope, has `f_1(F) - 2 f_0(F) ≥ 0`. -/
theorem natCard_edges_sub_two_mul_ncard_nonneg (hP : PolytopeSet P) (F : Face P)
    (hF : F.rank = 5) :
    0 ≤ (f[(F : Set E), 2] : ℤ) - 2 * (extremePoints ℝ (F : Set E)).ncard := by
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hF' : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have := hF'.finrank_mul_ncard_le_two_mul_natCard
  rw [h4] at this
  omega

/-- A facet `F` of a polytope has `f_1(F) = 2 f_0(F)` iff it is simple: every vertex lies in exactly
four edges of `F`. -/
private theorem natCard_edges_sub_two_mul_ncard_eq_zero_iff (hP : PolytopeSet P) (F : Face P)
    (hF : F.rank = 5) :
    (f[(F : Set E), 2] : ℤ) - 2 * (extremePoints ℝ (F : Set E)).ncard = 0 ↔
      ∀ v ∈ extremePoints ℝ (F : Set E),
        Nat.card {K : Face (F : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4 := by
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hF' : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have h := hF'.two_mul_natCard_eq_iff
  rw [h4] at h
  rw [← h]
  omega

/-- **The `P`-sum**: `f_{14} - 2 f_{04} = ∑_F (f_1(F) - 2 f_0(F))` over the
facets `F` of `P`, by `natCard_flag_pair_eq_finsum`. -/
theorem natCard_flag_one_four_sub_eq_finsum (hP : PolytopeSet P) :
    (fl[P, 2, 5] : ℤ) - 2 * fl[P, 1, 5] =
      ∑ᶠ F : {F : Face P // F.rank = 5},
        ((f[(F : Set E), 2] : ℤ) - 2 * (extremePoints ℝ (F : Set E)).ncard) := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = 5}
  have h1 : fl[P, 2, 5] = ∑ᶠ F : {F : Face P // F.rank = 5}, f[(F : Set E), 2] :=
    natCard_flag_pair_eq_finsum hP 1 4
  have h0 : fl[P, 1, 5] = ∑ᶠ F : {F : Face P // F.rank = 5}, f[(F : Set E), 1] :=
    natCard_flag_pair_eq_finsum hP 0 4
  rw [h1, h0, Nat.cast_finsum, Nat.cast_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hF : PolytopeSet ((F : Face P) : Set E) := F.val.isFaceOf.polytopeSet hP
  rw [natCard_rank_eq_one hF]

/-- `V = f_{024} - 3 f_{02} - 3 f_{24} + 9 f_2`, by expanding each summand and
the flag-fibre count. No core point and no dimension hypothesis are needed. -/
theorem finsum_polygonDefect_eq_flags (hP : PolytopeSet P) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) =
      (Nat.card {t : Face P × Face P × Face P // t.1.rank = 1 ∧ t.2.1.rank = 3 ∧ t.2.2.rank = 5 ∧
          t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} : ℤ) - 3 * fl[P, 1, 3] - 3 * fl[P, 3, 5] + 9 * f[P, 3] := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {C : Face P // C.rank = 3}
  rw [natCard_flag_vertex_twoFace_top_eq_finsum hP 5, natCard_flag_vertex_twoFace_eq_finsum hP,
    natCard_flag_twoFace_top_eq_finsum hP 5, Nat.cast_finsum, Nat.cast_finsum, Nat.cast_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  simp only [Nat.cast_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The dual `2`-faces -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The translate `P - c` of a polytope is a polytope. -/
private theorem polytopeSet_sub (hP : PolytopeSet P) (c : E) :
    PolytopeSet ((fun y ↦ y - c) '' P) :=
  hP.image (AffineEquiv.vaddConst ℝ c).symm.toAffineMap

omit [FiniteDimensional ℝ E] in
/-- `Q = (P - c)°` is a polytope. -/
private theorem polytopeSet_polar_sub (hP : PolytopeSet P) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    PolytopeSet (polar ((fun y ↦ y - c) '' P)) :=
  (polytopeSet_sub hP c).polytopeSet_polar (core_image_sub hc)

omit [FiniteDimensional ℝ E] in
/-- A polytope with a core point spans `E`. -/
private theorem finrank_vectorSpan_of_core {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by
  have hc0 : c ∈ P := by simpa using (hc 0).choose_spec.2
  have : vectorSpan ℝ P = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨t, ht, htx⟩ := hc x
    have h := vsub_mem_vectorSpan ℝ htx hc0
    rw [vsub_eq_sub, add_sub_cancel_left] at h
    have := Submodule.smul_mem _ t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [this, finrank_top]

/-- The dual face map `C ↦ C* = (C - c)^◇`, from the faces of `P` to the faces of
`Q = (P - c)°`: the translation `Face.mapAffineEquiv` followed by `polarFaceEquiv`. -/
private noncomputable def dualFace (hP : PolytopeSet P) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    Face P ≃ Face (polar ((fun y ↦ y - c) '' P)) :=
  ((Face.mapAffineEquiv (P := P) (AffineEquiv.vaddConst ℝ c).symm :
      Face P ≃o Face ((fun y ↦ y - c) '' P)).trans
    (polarFaceEquiv (polytopeSet_sub hP c) (core_image_sub hc))).toEquiv.trans OrderDual.ofDual

private theorem coe_dualFace (hP : PolytopeSet P) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) :
    (dualFace hP hc C : Set (Dual ℝ E)) =
      polarFace ((fun y ↦ y - c) '' P) ((fun y ↦ y - c) '' (C : Set E)) :=
  rfl

private theorem rank_add_rank_dualFace (hP : PolytopeSet P) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) :
    C.rank + (dualFace hP hc C).rank = finrank ℝ E + 1 :=
  rank_polarFace_sub hP hc C

/-- `f_0(C*) = φ(C)`: the vertices of `C*` are the facets containing `C`. -/
private theorem ncard_extremePoints_dualFace (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) :
    (extremePoints ℝ (polarFace ((fun y ↦ y - c) '' P) ((fun y ↦ y - c) '' (C : Set E)))).ncard =
      Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} := by
  rw [ncard_extremePoints_polarFace_sub hP hc C, h5]

/-- `φ_Q(C*) = f_0(C)`: the facets of `Q` containing `C*` are as many as the vertices of `C`. -/
private theorem natCard_facets_ge_dualFace (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) :
    Nat.card {G : Face (polar ((fun y ↦ y - c) '' P)) // dualFace hP hc C ≤ G ∧ G.rank = 5} =
      (extremePoints ℝ (C : Set E)).ncard := by
  have h := natCard_facets_supset_polarFace_sub hP hc C
  rw [h5] at h
  exact h

/-- The bijection `C ↦ C*` between the `2`-faces of `P` and those of `Q` (`3 + 3 = 5 + 1`). -/
private noncomputable def twoFaceEquiv (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    {C : Face P // C.rank = 3} ≃ {D : Face (polar ((fun y ↦ y - c) '' P)) // D.rank = 3} :=
  (dualFace hP hc).subtypeEquiv fun C ↦ by
    have := rank_add_rank_dualFace hP hc C
    omega

/-- The `C*`-form `∑_C (f_0(C) - 3) (f_0(C*) - 3)` of the polygon defect equals
its `φ`-form `V`, since `f_0(C*) = φ(C)`. In particular it does not depend on `c`. -/
theorem finsum_polygonDefect_polar_eq_sub (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        (((extremePoints ℝ (polarFace ((fun y ↦ y - c) '' P)
          ((fun y ↦ y - c) '' (C : Set E)))).ncard : ℤ) - 3) =
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) :=
  finsum_congr fun C ↦ by rw [ncard_extremePoints_dualFace hP h5 hc C.val]

/-- **Second half of positivity**: a `2`-face `C` of a five-polytope lies in at least three
facets, since `φ(C) = f_0(C*)` and `C*` is a `2`-face of `Q`. -/
theorem three_le_natCard_facets_ge_twoFace (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) (hC : C.rank = 3) :
    3 ≤ Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} := by
  rw [← ncard_extremePoints_dualFace hP h5 hc C, ← coe_dualFace hP hc C]
  have := rank_add_rank_dualFace hP hc C
  exact three_le_ncard_extremePoints_twoFace (polytopeSet_polar_sub hP hc) _ (by omega)

/-- The summand `(f_0(C) - 3) (φ(C) - 3)` of a `2`-face `C` is positive iff
`C` is not a triangle and `C` lies in more than three facets (`C*` is not a triangle). -/
theorem polygonDefect_summand_pos_iff (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (C : Face P) (hC : C.rank = 3) :
    0 < (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) ↔
      (extremePoints ℝ (C : Set E)).ncard ≠ 3 ∧
        Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} ≠ 3 := by
  have ha := three_le_ncard_extremePoints_twoFace hP C hC
  have hb := three_le_natCard_facets_ge_twoFace hP h5 hc C hC
  constructor
  · intro h
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩ <;> simp [h3] at h
  · rintro ⟨h1, h2⟩
    exact mul_pos (by omega) (by omega)

/-- `V ≥ 0`, each summand being a product of two nonnegative integers. -/
theorem finsum_polygonDefect_nonneg (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    0 ≤ ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) :=
  finsum_nonneg fun C ↦ by
    have ha := three_le_ncard_extremePoints_twoFace hP C.val C.property
    have hb := three_le_natCard_facets_ge_twoFace hP h5 hc C.val C.property
    exact mul_nonneg (by omega) (by omega)

/-- The polygon defect of `Q`, computed with the facets of `Q`, equals `V`. The
bijection `C ↦ C*` of `2`-faces exchanges `f_0` and the number of facets containing the face. -/
theorem finsum_polygonDefect_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    ∑ᶠ D : {D : Face (polar ((fun y ↦ y - c) '' P)) // D.rank = 3},
        (((extremePoints ℝ (D : Set (Dual ℝ E))).ncard : ℤ) - 3) *
          ((Nat.card {G : Face (polar ((fun y ↦ y - c) '' P)) // D ≤ G ∧ G.rank = 5} : ℤ) - 3) =
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  rw [← finsum_comp_equiv (twoFaceEquiv hP h5 hc)]
  refine finsum_congr fun C ↦ ?_
  change (((extremePoints ℝ (dualFace hP hc C.val : Set (Dual ℝ E))).ncard : ℤ) - 3) *
      ((Nat.card {G : Face (polar ((fun y ↦ y - c) '' P)) //
        dualFace hP hc C.val ≤ G ∧ G.rank = 5} : ℤ) - 3) = _
  rw [coe_dualFace, ncard_extremePoints_dualFace hP h5 hc, natCard_facets_ge_dualFace hP h5 hc,
    mul_comm]

/-! ### The exact slack -/

/-- **The `Q`-sum**: `f_{03}(P) - 2 f_{04}(P) = ∑_G (f_1(G) - 2 f_0(G))` over the
facets `G` of `Q`, since `f_{14}(Q) = f_{03}(P)` and `f_{04}(Q) = f_{04}(P)`. -/
theorem natCard_flag_zero_three_sub_eq_finsum_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    {c : E} (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    (fl[P, 1, 4] : ℤ) - 2 * fl[P, 1, 5] =
      ∑ᶠ G : {G : Face (polar ((fun y ↦ y - c) '' P)) // G.rank = 5},
        ((f[(G : Set (Dual ℝ E)), 2] : ℤ) - 2 * (extremePoints ℝ (G : Set (Dual ℝ E))).ncard) := by
  have h14 := natCard_flag_pair_polar_sub hP hc (a := 2) (b := 5) (a' := 4) (b' := 1)
    (by omega) (by omega)
  have h04 := natCard_flag_pair_polar_sub hP hc (a := 1) (b := 5) (a' := 5) (b' := 1)
    (by omega) (by omega)
  rw [← h14, ← h04]
  exact natCard_flag_one_four_sub_eq_finsum (polytopeSet_polar_sub hP hc)

/-- `E - N + 12 = 2 (f_1 + f_3 - 3N + 6)`; in particular `E - N + 12` is even.
Here `N = f_0 + f_4` and `E = x + y` is the excess of `faceCount_eq_ledger`. -/
theorem excess_sub_add_twelve_eq (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    ((2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) - 5 * f[polar ((fun y ↦ y - c) '' P), 1])) -
        ((f[P, 1] : ℤ) + f[P, 5]) + 12 =
      2 * ((f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6) := by
  have hE := (hP.excess_eq_ledger h5 hc).1
  linarith

/-- **The exact slack**: for a five-polytope with core point `c`,
`3 (E - N + 12) = 2V + 2 (f_{14} - 2 f_{04}) + 2 (f_{03} - 2 f_{04})` in `ℤ`. It combines
the expression of `V` in flags, the three flag identities, Euler's relation and the `E`-formula.
 Central symmetry is not assumed. -/
theorem three_mul_excess_slack (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    3 * (((2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) - 5 * f[polar ((fun y ↦ y - c) '' P), 1])) -
        ((f[P, 1] : ℤ) + f[P, 5]) + 12) =
      2 * ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        2 * ((fl[P, 2, 5] : ℤ) - 2 * fl[P, 1, 5]) + 2 * ((fl[P, 1, 4] : ℤ) - 2 * fl[P, 1, 5]) := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := (finrank_vectorSpan_of_core hc).trans h5
  have hV := finsum_polygonDefect_eq_flags hP
  have h1 := natCard_flag_one_four_eq hP hd
  have h2 := natCard_flag_zero_three_eq hP hd
  have h3 := natCard_flag_zero_two_four_eq hP hd
  have hE := (hP.excess_eq_ledger h5 hc).1
  have hEu := hP.euler_five hd
  linarith

/-- `E ≥ N - 12`, since every term on the right of slack is
nonnegative. -/
theorem sub_twelve_le_excess (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    ((f[P, 1] : ℤ) + f[P, 5]) - 12 ≤
      (2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) -
          5 * f[polar ((fun y ↦ y - c) '' P), 1]) := by
  have hS := three_mul_excess_slack hP h5 hc
  have hV := finsum_polygonDefect_nonneg hP h5 hc
  have hA : 0 ≤ (fl[P, 2, 5] : ℤ) - 2 * fl[P, 1, 5] := by
    rw [natCard_flag_one_four_sub_eq_finsum hP]
    exact finsum_nonneg fun F ↦ natCard_edges_sub_two_mul_ncard_nonneg hP F.val F.property
  have hB : 0 ≤ (fl[P, 1, 4] : ℤ) - 2 * fl[P, 1, 5] := by
    rw [natCard_flag_zero_three_sub_eq_finsum_polar hP h5 hc]
    exact finsum_nonneg fun G ↦
      natCard_edges_sub_two_mul_ncard_nonneg (polytopeSet_polar_sub hP hc) G.val G.property
  linarith

/-- A finite sum of nonnegative integers vanishes iff every term does. -/
private theorem finsum_eq_zero_iff_of_nonneg {α : Type*} [Finite α] {g : α → ℤ}
    (hg : ∀ a, 0 ≤ g a) : ∑ᶠ a, g a = 0 ↔ ∀ a, g a = 0 := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hg a]
  simp

/-- The arithmetic of the equality case: if `3 (x - N + 12) = 2V + 2A + 2B` with `V, A, B ≥ 0`,
then `x = N - 12` iff `A = B = V = 0`. -/
private theorem eq_sub_twelve_iff_of_slack {x N V A B : ℤ}
    (h : 3 * (x - N + 12) = 2 * V + 2 * A + 2 * B) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    x = N - 12 ↔ A = 0 ∧ B = 0 ∧ V = 0 := by
  omega

/-- **The equality case**: `E = N - 12` iff every facet of `P` is simple, every
facet of `Q` is simple, and for every `2`-face `C` of `P` at least one of `C` and `C*` is a
triangle. -/
theorem excess_eq_sub_twelve_iff (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    (2 * (f[P, 2] : ℤ) - 5 * f[P, 1]) +
        (2 * (f[polar ((fun y ↦ y - c) '' P), 2] : ℤ) - 5 * f[polar ((fun y ↦ y - c) '' P), 1]) =
        ((f[P, 1] : ℤ) + f[P, 5]) - 12 ↔
      (∀ F : Face P, F.rank = 5 → ∀ v ∈ extremePoints ℝ (F : Set E),
        Nat.card {K : Face (F : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4) ∧
      (∀ G : Face (polar ((fun y ↦ y - c) '' P)), G.rank = 5 →
        ∀ φ ∈ extremePoints ℝ (G : Set (Dual ℝ E)),
          Nat.card {K : Face (G : Set (Dual ℝ E)) // K.rank = 2 ∧ φ ∈ (K : Set (Dual ℝ E))} = 4) ∧
      (∀ C : Face P, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3 ∨
        (extremePoints ℝ (polarFace ((fun y ↦ y - c) '' P)
          ((fun y ↦ y - c) '' (C : Set E)))).ncard = 3) := by
  have hQ := polytopeSet_polar_sub hP hc
  have := hP.finite_face
  have := hQ.finite_face
  have hS := three_mul_excess_slack hP h5 hc
  rw [natCard_flag_one_four_sub_eq_finsum hP,
    natCard_flag_zero_three_sub_eq_finsum_polar hP h5 hc] at hS
  have hV : ∀ C : {C : Face P // C.rank = 3}, 0 ≤ (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := fun C ↦ by
    have ha := three_le_ncard_extremePoints_twoFace hP C.val C.property
    have hb := three_le_natCard_facets_ge_twoFace hP h5 hc C.val C.property
    exact mul_nonneg (by omega) (by omega)
  have hA := fun F : {F : Face P // F.rank = 5} ↦ natCard_edges_sub_two_mul_ncard_nonneg hP F.val
      F.property
  have hB := fun G : {G : Face (polar ((fun y ↦ y - c) '' P)) // G.rank = 5} ↦
    natCard_edges_sub_two_mul_ncard_nonneg hQ G.val G.property
  refine (eq_sub_twelve_iff_of_slack hS (finsum_nonneg hV) (finsum_nonneg hA)
    (finsum_nonneg hB)).trans ?_
  rw [finsum_eq_zero_iff_of_nonneg hA, finsum_eq_zero_iff_of_nonneg hB,
    finsum_eq_zero_iff_of_nonneg hV]
  refine and_congr ⟨fun h F hF ↦ ?_, fun h F ↦ ?_⟩ (and_congr ⟨fun h G hG ↦ ?_, fun h G ↦ ?_⟩
    ⟨fun h C hC ↦ ?_, fun h C ↦ ?_⟩)
  · exact (natCard_edges_sub_two_mul_ncard_eq_zero_iff hP F hF).1 (h ⟨F, hF⟩)
  · exact (natCard_edges_sub_two_mul_ncard_eq_zero_iff hP F.val F.property).2 (h F.val F.property)
  · exact (natCard_edges_sub_two_mul_ncard_eq_zero_iff hQ G hG).1 (h ⟨G, hG⟩)
  · exact (natCard_edges_sub_two_mul_ncard_eq_zero_iff hQ G.val G.property).2 (h G.val G.property)
  · rw [ncard_extremePoints_dualFace hP h5 hc]
    have h' : (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) = 0 := h ⟨C, hC⟩
    rcases mul_eq_zero.1 h' with h0 | h0
    · left; omega
    · right; omega
  · have h' := h C.val C.property
    rw [ncard_extremePoints_dualFace hP h5 hc] at h'
    rcases h' with h0 | h0
    · simp [h0]
    · simp [h0]

/-! ### The upper range -/

/-- **Upper range**: a five-polytope has `s(P) ≥ 6N - 9`, by the face-count ledger and `E ≥ N - 12`.
-/
theorem six_mul_sub_nine_le_faceCount (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) :
    6 * ((f[P, 1] : ℤ) + f[P, 5]) - 9 ≤ faceCount P := by
  have hL := hP.faceCount_eq_ledger h5 hc
  have hE := sub_twelve_le_excess hP h5 hc
  linarith

/-- **Upper range**: if `s(P) ≤ 243`, then `N = f_0 + f_4 ≤ 42`. -/
theorem le_forty_two_of_faceCount_le (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ P) (hs : faceCount P ≤ 243) :
    f[P, 1] + f[P, 5] ≤ 42 := by
  have h := six_mul_sub_nine_le_faceCount hP h5 hc
  omega

end PolytopeSet

/-! ### Antipodal pairing -/

/-- For a centred centrally symmetric five-polytope, the polygon defect `V` is
even. The `2`-faces come in antipodal pairs `{C, -C}` (`CentralAt.neg_ne_self`), and `C ↦ -C`
preserves the number of vertices and the number of facets containing `C`. -/
theorem CentralAt.even_finsum_polygonDefect (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    Even (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3)) := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {C : Face P // C.rank = 3}
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    have h := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h
    rw [h, finrank_top, h5]
  -- negation of faces
  let n : Face P → Face P := fun G ↦ ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩
  have hn : Function.Involutive n := fun G ↦ SetLike.coe_injective (neg_neg (G : Set E))
  have hrank : ∀ G, (n G).rank = G.rank := fun G ↦ Face.rank_eq_of_coe_eq_neg rfl
  let σ : {C : Face P // C.rank = 3} → {C : Face P // C.rank = 3} :=
    fun C ↦ ⟨n C, (hrank C).trans C.property⟩
  -- the summand is invariant under negation
  set g : {C : Face P // C.rank = 3} → ℤ := fun C ↦
    (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) with hg
  have hgσ : ∀ C, g (σ C) = g C := fun C ↦ by
    have h0 : (extremePoints ℝ ((σ C : Face P) : Set E)).ncard =
        (extremePoints ℝ (C : Set E)).ncard := by
      change (extremePoints ℝ (-((C : Face P) : Set E))).ncard = _
      rw [extremePoints_neg, Set.ncard_neg]
    have h1 : Nat.card {F : Face P // (σ C : Face P) ≤ F ∧ F.rank = 5} =
        Nat.card {F : Face P // (C : Face P) ≤ F ∧ F.rank = 5} := by
      refine Nat.card_congr ((Function.Involutive.toPerm n hn).subtypeEquiv fun F ↦ ?_).symm
      change _ ↔ -((C : Face P) : Set E) ⊆ -(F : Set E) ∧ (n F).rank = 5
      rw [Set.neg_subset_neg, hrank]
      rfl
    simp only [hg, h0, h1]
  -- no `2`-face is its own antipode
  have hσ : ∀ C, σ C ≠ C := fun C h ↦ by
    have hne := C.val.nonempty_of_rank_eq_add_one (k := 2) C.property
    have h2 := C.val.finrank_vectorSpan_of_rank_eq_add_one (k := 2) C.property
    refine hc.neg_ne_self C.val.isFaceOf hne (fun hCP ↦ ?_) (congrArg (fun K ↦ (K.val : Set E)) h)
    have hCP' : ((C : Face P) : Set E) = P := hCP
    rw [hCP', hd] at h2
    omega
  rw [← ZMod.intCast_eq_zero_iff_even, finsum_eq_sum_of_fintype, Int.cast_sum]
  refine Finset.sum_involution (fun C _ ↦ σ C) (fun C _ ↦ ?_) (fun C _ _ ↦ hσ C)
    (fun C _ ↦ Finset.mem_univ _) (fun C _ ↦ Subtype.ext (hn C.val))
  change ((g C : ℤ) : ZMod 2) + ((g (σ C) : ℤ) : ZMod 2) = 0
  rw [hgσ, ← two_mul]
  exact mul_eq_zero_of_left rfl _

end KalaiD5
