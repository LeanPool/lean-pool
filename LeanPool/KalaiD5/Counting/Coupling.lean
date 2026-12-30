/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Rigidity.NegativeSector

/-!
# The polarity-coupled incidence identity and `N ≥ 30`

Face numbers are `f[X, k] = Nat.card {K : Face X // K.rank = k}` (so `f_i = f[X, i + 1]`) and flag
numbers `fl[X, a, b]`, as in `Counting/Slack.lean`; `N = f[P, 1] + f[P, 5]` and the polygon defect
`V = ∑ᶠ C, (f_0(C) - 3) (φ(C) - 3)` (the form of `CentralAt.slack_budget`) are written inline, in
`ℤ`. Toric `g₂` and `τ = g₂ - 5` are `toricG2` and `toricTau`; `Q = polar P`.

* `PolytopeSet.finsum_polygonDefect_add_toricG2_add_toricG2_polar` (generic, core point `0`):
  `V + g₂(P) + g₂(Q) = 2 f_{04} - 8N + 36`. It expands `V` (`finsum_polygonDefect_eq_flags`) and
  both `g₂`, uses `Δ₂(Q) = f_{24}(P) - 3 f_2(P)` by polarity, the three flag identities and
  Euler's relation.
* For a centred centrally symmetric five-polytope:
  `CentralAt.even_natCard_flag_vertex_facet` (`f_{04}` is even),
  `CentralAt.two_mul_natCard_flag_vertex_facet_le` (`2 f_{04} ≤ n m`),
  `CentralAt.exists_toricTau_eq_two_mul`, `CentralAt.exists_toricTau_polar_eq_two_mul`
  (`τ(P), τ(Q) ∈ 2ℤ_{≥0}`, by the negative-sector property of the toric stress),
  `CentralAt.two_mul_natCard_flag_vertex_facet_eq` (the coupling identity:
  `2 f_{04} = 8N - 26 + T` with `T = V + τ(P) + τ(Q)`), `CentralAt.coupling_sum_emod_four`
  (`T ≡ 2 mod 4`), `CentralAt.two_le_coupling_sum` (`T ≥ 2`), and
  `CentralAt.thirty_le_natCard_vertices_add_facets` (the lower bound `N ≥ 30`).

Sanity check, the five-cube: `f_{04} = 160`, `N = 42`, `V = 0`, `τ(P) = 10`, `τ(Q) = 0`, and
`320 = 336 - 26 + 10`.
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

/-- `Δ₂(X) = f_{02}(X) - 3 f_2(X)`: the polygon excess of a polytope in flag form. -/
private theorem finsum_twoFace_excess_eq (hX : PolytopeSet P) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
      (fl[P, 1, 3] : ℤ) - 3 * f[P, 3] := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face P // C.rank = 3}
  rw [natCard_flag_vertex_twoFace_eq_finsum hX, Nat.cast_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

/-- **The generic identity**: for a five-polytope `P` with
core point `0` and `Q = P°`, `V + g₂^tor(P) + g₂^tor(Q) = 2 f_{04} - 8N + 36`, in `ℤ`, where
`N = f_0 + f_4`. No central symmetry is used. -/
theorem finsum_polygonDefect_add_toricG2_add_toricG2_polar (hP : PolytopeSet P)
    (h5 : finrank ℝ E = 5) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
      toricG2 P + toricG2 (polar P) =
      2 * (fl[P, 1, 5] : ℤ) - 8 * ((f[P, 1] : ℤ) + f[P, 5]) + 36 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hQ := hP.polytopeSet_polar h0
  have hdP : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]
  -- face and flag numbers of `Q`
  have q1 : f[polar P, 1] = f[P, 5] := natCard_rank_polar hP h0 (by omega)
  have q2 : f[polar P, 2] = f[P, 4] := natCard_rank_polar hP h0 (by omega)
  have q3 : f[polar P, 3] = f[P, 3] := natCard_rank_polar hP h0 (by omega)
  have q13 : fl[polar P, 1, 3] = fl[P, 3, 5] :=
    natCard_flag_pair_polar hP h0 (a := 1) (b := 3) (a' := 5) (b' := 3) (by omega) (by omega)
  have hch : (((5 : ℕ) + 1).choose 2 : ℤ) = 15 := by decide
  rw [toricG2, toricG2, hdP, hdQ, hch, finsum_twoFace_excess_eq hP, finsum_twoFace_excess_eq hQ,
    ← natCard_rank_eq_one hP, ← natCard_rank_eq_one hQ, q1, q2, q3, q13,
    finsum_polygonDefect_eq_flags hP]
  have i1 := natCard_flag_one_four_eq hP hdP
  have i2 := natCard_flag_zero_three_eq hP hdP
  have i3 := natCard_flag_zero_two_four_eq hP hdP
  have he := euler_five hP hdP
  push_cast
  linarith

end PolytopeSet

/-! ### Centrally symmetric five-polytopes -/

/-- A fixed-point-free involution forces an even cardinality. -/
private theorem even_natCard_of_involutive {α : Type*} [Finite α] {σ : α → α}
    (hσ : Function.Involutive σ) (hfix : ∀ a, σ a ≠ a) : Even (Nat.card α) := by
  classical
  have := Fintype.ofFinite α
  have h := Equiv.Perm.card_fixedPoints_modEq (f := (σ : Function.End α)) (p := 2) (n := 1)
    (hp := ⟨Nat.prime_two⟩) (by funext a; exact hσ a)
  have h0 : Fintype.card (Function.fixedPoints σ) = 0 := by
    have : IsEmpty (Function.fixedPoints σ) := ⟨fun ⟨a, ha⟩ ↦ hfix a ha⟩
    exact Fintype.card_of_isEmpty
  rw [h0, Nat.modEq_zero_iff_dvd] at h
  rw [Nat.card_eq_fintype_card]
  exact even_iff_two_dvd.2 h

/-- The negative `-G` of a face of a set centred at `0`, as a face. -/
private def negFace (hc : CentralAt 0 P) (G : Face P) : Face P :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

private theorem rank_negFace (hc : CentralAt 0 P) (G : Face P) : (negFace hc G).rank = G.rank :=
  Face.rank_eq_of_coe_eq_neg rfl

private theorem negFace_negFace (hc : CentralAt 0 P) (G : Face P) :
    negFace hc (negFace hc G) = G :=
  SetLike.coe_injective (neg_neg (G : Set E))

private theorem negFace_le_negFace (hc : CentralAt 0 P) {G H : Face P} (h : G ≤ H) :
    negFace hc G ≤ negFace hc H :=
  Set.neg_subset_neg.2 h

/-- A full-dimensional polytope in a five-dimensional space has dimension `5`. -/
private theorem finrank_vectorSpan_eq_five (hfull : FullDim P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 := by
  have h := congrArg AffineSubspace.direction hfull
  rw [direction_affineSpan, AffineSubspace.direction_top] at h
  rw [h, finrank_top, h5]

/-- A face of rank `1` is nonempty. -/
private theorem nonempty_of_rank_eq_one (G : Face P) (hG : G.rank = 1) : (G : Set E).Nonempty :=
  ne_empty_iff_nonempty.1 fun h ↦ by simp [(Face.rank_eq_zero_iff G).2 h] at hG

/-- A nonempty face of rank other than `6` of a five-polytope is proper. -/
private theorem coe_ne_of_rank_ne_six (hdP : finrank ℝ (vectorSpan ℝ P) = 5) (G : Face P)
    (hne : (G : Set E).Nonempty) (hG : G.rank ≠ 6) : (G : Set E) ≠ P := by
  intro h
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [h, hdP] at this
  exact hG this

/-- **`f_{04}` is even**: `(v, F) ↦ (-v, -F)` is a fixed-point-free involution
of the vertex–facet flags of a centred centrally symmetric five-polytope. -/
theorem CentralAt.even_natCard_flag_vertex_facet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : Even fl[P, 1, 5] := by
  have := hP.finite_face
  have hdP := finrank_vectorSpan_eq_five hfull h5
  let σ : {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} →
      {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} := fun p ↦
    ⟨(negFace hc p.val.1, negFace hc p.val.2), (rank_negFace hc _).trans p.property.1,
      (rank_negFace hc _).trans p.property.2.1, negFace_le_negFace hc p.property.2.2⟩
  refine even_natCard_of_involutive (σ := σ) (fun p ↦ ?_) fun p h ↦ ?_
  · exact Subtype.ext (Prod.ext (negFace_negFace hc _) (negFace_negFace hc _))
  · have h1 : negFace hc p.val.1 = p.val.1 := congrArg (fun q ↦ q.val.1) h
    have hne := nonempty_of_rank_eq_one _ p.property.1
    exact hc.neg_ne_self p.val.1.isFaceOf hne
      (coe_ne_of_rank_ne_six hdP _ hne (by rw [p.property.1]; omega))
      (congrArg (fun K : Face P ↦ (K : Set E)) h1)

/-- The vertex–facet flags, counted vertex by vertex: `f_{04} = ∑_v #{F ⊇ v}`. -/
private theorem natCard_flag_vertex_facet_eq_finsum (hP : PolytopeSet P) :
    fl[P, 1, 5] = ∑ᶠ v : {v : Face P // v.rank = 1},
      Nat.card {F : Face P // (v : Face P) ≤ F ∧ F.rank = 5} := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {v : Face P // v.rank = 1}
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.2, p.property.2.1⟩⟩
      invFun := fun s ↦ ⟨(s.1.val, s.2.val), s.1.property, s.2.property.2, s.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A vertex `v` of a centred centrally symmetric five-polytope lies in at most half of the facets:
`F ↦ -F` sends the facets containing `v` to facets not containing `v`, since `F ∩ -F = ∅`. -/
private theorem two_mul_natCard_facets_ge_vertex_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (v : Face P) (hv : v.rank = 1) :
    2 * Nat.card {F : Face P // v ≤ F ∧ F.rank = 5} ≤ f[P, 5] := by
  have := hP.finite_face
  have hdP := finrank_vectorSpan_eq_five hfull h5
  obtain ⟨x, hx⟩ := nonempty_of_rank_eq_one v hv
  -- no facet `F` contains `v` together with `-F`
  have key : ∀ F G : {F : Face P // v ≤ F ∧ F.rank = 5}, (F.val : Set E) ≠ -(G.val : Set E) := by
    intro F G h
    have hGP := coe_ne_of_rank_ne_six hdP G.val ⟨x, G.property.1 hx⟩ (by rw [G.property.2]; omega)
    have hx' : x ∈ (G.val : Set E) ∩ -(G.val : Set E) := ⟨G.property.1 hx, h ▸ F.property.1 hx⟩
    exact Set.notMem_empty x ((hc.inter_neg_eq_empty G.val.isFaceOf hGP).subset hx')
  let g : {F : Face P // v ≤ F ∧ F.rank = 5} ⊕ {F : Face P // v ≤ F ∧ F.rank = 5} →
      {F : Face P // F.rank = 5} :=
    Sum.elim (fun F ↦ ⟨F.val, F.property.2⟩) fun F ↦ ⟨negFace hc F.val,
        (rank_negFace hc _).trans F.property.2⟩
  have hg : Function.Injective g := by
    rintro (F | F) (G | G) h
    · have h' : F.val = G.val := congrArg (fun K : {F : Face P // F.rank = 5} ↦ K.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact (key F G (congrArg (fun K : {F : Face P // F.rank = 5} ↦ (K.val : Set E)) h)).elim
    · exact (key G F (congrArg (fun K : {F : Face P // F.rank = 5} ↦ (K.val : Set E)) h).symm).elim
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have h' : negFace hc F.val = negFace hc G.val := congrArg Subtype.val h
      rw [← negFace_negFace hc F.val, h', negFace_negFace]
  have := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_sum, ← two_mul] at this

/-- **`2 f_{04} ≤ n m`**: in a centred centrally
symmetric five-polytope with `n` vertices and `m` facets, a vertex lies in at most `m / 2` facets,
because no vertex lies in both `F` and `-F` (`CentralAt.inter_neg_eq_empty`). -/
theorem CentralAt.two_mul_natCard_flag_vertex_facet_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 2 * fl[P, 1, 5] ≤ f[P, 1] * f[P, 5] := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {v : Face P // v.rank = 1}
  rw [natCard_flag_vertex_facet_eq_finsum hP, finsum_eq_sum_of_fintype, Finset.mul_sum,
    Nat.card_eq_fintype_card (α := {v : Face P // v.rank = 1}), ← Finset.card_univ,
    ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v _ ↦
    two_mul_natCard_facets_ge_vertex_le hP hfull hc h5 v.val v.property

/-- **`τ(P) ∈ 2ℤ_{≥0}`** (`d = 5`): `τ(P) = 2 dim S^-(B_P)` for an antipodal
apex choice. -/
theorem CentralAt.exists_toricTau_eq_two_mul (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : ∃ a : ℕ, toricTau P = 2 * a := by
  have hdP := finrank_vectorSpan_eq_five hfull h5
  obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hP hc (by omega)
  exact ⟨_, hP.toricTau_eq_two_mul_finrank_negStressSpace hc hdP ha⟩

/-- **`τ(Q) ∈ 2ℤ_{≥0}`** for `Q = P°`, which is again a centred centrally symmetric five-polytope
(the previous statement applied to `Q`). -/
theorem CentralAt.exists_toricTau_polar_eq_two_mul (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : ∃ b : ℕ, toricTau (polar P) = 2 * b := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact CentralAt.exists_toricTau_eq_two_mul (hP.polytopeSet_polar (hc.core_zero hP hfull))
    hP.fullDim_polar (centralAt_polar hc) (by rw [Subspace.dual_finrank_eq, h5])

/-- For a centred
centrally symmetric five-polytope, `2 f_{04} = 8N - 26 + T` with `T = V + τ(P) + τ(Q)`, in `ℤ`;
that is, `f_{04} = 4N - 13 + T / 2`. -/
theorem CentralAt.two_mul_natCard_flag_vertex_facet_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * (fl[P, 1, 5] : ℤ) = 8 * ((f[P, 1] : ℤ) + f[P, 5]) - 26 +
      (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P)) := by
  have h := hP.finsum_polygonDefect_add_toricG2_add_toricG2_polar h5 (hc.core_zero hP hfull)
  rw [toricTau, toricTau]
  linarith

/-- **The congruence**: `T = V + τ(P) + τ(Q) ≡ 2 mod 4`, since `f_{04}` is
even. -/
theorem CentralAt.coupling_sum_emod_four (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P)) % 4 = 2 := by
  have h := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  obtain ⟨k, hk⟩ := hc.even_natCard_flag_vertex_facet hP hfull h5
  rw [hk] at h
  push_cast at h
  omega

/-- **The lower bound**: `T = V + τ(P) + τ(Q) ≥ 2`, since `V, τ(P), τ(Q) ≥ 0`
(`finsum_polygonDefect_nonneg`) and `T ≡ 2 mod 4`. -/
theorem CentralAt.two_le_coupling_sum (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 ≤ ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hP hfull h5
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hP hfull h5
  have hm := hc.coupling_sum_emod_four hP hfull h5
  rw [ha, hb] at hm ⊢
  omega

/-- **Lower bound for `N`**: a centred
centrally symmetric five-polytope has `N = f_0 + f_4 ≥ 30`. From `T ≥ 2`, `8N - 24 ≤ 2 f_{04} ≤ n
m`,
and `4 n m ≤ N²`; with `n, m ≥ 10` this excludes `20 ≤ N ≤ 28`, and `n, m` are even. -/
theorem CentralAt.thirty_le_natCard_vertices_add_facets (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 30 ≤ f[P, 1] + f[P, 5] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hdP := finrank_vectorSpan_eq_five hfull h5
  have hT := hc.two_le_coupling_sum hP hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hle := hc.two_mul_natCard_flag_vertex_facet_le hP hfull h5
  have hn : 10 ≤ f[P, 1] := by
    have := hc.two_mul_finrank_le_ncard_extremePoints hP hfull
    rw [hP.natCard_rank_eq_one]
    omega
  have hm : 10 ≤ f[P, 5] := by
    have := hc.two_mul_finrank_le_natCard_facets hP hfull
    rw [h5] at this
    omega
  obtain ⟨a, ha⟩ := hc.even_natCard_rank (k := 1) le_rfl (by omega)
  obtain ⟨b, hb⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  rw [ha] at hn hle hI ⊢
  rw [hb] at hm hle hI ⊢
  have hle' : (2 * fl[P, 1, 5] : ℤ) ≤ ((a + a) * (b + b) : ℕ) := by exact_mod_cast hle
  push_cast at hI hle'
  by_contra hlt
  have hs : a + b ≤ 14 := by omega
  have ha5 : (5 : ℤ) ≤ a := by exact_mod_cast (by omega : 5 ≤ a)
  have hb5 : (5 : ℤ) ≤ b := by exact_mod_cast (by omega : 5 ≤ b)
  have hs' : (a : ℤ) + b ≤ 14 := by exact_mod_cast hs
  nlinarith [sq_nonneg ((a : ℤ) - b), mul_nonneg (by linarith : (0 : ℤ) ≤ a + b - 10)
    (by linarith : (0 : ℤ) ≤ 14 - (a + b))]

end KalaiD5
