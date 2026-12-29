/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Slack

/-!
# The slack budget over antipodal facet pairs

Faces and antipodal pairs are distinct counting units. The antipodal pairs `{G, -G}` of rank-`k`
faces form the quotient type `AntipodalPairs P k` of `{G : Face P // G.rank = k}` by
`antipodalSetoid P k`; no representatives are chosen. The charge `κ(X) = f_1(X) - 2 f_0(X)` is the
integer `charge X`, and `pairCharge` is its descent to antipodal pairs. All counts are in `ℤ`.

* `finsum_eq_two_mul_finsum_quotient_of_involutive`,
  `natCard_eq_two_mul_natCard_quotient_of_involutive`: halving over a free involution (no
  geometry).
* (a) `charge_neg`.
* (b) `CentralAt.natCard_eq_two_mul_natCard_antipodalPairs`, `CentralAt.finsum_charge_eq_two_mul`,
  `CentralAt.flag_charge_eq_two_mul`; `PolytopeSet.charge_nonneg_of_finrank_eq_four`,
  `CentralAt.finsum_pairCharge_nonneg`. This is the only place where face counts and pair counts
  meet.
* (c) `CentralAt.slack_budget`: `2r + 2s + V + 6q = 378 - 9N`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

/-! ### Halving over a free involution -/

/-- A `σ`-invariant function respects a setoid whose classes are the orbits `{a, σ a}`. -/
theorem eq_of_rel_of_comp_eq {α β : Type*} {σ : α → α} {s : Setoid α}
    (hs : ∀ a b, s.r a b ↔ b = a ∨ b = σ a) {g : α → β} (hg : g ∘ σ = g) :
    ∀ a b, s.r a b → g a = g b := by
  intro a b hab
  rcases (hs a b).1 hab with rfl | rfl
  · rfl
  · exact (congrFun hg a).symm

/-- **Halving over a free involution**: if the classes of `s` are the orbits `{a, σ a}` of a
fixed-point-free involution `σ` of a finite type, then the sum of a `σ`-invariant `g` is twice the
sum of its descent to the quotient. -/
theorem finsum_eq_two_mul_finsum_quotient_of_involutive {α : Type*} [Finite α] {σ : α → α}
    (hσ : Function.Involutive σ) (hfix : ∀ a, σ a ≠ a) {s : Setoid α}
    (hs : ∀ a b, s.r a b ↔ b = a ∨ b = σ a) {g : α → ℤ} (hg : g ∘ σ = g) :
    ∑ᶠ a, g a = 2 * ∑ᶠ π : Quotient s, Quotient.lift g (eq_of_rel_of_comp_eq hs hg) π := by
  classical
  have := Fintype.ofFinite α
  have : Fintype (Quotient s) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ (Quotient.mk s) g]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  induction π using Quotient.inductionOn with
  | h a =>
    have hfib : Finset.univ.filter (fun b ↦ Quotient.mk s b = Quotient.mk s a) = {a, σ a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Quotient.eq (r := s)]
      rw [hs]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hσ b).symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hσ a).symm
    rw [hfib, Finset.sum_pair (hfix a).symm, Quotient.lift_mk,
      show g (σ a) = g a from congrFun hg a]
    ring

/-- **Halving over a free involution**, the cardinality form: a finite type with a
fixed-point-free involution has twice as many elements as orbits. -/
theorem natCard_eq_two_mul_natCard_quotient_of_involutive {α : Type*} [Finite α] {σ : α → α}
    (hσ : Function.Involutive σ) (hfix : ∀ a, σ a ≠ a) {s : Setoid α}
    (hs : ∀ a b, s.r a b ↔ b = a ∨ b = σ a) :
    Nat.card α = 2 * Nat.card (Quotient s) := by
  have h := finsum_eq_two_mul_finsum_quotient_of_involutive hσ hfix hs
    (g := fun _ ↦ (1 : ℤ)) rfl
  have := Fintype.ofFinite α
  have : Fintype (Quotient s) := Fintype.ofFinite _
  have h1 : ∀ π : Quotient s,
      Quotient.lift (fun _ ↦ (1 : ℤ)) (eq_of_rel_of_comp_eq hs rfl) π = 1 :=
    fun π ↦ Quotient.inductionOn π fun _ ↦ rfl
  simp only [h1, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast h

/-! ### Antipodal pairs and the charge -/

/-- The antipodal relation on the faces of rank `k` of `P`: `G ~ H` iff `H = G` or `H = -G` as
subsets of `E`. Its classes are the antipodal pairs `{G, -G}`. -/
def antipodalSetoid (P : Set E) (k : ℕ) : Setoid {G : Face P // G.rank = k} where
  r G H := (H.val : Set E) = G.val ∨ (H.val : Set E) = -(G.val : Set E)
  iseqv := by
    refine ⟨fun G ↦ Or.inl rfl, fun {G H} h ↦ ?_, fun {G H K} h₁ h₂ ↦ ?_⟩
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₂.trans h₁)
      · exact Or.inr (by rw [h₂, h₁])
      · exact Or.inr (by rw [h₂, h₁])
      · exact Or.inl (by rw [h₂, h₁, neg_neg])

/-- The antipodal pairs `{G, -G}` of faces of rank `k` of `P`: the quotient of
`{G : Face P // G.rank = k}` by `antipodalSetoid P k`, not a choice of representatives. -/
def AntipodalPairs (P : Set E) (k : ℕ) : Type _ :=
  Quotient (antipodalSetoid P k)

/-- The charge `κ(X) = f_1(X) - 2 f_0(X)` in `ℤ`: the number of edges (faces of rank `2`) minus
twice the number of vertices (extreme points). -/
noncomputable def charge (X : Set E) : ℤ :=
  (f[X, 2] : ℤ) - 2 * ((extremePoints ℝ X).ncard : ℤ)

/-- `κ(-X) = κ(X)`. -/
theorem charge_neg (X : Set E) : charge (-X) = charge X := by
  have h : extremePoints ℝ (-X) = (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' extremePoints ℝ X := by
    rw [image_extremePoints]
    congr 1
    ext x
    simp
  rw [charge, charge, natCard_rank_neg, h,
    ncard_image_of_injective _ (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).injective]

/-- The charge of an antipodal pair `{G, -G}`: the descent of `G ↦ κ(G)` to `AntipodalPairs P k`,
well defined by `charge_neg`. -/
noncomputable def pairCharge {P : Set E} {k : ℕ} : AntipodalPairs P k → ℤ :=
  Quotient.lift (fun G ↦ charge ((G.val : Face P) : Set E)) fun G H h ↦ by
    rcases h with h | h
    · rw [h]
    · rw [h, charge_neg]

/-! ### The factor of two -/

/-- The antipode `G ↦ -G` on the faces of rank `k` of a set centred at `0`. -/
private def antipode (hc : CentralAt 0 P) {k : ℕ} (G : {G : Face P // G.rank = k}) :
    {G : Face P // G.rank = k} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
    (Face.rank_eq_of_coe_eq_neg (F := G.val) rfl).trans G.property⟩

private theorem antipode_involutive (hc : CentralAt 0 P) {k : ℕ} :
    Function.Involutive (antipode hc (k := k)) := fun G ↦
  Subtype.ext (SetLike.coe_injective (neg_neg (G.val : Set E)))

private theorem antipode_ne_self (hc : CentralAt 0 P) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ finrank ℝ (vectorSpan ℝ P)) (G : {G : Face P // G.rank = k}) :
    antipode hc G ≠ G := by
  intro h
  have hG : (G.val : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff G.val).2 h0
      omega
  refine hc.neg_ne_self G.val.isFaceOf hG (fun hGP ↦ ?_) (congrArg (fun K ↦ (K.val : Set E)) h)
  have := Face.rank_eq_finrank_vectorSpan_add_one G.val hG
  have hGP' : (G.val : Set E) = P := hGP
  rw [hGP'] at this
  omega

private theorem antipodalSetoid_r_iff (hc : CentralAt 0 P) {k : ℕ}
    (G H : {G : Face P // G.rank = k}) :
    (antipodalSetoid P k).r G H ↔ H = G ∨ H = antipode hc G := by
  change (H.val : Set E) = G.val ∨ (H.val : Set E) = -(G.val : Set E) ↔ _
  rw [Subtype.ext_iff, Subtype.ext_iff, SetLike.coe_set_eq, ← SetLike.coe_set_eq (q := (antipode hc
    G).val)]
  rfl

/-- **The pair count**: for `1 ≤ k ≤ dim P`, a polytope centred at `0`
has twice as many faces of rank `k` as antipodal pairs of them, since `G ≠ -G`. -/
theorem CentralAt.natCard_eq_two_mul_natCard_antipodalPairs (hP : PolytopeSet P)
    (hc : CentralAt 0 P) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ (vectorSpan ℝ P)) :
    Nat.card {G : Face P // G.rank = k} = 2 * Nat.card (AntipodalPairs P k) := by
  have := hP.finite_face
  exact natCard_eq_two_mul_natCard_quotient_of_involutive (antipode_involutive hc)
    (antipode_ne_self hc hk1 hk) (antipodalSetoid_r_iff hc)

/-- **The factor of two**: for `1 ≤ k ≤ dim P`, the sum of the charges
of the faces of rank `k` of a polytope centred at `0` is twice the sum over antipodal pairs. -/
theorem CentralAt.finsum_charge_eq_two_mul (hP : PolytopeSet P) (hc : CentralAt 0 P) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ (vectorSpan ℝ P)) :
    ∑ᶠ G : {G : Face P // G.rank = k}, charge (G.val : Set E) =
      2 * ∑ᶠ π : AntipodalPairs P k, pairCharge π := by
  have := hP.finite_face
  exact finsum_eq_two_mul_finsum_quotient_of_involutive (antipode_involutive hc)
    (antipode_ne_self hc hk1 hk) (antipodalSetoid_r_iff hc)
    (g := fun G ↦ charge ((G.val : Face P) : Set E)) (funext fun G ↦ charge_neg _)

omit [Module ℝ E] in
private theorem image_sub_zero (P : Set E) : (fun y ↦ y - (0 : E)) '' P = P := by
  simp

/-- A centred centrally symmetric full-dimensional five-polytope and its polar both have
dimension `5`, and the polar is a polytope. -/
private theorem finrank_vectorSpan_eq_five (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 ∧ PolytopeSet (polar P) ∧
      finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  refine ⟨?_, hP.polytopeSet_polar h0, ?_⟩
  · rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  · rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]

/-- **The flag form**: `f_{14}(P) - 2 f_{04}(P) = 2r` and
`f_{03}(P) - 2 f_{04}(P) = 2s`, where `r` and `s` are the sums of `pairCharge` over the antipodal
facet pairs of `P` and of `Q = polar P`. -/
theorem CentralAt.flag_charge_eq_two_mul (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    (fl[P, 2, 5] : ℤ) - 2 * fl[P, 1, 5] = 2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π ∧
      (fl[P, 1, 4] : ℤ) - 2 * fl[P, 1, 5] =
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hd, hQ, hdQ⟩ := finrank_vectorSpan_eq_five hP hfull hc h5
  refine ⟨?_, ?_⟩
  · rw [hP.natCard_flag_one_four_sub_eq_finsum]
    exact hc.finsum_charge_eq_two_mul hP (by norm_num) hd.ge
  · have h := hP.natCard_flag_zero_three_sub_eq_finsum_polar h5 (c := 0)
      (by simpa using hc.core_zero hP hfull)
    rw [image_sub_zero] at h
    rw [h]
    exact (centralAt_polar hc).finsum_charge_eq_two_mul hQ (by norm_num) hdQ.ge

/-- **Charge form**: a four-polytope has nonnegative charge,
`f_1 ≥ 2 f_0`. -/
theorem PolytopeSet.charge_nonneg_of_finrank_eq_four {X : Set E} (hX : PolytopeSet X)
    (h : finrank ℝ (vectorSpan ℝ X) = 4) : 0 ≤ charge X := by
  have := hX.finrank_mul_ncard_le_two_mul_natCard
  rw [h] at this
  unfold charge
  omega

/-- The facets of a five-polytope have nonnegative charge, so their charge sum is nonnegative. -/
private theorem finsum_charge_facets_nonneg {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ G : {G : Face X // G.rank = 5}, charge (G.val : Set E) := by
  refine finsum_nonneg fun G ↦ (G.val.isFaceOf.polytopeSet hX).charge_nonneg_of_finrank_eq_four ?_
  have hG5 := G.property
  have hG : (G.val : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff G.val).2 h0
      omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G.val hG
  change finrank ℝ (vectorSpan ℝ (G.val : Set E)) = 4
  omega

/-- **Nonnegativity**: `r ≥ 0` and `s ≥ 0`. -/
theorem CentralAt.finsum_pairCharge_nonneg (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairCharge π ∧
      0 ≤ ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  obtain ⟨hd, hQ, hdQ⟩ := finrank_vectorSpan_eq_five hP hfull hc h5
  have h1 := hc.finsum_charge_eq_two_mul hP (k := 5) (by norm_num) hd.ge
  have h2 := (centralAt_polar hc).finsum_charge_eq_two_mul hQ (k := 5) (by norm_num) hdQ.ge
  have n1 := finsum_charge_facets_nonneg hP
  have n2 := finsum_charge_facets_nonneg hQ
  omega

/-! ### The slack budget -/

/-- **The slack budget**: for a centred centrally
symmetric five-polytope, `2r + 2s + V + 6q = 378 - 9N` in `ℤ`, where `r` and `s` are the pair sums
of `CentralAt.flag_charge_eq_two_mul`, `V` is the polygon defect, `q = (243 - s(P)) / 4` and
`N = f_0 + f_4`. It combines `three_mul_excess_slack`, `CentralAt.excess_eq_deficit` and the
factor of two. -/
theorem CentralAt.slack_budget (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    2 * (∑ᶠ π : AntipodalPairs P 5, pairCharge π) +
        2 * (∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π) +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        6 * ((243 - (faceCount P : ℤ)) / 4) =
      378 - 9 * ((f[P, 1] : ℤ) + f[P, 5]) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hS := hP.three_mul_excess_slack h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  rw [image_sub_zero] at hS
  obtain ⟨-, hE⟩ := hc.excess_eq_deficit hP hfull h5
  obtain ⟨h1, h2⟩ := hc.flag_charge_eq_two_mul hP hfull h5
  rw [h1, h2] at hS
  linarith

end KalaiD5
