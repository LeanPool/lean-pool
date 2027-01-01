/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyStress
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.LocalGeometry.SevenVertexMoments
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections

/-!
# No positive ridge, and `u = e`, on the saturated `(16, 20)` shore

Let `X` be as in (S): a full-dimensional polytope centred at `0` in a five-dimensional space, with
sixteen vertices, twenty facets, `x(X) = 36`, `x(X°) = 24`, and no full facet of type `Δ₃ × Δ₁` or
a pyramid. The notation is that of `SixteenTwentyStress.lean`: `k = incidenceSurplus X`,
`τ = toricTau X`, `Y = X°`, and at a node `π = {F, -F}` the values `v, u, e, g` of `F`;
`B = Σ v = 18 + k`, `S = Σ e = 12`, `U_X = Σ u`, `G_X = Σ g = τ - k`, and `H` is the number of high
nodes (`u ≥ 2`). A ridge `R` of `X` (a face of rank `4`) is *positive* if its moment
`θ(R) = f₂(R) - f₀(R)` is positive, written
`(extremePoints ℝ R).ncard < Nat.card {C : Face R // C.rank = 3}`; `θ(R)` depends only on the set
`R`. `CentralAt.toricTau_eq_two_of_sixteen_twenty` gives `τ = 2`, `k ≥ 1` and `H ≤ 2`.

`CentralAt.charge_eq_facetSurplus_of_sixteen_twenty`: `k = 2`, `τ(Y) = 2`, and `u = e` at every
facet.

(a) No ridge is positive (`natCard_twoFaces_le_ncard`).
* A facet containing a positive ridge is high (`two_le_charge_of_pos`): at `u = 0` it is a simplex,
  whose facets have four vertices (seven vertex moments (a)); at `u = 1` use
  seven vertex moments (b).
* Two distinct positive ridges of a facet `J` that meet give three distinct high nodes `{±J}`,
  `{±G}`, `{±G'}`, with `G`, `G'` their ridge neighbours (ridge neighbours), against `H ≤ 2`
  (`false_of_two_pos`).
* The excess budget (`exists_endpoint`): at every node `ψ = 2 e - v - g ≥ 0`, and `ψ ≥ 2` at a high
  node, with equality only if `v = e = g + 2` (`facet_arith`); and `Σ ψ = 2 S - B - G_X = 4`. A
  positive ridge `K₀` lies in two facets `N₁`, `N₂` of two different high nodes
  (ridge neighbours (a), rig in cs (b)), so both have `v = e = g + 2`; as
  `G_X = 2 - k ≤ 1`, one of them, `J`, has `g = 0`, so `e_J = 2` and `f₀(J) = 7`. This uses the
  node-wise bound `ψ ≥ 0` in place of a count of simplex nodes.
* The endpoint (`false_of_endpoint`): if `J` is a pyramid, `u_J = e_J = 2` and
  seven vertex moments (c) gives `θ(K₀) = 0`; otherwise seven vertex moments (d) gives
  two triangular-bipyramid facets of `J`, positive ridges on five of the seven vertices, which meet.

(b) By (a) and `Δ(F) = 2 u - v - e - g` (ridge moment eight (a)), `2 u ≤ v + e + g`, so
`u ≤ e` at every facet (`charge_le_facetSurplus`). Summing, `U_X ≤ S = 12`, and the ledger
`4 U_X = 52 + 2 τ(Y) - 4 k` with `k ≤ τ(Y)`, `k ≤ τ = 2` gives `k = 2`, `τ(Y) = 2` and `U_X = S`,
hence `u = e` everywhere.

All arithmetic is in `ℤ`. No hypothesis supplies `k`, `τ(Y)`, a moment or the conclusion.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Integer facts -/

/-- **The facet arithmetic.** At a facet with the clauses of sixteen twenty nodes (c) (vertex
surplus `v`, charge `u`, facet surplus `e`, stress `g`): `ψ = 2 e - v - g ≥ 0`; at a high facet
(`u ≥ 2`), `v ≤ e` and `g + 2 ≤ e`; and `2 u ≤ v + e + g` implies `u ≤ e`. At a high facet,
`e ≥ g + 2` is the core of the node arithmetic of sixteen twenty stress: at `v = 1` by polar
packing; at `v = 2` by polar packing if `u ≥ 3`, and if `u = 2` by `4 g ≤ 2 u + v² - 3 v` and
ridge packing; at `v = 3` by polar packing if `u ≥ 5`, and if `u ∈ {3, 4}` since `g ≤ 1` and
`e ≥ 3`. Then `2 u ≤ v + e + g ≤ 3 + 2 e - 2` gives `u ≤ e`. -/
private theorem facet_arith {v u e g : ℤ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) (hu0 : 0 ≤ u) (he0 : 0 ≤ e)
    (hg0 : 0 ≤ g) (hb : 4 * g ≤ 2 * u + v * v - 3 * v) (hr : 2 * g + 2 * u ≤ e * (e + 1))
    (hp : 2 * (g + u + v - e) ≤ v * (v + 1)) (hvu : v = 0 ↔ u = 0)
    (hz : v = 0 → e = 0 ∧ g = 0) (h1 : u = 1 → e = 1 ∧ g = 0 ∧ 1 ≤ v ∧ v ≤ 2)
    (h2 : 2 ≤ u → 1 ≤ v ∧ (u = 4 → g ≤ 1)) (h3 : v = 3 → 3 ≤ u ∧ 3 ≤ e) :
    0 ≤ 2 * e - v - g ∧ (2 ≤ u → v ≤ e ∧ g + 2 ≤ e) ∧ (2 * u ≤ v + e + g → u ≤ e) := by
  rcases lt_or_ge u 2 with hu | hu
  · rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · obtain rfl : v = 0 := hvu.2 rfl
      obtain ⟨rfl, rfl⟩ := hz rfl
      norm_num
    · obtain ⟨rfl, rfl, hv1, hv2⟩ := h1 rfl
      omega
  · obtain ⟨hv1, h4⟩ := h2 hu
    have he2 : 2 ≤ e := by nlinarith
    have hhigh : v ≤ e ∧ g + 2 ≤ e := by
      interval_cases v
      · omega
      · omega
      · obtain ⟨hu3, he3⟩ := h3 rfl
        omega
    exact ⟨by omega, fun _ ↦ hhigh, fun _ ↦ by omega⟩

/-! ### Facets, ridges and nodes -/

section Facets

variable [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
  (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
  (h64 : fv X 2 < 64)
  (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
  (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
include hX hfull hc h5 h16 h64 hA hpyr

/-- `facet_arith` at a facet of `X`, with `g ≥ 0`. -/
private theorem facet_bounds {F : Face X} (hF : F.rank = 5) :
    0 ≤ 2 * facetSurplus (F : Set E) - vertexSurplus (F : Set E) - toricG2 (F : Set E) ∧
      (2 ≤ charge (F : Set E) → vertexSurplus (F : Set E) ≤ facetSurplus (F : Set E) ∧
        toricG2 (F : Set E) + 2 ≤ facetSurplus (F : Set E)) ∧
      (2 * charge (F : Set E) ≤
          vertexSurplus (F : Set E) + facetSurplus (F : Set E) + toricG2 (F : Set E) →
        charge (F : Set E) ≤ facetSurplus (F : Set E)) ∧
      0 ≤ toricG2 (F : Set E) := by
  obtain ⟨hv0, hv3, hu0, he0, hg0, -, -, hb, hr, hp, hvu, hz, h1, h2, -, h3⟩ :=
    hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hF
  obtain ⟨n1, n2, n3⟩ := facet_arith hv0 hv3 hu0 he0 hg0 hb hr hp hvu
    (fun h ↦ ⟨(hz h).1, (hz h).2.1⟩) (fun h ↦ ⟨(h1 h).1, (h1 h).2.1, (h1 h).2.2.2⟩)
    (fun h ↦ ⟨(h2 h).1, (h2 h).2.2.2⟩) h3
  exact ⟨n1, n2, n3, hg0⟩

/-- **Where positive ridges lie.** A facet `F` containing a ridge `R` with `θ(R) > 0` is high. At
`u = 0`, `v = 0`: `F` has five vertices, so `f₀(R) < 5`, against seven vertex moments (a). At
`u = 1`, seven vertex moments (b) gives `θ(R) ≤ 0`. -/
private theorem two_le_charge_of_pos {F R : Face X} (hF : F.rank = 5) (hR : R.rank = 4)
    (hRF : R ≤ F)
    (hθ : (extremePoints ℝ (R : Set E)).ncard < Nat.card {C : Face (R : Set E) // C.rank = 3}) :
    2 ≤ charge (F : Set E) := by
  obtain ⟨-, hv3, hu0, -, -, -, -, -, -, -, hvu, -⟩ :=
    hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hF
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  let R' : Face (F : Set E) := ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩
  have hR' : R'.rank = 4 := hR
  by_contra hlt
  rcases (by omega : charge (F : Set E) = 0 ∨ charge (F : Set E) = 1) with hu | hu
  · have hv := hvu.2 hu
    have hlt5 : (extremePoints ℝ (R : Set E)).ncard < (extremePoints ℝ (F : Set E)).ncard :=
      hFp.ncard_extremePoints_facet_lt h4 hR'
    have h5R : 5 ≤ (extremePoints ℝ (R : Set E)).ncard :=
      (R.isFaceOf.polytopeSet hX).five_le_ncard_of_ncard_lt_natCard_twoFaces
      (R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR) hθ
    simp only [vertexSurplus] at hv
    omega
  · have : Nat.card {C : Face (R : Set E) // C.rank = 3} ≤ (extremePoints ℝ (R : Set E)).ncard :=
      (hFp.natCard_twoFaces_le_ncard_of_charge_eq_one h4 hu hv3 hR').1
    omega

/-- **At most one positive ridge per facet, among ridges that meet.** If two distinct ridges `R`,
`R'` of a facet `J` meet and both have `θ > 0`, their ridge neighbours `G`, `G'` are high
(`two_le_charge_of_pos`), and `{±J}`, `{±G}`, `{±G'}` are three distinct high nodes
(`CentralAt.ridge_neighbour_ne`, `CentralAt.ridge_neighbour_ne_neg`), against `H ≤ 2`. -/
private theorem false_of_two_pos
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) {J R R' : Face X}
    (hJ : J.rank = 5) (hR : R.rank = 4) (hR' : R'.rank = 4) (hRJ : R ≤ J) (hR'J : R' ≤ J)
    (hRR' : R ≠ R') (hmeet : ((R : Set E) ∩ R').Nonempty)
    (hθ : (extremePoints ℝ (R : Set E)).ncard < Nat.card {C : Face (R : Set E) // C.rank = 3})
    (hθ' : (extremePoints ℝ (R' : Set E)).ncard <
      Nat.card {C : Face (R' : Set E) // C.rank = 3}) :
    False := by
  classical
  have hd : 2 ≤ finrank ℝ E := by omega
  have hJE : J.rank = finrank ℝ E := hJ.trans h5.symm
  obtain ⟨G, ⟨hG, hRG, hGJ⟩, -⟩ :=
    CentralAt.existsUnique_ridge_neighbour hX hfull hd hJE (by omega) hRJ
  obtain ⟨G', ⟨hG', hR'G', hG'J⟩, -⟩ :=
    CentralAt.existsUnique_ridge_neighbour hX hfull hd hJE (by omega) hR'J
  obtain ⟨hne, hneg⟩ := hc.ridge_neighbour_ne hX hfull hJE hG hG' (by omega) (by omega) hRR'
    hmeet hRJ hR'J hRG hR'G' hGJ hG'J
  have hGJ' := hc.ridge_neighbour_ne_neg hfull hd hJE (by omega) hRJ hRG
  have hG'J' := hc.ridge_neighbour_ne_neg hfull hd hJE (by omega) hR'J hR'G'
  have hG5 : G.rank = 5 := hG.trans h5
  have hG'5 : G'.rank = 5 := hG'.trans h5
  have hu := two_le_charge_of_pos hX hfull hc h5 h16 h64 hA hpyr hJ hR hRJ hθ
  have huG := two_le_charge_of_pos hX hfull hc h5 h16 h64 hA hpyr hG5 hR hRG hθ
  have huG' := two_le_charge_of_pos hX hfull hc h5 h16 h64 hA hpyr hG'5 hR' hR'G' hθ'
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := Fintype.ofFinite _
  let a : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := ⟨Quotient.mk _ ⟨J, hJ⟩, hu⟩
  let b : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := ⟨Quotient.mk _ ⟨G, hG5⟩, huG⟩
  let c : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := ⟨Quotient.mk _ ⟨G', hG'5⟩, huG'⟩
  have hab : a ≠ b := fun h ↦ by
    rcases Quotient.exact (congrArg Subtype.val h) with h | h
    · exact hGJ (SetLike.coe_injective h)
    · exact hGJ' h
  have hac : a ≠ c := fun h ↦ by
    rcases Quotient.exact (congrArg Subtype.val h) with h | h
    · exact hG'J (SetLike.coe_injective h)
    · exact hG'J' h
  have hbc : b ≠ c := fun h ↦ by
    rcases Quotient.exact (congrArg Subtype.val h) with h | h
    · exact hne h.symm
    · exact hneg (by
        change (G' : Set E) = -(G : Set E) at h
        rw [h, neg_neg])
  have h3 : ({a, b, c} : Finset {π : AntipodalPairs X 5 // 2 ≤ pairCharge π}).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hle := Finset.card_le_univ ({a, b, c} : Finset {π : AntipodalPairs X 5 // 2 ≤ pairCharge π})
  rw [Nat.card_eq_fintype_card] at hH
  omega

/-- **The excess budget.** If `N₁`, `N₂` are high facets of two different nodes, one of them has
`v = 2` and `e = 2`. At every node `ψ = 2 e - v - g ≥ 0`, with `ψ ≥ 2` at a high node
(`facet_bounds`), and `Σ ψ = 2 S - B - G_X = 24 - (18 + k) - (2 - k) = 4`; so both nodes have
`ψ = 2`, that is `v = e = g + 2`. As `G_X = 2 - k ≤ 1`, one of them has `g = 0`. -/
private theorem exists_endpoint
    (hB : ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
      18 + incidenceSurplus X)
    (hS : ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 12)
    (hGX : ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      toricTau X - incidenceSurplus X)
    (hτ : toricTau X = 2) (hk1 : 1 ≤ incidenceSurplus X) {N₁ N₂ : Face X} (h1 : N₁.rank = 5)
    (h2 : N₂.rank = 5) (hu1 : 2 ≤ charge (N₁ : Set E)) (hu2 : 2 ≤ charge (N₂ : Set E))
    (hne : Quotient.mk (antipodalSetoid X 5) ⟨N₁, h1⟩ ≠ Quotient.mk _ ⟨N₂, h2⟩) :
    ∃ J : Face X, (J = N₁ ∨ J = N₂) ∧ vertexSurplus (J : Set E) = 2 ∧
      facetSurplus (J : Set E) = 2 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hψ : ∀ π : AntipodalPairs X 5, 0 ≤ 2 * pairLift facetSurplus facetSurplus_neg π -
      pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π ∧
      0 ≤ pairLift toricG2 toricG2_neg π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨h0, -, -, hg⟩ := facet_bounds hX hfull hc h5 h16 h64 hA hpyr G.property
      exact ⟨h0, hg⟩
  rw [finsum_eq_sum_of_fintype] at hB hS hGX
  have hsum : ∑ π : AntipodalPairs X 5, (2 * pairLift facetSurplus facetSurplus_neg π -
      pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π) = 4 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hB, hS, hGX, hτ]
    ring
  have hp1 := Finset.add_le_sum (fun π _ ↦ (hψ π).1) (Finset.mem_univ _) (Finset.mem_univ _) hne
  have hp2 := Finset.add_le_sum (fun π _ ↦ (hψ π).2) (Finset.mem_univ _) (Finset.mem_univ _) hne
  rw [hsum] at hp1
  rw [hGX, hτ] at hp2
  simp only [pairLift_mk] at hp1 hp2
  obtain ⟨-, hh1, -, hg1⟩ := facet_bounds hX hfull hc h5 h16 h64 hA hpyr h1
  obtain ⟨-, hh2, -, hg2⟩ := facet_bounds hX hfull hc h5 h16 h64 hA hpyr h2
  obtain ⟨hv1, he1⟩ := hh1 hu1
  obtain ⟨hv2, he2⟩ := hh2 hu2
  rcases (by omega : toricG2 (N₁ : Set E) = 0 ∨ toricG2 (N₂ : Set E) = 0) with h | h
  · exact ⟨N₁, Or.inl rfl, by omega, by omega⟩
  · exact ⟨N₂, Or.inr rfl, by omega, by omega⟩

/-- **The endpoint.** A facet `J` with `v = e = 2` (so `f₀(J) = 7`) contains no positive ridge.
If `J` is a pyramid, `u_J = e_J = 2` and seven vertex moments (c) gives `θ = 0` at every
facet of `J`. Otherwise seven vertex moments (d) gives two triangular-bipyramid facets of
`J`; they are positive ridges on five of the seven vertices of `J`, so they meet, against
`false_of_two_pos`. -/
private theorem false_of_endpoint
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) {J R : Face X}
    (hJ : J.rank = 5) (hv : vertexSurplus (J : Set E) = 2) (he : facetSurplus (J : Set E) = 2)
    (hR : R.rank = 4) (hRJ : R ≤ J)
    (hθ : (extremePoints ℝ (R : Set E)).ncard < Nat.card {C : Face (R : Set E) // C.rank = 3}) :
    False := by
  have hJp : PolytopeSet (J : Set E) := J.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (J : Set E)) = 4 :=
    J.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hJ
  have h7 : (extremePoints ℝ (J : Set E)).ncard = 7 := by
    simp only [vertexSurplus] at hv
    omega
  by_cases hp : ∃ (B : Set E) (a : E), IsPyramid (J : Set E) B a
  · obtain ⟨B, a, h⟩ := hp
    have : Nat.card {C : Face (R : Set E) // C.rank = 3} = (extremePoints ℝ (R : Set E)).ncard :=
      h.natCard_twoFaces_eq_ncard_of_charge_eq_two h4 h7
        ((h.charge_eq_facetSurplus h4).trans he) (K := ⟨R, R.isFaceOf.of_subset J.isFaceOf hRJ⟩)
        hR
    omega
  · push Not at hp
    obtain ⟨-, -, hη⟩ := hJp.natCard_bipyramids_eq_two_of_seven h4 h7 hp he
    have hη' : Nat.card {K : Face (J : Set E) // K.rank = 4 ∧
        (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} = 2 := by
      exact_mod_cast hη
    obtain ⟨⟨K₁, hK₁, h51, h61⟩, ⟨K₂, hK₂, h52, h62⟩, hne, -⟩ := Nat.card_eq_two_iff.1 hη'
    have hsub : ∀ K : Face (J : Set E),
        extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (J : Set E) := fun K ↦
      K.isFaceOf.isExtreme.extremePoints_subset_extremePoints
    have hfin : ∀ K : Face (J : Set E), (extremePoints ℝ (K : Set E)).Finite := fun K ↦
      (K.isFaceOf.polytopeSet hJp).extremePoints_finite
    have hmeet : ((K₁ : Set E) ∩ K₂).Nonempty := by
      by_contra hdis
      have hd : Disjoint (extremePoints ℝ (K₁ : Set E)) (extremePoints ℝ (K₂ : Set E)) :=
        Set.disjoint_left.2 fun x hx1 hx2 ↦
          hdis ⟨x, extremePoints_subset hx1, extremePoints_subset hx2⟩
      have hu := Set.ncard_union_eq hd (hfin K₁) (hfin K₂)
      have hle := Set.ncard_le_ncard (Set.union_subset (hsub K₁) (hsub K₂))
        hJp.extremePoints_finite
      omega
    refine false_of_two_pos hX hfull hc h5 h16 h64 hA hpyr hH (R := J.ofFace K₁)
      (R' := J.ofFace K₂) hJ hK₁ hK₂ K₁.isFaceOf.isExtreme.subset K₂.isFaceOf.isExtreme.subset
      (fun h ↦ hne (Subtype.ext (Face.ofFace_injective J h))) hmeet ?_ ?_
    · change (extremePoints ℝ (K₁ : Set E)).ncard < Nat.card {C : Face (K₁ : Set E) // C.rank = 3}
      omega
    · change (extremePoints ℝ (K₂ : Set E)).ncard < Nat.card {C : Face (K₂ : Set E) // C.rank = 3}
      omega

/-- **(a) No ridge of `X` is positive.** A positive ridge `R` of a facet `F` lies in a second facet
`G`, its ridge neighbour; `F` and `G` are high (`two_le_charge_of_pos`) and lie in different nodes
(`G ≠ F`, and `G ≠ -F` as `R ⊆ F ∩ G`). The budget gives an endpoint `J ∈ {F, G}` with `v = e = 2`,
and `false_of_endpoint` excludes it. -/
private theorem natCard_twoFaces_le_ncard
    (hB : ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
      18 + incidenceSurplus X)
    (hS : ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 12)
    (hGX : ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      toricTau X - incidenceSurplus X)
    (hτ : toricTau X = 2) (hk1 : 1 ≤ incidenceSurplus X)
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {F R : Face X} (hF : F.rank = 5) (hR : R.rank = 4) (hRF : R ≤ F) :
    Nat.card {C : Face (R : Set E) // C.rank = 3} ≤ (extremePoints ℝ (R : Set E)).ncard := by
  by_contra hθ
  push Not at hθ
  have hd : 2 ≤ finrank ℝ E := by omega
  have hFE : F.rank = finrank ℝ E := hF.trans h5.symm
  obtain ⟨G, ⟨hG, hRG, hGF⟩, -⟩ :=
    CentralAt.existsUnique_ridge_neighbour hX hfull hd hFE (by omega) hRF
  have hG5 : G.rank = 5 := hG.trans h5
  have hGF' := hc.ridge_neighbour_ne_neg hfull hd hFE (by omega) hRF hRG
  have huF := two_le_charge_of_pos hX hfull hc h5 h16 h64 hA hpyr hF hR hRF hθ
  have huG := two_le_charge_of_pos hX hfull hc h5 h16 h64 hA hpyr hG5 hR hRG hθ
  have hne : Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ ≠ Quotient.mk _ ⟨G, hG5⟩ := fun h ↦ by
    rcases Quotient.exact h with h | h
    · exact hGF (SetLike.coe_injective h)
    · exact hGF' h
  obtain ⟨J, hJ, hv, he⟩ :=
    exists_endpoint hX hfull hc h5 h16 h64 hA hpyr hB hS hGX hτ hk1 hF hG5 huF huG hne
  rcases hJ with rfl | rfl
  · exact false_of_endpoint hX hfull hc h5 h16 h64 hA hpyr hH hF hv he hR hRF hθ
  · exact false_of_endpoint hX hfull hc h5 h16 h64 hA hpyr hH hG5 hv he hR hRG hθ

/-- **(b) at one facet.** If no ridge in `F` is positive, the ridge-moment identity
`Δ(F) = 2 u - v - e - g ≤ 0` (ridge moment eight (a)) gives `2 u ≤ v + e + g`, hence
`u ≤ e` (`facet_bounds`). -/
private theorem charge_le_facetSurplus {F : Face X} (hF : F.rank = 5)
    (hθ : ∀ R : Face X, R.rank = 4 → R ≤ F →
      Nat.card {C : Face (R : Set E) // C.rank = 3} ≤ (extremePoints ℝ (R : Set E)).ncard) :
    charge (F : Set E) ≤ facetSurplus (F : Set E) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hΔ := hFp.finsum_natCard_rank_three_sub_ncard_ridges h4
  have := hFp.finite_face
  have : Fintype {S : Face (F : Set E) // S.rank = 4} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hΔ
  have hle : ∑ S : {S : Face (F : Set E) // S.rank = 4},
      ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) -
        (extremePoints ℝ (S : Set E)).ncard) ≤ 0 := by
    refine Finset.sum_nonpos fun S _ ↦ ?_
    have : Nat.card {K : Face (S : Set E) // K.rank = 3} ≤ (extremePoints ℝ (S : Set E)).ncard :=
      hθ (F.ofFace S.val) S.property S.val.isFaceOf.isExtreme.subset
    omega
  obtain ⟨-, -, h3, -⟩ := facet_bounds hX hfull hc h5 h16 h64 hA hpyr hF
  exact h3 (by linarith)

end Facets

/-! ### The lemma -/

/-- **Sixteen twenty moments**: let `X` be a
full-dimensional polytope centred at `0` in a five-dimensional space with sixteen vertices, twenty
facets, `x(X) = 36` and `x(X°) = 24`, no full facet of type `Δ₃ × Δ₁` and no full pyramid facet.
Then `k = 2`, `τ(X°) = 2`, and every facet has charge equal to its facet surplus (`u = e`). The
proof first shows, privately (`natCard_twoFaces_le_ncard`), that no ridge of `X` has positive
moment `f₂ - f₀`; that step (a) is not part of the conclusion. See the module docstring. -/
theorem CentralAt.charge_eq_facetSurplus_of_sixteen_twenty [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 20) (hx : excess X = 36)
    (hy : excess (polar X) = 24)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    incidenceSurplus X = 2 ∧ toricTau (polar X) = 2 ∧
      ∀ F : Face X, F.rank = 5 → charge (F : Set E) = facetSurplus (F : Set E) := by
  obtain ⟨-, h58, -, hB, hS, hU, -, hGX, -, -, hkτ, hkτY, -, -, -⟩ :=
    hc.sixteen_twenty_ledger hX hfull h5 h16 hm hx hy
  have h64 : fv X 2 < 64 := by omega
  obtain ⟨hτ, hk1, hH⟩ := hc.toricTau_eq_two_of_sixteen_twenty hX hfull h5 h16 hm hx hy hA hpyr
  -- (a) and (b) at every facet
  have hue : ∀ F : Face X, F.rank = 5 → charge (F : Set E) ≤ facetSurplus (F : Set E) :=
    fun F hF ↦ charge_le_facetSurplus hX hfull hc h5 h16 h64 hA hpyr hF fun _ hR hRF ↦
      natCard_twoFaces_le_ncard hX hfull hc h5 h16 h64 hA hpyr hB hS hGX hτ hk1 hH hF hR hRF
  -- (b), the sum: `U_X ≤ S = 12`, so `k = 2`, `τ(Y) = 2` and `U_X = S`
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hd : ∀ π : AntipodalPairs X 5,
      0 ≤ pairLift facetSurplus facetSurplus_neg π - pairCharge π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G => exact sub_nonneg.2 (hue G.val G.property)
  have hU' : chargeSum X = ∑ π : AntipodalPairs X 5, pairCharge π := by
    rw [chargeSum, finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_fintype] at hS
  have hsum : ∑ π : AntipodalPairs X 5,
      (pairLift facetSurplus facetSurplus_neg π - pairCharge π) = 12 - chargeSum X := by
    rw [Finset.sum_sub_distrib, hS, hU']
  have h0 := Finset.sum_nonneg fun π (_ : π ∈ Finset.univ) ↦ hd π
  have hk2 : incidenceSurplus X = 2 := by omega
  have hY2 : toricTau (polar X) = 2 := by omega
  refine ⟨hk2, hY2, fun F hF ↦ le_antisymm (hue F hF) ?_⟩
  have hF := Finset.single_le_sum (fun π (_ : π ∈ Finset.univ) ↦ hd π)
    (@Finset.mem_univ (AntipodalPairs X 5) _ (Quotient.mk _ ⟨F, hF⟩))
  rw [hsum] at hF
  simp only [pairCharge_eq_pairLift, pairLift_mk] at hF
  omega

end KalaiD5
