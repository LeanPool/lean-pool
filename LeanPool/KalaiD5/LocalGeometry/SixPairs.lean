/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.Coupling
public import LeanPool.KalaiD5.LocalGeometry.SignedFaces

/-!
# Six pairs with a full-support dependency have at least 96 two-faces

Let `Q ⊆ E` be a full-dimensional polytope with `dim E = 5` and antipodal representatives
`v₁, …, v₆` whose dependency has full support (`J_v = ∅`). Then `f_2(Q) ≥ 96` and `s(Q) ≥ 251`.

* Normalization (`IsAntipodalReps.exists_sign_weights`, from `OneDependenceEdges.lean`): after
  reorienting, the dependency gives weights `0 < c i < 1/2` of sum `1` with the realization
  property, so every signed triple `(A, B)` (`|A| + |B| = 3`, `c(A), c(B) < 1/2`) gives a `2`-face
  (`IsAntipodalReps.card_signedTriples_le_natCard_twoFaces`, `SignedFaces.lean`).
* `ninety_six_le_card_signedTriples`: a finite statement about six weights, no geometry. With `ℓ`
  light pairs (`c i + c j < 1/2`) and `t` light triples there are at least `8ℓ + 2t` signed
  triples: `4ℓ` each of types `(2, 1)` and `(1, 2)`, and `t` each of types `(3, 0)` and `(0, 3)`.
  Let `x` have maximal weight. If a heavy pair avoids `x`, every heavy pair lies in the triangle
  it spans with `x`, so `ℓ ≥ 12`. Otherwise the heavy pairs form a star at `x` with `r` leaves:
  `ℓ = 15 - r`, and if `r ≥ 4` every triple avoiding `x` is light (its complement contains `x`
  and a leaf), so `t ≥ 10` and `8ℓ + 2t ≥ 100`.
* `IsAntipodalReps.ninety_six_le_natCard_twoFaces`, and
  `IsAntipodalReps.two_hundred_fifty_one_le_faceCount` from `s = 2 (f_0 + f_2 + f_4) - 1` and
  `f_0 + f_4 ≥ 30`.

The values `279` and `283` and the characterization
of the equality case `283` are not proved.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Six weights: light pairs and light triples -/

section Weights

variable {c : Fin 6 → ℝ}

/-- A proper subset of the six indices has total weight `< 1`. -/
private theorem sum_lt_one_of_card_lt (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    {S : Finset (Fin 6)} (hS : S.card < 6) : ∑ i ∈ S, c i < 1 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hS)
  calc ∑ i ∈ S, c i < ∑ i, c i :=
        Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ m) hm (hc m)
          fun i _ _ ↦ (hc i).le
    _ = 1 := hs

/-- Two disjoint pairs of indices carry total weight `< 1`. -/
private theorem add_four_lt_one (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1) {a b u w : Fin 6}
    (hab : a ≠ b) (hau : a ≠ u) (haw : a ≠ w) (hbu : b ≠ u) (hbw : b ≠ w) (huw : u ≠ w) :
    c a + c b + (c u + c w) < 1 := by
  have := sum_lt_one_of_card_lt hc hs (S := {a, b, u, w})
    (lt_of_le_of_lt Finset.card_le_four (by norm_num))
  rwa [Finset.sum_insert (by simp [hab, hau, haw]), Finset.sum_insert (by simp [hbu, hbw]),
    Finset.sum_pair huw, ← add_assoc] at this

/-- A pair and a disjoint triple carry total weight `< 1`. -/
private theorem add_add_sum_lt_one (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    {T : Finset (Fin 6)} (hT : T.card = 3) {a b : Fin 6} (hab : a ≠ b) (ha : a ∉ T)
    (hb : b ∉ T) : c a + c b + ∑ i ∈ T, c i < 1 := by
  have hS : (insert a (insert b T)).card < 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb, hT]
    norm_num
  have := sum_lt_one_of_card_lt hc hs hS
  rwa [Finset.sum_insert (by simp [hab, ha]), Finset.sum_insert hb, ← add_assoc] at this

/-- The triangle case: let `x` have maximal weight and let `{y, z}` be a heavy pair avoiding `x`.
Then every pair `{a, b}` with `a ∉ {x, y, z}` is light: otherwise it would be disjoint from one
of the heavy pairs `{y, z}`, `{x, y}`, `{x, z}`. -/
private theorem add_lt_half_of_triangle (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    {x y z a b : Fin 6} (hyx : c y ≤ c x) (hzx : c z ≤ c x) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hyz2 : 1 / 2 ≤ c y + c z) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hab : a ≠ b) : c a + c b < 1 / 2 := by
  by_contra hge
  push Not at hge
  rcases eq_or_ne b x with rfl | hbx
  · linarith [add_four_lt_one hc hs hab hay haz hxy hxz hyz]
  rcases eq_or_ne b y with rfl | hby
  · linarith [add_four_lt_one hc hs hab hax haz hxy.symm hyz hxz]
  rcases eq_or_ne b z with rfl | hbz
  · linarith [add_four_lt_one hc hs hab hax hay hxz.symm hyz.symm hxy]
  linarith [add_four_lt_one hc hs hab hay haz hby hbz hyz]

/-- The light pairs of `c`: the `2`-subsets of weight `< 1/2`. -/
private noncomputable def lightPairs (c : Fin 6 → ℝ) : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 2).filter fun p ↦ ∑ i ∈ p, c i < 1 / 2

/-- The light triples of `c`: the `3`-subsets of weight `< 1/2`. -/
private noncomputable def lightTriples (c : Fin 6 → ℝ) : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter fun T ↦ ∑ i ∈ T, c i < 1 / 2

private theorem card_powersetCard_two_univ :
    (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))).card = 15 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The count of light pairs and triples: `8ℓ + 2t ≥ 96`. -/
private theorem ninety_six_le_eight_mul_add (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1) :
    96 ≤ 8 * (lightPairs c).card + 2 * (lightTriples c).card := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hmax : ∀ y, c y ≤ c x := fun y ↦ hx y (Finset.mem_univ y)
  by_cases hA : ∃ y z, y ≠ z ∧ x ≠ y ∧ x ≠ z ∧ 1 / 2 ≤ c y + c z
  · -- A heavy pair `{y, z}` avoids `x`: every pair outside the triangle `{x, y, z}` is light.
    obtain ⟨y, z, hyz, hxy, hxz, hyz2⟩ := hA
    have hsub : Finset.univ.powersetCard 2 \ ({x, y, z} : Finset (Fin 6)).powersetCard 2 ⊆
        lightPairs c := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      obtain ⟨⟨-, hp2⟩, hpn⟩ := hp
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hp2⟩, ?_⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp2
      rw [Finset.sum_pair hab]
      have hout : a ∉ ({x, y, z} : Finset (Fin 6)) ∨ b ∉ ({x, y, z} : Finset (Fin 6)) := by
        by_contra hin
        push Not at hin
        exact hpn ⟨Finset.insert_subset_iff.2 ⟨hin.1, Finset.singleton_subset_iff.2 hin.2⟩, hp2⟩
      rcases hout with ha | hb
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        exact add_lt_half_of_triangle hc hs (hmax y) (hmax z) hxy hxz hyz hyz2 ha.1 ha.2.1
          ha.2.2 hab
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        rw [add_comm]
        exact add_lt_half_of_triangle hc hs (hmax y) (hmax z) hxy hxz hyz hyz2 hb.1 hb.2.1
          hb.2.2 hab.symm
    have h3 : (({x, y, z} : Finset (Fin 6)).powersetCard 2).card = 3 := by
      rw [Finset.card_powersetCard, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_pair hyz]
      rfl
    have hle := Finset.card_le_card hsub
    have hsd := Finset.card_le_card_sdiff_add_card (s := Finset.univ.powersetCard 2)
      (t := ({x, y, z} : Finset (Fin 6)).powersetCard 2)
    rw [card_powersetCard_two_univ, h3] at hsd
    omega
  · -- Every heavy pair contains `x`: the heavy pairs form a star at `x` with leaves `Y`.
    push Not at hA
    set Y : Finset (Fin 6) := (Finset.univ.erase x).filter fun y ↦ 1 / 2 ≤ c x + c y with hY
    have hsub : Finset.univ.powersetCard 2 \ Y.image (fun y ↦ ({x, y} : Finset (Fin 6))) ⊆
        lightPairs c := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hp
      obtain ⟨⟨-, hp2⟩, hpn⟩ := hp
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hp2⟩, ?_⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp2
      rw [Finset.sum_pair hab]
      rcases eq_or_ne a x with rfl | hax
      · by_contra hge
        exact hpn (Finset.mem_image.2 ⟨b, Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩, not_lt.1 hge⟩, rfl⟩)
      rcases eq_or_ne b x with rfl | hbx
      · by_contra hge
        exact hpn (Finset.mem_image.2 ⟨a, Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩, by rw [add_comm]; exact not_lt.1 hge⟩,
          Finset.pair_comm _ _⟩)
      exact hA a b hab (Ne.symm hax) (Ne.symm hbx)
    have hl : 15 ≤ (lightPairs c).card + Y.card := by
      have hsd := Finset.card_le_card_sdiff_add_card (s := Finset.univ.powersetCard 2)
        (t := Y.image fun y ↦ ({x, y} : Finset (Fin 6)))
      rw [card_powersetCard_two_univ] at hsd
      have := Finset.card_le_card hsub
      have := Finset.card_image_le (s := Y) (f := fun y ↦ ({x, y} : Finset (Fin 6)))
      omega
    have hY5 : Y.card ≤ 5 := by
      have := Finset.card_filter_le (Finset.univ.erase x) fun y ↦ 1 / 2 ≤ c x + c y
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at this
      omega
    by_cases hY3 : Y.card ≤ 3
    · omega
    -- At least four leaves: every triple avoiding `x` misses a leaf, so it is light.
    have hT : (Finset.univ.erase x).powersetCard 3 ⊆ lightTriples c := by
      intro T hT
      obtain ⟨hTx, hT3⟩ := Finset.mem_powersetCard.1 hT
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT3⟩, ?_⟩
      have hxT : x ∉ T := fun hx ↦ (Finset.mem_erase.1 (hTx hx)).1 rfl
      obtain ⟨y, hyY, hyT⟩ : ∃ y ∈ Y, y ∉ T := by
        by_contra hall
        push Not at hall
        exact hY3 (hT3 ▸ Finset.card_le_card hall)
      obtain ⟨hyx, hy2⟩ := Finset.mem_filter.1 hyY
      have := add_add_sum_lt_one hc hs hT3 (Finset.mem_erase.1 hyx).1.symm hxT hyT
      linarith
    have hT10 : ((Finset.univ.erase x).powersetCard 3).card = 10 := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      rfl
    have := Finset.card_le_card hT
    omega

/-- The signed triples of types `(2, 1)`, `(1, 2)`, `(3, 0)` and `(0, 3)` built from light pairs
and light triples: there are at least `8ℓ + 2t` signed triples. -/
private theorem eight_mul_add_le_card_signedTriples (hlt : ∀ i, c i < 1 / 2) :
    8 * (lightPairs c).card + 2 * (lightTriples c).card ≤ (signedTriples c).card := by
  set P := (lightPairs c).sigma fun p ↦ pᶜ with hPdef
  have hPcard : P.card = 4 * (lightPairs c).card := by
    rw [hPdef, Finset.card_sigma, Finset.sum_congr rfl (g := fun _ ↦ 4) fun p hp ↦ ?_,
      Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hp).1).2]
  set I1 := P.image fun q ↦ (q.1, ({q.2} : Finset (Fin 6))) with hI1
  set I2 := P.image fun q ↦ (({q.2} : Finset (Fin 6)), q.1) with hI2
  set I3 := (lightTriples c).image fun T ↦ (T, (∅ : Finset (Fin 6))) with hI3
  set I4 := (lightTriples c).image fun T ↦ ((∅ : Finset (Fin 6)), T) with hI4
  have hc1 : I1.card = 4 * (lightPairs c).card := by
    rw [hI1, Finset.card_image_of_injective, hPcard]
    rintro ⟨p, k⟩ ⟨p', k'⟩ hpk
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hpk
    obtain ⟨rfl, rfl⟩ := hpk
    rfl
  have hc2 : I2.card = 4 * (lightPairs c).card := by
    rw [hI2, Finset.card_image_of_injective, hPcard]
    rintro ⟨p, k⟩ ⟨p', k'⟩ hpk
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hpk
    obtain ⟨rfl, rfl⟩ := hpk
    rfl
  have hc3 : I3.card = (lightTriples c).card :=
    Finset.card_image_of_injective _ fun T T' h ↦ (Prod.mk.injEq _ _ _ _ ▸ h).1
  have hc4 : I4.card = (lightTriples c).card :=
    Finset.card_image_of_injective _ fun T T' h ↦ (Prod.mk.injEq _ _ _ _ ▸ h).2
  have hpair : ∀ q ∈ P, q.1.card = 2 ∧ q.2 ∉ q.1 ∧ ∑ i ∈ q.1, c i < 1 / 2 := fun q hq ↦ by
    obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.1 hq
    obtain ⟨hq1', hq1''⟩ := Finset.mem_filter.1 hq1
    exact ⟨(Finset.mem_powersetCard.1 hq1').2, Finset.mem_compl.1 hq2, hq1''⟩
  have htriple : ∀ T ∈ lightTriples c, T.card = 3 ∧ ∑ i ∈ T, c i < 1 / 2 := fun T hT ↦ by
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    exact ⟨(Finset.mem_powersetCard.1 hT1).2, hT2⟩
  have hfst1 : ∀ q ∈ I1, q.1.card = 2 := by
    rintro _ hq
    obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hq
    exact (hpair q hqP).1
  have hfst2 : ∀ q ∈ I2, q.1.card = 1 := by
    rintro _ hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.card_singleton _
  have hfst3 : ∀ q ∈ I3, q.1.card = 3 := by
    rintro _ hq
    obtain ⟨T, hTL, rfl⟩ := Finset.mem_image.1 hq
    exact (htriple T hTL).1
  have hfst4 : ∀ q ∈ I4, q.1.card = 0 := by
    rintro _ hq
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.card_empty
  have hd : ∀ (s t : Finset (Finset (Fin 6) × Finset (Fin 6))) (m n : ℕ), m ≠ n →
      (∀ q ∈ s, q.1.card = m) → (∀ q ∈ t, q.1.card = n) → Disjoint s t :=
    fun s t m n hmn hs ht ↦ Finset.disjoint_left.2 fun q hqs hqt ↦
      hmn ((hs q hqs).symm.trans (ht q hqt))
  have hU : (I1 ∪ I2 ∪ I3 ∪ I4).card = I1.card + I2.card + I3.card + I4.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · exact hd _ _ 2 1 (by norm_num) hfst1 hfst2
    · exact Finset.disjoint_union_left.2 ⟨hd _ _ 2 3 (by norm_num) hfst1 hfst3,
        hd _ _ 1 3 (by norm_num) hfst2 hfst3⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hd _ _ 2 0 (by norm_num) hfst1 hfst4, hd _ _ 1 0 (by norm_num) hfst2 hfst4⟩,
        hd _ _ 3 0 (by norm_num) hfst3 hfst4⟩
  have hsub : I1 ∪ I2 ∪ I3 ∪ I4 ⊆ signedTriples c := by
    intro q hq
    simp only [Finset.mem_union] at hq
    rw [mem_signedTriples]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h2, hk, hl⟩ := hpair q hqP
      exact ⟨Finset.disjoint_singleton_right.2 hk, by rw [h2, Finset.card_singleton],
        hl, by rw [Finset.sum_singleton]; exact hlt _⟩
    · obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h2, hk, hl⟩ := hpair q hqP
      exact ⟨Finset.disjoint_singleton_left.2 hk, by rw [h2, Finset.card_singleton],
        by rw [Finset.sum_singleton]; exact hlt _, hl⟩
    · obtain ⟨T, hTL, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h3, hl⟩ := htriple T hTL
      exact ⟨Finset.disjoint_empty_right _, by rw [h3, Finset.card_empty], hl,
        by rw [Finset.sum_empty]; norm_num⟩
    · obtain ⟨T, hTL, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h3, hl⟩ := htriple T hTL
      exact ⟨Finset.disjoint_empty_left _, by rw [h3, Finset.card_empty],
        by rw [Finset.sum_empty]; norm_num, hl⟩
  have := Finset.card_le_card hsub
  omega

end Weights

/-- Six positive weights of sum `1`, each `< 1/2`, have at least
`96` signed triples `(A, B)` (disjoint, `|A| + |B| = 3`, `c(A), c(B) < 1/2`). A finite statement,
no geometry. -/
theorem ninety_six_le_card_signedTriples {c : Fin 6 → ℝ} (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = 1) (hlt : ∀ i, c i < 1 / 2) : 96 ≤ (signedTriples c).card :=
  (ninety_six_le_eight_mul_add hc hs).trans (eight_mul_add_le_card_signedTriples hlt)

/-! ### The geometric statements -/

namespace IsAntipodalReps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E}

/-- A full-dimensional polytope `Q` in a `5`-dimensional space
with antipodal representatives `v₁, …, v₆` whose dependency has full support (`J_v = ∅`) has at
least `96` faces of rank `3` (`2`-faces). -/
theorem ninety_six_le_natCard_twoFaces {v : Fin 6 → E} (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    (hJ : CubeSection.coordSet v = ∅) : 96 ≤ Nat.card {K : Face Q // K.rank = 3} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨ε, hε, c, hpos, hs, hlt, hreal⟩ :=
    h.exists_sign_weights hQ hfull (by rw [h5, Fintype.card_fin]) hJ
  exact (ninety_six_le_card_signedTriples hpos hs hlt).trans
    ((h.signFlip hε).card_signedTriples_le_natCard_twoFaces hQ hs hreal)

/-- Under the hypotheses of `ninety_six_le_natCard_twoFaces`,
`s(Q) ≥ 251`. By `s(Q) = 2 (f_0 + f_2 + f_4) - 1`, `f_2 ≥ 96`, and
`f_0 + f_4 ≥ 30` (by the lower bound on vertex and ridge counts; `Q` is centred by
`IsAntipodalReps.centralAt`). -/
theorem two_hundred_fifty_one_le_faceCount {v : Fin 6 → E} (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    (hJ : CubeSection.coordSet v = ∅) : 251 ≤ faceCount Q := by
  have h2 := h.ninety_six_le_natCard_twoFaces hQ hfull h5 hJ
  have h30 := (h.centralAt hQ).thirty_le_natCard_vertices_add_facets hQ hfull h5
  have hdQ : finrank ℝ (vectorSpan ℝ Q) = 5 := by
    have hd := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at hd
    rw [hd, finrank_top, h5]
  have hs := hQ.faceCount_eq_of_finrank_eq_five hdQ
  omega

end IsAntipodalReps

end KalaiD5
