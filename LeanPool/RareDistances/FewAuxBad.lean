/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxPoly

/-!
Lemma 5.1 (Few layers), auxiliary file 5: Step 4, bad blocks.

Cut an arc `X ⊆ A` into blocks of consecutive points. If every block of a family contains
two points whose distance lies in a fixed set of `r` values, then the family has `o(n)`
blocks (`pinned_blocks_few`): by Lemma 3.2 (sparse anchors) each value occurs in `o(n)`
blocks (`anchor_blocks`). In `FewAuxPair` the values are the distances `|p 0 - p 1|` and
`|q 0 - q 1|` of the boundedly many classes of `K_{3,5}` configurations (`classes35`).
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

open scoped Classical in
/-- If each block `a ∈ 𝔅` of an arc contains two points at distance `ℓ`, then `𝔅` is small
(Lemma 3.2 applied to the chain of the first points of these pairs). -/
theorem anchor_blocks (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (t : ℂ) (X : Finset ℂ), ‖t‖ = 1 → X ⊆ A → IsArc t X →
      ∀ (m : ℕ) (ℓ : ℝ) (𝔅 : Finset ℕ),
        (∀ a ∈ 𝔅, ∃ x ∈ X, ∃ y ∈ X, pos X (U t) x / m = a ∧ pos X (U t) y / m = a ∧
          U t x < U t y ∧ dist x y = ℓ) →
        (#𝔅 : ℝ) < c * #A := by
  obtain ⟨n₀, hn₀⟩ := sparse_anchors K hc 1
  refine ⟨max n₀ 1, fun A hA hK t X ht hXA hX m ℓ 𝔅 h𝔅 => ?_⟩
  have hA0 : (0 : ℝ) < #A := by
    have : 1 ≤ #A := (le_max_right _ _).trans hA
    exact_mod_cast this
  by_contra hcon
  rw [not_lt] at hcon
  have hpos : (0 : ℝ) < #𝔅 := lt_of_lt_of_le (mul_pos hc hA0) hcon
  have hne : 𝔅.Nonempty := card_pos.1 (by exact_mod_cast hpos)
  choose! xf hxX yf hyX hbx hby hlt hdist using h𝔅
  have hinjU := hX.U_injOn ht
  -- `ℓ` is positive
  have hℓ : 0 < ℓ := by
    obtain ⟨a, ha⟩ := hne
    rw [← hdist a ha]
    refine dist_pos.2 fun heq => ?_
    have := hlt a ha
    rw [heq] at this
    exact lt_irrefl _ this
  -- the first points
  have hxinj : Set.InjOn xf 𝔅 := by
    intro a ha a' ha' heq
    rw [← hbx a ha, ← hbx a' ha']
    show pos X (U t) (xf a) / m = pos X (U t) (xf a') / m
    rw [heq]
  set Z := 𝔅.image xf with hZ
  have hZcard : #Z = #𝔅 := card_image_of_injOn hxinj
  have hZX : Z ⊆ X := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    exact hxX a ha
  have hinjZ : Set.InjOn (U t) Z := hinjU.mono (coe_subset.2 hZX)
  have hex : ∀ k : ℕ, ∃ z, k < #Z → (z ∈ Z ∧ pos Z (U t) z = k) := by
    intro k
    by_cases hk : k < #Z
    · obtain ⟨z, hz, hzk⟩ := exists_pos_eq hinjZ hk
      exact ⟨z, fun _ => ⟨hz, hzk⟩⟩
    · exact ⟨0, fun hk' => absurd hk' hk⟩
  choose e he using hex
  have ord : ∀ i j, i < j → j < #Z → U t (e i) < U t (e j) := by
    intro i j hij hj
    apply lt_of_pos_lt (X := Z)
    rw [(he i (hij.trans hj)).2, (he j hj).2]
    exact hij
  have heX : ∀ i < #Z, e i ∈ X := fun i hi => hZX (he i hi).1
  -- it is a chain
  have hchain : IsChain #Z e := by
    refine ⟨?_, ?_, t, ht, ?_⟩
    · intro i hi j hj heq
      have hi' : i < #Z := hi
      have hj' : j < #Z := hj
      rw [← (he i hi').2, ← (he j hj').2, heq]
    · intro p hp hmem
      obtain ⟨i, hi, rfl⟩ := hp
      refine hX.scp (e i) (heX i hi) (convexHull_mono ?_ hmem)
      rintro z ⟨⟨j, hj, rfl⟩, hz2⟩
      exact ⟨heX j hj, hz2⟩
    · intro i hi
      exact hX.dir ht (heX i (by omega)) (heX (i + 1) hi) (ord i (i + 1) (by omega) hi)
  -- apply Lemma 3.2
  refine hn₀ A ((le_max_left _ _).trans hA) hK #Z e ℓ hℓ hchain
    (fun i hi => hXA (heX i hi)) (by rw [hZcard]; exact hcon) ?_ ?_
  · intro i hi
    obtain ⟨a, ha, hae⟩ := mem_image.1 (he i hi).1
    exact ⟨yf a, hXA (hyX a ha), by rw [← hae]; exact hdist a ha⟩
  · intro i j hij hj hlen
    by_contra hcon2
    have hij' : i < j := by omega
    obtain ⟨a, ha, hae⟩ := mem_image.1 (he i (by omega)).1
    obtain ⟨a', ha', hae'⟩ := mem_image.1 (he j hj).1
    have hU : U t (xf a) < U t (xf a') := by
      rw [hae, hae']
      exact ord i j hij' hj
    have hpos1 : pos X (U t) (xf a) < pos X (U t) (xf a') := pos_lt_pos (hxX a ha) hU
    have haa' : a ≤ a' := by
      rw [← hbx a ha, ← hbx a' ha']
      exact Nat.div_le_div_right hpos1.le
    have hne' : a ≠ a' := by
      rintro rfl
      exact lt_irrefl _ hU
    have hlt' : pos X (U t) (yf a) / m < pos X (U t) (xf a') / m := by
      rw [hby a ha, hbx a' ha']
      omega
    have hpos2 : pos X (U t) (yf a) < pos X (U t) (xf a') := Nat.lt_of_div_lt_div hlt'
    have hU2 : U t (yf a) < U t (xf a') := lt_of_pos_lt hpos2
    have hd := hX.dist_lt_dist ht (hxX a ha) (hyX a ha) (hxX a' ha') (hlt a ha) hU2
    rw [hdist a ha, hae, hae'] at hd
    have := dist_le_chainLength e hij
    linarith

open scoped Classical in
/-- A direct isometry preserves distances. -/
theorem dist_image {a b : ℂ} (ha : ‖a‖ = 1) (z w : ℂ) :
    dist (a * z + b) (a * w + b) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : a * z + b - (a * w + b) = a * (z - w) := by ring
  rw [e, norm_mul, ha, one_mul]

open scoped Classical in
/-- **Step 4, second part.** If every block of a family of blocks of an arc contains two
points whose distance is one of `r` given values, the family has `o(n)` blocks. -/
theorem pinned_blocks_few (K r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (t : ℂ) (X : Finset ℂ), ‖t‖ = 1 → X ⊆ A → IsArc t X →
      ∀ (m : ℕ) (L : Finset ℝ), #L ≤ r → ∀ 𝔅 : Finset ℕ,
        (∀ a ∈ 𝔅, ∃ x ∈ X, ∃ y ∈ X, pos X (U t) x / m = a ∧ pos X (U t) y / m = a ∧
          x ≠ y ∧ dist x y ∈ L) →
        (#𝔅 : ℝ) ≤ ε * #A := by
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨n₀, hn₀⟩ := anchor_blocks K (c := ε / ((r : ℝ) + 1)) (div_pos hε hr0)
  refine ⟨n₀, fun A hA hK t X ht hXA hX m L hL 𝔅 h𝔅 => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℕ → Prop, ∀ ℓ a, P ℓ a ↔ ∃ x ∈ X, ∃ y ∈ X,
      pos X (U t) x / m = a ∧ pos X (U t) y / m = a ∧ U t x < U t y ∧ dist x y = ℓ :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hinjU := hX.U_injOn ht
  have hsub : 𝔅 ⊆ L.biUnion fun ℓ => 𝔅.filter (P ℓ) := by
    intro a ha
    obtain ⟨x, hx, y, hy, hbx, hby, hxy, hd⟩ := h𝔅 a ha
    refine mem_biUnion.2 ⟨_, hd, mem_filter.2 ⟨ha, (hP _ _).2 ?_⟩⟩
    have hne : U t x ≠ U t y := fun heq => hxy (hinjU hx hy heq)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨x, hx, y, hy, hbx, hby, hlt, rfl⟩
    · exact ⟨y, hy, x, hx, hby, hbx, hlt, dist_comm y x⟩
  have h1 : #𝔅 ≤ ∑ ℓ ∈ L, #(𝔅.filter (P ℓ)) := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ ℓ ∈ L, (#(𝔅.filter (P ℓ)) : ℝ) ≤ ε / ((r : ℝ) + 1) * #A := fun ℓ _ =>
    (hn₀ A hA hK t X ht hXA hX m ℓ (𝔅.filter (P ℓ))
      fun a ha => (hP ℓ a).1 (mem_filter.1 ha).2).le
  have h3 : (#𝔅 : ℝ) ≤ ∑ ℓ ∈ L, (#(𝔅.filter (P ℓ)) : ℝ) := by exact_mod_cast h1
  have h4 := h3.trans (sum_le_sum h2)
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : (#L : ℝ) ≤ (r : ℝ) + 1 := by
    have : (#L : ℝ) ≤ r := by exact_mod_cast hL
    linarith
  have h6 : 0 ≤ ε / ((r : ℝ) + 1) * #A := by positivity
  calc (#𝔅 : ℝ) ≤ #L * (ε / ((r : ℝ) + 1) * #A) := h4
    _ ≤ ((r : ℝ) + 1) * (ε / ((r : ℝ) + 1) * #A) := mul_le_mul_of_nonneg_right h5 h6
    _ = ε * #A := by field_simp

end RareDistances.FewAux
