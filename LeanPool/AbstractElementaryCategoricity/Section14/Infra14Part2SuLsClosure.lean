/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuUnion
public import LeanPool.AbstractElementaryCategoricity.Section1.LoewenheimSkolem

/-!
# Hole tip `infra_14_2_su_ls_closure` (Lemma 14.2, the countable closure process)

aec.tex 5302–5312 (Lemma 14.2, proof): "We construct the desired subsystems by a countable
closure process, on both sides and at all the finitely many vertices. ... At each finite stage
choose, by the Löwenheim–Skolem axiom, strong submodels of the ambient vertices containing all
requests so far. Their sizes are at most χ ... At the next stage make the following further
requests. ... Also retain all previous requests and chosen models. These operations make at most
χ requests at each stage. ... Take the unions of the chosen models through the countable
process."

Abstract form: finitely many ambient models `M j` (both sides, all vertices), a seed of at most
`χ` requests, and a request rule `R` making finitely many further requests from each chosen
element (inclusions, `h_t` and its inverse, finite supports). The result is a strong submodel
`U j ≤_K M j` at every index, of size at most `χ`, containing the seed and closed under `R`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Countably many sets of size at most an infinite `χ` have a sigma of size at most `χ`. -/
theorem su_card_sigma_countable {ι : Type} [Countable ι] {β : ι → Type u} (S : ∀ j, Set (β j))
    {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) (h : ∀ j, #(S j) ≤ χ) : #(Σ j, S j) ≤ χ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have h1 : Cardinal.lift.{u} #ι ≤ χ :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := ι))).trans hχ
  have h2 : iSup (fun j => #(S j)) ≤ χ := ciSup_le' h
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hχ).le

theorem infra_14_2_su_ls_closure (K : AbstractElementaryClass.{u}) {ι : Type} [Finite ι]
    (M : ι → Model K.τ) (hM : ∀ j, K.Mem (M j)) (χ : Cardinal.{u}) (hχ : aleph0 ≤ χ)
    (hls : ls K ≤ χ)
    (R : (Σ j, (M j).carrier) → Set (Σ j, (M j).carrier)) (hR : ∀ x, (R x).Finite)
    (seed : Set (Σ j, (M j).carrier)) (hseed : #seed ≤ χ) :
    ∃ (U : ι → Model K.τ) (i : ∀ j, Language.Embedding K.τ (U j).carrier (M j).carrier),
      (∀ j, K.Mem (U j)) ∧ (∀ j, K.Strong (i j)) ∧
      (∀ x ∈ seed, ∃ y, i x.1 y = x.2) ∧
      (∀ j y, ∀ x ∈ R ⟨j, i j y⟩, ∃ y', i x.1 y' = x.2) ∧
      ∀ j, Model.card (U j) ≤ χ := by
  classical
  let E := Σ j, (M j).carrier
  let slice : Set E → ∀ j, Set (M j).carrier := fun T j => {a | (⟨j, a⟩ : E) ∈ T}
  have hH : ∀ (T : Set E) (j : ι), ∃ N : Model K.τ,
      ∃ f : Language.Embedding K.τ N.carrier (M j).carrier,
        K.Mem N ∧ K.Strong f ∧ (∀ a ∈ slice T j, ∃ n, f n = a) ∧
          Model.card N ≤ #(slice T j) + ls K :=
    fun T j => (isLSBound_ls K).2.2 (M j) (hM j) (slice T j)
  let HN : Set E → ι → Model K.τ := fun T j => Classical.choose (hH T j)
  let Hf : ∀ (T : Set E) (j : ι), Language.Embedding K.τ (HN T j).carrier (M j).carrier :=
    fun T j => Classical.choose (Classical.choose_spec (hH T j))
  have Hspec : ∀ T j, K.Mem (HN T j) ∧ K.Strong (Hf T j) ∧
      (∀ a ∈ slice T j, ∃ n, Hf T j n = a) ∧ Model.card (HN T j) ≤ #(slice T j) + ls K :=
    fun T j => Classical.choose_spec (Classical.choose_spec (hH T j))
  let rng : Set E → Set E := fun T => {x | ∃ y, Hf T x.1 y = x.2}
  let next : Set E → Set E := fun T => T ∪ rng T ∪ ⋃ z ∈ rng T, R z
  let T : ℕ → Set E := fun k => Nat.rec seed (fun _ T' => next T') k
  have hTsucc : ∀ k, T (k + 1) = next (T k) := fun k => rfl
  have hslice : ∀ (T' : Set E) j, #(slice T' j) ≤ #T' := fun T' j =>
    mk_le_of_injective (f := fun a : slice T' j => (⟨⟨j, a.val⟩, a.property⟩ : T'))
      (fun a b hab => by
        have := congrArg (fun x : T' => x.val) hab
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj this).2))
  have hrng : ∀ T' : Set E, #T' ≤ χ → #(rng T') ≤ χ := by
    intro T' hT'
    have hr : ∀ j, #(Set.range (Hf T' j)) ≤ χ := fun j =>
      mk_range_le.trans <| by
        have := (Hspec T' j).2.2.2
        simp only [Model.card] at this
        exact this.trans ((add_le_add ((hslice T' j).trans hT') hls).trans (add_eq_self hχ).le)
    refine (mk_le_of_surjective (f := fun p : Σ j, Set.range (Hf T' j) =>
      (⟨⟨p.1, p.2.val⟩, p.2.property⟩ : rng T')) ?_).trans (su_card_sigma (fun j =>
        Set.range (Hf T' j)) hχ hr)
    rintro ⟨⟨j, a⟩, ha⟩
    exact ⟨⟨j, a, ha⟩, rfl⟩
  have hTc : ∀ k, #(↥(T k)) ≤ χ := by
    intro k
    induction k with
    | zero => exact hseed
    | succ k ih =>
      rw [hTsucc]
      refine su_card_union hχ (su_card_union hχ ih (hrng _ ih)) ?_
      refine (mk_biUnion_le _ _).trans ?_
      refine (mul_le_mul' (hrng _ ih) (ciSup_le' fun x => ?_)).trans (mul_eq_self hχ).le
      exact ((mk_set_lt_aleph0_iff.2 (hR x.val)).le).trans hχ
  have hmono : ∀ k j, Set.range (Hf (T k) j) ⊆ Set.range (Hf (T (k + 1)) j) := by
    rintro k j _ ⟨y, rfl⟩
    have hmem : (⟨j, Hf (T k) j y⟩ : E) ∈ T (k + 1) := by
      rw [hTsucc]; exact Or.inl (Or.inr ⟨y, rfl⟩)
    exact (Hspec (T (k + 1)) j).2.2.1 _ hmem
  choose U i hUmem hiS hrange using fun j =>
    infra_14_2_su_union K (M j) (hM j) (fun k => HN (T k) j) (fun k => Hf (T k) j)
      (fun k => (Hspec (T k) j).2.1) (fun k => hmono k j)
  have hin : ∀ k (x : E), x ∈ T k → ∃ y, i x.1 y = x.2 := by
    intro k x hx
    have h1 : x.2 ∈ Set.range (i x.1) := by
      rw [hrange x.1]
      exact Set.mem_iUnion.2 ⟨k, (Hspec (T k) x.1).2.2.1 x.2 hx⟩
    exact h1
  refine ⟨U, i, hUmem, hiS, fun x hx => hin 0 x hx, ?_, ?_⟩
  · intro j y x hx
    have hy : i j y ∈ Set.range (i j) := ⟨y, rfl⟩
    rw [hrange j] at hy
    obtain ⟨k, n, hn⟩ := Set.mem_iUnion.1 hy
    refine hin (k + 1) x ?_
    rw [hTsucc]
    exact Or.inr (Set.mem_biUnion (x := ⟨j, i j y⟩) ⟨n, hn⟩ hx)
  · intro j
    have : Model.card (U j) = #(Set.range (i j)) := by
      simp only [Model.card]; exact (mk_range_eq _ (i j).injective).symm
    rw [this, hrange j]
    refine (mk_le_of_surjective (f := fun p : Σ k, Set.range (Hf (T k) j) =>
      (⟨p.2.val, Set.mem_iUnion.2 ⟨p.1, p.2.property⟩⟩ : ↥(⋃ k, Set.range (Hf (T k) j)))) ?_).trans
      (su_card_sigma_countable (fun k => Set.range (Hf (T k) j)) hχ fun k => ?_)
    · rintro ⟨a, ha⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
      exact ⟨⟨k, a, hk⟩, rfl⟩
    · refine mk_range_le.trans ?_
      have := (Hspec (T k) j).2.2.2
      simp only [Model.card] at this
      exact this.trans ((add_le_add ((hslice _ j).trans (hTc k)) hls).trans (add_eq_self hχ).le)

end
end AEC
