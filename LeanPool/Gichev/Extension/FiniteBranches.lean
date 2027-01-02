/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Perturb

/-!
# Counting regular branches in a perturbed system
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {K : Set X} {S : Finset X} {P R : ℝ × X → Prop}

/-- Exactly `n` points satisfy `Q`, and each of them also satisfies `W`. -/
def Count (n : ℕ) (Q W : X → Prop) : Prop :=
  ∃ A : Finset X, A.card = n ∧ (∀ x, x ∈ A ↔ Q x) ∧ ∀ x ∈ A, W x

/-- Each old site gives a regular branch. The compactness test for other
    sites is deliberately punctured in the parameter. -/
theorem finite_branches (hc : IsCompact K) (bound : ∀ w, P w → w.2 ∈ K)
    (out : ∀ x ∈ K, x ∉ S → ∀ᶠ w in 𝓝 ((0 : ℝ), x), w.1 ≠ 0 → ¬P w)
    (localization : ∀ x ∈ S, ∃ φ : ℝ → X, Tendsto φ (𝓝 0) (𝓝 x) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), x), w.1 ≠ 0 → (P w ↔ φ w.1 = w.2) ∧ (P w → R w)) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Count S.card (fun x => P (e, x)) (fun x => R (e, x)) := by
  classical
  choose! φ ht hφ using localization
  have limits : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ S, e ≠ 0 → P (e, φ x e) := by
    refine (eventually_all_finset S).mpr fun x hx => ?_
    have T := tendsto_id.prodMk_nhds (ht x hx)
    exact (T.eventually (hφ x hx)).mono fun e he h => (he h).1.mpr rfl
  have distinct : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → φ x e ≠ φ y e := by
    refine (eventually_all_finset S).mpr fun x hx =>
      (eventually_all_finset S).mpr fun y hy => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have H := (ht x hx).prodMk_nhds (ht y hy)
    exact (H.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (x, y) ∈ (Set.diagonal X)ᶜ from h))).mono fun _ he _ => he
  have cover : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ K, e ≠ 0 → P (e, x) →
      (∃ i ∈ S, φ i e = x) ∧ R (e, x) := by
    apply tube (P:=fun w => w.1 ≠ 0 → P w → (∃ i ∈ S, φ i w.1 = w.2) ∧ R w) hc
    intro x hx
    by_cases h : x ∈ S
    · exact (hφ x h).mono fun _ hi he hp =>
        ⟨⟨x, h, (hi he).1.mp hp⟩, (hi he).2 hp⟩
    exact (out x hx h).mono fun _ hi he hp => (hi he hp).elim
  filter_upwards [limits.filter_mono nhdsWithin_le_nhds,
    distinct.filter_mono nhdsWithin_le_nhds, cover.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e hl hd ha he
  have ne : e ≠ 0 := he
  have eq (x) : x ∈ S.image (fun i => φ i e) ↔ P (e, x) := by
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩;exact hl i hi ne
    exact fun hp => (ha x (bound _ hp) ne hp).1
  refine ⟨S.image (fun i => φ i e), card_image_iff.mpr ?_, eq, fun x hx =>
    (ha x (bound _ ((eq x).mp hx)) ne ((eq x).mp hx)).2⟩
  exact fun x hx y hy => fun h => Classical.byContradiction (fun he => hd x hx y hy he h)

end SplitRoots.Joint
end
