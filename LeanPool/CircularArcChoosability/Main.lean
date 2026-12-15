/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import LeanPool.CircularArcChoosability.Defs
public import LeanPool.CircularArcChoosability.GraphPolynomial
public import LeanPool.CircularArcChoosability.ArcExtension

/-!
# Main theorem (Tao, arXiv:2611.20947, Theorem 1.1)

Pass to a colouring with the least number `k₀ ≤ k` of colours (it is surjective), shrink the
lists to `k₀` elements, build `Q v = {w | p_v ∈ T_w}` from the arc extension, and apply the
graph polynomial argument.
-/

@[expose] public section

open Finset

namespace CircularArcChoosability

theorem choosable_of_surjective {V : Type*} [Finite V] (G : SimpleGraph V)
    (a ℓ : V → ℝ) (hℓ : ∀ v, 0 ≤ ℓ v)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ x, OnArc (a u) (ℓ u) x ∧ OnArc (a v) (ℓ v) x))
    (k : ℕ) (hk : 1 ≤ k) (C₀ : G.Coloring (Fin k)) (hsurj : Function.Surjective C₀)
    (S : V → Finset ℕ) (hS : ∀ v, (S v).card = k) :
    ∃ C : G.Coloring ℕ, ∀ v, C v ∈ S v := by
  classical
  have := Fintype.ofFinite V
  set f : V → Fin k := ⇑C₀
  have hdisj : ∀ u v, u ≠ v → f u = f v → ∀ x,
      ¬ (Int.fract (x - a u) ≤ ℓ u ∧ Int.fract (x - a v) ≤ ℓ v) := by
    intro u v huv hf x hx
    exact C₀.valid ((hadj u v huv).2 ⟨x, hx⟩) hf
  set Q : V → Finset V := fun v => univ.filter fun w => InT a f w (a v) with hQdef
  have hmemQ : ∀ v w, w ∈ Q v ↔ InT a f w (a v) := by intro v w; simp [Q]
  have hQv : ∀ v, v ∈ Q v := fun v =>
    (hmemQ v v).2 (inT_of_onArc ℓ hℓ hdisj (by simpa using hℓ v))
  have hQinj : ∀ v, Set.InjOn f (Q v) := fun v w hw w' hw' h =>
    inT_unique ((hmemQ v w).1 hw) ((hmemQ v w').1 hw') h
  have hQc : ∀ v, (Q v).card = k := by
    intro v
    have himg : (Q v).image f = univ := by
      apply Finset.eq_univ_of_forall
      intro i
      obtain ⟨w₀, rfl⟩ := hsurj i
      obtain ⟨w, hw, hT⟩ := exists_inT ℓ hℓ hdisj (a v) w₀
      exact Finset.mem_image.2 ⟨w, (hmemQ v w).2 hT, hw⟩
    rw [← Finset.card_image_of_injOn (hQinj v), himg, Finset.card_univ, Fintype.card_fin]
  have hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w := by
    intro v w hw w' hw' _
    rw [hmemQ, hmemQ]
    exact inT_edge ((hmemQ v w).1 hw) ((hmemQ v w').1 hw')
  set B : Finset ℚ := (range k).image (Nat.cast)
  have hB : B.card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range]
  let c₀ : V → ℚ := fun v => ((f v : ℕ) : ℚ)
  have hc₀B : ∀ v, c₀ v ∈ B := fun v =>
    Finset.mem_image.2 ⟨f v, Finset.mem_range.2 (f v).isLt, rfl⟩
  have hc₀ : ∀ v, Set.InjOn c₀ (Q v) := by
    intro v w hw w' hw' h
    apply hQinj v hw hw'
    have h' : ((f w : ℕ) : ℚ) = ((f w' : ℕ) : ℚ) := h
    exact Fin.ext (by exact_mod_cast h')
  obtain ⟨s, hsS, hs⟩ := exists_eval_ne_zero k hk Q hQv hQc hcl B hB c₀ hc₀B hc₀
    (fun v => (S v).image Nat.cast)
    (fun v => by rw [Finset.card_image_of_injective _ Nat.cast_injective, hS])
  choose n hn hns using fun v => Finset.mem_image.1 (hsS v)
  refine ⟨SimpleGraph.Coloring.mk n ?_, hn⟩
  intro u v huv heq
  have hne : u ≠ v := G.ne_of_adj huv
  obtain ⟨x, hxu, hxv⟩ := (hadj u v hne).1 huv
  have hTu := inT_of_onArc ℓ hℓ hdisj hxu
  have hTv := inT_of_onArc ℓ hℓ hdisj hxv
  rcases inT_edge hTu hTv with h | h
  · exact hs v u ((hmemQ v u).2 h) hne (by rw [← hns v, ← hns u, heq])
  · exact hs u v ((hmemQ u v).2 h) hne.symm (by rw [← hns u, ← hns v, heq])

theorem main_proof {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsCircularArcGraph G)
    (k : ℕ) (hk : G.Colorable k) : IsKChoosable G k := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ℓ, hℓ, hadj⟩ := hG
  intro L hL
  have hex : ∃ m, G.Colorable m := ⟨k, hk⟩
  have hk₀ : G.Colorable (Nat.find hex) := Nat.find_spec hex
  have hk₀k : Nat.find hex ≤ k := Nat.find_min' hex hk
  have hsub : ∀ v, ∃ S ⊆ L v, S.card = Nat.find hex := fun v =>
    Finset.exists_subset_card_eq (by rw [hL]; exact hk₀k)
  choose S hSL hS using hsub
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hk₀
    have : IsEmpty V := hk₀.isEmpty
    exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) (fun {u} => isEmptyElim u),
      fun v => isEmptyElim v⟩
  · obtain ⟨C₀⟩ := hk₀
    have hsurj : Function.Surjective C₀ := by
      have : ((Nat.find hex : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
        SimpleGraph.le_chromaticNumber_iff_colorable.2 fun m hm => Nat.find_min' hex hm
      exact SimpleGraph.le_chromaticNumber_iff_forall_surjective.1 this C₀
    obtain ⟨C, hC⟩ := choosable_of_surjective G a ℓ hℓ hadj _ hpos C₀ hsurj S hS
    exact ⟨C, fun v => hSL v (hC v)⟩

/-- **Tao, Theorem 1.1.** A `k`-colourable circular-arc graph is `k`-choosable. -/
theorem isKChoosable_of_colorable : ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    IsCircularArcGraph G → ∀ k : ℕ, G.Colorable k → IsKChoosable G k :=
  @main_proof

end CircularArcChoosability
