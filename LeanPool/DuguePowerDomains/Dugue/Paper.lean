/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Free

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! The free-base cases of Theorem 3 and Corollary 4.
A continuous complex log vanishing at zero specifies the base by exponentiation.
This includes functions that need not themselves be characteristic. -/
noncomputable section
open Set
namespace Dugue.Free
variable {d : ℕ}
local notation "E" => Fin d → ℝ

/-- Free-base characteristic-power domain. -/
def passes (H : Fin d → ℝ → ℂ) : Set E :=
  {t | IsCharacteristic (fun u => Complex.exp (∑ i, (t i : ℂ) * H i u))}

/-- Necessity without any global log bound. -/
theorem closed_passes (H : Fin d → ℝ → ℂ) (hc : ∀ i, Continuous (H i)) :
    IsClosed (passes H) := by
  apply IsSeqClosed.isClosed
  intro t s ht hs
  let f (x : E) (u : ℝ) := Complex.exp (∑ i, (x i : ℂ) * H i u)
  refine characteristic_limit (f := fun n => f (t n)) (g := f s) ht ?_ ?_
  · unfold f
    exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hc i))
  · intro u
    have h : Continuous (fun x : E => f x u) := by unfold f; fun_prop
    exact (h.tendsto _).comp hs

/-- Free bases on the orthant. Arbitrarily small logs suffice. -/
theorem joint (S : Set E) :
    (∃ H : Fin d → ℝ → ℂ, (∀ i, Continuous (H i)) ∧ (∀ i, H i 0 = 0) ∧
      passes H ∩ Ici 0 = S) ↔
    IsClosed S ∧ (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) ∧ 0 ∈ S ∧ S ⊆ Ici 0 := by
  constructor
  · rintro ⟨H, hc, _, rfl⟩
    have closedH := closed_passes H hc
    refine ⟨closedH.inter isClosed_Ici, ?_, ⟨?_, mem_Ici.mpr le_rfl⟩, inter_subset_right⟩
    · intro x y hx hy
      refine ⟨?_, mem_Ici.mpr (add_nonneg (mem_Ici.mp hx.2) (mem_Ici.mp hy.2))⟩
      simp only [passes, mem_ofPred_eq, Pi.add_apply, Complex.ofReal_add, add_mul,
        Finset.sum_add_distrib, Complex.exp_add]
      exact IsCharacteristic.mul hx.1 hy.1
    · simpa [passes] using characteristic_one
  · rintro ⟨hc, ha, hz, ho⟩
    obtain ⟨L,hc',hz',_,hd⟩ := realize (orthant hc hz ha ho) zero_lt_one
    refine ⟨fun i u => (L i u : ℂ), fun i => Complex.continuous_ofReal.comp (hc' i),
      fun i => by simp [hz'], ?_⟩
    change domain L ∩ Ici 0 = S
    rw [hd, inter_eq_self_of_subset_left ho]

/-- Positive scalar powers with no condition at exponent one. -/
theorem scalar (S : Set ℝ) :
    (∃ H : ℝ → ℂ, Continuous H ∧ H 0 = 0 ∧
      {t : ℝ | 0 < t ∧ IsCharacteristic (fun u => Complex.exp ((t : ℂ) * H u))} = S) ↔
    S ⊆ Ioi 0 ∧ IsClosed ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' S) ∧
      (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) := by
  constructor
  · rintro ⟨H,hc,_,rfl⟩
    refine ⟨fun _ ht => ht.1, ?_, ?_⟩
    · let L : Fin 1 → ℝ → ℂ := fun _ => H
      let f : Ioi (0 : ℝ) → Fin 1 → ℝ := fun t _ => t.val
      have ht := (closed_passes L (fun _ => hc)).preimage
        (show Continuous f from continuous_pi fun _ => continuous_subtypeVal)
      convert ht using 1
      ext t
      simp [passes, L, f, show 0 < t.val from t.property]
    · intro x y hx hy
      refine ⟨add_pos hx.1 hy.1, ?_⟩
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
      exact IsCharacteristic.mul hx.2 hy.2
  · rintro ⟨hp,hc,ha⟩
    have hz : IsClosed (insert 0 S) := by
      obtain ⟨C, hC, he⟩ := isClosed_induced_iff.mp hc
      have hi (x : ℝ) (hx : 0 < x) : x ∈ C ↔ x ∈ S := Set.ext_iff.mp he ⟨x,hx⟩
      have eq : insert 0 S = insert 0 (C ∩ Ici 0) := by
        ext x
        simp only [mem_insert_iff, mem_inter_iff, mem_Ici]
        constructor
        · rintro (rfl | hs)
          · exact Or.inl rfl
          have hx : 0 < x := hp hs
          exact Or.inr ⟨(hi x hx).mpr hs, hx.le⟩
        · rintro (rfl | ⟨hx,hx0⟩)
          · exact Or.inl rfl
          rcases hx0.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr ((hi x h).mp hx)
      rw [eq, Set.insert_eq]
      exact isClosed_singleton.union (hC.inter isClosed_Ici)
    let A := (fun x : Fin 1 → ℝ => x 0) ⁻¹' insert 0 S
    have hA : ∀ ⦃x y⦄, x ∈ A → y ∈ A → x+y ∈ A := by
      intro x y hx hy
      change x 0 + y 0 ∈ insert 0 S
      rcases (show x 0 ∈ insert 0 S from hx) with h | h
      · simpa [h] using (show y 0 ∈ insert 0 S from hy)
      rcases (show y 0 ∈ insert 0 S from hy) with g | g
      · simp [g,h]
      exact mem_insert_of_mem _ (ha h g)
    have ho : A ⊆ Ici 0 := by
      intro x hx i
      rw [show i = 0 from Subsingleton.elim _ _]
      rcases (show x 0 ∈ insert 0 S from hx) with h | h
      · exact le_of_eq h.symm
      · exact (show 0 < x 0 from hp h).le
    obtain ⟨L,hL,h0,hd⟩ := (joint A).mpr
      ⟨hz.preimage (continuous_apply 0), hA, mem_insert _ _, ho⟩
    refine ⟨L 0,hL 0,h0 0,?_⟩
    ext t
    by_cases ht : 0 < t
    · have he := Set.ext_iff.mp hd (fun _ => t)
      have hn : (fun _ : Fin 1 => t) ∈ Ici 0 := fun _ => ht.le
      simpa [passes, A, ht, hn, ht.ne'] using he
    · exact iff_of_false (fun h => ht h.1) (fun h => ht (hp h))
end Dugue.Free
