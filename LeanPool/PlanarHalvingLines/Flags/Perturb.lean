/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Small perturbations preserving threshold sides -/

@[expose] public section

namespace Halving.Flags

/-- The cslope given by `(y j - y i) / (x j - x i)`. -/
noncomputable def cslope {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : ℝ := (y j - y i) / (x j - x i)

lemma cslope_comm {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : cslope x y i j = cslope x y j i := by
  unfold cslope
  rw [← neg_div_neg_eq]
  congr 1 <;> ring
/-- The pgen data in the flags construction. -/
def PGen {N : ℕ} (S : Finset ℝ) (T : Finset (Fin N)) (x y : Fin N → ℝ) : Prop :=
  (∀ i ∈ T, ∀ j ∈ T, i ≠ j → x i ≠ x j) ∧
  (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → k ≠ l → ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
    cslope x y i j ≠ cslope x y k l) ∧
  (∀ i ∈ T, ∀ j ∈ T, i ≠ j → cslope x y i j ∉ S)

/--
The uniform condition `∀ s ∈ S, ∀ i, s * x i - y i ≠ θ s ∧ (θ s < s * x i - y i ↔ θ s < s *
x0 i - y0 i)`.
-/
def PSide {N : ℕ} (S : Finset ℝ) (θ : ℝ → ℝ) (x0 y0 x y : Fin N → ℝ) : Prop :=
  ∀ s ∈ S, ∀ i, s * x i - y i ≠ θ s ∧ (θ s < s * x i - y i ↔ θ s < s * x0 i - y0 i)

lemma exists_nbhd (S : Finset ℝ) (θ : ℝ → ℝ) (p q : ℝ) (hθ : ∀ s ∈ S, s * p - q ≠ θ s) :
    ∃ δ > 0, ∀ a b : ℝ, |a - p| < δ → |b - q| < δ →
      ∀ s ∈ S, s * a - b ≠ θ s ∧ (θ s < s * a - b ↔ θ s < s * p - q) := by
  have h : ∀ᶠ z : ℝ × ℝ in nhds (p, q),
      ∀ s ∈ S, s * z.1 - z.2 ≠ θ s ∧ (θ s < s * z.1 - z.2 ↔ θ s < s * p - q) := by
    rw [Filter.eventually_all_finset]
    intro s hs
    have hc : Continuous fun z : ℝ × ℝ => s * z.1 - z.2 := by fun_prop
    have ht := hc.tendsto (p, q)
    rcases lt_or_gt_of_ne (hθ s hs) with h1 | h1
    · filter_upwards [ht.eventually_lt_const h1] with z hz
      exact ⟨hz.ne, by constructor <;> intro h <;> linarith⟩
    · filter_upwards [ht.eventually_const_lt h1] with z hz
      exact ⟨hz.ne', by constructor <;> intro h <;> linarith⟩
  obtain ⟨δ, hδ, hz⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  refine @hz (a, b) ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt ha hb

lemma pgen_step {N : ℕ} (S : Finset ℝ) (θ : ℝ → ℝ) (x0 y0 x y : Fin N → ℝ)
    (hθ : ∀ s ∈ S, ∀ i, s * x0 i - y0 i ≠ θ s)
    (T : Finset (Fin N)) (m : Fin N) (hmT : m ∉ T)
    (hG : PGen S T x y) (hS : PSide S θ x0 y0 x y) :
    ∃ x' y' : Fin N → ℝ, PGen S (insert m T) x' y' ∧ PSide S θ x0 y0 x' y' := by
  classical
  obtain ⟨δ, hδ, hnb⟩ := exists_nbhd S θ (x0 m) (y0 m) (fun s hs => hθ s hs m)
  obtain ⟨a, haI, haA⟩ := (Set.Ioo_infinite (show x0 m - δ < x0 m + δ by
      linarith)).exists_notMem_finset
    (Finset.univ.image x)
  set B : Finset ℝ :=
    ((Finset.univ : Finset (Fin N)) ×ˢ S).image (fun p => p.2 * a + (y p.1 - p.2 * x p.1)) ∪
    ((Finset.univ : Finset (Fin N)) ×ˢ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset
        (Fin N)))).image
      (fun p => cslope x y p.2.1 p.2.2 * a + (y p.1 - cslope x y p.2.1 p.2.2 * x p.1)) ∪
    ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).image
      (fun p => (y p.2 * x p.1 - y p.1 * x p.2 + a * (y p.1 - y p.2)) / (x p.1 - x p.2)) with hB
  obtain ⟨b, hbI, hbB⟩ := (Set.Ioo_infinite (show y0 m - δ < y0 m + δ by
      linarith)).exists_notMem_finset B
  have hbB1 : ∀ j, ∀ s ∈ S, b ≠ s * a + (y j - s * x j) := by
    intro j s hs h
    apply hbB
    rw [h, hB]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(j, s), Finset.mem_product.2 ⟨Finset.mem_univ _, hs⟩, rfl⟩))
  have hbB2 : ∀ j k l, b ≠ cslope x y k l * a + (y j - cslope x y k l * x j) := by
    intro j k l h
    apply hbB
    rw [h, hB]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(j, (k, l)), Finset.mem_univ _, rfl⟩))
  have hbB3 : ∀ j l, b ≠ (y l * x j - y j * x l + a * (y j - y l)) / (x j - x l) := by
    intro j l h
    apply hbB
    rw [h, hB]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩)
  have hax : ∀ j, a ≠ x j := fun j h => haA (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩)
  have hax' : ∀ j, x j - a ≠ 0 := fun j => sub_ne_zero.2 (hax j).symm
  obtain ⟨x', hx'⟩ : ∃ x' : Fin N → ℝ, x' = Function.update x m a := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin N → ℝ, y' = Function.update y m b := ⟨_, rfl⟩
  have hx'm : x' m = a := by rw [hx']; simp
  have hy'm : y' m = b := by rw [hy']; simp
  have hx'o : ∀ j, j ≠ m → x' j = x j := fun j hj => by rw [hx']; simp [hj]
  have hy'o : ∀ j, j ≠ m → y' j = y j := fun j hj => by rw [hy']; simp [hj]
  have hTm : ∀ j ∈ T, j ≠ m := fun j hj h => hmT (h ▸ hj)
  have hmem : ∀ i ∈ insert m T, i = m ∨ i ∈ T := fun i hi => Finset.mem_insert.1 hi
  have cs_old : ∀ k l, k ≠ m → l ≠ m → cslope x' y' k l = cslope x y k l := by
    intro k l hk hl
    simp only [cslope, hx'o k hk, hx'o l hl, hy'o k hk, hy'o l hl]
  have cs_new : ∀ j, j ≠ m → cslope x' y' m j = (y j - b) / (x j - a) := by
    intro j hj
    simp only [cslope, hx'o j hj, hy'o j hj, hx'm, hy'm]
  have F3 : ∀ j, ∀ s ∈ S, (y j - b) / (x j - a) ≠ s := by
    intro j s hs h
    rw [div_eq_iff (hax' j)] at h
    exact hbB1 j s hs (by linarith)
  have F4 : ∀ j, ∀ k l, (y j - b) / (x j - a) ≠ cslope x y k l := by
    intro j k l h
    rw [div_eq_iff (hax' j)] at h
    exact hbB2 j k l (by linarith)
  have F5 : ∀ j l, x j ≠ x l → (y j - b) / (x j - a) ≠ (y l - b) / (x l - a) := by
    intro j l hjl h
    rw [div_eq_div_iff (hax' j) (hax' l)] at h
    apply hbB3 j l
    rw [eq_div_iff (sub_ne_zero.2 hjl)]
    linear_combination h
  have key1 : ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, cslope x' y' m j ≠ cslope x' y' k l := by
    intro j hj k hk l hl
    rw [cs_new j (hTm j hj), cs_old k l (hTm k hk) (hTm l hl)]
    exact F4 j k l
  have key2 : ∀ j ∈ T, ∀ l ∈ T, j ≠ l → cslope x' y' m j ≠ cslope x' y' m l := by
    intro j hj l hl hjl
    rw [cs_new j (hTm j hj), cs_new l (hTm l hl)]
    exact F5 j l (hG.1 j hj l hl hjl)
  refine ⟨x', y', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi j hj hij
    rcases hmem i hi with him | hiT <;> rcases hmem j hj with hjm | hjT
    · exact absurd (him.trans hjm.symm) hij
    · rw [him, hx'm, hx'o j (hTm j hjT)]; exact hax j
    · rw [hjm, hx'm, hx'o i (hTm i hiT)]; exact (hax i).symm
    · rw [hx'o i (hTm i hiT), hx'o j (hTm j hjT)]; exact hG.1 i hiT j hjT hij
  · intro i hi j hj k hk l hl hij hkl hne
    rcases hmem i hi with him | hiT <;> rcases hmem j hj with hjm | hjT
    · exact absurd (him.trans hjm.symm) hij
    · rcases hmem k hk with hkm | hkT <;> rcases hmem l hl with hlm | hlT
      · exact absurd (hkm.trans hlm.symm) hkl
      · rw [him, hkm]
        refine key2 j hjT l hlT ?_
        intro hjl
        exact hne (Or.inl ⟨him.trans hkm.symm, hjl⟩)
      · rw [him, hlm, cslope_comm x' y' k m]
        refine key2 j hjT k hkT ?_
        intro hjk
        exact hne (Or.inr ⟨him.trans hlm.symm, hjk⟩)
      · rw [him]; exact key1 j hjT k hkT l hlT
    · rcases hmem k hk with hkm | hkT <;> rcases hmem l hl with hlm | hlT
      · exact absurd (hkm.trans hlm.symm) hkl
      · rw [hjm, hkm, cslope_comm x' y' i m]
        refine key2 i hiT l hlT ?_
        intro hil
        exact hne (Or.inr ⟨hil, hjm.trans hkm.symm⟩)
      · rw [hjm, hlm, cslope_comm x' y' i m, cslope_comm x' y' k m]
        refine key2 i hiT k hkT ?_
        intro hik
        exact hne (Or.inl ⟨hik, hjm.trans hlm.symm⟩)
      · rw [hjm, cslope_comm x' y' i m]; exact key1 i hiT k hkT l hlT
    · rcases hmem k hk with hkm | hkT <;> rcases hmem l hl with hlm | hlT
      · exact absurd (hkm.trans hlm.symm) hkl
      · rw [hkm]; exact (key1 l hlT i hiT j hjT).symm
      · rw [hlm, cslope_comm x' y' k m]; exact (key1 k hkT i hiT j hjT).symm
      · rw [cs_old i j (hTm i hiT) (hTm j hjT), cs_old k l (hTm k hkT) (hTm l hlT)]
        exact hG.2.1 i hiT j hjT k hkT l hlT hij hkl hne
  · intro i hi j hj hij
    rcases hmem i hi with him | hiT <;> rcases hmem j hj with hjm | hjT
    · exact absurd (him.trans hjm.symm) hij
    · rw [him, cs_new j (hTm j hjT)]; exact fun h => F3 j _ h rfl
    · rw [hjm, cslope_comm, cs_new i (hTm i hiT)]; exact fun h => F3 i _ h rfl
    · rw [cs_old i j (hTm i hiT) (hTm j hjT)]; exact hG.2.2 i hiT j hjT hij
  · intro s hs i
    by_cases him : i = m
    · rw [him, hx'm, hy'm]
      obtain ⟨ha1, ha2⟩ := haI
      obtain ⟨hb1, hb2⟩ := hbI
      exact hnb a b (by rw [abs_lt]; constructor <;> linarith)
        (by rw [abs_lt]; constructor <;> linarith) s hs
    · rw [hx'o i him, hy'o i him]; exact hS s hs i

lemma pgen_all {N : ℕ} (S : Finset ℝ) (θ : ℝ → ℝ) (x0 y0 : Fin N → ℝ)
    (hθ : ∀ s ∈ S, ∀ i, s * x0 i - y0 i ≠ θ s) (T : Finset (Fin N)) :
    ∃ x y : Fin N → ℝ, PGen S T x y ∧ PSide S θ x0 y0 x y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨x0, y0, ⟨by simp, by simp, by simp⟩, fun s hs i => ⟨hθ s hs i, Iff.rfl⟩⟩
  | insert m T hmT ih =>
    obtain ⟨x, y, hG, hS⟩ := ih
    exact pgen_step S θ x0 y0 x y hθ T m hmT hG hS

theorem exists_generic_perturb {N : ℕ} (x y : Fin N → ℝ) (S : Finset ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ s ∈ S, ∀ i, s * x i - y i ≠ θ s) :
    ∃ x' y' : Fin N → ℝ, Function.Injective x' ∧
      (∀ i j k l, i ≠ j → k ≠ l → ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
        cslope x' y' i j ≠ cslope x' y' k l) ∧
      (∀ i j, i ≠ j → cslope x' y' i j ∉ S) ∧
      (∀ s ∈ S, ∀ i, s * x' i - y' i ≠ θ s ∧ (θ s < s * x' i - y' i ↔ θ s < s * x i - y i)) := by
  obtain ⟨x', y', ⟨h1, h2, h3⟩, hs⟩ := pgen_all S θ x y hθ Finset.univ
  refine ⟨x', y', ?_, ?_, ?_, hs⟩
  · intro i j hij
    by_contra hne
    exact h1 i (Finset.mem_univ _) j (Finset.mem_univ _) hne hij
  · intro i j k l hij hkl hne
    exact h2 i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _) l (Finset.mem_univ _)
      hij hkl hne
  · intro i j hij
    exact h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij

end Halving.Flags
