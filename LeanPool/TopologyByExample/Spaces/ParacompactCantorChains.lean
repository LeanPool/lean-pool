/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Nat
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PointAttachment
public import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD

/-!
# Paracompact non-compact strongly connected biconnected spaces

This file constructs three ZFC examples of non-compact, paracompact, strongly connected,
biconnected spaces (all non-Hausdorff and non-locally-connected):

1. `TopologyByExample.DispersionCantorChain`: `{apex} ⊔ (ℕ × C)` where `C = ℕ → Bool` is the
   Cantor space. Even layers `2n` are open copies of `C`; neighbourhoods of `apex` omit only
   finitely many points of layer `0`; and neighbourhoods of `(2n + 1, c)` contain an open
   neighbourhood `W` of `c` in layer `2n + 1` together with punctured neighbourhoods `W \ {c}` in
   layers `2n` and `2n + 2`. This space is T₁, not Hausdorff, not compact, paracompact, strongly
   connected, totally path disconnected, not locally connected, and has `apex` as a dispersion
   point.
2. `TopologyByExample.AttachedDispersionCantorChain`: `PointAttachment DispersionCantorChain.apex`,
   attaching an open point specializing to `apex`. This space is T₀, not T₁, not normal, not
   compact, paracompact, strongly connected, not path connected, not locally connected, not totally
   path disconnected, and has `PointAttachment.base apex apex` as a dispersion point.
3. `TopologyByExample.UltrafilterCantorChain`: `(ℕ ∪ {∞}) ⊔ (ℕ × C)` built from `hyperfilter ℕ`
   and an infinite alternating chain of Cantor sets. This space is T₁, not Hausdorff, not compact,
   paracompact, strongly connected, biconnected, dispersion-free, totally path disconnected, and
   not locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ### Shared helpers for the Cantor space `ℕ → Bool` -/

section CantorHelpers

/-- Every nonempty open subset of `ℕ → Bool` contains a point different from a given point. -/
private theorem cantor_exists_ne_of_isOpen {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {c : ℕ → Bool} (hcW : c ∈ W) : ∃ c' ∈ W, c' ≠ c := by
  obtain ⟨I, U, hUo, hsub⟩ := isOpen_pi_iff.mp hWo c hcW
  let N : ℕ := I.sup id + 1
  have hN : N ∉ I := fun h ↦ by
    have : N ≤ I.sup id := Finset.le_sup (f := id) h
    omega
  let c' : ℕ → Bool := Function.update c N (!c N)
  refine ⟨c', hsub ?_, fun h ↦ ?_⟩
  · intro i hi
    have hiN : i ≠ N := fun h ↦ hN (h ▸ hi)
    simpa [c', hiN] using (hUo i hi).2
  · have := congrFun h N
    simp [c'] at this

/-- Every nonempty open subset of `ℕ → Bool` is infinite. -/
private theorem cantor_infinite_of_isOpen {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    (hWne : W.Nonempty) : W.Infinite := by
  intro hfin
  obtain ⟨c, hcW⟩ := hWne
  have hopen : IsOpen (W \ (W \ {c})) :=
    hWo.sdiff ((hfin.sdiff).isClosed)
  have hsing : W \ (W \ {c}) = {c} := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨hxW, h⟩
      by_contra hne
      exact h ⟨hxW, hne⟩
    · rintro rfl
      exact ⟨hcW, fun h ↦ h.2 rfl⟩
  rw [hsing] at hopen
  obtain ⟨c', hc', hne⟩ := cantor_exists_ne_of_isOpen hopen (mem_singleton c)
  exact hne (mem_singleton_iff.mp hc')

/-- Coordinate slices of `ℕ → Bool` are open. -/
private theorem isOpen_coord_eq (k : ℕ) (b : Bool) : IsOpen {c : ℕ → Bool | c k = b} :=
  (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)

/-- Complements of coordinate slices of `ℕ → Bool` are open. -/
private theorem isOpen_coord_ne (k : ℕ) (b : Bool) : IsOpen {c : ℕ → Bool | c k ≠ b} :=
  (isOpen_discrete ({b}ᶜ : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)

/-- Every strongly connected space is preconnected. -/
private theorem preconnectedSpace_of_stronglyConnected {X : Type*} [TopologicalSpace X]
    [StronglyConnectedSpace X] : PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.mpr fun U hcl ↦ ?_
  classical
  let f : C(X, ℝ) :=
    ⟨fun x ↦ if x ∈ U then (1 : ℝ) else 0, by
      rw [continuous_def]
      intro V _
      have hEq : (fun x ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V =
          (if (1 : ℝ) ∈ V then U else ∅) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
        ext x
        by_cases hx : x ∈ U <;> simp [hx]
      rw [hEq]
      apply IsOpen.union
      · split_ifs
        · exact hcl.isOpen
        · exact isOpen_empty
      · split_ifs
        · exact hcl.isClosed.isOpen_compl
        · exact isOpen_empty⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl rfl
  · right
    refine eq_univ_of_forall fun x ↦ ?_
    have heq := StronglyConnectedSpace.apply_eq_apply f x x₀
    by_contra hx
    simp [f, hx, hx₀] at heq

end CantorHelpers

/-! ### 1. `DispersionCantorChain` -/

/-- `{apex} ⊔ (ℕ × C)` (`C = ℕ → Bool`), giving a ZFC non-compact, paracompact, T₁, non-Hausdorff,
strongly connected, totally path disconnected space with a dispersion point. -/
inductive DispersionCantorChain : Type where
  /-- The global dispersion point. -/
  | apex
  /-- A point of layer `m` indexed by `c : ℕ → Bool`. -/
  | layer (m : ℕ) (c : ℕ → Bool)

namespace DispersionCantorChain

/-- Topology on `DispersionCantorChain`. -/
instance instTopologicalSpace : TopologicalSpace DispersionCantorChain where
  IsOpen U :=
    (∀ m : ℕ, IsOpen {c : ℕ → Bool | layer m c ∈ U}) ∧
    (apex ∈ U → {c : ℕ → Bool | layer 0 c ∉ U}.Finite) ∧
    (∀ n : ℕ, ∀ c : ℕ → Bool, layer (2 * n + 1) c ∈ U →
      ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
        ∀ c' ∈ W, c' ≠ c → layer (2 * n) c' ∈ U ∧ layer (2 * n + 2) c' ∈ U)
  isOpen_univ :=
    ⟨fun _ ↦ isOpen_univ, fun _ ↦ by simp,
      fun _ _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun m ↦ (h₁.1 m).inter (h₂.1 m), fun hap ↦ ?_, fun n c hc ↦ ?_⟩
    · have hsub : {c : ℕ → Bool | layer 0 c ∉ U₁ ∩ U₂} ⊆
          {c : ℕ → Bool | layer 0 c ∉ U₁} ∪ {c : ℕ → Bool | layer 0 c ∉ U₂} := fun c hc ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ hc ⟨not_not.mp h1, h2⟩
      exact ((h₁.2.1 hap.1).union (h₂.2.1 hap.2)).subset hsub
    · obtain ⟨W₁, hW₁o, hcW₁, hW₁⟩ := h₁.2.2 n c hc.1
      obtain ⟨W₂, hW₂o, hcW₂, hW₂⟩ := h₂.2.2 n c hc.2
      exact ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hcW₁, hcW₂⟩, fun c' hc' hne ↦
        ⟨⟨(hW₁ c' hc'.1 hne).1, (hW₂ c' hc'.2 hne).1⟩,
          ⟨(hW₁ c' hc'.1 hne).2, (hW₂ c' hc'.2 hne).2⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun m ↦ ?_, fun ⟨U, hUS, hapU⟩ ↦ ?_, fun n c ⟨U, hUS, hcU⟩ ↦ ?_⟩
    · have heq : {c : ℕ → Bool | layer m c ∈ ⋃₀ S} =
          ⋃ U ∈ S, {c : ℕ → Bool | layer m c ∈ U} := by
        ext c; simp
      rw [heq]
      exact isOpen_biUnion fun U hUS ↦ (hS U hUS).1 m
    · exact ((hS U hUS).2.1 hapU).subset fun c hc hcU ↦ hc ⟨U, hUS, hcU⟩
    · obtain ⟨W, hWo, hcW, hW⟩ := (hS U hUS).2.2 n c hcU
      exact ⟨W, hWo, hcW, fun c' hc' hne ↦
        ⟨⟨U, hUS, (hW c' hc' hne).1⟩, ⟨U, hUS, (hW c' hc' hne).2⟩⟩⟩

/-- Open sets in `DispersionCantorChain`. -/
theorem isOpen_iff {U : Set DispersionCantorChain} :
    IsOpen U ↔
      (∀ m : ℕ, IsOpen {c : ℕ → Bool | layer m c ∈ U}) ∧
      (apex ∈ U → {c : ℕ → Bool | layer 0 c ∉ U}.Finite) ∧
      (∀ n : ℕ, ∀ c : ℕ → Bool, layer (2 * n + 1) c ∈ U →
        ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
          ∀ c' ∈ W, c' ≠ c → layer (2 * n) c' ∈ U ∧ layer (2 * n + 2) c' ∈ U) :=
  Iff.rfl

instance : Nonempty DispersionCantorChain := ⟨apex⟩

instance : Nontrivial DispersionCantorChain :=
  ⟨⟨apex, layer 0 (fun _ ↦ false), fun h ↦ by cases h⟩⟩

/-- `DispersionCantorChain` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton DispersionCantorChain :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- Each layer map `c ↦ layer m c` is continuous. -/
theorem continuous_layer (m : ℕ) : Continuous (layer m) :=
  continuous_def.mpr fun _ hU ↦ hU.1 m

/-- `DispersionCantorChain` is T₁. -/
instance t1Space : T1Space DispersionCantorChain := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | apex =>
    refine ⟨fun m ↦ by
        have heq : {c : ℕ → Bool | layer m c ∈ ({apex}ᶜ : Set DispersionCantorChain)} = univ := by
          ext c; simp
        rw [heq]; exact isOpen_univ,
      fun h ↦ (h rfl).elim,
      fun n c _ ↦ ⟨univ, isOpen_univ, mem_univ c, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩
  | layer k c₀ =>
    refine ⟨fun m ↦ ?_, fun _ ↦ ?_, fun n c _ ↦ ?_⟩
    · by_cases hmk : m = k
      · subst hmk
        have heq : {c : ℕ → Bool | layer m c ∈ ({layer m c₀}ᶜ : Set DispersionCantorChain)} =
            {c₀}ᶜ := by
          ext c; simp
        rw [heq]; exact isClosed_singleton.isOpen_compl
      · have heq : {c : ℕ → Bool | layer m c ∈ ({layer k c₀}ᶜ : Set DispersionCantorChain)} =
            univ := by
          ext c; simp [hmk]
        rw [heq]; exact isOpen_univ
    · refine (finite_singleton c₀).subset fun c hc ↦ ?_
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, layer.injEq] at hc
      exact hc.2
    · by_cases hcc : c = c₀
      · subst hcc
        refine ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne ↦ ⟨?_, ?_⟩⟩
        · intro h; exact hne (layer.inj h).2
        · intro h; exact hne (layer.inj h).2
      · refine ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, fun c' hc' _ ↦ ⟨?_, ?_⟩⟩
        · intro h; exact hc' (layer.inj h).2
        · intro h; exact hc' (layer.inj h).2

/-- The open star of `apex`: `{apex} ∪ layer 0 '' univ`. -/
def apexStar : Set DispersionCantorChain :=
  {x | x = apex ∨ ∃ c : ℕ → Bool, x = layer 0 c}

/-- `apexStar` is open. -/
theorem isOpen_apexStar : IsOpen apexStar := by
  refine ⟨fun m ↦ ?_, fun _ ↦ ?_, fun n c hc ↦ ?_⟩
  · by_cases hm : m = 0
    · subst hm
      have heq : {c : ℕ → Bool | layer 0 c ∈ apexStar} = univ := by
        ext c; simp [apexStar]
      rw [heq]; exact isOpen_univ
    · have heq : {c : ℕ → Bool | layer m c ∈ apexStar} = ∅ := by
        ext c; simp [apexStar, hm]
      rw [heq]; exact isOpen_empty
  · exact finite_empty.subset fun c hc ↦ (hc (Or.inr ⟨c, rfl⟩)).elim
  · rcases hc with h | ⟨_, h⟩
    · cases h
    · have := (layer.inj h).1; omega

/-- Even layer `2 * n`: `{layer (2 * n) c | c : ℕ → Bool}`. -/
def evenLayer (n : ℕ) : Set DispersionCantorChain :=
  range (layer (2 * n))

/-- `evenLayer n` is open. -/
theorem isOpen_evenLayer (n : ℕ) : IsOpen (evenLayer n) := by
  refine ⟨fun m ↦ ?_, (fun ⟨_, h⟩ ↦ by cases h), fun k c ⟨_, h⟩ ↦ ?_⟩
  · by_cases hm : m = 2 * n
    · subst hm
      have heq : {c : ℕ → Bool | layer (2 * n) c ∈ evenLayer n} = univ := by
        ext c; simp [evenLayer]
      rw [heq]; exact isOpen_univ
    · have heq : {c : ℕ → Bool | layer m c ∈ evenLayer n} = ∅ := by
        ext c
        simp only [evenLayer, mem_ofPred_eq, mem_range, layer.injEq, mem_empty_iff_false,
          iff_false, not_exists]
        intro _ h; exact hm h.1.symm
      rw [heq]; exact isOpen_empty
  · have := (layer.inj h).1; omega

/-- The open star of odd layer `2 * n + 1`: layers `2 * n`, `2 * n + 1`, and `2 * n + 2`. -/
def oddStar (n : ℕ) : Set DispersionCantorChain :=
  {x | ∃ c : ℕ → Bool, x = layer (2 * n) c ∨ x = layer (2 * n + 1) c ∨ x = layer (2 * n + 2) c}

/-- `oddStar n` is open. -/
theorem isOpen_oddStar (n : ℕ) : IsOpen (oddStar n) := by
  refine ⟨fun m ↦ ?_, ?_, fun k c hc ↦ ?_⟩
  · by_cases hm : m = 2 * n ∨ m = 2 * n + 1 ∨ m = 2 * n + 2
    · have heq : {c : ℕ → Bool | layer m c ∈ oddStar n} = univ := by
        ext c
        simp only [oddStar, mem_ofPred_eq, mem_univ, iff_true]
        rcases hm with rfl | rfl | rfl
        · exact ⟨c, Or.inl rfl⟩
        · exact ⟨c, Or.inr (Or.inl rfl)⟩
        · exact ⟨c, Or.inr (Or.inr rfl)⟩
      rw [heq]; exact isOpen_univ
    · have heq : {c : ℕ → Bool | layer m c ∈ oddStar n} = ∅ := by
        ext c
        simp only [oddStar, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
        rintro _ (h | h | h)
        · exact hm (Or.inl (layer.inj h).1)
        · exact hm (Or.inr (Or.inl (layer.inj h).1))
        · exact hm (Or.inr (Or.inr (layer.inj h).1))
      rw [heq]; exact isOpen_empty
  · rintro ⟨_, h | h | h⟩ <;> cases h
  · have hkn : k = n := by
      rcases hc with ⟨_, h | h | h⟩
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
    subst hkn
    exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ _ ↦
      ⟨⟨c', Or.inl rfl⟩, ⟨c', Or.inr (Or.inr rfl)⟩⟩⟩

/-- `DispersionCantorChain` is not compact: `{apexStar} ∪ {oddStar n | n : ℕ}` has no finite
subcover. -/
theorem not_compactSpace : ¬CompactSpace DispersionCantorChain := by
  intro hc
  let U : Option ℕ → Set DispersionCantorChain := fun
    | none => apexStar
    | some n => oddStar n
  have hUo : ∀ i, IsOpen (U i) := fun
    | none => isOpen_apexStar
    | some n => isOpen_oddStar n
  have hcov : (univ : Set DispersionCantorChain) ⊆ ⋃ i, U i := fun x _ ↦ by
    cases x with
    | apex => exact mem_iUnion.mpr ⟨none, Or.inl rfl⟩
    | layer m c =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact mem_iUnion.mpr ⟨some k, ⟨c, Or.inl (by ring_nf)⟩⟩
      · exact mem_iUnion.mpr ⟨some k, ⟨c, Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  let M : ℕ := s.sup (fun i ↦ i.getD 0) + 1
  obtain ⟨i, his, hiM⟩ := mem_iUnion₂.mp (hs (mem_univ (layer (2 * M + 1) (fun _ ↦ false))))
  cases i with
  | none =>
    rcases hiM with h | ⟨_, h⟩
    · cases h
    · have := (layer.inj h).1; omega
  | some n =>
    have hle : n ≤ s.sup (fun j ↦ j.getD 0) :=
      Finset.le_sup (f := fun j : Option ℕ ↦ j.getD 0) his
    rcases hiM with ⟨_, h | h | h⟩
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega

/-- `DispersionCantorChain` is paracompact. -/
instance paracompactSpace : ParacompactSpace DispersionCantorChain := by
  classical
  refine paracompactSpace_iff_sets.mpr fun 𝒰 h𝒰o h𝒰cov ↦ ?_
  have hpick : ∀ x : DispersionCantorChain, ∃ U ∈ 𝒰, x ∈ U :=
    fun x ↦ mem_sUnion.mp (h𝒰cov ▸ mem_univ x)
  choose U_of hU_mem hU_in using hpick
  let W_apex : Set DispersionCantorChain := U_of apex ∩ apexStar
  have hW_apex_o : IsOpen W_apex := (h𝒰o _ (hU_mem apex)).inter isOpen_apexStar
  let F₀ : Set (ℕ → Bool) := {c | layer 0 c ∉ W_apex}
  have hF₀_fin : F₀.Finite := by
    refine ((h𝒰o _ (hU_mem apex)).2.1 (hU_in apex)).subset fun c hc hcU ↦ ?_
    exact hc ⟨hcU, Or.inr ⟨c, rfl⟩⟩
  let W₀ : (ℕ → Bool) → Set DispersionCantorChain := fun c ↦ U_of (layer 0 c) ∩ evenLayer 0
  have hW₀_o (c : ℕ → Bool) : IsOpen (W₀ c) :=
    (h𝒰o _ (hU_mem (layer 0 c))).inter (isOpen_evenLayer 0)
  have hodd_cov : ∀ n : ℕ, ∃ t : Set (Set DispersionCantorChain),
      t ⊆ 𝒰 ∧ t.Finite ∧ range (layer (2 * n + 1)) ⊆ ⋃₀ t := by
    intro n
    have hcomp : IsCompact (range (layer (2 * n + 1))) := by
      rw [← image_univ]; exact isCompact_univ.image (continuous_layer (2 * n + 1))
    obtain ⟨t, ht𝒰, htfin, htcov⟩ := hcomp.elim_finite_subcover_image (c := id)
      (fun u hu ↦ h𝒰o u hu) (by simp only [id, ← sUnion_eq_biUnion, h𝒰cov, subset_univ])
    exact ⟨t, ht𝒰, htfin, by simpa only [sUnion_eq_biUnion, id] using htcov⟩
  choose t_odd ht_odd_sub ht_odd_fin ht_odd_cov using hodd_cov
  have heven_cov : ∀ n : ℕ, ∃ t : Set (Set DispersionCantorChain),
      t ⊆ 𝒰 ∧ t.Finite ∧ range (layer (2 * (n + 1))) ⊆ ⋃₀ t := by
    intro n
    have hcomp : IsCompact (range (layer (2 * (n + 1)))) := by
      rw [← image_univ]; exact isCompact_univ.image (continuous_layer (2 * (n + 1)))
    obtain ⟨t, ht𝒰, htfin, htcov⟩ := hcomp.elim_finite_subcover_image (c := id)
      (fun u hu ↦ h𝒰o u hu) (by simp only [id, ← sUnion_eq_biUnion, h𝒰cov, subset_univ])
    exact ⟨t, ht𝒰, htfin, by simpa only [sUnion_eq_biUnion, id] using htcov⟩
  choose t_even ht_even_sub ht_even_fin ht_even_cov using heven_cov
  let 𝒱_top : Set (Set DispersionCantorChain) := insert W_apex (W₀ '' F₀)
  let 𝒱_odd (n : ℕ) : Set (Set DispersionCantorChain) := (fun U ↦ U ∩ oddStar n) '' t_odd n
  let 𝒱_even (n : ℕ) : Set (Set DispersionCantorChain) :=
    (fun U ↦ U ∩ evenLayer (n + 1)) '' t_even n
  let 𝒱 : Set (Set DispersionCantorChain) :=
    𝒱_top ∪ (⋃ n : ℕ, 𝒱_odd n) ∪ (⋃ n : ℕ, 𝒱_even n)
  have h𝒱_top_fin : 𝒱_top.Finite := (hF₀_fin.image W₀).insert W_apex
  have h𝒱_odd_fin (n : ℕ) : (𝒱_odd n).Finite := (ht_odd_fin n).image _
  have h𝒱_even_fin (n : ℕ) : (𝒱_even n).Finite := (ht_even_fin n).image _
  refine ⟨𝒱, ?_, ?_, locallyFinite_subtype_iff.mpr ?_, ?_⟩
  · rintro V (((rfl | ⟨c, -, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩)
    · exact hW_apex_o
    · exact hW₀_o c
    · exact (h𝒰o U (ht_odd_sub n hU)).inter (isOpen_oddStar n)
    · exact (h𝒰o U (ht_even_sub n hU)).inter (isOpen_evenLayer (n + 1))
  · refine eq_univ_of_forall fun x ↦ ?_
    cases x with
    | apex =>
      exact mem_sUnion.mpr ⟨W_apex, Or.inl (Or.inl (mem_insert _ _)), hU_in apex, Or.inl rfl⟩
    | layer m c =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases k with _ | k
        · by_cases h0 : layer 0 c ∈ W_apex
          · exact mem_sUnion.mpr ⟨W_apex, Or.inl (Or.inl (mem_insert _ _)), h0⟩
          · exact mem_sUnion.mpr ⟨W₀ c, Or.inl (Or.inl (mem_insert_of_mem _ ⟨c, h0, rfl⟩)),
              hU_in (layer 0 c), c, rfl⟩
        · have heq : k + 1 + (k + 1) = 2 * (k + 1) := by ring
          rw [heq]
          obtain ⟨U, hUt, hcU⟩ := mem_sUnion.mp (ht_even_cov k ⟨c, rfl⟩)
          exact mem_sUnion.mpr ⟨U ∩ evenLayer (k + 1),
            Or.inr (mem_iUnion.mpr ⟨k, U, hUt, rfl⟩), hcU, c, rfl⟩
      · obtain ⟨U, hUt, hcU⟩ := mem_sUnion.mp (ht_odd_cov k ⟨c, rfl⟩)
        exact mem_sUnion.mpr ⟨U ∩ oddStar k,
          Or.inl (Or.inr (mem_iUnion.mpr ⟨k, U, hUt, rfl⟩)), hcU, c, Or.inr (Or.inl rfl)⟩
  · have hbound : ∀ (N : Set DispersionCantorChain) (B : ℕ),
        (∀ y ∈ N, y = apex ∨ ∃ m ≤ B, ∃ c, y = layer m c) →
        {V ∈ 𝒱 | (V ∩ N).Nonempty}.Finite := by
      intro N B hB
      have hsub : {V ∈ 𝒱 | (V ∩ N).Nonempty} ⊆
          𝒱_top ∪ (⋃ n ∈ Iic B, 𝒱_odd n) ∪ (⋃ n ∈ Iic B, 𝒱_even n) := by
        rintro V ⟨(hVtop | hVodd) | hVeven, y, hyV, hyN⟩
        · exact Or.inl (Or.inl hVtop)
        · obtain ⟨_, ⟨n, rfl⟩, U, hUt, rfl⟩ := hVodd
          have hnB : n ≤ B := by
            rcases hB y hyN with rfl | ⟨m, hmB, c, rfl⟩
            · rcases hyV.2 with ⟨_, h | h | h⟩ <;> cases h
            · rcases hyV.2 with ⟨_, h | h | h⟩
              · have := (layer.inj h).1; omega
              · have := (layer.inj h).1; omega
              · have := (layer.inj h).1; omega
          exact Or.inl (Or.inr (mem_biUnion (mem_Iic.mpr hnB) ⟨U, hUt, rfl⟩))
        · obtain ⟨_, ⟨n, rfl⟩, U, hUt, rfl⟩ := hVeven
          have hnB : n ≤ B := by
            rcases hB y hyN with rfl | ⟨m, hmB, c, rfl⟩
            · obtain ⟨_, h⟩ := hyV.2; cases h
            · obtain ⟨_, h⟩ := hyV.2
              have := (layer.inj h).1; omega
          exact Or.inr (mem_biUnion (mem_Iic.mpr hnB) ⟨U, hUt, rfl⟩)
      exact ((h𝒱_top_fin.union ((finite_Iic B).biUnion fun n _ ↦ h𝒱_odd_fin n)).union
        ((finite_Iic B).biUnion fun n _ ↦ h𝒱_even_fin n)).subset hsub
    intro x
    cases x with
    | apex =>
      refine ⟨apexStar, isOpen_apexStar.mem_nhds (Or.inl rfl), hbound apexStar 0 ?_⟩
      rintro y (rfl | ⟨c, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, le_rfl, c, rfl⟩
    | layer m c =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : k + k = 2 * k := by ring
        rw [heq]
        refine ⟨evenLayer k, (isOpen_evenLayer k).mem_nhds ⟨c, rfl⟩,
          hbound (evenLayer k) (2 * k) ?_⟩
        rintro _ ⟨c', rfl⟩
        exact Or.inr ⟨2 * k, le_rfl, c', rfl⟩
      · refine ⟨oddStar k, (isOpen_oddStar k).mem_nhds ⟨c, Or.inr (Or.inl rfl)⟩,
          hbound (oddStar k) (2 * k + 2) ?_⟩
        rintro _ ⟨c', rfl | rfl | rfl⟩
        · exact Or.inr ⟨2 * k, by omega, c', rfl⟩
        · exact Or.inr ⟨2 * k + 1, by omega, c', rfl⟩
        · exact Or.inr ⟨2 * k + 2, le_rfl, c', rfl⟩
  · rintro V (((rfl | ⟨c, -, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩)
    · exact ⟨U_of apex, hU_mem apex, inter_subset_left⟩
    · exact ⟨U_of (layer 0 c), hU_mem (layer 0 c), inter_subset_left⟩
    · exact ⟨U, ht_odd_sub n hU, inter_subset_left⟩
    · exact ⟨U, ht_even_sub n hU, inter_subset_left⟩

/-- `DispersionCantorChain` is strongly connected. -/
instance stronglyConnectedSpace : StronglyConnectedSpace DispersionCantorChain := by
  refine ⟨fun f x y ↦ ?_⟩
  have h0 : ∀ c : ℕ → Bool, f (layer 0 c) = f apex := by
    intro c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfc, hfa, hdisj⟩ := t2_separation hne
    have hinf : ({c' : ℕ → Bool | f (layer 0 c') ∈ U}).Infinite :=
      cantor_infinite_of_isOpen ((hUo.preimage f.continuous).1 0) ⟨c, hfc⟩
    have hfin : ({c' : ℕ → Bool | f (layer 0 c') ∉ V}).Finite :=
      (hVo.preimage f.continuous).2.1 hfa
    obtain ⟨c', hc'U, hc'V⟩ := (hinf.sdiff hfin).nonempty
    exact Set.disjoint_left.mp hdisj hc'U (not_not.mp hc'V)
  have hstep_left : ∀ n : ℕ, ∀ c : ℕ → Bool, f (layer (2 * n + 1) c) = f (layer (2 * n) c) := by
    intro n c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWo, hcW, hW⟩ := (hUo.preimage f.continuous).2.2 n c h1
    have hV0 : IsOpen {c' : ℕ → Bool | f (layer (2 * n) c') ∈ V} :=
      (hVo.preimage f.continuous).1 (2 * n)
    obtain ⟨c', ⟨hc'W, hc'V⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hWo.inter hV0) ⟨hcW, h2⟩
    exact Set.disjoint_left.mp hdisj (hW c' hc'W hne').1 hc'V
  have hstep_right : ∀ n : ℕ, ∀ c : ℕ → Bool,
      f (layer (2 * n + 2) c) = f (layer (2 * n + 1) c) := by
    intro n c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hne
    have hU2 : IsOpen {c' : ℕ → Bool | f (layer (2 * n + 2) c') ∈ U} :=
      (hUo.preimage f.continuous).1 (2 * n + 2)
    obtain ⟨W, hWo, hcW, hW⟩ := (hVo.preimage f.continuous).2.2 n c h2
    obtain ⟨c', ⟨hc'U, hc'W⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hU2.inter hWo) ⟨h1, hcW⟩
    exact Set.disjoint_left.mp hdisj hc'U (hW c' hc'W hne').2
  have hlayer : ∀ m : ℕ, ∀ c : ℕ → Bool, f (layer m c) = f apex := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro c
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : k + k + 1 = 2 * k + 1 := by ring
        rw [heq, hstep_left k c]
        simpa [show k + k = 2 * k by ring] using ih c
      · have heq : 2 * k + 1 + 1 = 2 * k + 2 := by ring
        rw [heq, hstep_right k c]
        exact ih c
  have hall : ∀ z : DispersionCantorChain, f z = f apex := fun z ↦ by
    cases z with
    | apex => rfl
    | layer m c => exact hlayer m c
  exact (hall x).trans (hall y).symm

/-- `DispersionCantorChain` is connected. -/
instance connectedSpace : ConnectedSpace DispersionCantorChain :=
  have : PreconnectedSpace DispersionCantorChain :=
    preconnectedSpace_of_stronglyConnected
  ⟨inferInstance⟩

/-- `DispersionCantorChain` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space DispersionCantorChain := by
  intro _
  let c₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ :=
    t2_separation (show layer 0 c₀ ≠ apex from fun h ↦ by cases h)
  have hinf : ({c : ℕ → Bool | layer 0 c ∈ U}).Infinite :=
    cantor_infinite_of_isOpen (hUo.1 0) ⟨c₀, h1⟩
  have hfin : ({c : ℕ → Bool | layer 0 c ∉ V}).Finite := hVo.2.1 h2
  obtain ⟨c', hc'U, hc'V⟩ := (hinf.sdiff hfin).nonempty
  exact Set.disjoint_left.mp hdisj hc'U (not_not.mp hc'V)

/-- `DispersionCantorChain` is not normal. -/
theorem not_normalSpace : ¬NormalSpace DispersionCantorChain := by
  intro _
  let c₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := normal_separation
    (isClosed_singleton (x := layer 0 c₀)) (isClosed_singleton (x := apex))
    (disjoint_singleton.mpr (fun h ↦ by cases h))
  have hinf : ({c : ℕ → Bool | layer 0 c ∈ U}).Infinite :=
    cantor_infinite_of_isOpen (hUo.1 0) ⟨c₀, h1 rfl⟩
  have hfin : ({c : ℕ → Bool | layer 0 c ∉ V}).Finite := hVo.2.1 (h2 rfl)
  obtain ⟨c', hc'U, hc'V⟩ := (hinf.sdiff hfin).nonempty
  exact Set.disjoint_left.mp hdisj hc'U (not_not.mp hc'V)

/-- Removing `apex` from `DispersionCantorChain` leaves a totally disconnected subspace. -/
theorem isTotallyDisconnected_compl_apex :
    IsTotallyDisconnected ({apex}ᶜ : Set DispersionCantorChain) := by
  intro S hSsub hSpc
  have hno_iso : ∀ x ∈ S, ∀ U : Set DispersionCantorChain,
      IsOpen U → U ∩ S = {x} → S.Subsingleton := by
    intro x hxS U hUo hUS
    have hpcS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hSpc
    have hclopen : IsClopen ((Subtype.val : S → DispersionCantorChain) ⁻¹' {x}) := by
      refine ⟨isClosed_singleton.preimage continuous_subtype_val, ?_⟩
      have heq : (Subtype.val : S → DispersionCantorChain) ⁻¹' {x} =
          (Subtype.val : S → DispersionCantorChain) ⁻¹' U := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ h ▸ (hUS ▸ mem_singleton x).1, fun h ↦ mem_singleton_iff.mp (hUS ▸ ⟨h, hy⟩)⟩
      rw [heq]
      exact hUo.preimage continuous_subtype_val
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      have : (⟨x, hxS⟩ : S) ∈ (∅ : Set S) := hemp ▸ rfl
      exact this
    · intro a ha b hb
      have ha' : a = x := by
        have : (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set DispersionCantorChain) := by
          rw [huniv]; trivial
        exact this
      have hb' : b = x := by
        have : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set DispersionCantorChain) := by
          rw [huniv]; trivial
        exact this
      exact ha'.trans hb'.symm
  have hopen_cyl : ∀ W : Set (ℕ → Bool), IsOpen W →
      IsOpen ({x : DispersionCantorChain | ∃ m c, c ∈ W ∧ x = layer m c}) := by
    intro W hWo
    refine ⟨fun m ↦ ?_, (fun ⟨_, _, _, h⟩ ↦ by cases h), fun n c ⟨m, c', hc'W, h⟩ ↦ ?_⟩
    · have heq : {c : ℕ → Bool | layer m c ∈
          {x : DispersionCantorChain | ∃ m' c', c' ∈ W ∧ x = layer m' c'} } = W := by
        ext c
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨_, c', hc', h⟩; exact (layer.inj h).2 ▸ hc'
        · intro hc; exact ⟨m, c, hc, rfl⟩
      rw [heq]; exact hWo
    · have hcW : c ∈ W := (layer.inj h).2 ▸ hc'W
      exact ⟨W, hWo, hcW, fun c'' hc'' _ ↦ ⟨⟨2 * n, c'', hc'', rfl⟩, ⟨2 * n + 2, c'', hc'', rfl⟩⟩⟩
  let coord : DispersionCantorChain → (ℕ → Bool) := fun
    | .layer _ c => c
    | .apex => fun _ ↦ false
  have hcoord : ∀ x ∈ S, ∀ y ∈ S, coord x = coord y := by
    intro x hxS y hyS
    funext k
    by_contra hne
    let U₁ : Set DispersionCantorChain :=
      {z | ∃ m c, c k = coord x k ∧ z = layer m c}
    let U₂ : Set DispersionCantorChain :=
      {z | ∃ m c, c k ≠ coord x k ∧ z = layer m c}
    have hU₁o : IsOpen U₁ := hopen_cyl _ (isOpen_coord_eq k (coord x k))
    have hU₂o : IsOpen U₂ := hopen_cyl _ (isOpen_coord_ne k (coord x k))
    have hcov : S ⊆ U₁ ∪ U₂ := fun z hzS ↦ by
      cases z with
      | apex => exact (hSsub hzS rfl).elim
      | layer m c =>
        by_cases h : c k = coord x k
        · exact Or.inl ⟨m, c, h, rfl⟩
        · exact Or.inr ⟨m, c, h, rfl⟩
    have hxU₁ : x ∈ U₁ := by
      cases x with
      | apex => exact (hSsub hxS rfl).elim
      | layer m c => exact ⟨m, c, rfl, rfl⟩
    have hyU₂ : y ∈ U₂ := by
      cases y with
      | apex => exact (hSsub hyS rfl).elim
      | layer m c => exact ⟨m, c, Ne.symm hne, rfl⟩
    obtain ⟨z, -, ⟨_, c₁, h1, hz1⟩, ⟨_, c₂, h2, hz2⟩⟩ :=
      hSpc U₁ U₂ hU₁o hU₂o hcov ⟨x, hxS, hxU₁⟩ ⟨y, hyS, hyU₂⟩
    have hc : c₁ = c₂ := (layer.inj (hz1.symm.trans hz2)).2
    exact h2 (hc ▸ h1)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀S⟩
  · exact subsingleton_empty
  cases x₀ with
  | apex => exact (hSsub hx₀S rfl).elim
  | layer m₀ c₀ =>
    have hS_fibre : ∀ z ∈ S, ∃ m : ℕ, z = layer m c₀ := by
      intro z hzS
      cases z with
      | apex => exact (hSsub hzS rfl).elim
      | layer m c =>
        have hcc : c = c₀ := hcoord (layer m c) hzS (layer m₀ c₀) hx₀S
        exact ⟨m, hcc ▸ rfl⟩
    rcases Nat.even_or_odd m₀ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have heq : k + k = 2 * k := by ring
      rw [heq] at hx₀S
      refine hno_iso (layer (2 * k) c₀) hx₀S (evenLayer k) (isOpen_evenLayer k) ?_
      ext z
      simp only [evenLayer, mem_inter_iff, mem_range, mem_singleton_iff]
      constructor
      · rintro ⟨⟨c, rfl⟩, hzS⟩
        obtain ⟨m, hm⟩ := hS_fibre _ hzS
        have hc : c = c₀ := (layer.inj hm).2
        rw [hc]
      · rintro rfl; exact ⟨⟨c₀, rfl⟩, hx₀S⟩
    · let U : Set DispersionCantorChain :=
        {z | (∃ c, z = layer (2 * k + 1) c) ∨
          (∃ c ≠ c₀, z = layer (2 * k) c ∨ z = layer (2 * k + 2) c)}
      have hUo : IsOpen U := by
        refine ⟨fun m ↦ ?_, ?_, fun n c hc ↦ ?_⟩
        · by_cases h1 : m = 2 * k + 1
          · subst h1
            have heq : {c : ℕ → Bool | layer (2 * k + 1) c ∈ U} = univ := by
              ext c; simp [U]
            rw [heq]; exact isOpen_univ
          · by_cases h2 : m = 2 * k ∨ m = 2 * k + 2
            · have heq : {c : ℕ → Bool | layer m c ∈ U} = {c₀}ᶜ := by
                ext c
                simp only [U, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
                constructor
                · rintro (⟨_, h⟩ | ⟨c', hc', h | h⟩)
                  · exact (h1 (layer.inj h).1).elim
                  · exact (layer.inj h).2 ▸ hc'
                  · exact (layer.inj h).2 ▸ hc'
                · intro hc
                  rcases h2 with rfl | rfl
                  · exact Or.inr ⟨c, hc, Or.inl rfl⟩
                  · exact Or.inr ⟨c, hc, Or.inr rfl⟩
              rw [heq]; exact isClosed_singleton.isOpen_compl
            · have heq : {c : ℕ → Bool | layer m c ∈ U} = ∅ := by
                ext c
                simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false]
                rintro (⟨_, h⟩ | ⟨_, _, h | h⟩)
                · exact h1 (layer.inj h).1
                · exact h2 (Or.inl (layer.inj h).1)
                · exact h2 (Or.inr (layer.inj h).1)
              rw [heq]; exact isOpen_empty
        · rintro (⟨_, h⟩ | ⟨_, _, h | h⟩) <;> cases h
        · have hnk : n = k := by
            rcases hc with ⟨_, h⟩ | ⟨_, _, h | h⟩
            · have := (layer.inj h).1; omega
            · have := (layer.inj h).1; omega
            · have := (layer.inj h).1; omega
          subst hnk
          by_cases hcc : c = c₀
          · subst hcc
            exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne ↦
              ⟨Or.inr ⟨c', hne, Or.inl rfl⟩, Or.inr ⟨c', hne, Or.inr rfl⟩⟩⟩
          · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, fun c' hc' _ ↦
              ⟨Or.inr ⟨c', hc', Or.inl rfl⟩, Or.inr ⟨c', hc', Or.inr rfl⟩⟩⟩
      refine hno_iso (layer (2 * k + 1) c₀) hx₀S U hUo ?_
      ext z
      simp only [U, mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨c, rfl⟩ | ⟨c, hcne, rfl | rfl⟩, hzS⟩
        · obtain ⟨m, hm⟩ := hS_fibre _ hzS
          rw [(layer.inj hm).2]
        · obtain ⟨m, hm⟩ := hS_fibre _ hzS
          exact (hcne (layer.inj hm).2).elim
        · obtain ⟨m, hm⟩ := hS_fibre _ hzS
          exact (hcne (layer.inj hm).2).elim
      · rintro rfl; exact ⟨Or.inl ⟨c₀, rfl⟩, hx₀S⟩

/-- `DispersionCantorChain` has `apex` as a dispersion point. -/
instance hasDispersionPoint : HasDispersionPoint DispersionCantorChain where
  exists_point := ⟨apex, isTotallyDisconnected_compl_apex⟩

/-- `DispersionCantorChain` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace DispersionCantorChain := inferInstance

/-- `DispersionCantorChain` is totally path disconnected, being T₁ and biconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace DispersionCantorChain :=
  totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace

/-- `DispersionCantorChain` is not locally connected: `evenLayer 0` is an open Cantor subspace. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace DispersionCantorChain := by
  intro hLC
  let c₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨V, ⟨hVo, hc₀V, hVconn⟩, hVsub⟩ :=
    (hLC.open_connected_basis (layer 0 c₀)).mem_iff.mp
      ((isOpen_evenLayer 0).mem_nhds ⟨c₀, rfl⟩)
  obtain ⟨c₁, hc₁V, hc₁ne⟩ := cantor_exists_ne_of_isOpen (hVo.1 0) hc₀V
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c₁ k ≠ c₀ k := by
    by_contra h; push Not at h; exact hc₁ne (funext h)
  let G : Set DispersionCantorChain := layer 0 '' {c : ℕ → Bool | c k = c₀ k}
  let H : Set DispersionCantorChain := layer 0 '' {c : ℕ → Bool | c k ≠ c₀ k}
  have hopen_sub : ∀ W : Set (ℕ → Bool), IsOpen W → IsOpen (layer 0 '' W) := by
    intro W hWo
    refine ⟨fun m ↦ ?_, (fun ⟨_, _, h⟩ ↦ by cases h), fun n c ⟨_, _, h⟩ ↦ ?_⟩
    · by_cases hm : m = 0
      · subst hm
        have heq : {c : ℕ → Bool | layer 0 c ∈ layer 0 '' W} = W := by
          ext c; simp
        rw [heq]; exact hWo
      · have heq : {c : ℕ → Bool | layer m c ∈ layer 0 '' W} = ∅ := by
          ext c
          simp only [mem_ofPred_eq, mem_image, layer.injEq, mem_empty_iff_false, iff_false,
            not_exists]
          intro _ h; exact hm h.2.1.symm
        rw [heq]; exact isOpen_empty
    · have := (layer.inj h).1; omega
  have hGo : IsOpen G := hopen_sub _ (isOpen_coord_eq k (c₀ k))
  have hHo : IsOpen H := hopen_sub _ (isOpen_coord_ne k (c₀ k))
  have hcov : V ⊆ G ∪ H := fun x hxV ↦ by
    obtain ⟨c, rfl⟩ := hVsub hxV
    by_cases h : c k = c₀ k
    · exact Or.inl ⟨c, h, rfl⟩
    · exact Or.inr ⟨c, h, rfl⟩
  obtain ⟨x, -, ⟨c, hc1, rfl⟩, ⟨c', hc2, heq⟩⟩ := hVconn.isPreconnected G H hGo hHo hcov
    ⟨layer 0 c₀, hc₀V, c₀, rfl, rfl⟩ ⟨layer 0 c₁, hc₁V, c₁, hk, rfl⟩
  exact hc2 ((layer.inj heq).2 ▸ hc1)

end DispersionCantorChain

/-! ### 2. `AttachedDispersionCantorChain` -/

/-- `DispersionCantorChain` with an attached open point specializing to `apex`. -/
abbrev AttachedDispersionCantorChain : Type :=
  PointAttachment DispersionCantorChain.apex

namespace AttachedDispersionCantorChain

open PointAttachment

/-- `AttachedDispersionCantorChain` is nonempty. -/
instance nonempty : Nonempty AttachedDispersionCantorChain :=
  ⟨point DispersionCantorChain.apex⟩

/-- `AttachedDispersionCantorChain` is nontrivial. -/
instance nontrivial : Nontrivial AttachedDispersionCantorChain :=
  ⟨⟨point DispersionCantorChain.apex, base DispersionCantorChain.apex DispersionCantorChain.apex,
    fun h ↦ true_ne_false (congrArg (fun z : AttachedDispersionCantorChain ↦ z.val.2) h)⟩⟩

/-- `AttachedDispersionCantorChain` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton AttachedDispersionCantorChain :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- `AttachedDispersionCantorChain` is T₀. -/
theorem t0Space : T0Space AttachedDispersionCantorChain := inferInstance

/-- `AttachedDispersionCantorChain` is not T₁. -/
theorem not_t1Space : ¬T1Space AttachedDispersionCantorChain :=
  PointAttachment.not_t1Space DispersionCantorChain.apex

/-- `AttachedDispersionCantorChain` is not normal, since `DispersionCantorChain` embeds as a closed
subspace. -/
theorem not_normalSpace : ¬NormalSpace AttachedDispersionCantorChain := by
  intro _
  exact DispersionCantorChain.not_normalSpace
    (isClosedEmbedding_base DispersionCantorChain.apex).normalSpace

/-- `AttachedDispersionCantorChain` is not compact, since `DispersionCantorChain` is a continuous
image via `retract`. -/
theorem not_compactSpace : ¬CompactSpace AttachedDispersionCantorChain := by
  intro _
  have hcomp : IsCompact (univ : Set DispersionCantorChain) := by
    rw [← (retract_surjective DispersionCantorChain.apex).range_eq]
    exact isCompact_range (continuous_retract DispersionCantorChain.apex)
  exact DispersionCantorChain.not_compactSpace ⟨hcomp⟩

/-- `AttachedDispersionCantorChain` is paracompact. -/
theorem paracompactSpace : ParacompactSpace AttachedDispersionCantorChain := inferInstance

/-- `AttachedDispersionCantorChain` is strongly connected. -/
instance stronglyConnectedSpace : StronglyConnectedSpace AttachedDispersionCantorChain := by
  refine ⟨fun f x y ↦ ?_⟩
  let g : C(DispersionCantorChain, ℝ) :=
    f.comp ⟨base DispersionCantorChain.apex, continuous_base DispersionCantorChain.apex⟩
  have hbase : ∀ u : DispersionCantorChain,
      f (base DispersionCantorChain.apex u) =
        f (base DispersionCantorChain.apex DispersionCantorChain.apex) :=
    fun u ↦ StronglyConnectedSpace.apply_eq_apply g u DispersionCantorChain.apex
  have hpt : f (point DispersionCantorChain.apex) =
      f (base DispersionCantorChain.apex DispersionCantorChain.apex) :=
    ((point_specializes_base DispersionCantorChain.apex).map f.continuous).eq
  have hall : ∀ z : AttachedDispersionCantorChain,
      f z = f (base DispersionCantorChain.apex DispersionCantorChain.apex) := fun z ↦ by
    rcases eq_base_or_point DispersionCantorChain.apex z with ⟨u, rfl⟩ | rfl
    · exact hbase u
    · exact hpt
  exact (hall x).trans (hall y).symm

/-- `AttachedDispersionCantorChain` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint AttachedDispersionCantorChain :=
  PointAttachment.hasDispersionPoint DispersionCantorChain.apex
    DispersionCantorChain.isTotallyDisconnected_compl_apex

/-- `AttachedDispersionCantorChain` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace AttachedDispersionCantorChain := by
  intro _
  have : PathPreconnectedSpace DispersionCantorChain :=
    pathPreconnectedSpace_base DispersionCantorChain.apex
  have hss : Subsingleton DispersionCantorChain :=
    BiconnectedSpace.subsingleton_of_t1Space_of_pathPreconnectedSpace
  exact DispersionCantorChain.not_subsingleton hss

/-- `AttachedDispersionCantorChain` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace AttachedDispersionCantorChain := by
  intro _
  exact DispersionCantorChain.not_locallyConnectedSpace
    (locallyConnectedSpace_base DispersionCantorChain.apex)

/-- `AttachedDispersionCantorChain` is not totally path disconnected: the attached point and base
apex are joined by a nonconstant path along the Sierpiński fibre. -/
theorem not_totallyPathDisconnectedSpace :
    ¬TotallyPathDisconnectedSpace AttachedDispersionCantorChain := by
  intro hTPD
  let : PathPreconnectedSpace Prop := Sierpinski.pathPreconnectedSpace
  have hj : Joined (True : Prop) False := PathPreconnectedSpace.joined True False
  have hj' : Joined (point DispersionCantorChain.apex)
      (base DispersionCantorChain.apex DispersionCantorChain.apex) :=
    hj.map (continuous_fibre DispersionCantorChain.apex)
  have heq := hTPD.eq_of_joined _ _ hj'
  exact true_ne_false (congrArg (fun z : AttachedDispersionCantorChain ↦ z.val.2) heq)

end AttachedDispersionCantorChain

/-! ### 3. `UltrafilterCantorChain` -/

/-- `(ℕ ∪ {∞}) ⊔ (ℕ × C)` (`C = ℕ → Bool`), giving a ZFC non-compact, paracompact, T₁,
non-Hausdorff, strongly connected, dispersion-free biconnected space. -/
inductive UltrafilterCantorChain : Type where
  /-- The compactifying point for the ultrafilter copy of `ℕ`. -/
  | infty
  /-- A point of the free-ultrafilter copy of `ℕ`. -/
  | nat (k : ℕ)
  /-- A point of layer `m` indexed by `c : ℕ → Bool`. -/
  | layer (m : ℕ) (c : ℕ → Bool)

namespace UltrafilterCantorChain

/-- Topology on `UltrafilterCantorChain`. -/
instance instTopologicalSpace : TopologicalSpace UltrafilterCantorChain where
  IsOpen U :=
    ((∃ k : ℕ, nat k ∈ U) → {k : ℕ | nat k ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
    (infty ∈ U → {k : ℕ | nat k ∉ U}.Finite) ∧
    (∀ m : ℕ, IsOpen {c : ℕ → Bool | layer m c ∈ U}) ∧
    (∀ c : ℕ → Bool, layer 0 c ∈ U →
      {k : ℕ | nat k ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) ∧
      ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧ ∀ c' ∈ W, c' ≠ c → layer 1 c' ∈ U) ∧
    (∀ n : ℕ, ∀ c : ℕ → Bool, layer (2 * n + 2) c ∈ U →
      ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
        ∀ c' ∈ W, c' ≠ c → layer (2 * n + 1) c' ∈ U ∧ layer (2 * n + 3) c' ∈ U)
  isOpen_univ :=
    ⟨fun _ ↦ Filter.univ_mem, fun _ ↦ by simp, fun _ ↦ isOpen_univ,
      fun _ _ ↦ ⟨Filter.univ_mem, univ, isOpen_univ, mem_univ _, fun _ _ _ ↦ mem_univ _⟩,
      fun _ _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun ⟨k, hk⟩ ↦ Filter.inter_mem (h₁.1 ⟨k, hk.1⟩) (h₂.1 ⟨k, hk.2⟩),
      fun hinf ↦ ?_, fun m ↦ (h₁.2.2.1 m).inter (h₂.2.2.1 m),
      fun c hc ↦ ?_, fun n c hc ↦ ?_⟩
    · have hsub : {k : ℕ | nat k ∉ U₁ ∩ U₂} ⊆
          {k : ℕ | nat k ∉ U₁} ∪ {k : ℕ | nat k ∉ U₂} := fun k hk ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ hk ⟨not_not.mp h1, h2⟩
      exact ((h₁.2.1 hinf.1).union (h₂.2.1 hinf.2)).subset hsub
    · obtain ⟨hu₁, W₁, hW₁o, hcW₁, hW₁⟩ := h₁.2.2.2.1 c hc.1
      obtain ⟨hu₂, W₂, hW₂o, hcW₂, hW₂⟩ := h₂.2.2.2.1 c hc.2
      exact ⟨Filter.inter_mem hu₁ hu₂, W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hcW₁, hcW₂⟩,
        fun c' hc' hne ↦ ⟨hW₁ c' hc'.1 hne, hW₂ c' hc'.2 hne⟩⟩
    · obtain ⟨W₁, hW₁o, hcW₁, hW₁⟩ := h₁.2.2.2.2 n c hc.1
      obtain ⟨W₂, hW₂o, hcW₂, hW₂⟩ := h₂.2.2.2.2 n c hc.2
      exact ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hcW₁, hcW₂⟩, fun c' hc' hne ↦
        ⟨⟨(hW₁ c' hc'.1 hne).1, (hW₂ c' hc'.2 hne).1⟩,
          ⟨(hW₁ c' hc'.1 hne).2, (hW₂ c' hc'.2 hne).2⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨k, U, hUS, hkU⟩ ↦
        Filter.mem_of_superset ((hS U hUS).1 ⟨k, hkU⟩) fun j hj ↦ ⟨U, hUS, hj⟩,
      fun ⟨U, hUS, hinfU⟩ ↦ ((hS U hUS).2.1 hinfU).subset fun j hj hjU ↦ hj ⟨U, hUS, hjU⟩,
      fun m ↦ ?_, fun c ⟨U, hUS, hcU⟩ ↦ ?_, fun n c ⟨U, hUS, hcU⟩ ↦ ?_⟩
    · have heq : {c : ℕ → Bool | layer m c ∈ ⋃₀ S} =
          ⋃ U ∈ S, {c : ℕ → Bool | layer m c ∈ U} := by
        ext c; simp
      rw [heq]
      exact isOpen_biUnion fun U hUS ↦ (hS U hUS).2.2.1 m
    · obtain ⟨hu, W, hWo, hcW, hW⟩ := (hS U hUS).2.2.2.1 c hcU
      exact ⟨Filter.mem_of_superset hu fun j hj ↦ ⟨U, hUS, hj⟩,
        W, hWo, hcW, fun c' hc' hne ↦ ⟨U, hUS, hW c' hc' hne⟩⟩
    · obtain ⟨W, hWo, hcW, hW⟩ := (hS U hUS).2.2.2.2 n c hcU
      exact ⟨W, hWo, hcW, fun c' hc' hne ↦
        ⟨⟨U, hUS, (hW c' hc' hne).1⟩, ⟨U, hUS, (hW c' hc' hne).2⟩⟩⟩

/-- Open sets in `UltrafilterCantorChain`. -/
theorem isOpen_iff {U : Set UltrafilterCantorChain} :
    IsOpen U ↔
      ((∃ k : ℕ, nat k ∈ U) → {k : ℕ | nat k ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
      (infty ∈ U → {k : ℕ | nat k ∉ U}.Finite) ∧
      (∀ m : ℕ, IsOpen {c : ℕ → Bool | layer m c ∈ U}) ∧
      (∀ c : ℕ → Bool, layer 0 c ∈ U →
        {k : ℕ | nat k ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) ∧
        ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧ ∀ c' ∈ W, c' ≠ c → layer 1 c' ∈ U) ∧
      (∀ n : ℕ, ∀ c : ℕ → Bool, layer (2 * n + 2) c ∈ U →
        ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
          ∀ c' ∈ W, c' ≠ c → layer (2 * n + 1) c' ∈ U ∧ layer (2 * n + 3) c' ∈ U) :=
  Iff.rfl

instance : Nonempty UltrafilterCantorChain := ⟨infty⟩

instance : Nontrivial UltrafilterCantorChain := ⟨⟨infty, nat 0, fun h ↦ by cases h⟩⟩

/-- `UltrafilterCantorChain` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton UltrafilterCantorChain :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- Each layer map `c ↦ layer m c` is continuous. -/
theorem continuous_layer (m : ℕ) : Continuous (layer m) :=
  continuous_def.mpr fun _ hU ↦ hU.2.2.1 m

/-- `UltrafilterCantorChain` is T₁. -/
instance t1Space : T1Space UltrafilterCantorChain := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | infty =>
    have hnat : {k : ℕ | nat k ∈ ({infty}ᶜ : Set UltrafilterCantorChain)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    refine ⟨fun _ ↦ hnat, fun h ↦ (h rfl).elim, fun m ↦ by
        have heq : {c : ℕ → Bool | layer m c ∈ ({infty}ᶜ : Set UltrafilterCantorChain)} = univ := by
          ext c; simp
        rw [heq]; exact isOpen_univ,
      fun c _ ↦ ⟨hnat, univ, isOpen_univ, mem_univ c, fun _ _ _ ↦ by simp⟩,
      fun _ c _ ↦ ⟨univ, isOpen_univ, mem_univ c, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩
  | nat k₀ =>
    have hcof : ({k : ℕ | nat k ∉ ({nat k₀}ᶜ : Set UltrafilterCantorChain)}).Finite := by
      refine (finite_singleton k₀).subset fun k hk ↦ ?_
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, nat.injEq] at hk
      exact hk
    have hnat : {k : ℕ | nat k ∈ ({nat k₀}ᶜ : Set UltrafilterCantorChain)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
    refine ⟨fun _ ↦ hnat, fun _ ↦ hcof, fun m ↦ by
        have heq : {c : ℕ → Bool | layer m c ∈ ({nat k₀}ᶜ : Set UltrafilterCantorChain)} =
            univ := by
          ext c; simp
        rw [heq]; exact isOpen_univ,
      fun c _ ↦ ⟨hnat, univ, isOpen_univ, mem_univ c, fun _ _ _ ↦ by simp⟩,
      fun _ c _ ↦ ⟨univ, isOpen_univ, mem_univ c, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩⟩
  | layer k₀ c₀ =>
    have hnat : {k : ℕ | nat k ∈ ({layer k₀ c₀}ᶜ : Set UltrafilterCantorChain)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    refine ⟨fun _ ↦ hnat, fun _ ↦ by simp, fun m ↦ ?_, fun c _ ↦ ?_, fun n c _ ↦ ?_⟩
    · by_cases hm : m = k₀
      · subst hm
        have heq : {c : ℕ → Bool | layer m c ∈ ({layer m c₀}ᶜ : Set UltrafilterCantorChain)} =
            {c₀}ᶜ := by
          ext c; simp
        rw [heq]; exact isClosed_singleton.isOpen_compl
      · have heq : {c : ℕ → Bool | layer m c ∈ ({layer k₀ c₀}ᶜ : Set UltrafilterCantorChain)} =
            univ := by
          ext c; simp [hm]
        rw [heq]; exact isOpen_univ
    · refine ⟨hnat, ?_⟩
      by_cases hcc : c = c₀
      · subst hcc
        exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne h ↦ hne (layer.inj h).2⟩
      · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc,
          fun c' hc' _ h ↦ hc' (layer.inj h).2⟩
    · by_cases hcc : c = c₀
      · subst hcc
        exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne ↦
          ⟨fun h ↦ hne (layer.inj h).2, fun h ↦ hne (layer.inj h).2⟩⟩
      · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, fun c' hc' _ ↦
          ⟨fun h ↦ hc' (layer.inj h).2, fun h ↦ hc' (layer.inj h).2⟩⟩

/-- `range nat` is open. -/
theorem isOpen_natRange : IsOpen (range nat) := by
  refine ⟨fun _ ↦ Filter.mem_of_superset Filter.univ_mem fun k _ ↦ ⟨k, rfl⟩,
    (fun ⟨_, h⟩ ↦ by cases h),
    fun m ↦ by
      have heq : {c : ℕ → Bool | layer m c ∈ range nat} = ∅ := by ext c; simp
      rw [heq]; exact isOpen_empty,
    (fun _ ⟨_, h⟩ ↦ by cases h),
    (fun _ _ ⟨_, h⟩ ↦ by cases h)⟩

/-- `{infty} ∪ range nat` is open. -/
theorem isOpen_inftyNat : IsOpen (insert infty (range nat)) := by
  refine ⟨fun _ ↦ Filter.mem_of_superset Filter.univ_mem fun k _ ↦ Or.inr ⟨k, rfl⟩,
    fun _ ↦ finite_empty.subset fun k hk ↦ (hk (Or.inr ⟨k, rfl⟩)).elim,
    fun m ↦ by
      have heq : {c : ℕ → Bool | layer m c ∈ insert infty (range nat)} = ∅ := by ext c; simp
      rw [heq]; exact isOpen_empty,
    (fun _ h ↦ by rcases h with h | ⟨_, h⟩ <;> cases h),
    (fun _ _ h ↦ by rcases h with h | ⟨_, h⟩ <;> cases h)⟩

/-- The top open region `{infty} ∪ range nat ∪ layer 0 ∪ layer 1`. -/
def topStar : Set UltrafilterCantorChain :=
  {x | x = infty ∨ (∃ k : ℕ, x = nat k) ∨ (∃ c : ℕ → Bool, x = layer 0 c ∨ x = layer 1 c)}

/-- `topStar` is open. -/
theorem isOpen_topStar : IsOpen topStar := by
  have hnat : {k : ℕ | nat k ∈ topStar} ∈ (hyperfilter ℕ : Filter ℕ) :=
    Filter.mem_of_superset Filter.univ_mem fun k _ ↦ Or.inr (Or.inl ⟨k, rfl⟩)
  refine ⟨fun _ ↦ hnat,
    fun _ ↦ finite_empty.subset fun k hk ↦ (hk (Or.inr (Or.inl ⟨k, rfl⟩))).elim,
    fun m ↦ ?_,
    fun c _ ↦ ⟨hnat, univ, isOpen_univ, mem_univ c, fun c' _ _ ↦ Or.inr (Or.inr ⟨c', Or.inr rfl⟩)⟩,
    fun n c hc ↦ ?_⟩
  · by_cases hm : m = 0 ∨ m = 1
    · have heq : {c : ℕ → Bool | layer m c ∈ topStar} = univ := by
        ext c
        simp only [topStar, mem_ofPred_eq, mem_univ, iff_true]
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inr ⟨c, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨c, Or.inr rfl⟩)
      rw [heq]; exact isOpen_univ
    · have heq : {c : ℕ → Bool | layer m c ∈ topStar} = ∅ := by
        ext c
        simp only [topStar, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro (h | ⟨_, h⟩ | ⟨_, h | h⟩)
        · cases h
        · cases h
        · exact hm (Or.inl (layer.inj h).1)
        · exact hm (Or.inr (layer.inj h).1)
      rw [heq]; exact isOpen_empty
  · rcases hc with h | ⟨_, h⟩ | ⟨_, h | h⟩
    · cases h
    · cases h
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega

/-- Odd layer `2 * n + 1`: `{layer (2 * n + 1) c | c : ℕ → Bool}`. -/
def oddLayer (n : ℕ) : Set UltrafilterCantorChain :=
  range (layer (2 * n + 1))

/-- `oddLayer n` is open. -/
theorem isOpen_oddLayer (n : ℕ) : IsOpen (oddLayer n) := by
  refine ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun ⟨_, h⟩ ↦ by cases h), fun m ↦ ?_,
    (fun _ ⟨_, h⟩ ↦ by have := (layer.inj h).1; omega),
    (fun _ _ ⟨_, h⟩ ↦ by have := (layer.inj h).1; omega)⟩
  by_cases hm : m = 2 * n + 1
  · subst hm
    have heq : {c : ℕ → Bool | layer (2 * n + 1) c ∈ oddLayer n} = univ := by
      ext c; simp [oddLayer]
    rw [heq]; exact isOpen_univ
  · have heq : {c : ℕ → Bool | layer m c ∈ oddLayer n} = ∅ := by
      ext c
      simp only [oddLayer, mem_ofPred_eq, mem_range, layer.injEq, mem_empty_iff_false,
        iff_false, not_exists]
      intro _ h; exact hm h.1.symm
    rw [heq]; exact isOpen_empty

/-- The open star of even layer `2 * n + 2`: layers `2 * n + 1`, `2 * n + 2`, and `2 * n + 3`. -/
def evenStar (n : ℕ) : Set UltrafilterCantorChain :=
  {x | ∃ c : ℕ → Bool, x = layer (2 * n + 1) c ∨ x = layer (2 * n + 2) c ∨ x = layer (2 * n + 3) c}

/-- `evenStar n` is open. -/
theorem isOpen_evenStar (n : ℕ) : IsOpen (evenStar n) := by
  refine ⟨?_, ?_, fun m ↦ ?_, ?_, fun k c hc ↦ ?_⟩
  · rintro ⟨_, _, h | h | h⟩ <;> cases h
  · rintro ⟨_, h | h | h⟩ <;> cases h
  · by_cases hm : m = 2 * n + 1 ∨ m = 2 * n + 2 ∨ m = 2 * n + 3
    · have heq : {c : ℕ → Bool | layer m c ∈ evenStar n} = univ := by
        ext c
        simp only [evenStar, mem_ofPred_eq, mem_univ, iff_true]
        rcases hm with rfl | rfl | rfl
        · exact ⟨c, Or.inl rfl⟩
        · exact ⟨c, Or.inr (Or.inl rfl)⟩
        · exact ⟨c, Or.inr (Or.inr rfl)⟩
      rw [heq]; exact isOpen_univ
    · have heq : {c : ℕ → Bool | layer m c ∈ evenStar n} = ∅ := by
        ext c
        simp only [evenStar, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
        rintro _ (h | h | h)
        · exact hm (Or.inl (layer.inj h).1)
        · exact hm (Or.inr (Or.inl (layer.inj h).1))
        · exact hm (Or.inr (Or.inr (layer.inj h).1))
      rw [heq]; exact isOpen_empty
  · rintro _ ⟨_, h | h | h⟩ <;> (have := (layer.inj h).1; omega)
  · have hkn : k = n := by
      rcases hc with ⟨_, h | h | h⟩
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
    subst hkn
    exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ _ ↦
      ⟨⟨c', Or.inl rfl⟩, ⟨c', Or.inr (Or.inr rfl)⟩⟩⟩

/-- `UltrafilterCantorChain` is not compact: `{topStar} ∪ {evenStar n | n : ℕ}` has no finite
subcover. -/
theorem not_compactSpace : ¬CompactSpace UltrafilterCantorChain := by
  intro hc
  let U : Option ℕ → Set UltrafilterCantorChain := fun
    | none => topStar
    | some n => evenStar n
  have hUo : ∀ i, IsOpen (U i) := fun
    | none => isOpen_topStar
    | some n => isOpen_evenStar n
  have hcov : (univ : Set UltrafilterCantorChain) ⊆ ⋃ i, U i := fun x _ ↦ by
    cases x with
    | infty => exact mem_iUnion.mpr ⟨none, Or.inl rfl⟩
    | nat k => exact mem_iUnion.mpr ⟨none, Or.inr (Or.inl ⟨k, rfl⟩)⟩
    | layer m c =>
      cases m with
      | zero => exact mem_iUnion.mpr ⟨none, Or.inr (Or.inr ⟨c, Or.inl rfl⟩)⟩
      | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact mem_iUnion.mpr ⟨some k, ⟨c, Or.inl (by ring_nf)⟩⟩
        · exact mem_iUnion.mpr ⟨some k, ⟨c, Or.inr (Or.inl (by ring_nf))⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  let M : ℕ := s.sup (fun i ↦ i.getD 0) + 1
  obtain ⟨i, his, hiM⟩ := mem_iUnion₂.mp (hs (mem_univ (layer (2 * M + 2) (fun _ ↦ false))))
  cases i with
  | none =>
    rcases hiM with h | ⟨_, h⟩ | ⟨_, h | h⟩
    · cases h
    · cases h
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega
  | some n =>
    have hle : n ≤ s.sup (fun j ↦ j.getD 0) :=
      Finset.le_sup (f := fun j : Option ℕ ↦ j.getD 0) his
    rcases hiM with ⟨_, h | h | h⟩
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega
    · have := (layer.inj h).1; omega

/-- `UltrafilterCantorChain` is paracompact. -/
instance paracompactSpace : ParacompactSpace UltrafilterCantorChain := by
  classical
  refine paracompactSpace_iff_sets.mpr fun 𝒰 h𝒰o h𝒰cov ↦ ?_
  have hpick : ∀ x : UltrafilterCantorChain, ∃ U ∈ 𝒰, x ∈ U :=
    fun x ↦ mem_sUnion.mp (h𝒰cov ▸ mem_univ x)
  choose U_of hU_mem hU_in using hpick
  let W_inf : Set UltrafilterCantorChain := U_of infty ∩ insert infty (range nat)
  have hW_inf_o : IsOpen W_inf := (h𝒰o _ (hU_mem infty)).inter isOpen_inftyNat
  let F_nat : Set ℕ := {k : ℕ | nat k ∉ W_inf}
  have hF_nat_fin : F_nat.Finite := by
    refine ((h𝒰o _ (hU_mem infty)).2.1 (hU_in infty)).subset fun k hk hkU ↦ ?_
    exact hk ⟨hkU, Or.inr ⟨k, rfl⟩⟩
  let W_nat : ℕ → Set UltrafilterCantorChain := fun k ↦ U_of (nat k) ∩ range nat
  have hW_nat_o (k : ℕ) : IsOpen (W_nat k) := (h𝒰o _ (hU_mem (nat k))).inter isOpen_natRange
  have h0_cov : ∃ t : Set (Set UltrafilterCantorChain),
      t ⊆ 𝒰 ∧ t.Finite ∧ range (layer 0) ⊆ ⋃₀ t := by
    have hcomp : IsCompact (range (layer 0)) := by
      rw [← image_univ]; exact isCompact_univ.image (continuous_layer 0)
    obtain ⟨t, ht𝒰, htfin, htcov⟩ := hcomp.elim_finite_subcover_image (c := id)
      (fun u hu ↦ h𝒰o u hu) (by simp only [id, ← sUnion_eq_biUnion, h𝒰cov, subset_univ])
    exact ⟨t, ht𝒰, htfin, by simpa only [sUnion_eq_biUnion, id] using htcov⟩
  obtain ⟨t₀, ht₀_sub, ht₀_fin, ht₀_cov⟩ := h0_cov
  have hodd_cov : ∀ n : ℕ, ∃ t : Set (Set UltrafilterCantorChain),
      t ⊆ 𝒰 ∧ t.Finite ∧ range (layer (2 * n + 1)) ⊆ ⋃₀ t := by
    intro n
    have hcomp : IsCompact (range (layer (2 * n + 1))) := by
      rw [← image_univ]; exact isCompact_univ.image (continuous_layer (2 * n + 1))
    obtain ⟨t, ht𝒰, htfin, htcov⟩ := hcomp.elim_finite_subcover_image (c := id)
      (fun u hu ↦ h𝒰o u hu) (by simp only [id, ← sUnion_eq_biUnion, h𝒰cov, subset_univ])
    exact ⟨t, ht𝒰, htfin, by simpa only [sUnion_eq_biUnion, id] using htcov⟩
  choose t_odd ht_odd_sub ht_odd_fin ht_odd_cov using hodd_cov
  have heven_cov : ∀ n : ℕ, ∃ t : Set (Set UltrafilterCantorChain),
      t ⊆ 𝒰 ∧ t.Finite ∧ range (layer (2 * n + 2)) ⊆ ⋃₀ t := by
    intro n
    have hcomp : IsCompact (range (layer (2 * n + 2))) := by
      rw [← image_univ]; exact isCompact_univ.image (continuous_layer (2 * n + 2))
    obtain ⟨t, ht𝒰, htfin, htcov⟩ := hcomp.elim_finite_subcover_image (c := id)
      (fun u hu ↦ h𝒰o u hu) (by simp only [id, ← sUnion_eq_biUnion, h𝒰cov, subset_univ])
    exact ⟨t, ht𝒰, htfin, by simpa only [sUnion_eq_biUnion, id] using htcov⟩
  choose t_even ht_even_sub ht_even_fin ht_even_cov using heven_cov
  let 𝒱_top : Set (Set UltrafilterCantorChain) :=
    insert W_inf (W_nat '' F_nat ∪ (fun U ↦ U ∩ topStar) '' t₀)
  let 𝒱_odd (n : ℕ) : Set (Set UltrafilterCantorChain) := (fun U ↦ U ∩ oddLayer n) '' t_odd n
  let 𝒱_even (n : ℕ) : Set (Set UltrafilterCantorChain) := (fun U ↦ U ∩ evenStar n) '' t_even n
  let 𝒱 : Set (Set UltrafilterCantorChain) :=
    𝒱_top ∪ (⋃ n : ℕ, 𝒱_odd n) ∪ (⋃ n : ℕ, 𝒱_even n)
  have h𝒱_top_fin : 𝒱_top.Finite :=
    ((hF_nat_fin.image W_nat).union (ht₀_fin.image _)).insert W_inf
  have h𝒱_odd_fin (n : ℕ) : (𝒱_odd n).Finite := (ht_odd_fin n).image _
  have h𝒱_even_fin (n : ℕ) : (𝒱_even n).Finite := (ht_even_fin n).image _
  refine ⟨𝒱, ?_, ?_, locallyFinite_subtype_iff.mpr ?_, ?_⟩
  · rintro V (((rfl | ⟨k, -, rfl⟩ | ⟨U, hU, rfl⟩) |
        ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩)
    · exact hW_inf_o
    · exact hW_nat_o k
    · exact (h𝒰o U (ht₀_sub hU)).inter isOpen_topStar
    · exact (h𝒰o U (ht_odd_sub n hU)).inter (isOpen_oddLayer n)
    · exact (h𝒰o U (ht_even_sub n hU)).inter (isOpen_evenStar n)
  · refine eq_univ_of_forall fun x ↦ ?_
    cases x with
    | infty =>
      exact mem_sUnion.mpr ⟨W_inf, Or.inl (Or.inl (mem_insert _ _)), hU_in infty, Or.inl rfl⟩
    | nat k =>
      by_cases hk : nat k ∈ W_inf
      · exact mem_sUnion.mpr ⟨W_inf, Or.inl (Or.inl (mem_insert _ _)), hk⟩
      · exact mem_sUnion.mpr ⟨W_nat k,
          Or.inl (Or.inl (mem_insert_of_mem _ (Or.inl ⟨k, hk, rfl⟩))), hU_in (nat k), k, rfl⟩
    | layer m c =>
      cases m with
      | zero =>
        obtain ⟨U, hUt, hcU⟩ := mem_sUnion.mp (ht₀_cov ⟨c, rfl⟩)
        exact mem_sUnion.mpr ⟨U ∩ topStar,
          Or.inl (Or.inl (mem_insert_of_mem _ (Or.inr ⟨U, hUt, rfl⟩))),
          hcU, Or.inr (Or.inr ⟨c, Or.inl rfl⟩)⟩
      | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : k + k + 1 = 2 * k + 1 := by ring
          rw [heq]
          obtain ⟨U, hUt, hcU⟩ := mem_sUnion.mp (ht_odd_cov k ⟨c, rfl⟩)
          exact mem_sUnion.mpr ⟨U ∩ oddLayer k,
            Or.inl (Or.inr (mem_iUnion.mpr ⟨k, U, hUt, rfl⟩)), hcU, c, rfl⟩
        · have heq : 2 * k + 1 + 1 = 2 * k + 2 := by ring
          rw [heq]
          obtain ⟨U, hUt, hcU⟩ := mem_sUnion.mp (ht_even_cov k ⟨c, rfl⟩)
          exact mem_sUnion.mpr ⟨U ∩ evenStar k,
            Or.inr (mem_iUnion.mpr ⟨k, U, hUt, rfl⟩), hcU, c, Or.inr (Or.inl rfl)⟩
  · have hbound : ∀ (N : Set UltrafilterCantorChain) (B : ℕ),
        (∀ y ∈ N, y = infty ∨ (∃ k, y = nat k) ∨ ∃ m ≤ B, ∃ c, y = layer m c) →
        {V ∈ 𝒱 | (V ∩ N).Nonempty}.Finite := by
      intro N B hB
      have hsub : {V ∈ 𝒱 | (V ∩ N).Nonempty} ⊆
          𝒱_top ∪ (⋃ n ∈ Iic B, 𝒱_odd n) ∪ (⋃ n ∈ Iic B, 𝒱_even n) := by
        rintro V ⟨(hVtop | hVodd) | hVeven, y, hyV, hyN⟩
        · exact Or.inl (Or.inl hVtop)
        · obtain ⟨_, ⟨n, rfl⟩, U, hUt, rfl⟩ := hVodd
          have hnB : n ≤ B := by
            rcases hB y hyN with rfl | ⟨_, rfl⟩ | ⟨m, hmB, c, rfl⟩
            · obtain ⟨_, h⟩ := hyV.2; cases h
            · obtain ⟨_, h⟩ := hyV.2; cases h
            · obtain ⟨_, h⟩ := hyV.2
              have := (layer.inj h).1; omega
          exact Or.inl (Or.inr (mem_biUnion (mem_Iic.mpr hnB) ⟨U, hUt, rfl⟩))
        · obtain ⟨_, ⟨n, rfl⟩, U, hUt, rfl⟩ := hVeven
          have hnB : n ≤ B := by
            rcases hB y hyN with rfl | ⟨_, rfl⟩ | ⟨m, hmB, c, rfl⟩
            · rcases hyV.2 with ⟨_, h | h | h⟩ <;> cases h
            · rcases hyV.2 with ⟨_, h | h | h⟩ <;> cases h
            · rcases hyV.2 with ⟨_, h | h | h⟩
              · have := (layer.inj h).1; omega
              · have := (layer.inj h).1; omega
              · have := (layer.inj h).1; omega
          exact Or.inr (mem_biUnion (mem_Iic.mpr hnB) ⟨U, hUt, rfl⟩)
      exact ((h𝒱_top_fin.union ((finite_Iic B).biUnion fun n _ ↦ h𝒱_odd_fin n)).union
        ((finite_Iic B).biUnion fun n _ ↦ h𝒱_even_fin n)).subset hsub
    intro x
    cases x with
    | infty =>
      refine ⟨topStar, isOpen_topStar.mem_nhds (Or.inl rfl), hbound topStar 1 ?_⟩
      rintro y (rfl | ⟨k, rfl⟩ | ⟨c, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by omega, c, rfl⟩)
      · exact Or.inr (Or.inr ⟨1, le_rfl, c, rfl⟩)
    | nat k =>
      refine ⟨topStar, isOpen_topStar.mem_nhds (Or.inr (Or.inl ⟨k, rfl⟩)), hbound topStar 1 ?_⟩
      rintro y (rfl | ⟨j, rfl⟩ | ⟨c, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by omega, c, rfl⟩)
      · exact Or.inr (Or.inr ⟨1, le_rfl, c, rfl⟩)
    | layer m c =>
      cases m with
      | zero =>
        refine ⟨topStar, isOpen_topStar.mem_nhds (Or.inr (Or.inr ⟨c, Or.inl rfl⟩)),
          hbound topStar 1 ?_⟩
        rintro y (rfl | ⟨j, rfl⟩ | ⟨c', rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · exact Or.inr (Or.inr ⟨0, by omega, c', rfl⟩)
        · exact Or.inr (Or.inr ⟨1, le_rfl, c', rfl⟩)
      | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : k + k + 1 = 2 * k + 1 := by ring
          rw [heq]
          refine ⟨oddLayer k, (isOpen_oddLayer k).mem_nhds ⟨c, rfl⟩,
            hbound (oddLayer k) (2 * k + 1) ?_⟩
          rintro _ ⟨c', rfl⟩
          exact Or.inr (Or.inr ⟨2 * k + 1, le_rfl, c', rfl⟩)
        · have heq : 2 * k + 1 + 1 = 2 * k + 2 := by ring
          rw [heq]
          refine ⟨evenStar k, (isOpen_evenStar k).mem_nhds ⟨c, Or.inr (Or.inl rfl)⟩,
            hbound (evenStar k) (2 * k + 3) ?_⟩
          rintro _ ⟨c', rfl | rfl | rfl⟩
          · exact Or.inr (Or.inr ⟨2 * k + 1, by omega, c', rfl⟩)
          · exact Or.inr (Or.inr ⟨2 * k + 2, by omega, c', rfl⟩)
          · exact Or.inr (Or.inr ⟨2 * k + 3, le_rfl, c', rfl⟩)
  · rintro V (((rfl | ⟨k, -, rfl⟩ | ⟨U, hU, rfl⟩) |
        ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩) | ⟨_, ⟨n, rfl⟩, U, hU, rfl⟩)
    · exact ⟨U_of infty, hU_mem infty, inter_subset_left⟩
    · exact ⟨U_of (nat k), hU_mem (nat k), inter_subset_left⟩
    · exact ⟨U, ht₀_sub hU, inter_subset_left⟩
    · exact ⟨U, ht_odd_sub n hU, inter_subset_left⟩
    · exact ⟨U, ht_even_sub n hU, inter_subset_left⟩

/-- `UltrafilterCantorChain` is not Hausdorff: `nat 0` and `nat 1` cannot be separated. -/
theorem not_t2Space : ¬T2Space UltrafilterCantorChain := by
  intro _
  obtain ⟨U, V, hUo, hVo, h0, h1, hdisj⟩ := t2_separation (show nat 0 ≠ nat 1 by simp)
  obtain ⟨k, hkU, hkV⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (hUo.1 ⟨0, h0⟩) (hVo.1 ⟨1, h1⟩))
  exact Set.disjoint_left.mp hdisj hkU hkV

/-- `UltrafilterCantorChain` is strongly connected. -/
instance stronglyConnectedSpace : StronglyConnectedSpace UltrafilterCantorChain := by
  refine ⟨fun f x y ↦ ?_⟩
  have hnat : ∀ k : ℕ, f (nat k) = f (nat 0) := by
    intro k
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hf1, hf2, hdisj⟩ := t2_separation hne
    obtain ⟨j, hj1, hj2⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem ((hUo.preimage f.continuous).1 ⟨k, hf1⟩)
        ((hVo.preimage f.continuous).1 ⟨0, hf2⟩))
    exact Set.disjoint_left.mp hdisj hj1 hj2
  have hinfty : f infty = f (nat 0) := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfi, hf0, hdisj⟩ := t2_separation hne
    have hfin : ({k : ℕ | f (nat k) ∈ U}ᶜ : Set ℕ).Finite := (hUo.preimage f.continuous).2.1 hfi
    have hcof : {k : ℕ | f (nat k) ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hfin)
    have hu := (hVo.preimage f.continuous).1 ⟨0, hf0⟩
    obtain ⟨j, hj1, hj2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hcof hu)
    exact Set.disjoint_left.mp hdisj hj1 hj2
  have h0 : ∀ c : ℕ → Bool, f (layer 0 c) = f (nat 0) := by
    intro c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfc, hf0, hdisj⟩ := t2_separation hne
    have huU := ((hUo.preimage f.continuous).2.2.2.1 c hfc).1
    have huV := (hVo.preimage f.continuous).1 ⟨0, hf0⟩
    obtain ⟨j, hj1, hj2⟩ := Filter.nonempty_of_mem (Filter.inter_mem huU huV)
    exact Set.disjoint_left.mp hdisj hj1 hj2
  have h1 : ∀ c : ℕ → Bool, f (layer 1 c) = f (layer 0 c) := by
    intro c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hf1, hf0, hdisj⟩ := t2_separation hne
    have hU1 : IsOpen {c' : ℕ → Bool | f (layer 1 c') ∈ U} :=
      (hUo.preimage f.continuous).2.2.1 1
    obtain ⟨-, W, hWo, hcW, hW⟩ := (hVo.preimage f.continuous).2.2.2.1 c hf0
    obtain ⟨c', ⟨hc'U, hc'W⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hU1.inter hWo) ⟨hf1, hcW⟩
    exact Set.disjoint_left.mp hdisj hc'U (hW c' hc'W hne')
  have hstep_left : ∀ n : ℕ, ∀ c : ℕ → Bool,
      f (layer (2 * n + 2) c) = f (layer (2 * n + 1) c) := by
    intro n c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hf1, hf2, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWo, hcW, hW⟩ := (hUo.preimage f.continuous).2.2.2.2 n c hf1
    have hV1 : IsOpen {c' : ℕ → Bool | f (layer (2 * n + 1) c') ∈ V} :=
      (hVo.preimage f.continuous).2.2.1 (2 * n + 1)
    obtain ⟨c', ⟨hc'W, hc'V⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hWo.inter hV1) ⟨hcW, hf2⟩
    exact Set.disjoint_left.mp hdisj (hW c' hc'W hne').1 hc'V
  have hstep_right : ∀ n : ℕ, ∀ c : ℕ → Bool,
      f (layer (2 * n + 3) c) = f (layer (2 * n + 2) c) := by
    intro n c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hf1, hf2, hdisj⟩ := t2_separation hne
    have hU3 : IsOpen {c' : ℕ → Bool | f (layer (2 * n + 3) c') ∈ U} :=
      (hUo.preimage f.continuous).2.2.1 (2 * n + 3)
    obtain ⟨W, hWo, hcW, hW⟩ := (hVo.preimage f.continuous).2.2.2.2 n c hf2
    obtain ⟨c', ⟨hc'U, hc'W⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hU3.inter hWo) ⟨hf1, hcW⟩
    exact Set.disjoint_left.mp hdisj hc'U (hW c' hc'W hne').2
  have hlayer : ∀ m : ℕ, ∀ c : ℕ → Bool, f (layer m c) = f (nat 0) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro c
      cases m with
      | zero => exact (h1 c).trans (h0 c)
      | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : k + k + 1 + 1 = 2 * k + 2 := by ring
          rw [heq, hstep_left k c]
          simpa [show k + k + 1 = 2 * k + 1 by ring] using ih c
        · have heq : 2 * k + 1 + 1 + 1 = 2 * k + 3 := by ring
          rw [heq, hstep_right k c]
          simpa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] using ih c
  have hall : ∀ z : UltrafilterCantorChain, f z = f (nat 0) := fun z ↦ by
    cases z with
    | infty => exact hinfty
    | nat k => exact hnat k
    | layer m c => exact hlayer m c
  exact (hall x).trans (hall y).symm

/-- `UltrafilterCantorChain` is connected. -/
instance connectedSpace : ConnectedSpace UltrafilterCantorChain :=
  have : PreconnectedSpace UltrafilterCantorChain :=
    preconnectedSpace_of_stronglyConnected
  ⟨inferInstance⟩

/-- Lifting an open subset of the Cantor space across all layers together with a hyperfilter
subset of `ℕ` is open. -/
private theorem isOpen_cantorCyl_union_nat {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {A : Set ℕ} (hA : A ∈ (hyperfilter ℕ : Filter ℕ)) :
    IsOpen ({z : UltrafilterCantorChain | ∃ m c, c ∈ W ∧ z = layer m c} ∪ nat '' A) := by
  have hnat : {k : ℕ | nat k ∈ {z : UltrafilterCantorChain | ∃ m c, c ∈ W ∧ z = layer m c} ∪
      nat '' A} ∈ (hyperfilter ℕ : Filter ℕ) :=
    Filter.mem_of_superset hA fun k hk ↦ Or.inr ⟨k, hk, rfl⟩
  refine ⟨fun _ ↦ hnat,
    (fun h ↦ by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h),
    fun m ↦ ?_, fun c hc ↦ ?_, fun n c hc ↦ ?_⟩
  · have heq : {c : ℕ → Bool | layer m c ∈
        {z : UltrafilterCantorChain | ∃ m' c', c' ∈ W ∧ z = layer m' c'} ∪ nat '' A} = W := by
      ext c
      simp only [mem_ofPred_eq, mem_union, mem_image]
      constructor
      · rintro (⟨_, c', hc', h⟩ | ⟨_, _, h⟩)
        · exact (layer.inj h).2 ▸ hc'
        · cases h
      · intro hc; exact Or.inl ⟨m, c, hc, rfl⟩
    rw [heq]; exact hWo
  · have hcW : c ∈ W := by
      rcases hc with ⟨_, c', hc', h⟩ | ⟨_, _, h⟩
      · exact (layer.inj h).2 ▸ hc'
      · cases h
    exact ⟨hnat, W, hWo, hcW, fun c' hc' _ ↦ Or.inl ⟨1, c', hc', rfl⟩⟩
  · have hcW : c ∈ W := by
      rcases hc with ⟨_, c', hc', h⟩ | ⟨_, _, h⟩
      · exact (layer.inj h).2 ▸ hc'
      · cases h
    exact ⟨W, hWo, hcW, fun c' hc' _ ↦
      ⟨Or.inl ⟨2 * n + 1, c', hc', rfl⟩, Or.inl ⟨2 * n + 3, c', hc', rfl⟩⟩⟩

/-- Punctured open neighbourhood isolating `layer 0 c₀` within the fibre over `c₀`. -/
private theorem isOpen_layer0_punctured (c₀ : ℕ → Bool) {A : Set ℕ}
    (hA : A ∈ (hyperfilter ℕ : Filter ℕ)) :
    IsOpen ({z : UltrafilterCantorChain |
      (∃ c, z = layer 0 c) ∨ (∃ c ≠ c₀, z = layer 1 c)} ∪ nat '' A) := by
  let U : Set UltrafilterCantorChain :=
    {z | (∃ c, z = layer 0 c) ∨ (∃ c ≠ c₀, z = layer 1 c)} ∪ nat '' A
  have hnat : {k : ℕ | nat k ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) :=
    Filter.mem_of_superset hA fun k hk ↦ Or.inr ⟨k, hk, rfl⟩
  refine ⟨fun _ ↦ hnat,
    (fun h ↦ by rcases h with (⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h),
    fun m ↦ ?_, fun c _ ↦ ?_,
    (fun _ _ h ↦ by
      rcases h with (⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
      · cases h)⟩
  · cases m with
    | zero =>
      have heq : {c : ℕ → Bool | layer 0 c ∈ U} = univ := by ext c; simp [U]
      rw [heq]; exact isOpen_univ
    | succ m =>
      cases m with
      | zero =>
        have heq : {c : ℕ → Bool | layer 1 c ∈ U} = {c₀}ᶜ := by
          ext c
          simp only [U, mem_ofPred_eq, mem_union, mem_image, mem_compl_iff, mem_singleton_iff]
          constructor
          · rintro ((⟨_, h⟩ | ⟨c', hc', h⟩) | ⟨_, _, h⟩)
            · have := (layer.inj h).1; omega
            · exact (layer.inj h).2 ▸ hc'
            · cases h
          · intro hc; exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
        rw [heq]; exact isClosed_singleton.isOpen_compl
      | succ m =>
        have heq : {c : ℕ → Bool | layer (m + 2) c ∈ U} = ∅ := by
          ext c
          simp only [U, mem_ofPred_eq, mem_union, mem_image, mem_empty_iff_false, iff_false]
          rintro ((⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
          · have := (layer.inj h).1; omega
          · have := (layer.inj h).1; omega
          · cases h
        rw [heq]; exact isOpen_empty
  · refine ⟨hnat, ?_⟩
    by_cases hcc : c = c₀
    · subst hcc
      exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne ↦ Or.inl (Or.inr ⟨c', hne, rfl⟩)⟩
    · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc,
        fun c' hc' _ ↦ Or.inl (Or.inr ⟨c', hc', rfl⟩)⟩

/-- Punctured open neighbourhood isolating `layer (2 * k + 2) c₀` within the fibre over `c₀`. -/
private theorem isOpen_evenLayer_punctured (k : ℕ) (c₀ : ℕ → Bool) :
    IsOpen ({z : UltrafilterCantorChain | (∃ c, z = layer (2 * k + 2) c) ∨
      (∃ c ≠ c₀, z = layer (2 * k + 1) c ∨ z = layer (2 * k + 3) c)}) := by
  let U : Set UltrafilterCantorChain :=
    {z | (∃ c, z = layer (2 * k + 2) c) ∨
      (∃ c ≠ c₀, z = layer (2 * k + 1) c ∨ z = layer (2 * k + 3) c)}
  refine ⟨(fun ⟨_, h⟩ ↦ by rcases h with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> cases h),
    (fun h ↦ by rcases h with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> cases h),
    fun m ↦ ?_,
    (fun _ h ↦ by
      rcases h with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> (have := (layer.inj h).1; omega)),
    fun n c hc ↦ ?_⟩
  · by_cases h1 : m = 2 * k + 2
    · subst h1
      have heq' : {c : ℕ → Bool | layer (2 * k + 2) c ∈ U} = univ := by ext c; simp [U]
      rw [heq']; exact isOpen_univ
    · by_cases h2 : m = 2 * k + 1 ∨ m = 2 * k + 3
      · have heq' : {c : ℕ → Bool | layer m c ∈ U} = {c₀}ᶜ := by
          ext c
          simp only [U, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨c', hc', h | h⟩)
            · exact (h1 (layer.inj h).1).elim
            · exact (layer.inj h).2 ▸ hc'
            · exact (layer.inj h).2 ▸ hc'
          · intro hc
            rcases h2 with rfl | rfl
            · exact Or.inr ⟨c, hc, Or.inl rfl⟩
            · exact Or.inr ⟨c, hc, Or.inr rfl⟩
        rw [heq']; exact isClosed_singleton.isOpen_compl
      · have heq' : {c : ℕ → Bool | layer m c ∈ U} = ∅ := by
          ext c
          simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨_, _, h | h⟩)
          · exact h1 (layer.inj h).1
          · exact h2 (Or.inl (layer.inj h).1)
          · exact h2 (Or.inr (layer.inj h).1)
        rw [heq']; exact isOpen_empty
  · have hnk : n = k := by
      rcases hc with ⟨_, h⟩ | ⟨_, _, h | h⟩
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
      · have := (layer.inj h).1; omega
    subst hnk
    by_cases hcc : c = c₀
    · subst hcc
      exact ⟨univ, isOpen_univ, mem_univ c, fun c' _ hne ↦
        ⟨Or.inr ⟨c', hne, Or.inl rfl⟩, Or.inr ⟨c', hne, Or.inr rfl⟩⟩⟩
    · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, fun c' hc' _ ↦
        ⟨Or.inr ⟨c', hc', Or.inl rfl⟩, Or.inr ⟨c', hc', Or.inr rfl⟩⟩⟩

/-- Every nondegenerate connected subset of `UltrafilterCantorChain` meets `range nat` in a member
of `hyperfilter ℕ`. -/
private theorem nat_trace_mem_hyperfilter {S : Set UltrafilterCantorChain}
    (hS : IsPreconnected S) (hnt : ¬S.Subsingleton) :
    {k : ℕ | nat k ∈ S} ∈ (hyperfilter ℕ : Filter ℕ) := by
  by_contra hnot
  have hA : {k : ℕ | nat k ∉ S} ∈ (hyperfilter ℕ : Filter ℕ) :=
    (hyperfilter ℕ).mem_or_compl_mem {k : ℕ | nat k ∈ S} |>.resolve_left hnot
  have hpcS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hno_iso : ∀ x ∈ S, ∀ U : Set UltrafilterCantorChain,
      IsOpen U → U ∩ S = {x} → False := by
    intro x hxS U hUo hUS
    have hclopen : IsClopen ((Subtype.val : S → UltrafilterCantorChain) ⁻¹' {x}) := by
      refine ⟨isClosed_singleton.preimage continuous_subtype_val, ?_⟩
      have heq : (Subtype.val : S → UltrafilterCantorChain) ⁻¹' {x} =
          (Subtype.val : S → UltrafilterCantorChain) ⁻¹' U := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ h ▸ (hUS ▸ mem_singleton x).1, fun h ↦ mem_singleton_iff.mp (hUS ▸ ⟨h, hy⟩)⟩
      rw [heq]
      exact hUo.preimage continuous_subtype_val
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have : (⟨x, hxS⟩ : S) ∈ (∅ : Set S) := hemp ▸ rfl
      exact this
    · apply hnt
      intro a ha b hb
      have ha' : a = x := by
        have : (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set UltrafilterCantorChain) := by
          rw [huniv]; trivial
        exact this
      have hb' : b = x := by
        have : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set UltrafilterCantorChain) := by
          rw [huniv]; trivial
        exact this
      exact ha'.trans hb'.symm
  -- Step 1: S ∩ range nat = ∅
  have hno_nat : ∀ k : ℕ, nat k ∉ S := by
    intro k hkS
    let U : Set UltrafilterCantorChain := nat '' ({j : ℕ | nat j ∉ S} ∪ {k})
    have hUo : IsOpen U := by
      refine ⟨fun _ ↦ Filter.mem_of_superset hA fun j hj ↦ ⟨j, Or.inl hj, rfl⟩,
        (fun ⟨_, _, h⟩ ↦ by cases h),
        fun m ↦ by
          have heq : {c : ℕ → Bool | layer m c ∈ U} = ∅ := by
            ext c; simp [U]
          rw [heq]; exact isOpen_empty,
        (fun _ ⟨_, _, h⟩ ↦ by cases h),
        (fun _ _ ⟨_, _, h⟩ ↦ by cases h)⟩
    refine hno_iso (nat k) hkS U hUo ?_
    ext z
    simp only [U, mem_inter_iff, mem_image, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, hj | rfl, rfl⟩, hzS⟩
      · exact (hj hzS).elim
      · rfl
    · rintro rfl; exact ⟨⟨k, Or.inr rfl, rfl⟩, hkS⟩
  -- Step 2: infty ∉ S
  have hno_infty : infty ∉ S := by
    intro hinfS
    refine hno_iso infty hinfS (insert infty (range nat)) isOpen_inftyNat ?_
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨k, rfl⟩, hzS⟩
      · rfl
      · exact (hno_nat k hzS).elim
    · rintro rfl; exact ⟨Or.inl rfl, hinfS⟩
  -- Step 3: S ⊆ range layer, and coordinate c is constant on S
  let coord : UltrafilterCantorChain → (ℕ → Bool) := fun
    | .layer _ c => c
    | _ => fun _ ↦ false
  have hcoord : ∀ x ∈ S, ∀ y ∈ S, coord x = coord y := by
    intro x hxS y hyS
    funext k
    by_contra hne
    let U₁ : Set UltrafilterCantorChain :=
      {z | ∃ m c, c k = coord x k ∧ z = layer m c} ∪ nat '' {j : ℕ | nat j ∉ S}
    let U₂ : Set UltrafilterCantorChain :=
      {z | ∃ m c, c k ≠ coord x k ∧ z = layer m c} ∪ nat '' {j : ℕ | nat j ∉ S}
    have hU₁o : IsOpen U₁ := isOpen_cantorCyl_union_nat (isOpen_coord_eq k (coord x k)) hA
    have hU₂o : IsOpen U₂ := isOpen_cantorCyl_union_nat (isOpen_coord_ne k (coord x k)) hA
    have hcov : S ⊆ U₁ ∪ U₂ := fun z hzS ↦ by
      cases z with
      | infty => exact (hno_infty hzS).elim
      | nat j => exact (hno_nat j hzS).elim
      | layer m c =>
        by_cases h : c k = coord x k
        · exact Or.inl (Or.inl ⟨m, c, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨m, c, h, rfl⟩)
    have hxU₁ : x ∈ U₁ := by
      cases x with
      | infty => exact (hno_infty hxS).elim
      | nat j => exact (hno_nat j hxS).elim
      | layer m c => exact Or.inl ⟨m, c, rfl, rfl⟩
    have hyU₂ : y ∈ U₂ := by
      cases y with
      | infty => exact (hno_infty hyS).elim
      | nat j => exact (hno_nat j hyS).elim
      | layer m c => exact Or.inl ⟨m, c, Ne.symm hne, rfl⟩
    obtain ⟨z, hzS, hz₁, hz₂⟩ := hS U₁ U₂ hU₁o hU₂o hcov ⟨x, hxS, hxU₁⟩ ⟨y, hyS, hyU₂⟩
    cases z with
    | infty => exact (hno_infty hzS).elim
    | nat j => exact (hno_nat j hzS).elim
    | layer m c =>
      have h1 : c k = coord x k := by
        rcases hz₁ with ⟨_, c', hc', h⟩ | ⟨_, _, h⟩
        · exact (layer.inj h).2 ▸ hc'
        · cases h
      have h2 : c k ≠ coord x k := by
        rcases hz₂ with ⟨_, c', hc', h⟩ | ⟨_, _, h⟩
        · exact (layer.inj h).2 ▸ hc'
        · cases h
      exact h2 h1
  -- Step 4: Every point in S is isolated in S
  have hSne : S.Nonempty := by
    by_contra hemp
    exact hnt (not_nonempty_iff_eq_empty.mp hemp ▸ subsingleton_empty)
  obtain ⟨x₀, hx₀S⟩ := hSne
  cases x₀ with
  | infty => exact hno_infty hx₀S
  | nat k => exact hno_nat k hx₀S
  | layer m₀ c₀ =>
    have hS_fibre : ∀ z ∈ S, ∃ m : ℕ, z = layer m c₀ := fun z hzS ↦ by
      cases z with
      | infty => exact (hno_infty hzS).elim
      | nat j => exact (hno_nat j hzS).elim
      | layer m c =>
        have hcc : c = c₀ := hcoord (layer m c) hzS (layer m₀ c₀) hx₀S
        exact ⟨m, hcc ▸ rfl⟩
    cases m₀ with
    | zero =>
      refine hno_iso (layer 0 c₀) hx₀S _ (isOpen_layer0_punctured c₀ hA) ?_
      ext z
      simp only [mem_inter_iff, mem_union, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨(⟨c, rfl⟩ | ⟨c, hcne, rfl⟩) | ⟨j, hj, rfl⟩, hzS⟩
        · obtain ⟨_, hm⟩ := hS_fibre _ hzS; rw [(layer.inj hm).2]
        · obtain ⟨_, hm⟩ := hS_fibre _ hzS; exact (hcne (layer.inj hm).2).elim
        · exact (hj hzS).elim
      · rintro rfl; exact ⟨Or.inl (Or.inl ⟨c₀, rfl⟩), hx₀S⟩
    | succ m₀ =>
      rcases Nat.even_or_odd m₀ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : k + k + 1 = 2 * k + 1 := by ring
        rw [heq] at hx₀S
        refine hno_iso (layer (2 * k + 1) c₀) hx₀S (oddLayer k) (isOpen_oddLayer k) ?_
        ext z
        simp only [oddLayer, mem_inter_iff, mem_range, mem_singleton_iff]
        constructor
        · rintro ⟨⟨c, rfl⟩, hzS⟩
          obtain ⟨_, hm⟩ := hS_fibre _ hzS; rw [(layer.inj hm).2]
        · rintro rfl; exact ⟨⟨c₀, rfl⟩, hx₀S⟩
      · have heq : 2 * k + 1 + 1 = 2 * k + 2 := by ring
        rw [heq] at hx₀S
        refine hno_iso (layer (2 * k + 2) c₀) hx₀S _ (isOpen_evenLayer_punctured k c₀) ?_
        ext z
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨c, rfl⟩ | ⟨c, hcne, rfl | rfl⟩, hzS⟩
          · obtain ⟨_, hm⟩ := hS_fibre _ hzS; rw [(layer.inj hm).2]
          · obtain ⟨_, hm⟩ := hS_fibre _ hzS; exact (hcne (layer.inj hm).2).elim
          · obtain ⟨_, hm⟩ := hS_fibre _ hzS; exact (hcne (layer.inj hm).2).elim
        · rintro rfl; exact ⟨Or.inl ⟨c₀, rfl⟩, hx₀S⟩

/-- `UltrafilterCantorChain` is biconnected. -/
instance biconnectedSpace : BiconnectedSpace UltrafilterCantorChain where
  partition_subsingleton S T hS hT hdisj _ := by
    by_contra h
    push Not at h
    have hSm := nat_trace_mem_hyperfilter hS (not_subsingleton_iff.mpr h.1)
    have hTm := nat_trace_mem_hyperfilter hT (not_subsingleton_iff.mpr h.2)
    obtain ⟨k, hkS, hkT⟩ := Filter.nonempty_of_mem (Filter.inter_mem hSm hTm)
    exact Set.disjoint_left.mp hdisj hkS hkT

/-- `UltrafilterCantorChain` has no dispersion point: for any `p`, `range nat \ {p}` is an infinite
connected subset of `{p}ᶜ`. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterCantorChain := by
  intro ⟨p, hp⟩
  let A : Set UltrafilterCantorChain := {x | (∃ k : ℕ, x = nat k) ∧ x ≠ p}
  have hAsub : A ⊆ {p}ᶜ := fun _ hx ↦ hx.2
  have hApc : IsPreconnected A := by
    intro U V hUo hVo _ ⟨_, ⟨⟨k₁, rfl⟩, _⟩, hxU⟩ ⟨_, ⟨⟨k₂, rfl⟩, _⟩, hyV⟩
    have huU := hUo.1 ⟨k₁, hxU⟩
    have huV := hVo.1 ⟨k₂, hyV⟩
    have hne_p : {k : ℕ | nat k ≠ p} ∈ (hyperfilter ℕ : Filter ℕ) := by
      cases p with
      | nat m =>
        have hcof : ({k : ℕ | nat k ≠ nat m}ᶜ : Set ℕ).Finite := by
          refine (finite_singleton m).subset fun k hk ↦ ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_not, nat.injEq] at hk
          exact hk
        exact hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
      | infty => exact Filter.mem_of_superset Filter.univ_mem fun k _ h ↦ by cases h
      | layer _ _ => exact Filter.mem_of_superset Filter.univ_mem fun k _ h ↦ by cases h
    obtain ⟨k, ⟨hkU, hkV⟩, hkp⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem huU huV) hne_p)
    exact ⟨nat k, ⟨⟨k, rfl⟩, hkp⟩, hkU, hkV⟩
  have hAnt : ¬A.Subsingleton := by
    intro hs
    have hinf : ({k : ℕ | nat k ≠ p}).Infinite := by
      cases p with
      | nat m =>
        have heq : {k : ℕ | nat k ≠ nat m} = ({m}ᶜ : Set ℕ) := by ext k; simp
        rw [heq]; exact (finite_singleton m).infinite_compl
      | infty => exact infinite_univ.mono fun k _ h ↦ by cases h
      | layer _ _ => exact infinite_univ.mono fun k _ h ↦ by cases h
    obtain ⟨k₁, hk₁⟩ := hinf.nonempty
    obtain ⟨k₂, hk₂, hne⟩ := (hinf.sdiff (finite_singleton k₁)).nonempty
    exact hne (nat.inj (hs ⟨⟨k₂, rfl⟩, hk₂⟩ ⟨⟨k₁, rfl⟩, hk₁⟩))
  exact hAnt (hp A hAsub hApc)

/-- `UltrafilterCantorChain` is totally path disconnected, being T₁ and biconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace UltrafilterCantorChain :=
  totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace

/-- `UltrafilterCantorChain` is not locally connected: `oddLayer 0` is an open Cantor subspace. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace UltrafilterCantorChain := by
  intro hLC
  let c₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨V, ⟨hVo, hc₀V, hVconn⟩, hVsub⟩ :=
    (hLC.open_connected_basis (layer 1 c₀)).mem_iff.mp
      ((isOpen_oddLayer 0).mem_nhds ⟨c₀, rfl⟩)
  obtain ⟨c₁, hc₁V, hc₁ne⟩ := cantor_exists_ne_of_isOpen (hVo.2.2.1 1) hc₀V
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c₁ k ≠ c₀ k := by
    by_contra h; push Not at h; exact hc₁ne (funext h)
  let G : Set UltrafilterCantorChain := layer 1 '' {c : ℕ → Bool | c k = c₀ k}
  let H : Set UltrafilterCantorChain := layer 1 '' {c : ℕ → Bool | c k ≠ c₀ k}
  have hopen_sub : ∀ W : Set (ℕ → Bool), IsOpen W → IsOpen (layer 1 '' W) := by
    intro W hWo
    refine ⟨(fun ⟨_, _, _, h⟩ ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h), fun m ↦ ?_,
      (fun _ ⟨_, _, h⟩ ↦ by have := (layer.inj h).1; omega),
      (fun _ _ ⟨_, _, h⟩ ↦ by have := (layer.inj h).1; omega)⟩
    by_cases hm : m = 1
    · subst hm
      have heq : {c : ℕ → Bool | layer 1 c ∈ layer 1 '' W} = W := by ext c; simp
      rw [heq]; exact hWo
    · have heq : {c : ℕ → Bool | layer m c ∈ layer 1 '' W} = ∅ := by
        ext c
        simp only [mem_ofPred_eq, mem_image, layer.injEq, mem_empty_iff_false, iff_false,
          not_exists]
        intro _ h; exact hm h.2.1.symm
      rw [heq]; exact isOpen_empty
  have hGo : IsOpen G := hopen_sub _ (isOpen_coord_eq k (c₀ k))
  have hHo : IsOpen H := hopen_sub _ (isOpen_coord_ne k (c₀ k))
  have hcov : V ⊆ G ∪ H := fun x hxV ↦ by
    obtain ⟨c, rfl⟩ := hVsub hxV
    by_cases h : c k = c₀ k
    · exact Or.inl ⟨c, h, rfl⟩
    · exact Or.inr ⟨c, h, rfl⟩
  obtain ⟨x, -, ⟨c, hc1, rfl⟩, ⟨c', hc2, heq⟩⟩ := hVconn.isPreconnected G H hGo hHo hcov
    ⟨layer 1 c₀, hc₀V, c₀, rfl, rfl⟩ ⟨layer 1 c₁, hc₁V, c₁, hk, rfl⟩
  exact hc2 ((layer.inj heq).2 ▸ hc1)

end UltrafilterCantorChain

end TopologyByExample
