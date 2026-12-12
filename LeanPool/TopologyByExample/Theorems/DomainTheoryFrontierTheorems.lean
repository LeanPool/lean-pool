/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
public import LeanPool.TopologyByExample.Theorems.DomainTheoryLandmarks
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Cardinality

/-!
# Frontier ZFC Obstruction Theorems for Non-Hausdorff Topology and Domain Theory

This file proves sharp ZFC obstruction theorems that tighten the classification
of the 23-property domain-theory study under ambient `T0Space`:

1. `bSpace_of_cSpace_of_prespectral`: every `CSpace` with a basis of compact open sets is a
   `BSpace`.
2. `bSpace_of_countable_of_cSpace_of_dSpace`: every countable continuous domain (`CSpace ∧ DSpace`)
   is algebraic (`BSpace`).
3. `finite_of_noetherian_of_sober_of_tdSpace`: every Noetherian sober `TDSpace` is finite.
4. `countable_of_noetherian_of_sober_of_firstCountable`: every Noetherian sober first-countable
   space is countable.
5. `countable_of_noetherian_of_tdSpace_of_dSpace_of_firstCountable`: every Noetherian `TDSpace`
   `DSpace` that is first-countable is countable.
6. `secondCountableTopology_of_countable_of_stablyCompact`: every countable stably compact space
   is second-countable.
7. `prespectralSpace_of_countable_of_locallyCompact_of_sober`: every countable sober locally
   compact space has a basis of compact open sets.

This file was written by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

private theorem closed_wf_of_noetherian (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    WellFounded (fun (A B : TopologicalSpace.Closeds X) ↦ A < B) := by
  have hwf : WellFounded (fun (U V : TopologicalSpace.Opens X) ↦ V < U) :=
    wellFounded_gt
  refine Subrelation.wf (r := InvImage (fun U V : TopologicalSpace.Opens X ↦ V < U)
      (fun F : TopologicalSpace.Closeds X ↦ F.compl)) ?_ (InvImage.wf _ hwf)
  intro A B hAB
  exact (TopologicalSpace.Closeds.complOrderIso X).strictMono hAB

private theorem not_countable_Ioo_zero_one : ¬ Countable (Set.Ioo (0 : ℝ) 1) := by
  intro hcnt
  have hle : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-! ## 1. `c-space ∧ compact-open-basis → b-space` (without `T0Space`) -/

/-- Every `CSpace` with a basis of compact open sets (`PrespectralSpace`) is a `BSpace`, without
requiring `T0Space`. -/
theorem bSpace_of_cSpace_of_prespectral {X : Type*} [TopologicalSpace X]
    [CSpace X] [PrespectralSpace X] : BSpace X := by
  refine ⟨fun U hU x hx ↦ ?_⟩
  obtain ⟨K, ⟨hKopen, hKcomp⟩, hxK, hKU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hU
  have hcov : ∀ z ∈ K, ∃ y ∈ K, z ∈ interior (saturation {y}) :=
    fun z hz ↦ CSpace.exists_mem_interior_saturation K hKopen z hz
  choose f hfK hzf using hcov
  have hKsub : K ⊆ ⋃ z : K, interior (saturation {f z.val z.property}) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hzf z hz⟩
  obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover
    (fun z : K ↦ interior (saturation {f z.val z.property}))
    (fun _ ↦ isOpen_interior) hKsub
  classical
  let Fy : Finset X := t.image (fun z : K ↦ f z.val z.property)
  let Fx : Finset X := Fy.filter (fun y ↦ SpecLE y x)
  have hFx_ne : Fx.Nonempty := by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hxK)
    refine ⟨f z.val z.property, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩⟩
    have hmem := interior_subset hxz
    rw [saturation_singleton_eq] at hmem
    exact hmem
  have hmin_aux : ∀ (n : ℕ) (S : Finset X), S.card = n → S.Nonempty →
      ∃ y₀ ∈ S, ∀ y ∈ S, SpecLE y y₀ → SpecLE y₀ y := by
    intro n
    induction n with
    | zero => intro S hcard hne; exact absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
    | succ n ih =>
      intro S hcard hne
      obtain ⟨a, ha⟩ := hne
      by_cases hamin : ∀ y ∈ S, SpecLE y a → SpecLE a y
      · exact ⟨a, ha, hamin⟩
      · push Not at hamin
        obtain ⟨b, hb, hba, hnab⟩ := hamin
        have hne' : b ≠ a := fun h ↦ hnab (h ▸ specLE_refl a)
        let S' := S.erase a
        have hb' : b ∈ S' := Finset.mem_erase.mpr ⟨hne', hb⟩
        have hcard' : S'.card = n := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem ha, hcard]
          omega
        obtain ⟨y₀, hy₀', hy₀min⟩ := ih S' hcard' ⟨b, hb'⟩
        refine ⟨y₀, Finset.mem_of_mem_erase hy₀', fun y hy hyy₀ ↦ ?_⟩
        by_cases hya : y = a
        · subst hya
          have hby₀ : SpecLE b y₀ := hba.trans hyy₀
          have hy₀b : SpecLE y₀ b := hy₀min b hb' hby₀
          exact absurd (hyy₀.trans hy₀b) hnab
        · exact hy₀min y (Finset.mem_erase.mpr ⟨hya, hy⟩) hyy₀
  obtain ⟨y₀, hy₀Fx, hy₀min⟩ := hmin_aux Fx.card Fx rfl hFx_ne
  have hy₀Fy : y₀ ∈ Fy := (Finset.mem_filter.mp hy₀Fx).1
  have hy₀x : SpecLE y₀ x := (Finset.mem_filter.mp hy₀Fx).2
  obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hy₀Fy
  have hy₀K : f z₀.val z₀.property ∈ K := hfK z₀.val z₀.property
  obtain ⟨w, hwK, hy₀w⟩ := CSpace.exists_mem_interior_saturation K hKopen _ hy₀K
  obtain ⟨z₁, hz₁, hwz₁⟩ := mem_iUnion₂.mp (ht hwK)
  have hy₁w : SpecLE (f z₁.val z₁.property) w := by
    have := interior_subset hwz₁; rw [saturation_singleton_eq] at this; exact this
  have hwy₀ : SpecLE w (f z₀.val z₀.property) := by
    have := interior_subset hy₀w; rw [saturation_singleton_eq] at this; exact this
  have hy₁y₀ : SpecLE (f z₁.val z₁.property) (f z₀.val z₀.property) := hy₁w.trans hwy₀
  have hy₁Fx : f z₁.val z₁.property ∈ Fx :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z₁, hz₁, rfl⟩, hy₁y₀.trans hy₀x⟩
  have hy₀y₁ : SpecLE (f z₀.val z₀.property) (f z₁.val z₁.property) := hy₀min _ hy₁Fx hy₁y₀
  have hy₀w_le : SpecLE (f z₀.val z₀.property) w := hy₀y₁.trans hy₁w
  have hsat_eq : saturation {w} = saturation {f z₀.val z₀.property} := by
    ext v
    simp only [saturation_singleton_eq]
    exact ⟨fun hwv ↦ hy₀w_le.trans hwv, fun hy₀v ↦ hwy₀.trans hy₀v⟩
  rw [hsat_eq] at hy₀w
  have hopen : IsOpen (saturation {f z₀.val z₀.property}) := by
    have heq : saturation {f z₀.val z₀.property} =
        interior (saturation {f z₀.val z₀.property}) := by
      refine Subset.antisymm (fun v hv ↦ ?_) interior_subset
      rw [saturation_singleton_eq] at hv
      exact specLE_iff_forall_isOpen.mp hv _ isOpen_interior hy₀w
    rw [heq]
    exact isOpen_interior
  refine ⟨f z₀.val z₀.property, hKU hy₀K, hopen, ?_⟩
  rw [saturation_singleton_eq]
  exact hy₀x

/-! ## 2. `countable ∧ c-space ∧ d-space → b-space` -/

private theorem exists_dyadic_chain {X : Type*} {P : X → Prop} {WB : X → X → Prop}
    (hWB_trans : ∀ {a b c}, WB a b → WB b c → WB a c)
    (hinterp : ∀ {a b}, P a → P b → WB a b → ∃ c, P c ∧ WB a c ∧ WB c b)
    {a₀ x₀ : X} (ha₀P : P a₀) (hx₀P : P x₀) (ha₀x₀ : WB a₀ x₀) :
    ∃ val : (n k : ℕ) → k ≤ 2 ^ n → X,
      (∀ n k hk, P (val n k hk)) ∧
      (∀ (n₁ k₁ : ℕ) (hk₁ : k₁ ≤ 2 ^ n₁) (n₂ k₂ : ℕ) (hk₂ : k₂ ≤ 2 ^ n₂),
        (k₁ : ℝ) / (2 : ℝ) ^ n₁ = (k₂ : ℝ) / (2 : ℝ) ^ n₂ → val n₁ k₁ hk₁ = val n₂ k₂ hk₂) ∧
      (∀ (n₁ k₁ : ℕ) (hk₁ : k₁ ≤ 2 ^ n₁) (n₂ k₂ : ℕ) (hk₂ : k₂ ≤ 2 ^ n₂),
        (k₁ : ℝ) / (2 : ℝ) ^ n₁ < (k₂ : ℝ) / (2 : ℝ) ^ n₂ →
          WB (val n₁ k₁ hk₁) (val n₂ k₂ hk₂)) := by
  classical
  let Step : ∀ n, { f : Fin (2 ^ n + 1) → X //
      (∀ i : Fin (2 ^ n + 1), P (f i)) ∧
      (∀ (i : ℕ) (hi : i < 2 ^ n), WB (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) } →
      { f : Fin (2 ^ (n + 1) + 1) → X //
        (∀ i : Fin (2 ^ (n + 1) + 1), P (f i)) ∧
        (∀ (i : ℕ) (hi : i < 2 ^ (n + 1)), WB (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) } := by
    intro n cur
    let mid : ∀ (k : ℕ) (hk : k < 2 ^ n),
        { c : X // P c ∧ WB (cur.val ⟨k, by omega⟩) c ∧ WB c (cur.val ⟨k + 1, by omega⟩) } :=
      fun k hk ↦
        let h := hinterp (cur.property.1 ⟨k, by omega⟩) (cur.property.1 ⟨k + 1, by omega⟩)
          (cur.property.2 k hk)
        ⟨h.choose, h.choose_spec⟩
    let next : Fin (2 ^ (n + 1) + 1) → X := fun i ↦
      if h : i.val % 2 = 0 then
        cur.val ⟨i.val / 2, by have hi := i.isLt; have hp := pow_succ 2 n; omega⟩
      else
        (mid (i.val / 2) (by have hi := i.isLt; have hp := pow_succ 2 n; omega)).val
    refine ⟨next, ?_, ?_⟩
    · intro i
      dsimp only [next]
      split_ifs with h
      · exact cur.property.1 _
      · exact (mid (i.val / 2) (by have hi := i.isLt; have hp := pow_succ 2 n; omega)).property.1
    · intro i hi
      dsimp only [next]
      have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      by_cases he : i % 2 = 0
      · have he1 : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [he, he1, ↓reduceDIte]
        have hm : ∀ (a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n), a = b →
            (mid a ha).val = (mid b hb).val := by
          intro a b ha hb hab; subst hab; rfl
        rw [hm ((i + 1) / 2) (i / 2) (by omega) (by omega) hdiv]
        exact (mid (i / 2) (by omega)).property.2.1
      · have he1 : (i + 1) % 2 = 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [he, he1, ↓reduceDIte]
        have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (2 ^ n + 1)) =
            ⟨i / 2 + 1, by omega⟩ := Fin.ext hdiv
        rw [hfin]
        exact (mid (i / 2) (by omega)).property.2.2
  let base : { f : Fin (2 ^ 0 + 1) → X //
      (∀ i : Fin (2 ^ 0 + 1), P (f i)) ∧
      (∀ (i : ℕ) (hi : i < 2 ^ 0), WB (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) } :=
    ⟨fun i ↦ if i.val = 0 then a₀ else x₀,
      fun i ↦ by dsimp; split_ifs; exacts [ha₀P, hx₀P],
      fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa using ha₀x₀⟩
  let level : ∀ n, { f : Fin (2 ^ n + 1) → X //
      (∀ i : Fin (2 ^ n + 1), P (f i)) ∧
      (∀ (i : ℕ) (hi : i < 2 ^ n), WB (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) } :=
    Nat.rec base Step
  have hlevel_double : ∀ n k (hk : k ≤ 2 ^ n),
      (level (n + 1)).val ⟨2 * k, by have := pow_succ 2 n; omega⟩ =
        (level n).val ⟨k, by omega⟩ := by
    intro n k hk
    change (if h : (2 * k) % 2 = 0 then _ else _) = _
    have h0 : (2 * k) % 2 = 0 := by omega
    simp only [h0, ↓reduceDIte]
    exact congrArg (level n).val (Fin.ext (by dsimp; omega))
  have hlevel_shift : ∀ n m k (hk : k ≤ 2 ^ n),
      (level (n + m)).val ⟨k * 2 ^ m, by
        have : k * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right _ hk
        rw [← pow_add] at this; omega⟩ = (level n).val ⟨k, by omega⟩ := by
    intro n m
    induction m with
    | zero => intro k hk; simp
    | succ m ih =>
      intro k hk
      have h1 : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
      have hle : k * 2 ^ m ≤ 2 ^ (n + m) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ hk
      have hbd1 : k * 2 ^ (m + 1) < 2 ^ (n + (m + 1)) + 1 := by
        have : k * 2 ^ (m + 1) ≤ 2 ^ n * 2 ^ (m + 1) := Nat.mul_le_mul_right _ hk
        rw [← pow_add] at this; omega
      have heq : (⟨k * 2 ^ (m + 1), hbd1⟩ : Fin (2 ^ (n + (m + 1)) + 1)) =
          ⟨2 * (k * 2 ^ m), by rw [← Nat.add_assoc, pow_succ]; omega⟩ := Fin.ext h1
      rw [heq]
      exact (hlevel_double (n + m) (k * 2 ^ m) hle).trans (ih k hk)
  have hlevel_mono : ∀ n {i j : ℕ} (hi : i < j) (hj : j ≤ 2 ^ n),
      WB ((level n).val ⟨i, by omega⟩) ((level n).val ⟨j, by omega⟩) := by
    intro n i j hi hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hij : i = j
      · subst hij
        exact (level n).property.2 i (by omega)
      · exact hWB_trans (ih (by omega) (by omega)) ((level n).property.2 j (by omega))
  let val : (n : ℕ) → (k : ℕ) → k ≤ 2 ^ n → X := fun n k hk ↦ (level n).val ⟨k, by omega⟩
  have hcomm : ∀ a b (h : a = b) (i : Fin (2 ^ a + 1)) (j : Fin (2 ^ b + 1)),
      i.val = j.val → (level a).val i = (level b).val j := by
    intro a b h; subst h; intro i j hij; exact congrArg (level a).val (Fin.ext hij)
  refine ⟨val, fun n k hk ↦ (level n).property.1 ⟨k, by omega⟩, ?_, ?_⟩
  · intro n₁ k₁ hk₁ n₂ k₂ hk₂ heq
    have hmul : k₁ * 2 ^ n₂ = k₂ * 2 ^ n₁ := by
      have h2₁ : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      have h2₂ : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
      exact_mod_cast (div_eq_div_iff h2₁.ne' h2₂.ne').mp heq
    dsimp only [val]
    rw [← hlevel_shift n₁ n₂ k₁ hk₁, ← hlevel_shift n₂ n₁ k₂ hk₂]
    exact hcomm (n₁ + n₂) (n₂ + n₁) (Nat.add_comm n₁ n₂) _ _ hmul
  · intro n₁ k₁ hk₁ n₂ k₂ hk₂ hlt
    have hmul : k₁ * 2 ^ n₂ < k₂ * 2 ^ n₁ := by
      have h2₁ : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      have h2₂ : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
      exact_mod_cast (div_lt_div_iff₀ h2₁ h2₂).mp hlt
    dsimp only [val]
    rw [← hlevel_shift n₁ n₂ k₁ hk₁, ← hlevel_shift n₂ n₁ k₂ hk₂]
    have hle : k₂ * 2 ^ n₁ ≤ 2 ^ (n₁ + n₂) := by
      rw [pow_add, Nat.mul_comm (2 ^ n₁)]; exact Nat.mul_le_mul_right _ hk₂
    rw [hcomm (n₂ + n₁) (n₁ + n₂) (Nat.add_comm n₂ n₁) _ ⟨k₂ * 2 ^ n₁, by omega⟩ rfl]
    exact hlevel_mono (n₁ + n₂) hmul hle

/-- Every countable continuous domain (`Countable ∧ CSpace ∧ DSpace`) is algebraic (`BSpace`). -/
theorem bSpace_of_countable_of_cSpace_of_dSpace {X : Type*} [TopologicalSpace X]
    [Countable X] [CSpace X] [DSpace X] : BSpace X := by
  classical
  have : T0Space X := DSpace.t0
  by_contra hB
  have hB' : ∃ U : Set X, IsOpen U ∧ ∃ x₀ ∈ U,
      ∀ y ∈ U, IsOpen (saturation ({y} : Set X)) → x₀ ∉ saturation ({y} : Set X) := by
    by_contra h
    push Not at h
    exact hB ⟨h⟩
  obtain ⟨U, hU, x₀, hx₀U, hno⟩ := hB'
  let P : X → Prop := fun y ↦ y ∈ U ∧ SpecLE y x₀
  let WB : X → X → Prop := fun a b ↦ b ∈ interior (saturation ({a} : Set X))
  have hWB_le : ∀ {a b}, WB a b → SpecLE a b := fun h ↦ by
    have := interior_subset h; rw [saturation_singleton_eq] at this; exact this
  have hWB_trans_le : ∀ {a b c}, WB a b → SpecLE b c → WB a c :=
    fun hab hbc ↦ specLE_iff_forall_isOpen.mp hbc _ isOpen_interior hab
  have hnot_self : ∀ {y}, P y → ¬ WB y y := by
    intro y hy hyy
    have hopen : IsOpen (saturation ({y} : Set X)) := by
      have heq : saturation ({y} : Set X) = interior (saturation ({y} : Set X)) :=
        Subset.antisymm (fun v hv ↦ by
          rw [saturation_singleton_eq] at hv
          exact specLE_iff_forall_isOpen.mp hv _ isOpen_interior hyy) interior_subset
      rw [heq]
      exact isOpen_interior
    exact hno y hy.1 hopen (by rw [saturation_singleton_eq]; exact hy.2)
  have hinterp : ∀ {a b}, P a → P b → WB a b → ∃ c, P c ∧ WB a c ∧ WB c b := by
    intro a b ha hb hab
    obtain ⟨c, hcV, hcb⟩ := CSpace.exists_mem_interior_saturation (interior (saturation {a}))
      isOpen_interior b hab
    refine ⟨c, ⟨specLE_iff_forall_isOpen.mp (hWB_le hcV) U hU ha.1, (hWB_le hcb).trans hb.2⟩,
      hcV, hcb⟩
  obtain ⟨a₀, ha₀U, ha₀x₀⟩ := CSpace.exists_mem_interior_saturation U hU x₀ hx₀U
  obtain ⟨val, hvalP, hval_eq, hval_lt⟩ := exists_dyadic_chain (P := P) (WB := WB)
    (fun hab hbc ↦ hWB_trans_le hab (hWB_le hbc)) hinterp
    ⟨ha₀U, hWB_le ha₀x₀⟩ ⟨hx₀U, specLE_refl x₀⟩ ha₀x₀
  let D : Set.Ioo (0 : ℝ) 1 → Set X := fun r ↦
    { y : X | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), (k : ℝ) / (2 : ℝ) ^ n < r.val ∧ y = val n k hk }
  have hD_ne : ∀ r, (D r).Nonempty := fun r ↦
    ⟨val 0 0 (by omega), 0, 0, by omega, by simpa using r.property.1, rfl⟩
  have hD_dir : ∀ r, DirectedOn SpecLE (D r) := by
    intro r y₁ hy₁ y₂ hy₂
    obtain ⟨n₁, k₁, hk₁, hlt₁, rfl⟩ := hy₁
    obtain ⟨n₂, k₂, hk₂, hlt₂, rfl⟩ := hy₂
    rcases lt_trichotomy ((k₁ : ℝ) / (2 : ℝ) ^ n₁) ((k₂ : ℝ) / (2 : ℝ) ^ n₂) with h | h | h
    · exact ⟨val n₂ k₂ hk₂, ⟨n₂, k₂, hk₂, hlt₂, rfl⟩, hWB_le (hval_lt n₁ k₁ hk₁ n₂ k₂ hk₂ h),
        specLE_refl _⟩
    · rw [hval_eq n₁ k₁ hk₁ n₂ k₂ hk₂ h]
      exact ⟨val n₂ k₂ hk₂, ⟨n₂, k₂, hk₂, hlt₂, rfl⟩, specLE_refl _, specLE_refl _⟩
    · exact ⟨val n₁ k₁ hk₁, ⟨n₁, k₁, hk₁, hlt₁, rfl⟩, specLE_refl _,
        hWB_le (hval_lt n₂ k₂ hk₂ n₁ k₁ hk₁ h)⟩
  have hsup : ∀ r : Set.Ioo (0 : ℝ) 1, ∃ s : X, IsSpecLUB (D r) s ∧ s ∈ closure (D r) :=
    fun r ↦ DSpace.exists_lub_and_mem_closure (D r) (hD_ne r) (hD_dir r)
  choose s hsLUB hsCl using hsup
  have hinj : Function.Injective s := by
    intro r₁ r₂ heq
    by_contra hne
    wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · exact this (r₁ := r₂) (r₂ := r₁) heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ hne (Subtype.ext h.symm)))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (3 : ℝ) / (2 : ℝ) ^ n < r₂.val - r₁.val := by
      have hpos : (0 : ℝ) < r₂.val - r₁.val := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (3 / (r₂.val - r₁.val))
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h3 : 3 / (r₂.val - r₁.val) < (2 : ℝ) ^ n := hn.trans h2n
      exact (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hpos).mp h3 |>.trans_eq (mul_comm _ _))
    let k₁ : ℕ := Nat.floor (r₁.val * (2 : ℝ) ^ n) + 1
    let k₂ : ℕ := k₁ + 1
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk₁cast : (k₁ : ℝ) = (Nat.floor (r₁.val * (2 : ℝ) ^ n) : ℝ) + 1 := by simp [k₁]
    have hr₁_lt : r₁.val < (k₁ : ℝ) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ h2n]
      linarith [Nat.lt_floor_add_one (r₁.val * (2 : ℝ) ^ n)]
    have hk₁_le : (k₁ : ℝ) / (2 : ℝ) ^ n ≤ r₁.val + 1 / (2 : ℝ) ^ n := by
      rw [div_le_iff₀ h2n]
      have hfl : (Nat.floor (r₁.val * (2 : ℝ) ^ n) : ℝ) ≤ r₁.val * (2 : ℝ) ^ n :=
        Nat.floor_le (by have := r₁.property.1; positivity)
      linarith [mul_add r₁.val (1 / (2 : ℝ) ^ n) ((2 : ℝ) ^ n),
        div_mul_cancel₀ (1 : ℝ) h2n.ne']
    have hq₁_lt_q₂ : (k₁ : ℝ) / (2 : ℝ) ^ n < (k₂ : ℝ) / (2 : ℝ) ^ n := by
      apply div_lt_div_of_pos_right _ h2n; simp [k₂]
    have hq₂_lt_r₂ : (k₂ : ℝ) / (2 : ℝ) ^ n < r₂.val := by
      have : (k₂ : ℝ) / (2 : ℝ) ^ n = (k₁ : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
        simp [k₂, add_div]
      linarith [show (3 : ℝ) / (2 : ℝ) ^ n = 3 * (1 / (2 : ℝ) ^ n) by ring]
    have hk₂_le : k₂ ≤ 2 ^ n := by
      have hlt1 : (k₂ : ℝ) / (2 : ℝ) ^ n < 1 := hq₂_lt_r₂.trans r₂.property.2
      have : (k₂ : ℝ) < (2 : ℝ) ^ n := (div_lt_one h2n).mp hlt1
      exact le_of_lt (by exact_mod_cast this)
    have hk₁_le_pow : k₁ ≤ 2 ^ n := by omega
    have hq₂_le_sr₁ : SpecLE (val n k₂ hk₂_le) (s r₁) := by
      rw [heq]; exact (hsLUB r₂).1 _ ⟨n, k₂, hk₂_le, hq₂_lt_r₂, rfl⟩
    have hsr₁_mem : s r₁ ∈ interior (saturation {val n k₁ hk₁_le_pow}) :=
      hWB_trans_le (hval_lt n k₁ hk₁_le_pow n k₂ hk₂_le hq₁_lt_q₂) hq₂_le_sr₁
    obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.mp (hsCl r₁) _ isOpen_interior hsr₁_mem
    obtain ⟨m, j, hj, hj_lt, rfl⟩ := hyD
    have hj_wb_k₁ : WB (val m j hj) (val n k₁ hk₁_le_pow) :=
      hval_lt m j hj n k₁ hk₁_le_pow (hj_lt.trans hr₁_lt)
    have hk₁_le_j : SpecLE (val n k₁ hk₁_le_pow) (val m j hj) := hWB_le hyV
    exact hnot_self (hvalP m j hj) (hWB_trans_le hj_wb_k₁ hk₁_le_j)
  exact not_countable_Ioo_zero_one (Function.Injective.countable hinj)

/-! ## 3. Noetherian sobriety and `T_D` / first-countability obstructions -/

/-- Every Noetherian sober `TDSpace` is finite. -/
theorem finite_of_noetherian_of_sober_of_tdSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [SoberSpace X] [TDSpace X] : Finite X := by
  classical
  by_contra hinf
  have hwf := closed_wf_of_noetherian X
  let S : Set (TopologicalSpace.Closeds X) := { F | (F.carrier : Set X).Infinite }
  have hS_ne : S.Nonempty :=
    ⟨⊤, by simpa [S] using Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp hinf)⟩
  let F := hwf.min S hS_ne
  have hF_inf : (F.carrier : Set X).Infinite := hwf.min_mem S hS_ne
  have hF_min : ∀ G : TopologicalSpace.Closeds X, G < F → (G.carrier : Set X).Finite := by
    intro G hGF; by_contra hG_inf
    exact @WellFounded.not_lt_min _ _ hwf S G hG_inf hGF
  have hF_irred : IsIrreducible (F.carrier : Set X) := by
    refine ⟨hF_inf.nonempty,
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hFAB ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hFA, hFB⟩ := hnot
    let FA : TopologicalSpace.Closeds X := ⟨F.carrier ∩ A, F.isClosed.inter hA⟩
    let FB : TopologicalSpace.Closeds X := ⟨F.carrier ∩ B, F.isClosed.inter hB⟩
    have hFA_lt : FA < F := lt_of_le_of_ne inter_subset_left (fun heq ↦
      hFA (fun x hx ↦ (heq ▸ hx : x ∈ FA.carrier).2))
    have hFB_lt : FB < F := lt_of_le_of_ne inter_subset_left (fun heq ↦
      hFB (fun x hx ↦ (heq ▸ hx : x ∈ FB.carrier).2))
    have hunion : (F.carrier : Set X) ⊆ FA.carrier ∪ FB.carrier := fun x hx ↦
      (hFAB hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
    exact hF_inf (((hF_min FA hFA_lt).union (hF_min FB hFB_lt)).subset hunion)
  have : QuasiSober X := SoberSpace.toQuasiSober
  obtain ⟨g, hg⟩ := QuasiSober.sober hF_irred F.isClosed
  have hF_eq : (F.carrier : Set X) = closure {g} := hg.symm
  obtain ⟨U, V, hU, hV, hgUV⟩ := TDSpace.isLocallyClosed_singleton g
  have hFsubV : (F.carrier : Set X) ⊆ V := by
    rw [hF_eq]
    exact hV.closure_subset_iff.mpr (singleton_subset_iff.mpr (by
      have : g ∈ ({g} : Set X) := mem_singleton g; rw [hgUV] at this; exact this.2))
  have hgU : g ∈ U := by
    have : g ∈ ({g} : Set X) := mem_singleton g; rw [hgUV] at this; exact this.1
  have hFdiff_eq : (F.carrier : Set X) \ {g} = F.carrier \ U := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxF, hxg⟩
      refine ⟨hxF, fun hxU ↦ hxg ?_⟩
      have : x ∈ U ∩ V := ⟨hxU, hFsubV hxF⟩
      rw [← hgUV] at this
      exact mem_singleton_iff.mp this
    · rintro ⟨hxF, hxU⟩
      exact ⟨hxF, fun h ↦ hxU (h ▸ hgU)⟩
  let G : TopologicalSpace.Closeds X := ⟨F.carrier \ U, F.isClosed.sdiff hU⟩
  have hG_lt : G < F := lt_of_le_of_ne Set.sdiff_subset (fun heq ↦ by
    have hgF : g ∈ F.carrier := by rw [hF_eq]; exact subset_closure (mem_singleton g)
    have : g ∈ G.carrier := by rw [heq]; exact hgF
    exact this.2 hgU)
  have hG_fin : (G.carrier : Set X).Finite := hF_min G hG_lt
  have hF_fin : (F.carrier : Set X).Finite := by
    have : (F.carrier : Set X) ⊆ insert g G.carrier := by
      intro x hx
      by_cases hxg : x = g
      · exact Or.inl hxg
      · right; change x ∈ F.carrier \ U; rw [← hFdiff_eq]; exact ⟨hx, hxg⟩
    exact (hG_fin.insert g).subset this
  exact hF_inf hF_fin

/-- Every Noetherian sober first-countable space is countable. -/
theorem countable_of_noetherian_of_sober_of_firstCountable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [SoberSpace X] [FirstCountableTopology X] :
    Countable X := by
  classical
  have : T0Space X := SoberSpace.toT0Space
  by_contra hunc
  have hwf := closed_wf_of_noetherian X
  let S : Set (TopologicalSpace.Closeds X) := { F | ¬ (F.carrier : Set X).Countable }
  have hS_ne : S.Nonempty := ⟨⊤, fun hc ↦ hunc (Set.countable_univ_iff.mp hc)⟩
  let F := hwf.min S hS_ne
  have hF_unc : ¬ (F.carrier : Set X).Countable := hwf.min_mem S hS_ne
  have hF_min : ∀ G : TopologicalSpace.Closeds X, G < F → (G.carrier : Set X).Countable := by
    intro G hGF; by_contra hG_unc; exact @WellFounded.not_lt_min _ _ hwf S G hG_unc hGF
  have hF_irred : IsIrreducible (F.carrier : Set X) := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hFAB ↦ ?_⟩
    · by_contra he; rw [not_nonempty_iff_eq_empty] at he; exact hF_unc (he ▸ countable_empty)
    · by_contra hnot
      push Not at hnot
      obtain ⟨hFA, hFB⟩ := hnot
      let FA : TopologicalSpace.Closeds X := ⟨F.carrier ∩ A, F.isClosed.inter hA⟩
      let FB : TopologicalSpace.Closeds X := ⟨F.carrier ∩ B, F.isClosed.inter hB⟩
      have hFA_lt : FA < F := lt_of_le_of_ne inter_subset_left (fun heq ↦
        hFA (fun x hx ↦ (heq ▸ hx : x ∈ FA.carrier).2))
      have hFB_lt : FB < F := lt_of_le_of_ne inter_subset_left (fun heq ↦
        hFB (fun x hx ↦ (heq ▸ hx : x ∈ FB.carrier).2))
      have hunion : (F.carrier : Set X) ⊆ FA.carrier ∪ FB.carrier := fun x hx ↦
        (hFAB hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
      exact hF_unc (((hF_min FA hFA_lt).union (hF_min FB hFB_lt)).mono hunion)
  have : QuasiSober X := SoberSpace.toQuasiSober
  obtain ⟨g, hg⟩ := QuasiSober.sober hF_irred F.isClosed
  have hF_eq : (F.carrier : Set X) = closure {g} := hg.symm
  obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens g).exists_antitone_subbasis
  have hdiff_cnt : ∀ n, ((F.carrier : Set X) \ U n).Countable := by
    intro n
    let Gn : TopologicalSpace.Closeds X := ⟨F.carrier \ U n, F.isClosed.sdiff (hU_mem n).2⟩
    have hlt : Gn < F := lt_of_le_of_ne Set.sdiff_subset (fun heq ↦ by
      have hgF : g ∈ F.carrier := by rw [hF_eq]; exact subset_closure (mem_singleton g)
      have : g ∈ Gn.carrier := by rw [heq]; exact hgF
      exact this.2 (hU_mem n).1)
    exact hF_min Gn hlt
  have hFsub : (F.carrier : Set X) ⊆ insert g (⋃ n, (F.carrier : Set X) \ U n) := by
    intro y hyF
    by_cases hall : ∀ n, y ∈ U n
    · left
      have hy_le_g : SpecLE y g := by
        change y ∈ closure {g}; rwa [← hF_eq]
      have hg_le_y : SpecLE g y := by
        rw [specLE_iff_forall_isOpen]
        intro V hV hgV
        obtain ⟨n, hnV⟩ := hU_basis.mem_iff.mp (hV.mem_nhds hgV)
        exact hnV (hall n)
      exact SpecLE.antisymm hy_le_g hg_le_y
    · push Not at hall
      obtain ⟨n, hyn⟩ := hall
      exact Or.inr (mem_iUnion.mpr ⟨n, hyF, hyn⟩)
  exact hF_unc (((countable_iUnion hdiff_cnt).insert g).mono hFsub)

/-- Every Noetherian `TDSpace` `DSpace` that is first-countable is countable. -/
theorem countable_of_noetherian_of_tdSpace_of_dSpace_of_firstCountable
    {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [TDSpace X] [DSpace X] [FirstCountableTopology X] :
    Countable X := by
  classical
  have : T0Space X := DSpace.t0
  by_contra hunc
  have hwf := closed_wf_of_noetherian X
  let S : Set (TopologicalSpace.Closeds X) := { F | ¬ (F.carrier : Set X).Countable }
  have hS_ne : S.Nonempty := ⟨⊤, fun hc ↦ hunc (Set.countable_univ_iff.mp hc)⟩
  let F := hwf.min S hS_ne
  have hF_unc : ¬ (F.carrier : Set X).Countable := hwf.min_mem S hS_ne
  have hF_min : ∀ G : TopologicalSpace.Closeds X, G < F → (G.carrier : Set X).Countable := by
    intro G hGF; by_contra hG_unc; exact @WellFounded.not_lt_min _ _ hwf S G hG_unc hGF
  have hnext : ∀ x ∈ F.carrier, ∃ y ∈ F.carrier, SpecLE x y ∧ x ≠ y := by
    intro x hxF
    obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    have hdiff_cnt : ∀ n, ((F.carrier : Set X) \ U n).Countable := by
      intro n
      let Gn : TopologicalSpace.Closeds X := ⟨F.carrier \ U n, F.isClosed.sdiff (hU_mem n).2⟩
      have hlt : Gn < F := lt_of_le_of_ne Set.sdiff_subset (fun heq ↦ by
        have : x ∈ Gn.carrier := by rw [heq]; exact hxF
        exact this.2 (hU_mem n).1)
      exact hF_min Gn hlt
    have hnot_sub : ¬ (F.carrier : Set X) ⊆ insert x (⋃ n, (F.carrier : Set X) \ U n) :=
      fun hsub ↦ hF_unc (((countable_iUnion hdiff_cnt).insert x).mono hsub)
    obtain ⟨y, hyF, hyNot⟩ := not_subset.mp hnot_sub
    have hyx : y ≠ x := fun h ↦ hyNot (Or.inl h)
    have hyU : ∀ n, y ∈ U n := by
      intro n; by_contra hyn; exact hyNot (Or.inr (mem_iUnion.mpr ⟨n, hyF, hyn⟩))
    have hxy : SpecLE x y := by
      rw [specLE_iff_forall_isOpen]
      intro V hV hxV
      obtain ⟨n, hnV⟩ := hU_basis.mem_iff.mp (hV.mem_nhds hxV)
      exact hnV (hyU n)
    exact ⟨y, hyF, hxy, hyx.symm⟩
  have hF_ne : (F.carrier : Set X).Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he; exact hF_unc (he ▸ countable_empty)
  let step : { x : X // x ∈ F.carrier } → { x : X // x ∈ F.carrier } :=
    fun x ↦ ⟨(hnext x.val x.property).choose, (hnext x.val x.property).choose_spec.1⟩
  let c : ℕ → { x : X // x ∈ F.carrier } :=
    Nat.rec ⟨hF_ne.some, hF_ne.some_mem⟩ (fun _ x ↦ step x)
  have hc_step : ∀ n, SpecLE (c n).val (c (n + 1)).val ∧ (c n).val ≠ (c (n + 1)).val :=
    fun n ↦ (hnext (c n).val (c n).property).choose_spec.2
  have hc_mono : ∀ {m n}, m ≤ n → SpecLE (c m).val (c n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact specLE_refl _
    | step _ ih => exact ih.trans (hc_step _).1
  let D : Set X := range (fun n ↦ (c n).val)
  have hD_dir : DirectedOn SpecLE D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨(c (max m n)).val, ⟨max m n, rfl⟩, hc_mono (le_max_left m n), hc_mono (le_max_right m n)⟩
  obtain ⟨s, hsLUB, hsCl⟩ := DSpace.exists_lub_and_mem_closure D ⟨(c 0).val, 0, rfl⟩ hD_dir
  obtain ⟨U, V, hU, hV, hsUV⟩ := TDSpace.isLocallyClosed_singleton s
  have hsU : s ∈ U := by
    have : s ∈ ({s} : Set X) := mem_singleton s; rw [hsUV] at this; exact this.1
  have hclV : closure {s} ⊆ V := hV.closure_subset_iff.mpr (singleton_subset_iff.mpr (by
    have : s ∈ ({s} : Set X) := mem_singleton s; rw [hsUV] at this; exact this.2))
  obtain ⟨_, hcnU, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hsCl U hU hsU
  have hcn_le_s : SpecLE (c n).val s := hsLUB.1 _ ⟨n, rfl⟩
  have hcn_eq_s : (c n).val = s := by
    have : (c n).val ∈ U ∩ V := ⟨hcnU, hclV hcn_le_s⟩
    rw [← hsUV] at this
    exact mem_singleton_iff.mp this
  have hcn1_le_s : SpecLE (c (n + 1)).val s := hsLUB.1 _ ⟨n + 1, rfl⟩
  rw [← hcn_eq_s] at hcn1_le_s
  exact (hc_step n).2 (SpecLE.antisymm (hc_step n).1 hcn1_le_s)

/-! ## 4. Countable stably compact spaces are second-countable and spectral -/

/-- Every countable compact Hausdorff space is second-countable. -/
private theorem secondCountable_of_countable_compact_t2 (X : Type*) [TopologicalSpace X]
    [Countable X] [CompactSpace X] [T2Space X] : SecondCountableTopology X := by
  classical
  have hfirst : FirstCountableTopology X := by
    refine ⟨fun x ↦ ?_⟩
    have hsep : ∀ y : { y : X // y ≠ x }, ∃ U V : Set X,
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y.val ∈ V ∧ Disjoint U V := by
      intro y
      obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation y.property.symm
      exact ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
    choose U V hU hV hxU hyV hdisj using hsep
    let B : Finset { y : X // y ≠ x } → Set X := fun F ↦ ⋂ y ∈ F, U y
    have hB_basis : (𝓝 x).HasBasis (fun _ : Finset { y : X // y ≠ x } ↦ True) B := by
      refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨F, _, hFW⟩ ↦ ?_⟩⟩
      · obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.mp hW
        have hcomp : IsCompact Oᶜ := hO.isClosed_compl.isCompact
        have hcov : Oᶜ ⊆ ⋃ y : { y : X // y ≠ x }, V y := by
          intro z hz
          have hzx : z ≠ x := fun h ↦ hz (h ▸ hxO)
          exact mem_iUnion.mpr ⟨⟨z, hzx⟩, hyV ⟨z, hzx⟩⟩
        obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover V hV hcov
        refine ⟨F, trivial, fun z hz ↦ hOW ?_⟩
        by_contra hzO
        obtain ⟨y, hyF, hzVy⟩ := mem_iUnion₂.mp (hF hzO)
        have hzUy : z ∈ U y := mem_iInter₂.mp hz y hyF
        exact Set.disjoint_left.mp (hdisj y) hzUy hzVy
      · refine Filter.mem_of_superset ?_ hFW
        exact (isOpen_biInter_finset (fun y _ ↦ hU y)).mem_nhds
          (mem_iInter₂.mpr (fun y _ ↦ hxU y))
    have hcntF : Countable (Finset { y : X // y ≠ x }) := inferInstance
    exact hB_basis.isCountablyGenerated
  have hbase : ∀ x : X, ∃ f : ℕ → Set X, (∀ n, IsOpen (f n) ∧ x ∈ f n) ∧
      (nhds x).HasBasis (fun _ ↦ True) f := by
    intro x
    have := hfirst.nhds_generated_countable x
    obtain ⟨f, hf, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    exact ⟨f, fun n ↦ ⟨(hf n).2, (hf n).1⟩, hb.to_hasBasis (fun n _ ↦ ⟨n, trivial, subset_rfl⟩)
      (fun n _ ↦ ⟨n, trivial, subset_rfl⟩)⟩
  choose f hf hb using hbase
  let S : Set (Set X) := range (fun p : X × ℕ ↦ f p.1 p.2)
  have hS_basis : TopologicalSpace.IsTopologicalBasis S :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨⟨x, n⟩, rfl⟩; exact (hf x n).1)
      (by
        intro x W hxW hW
        obtain ⟨n, -, hnW⟩ := (hb x).mem_iff.mp (hW.mem_nhds hxW)
        exact ⟨f x n, ⟨⟨x, n⟩, rfl⟩, (hf x n).2, hnW⟩)
  exact ⟨⟨S, Set.countable_range _, hS_basis.eq_generateFrom⟩⟩

/-- Every countable stably compact space (`Countable ∧ Sober ∧ Compact ∧ LocallyCompact ∧
Coherent`) is second-countable. -/
theorem secondCountableTopology_of_countable_of_stablyCompact {X : Type*} [t : TopologicalSpace X]
    [Countable X] [SoberSpace X] [CompactSpace X] [LocallyCompactSpace X] [CoherentSpace X] :
    SecondCountableTopology X := by
  classical
  have hsc : StablyCompactSpace X := ⟨⟩
  have hpatch : @CompactSpace X (patchTopology X) ∧ @T2Space X (patchTopology X) :=
    @patchTopology_compact_t2 X t hsc
  have hpatch_le_t : patchTopology X ≤ t := inf_le_left
  have hpatch_le_coc : patchTopology X ≤ cocompactTopology X := inf_le_right
  have hscPatch : @SecondCountableTopology X (patchTopology X) :=
    @secondCountable_of_countable_compact_t2 X (patchTopology X) _ hpatch.1 hpatch.2
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ :=
    @TopologicalSpace.exists_countable_basis X (patchTopology X) hscPatch
  let ℬ' : Set (Set X) := (fun F : Finset ℬ ↦ ⋃ b ∈ F, (b : Set X)) '' Set.univ
  have hℬ'_cnt : ℬ'.Countable := by
    have : Countable ℬ := hℬ_cnt.to_subtype
    exact Set.countable_univ.image _
  let Good := { p : ℬ' × ℬ' // ∃ W : Set X, @IsOpen X t W ∧ p.1.val ⊆ W ∧ W ⊆ p.2.val }
  have : Countable ℬ' := hℬ'_cnt.to_subtype
  have : Countable Good := Subtype.countable
  let pick : Good → Set X := fun p ↦ p.property.choose
  let 𝒰 : Set (Set X) := range pick
  have h𝒰_cnt : 𝒰.Countable := Set.countable_range pick
  have h𝒰_basis : @TopologicalSpace.IsTopologicalBasis X t 𝒰 := by
    refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds X t 𝒰 ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact p.property.choose_spec.1
    · intro x U hxU hU
      obtain ⟨K, hKnhds, hKU, hKcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds x U (hU.mem_nhds hxU)
      obtain ⟨V, hVK, hVopen, hxV⟩ := mem_nhds_iff.mp hKnhds
      let K' := saturation K
      have hK'comp : IsCompact K' := IsCompact.saturation hKcomp
      have hK'sat : IsSaturated K' := isSaturated_saturation K
      have hVK' : V ⊆ K' := hVK.trans (subset_saturation K)
      have hK'U : K' ⊆ U := fun z hz ↦ by
        obtain ⟨a, ha, haz⟩ := mem_saturation_iff.mp hz
        exact specLE_iff_forall_isOpen.mp haz U hU (hKU ha)
      have hV_patch : @IsOpen X (patchTopology X) V := hpatch_le_t V hVopen
      have hU_patch : @IsOpen X (patchTopology X) U := hpatch_le_t U hU
      have hK'_closed_patch : @IsClosed X (patchTopology X) K' := by
        have hco : @IsOpen X (cocompactTopology X) K'ᶜ :=
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨K', hK'comp, hK'sat, rfl⟩
        exact @IsClosed.mk X (patchTopology X) K' (hpatch_le_coc _ hco)
      have hK'_comp_patch : @IsCompact X (patchTopology X) K' :=
        @IsClosed.isCompact X (patchTopology X) K' hpatch.1 hK'_closed_patch
      obtain ⟨b₁, hb₁ℬ, hxb₁, hb₁V⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open X (patchTopology X) ℬ
          hℬ_basis x V hxV hV_patch
      have hb₁_mem : b₁ ∈ ℬ' := ⟨{⟨b₁, hb₁ℬ⟩}, trivial, by simp⟩
      have hcov : ∀ z ∈ K', ∃ b ∈ ℬ, z ∈ b ∧ b ⊆ U := fun z hz ↦
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open X (patchTopology X) ℬ
          hℬ_basis z U (hK'U hz) hU_patch
      choose g hgℬ hzg hgU using hcov
      obtain ⟨s, hs⟩ := @IsCompact.elim_finite_subcover X (patchTopology X) K' _ hK'_comp_patch
        (fun z : K' ↦ g z.val z.property)
        (fun z ↦ @TopologicalSpace.IsTopologicalBasis.isOpen X (patchTopology X) _ ℬ hℬ_basis
          (hgℬ z.val z.property))
        (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzg z hz⟩)
      let F : Finset ℬ := s.image (fun z : K' ↦ ⟨g z.val z.property, hgℬ z.val z.property⟩)
      let B₂ : Set X := ⋃ b ∈ F, (b : Set X)
      have hB₂_mem : B₂ ∈ ℬ' := ⟨F, trivial, rfl⟩
      have hK'B₂ : K' ⊆ B₂ := fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs hz)
        exact mem_biUnion (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hzw
      have hB₂U : B₂ ⊆ U := by
        intro z hz
        obtain ⟨b, hbF, hzb⟩ := mem_iUnion₂.mp hz
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hbF
        exact hgU w.val w.property hzb
      let p : Good := ⟨(⟨b₁, hb₁_mem⟩, ⟨B₂, hB₂_mem⟩), ⟨V, hVopen, hb₁V, hVK'.trans hK'B₂⟩⟩
      refine ⟨pick p, ⟨p, rfl⟩, p.property.choose_spec.2.1 hxb₁,
        p.property.choose_spec.2.2.trans hB₂U⟩
  exact ⟨⟨𝒰, h𝒰_cnt, h𝒰_basis.eq_generateFrom⟩⟩

private theorem exists_dyadic_open_compact_chain {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hxU : x ∈ U) :
    ∃ (Vd Kd : (n k : ℕ) → k ≤ 2 ^ n → Set X),
      (∀ n k hk, IsOpen (Vd n k hk)) ∧
      (∀ n k (hk : k < 2 ^ n), IsCompact (Kd n k (le_of_lt hk)) ∧
        IsSaturated (Kd n k (le_of_lt hk)) ∧
        Vd n k (le_of_lt hk) ⊆ Kd n k (le_of_lt hk) ∧ Kd n k (le_of_lt hk) ⊆ U) ∧
      x ∈ Vd 0 0 (by omega) ∧ Vd 0 1 (by omega) = U ∧
      (∀ (n₁ k₁ : ℕ) (hk₁ : k₁ ≤ 2 ^ n₁) (n₂ k₂ : ℕ) (hk₂ : k₂ ≤ 2 ^ n₂),
        (k₁ : ℝ) / (2 : ℝ) ^ n₁ < (k₂ : ℝ) / (2 : ℝ) ^ n₂ → Kd n₁ k₁ hk₁ ⊆ Vd n₂ k₂ hk₂) := by
  classical
  have hinterp : ∀ (K W : Set X), IsCompact K → IsOpen W → K ⊆ W →
      ∃ V K' : Set X, IsOpen V ∧ IsCompact K' ∧ IsSaturated K' ∧ K ⊆ V ∧ V ⊆ K' ∧ K' ⊆ W := by
    intro K W hK hW hKW
    have hloc : ∀ z ∈ K, ∃ V C : Set X,
        IsOpen V ∧ IsCompact C ∧ IsSaturated C ∧ z ∈ V ∧ V ⊆ C ∧ C ⊆ W := by
      intro z hz
      obtain ⟨C, hCnhds, hCW, hCcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds z W (hW.mem_nhds (hKW hz))
      obtain ⟨V, hVC, hVopen, hzV⟩ := mem_nhds_iff.mp hCnhds
      refine ⟨V, saturation C, hVopen, IsCompact.saturation hCcomp, isSaturated_saturation C, hzV,
        hVC.trans (subset_saturation C), fun w hw ↦ ?_⟩
      obtain ⟨a, ha, haw⟩ := mem_saturation_iff.mp hw
      exact specLE_iff_forall_isOpen.mp haw W hW (hCW ha)
    choose fV fC hfV hfC hfCsat hzfV hfVC hfCW using hloc
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover
      (fun z : K ↦ fV z.val z.property) (fun z ↦ hfV z.val z.property)
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzfV z hz⟩)
    refine ⟨⋃ z ∈ s, fV z.val z.property, ⋃ z ∈ s, fC z.val z.property,
      isOpen_biUnion (fun z _ ↦ hfV z.val z.property),
      s.isCompact_biUnion (fun z _ ↦ hfC z.val z.property), ?_, hs, ?_, ?_⟩
    · refine isSaturated_iff_forall_specLE.mpr fun a ha b hab ↦ ?_
      obtain ⟨z, hz, haz⟩ := mem_iUnion₂.mp ha
      exact mem_biUnion hz (isSaturated_iff_forall_specLE.mp (hfCsat z.val z.property) a haz b hab)
    · intro a ha
      obtain ⟨z, hz, haz⟩ := mem_iUnion₂.mp ha
      exact mem_biUnion hz (hfVC z.val z.property haz)
    · intro a ha
      obtain ⟨z, hz, haz⟩ := mem_iUnion₂.mp ha
      exact hfCW z.val z.property haz
  obtain ⟨V₀, K₀, hV₀, hK₀, hK₀sat, hxV₀, hV₀K₀, hK₀U⟩ :=
    hinterp {x} U isCompact_singleton hU (singleton_subset_iff.mpr hxU)
  let Valid (n : ℕ) (f : Fin (2 ^ n + 1) → Set X × Set X) : Prop :=
    (∀ i : Fin (2 ^ n + 1), IsOpen (f i).1 ∧ (i.val < 2 ^ n →
      IsCompact (f i).2 ∧ IsSaturated (f i).2 ∧ (f i).1 ⊆ (f i).2 ∧ (f i).2 ⊆ U)) ∧
    (∀ (i : ℕ) (hi : i < 2 ^ n), (f ⟨i, by omega⟩).2 ⊆ (f ⟨i + 1, by omega⟩).1) ∧
    (f ⟨0, by have := Nat.two_pow_pos n; omega⟩).1 = V₀ ∧ (f ⟨2 ^ n, by omega⟩).1 = U
  let base : { f : Fin (2 ^ 0 + 1) → Set X × Set X // Valid 0 f } :=
    ⟨fun i ↦ if i.val = 0 then (V₀, K₀) else (U, univ), by
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, by simp, by simp⟩
      · by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]
          exact ⟨hV₀, fun _ ↦ ⟨hK₀, hK₀sat, hV₀K₀, hK₀U⟩⟩
        · simp only [h0, ↓reduceIte]
          exact ⟨hU, fun hlt ↦ absurd hlt (by have := i.isLt; omega)⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa using hK₀U⟩
  let Step : ∀ n, { f : Fin (2 ^ n + 1) → Set X × Set X // Valid n f } →
      { f : Fin (2 ^ (n + 1) + 1) → Set X × Set X // Valid (n + 1) f } := by
    intro n cur
    let mid : ∀ (k : ℕ) (hk : k < 2 ^ n),
        { p : Set X × Set X // IsOpen p.1 ∧ IsCompact p.2 ∧ IsSaturated p.2 ∧
          (cur.val ⟨k, by omega⟩).2 ⊆ p.1 ∧ p.1 ⊆ p.2 ∧ p.2 ⊆ (cur.val ⟨k + 1, by omega⟩).1 } :=
      fun k hk ↦
        let hK := ((cur.property.1 ⟨k, by omega⟩).2 hk).1
        let hVnext := (cur.property.1 ⟨k + 1, by omega⟩).1
        let hsub := cur.property.2.1 k hk
        let h := hinterp _ _ hK hVnext hsub
        ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩
    let next : Fin (2 ^ (n + 1) + 1) → Set X × Set X := fun i ↦
      if h : i.val % 2 = 0 then
        cur.val ⟨i.val / 2, by have hi := i.isLt; have hp := pow_succ 2 n; omega⟩
      else
        (mid (i.val / 2) (by have hi := i.isLt; have hp := pow_succ 2 n; omega)).val
    refine ⟨next, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [next]
      have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      split_ifs with h
      · refine ⟨(cur.property.1 _).1, fun hlt ↦ ?_⟩
        exact (cur.property.1 _).2 (by change i.val / 2 < 2 ^ n; omega)
      · have hmid := (mid (i.val / 2) (by have := i.isLt; omega)).property
        refine ⟨hmid.1, fun _ ↦ ⟨hmid.2.1, hmid.2.2.1, hmid.2.2.2.2.1, ?_⟩⟩
        have hk1 : i.val / 2 + 1 ≤ 2 ^ n := by have := i.isLt; omega
        by_cases heq : i.val / 2 + 1 = 2 ^ n
        · have hUeq : (cur.val ⟨i.val / 2 + 1, by omega⟩).1 = U := by
            have hfin : (⟨i.val / 2 + 1, by omega⟩ : Fin (2 ^ n + 1)) = ⟨2 ^ n, by omega⟩ :=
              Fin.ext heq
            rw [hfin]
            exact cur.property.2.2.2
          exact hmid.2.2.2.2.2.trans hUeq.subset
        · have hlt' : i.val / 2 + 1 < 2 ^ n := by omega
          have h1 := ((cur.property.1 ⟨i.val / 2 + 1, by omega⟩).2 hlt').2.2.1
          have h2 := ((cur.property.1 ⟨i.val / 2 + 1, by omega⟩).2 hlt').2.2.2
          exact hmid.2.2.2.2.2.trans (h1.trans h2)
    · intro i hi
      dsimp only [next]
      have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      by_cases he : i % 2 = 0
      · have he1 : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [he, he1, ↓reduceDIte]
        have hm : ∀ (a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n), a = b →
            (mid a ha).val = (mid b hb).val := by
          intro a b ha hb hab; subst hab; rfl
        rw [hm ((i + 1) / 2) (i / 2) (by omega) (by omega) hdiv]
        exact (mid (i / 2) (by omega)).property.2.2.2.1
      · have he1 : (i + 1) % 2 = 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [he, he1, ↓reduceDIte]
        have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (2 ^ n + 1)) =
            ⟨i / 2 + 1, by omega⟩ := Fin.ext hdiv
        rw [hfin]
        exact (mid (i / 2) (by omega)).property.2.2.2.2.2
    · dsimp only [next]
      simp only [Nat.zero_mod, ↓reduceDIte]
      exact cur.property.2.2.1
    · dsimp only [next]
      have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have h0 : (2 ^ (n + 1)) % 2 = 0 := by omega
      simp only [h0, ↓reduceDIte]
      have hfin : (⟨2 ^ (n + 1) / 2, by omega⟩ : Fin (2 ^ n + 1)) =
          ⟨2 ^ n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact cur.property.2.2.2
  let level : ∀ n, { f : Fin (2 ^ n + 1) → Set X × Set X // Valid n f } := Nat.rec base Step
  have hlevel_double : ∀ n k (hk : k ≤ 2 ^ n),
      (level (n + 1)).val ⟨2 * k, by have := pow_succ 2 n; omega⟩ =
        (level n).val ⟨k, by omega⟩ := by
    intro n k hk
    change (if h : (2 * k) % 2 = 0 then _ else _) = _
    have h0 : (2 * k) % 2 = 0 := by omega
    simp only [h0, ↓reduceDIte]
    exact congrArg (level n).val (Fin.ext (by dsimp; omega))
  have hlevel_shift : ∀ n m k (hk : k ≤ 2 ^ n),
      (level (n + m)).val ⟨k * 2 ^ m, by
        have : k * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right _ hk
        rw [← pow_add] at this; omega⟩ = (level n).val ⟨k, by omega⟩ := by
    intro n m
    induction m with
    | zero => intro k hk; simp
    | succ m ih =>
      intro k hk
      have h1 : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
      have hle : k * 2 ^ m ≤ 2 ^ (n + m) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ hk
      have hbd1 : k * 2 ^ (m + 1) < 2 ^ (n + (m + 1)) + 1 := by
        have : k * 2 ^ (m + 1) ≤ 2 ^ n * 2 ^ (m + 1) := Nat.mul_le_mul_right _ hk
        rw [← pow_add] at this; omega
      have heq : (⟨k * 2 ^ (m + 1), hbd1⟩ : Fin (2 ^ (n + (m + 1)) + 1)) =
          ⟨2 * (k * 2 ^ m), by rw [← Nat.add_assoc, pow_succ]; omega⟩ := Fin.ext h1
      rw [heq]
      exact (hlevel_double (n + m) (k * 2 ^ m) hle).trans (ih k hk)
  have hlevel_mono : ∀ n {i j : ℕ} (hi : i < j) (hj : j ≤ 2 ^ n),
      ((level n).val ⟨i, by omega⟩).2 ⊆ ((level n).val ⟨j, by omega⟩).1 := by
    intro n i j hi hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hij : i = j
      · subst hij
        exact (level n).property.2.1 i (by omega)
      · have hprev := ih (by omega) (by omega)
        have hjlt : j < 2 ^ n := by omega
        have hstep1 := ((level n).property.1 ⟨j, by omega⟩).2 hjlt
        have hstep2 := (level n).property.2.1 j hjlt
        exact hprev.trans (hstep1.2.2.1.trans hstep2)
  let Vd (n k : ℕ) (hk : k ≤ 2 ^ n) : Set X := ((level n).val ⟨k, by omega⟩).1
  let Kd (n k : ℕ) (hk : k ≤ 2 ^ n) : Set X := ((level n).val ⟨k, by omega⟩).2
  have hcomm : ∀ a b (h : a = b) (i : Fin (2 ^ a + 1)) (j : Fin (2 ^ b + 1)),
      i.val = j.val → (level a).val i = (level b).val j := by
    intro a b h; subst h; intro i j hij; exact congrArg (level a).val (Fin.ext hij)
  refine ⟨Vd, Kd, fun n k hk ↦ ((level n).property.1 ⟨k, by omega⟩).1,
    fun n k hk ↦ ((level n).property.1 ⟨k, by omega⟩).2 hk, ?_, ?_, ?_⟩
  · change x ∈ ((level 0).val ⟨0, by omega⟩).1
    rw [(level 0).property.2.2.1]
    exact hxV₀ (mem_singleton x)
  · change ((level 0).val ⟨2 ^ 0, by omega⟩).1 = U
    exact (level 0).property.2.2.2
  · intro n₁ k₁ hk₁ n₂ k₂ hk₂ hlt
    have hmul : k₁ * 2 ^ n₂ < k₂ * 2 ^ n₁ := by
      have h2₁ : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      have h2₂ : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
      exact_mod_cast (div_lt_div_iff₀ h2₁ h2₂).mp hlt
    dsimp only [Kd, Vd]
    rw [← hlevel_shift n₁ n₂ k₁ hk₁, ← hlevel_shift n₂ n₁ k₂ hk₂]
    have hle : k₂ * 2 ^ n₁ ≤ 2 ^ (n₁ + n₂) := by
      rw [pow_add, Nat.mul_comm (2 ^ n₁)]; exact Nat.mul_le_mul_right _ hk₂
    rw [hcomm (n₂ + n₁) (n₁ + n₂) (Nat.add_comm n₂ n₁) _ ⟨k₂ * 2 ^ n₁, by omega⟩ rfl]
    exact hlevel_mono (n₁ + n₂) hmul hle

/-- Every countable, well-filtered, locally compact space has a basis of compact open sets
(`PrespectralSpace`), without assuming compactness, coherence, or sobriety. -/
theorem prespectralSpace_of_countable_of_wellFiltered_of_locallyCompact
    {X : Type*} [TopologicalSpace X] [Countable X] [WellFilteredSpace X]
    [LocallyCompactSpace X] : PrespectralSpace X := by
  classical
  refine ⟨TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
  intro x U hxU hU
  obtain ⟨Vd, Kd, hVd_open, hKd_prop, hxV₀, hV₁_eq, hKd_sub_Vd⟩ :=
    exists_dyadic_open_compact_chain hU hxU
  let f : X → ℝ := fun y ↦
    sInf { q : ℝ | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), q = (k : ℝ) / (2 : ℝ) ^ n ∧ y ∈ Vd n k hk }
  have hr_exists : ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∉ range f := by
    by_contra hall
    push Not at hall
    have hcnt : (Set.Ioo (0 : ℝ) 1).Countable := (Set.countable_range f).mono hall
    exact not_countable_Ioo_zero_one hcnt.to_subtype
  obtain ⟨r, ⟨hr0, hr1⟩, hr_not⟩ := hr_exists
  let W : Set X := ⋃ (n : ℕ) (k : ℕ) (hk : k ≤ 2 ^ n) (_ : (k : ℝ) / (2 : ℝ) ^ n < r), Vd n k hk
  let 𝒦 : Set (Set X) :=
    { K | ∃ (n k : ℕ) (hk : k < 2 ^ n), r < (k : ℝ) / (2 : ℝ) ^ n ∧ K = Kd n k (le_of_lt hk) }
  have hexists_dyadic : ∀ b : ℝ, r < b → b ≤ 1 →
      ∃ (n k : ℕ) (hk : k < 2 ^ n), r < (k : ℝ) / (2 : ℝ) ^ n ∧ (k : ℝ) / (2 : ℝ) ^ n < b := by
    intro b hrb hb1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) / (2 : ℝ) ^ n < b - r := by
      have hpos : (0 : ℝ) < b - r := sub_pos.mpr hrb
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / (b - r))
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      exact (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hpos).mp (hn.trans h2n) |>.trans_eq (mul_comm _ _))
    let k : ℕ := Nat.floor (r * (2 : ℝ) ^ n) + 1
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hkcast : (k : ℝ) = (Nat.floor (r * (2 : ℝ) ^ n) : ℝ) + 1 := by simp [k]
    have hr_lt : r < (k : ℝ) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ h2n]
      linarith [Nat.lt_floor_add_one (r * (2 : ℝ) ^ n)]
    have hk_ltb : (k : ℝ) / (2 : ℝ) ^ n < b := by
      have hfl : (Nat.floor (r * (2 : ℝ) ^ n) : ℝ) ≤ r * (2 : ℝ) ^ n :=
        Nat.floor_le (by positivity)
      rw [div_lt_iff₀ h2n]
      have : (2 : ℝ) < (b - r) * (2 : ℝ) ^ n := (div_lt_iff₀ h2n).mp hn
      linarith
    have hk_lt : k < 2 ^ n := by
      exact_mod_cast (div_lt_one h2n).mp (hk_ltb.trans_le hb1)
    exact ⟨n, k, hk_lt, hr_lt, hk_ltb⟩
  have h𝒦_ne : 𝒦.Nonempty := by
    obtain ⟨n, k, hk_lt, hr_lt, _⟩ := hexists_dyadic 1 hr1 le_rfl
    exact ⟨Kd n k (le_of_lt hk_lt), n, k, hk_lt, hr_lt, rfl⟩
  have hWC : W = ⋂₀ 𝒦 := by
    ext y
    constructor
    · intro hyW
      simp only [W, mem_iUnion] at hyW
      obtain ⟨n₁, k₁, hk₁, hlt₁, hyV⟩ := hyW
      intro K hK
      obtain ⟨n₂, k₂, hk₂, hlt₂, rfl⟩ := hK
      have h1 : Vd n₁ k₁ hk₁ ⊆ Kd n₁ k₁ hk₁ := by
        have hk₁_lt : k₁ < 2 ^ n₁ := by
          have hlt1 : (k₁ : ℝ) / (2 : ℝ) ^ n₁ < 1 := hlt₁.trans hr1
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
          exact_mod_cast (div_lt_one h2n).mp hlt1
        exact (hKd_prop n₁ k₁ hk₁_lt).2.2.1
      have h2 := hKd_sub_Vd n₁ k₁ hk₁ n₂ k₂ (le_of_lt hk₂) (hlt₁.trans hlt₂)
      exact (hKd_prop n₂ k₂ hk₂).2.2.1 (h2 (h1 hyV))
    · intro hyC
      have hfy_le : f y ≤ r := by
        by_contra hgt
        push Not at hgt
        let b := min 1 (f y)
        have hrb : r < b := lt_min hr1 hgt
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (3 : ℝ) / (2 : ℝ) ^ n < b - r := by
          have hpos : (0 : ℝ) < b - r := sub_pos.mpr hrb
          obtain ⟨n, hn⟩ := exists_nat_gt (3 / (b - r))
          refine ⟨n, ?_⟩
          have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          exact (div_lt_iff₀ (by positivity)).mpr
            ((div_lt_iff₀ hpos).mp (hn.trans h2n) |>.trans_eq (mul_comm _ _))
        let k₂ : ℕ := Nat.floor (r * (2 : ℝ) ^ n) + 1
        let k₃ : ℕ := k₂ + 1
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hk₂cast : (k₂ : ℝ) = (Nat.floor (r * (2 : ℝ) ^ n) : ℝ) + 1 := by simp [k₂]
        have hr_lt_q₂ : r < (k₂ : ℝ) / (2 : ℝ) ^ n := by
          rw [lt_div_iff₀ h2n]
          linarith [Nat.lt_floor_add_one (r * (2 : ℝ) ^ n)]
        have hq₂_lt_q₃ : (k₂ : ℝ) / (2 : ℝ) ^ n < (k₃ : ℝ) / (2 : ℝ) ^ n := by
          apply div_lt_div_of_pos_right _ h2n; simp [k₃]
        have hq₃_lt_b : (k₃ : ℝ) / (2 : ℝ) ^ n < b := by
          have hfl : (Nat.floor (r * (2 : ℝ) ^ n) : ℝ) ≤ r * (2 : ℝ) ^ n :=
            Nat.floor_le (by positivity)
          have hkeq : (k₃ : ℝ) = (Nat.floor (r * (2 : ℝ) ^ n) : ℝ) + 2 := by simp [k₃, k₂]; ring
          have : (3 : ℝ) < (b - r) * (2 : ℝ) ^ n := (div_lt_iff₀ h2n).mp hn
          rw [div_lt_iff₀ h2n]
          linarith
        have hk₂_lt : k₂ < 2 ^ n := by
          have : (k₂ : ℝ) / (2 : ℝ) ^ n < 1 := (hq₂_lt_q₃.trans hq₃_lt_b).trans_le (min_le_left _ _)
          exact_mod_cast (div_lt_one h2n).mp this
        have hk₃_le : k₃ ≤ 2 ^ n := by omega
        have hyK₂ : y ∈ Kd n k₂ (le_of_lt hk₂_lt) := hyC _ ⟨n, k₂, hk₂_lt, hr_lt_q₂, rfl⟩
        have hyV₃ : y ∈ Vd n k₃ hk₃_le :=
          hKd_sub_Vd n k₂ (le_of_lt hk₂_lt) n k₃ hk₃_le hq₂_lt_q₃ hyK₂
        have hbdd : BddBelow { q : ℝ | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n),
            q = (k : ℝ) / (2 : ℝ) ^ n ∧ y ∈ Vd n k hk } :=
          ⟨0, by rintro _ ⟨n', k', _, rfl, _⟩; positivity⟩
        have hle_fy : f y ≤ (k₃ : ℝ) / (2 : ℝ) ^ n :=
          csInf_le hbdd ⟨n, k₃, hk₃_le, rfl, hyV₃⟩
        exact not_lt.mpr hle_fy (hq₃_lt_b.trans_le (min_le_right _ _))
      have hfy_lt : f y < r := lt_of_le_of_ne hfy_le (fun h ↦ hr_not ⟨y, h⟩)
      have hSy_ne : { q : ℝ | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n),
          q = (k : ℝ) / (2 : ℝ) ^ n ∧ y ∈ Vd n k hk }.Nonempty := by
        obtain ⟨K₀', n₀, k₀, hk₀, hr₀, rfl⟩ := h𝒦_ne
        have hyK₀' : y ∈ Kd n₀ k₀ (le_of_lt hk₀) := hyC _ ⟨n₀, k₀, hk₀, hr₀, rfl⟩
        have hyU : y ∈ U := (hKd_prop n₀ k₀ hk₀).2.2.2 hyK₀'
        exact ⟨1, 0, 1, by omega, by simp, hV₁_eq.symm ▸ hyU⟩
      obtain ⟨q, ⟨n, k, hk, rfl, hyV⟩, hq_lt⟩ := exists_lt_of_csInf_lt hSy_ne hfy_lt
      simp only [W, mem_iUnion]
      exact ⟨n, k, hk, hq_lt, hyV⟩
  have hW_open : IsOpen W :=
    isOpen_iUnion fun n ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun hk ↦ isOpen_iUnion fun _ ↦
      hVd_open n k hk
  have h𝒦_dir : DirectedOn (· ⊇ ·) 𝒦 := by
    rintro K₁ ⟨n₁, k₁, hk₁, hr₁, rfl⟩ K₂ ⟨n₂, k₂, hk₂, hr₂, rfl⟩
    let q₁ : ℝ := (k₁ : ℝ) / (2 : ℝ) ^ n₁
    let q₂ : ℝ := (k₂ : ℝ) / (2 : ℝ) ^ n₂
    have hq₁_le1 : q₁ ≤ 1 := by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      exact (div_le_one h2n).mpr (by exact_mod_cast le_of_lt hk₁)
    obtain ⟨n₃, k₃, hk₃, hr₃, hq₃⟩ :=
      hexists_dyadic (min q₁ q₂) (lt_min hr₁ hr₂) ((min_le_left _ _).trans hq₁_le1)
    refine ⟨Kd n₃ k₃ (le_of_lt hk₃), ⟨n₃, k₃, hk₃, hr₃, rfl⟩, ?_, ?_⟩
    · exact (hKd_sub_Vd n₃ k₃ (le_of_lt hk₃) n₁ k₁ (le_of_lt hk₁)
        (hq₃.trans_le (min_le_left _ _))).trans (hKd_prop n₁ k₁ hk₁).2.2.1
    · exact (hKd_sub_Vd n₃ k₃ (le_of_lt hk₃) n₂ k₂ (le_of_lt hk₂)
        (hq₃.trans_le (min_le_right _ _))).trans (hKd_prop n₂ k₂ hk₂).2.2.1
  have h𝒦_ks : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K := by
    rintro K ⟨n, k, hk, -, rfl⟩
    exact ⟨(hKd_prop n k hk).1, (hKd_prop n k hk).2.1⟩
  have hW_comp : IsCompact W := by
    rw [hWC, isCompact_iff_finite_subcover]
    intro ι V hVopen hcov
    obtain ⟨K, hKmem, hKsub⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
      𝒦 h𝒦_ne h𝒦_dir h𝒦_ks (⋃ i, V i) (isOpen_iUnion hVopen) hcov
    obtain ⟨t, ht⟩ := (h𝒦_ks K hKmem).1.elim_finite_subcover V hVopen hKsub
    exact ⟨t, (sInter_subset_of_mem hKmem).trans ht⟩
  have hxW : x ∈ W := by
    simp only [W, mem_iUnion]
    exact ⟨0, 0, by omega, by simpa using hr0, hxV₀⟩
  have hWU : W ⊆ U := by
    rw [hWC]
    obtain ⟨K₀', n₀, k₀, hk₀, hr₀, rfl⟩ := h𝒦_ne
    have hmem : Kd n₀ k₀ (le_of_lt hk₀) ∈ 𝒦 := ⟨n₀, k₀, hk₀, hr₀, rfl⟩
    exact (sInter_subset_of_mem hmem).trans (hKd_prop n₀ k₀ hk₀).2.2.2
  exact ⟨W, ⟨hW_open, hW_comp⟩, hxW, hWU⟩

/-- A countable sober locally compact space has a basis of compact open sets. -/
theorem prespectralSpace_of_countable_of_locallyCompact_of_sober {X : Type*}
    [TopologicalSpace X] [Countable X] [SoberSpace X] [LocallyCompactSpace X] :
    PrespectralSpace X := by
  have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
  exact prespectralSpace_of_countable_of_wellFiltered_of_locallyCompact

end TopologyByExample
