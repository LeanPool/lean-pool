/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.Connected
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffExistingHarvest
public import LeanPool.TopologyByExample.Theorems.OrderTopology
public import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional
public import LeanPool.TopologyByExample.Theorems.SuccessorCardinalStages

/-!
# Cardinality, metrizability, and embedding theorems for radial, Corson, and dyadic compacta

This file establishes classical ZFC structure theorems for Corson compacta, radial spaces, and
dyadic compacta:

* `corsonCompact_weightAtMostContinuum_cardAtMostContinuum`: every Corson compact space of weight
  at most `𝔠` has cardinality at most `𝔠`.
* `t2_radial_separable_cardAtMostContinuum`: every separable Hausdorff radial space has
  cardinality at most `𝔠`.
* `regular_t2_radial_ccc_card_le_density_pow_aleph0`: every regular Hausdorff radial space with
  the countable chain condition and a dense subset `D` satisfies `#X ≤ (max ℵ₀ #D) ^ ℵ₀`.
* `corsonCompact_linearlyOrderable_metrizable`: every linearly orderable Corson compact space is
  metrizable (via gap-filling linear interpolation with a bump coordinate per jump, reducing to
  the connected case `corsonCompact_connected_linearlyOrderable_separable`).
* `dyadic_not_weightAtMostContinuum_containsBetaNat` (Efimov / Gerlits–Hagler): every dyadic
  compactum whose weight exceeds `𝔠` contains a topological copy of `βℕ`.
* `corsonCompact_scattered_eberleinCompact` (Alster 1979): every scattered Corson compact space
  is Eberlein compact (via Alster's point-countable-to-point-finite clopen refinement theorem for
  scattered compacta, proved by transfinite induction on the family size using Cantor–Bendixson
  height and top-level closure).
* `compact_t2_countablyTight_ccc_weightAtMostContinuum` (Šapirovskii 1974 / Arhangel'skii 1978):
  every compact Hausdorff countably tight space with the countable chain condition has weight at
  most `𝔠` (and density at most `𝔠`).
* `compact_t2_frechetUrysohn_ccc_cardAtMostContinuum`: every compact Hausdorff Fréchet–Urysohn
  space with the countable chain condition has cardinality at most `𝔠`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function Order
open scoped Ordinal

namespace TopologyByExample.CompactHausdorff

universe u v w

/-! ### 1. Corson compact + weight at most `𝔠` implies cardinality at most `𝔠` -/

/-- Every Corson compact space of weight at most `𝔠` has cardinality at most `𝔠`. -/
theorem corsonCompact_weightAtMostContinuum_cardAtMostContinuum {X : Type u} [TopologicalSpace X]
    [hC : CorsonCompactSpace X] [hw : WeightAtMostContinuum X] :
    #X ≤ 𝔠 := by
  classical
  rcases hC.out with ⟨_, _, Γ, e, he, hsupp⟩
  obtain ⟨B, hB, hBcard⟩ := hw.out
  let Γ₀ : Set Γ := {γ : Γ | ∃ x : X, e x γ ≠ 0}
  have hpickB : ∀ γ : Γ₀, ∃ U ∈ B, U.Nonempty ∧ U ⊆ {x : X | e x γ.val ≠ 0} := by
    intro γ
    obtain ⟨x, hx⟩ := γ.property
    have hUo : IsOpen {x : X | e x γ.val ≠ 0} :=
      isOpen_ne_fun ((continuous_apply γ.val).comp he.continuous) continuous_const
    obtain ⟨U, hUB, hxU, hUsub⟩ := hB.exists_subset_of_mem_open hx hUo
    exact ⟨U, hUB, ⟨x, hxU⟩, hUsub⟩
  choose bOf hbOfB hbOfNe hbOfSub using hpickB
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    let pickX : {U : B // U.val.Nonempty} → X := fun U ↦ U.property.some
    have hpickX_mem : ∀ U : {U : B // U.val.Nonempty}, pickX U ∈ U.val.val :=
      fun U ↦ U.property.some_mem
    have hfiber : ∀ U : {U : B // U.val.Nonempty},
        {γ : Γ₀ | bOf γ = U.val.val}.Countable := fun U ↦ by
      have hsub : Subtype.val '' {γ : Γ₀ | bOf γ = U.val.val} ⊆ {γ : Γ | e (pickX U) γ ≠ 0} := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hxU : pickX U ∈ bOf γ := by
          rw [hγ]
          exact hpickX_mem U
        exact hbOfSub γ hxU
      exact MapsTo.countable_of_injOn (mapsTo_image Subtype.val _) Subtype.val_injective.injOn
        ((hsupp (pickX U)).mono hsub)
    have hΓ₀card : #Γ₀ ≤ 𝔠 := by
      let Bne := {U : B // U.val.Nonempty}
      have hBne_card : #Bne ≤ 𝔠 := (Cardinal.mk_subtype_le _).trans hBcard
      have hunion : (Set.univ : Set Γ₀) = ⋃ U : Bne, {γ : Γ₀ | bOf γ = U.val.val} := by
        ext γ
        simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
        exact ⟨⟨⟨bOf γ, hbOfB γ⟩, hbOfNe γ⟩, rfl⟩
      calc
        #Γ₀ = #(Set.univ : Set Γ₀) := (Cardinal.mk_univ (α := Γ₀)).symm
        _ = #(⋃ U : Bne, {γ : Γ₀ | bOf γ = U.val.val}) := by rw [hunion]
        _ ≤ Cardinal.sum (fun U : Bne ↦ #{γ : Γ₀ | bOf γ = U.val.val}) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : Bne ↦ (ℵ₀ : Cardinal.{u})) :=
          Cardinal.sum_le_sum _ _ fun U ↦ Cardinal.le_aleph0_iff_set_countable.2 (hfiber U)
        _ = #Bne * ℵ₀ := by simp
        _ ≤ 𝔠 * 𝔠 := mul_le_mul' hBne_card Cardinal.aleph0_lt_continuum.le
        _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    -- Each `x : X` is uniquely determined by a sequence enumerating its nonzero pairs `(γ, e x γ)`.
    have hcode' : ∀ x : X, ∃ f : ULift.{u} ℕ → Option (Γ₀ × ULift.{u} ℝ),
        (∀ γ : Γ₀, e x γ.val ≠ 0 →
          ∃ n : ULift.{u} ℕ, f n = some (γ, ULift.up (e x γ.val))) ∧
        (∀ n γ r, f n = some (γ, r) → r.down = e x γ.val) := by
      intro x
      let S : Set Γ₀ := {γ : Γ₀ | e x γ.val ≠ 0}
      have hSc : S.Countable := (hsupp x).preimage Subtype.val_injective
      by_cases hSne : S.Nonempty
      · have : Countable S := hSc.to_subtype
        have : Nonempty S := hSne.to_subtype
        obtain ⟨s, hs⟩ := exists_surjective_nat S
        refine ⟨fun n ↦ some ((s n.down).val, ULift.up (e x (s n.down).val.val)), fun γ hγ ↦ ?_,
          fun n γ r h ↦ ?_⟩
        · obtain ⟨k, hk⟩ := hs ⟨γ, hγ⟩
          have hval : (s k).val = γ := congrArg Subtype.val hk
          exact ⟨ULift.up k, by simp [hval]⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩
          subst h1
          exact (congrArg ULift.down h2).symm
      · refine ⟨fun _ ↦ none, fun γ hγ ↦ False.elim (hSne ⟨γ, hγ⟩), fun _ _ _ h ↦ ?_⟩
        cases h
    choose φ hφ_all hφ_eq using hcode'
    have hφ_inj : Injective φ := by
      intro x₁ x₂ hEq
      apply he.injective
      funext γ
      by_cases h1 : e x₁ γ ≠ 0
      · have hγ0 : γ ∈ Γ₀ := ⟨x₁, h1⟩
        obtain ⟨n, hn⟩ := hφ_all x₁ ⟨γ, hγ0⟩ h1
        rw [hEq] at hn
        exact hφ_eq x₂ n ⟨γ, hγ0⟩ (ULift.up (e x₁ γ)) hn
      · push Not at h1
        by_cases h2 : e x₂ γ ≠ 0
        · have hγ0 : γ ∈ Γ₀ := ⟨x₂, h2⟩
          obtain ⟨n, hn⟩ := hφ_all x₂ ⟨γ, hγ0⟩ h2
          rw [← hEq] at hn
          exact (hφ_eq x₁ n ⟨γ, hγ0⟩ (ULift.up (e x₂ γ)) hn).symm
        · push Not at h2
          exact h1.trans h2.symm
    have hR : #(ULift.{u} ℝ) = 𝔠 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    have hOpt : #(Option (Γ₀ × ULift.{u} ℝ)) ≤ 𝔠 := by
      rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hR]
      calc
        #Γ₀ * 𝔠 + 1 ≤ 𝔠 * 𝔠 + 𝔠 :=
          add_le_add (mul_le_mul' hΓ₀card le_rfl)
            (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
        _ = 𝔠 + 𝔠 := by rw [Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le]
        _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
    have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    calc
      #X ≤ #(ULift.{u} ℕ → Option (Γ₀ × ULift.{u} ℝ)) := Cardinal.mk_le_of_injective hφ_inj
      _ = #(Option (Γ₀ × ULift.{u} ℝ)) ^ #(ULift.{u} ℕ) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #(Option (Γ₀ × ULift.{u} ℝ)) ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hOpt
      _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
      _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
      _ = 𝔠 := Cardinal.two_power_aleph0
  · rw [not_nonempty_iff] at hne
    simp

/-! ### 2. Cardinality bounds for radial spaces -/

/-- If a nonempty well-ordered type `I` has a net `f : I → X` converging to `x` inside a countable
union `⋃ n : ℕ, A n`, and `x ∉ closure (A n)` for every `n : ℕ`, then `x` is the limit of an
ordinary sequence `ℕ → X` taking values in `range f`. -/
private theorem exists_seq_tendsto_of_wellOrdered_not_mem_closure {X : Type u} [TopologicalSpace X]
    {I : Type u} [Nonempty I] [LinearOrder I]
    {f : I → X} {x : X} (hf : Tendsto f atTop (𝓝 x))
    {A : ℕ → Set X} (hfA : ∀ i : I, ∃ n : ℕ, f i ∈ A n) (hxA : ∀ n : ℕ, x ∉ closure (A n)) :
    ∃ u : ℕ → I, Tendsto (f ∘ u) atTop (𝓝 x) := by
  classical
  -- If `I` had no countable cofinal subset, pigeonhole over `ℕ` would give a cofinal `n`.
  have hcf : ∃ u : ℕ → I, ∀ i : I, ∃ k : ℕ, i ≤ u k := by
    by_contra hno
    push Not at hno
    -- Every countable subset of `I` is bounded above.
    have hbd : ∀ g : ℕ → I, ∃ m : I, ∀ k : ℕ, g k < m := by
      intro g
      obtain ⟨m, hm⟩ := hno g
      exact ⟨m, hm⟩
    -- For each `n : ℕ`, `{i | f i ∈ A n}` cannot be cofinal, else `x ∈ closure (A n)`.
    have hnot_cof : ∀ n : ℕ, ∃ b : I, ∀ i : I, b ≤ i → f i ∉ A n := by
      intro n
      by_contra hcof
      push Not at hcof
      apply hxA n
      rw [mem_closure_iff]
      intro U hUo hxU
      obtain ⟨i₀, hi₀⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hf) U hUo hxU)
      obtain ⟨i, hi, hfi⟩ := hcof i₀
      exact ⟨f i, hi₀ i hi, hfi⟩
    choose b hb using hnot_cof
    obtain ⟨m, hm⟩ := hbd b
    obtain ⟨n, hn⟩ := hfA m
    exact hb n m (hm n).le hn
  obtain ⟨u, hu⟩ := hcf
  -- Monotonize `u` by taking cumulative maxima so `f ∘ v` converges to `x`.
  let v : ℕ → I := Nat.rec (u 0) fun k prev ↦ max prev (u (k + 1))
  have hv_ge_u : ∀ k : ℕ, u k ≤ v k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  refine ⟨v, ?_⟩
  rw [tendsto_nhds]
  intro U hUo hxU
  obtain ⟨i₀, hi₀⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hf) U hUo hxU)
  obtain ⟨k₀, hk₀⟩ := hu i₀
  refine mem_atTop_sets.2 ⟨k₀, fun k hk ↦ ?_⟩
  exact hi₀ (v k) (hk₀.trans ((hv_ge_u k₀).trans (hv_mono hk)))

/-- Every separable Hausdorff radial space has cardinality at most `𝔠`: every point outside a
countable dense set `D` is the limit of a sequence in `D`. -/
theorem t2_radial_separable_cardAtMostContinuum {X : Type u} [TopologicalSpace X]
    [T2Space X] [hR : RadialSpace X] [SeparableSpace X] :
    #X ≤ 𝔠 := by
  classical
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  by_cases hDne : D.Nonempty
  · have : Countable D := hDc.to_subtype
    have : Nonempty D := hDne.to_subtype
    obtain ⟨enum, henum⟩ := exists_surjective_nat D
    have hseq : ∀ x : X, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n).val) atTop (𝓝 x) := by
      intro x
      by_cases hxD : x ∈ D
      · exact ⟨fun _ ↦ ⟨x, hxD⟩, tendsto_const_nhds⟩
      · have hxcl : x ∈ closure D := by rw [hDd.closure_eq]; exact mem_univ x
        obtain ⟨S, hSne, hSlin, hSwf, hSD, htend⟩ := hR.out D x hxcl
        let := hSlin
        have hSmem : ∀ s : S, ∃ n : ℕ, s.val ∈ ({(enum n).val} : Set X) := fun s ↦ by
          obtain ⟨n, hn⟩ := henum ⟨s.val, hSD s.property⟩
          exact ⟨n, by simp [congrArg Subtype.val hn]⟩
        have hxnot : ∀ n : ℕ, x ∉ closure ({(enum n).val} : Set X) := fun n hx ↦ by
          rw [closure_singleton, mem_singleton_iff] at hx
          exact hxD (hx ▸ (enum n).property)
        obtain ⟨u, hu⟩ := exists_seq_tendsto_of_wellOrdered_not_mem_closure htend hSmem hxnot
        exact ⟨fun n ↦ ⟨(u n).val, hSD (u n).property⟩, hu⟩
    choose u hu using hseq
    let φ : X → (ULift.{u} ℕ → D) := fun x n ↦ u x n.down
    have hinj : Injective φ := by
      intro x₁ x₂ h
      have hfun : (fun n ↦ (u x₁ n).val) = (fun n ↦ (u x₂ n).val) :=
        funext fun n ↦ congrArg Subtype.val (congrFun h (ULift.up n))
      exact tendsto_nhds_unique (hu x₁) (hfun ▸ hu x₂)
    have hDcard : #D ≤ (ℵ₀ : Cardinal.{u}) := Cardinal.le_aleph0_iff_set_countable.2 hDc
    have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    calc
      #X ≤ #(ULift.{u} ℕ → D) := Cardinal.mk_le_of_injective hinj
      _ = #D ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #D ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ (ℵ₀ : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hDcard
      _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right Cardinal.aleph0_lt_continuum.le
      _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
      _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
      _ = 𝔠 := Cardinal.two_power_aleph0
  · have hDe : D = ∅ := not_nonempty_iff_eq_empty.1 hDne
    have hXe : IsEmpty X := ⟨fun x ↦ by
      have : x ∈ closure (∅ : Set X) := by rw [← hDe, hDd.closure_eq]; exact mem_univ x
      rw [closure_empty] at this
      exact this⟩
    simp

/-- In any regular Hausdorff radial space with the countable chain condition and a dense subset
`D`, every point is the limit of a sequence in `D`, so `#X ≤ (max ℵ₀ #D) ^ ℵ₀`. -/
theorem regular_t2_radial_ccc_card_le_density_pow_aleph0 {X : Type u} [TopologicalSpace X]
    [RegularSpace X] [T2Space X] [hR : RadialSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {D : Set X} (hDd : Dense D) :
    #X ≤ (max (ℵ₀ : Cardinal.{u}) #D) ^ (ℵ₀ : Cardinal.{u}) := by
  classical
  by_cases hDne : D.Nonempty
  · have hseq : ∀ x : X, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n).val) atTop (𝓝 x) := by
      intro x
      by_cases hxD : x ∈ D
      · exact ⟨fun _ ↦ ⟨x, hxD⟩, tendsto_const_nhds⟩
      · let Good : Set (Set X) := {U : Set X | IsOpen U ∧ U.Nonempty ∧ x ∉ closure U}
        obtain ⟨M, ⟨hMG, hMdisj⟩, hMmax⟩ :=
          zorn_subset {M : Set (Set X) | M ⊆ Good ∧ M.PairwiseDisjoint id} fun c hc hchain ↦ by
            refine ⟨⋃₀ c, ⟨sUnion_subset fun M hMc ↦ (hc hMc).1, ?_⟩,
              fun M hMc ↦ subset_sUnion_of_mem hMc⟩
            intro U₁ hU₁ U₂ hU₂ hne
            rcases mem_sUnion.1 hU₁ with ⟨M₁, hM₁c, hU₁M₁⟩
            rcases mem_sUnion.1 hU₂ with ⟨M₂, hM₂c, hU₂M₂⟩
            rcases hchain.total hM₁c hM₂c with h12 | h21
            · exact (hc hM₂c).2 (h12 hU₁M₁) hU₂M₂ hne
            · exact (hc hM₁c).2 hU₁M₁ (h21 hU₂M₂) hne
        have hMcnt : M.Countable := hccc M (fun U hUM ↦ ⟨(hMG hUM).1, (hMG hUM).2.1⟩) hMdisj
        let W : Set X := ⋃ U ∈ M, U
        have hWo : IsOpen W := isOpen_biUnion fun U hUM ↦ (hMG hUM).1
        -- `W` is dense in `X`, hence `W ∩ D` is dense in `X`.
        have hWd : Dense W := by
          rw [dense_iff_inter_open]
          intro O hOo hOne
          obtain ⟨y, hyO⟩ := hOne
          have hO_ne_x : (O \ {x}).Nonempty := by
            by_cases hyx : y = x
            · subst hyx
              obtain ⟨d, hdO, hdD⟩ := hDd.inter_open_nonempty O hOo ⟨y, hyO⟩
              exact ⟨d, hdO, fun h ↦ hxD (h ▸ hdD)⟩
            · exact ⟨y, hyO, hyx⟩
          obtain ⟨z, hzO, hzx⟩ := hO_ne_x
          have hOz : O \ {x} ∈ 𝓝 z := (hOo.sdiff isClosed_singleton).mem_nhds ⟨hzO, hzx⟩
          obtain ⟨K, hKnhds, hKc, hKsub⟩ := exists_mem_nhds_isClosed_subset hOz
          obtain ⟨V, hVK, hVo, hzV⟩ := mem_nhds_iff.1 hKnhds
          have hVgood : V ∈ Good := by
            refine ⟨hVo, ⟨z, hzV⟩, fun hxcl ↦ ?_⟩
            exact (hKsub (closure_minimal hVK hKc hxcl)).2 rfl
          by_contra hdisj
          rw [not_nonempty_iff_eq_empty] at hdisj
          have hdisjV : ∀ U ∈ M, Disjoint V U := fun U hUM ↦ by
            rw [disjoint_left]
            intro p hpV hpU
            have hpO : p ∈ O := (hKsub (hVK hpV)).1
            have hpW : p ∈ W := mem_iUnion₂.2 ⟨U, hUM, hpU⟩
            have hmem : p ∈ O ∩ W := ⟨hpO, hpW⟩
            rw [hdisj] at hmem
            exact hmem
          have hM' : insert V M ⊆ Good ∧ (insert V M).PairwiseDisjoint id := by
            refine ⟨insert_subset hVgood hMG, ?_⟩
            rw [pairwiseDisjoint_insert]
            exact ⟨hMdisj, fun U hUM _ ↦ hdisjV U hUM⟩
          have hVM : V ∈ M := (hMmax hM' (subset_insert V M)) (mem_insert V M)
          have hmem : z ∈ O ∩ W := ⟨hzO, mem_iUnion₂.2 ⟨V, hVM, hzV⟩⟩
          rw [hdisj] at hmem
          exact hmem
        have hWD_cl : x ∈ closure (W ∩ D) := by
          rw [mem_closure_iff]
          intro O hOo hxO
          obtain ⟨y, hyO, hyW⟩ := hWd.inter_open_nonempty O hOo ⟨x, hxO⟩
          obtain ⟨d, ⟨hdO, hdW⟩, hdD⟩ :=
            hDd.inter_open_nonempty (O ∩ W) (hOo.inter hWo) ⟨y, hyO, hyW⟩
          exact ⟨d, hdO, hdW, hdD⟩
        obtain ⟨S, hSne, hSlin, hSwf, hSWD, htend⟩ := hR.out (W ∩ D) x hWD_cl
        let := hSlin
        have hMne : M.Nonempty := by
          obtain ⟨s₀⟩ := hSne
          rcases mem_iUnion₂.1 (hSWD s₀.property).1 with ⟨U, hUM, _⟩
          exact ⟨U, hUM⟩
        have : Countable M := hMcnt.to_subtype
        have : Nonempty M := hMne.to_subtype
        obtain ⟨enum, henum⟩ := exists_surjective_nat M
        have hSmem : ∀ s : S, ∃ n : ℕ, s.val ∈ (enum n).val := fun s ↦ by
          rcases mem_iUnion₂.1 (hSWD s.property).1 with ⟨U, hUM, hsU⟩
          obtain ⟨n, hn⟩ := henum ⟨U, hUM⟩
          exact ⟨n, by rwa [congrArg Subtype.val hn]⟩
        have hxnot : ∀ n : ℕ, x ∉ closure (enum n).val := fun n ↦ (hMG (enum n).property).2.2
        obtain ⟨u, hu⟩ := exists_seq_tendsto_of_wellOrdered_not_mem_closure htend hSmem hxnot
        exact ⟨fun n ↦ ⟨(u n).val, (hSWD (u n).property).2⟩, hu⟩
    choose u hu using hseq
    let φ : X → (ULift.{u} ℕ → D) := fun x n ↦ u x n.down
    have hinj : Injective φ := by
      intro x₁ x₂ h
      have hfun : (fun n ↦ (u x₁ n).val) = (fun n ↦ (u x₂ n).val) :=
        funext fun n ↦ congrArg Subtype.val (congrFun h (ULift.up n))
      exact tendsto_nhds_unique (hu x₁) (hfun ▸ hu x₂)
    have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    calc
      #X ≤ #(ULift.{u} ℕ → D) := Cardinal.mk_le_of_injective hinj
      _ = #D ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #D ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ (max (ℵ₀ : Cardinal.{u}) #D) ^ (ℵ₀ : Cardinal.{u}) :=
        Cardinal.power_le_power_right (le_max_right _ _)
  · have hDe : D = ∅ := not_nonempty_iff_eq_empty.1 hDne
    have hXe : IsEmpty X := ⟨fun x ↦ by
      have : x ∈ closure (∅ : Set X) := by rw [← hDe, hDd.closure_eq]; exact mem_univ x
      rw [closure_empty] at this
      exact this⟩
    simp

/-! ### 3. Linearly orderable Corson compacta are metrizable -/

section GapFilledLOTS

/-- A jump (immediate successor pair) in a linear order `X`. -/
private abbrev Jump (X : Type u) [LinearOrder X] :=
  {p : X × X // p.1 < p.2 ∧ ∀ z : X, ¬ (p.1 < z ∧ z < p.2)}

private theorem jump_snd_eq_of_fst_eq {X : Type u} [LinearOrder X] {p q : Jump X}
    (h : p.val.1 = q.val.1) : p = q := by
  apply Subtype.ext
  apply Prod.ext h
  rcases lt_trichotomy p.val.2 q.val.2 with hlt | heq | hgt
  · exact False.elim (q.property.2 p.val.2 ⟨h ▸ p.property.1, hlt⟩)
  · exact heq
  · exact False.elim (p.property.2 q.val.2 ⟨h.symm ▸ q.property.1, hgt⟩)

private theorem jump_fst_eq_of_snd_eq {X : Type u} [LinearOrder X] {p q : Jump X}
    (h : p.val.2 = q.val.2) : p = q := by
  apply Subtype.ext
  apply Prod.ext _ h
  rcases lt_trichotomy p.val.1 q.val.1 with hlt | heq | hgt
  · exact False.elim (p.property.2 q.val.1 ⟨hlt, h ▸ q.property.1⟩)
  · exact heq
  · exact False.elim (q.property.2 p.val.1 ⟨hgt, h.symm ▸ p.property.1⟩)

private theorem jump_snd_le_of_fst_lt {X : Type u} [LinearOrder X] (p : Jump X) {x : X}
    (h : p.val.1 < x) : p.val.2 ≤ x := by
  by_contra hlt
  exact p.property.2 x ⟨h, lt_of_not_ge hlt⟩

private theorem jump_le_fst_of_lt_snd {X : Type u} [LinearOrder X] (p : Jump X) {x : X}
    (h : x < p.val.2) : x ≤ p.val.1 := by
  by_contra hlt
  exact p.property.2 x ⟨lt_of_not_ge hlt, h⟩

/-- The gap-filled linear order obtained from `X` by inserting an open real unit interval `(0, 1)`
into every jump `(a, b)` of `X`. -/
private inductive GapFilled (X : Type u) [LinearOrder X] : Type u
  | orig (x : X) : GapFilled X
  | mid (p : Jump X) (t : ULift.{u} {r : ℝ // 0 < r ∧ r < 1}) : GapFilled X

private def gapFilledLt {X : Type u} [LinearOrder X] : GapFilled X → GapFilled X → Prop
  | GapFilled.orig x, GapFilled.orig y => x < y
  | GapFilled.orig x, GapFilled.mid p _ => x ≤ p.val.1
  | GapFilled.mid p _, GapFilled.orig y => p.val.2 ≤ y
  | GapFilled.mid p t, GapFilled.mid q s =>
      p.val.1 < q.val.1 ∨ (p = q ∧ t.down.val < s.down.val)

private theorem gapFilledLt_irrefl {X : Type u} [LinearOrder X] (u : GapFilled X) :
    ¬ gapFilledLt u u := by
  cases u with
  | orig x => exact lt_irrefl x
  | mid p t =>
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl p.val.1 h
    · exact lt_irrefl t.down.val h

private theorem gapFilledLt_trans {X : Type u} [LinearOrder X] {u v w : GapFilled X}
    (huv : gapFilledLt u v) (hvw : gapFilledLt v w) : gapFilledLt u w := by
  cases u with
  | orig x =>
    cases v with
    | orig y =>
      cases w with
      | orig z => exact lt_trans huv hvw
      | mid q s => exact le_trans huv.le hvw
    | mid p t =>
      cases w with
      | orig z => exact lt_of_le_of_lt huv (lt_of_lt_of_le p.property.1 hvw)
      | mid q s =>
        rcases hvw with hpq | ⟨rfl, _⟩
        · exact le_trans huv hpq.le
        · exact huv
  | mid p t =>
    cases v with
    | orig y =>
      cases w with
      | orig z => exact le_trans huv hvw.le
      | mid q s => exact Or.inl (lt_of_lt_of_le p.property.1 (le_trans huv hvw))
    | mid q s =>
      cases w with
      | orig z =>
        rcases huv with hpq | ⟨rfl, _⟩
        · exact le_trans (jump_snd_le_of_fst_lt p hpq) (le_trans q.property.1.le hvw)
        · exact hvw
      | mid r k =>
        rcases huv with hpq | ⟨rfl, hts⟩
        · rcases hvw with hqr | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hpq hqr)
          · exact Or.inl hpq
        · rcases hvw with hqr | ⟨rfl, hsk⟩
          · exact Or.inl hqr
          · exact Or.inr ⟨rfl, lt_trans hts hsk⟩

private theorem gapFilledLt_trichotomy {X : Type u} [LinearOrder X] (u v : GapFilled X) :
    gapFilledLt u v ∨ u = v ∨ gapFilledLt v u := by
  cases u with
  | orig x =>
    cases v with
    | orig y =>
      rcases lt_trichotomy x y with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    | mid p t =>
      rcases le_or_gt x p.val.1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (jump_snd_le_of_fst_lt p h))
  | mid p t =>
    cases v with
    | orig y =>
      rcases le_or_gt y p.val.1 with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (jump_snd_le_of_fst_lt p h)
    | mid q s =>
      rcases lt_trichotomy p.val.1 q.val.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · have hpq : p = q := jump_snd_eq_of_fst_eq h
        subst hpq
        rcases lt_trichotomy t.down.val s.down.val with ht | ht | ht
        · exact Or.inl (Or.inr ⟨rfl, ht⟩)
        · exact Or.inr (Or.inl (congrArg (GapFilled.mid p) (ULift.ext (Subtype.ext ht))))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, ht⟩))
      · exact Or.inr (Or.inr (Or.inl h))

private instance instLinearOrderGapFilled {X : Type u} [LinearOrder X] :
    LinearOrder (GapFilled X) where
  le u v := gapFilledLt u v ∨ u = v
  lt := gapFilledLt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (gapFilledLt_trans h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge u v := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hvu | rfl)
      · exact gapFilledLt_irrefl u (gapFilledLt_trans h hvu)
      · exact gapFilledLt_irrefl _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  le_antisymm u v huv hvu := by
    rcases huv with huv | rfl
    · rcases hvu with hvu | hEq
      · exact (gapFilledLt_irrefl u (gapFilledLt_trans huv hvu)).elim
      · exact hEq.symm
    · rfl
  le_total u v := by
    rcases gapFilledLt_trichotomy u v with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private instance instTopologicalSpaceGapFilled {X : Type u} [LinearOrder X] :
    TopologicalSpace (GapFilled X) := Preorder.topology (GapFilled X)

private instance instOrderTopologyGapFilled {X : Type u} [LinearOrder X] :
    OrderTopology (GapFilled X) := ⟨rfl⟩

private instance instDenselyOrderedGapFilled {X : Type u} [LinearOrder X] :
    DenselyOrdered (GapFilled X) := ⟨by
  intro u v huv
  cases u with
  | orig x =>
    cases v with
    | orig y =>
      by_cases hmid : ∃ z : X, x < z ∧ z < y
      · rcases hmid with ⟨z, hxz, hzy⟩
        exact ⟨GapFilled.orig z, hxz, hzy⟩
      · push Not at hmid
        let p : Jump X := ⟨(x, y), huv, fun z ⟨h1, h2⟩ ↦ not_le_of_gt h2 (hmid z h1)⟩
        let t : ULift.{u} {r : ℝ // 0 < r ∧ r < 1} := ULift.up ⟨1 / 2, by norm_num, by norm_num⟩
        exact ⟨GapFilled.mid p t, le_rfl, le_rfl⟩
    | mid p t =>
      let s : ULift.{u} {r : ℝ // 0 < r ∧ r < 1} :=
        ULift.up ⟨t.down.val / 2, half_pos t.down.property.1, by linarith [t.down.property.2]⟩
      exact ⟨GapFilled.mid p s, huv, Or.inr ⟨rfl, half_lt_self t.down.property.1⟩⟩
  | mid p t =>
    cases v with
    | orig y =>
      let s : ULift.{u} {r : ℝ // 0 < r ∧ r < 1} :=
        ULift.up ⟨(t.down.val + 1) / 2, by linarith [t.down.property.1],
          by linarith [t.down.property.2]⟩
      exact ⟨GapFilled.mid p s, Or.inr ⟨rfl, by dsimp only [s]; linarith [t.down.property.2]⟩, huv⟩
    | mid q s =>
      rcases huv with hpq | ⟨rfl, hts⟩
      · exact ⟨GapFilled.orig p.val.2, le_rfl, jump_snd_le_of_fst_lt p hpq⟩
      · let m : ULift.{u} {r : ℝ // 0 < r ∧ r < 1} :=
          ULift.up ⟨(t.down.val + s.down.val) / 2,
            by linarith [t.down.property.1, s.down.property.1],
            by linarith [t.down.property.2, s.down.property.2]⟩
        exact ⟨GapFilled.mid p m, Or.inr ⟨rfl, by dsimp only [m]; linarith⟩,
          Or.inr ⟨rfl, by dsimp only [m]; linarith⟩⟩⟩

@[instance_reducible]
private def gapFilled_boundedOrder {X : Type u} [LinearOrder X] [BoundedOrder X] :
    BoundedOrder (GapFilled X) where
  bot := GapFilled.orig ⊥
  bot_le u := by
    cases u with
    | orig x =>
      rcases (bot_le (a := x)).lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    | mid p _ => exact Or.inl bot_le
  top := GapFilled.orig ⊤
  le_top u := by
    cases u with
    | orig x =>
      rcases (le_top (a := x)).lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    | mid p _ => exact Or.inl le_top

private theorem gapFilled_exists_isLUB {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [CompactSpace X] [BoundedOrder X] (S : Set (GapFilled X)) :
    ∃ u : GapFilled X, IsLUB S u := by
  classical
  let B : Set X := {x : X | ∀ v ∈ S, v ≤ GapFilled.orig x}
  have hBc : IsClosed B := by
    have hEq : B = ⋂ v ∈ S, {x : X | v ≤ GapFilled.orig x} := by ext x; simp [B]
    rw [hEq]
    refine isClosed_biInter fun v _ ↦ ?_
    cases v with
    | orig y =>
      have : {x : X | GapFilled.orig y ≤ GapFilled.orig x} = Ici y := by
        ext x; simp [LE.le, gapFilledLt, le_iff_lt_or_eq]
      rw [this]; exact isClosed_Ici
    | mid p t =>
      have : {x : X | GapFilled.mid p t ≤ GapFilled.orig x} = Ici p.val.2 := by
        ext x; simp [LE.le, gapFilledLt]
      rw [this]; exact isClosed_Ici
  have hBne : B.Nonempty := ⟨⊤, fun v _ ↦ by
    cases v with
    | orig y =>
      rcases (le_top (a := y)).lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    | mid p _ => exact Or.inl le_top⟩
  obtain ⟨b₀, hb₀B, hb₀_min⟩ := hBc.isCompact.exists_isLeast hBne
  by_cases hmem : GapFilled.orig b₀ ∈ S
  · exact ⟨GapFilled.orig b₀, hb₀B, fun w hw ↦ hw hmem⟩
  · by_cases hjump : ∃ p : Jump X, p.val.2 = b₀ ∧
        ∃ t : ULift.{u} {r : ℝ // 0 < r ∧ r < 1}, GapFilled.mid p t ∈ S
    · rcases hjump with ⟨p, hp2, t₀, ht₀S⟩
      let T : Set ℝ := {r : ℝ | ∃ h : 0 < r ∧ r < 1, GapFilled.mid p (ULift.up ⟨r, h⟩) ∈ S}
      have hTne : T.Nonempty := ⟨t₀.down.val, t₀.down.property, ht₀S⟩
      have hTbd : BddAbove T := ⟨1, fun r ⟨hr, _⟩ ↦ hr.2.le⟩
      let r₀ : ℝ := sSup T
      have hr₀_pos : 0 < r₀ :=
        lt_of_lt_of_le t₀.down.property.1 (le_csSup hTbd ⟨t₀.down.property, ht₀S⟩)
      have hr₀_le : r₀ ≤ 1 := csSup_le hTne fun r ⟨hr, _⟩ ↦ hr.2.le
      rcases hr₀_le.lt_or_eq with hr₀_lt | hr₀_eq
      · let u₀ : GapFilled X := GapFilled.mid p (ULift.up ⟨r₀, hr₀_pos, hr₀_lt⟩)
        refine ⟨u₀, fun v hvS ↦ ?_, fun w hw ↦ ?_⟩
        · have hvb : v ≤ GapFilled.orig b₀ := hb₀B v hvS
          cases v with
          | orig x =>
            have hxb : x < b₀ := by
              rcases hvb with h | h
              · exact h
              · exact False.elim (hmem (GapFilled.orig.inj h ▸ hvS))
            exact Or.inl (jump_le_fst_of_lt_snd p (hp2.symm ▸ hxb))
          | mid q s =>
            have hqb : q.val.2 ≤ b₀ := by
              rcases hvb with h | h
              · exact h
              · cases h
            rcases hqb.lt_or_eq with hlt | heq
            · exact Or.inl (Or.inl (lt_of_lt_of_le q.property.1
                (jump_le_fst_of_lt_snd p (hp2.symm ▸ hlt))))
            · have hqp : q = p := jump_fst_eq_of_snd_eq (heq.trans hp2.symm)
              subst hqp
              have hs_le : s.down.val ≤ r₀ := le_csSup hTbd ⟨s.down.property, hvS⟩
              rcases hs_le.lt_or_eq with hlt | heq'
              · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
              · exact Or.inr (congrArg (GapFilled.mid q) (ULift.ext (Subtype.ext heq')))
        · cases w with
          | orig y =>
            have hyB : y ∈ B := hw
            left
            change p.val.2 ≤ y
            rw [hp2]
            exact hb₀_min hyB
          | mid q s =>
            have hle_b : ∀ v ∈ S, v ≤ GapFilled.orig q.val.2 := fun v hvS ↦
              le_trans (hw hvS) (Or.inl le_rfl)
            have hb_le : b₀ ≤ q.val.2 := hb₀_min hle_b
            rcases hb_le.lt_or_eq with hlt | heq
            · exact Or.inl (Or.inl (lt_of_lt_of_le p.property.1
                (jump_le_fst_of_lt_snd q (hp2.symm ▸ hlt))))
            · have hpq : p = q := jump_fst_eq_of_snd_eq (hp2.trans heq)
              subst hpq
              have hr_le : r₀ ≤ s.down.val := by
                refine csSup_le hTne ?_
                rintro r ⟨hr, hrS⟩
                have hle := hw hrS
                rcases hle with (hlt | ⟨_, hlt⟩) | hEq
                · exact False.elim (lt_irrefl _ hlt)
                · exact hlt.le
                · cases hEq; exact le_rfl
              rcases hr_le.lt_or_eq with hlt | heq'
              · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
              · exact Or.inr (congrArg (GapFilled.mid p) (ULift.ext (Subtype.ext heq')))
      · refine ⟨GapFilled.orig b₀, hb₀B, fun w hw ↦ ?_⟩
        cases w with
        | orig y =>
          rcases (hb₀_min hw).lt_or_eq with hlt | rfl
          · exact Or.inl hlt
          · exact Or.inr rfl
        | mid q s =>
          have hb_le : b₀ ≤ q.val.2 := hb₀_min fun v hvS ↦ le_trans (hw hvS) (Or.inl le_rfl)
          rcases hb_le.lt_or_eq with hlt | heq
          · exact Or.inl (jump_le_fst_of_lt_snd q hlt)
          · have hpq : p = q := jump_fst_eq_of_snd_eq (hp2.trans heq)
            subst hpq
            have hle1 : r₀ ≤ s.down.val := by
              refine csSup_le hTne ?_
              rintro r ⟨hr, hrS⟩
              have hle := hw hrS
              rcases hle with (hlt | ⟨_, hlt⟩) | hEq
              · exact False.elim (lt_irrefl _ hlt)
              · exact hlt.le
              · cases hEq; exact le_rfl
            rw [hr₀_eq] at hle1
            exact False.elim (not_lt_of_ge hle1 s.down.property.2)
    · refine ⟨GapFilled.orig b₀, hb₀B, fun w hw ↦ ?_⟩
      cases w with
      | orig y =>
        rcases (hb₀_min hw).lt_or_eq with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr rfl
      | mid q s =>
        have hb_le : b₀ ≤ q.val.2 := hb₀_min fun v hvS ↦ le_trans (hw hvS) (Or.inl le_rfl)
        rcases hb_le.lt_or_eq with hlt | heq
        · exact Or.inl (jump_le_fst_of_lt_snd q hlt)
        · exfalso
          have hq1B : q.val.1 ∈ B := by
            intro v hvS
            have hle := hw hvS
            cases v with
            | orig x =>
              rcases hle with h | h
              · rcases h.lt_or_eq with hlt | rfl
                · exact Or.inl hlt
                · exact Or.inr rfl
              · cases h
            | mid p t =>
              rcases hle with (hlt | ⟨rfl, _⟩) | hEq
              · exact Or.inl (jump_snd_le_of_fst_lt p hlt)
              · exact False.elim (hjump ⟨p, heq.symm, t, hvS⟩)
              · cases hEq; exact False.elim (hjump ⟨q, heq.symm, s, hvS⟩)
          exact not_lt_of_ge (hb₀_min hq1B) (heq ▸ q.property.1)

@[instance_reducible]
private def gapFilled_completeLinearOrder {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [CompactSpace X] [BoundedOrder X] :
    CompleteLinearOrder (GapFilled X) := by
  classical
  have hgl : ∀ S : Set (GapFilled X), ∃ u : GapFilled X, IsGLB S u := by
    intro S
    obtain ⟨u, hu⟩ := gapFilled_exists_isLUB (lowerBounds S)
    refine ⟨u, ?_, fun w hw ↦ hu.1 hw⟩
    intro s hs
    exact hu.2 fun w hw ↦ hw hs
  choose supOf hsupOf using gapFilled_exists_isLUB (X := X)
  choose infOf hinfOf using hgl
  let hBO := gapFilled_boundedOrder (X := X)
  let hCL : CompleteLattice (GapFilled X) :=
    { (inferInstance : Lattice (GapFilled X)) with
      sSup := supOf
      sInf := infOf
      isLUB_sSup := hsupOf
      isGLB_sInf := hinfOf
      top := hBO.top
      le_top := hBO.le_top
      bot := hBO.bot
      bot_le := hBO.bot_le }
  exact { instLinearOrderGapFilled, hCL, LinearOrder.toBiheytingAlgebra (GapFilled X) with }

/-- The canonical embedding `orig : X → GapFilled X` is continuous. -/
private theorem continuous_gapFilled_orig {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] : Continuous (GapFilled.orig : X → GapFilled X) := by
  rw [OrderTopology.topology_eq_generate_intervals (α := GapFilled X), continuous_generateFrom_iff]
  rintro _ ⟨u, rfl | rfl⟩
  · cases u with
    | orig a =>
      have hEq : GapFilled.orig ⁻¹' Ioi (GapFilled.orig a) = Ioi a := by ext x; rfl
      rw [hEq]; exact isOpen_Ioi
    | mid p t =>
      have hEq : GapFilled.orig ⁻¹' Ioi (GapFilled.mid p t) = Ioi p.val.1 := by
        ext x
        simp only [mem_preimage, mem_Ioi, LT.lt, gapFilledLt]
        exact ⟨fun h ↦ lt_of_lt_of_le p.property.1 h, jump_snd_le_of_fst_lt p⟩
      rw [hEq]; exact isOpen_Ioi
  · cases u with
    | orig b =>
      have hEq : GapFilled.orig ⁻¹' Iio (GapFilled.orig b) = Iio b := by ext x; rfl
      rw [hEq]; exact isOpen_Iio
    | mid p t =>
      have hEq : GapFilled.orig ⁻¹' Iio (GapFilled.mid p t) = Iio p.val.2 := by
        ext x
        simp only [mem_preimage, mem_Iio, LT.lt, gapFilledLt]
        exact ⟨fun h ↦ lt_of_le_of_lt h p.property.1, jump_le_fst_of_lt_snd p⟩
      rw [hEq]; exact isOpen_Iio

/-- Continuity of the bump coordinate supported on a single jump `q`. -/
private theorem continuous_gapFilled_bump {X : Type u} [LinearOrder X] (q : Jump X) :
    Continuous (fun u : GapFilled X ↦ match u with
      | GapFilled.orig _ => (0 : ℝ)
      | GapFilled.mid p t => if p = q then min t.down.val (1 - t.down.val) else 0) := by
  classical
  let g : GapFilled X → ℝ := fun u ↦ match u with
    | GapFilled.orig _ => 0
    | GapFilled.mid p t => if p = q then min t.down.val (1 - t.down.val) else 0
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff']
  intro ε hε
  cases u with
  | orig x =>
    rcases lt_trichotomy x q.val.1 with hlt | rfl | hgt
    · refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.2 (show GapFilled.orig x <
          GapFilled.orig q.val.1 from hlt))) fun v hv ↦ ?_
      have hgv : g v = 0 := by
        cases v with
        | orig _ => rfl
        | mid p t =>
          have hne : p ≠ q := fun h ↦ not_lt_of_ge (h ▸ hv) p.property.1
          simp [g, hne]
      simpa [g, hgv] using hε
    · let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      let hi : GapFilled X := GapFilled.mid q (ULift.up ⟨δ, hδ_pos, hδ_lt1⟩)
      refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (mem_Iio.2 (show GapFilled.orig q.val.1 <
          hi from le_rfl))) fun v hv ↦ ?_
      cases v with
      | orig _ => simpa [g] using hε
      | mid p t =>
        rcases hv with hpq | ⟨rfl, htδ⟩
        · have hne : p ≠ q := fun h ↦ lt_irrefl _ (h ▸ hpq)
          simpa [g, hne] using hε
        · have hnn : 0 ≤ min t.down.val (1 - t.down.val) :=
            le_min t.down.property.1.le (by linarith [t.down.property.2])
          have hlt : min t.down.val (1 - t.down.val) < ε :=
            lt_of_le_of_lt (min_le_left _ _) (lt_trans htδ hδ_lt)
          simpa [g, Real.dist_eq, abs_of_nonneg hnn] using hlt
    · have hq2x : q.val.2 ≤ x := jump_snd_le_of_fst_lt q hgt
      rcases hq2x.lt_or_eq with hlt | rfl
      · refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (mem_Ioi.2 (show GapFilled.orig q.val.2 <
            GapFilled.orig x from hlt))) fun v hv ↦ ?_
        have hgv : g v = 0 := by
          cases v with
          | orig _ => rfl
          | mid p t =>
            have hne : p ≠ q := fun h ↦ not_lt_of_ge (h ▸ hv) p.property.1
            simp [g, hne]
        simpa [g, hgv] using hε
      · let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        let lo : GapFilled X := GapFilled.mid q (ULift.up ⟨1 - δ, by linarith, by linarith⟩)
        refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (mem_Ioi.2 (show lo <
            GapFilled.orig q.val.2 from le_rfl))) fun v hv ↦ ?_
        cases v with
        | orig _ => simpa [g] using hε
        | mid p t =>
          rcases hv with hqp | ⟨hEq, hδt⟩
          · have hne : p ≠ q := fun h ↦ lt_irrefl _ (h ▸ hqp)
            simpa [g, hne] using hε
          · subst hEq
            have hnn : 0 ≤ min t.down.val (1 - t.down.val) :=
              le_min t.down.property.1.le (by linarith [t.down.property.2])
            have hlt : min t.down.val (1 - t.down.val) < ε :=
              lt_of_le_of_lt (min_le_right _ _) (by linarith)
            simpa [g, Real.dist_eq, abs_of_nonneg hnn] using hlt
  | mid p t =>
    by_cases hpq : p = q
    · subst hpq
      let δ : ℝ := min (ε / 2) (min (t.down.val / 2) ((1 - t.down.val) / 2))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos t.down.property.1)
        (half_pos (sub_pos.2 t.down.property.2)))
      have hδ_t : δ < t.down.val := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self t.down.property.1)
      have hδ_1t : δ < 1 - t.down.val :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
          (half_lt_self (sub_pos.2 t.down.property.2))
      have hδ_e : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      let lo : GapFilled X := GapFilled.mid p (ULift.up ⟨t.down.val - δ, by linarith,
        by linarith [t.down.property.2]⟩)
      let hi : GapFilled X := GapFilled.mid p (ULift.up ⟨t.down.val + δ,
        by linarith [t.down.property.1], by linarith⟩)
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show GapFilled.mid p t ∈ Ioo lo hi from
          ⟨Or.inr ⟨rfl, by linarith⟩, Or.inr ⟨rfl, by linarith⟩⟩)) fun v ⟨hv1, hv2⟩ ↦ ?_
      cases v with
      | orig y =>
        exact False.elim (not_lt_of_ge (le_trans hv1 hv2) p.property.1)
      | mid r s =>
        have hrp : r = p := by
          rcases hv1 with h1 | ⟨hEq, _⟩
          · rcases hv2 with h2 | ⟨hEq, _⟩
            · exact False.elim (lt_asymm h1 h2)
            · exact hEq
          · exact hEq.symm
        subst hrp
        have hlo : t.down.val - δ < s.down.val := by
          rcases hv1 with h | ⟨_, h⟩
          · exact False.elim (lt_irrefl _ h)
          · exact h
        have hhi : s.down.val < t.down.val + δ := by
          rcases hv2 with h | ⟨_, h⟩
          · exact False.elim (lt_irrefl _ h)
          · exact h
        change dist (g (GapFilled.mid r s)) (g (GapFilled.mid r t)) < ε
        simp only [g, ↓reduceIte, Real.dist_eq]
        rw [abs_lt]
        constructor
        · rcases le_total s.down.val (1 - s.down.val) with hs | hs
          · rw [min_eq_left hs]
            have : min t.down.val (1 - t.down.val) ≤ t.down.val := min_le_left _ _
            linarith
          · rw [min_eq_right hs]
            have : min t.down.val (1 - t.down.val) ≤ 1 - t.down.val := min_le_right _ _
            linarith
        · rcases le_total t.down.val (1 - t.down.val) with ht | ht
          · rw [min_eq_left ht]
            have : min s.down.val (1 - s.down.val) ≤ s.down.val := min_le_left _ _
            linarith
          · rw [min_eq_right ht]
            have : min s.down.val (1 - s.down.val) ≤ 1 - s.down.val := min_le_right _ _
            linarith
    · refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show GapFilled.mid p t ∈
          Ioo (GapFilled.orig p.val.1) (GapFilled.orig p.val.2) from ⟨le_rfl, le_rfl⟩))
        fun v ⟨hv1, hv2⟩ ↦ ?_
      cases v with
      | orig y => exact False.elim (p.property.2 y ⟨hv1, hv2⟩)
      | mid r s =>
        have hrp : r = p := by
          have h1 : p.val.1 ≤ r.val.1 := hv1
          have h2 : r.val.2 ≤ p.val.2 := hv2
          have hle : r.val.1 ≤ p.val.1 :=
            jump_le_fst_of_lt_snd p (lt_of_lt_of_le r.property.1 h2)
          exact jump_snd_eq_of_fst_eq (le_antisymm hle h1)
        subst hrp
        simpa [g, hpq] using hε

private def gapFilledInterp {X : Type u} [LinearOrder X] (φ : X → ℝ) : GapFilled X → ℝ
  | GapFilled.orig x => φ x
  | GapFilled.mid p t => (1 - t.down.val) * φ p.val.1 + t.down.val * φ p.val.2

private theorem gapFilledInterp_conv {X : Type u} [LinearOrder X] (φ : X → ℝ)
    (p : Jump X) (t : ULift.{u} {r : ℝ // 0 < r ∧ r < 1}) {c ε : ℝ}
    (h1 : |φ p.val.1 - c| < ε) (h2 : |φ p.val.2 - c| < ε) :
    |gapFilledInterp φ (GapFilled.mid p t) - c| < ε := by
  have hEq : gapFilledInterp φ (GapFilled.mid p t) - c =
      (1 - t.down.val) * (φ p.val.1 - c) + t.down.val * (φ p.val.2 - c) := by
    dsimp only [gapFilledInterp]; ring
  rw [hEq]
  have h0 : 0 < t.down.val := t.down.property.1
  have h1' : 0 < 1 - t.down.val := sub_pos.2 t.down.property.2
  calc
    |(1 - t.down.val) * (φ p.val.1 - c) + t.down.val * (φ p.val.2 - c)|
        ≤ |(1 - t.down.val) * (φ p.val.1 - c)| + |t.down.val * (φ p.val.2 - c)| := abs_add_le _ _
    _ = (1 - t.down.val) * |φ p.val.1 - c| + t.down.val * |φ p.val.2 - c| := by
      rw [abs_mul, abs_mul, abs_of_pos h1', abs_of_pos h0]
    _ < (1 - t.down.val) * ε + t.down.val * ε := by nlinarith
    _ = ε := by ring

private theorem gapFilledInterp_left_nhd {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (φ : X → ℝ) {x : X} {ε : ℝ} (hε : 0 < ε)
    (hV : {y : X | |φ y - φ x| < ε} ∈ 𝓝 x) :
    ∃ U : Set (GapFilled X), IsOpen U ∧ GapFilled.orig x ∈ U ∧
      ∀ v ∈ U, v ≤ GapFilled.orig x → |gapFilledInterp φ v - φ x| < ε := by
  have hjmp : ∀ a : X, a < x → (∀ a' : X, a < a' → x ≤ a') →
      ∃ U : Set (GapFilled X), IsOpen U ∧ GapFilled.orig x ∈ U ∧
        ∀ v ∈ U, v ≤ GapFilled.orig x → |gapFilledInterp φ v - φ x| < ε := by
    intro a hax hmid
    let p : Jump X := ⟨(a, x), hax, fun z ⟨h1, h2⟩ ↦ not_le_of_gt h2 (hmid z h1)⟩
    let M : ℝ := |φ a - φ x| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (ε / M) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos hε hM_pos) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let lo : GapFilled X := GapFilled.mid p (ULift.up ⟨1 - δ, by linarith, by linarith⟩)
    refine ⟨Ioi lo, isOpen_Ioi, le_rfl, fun v hv hvx ↦ ?_⟩
    cases v with
    | orig y =>
      have hxy : x ≤ y := hv
      have hyx : y ≤ x := by
        rcases hvx with h | h
        · exact h.le
        · exact (GapFilled.orig.inj h).le
      have hEq : y = x := le_antisymm hyx hxy
      subst hEq; simpa [gapFilledInterp] using hε
    | mid q s =>
      have hqp : q = p := by
        have hq1 : a ≤ q.val.1 := by
          rcases hv with h | ⟨hEq, _⟩
          · exact h.le
          · exact hEq ▸ le_rfl
        have hq2 : q.val.2 ≤ x := by
          rcases hvx with h | h
          · exact h
          · cases h
        have hq1' : q.val.1 ≤ a :=
          jump_le_fst_of_lt_snd p (lt_of_lt_of_le q.property.1 hq2)
        exact jump_snd_eq_of_fst_eq (le_antisymm hq1' hq1)
      subst hqp
      have hsgt : 1 - δ < s.down.val := by
        rcases hv with h | ⟨_, h⟩
        · exact False.elim (lt_irrefl _ h)
        · exact h
      have hdiff : gapFilledInterp φ (GapFilled.mid p s) - φ x =
          (1 - s.down.val) * (φ a - φ x) := by
        dsimp only [gapFilledInterp, p]; ring
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.2 s.down.property.2)]
      have h1s : 1 - s.down.val < δ := by linarith
      have hleM : |φ a - φ x| < M := lt_add_one _
      have hmul : δ * M ≤ ε := (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans
        (by rw [div_mul_cancel₀ _ hM_pos.ne'])
      exact (mul_lt_mul'' h1s hleM (sub_pos.2 s.down.property.2).le (abs_nonneg _)).trans_le hmul
  rcases orderTopology_nhds_cases hV with
      hall | ⟨a, hax, haV⟩ | ⟨b, hxb, hbV⟩ | ⟨a, b, hax, hxb, habV⟩
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, fun v _ _ ↦ ?_⟩
    cases v with
    | orig y => exact hall y
    | mid p t => exact gapFilledInterp_conv φ p t (hall p.val.1) (hall p.val.2)
  · by_cases hmid : ∃ a' : X, a < a' ∧ a' < x
    · rcases hmid with ⟨a', haa', ha'x⟩
      refine ⟨Ioi (GapFilled.orig a'), isOpen_Ioi, ha'x, fun v hv _ ↦ ?_⟩
      cases v with
      | orig y => exact haV (lt_trans haa' hv)
      | mid p t =>
        have hp1 : a < p.val.1 := lt_of_lt_of_le haa' hv
        exact gapFilledInterp_conv φ p t (haV hp1) (haV (lt_trans hp1 p.property.1))
    · push Not at hmid
      exact hjmp a hax hmid
  · refine ⟨Iio (GapFilled.orig b), isOpen_Iio, hxb, fun v _ hvx ↦ ?_⟩
    cases v with
    | orig y =>
      have hyx : y ≤ x := by
        rcases hvx with h | h
        · exact h.le
        · exact (GapFilled.orig.inj h).le
      exact hbV (lt_of_le_of_lt hyx hxb)
    | mid p t =>
      have hp2 : p.val.2 ≤ x := by
        rcases hvx with h | h
        · exact h
        · cases h
      exact gapFilledInterp_conv φ p t (hbV (lt_trans p.property.1 (lt_of_le_of_lt hp2 hxb)))
        (hbV (lt_of_le_of_lt hp2 hxb))
  · by_cases hmid : ∃ a' : X, a < a' ∧ a' < x
    · rcases hmid with ⟨a', haa', ha'x⟩
      refine ⟨Ioi (GapFilled.orig a'), isOpen_Ioi, ha'x, fun v hv hvx ↦ ?_⟩
      cases v with
      | orig y =>
        have hyx : y ≤ x := by
          rcases hvx with h | h
          · exact h.le
          · exact (GapFilled.orig.inj h).le
        exact habV ⟨lt_trans haa' hv, lt_of_le_of_lt hyx hxb⟩
      | mid p t =>
        have hp1 : a < p.val.1 := lt_of_lt_of_le haa' hv
        have hp2 : p.val.2 ≤ x := by
          rcases hvx with h | h
          · exact h
          · cases h
        exact gapFilledInterp_conv φ p t
          (habV ⟨hp1, lt_trans p.property.1 (lt_of_le_of_lt hp2 hxb)⟩)
          (habV ⟨lt_trans hp1 p.property.1, lt_of_le_of_lt hp2 hxb⟩)
    · push Not at hmid
      exact hjmp a hax hmid

private theorem gapFilledInterp_right_nhd {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (φ : X → ℝ) {x : X} {ε : ℝ} (hε : 0 < ε)
    (hV : {y : X | |φ y - φ x| < ε} ∈ 𝓝 x) :
    ∃ U : Set (GapFilled X), IsOpen U ∧ GapFilled.orig x ∈ U ∧
      ∀ v ∈ U, GapFilled.orig x ≤ v → |gapFilledInterp φ v - φ x| < ε := by
  have hjmp : ∀ b : X, x < b → (∀ b' : X, x < b' → b ≤ b') →
      ∃ U : Set (GapFilled X), IsOpen U ∧ GapFilled.orig x ∈ U ∧
        ∀ v ∈ U, GapFilled.orig x ≤ v → |gapFilledInterp φ v - φ x| < ε := by
    intro b hxb hmid
    let p : Jump X := ⟨(x, b), hxb, fun z ⟨h1, h2⟩ ↦ not_le_of_gt h2 (hmid z h1)⟩
    let M : ℝ := |φ b - φ x| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (ε / M) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos hε hM_pos) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let hi : GapFilled X := GapFilled.mid p (ULift.up ⟨δ, hδ_pos, hδ_lt1⟩)
    refine ⟨Iio hi, isOpen_Iio, le_rfl, fun v hv hxv ↦ ?_⟩
    cases v with
    | orig y =>
      have hyx : y ≤ x := hv
      have hxy : x ≤ y := by
        rcases hxv with h | h
        · exact h.le
        · exact (GapFilled.orig.inj h).le
      have hEq : y = x := le_antisymm hyx hxy
      subst hEq; simpa [gapFilledInterp] using hε
    | mid q s =>
      have hqp : q = p := by
        have hq1 : x ≤ q.val.1 := by
          rcases hxv with h | h
          · exact h
          · cases h
        have hq1' : q.val.1 ≤ x := by
          rcases hv with h | ⟨hEq, _⟩
          · exact h.le
          · exact hEq ▸ le_rfl
        exact jump_snd_eq_of_fst_eq (le_antisymm hq1' hq1)
      subst hqp
      have hslt : s.down.val < δ := by
        rcases hv with h | ⟨_, h⟩
        · exact False.elim (lt_irrefl _ h)
        · exact h
      have hdiff : gapFilledInterp φ (GapFilled.mid p s) - φ x =
          s.down.val * (φ b - φ x) := by
        dsimp only [gapFilledInterp, p]; ring
      rw [hdiff, abs_mul, abs_of_pos s.down.property.1]
      have hleM : |φ b - φ x| < M := lt_add_one _
      have hmul : δ * M ≤ ε := (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans
        (by rw [div_mul_cancel₀ _ hM_pos.ne'])
      exact (mul_lt_mul'' hslt hleM s.down.property.1.le (abs_nonneg _)).trans_le hmul
  rcases orderTopology_nhds_cases hV with
      hall | ⟨a, hax, haV⟩ | ⟨b, hxb, hbV⟩ | ⟨a, b, hax, hxb, habV⟩
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, fun v _ _ ↦ ?_⟩
    cases v with
    | orig y => exact hall y
    | mid p t => exact gapFilledInterp_conv φ p t (hall p.val.1) (hall p.val.2)
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, fun v _ hxv ↦ ?_⟩
    cases v with
    | orig y =>
      have hxy : x ≤ y := by
        rcases hxv with h | h
        · exact h.le
        · exact (GapFilled.orig.inj h).le
      exact haV (lt_of_lt_of_le hax hxy)
    | mid p t =>
      have hp1 : x ≤ p.val.1 := by
        rcases hxv with h | h
        · exact h
        · cases h
      exact gapFilledInterp_conv φ p t (haV (lt_of_lt_of_le hax hp1))
        (haV (lt_trans (lt_of_lt_of_le hax hp1) p.property.1))
  · by_cases hmid : ∃ b' : X, x < b' ∧ b' < b
    · rcases hmid with ⟨b', hxb', hb'b⟩
      refine ⟨Iio (GapFilled.orig b'), isOpen_Iio, hxb', fun v hv _ ↦ ?_⟩
      cases v with
      | orig y => exact hbV (lt_trans hv hb'b)
      | mid p t =>
        have hp2 : p.val.2 < b := lt_of_le_of_lt hv hb'b
        exact gapFilledInterp_conv φ p t (hbV (lt_trans p.property.1 hp2)) (hbV hp2)
    · push Not at hmid
      exact hjmp b hxb hmid
  · by_cases hmid : ∃ b' : X, x < b' ∧ b' < b
    · rcases hmid with ⟨b', hxb', hb'b⟩
      refine ⟨Iio (GapFilled.orig b'), isOpen_Iio, hxb', fun v hv hxv ↦ ?_⟩
      cases v with
      | orig y =>
        have hxy : x ≤ y := by
          rcases hxv with h | h
          · exact h.le
          · exact (GapFilled.orig.inj h).le
        exact habV ⟨lt_of_lt_of_le hax hxy, lt_trans hv hb'b⟩
      | mid p t =>
        have hp1 : x ≤ p.val.1 := by
          rcases hxv with h | h
          · exact h
          · cases h
        have hp2 : p.val.2 < b := lt_of_le_of_lt hv hb'b
        exact gapFilledInterp_conv φ p t
          (habV ⟨lt_of_lt_of_le hax hp1, lt_trans p.property.1 hp2⟩)
          (habV ⟨lt_trans (lt_of_lt_of_le hax hp1) p.property.1, hp2⟩)
    · push Not at hmid
      exact hjmp b hxb hmid

/-- Linear interpolation of a continuous real-valued function on `X` across all jumps of
`GapFilled X` is continuous. -/
private theorem continuous_gapFilled_interp {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (φ : X → ℝ) (hφ : Continuous φ) :
    Continuous (gapFilledInterp φ) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff']
  intro ε hε
  cases u with
  | mid p t =>
    let M : ℝ := |φ p.val.2 - φ p.val.1| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (ε / M) (min (t.down.val / 2) ((1 - t.down.val) / 2))
    have hδ_pos : 0 < δ := lt_min (div_pos hε hM_pos) (lt_min (half_pos t.down.property.1)
      (half_pos (sub_pos.2 t.down.property.2)))
    have hδ_t : δ < t.down.val := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
      (half_lt_self t.down.property.1)
    have hδ_1t : δ < 1 - t.down.val :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self (sub_pos.2 t.down.property.2))
    have hδ_e : δ ≤ ε / M := min_le_left _ _
    let lo : GapFilled X := GapFilled.mid p (ULift.up ⟨t.down.val - δ, by linarith,
      by linarith [t.down.property.2]⟩)
    let hi : GapFilled X := GapFilled.mid p (ULift.up ⟨t.down.val + δ,
      by linarith [t.down.property.1], by linarith⟩)
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show GapFilled.mid p t ∈ Ioo lo hi from
        ⟨Or.inr ⟨rfl, by linarith⟩, Or.inr ⟨rfl, by linarith⟩⟩)) fun v ⟨hv1, hv2⟩ ↦ ?_
    cases v with
    | orig y => exact False.elim (not_lt_of_ge (le_trans hv1 hv2) p.property.1)
    | mid r s =>
      have hrp : r = p := by
        rcases hv1 with h1 | ⟨hEq, _⟩
        · rcases hv2 with h2 | ⟨hEq, _⟩
          · exact False.elim (lt_asymm h1 h2)
          · exact hEq
        · exact hEq.symm
      subst hrp
      have hlo : t.down.val - δ < s.down.val := by
        rcases hv1 with h | ⟨_, h⟩
        · exact False.elim (lt_irrefl _ h)
        · exact h
      have hhi : s.down.val < t.down.val + δ := by
        rcases hv2 with h | ⟨_, h⟩
        · exact False.elim (lt_irrefl _ h)
        · exact h
      have hst : |s.down.val - t.down.val| < δ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      change dist (gapFilledInterp φ (GapFilled.mid r s))
        (gapFilledInterp φ (GapFilled.mid r t)) < ε
      rw [Real.dist_eq]
      have hdiff : gapFilledInterp φ (GapFilled.mid r s) -
          gapFilledInterp φ (GapFilled.mid r t) =
          (s.down.val - t.down.val) * (φ r.val.2 - φ r.val.1) := by
        dsimp only [gapFilledInterp]; ring
      rw [hdiff, abs_mul]
      have hle1 : |φ r.val.2 - φ r.val.1| < M := lt_add_one _
      have hmul : δ * M ≤ ε := (mul_le_mul_of_nonneg_right hδ_e hM_pos.le).trans
        (by rw [div_mul_cancel₀ _ hM_pos.ne'])
      calc
        |s.down.val - t.down.val| * |φ r.val.2 - φ r.val.1|
            < δ * M := mul_lt_mul'' hst hle1 (abs_nonneg _) (abs_nonneg _)
        _ ≤ ε := hmul
  | orig x =>
    have hV : {y : X | |φ y - φ x| < ε} ∈ 𝓝 x :=
      Filter.eventually_iff.1 (by
        simpa only [Real.dist_eq] using Metric.continuousAt_iff'.1 (hφ.continuousAt (x := x)) ε hε)
    obtain ⟨U₁, hU₁o, hxU₁, hU₁⟩ := gapFilledInterp_left_nhd φ hε hV
    obtain ⟨U₂, hU₂o, hxU₂, hU₂⟩ := gapFilledInterp_right_nhd φ hε hV
    refine Filter.mem_of_superset ((hU₁o.inter hU₂o).mem_nhds ⟨hxU₁, hxU₂⟩) fun v ⟨hv1, hv2⟩ ↦ ?_
    change dist (gapFilledInterp φ v) (φ x) < ε
    rw [Real.dist_eq]
    rcases le_total v (GapFilled.orig x) with hle | hge
    · exact hU₁ v hv1 hle
    · exact hU₂ v hv2 hge

/-- Every linearly orderable Corson compact space is metrizable. -/
theorem corsonCompact_linearlyOrderable_metrizable {X : Type u} [TopologicalSpace X]
    [hC : CorsonCompactSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    MetrizableSpace X := by
  classical
  by_cases hne : Nonempty X
  · rcases hlo with ⟨o, ho⟩
    let : LinearOrder X := o
    let : OrderTopology X := ho
    rcases hC.out with ⟨hComp, hT2, Γ, e, he, hsupp⟩
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isLeast (Set.univ_nonempty (α := X))
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isGreatest (Set.univ_nonempty (α := X))
    let : BoundedOrder X :=
      { bot := b
        bot_le := fun x ↦ hb (mem_univ x)
        top := t
        le_top := fun x ↦ ht (mem_univ x) }
    let : CompleteLinearOrder (GapFilled X) := gapFilled_completeLinearOrder
    have : OrderTopology (GapFilled X) := ⟨rfl⟩
    have hCompGF : CompactSpace (GapFilled X) := compactSpace_of_completeLinearOrder
    have hConnGF : ConnectedSpace (GapFilled X) := by
      have hneGF : Nonempty (GapFilled X) := ⟨GapFilled.orig b⟩
      have huniv : (Set.univ : Set (GapFilled X)) = Icc ⊥ ⊤ := by ext u; simp
      have hpre : PreconnectedSpace (GapFilled X) :=
        ⟨by rw [huniv]; exact isPreconnected_Icc⟩
      exact ⟨hneGF⟩
    -- Embed `GapFilled X` into `Σ(ℝ^{Γ ⊕ Jump X})`.
    let eGF : GapFilled X → (Γ ⊕ Jump X → ℝ) := fun u i ↦
      match i with
      | Sum.inl γ =>
        match u with
        | GapFilled.orig x => e x γ
        | GapFilled.mid p s => (1 - s.down.val) * e p.val.1 γ + s.down.val * e p.val.2 γ
      | Sum.inr q =>
        match u with
        | GapFilled.orig _ => 0
        | GapFilled.mid p s => if p = q then min s.down.val (1 - s.down.val) else 0
    have heGF_cont : Continuous eGF := by
      refine continuous_pi fun i ↦ ?_
      cases i with
      | inl γ =>
        exact continuous_gapFilled_interp (fun x ↦ e x γ) ((continuous_apply γ).comp he.continuous)
      | inr q => exact continuous_gapFilled_bump q
    have heGF_inj : Injective eGF := by
      intro u₁ u₂ hEq
      cases u₁ with
      | orig x₁ =>
        cases u₂ with
        | orig x₂ =>
          congr 1
          apply he.injective
          funext γ
          exact congrFun hEq (Sum.inl γ)
        | mid p s =>
          have h0 := congrFun hEq (Sum.inr p)
          simp only [eGF, ↓reduceIte] at h0
          have hpos : 0 < min s.down.val (1 - s.down.val) :=
            lt_min s.down.property.1 (sub_pos.2 s.down.property.2)
          linarith
      | mid p₁ s₁ =>
        cases u₂ with
        | orig x₂ =>
          have h0 := congrFun hEq (Sum.inr p₁)
          simp only [eGF, ↓reduceIte] at h0
          have hpos : 0 < min s₁.down.val (1 - s₁.down.val) :=
            lt_min s₁.down.property.1 (sub_pos.2 s₁.down.property.2)
          linarith
        | mid p₂ s₂ =>
          have hpEq : p₁ = p₂ := by
            by_contra hne
            have h0 := congrFun hEq (Sum.inr p₁)
            simp only [eGF, ↓reduceIte, Ne.symm hne] at h0
            have hpos : 0 < min s₁.down.val (1 - s₁.down.val) :=
              lt_min s₁.down.property.1 (sub_pos.2 s₁.down.property.2)
            linarith
          subst hpEq
          have hne_end : e p₁.val.1 ≠ e p₁.val.2 :=
            fun h ↦ ne_of_lt p₁.property.1 (he.injective h)
          obtain ⟨γ, hγ⟩ := Function.ne_iff.1 hne_end
          have h0 := congrFun hEq (Sum.inl γ)
          dsimp only [eGF] at h0
          have hprod : (s₁.down.val - s₂.down.val) * (e p₁.val.2 γ - e p₁.val.1 γ) = 0 := by
            linarith
          have hsEq : s₁.down.val = s₂.down.val := by
            rcases mul_eq_zero.1 hprod with h | h
            · linarith
            · exact False.elim (hγ (by linarith))
          exact congrArg (GapFilled.mid p₁) (ULift.ext (Subtype.ext hsEq))
    have heGF_supp : ∀ u : GapFilled X, {i : Γ ⊕ Jump X | eGF u i ≠ 0}.Countable := by
      intro u
      cases u with
      | orig x =>
        have hsub : {i : Γ ⊕ Jump X | eGF (GapFilled.orig x) i ≠ 0} ⊆
            Sum.inl '' {γ : Γ | e x γ ≠ 0} := by
          intro i hi
          cases i with
          | inl γ => exact ⟨γ, hi, rfl⟩
          | inr q => exact False.elim (hi rfl)
        exact ((hsupp x).image Sum.inl).mono hsub
      | mid p s =>
        have hsub : {i : Γ ⊕ Jump X | eGF (GapFilled.mid p s) i ≠ 0} ⊆
            (Sum.inl '' ({γ : Γ | e p.val.1 γ ≠ 0} ∪ {γ : Γ | e p.val.2 γ ≠ 0})) ∪
              {Sum.inr p} := by
          intro i hi
          cases i with
          | inl γ =>
            left
            refine ⟨γ, ?_, rfl⟩
            by_contra hnot
            rcases not_or.1 hnot with ⟨h1, h2⟩
            rw [mem_ofPred_eq, not_not] at h1 h2
            exact hi (by simp [eGF, h1, h2])
          | inr q =>
            right
            by_contra hne
            have hpq : p ≠ q := fun h ↦ hne (mem_singleton_iff.2 (congrArg Sum.inr h.symm))
            exact hi (by simp [eGF, hpq])
        exact ((((hsupp p.val.1).union (hsupp p.val.2)).image Sum.inl).union
          (countable_singleton _)).mono hsub
    have hCorsonGF : CorsonCompactSpace (GapFilled X) :=
      ⟨hCompGF, inferInstance, Γ ⊕ Jump X, eGF, (heGF_cont.isClosedEmbedding heGF_inj).isEmbedding,
        heGF_supp⟩
    have hSepGF : SeparableSpace (GapFilled X) :=
      corsonCompact_connected_linearlyOrderable_separable
    have hMetGF : MetrizableSpace (GapFilled X) := corsonCompact_separable_metrizable
    have horig_emb : IsEmbedding (GapFilled.orig : X → GapFilled X) :=
      (continuous_gapFilled_orig.isClosedEmbedding fun _ _ h ↦ GapFilled.orig.inj h).isEmbedding
    exact horig_emb.metrizableSpace
  · rw [not_nonempty_iff] at hne
    have : Finite X := inferInstance
    have : DiscreteTopology X := inferInstance
    have : SecondCountableTopology X := inferInstance
    exact metrizableSpace_of_t3_secondCountable X

end GapFilledLOTS

/-! ### 4. Dyadic spaces of weight exceeding `𝔠` contain `βℕ` -/

section DyadicBetaNat

open TopologyByExample.CardinalFunctions.SuccessorStages

/-- The Δ-system lemma for finite sets indexed by a set of cardinality strictly exceeding `𝔠`. -/
private theorem delta_system_gt_continuum {α : Type u} {ι : Type u} [DecidableEq ι]
    (S : Set α) (hS : ¬ #S ≤ 𝔠) (F : α → Finset ι) :
    ∃ (A : Set α) (R : Finset ι),
      A ⊆ S ∧ ¬ #A ≤ 𝔠 ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → F a ∩ F b = R := by
  classical
  have hfixed : ∀ (k : ℕ) (T : Set α), ¬ #T ≤ 𝔠 → (G : α → Finset ι) →
      (∀ a ∈ T, (G a).card = k) →
      ∃ (A : Set α) (R : Finset ι),
        A ⊆ T ∧ ¬ #A ≤ 𝔠 ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G a ∩ G b = R := by
    intro k
    induction k with
    | zero =>
      intro T hT G hG
      refine ⟨T, ∅, Subset.rfl, hT, fun a ha b hb _ ↦ ?_⟩
      rw [Finset.card_eq_zero.1 (hG a ha), Finset.card_eq_zero.1 (hG b hb), Finset.empty_inter]
    | succ k ih =>
      intro T hT G hG
      by_cases hheavy : ∃ x : ι, ¬ #{a ∈ T | x ∈ G a} ≤ 𝔠
      · rcases hheavy with ⟨x, hx⟩
        let T' : Set α := {a ∈ T | x ∈ G a}
        let G' : α → Finset ι := fun a ↦ (G a).erase x
        have hG' : ∀ a ∈ T', (G' a).card = k := fun a ha ↦ by
          dsimp only [G']
          rw [Finset.card_erase_of_mem ha.2, hG a ha.1]
          rfl
        obtain ⟨A, R', hAT', hAgt, hAinter⟩ := ih T' hx G' hG'
        refine ⟨A, insert x R', hAT'.trans fun _ h ↦ h.1, hAgt, fun a ha b hb hab ↦ ?_⟩
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨(hAT' ha).2, (hAT' hb).2⟩⟩
        · have hmem : y ∈ G' a ∩ G' b ↔ y ∈ R' := by rw [hAinter a ha b hb hab]
          simp only [G', Finset.mem_inter, Finset.mem_erase, hyx, ne_eq, not_false_eq_true,
            true_and] at hmem
          exact ⟨fun h ↦ Or.inr (hmem.1 h), fun h ↦ hmem.2 (h.resolve_left hyx)⟩
      · push Not at hheavy
        let P : Set (Set α) :=
          {A : Set α | A ⊆ T ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (G a) (G b)}
        obtain ⟨A, ⟨hAT, hAdisj⟩, hAmax⟩ := zorn_subset P fun c hc hchain ↦ by
          refine ⟨⋃₀ c, ⟨sUnion_subset fun A hAc ↦ (hc hAc).1, fun a ha b hb hab ↦ ?_⟩,
            fun A hAc ↦ subset_sUnion_of_mem hAc⟩
          rcases mem_sUnion.1 ha with ⟨A₁, hA₁c, haA₁⟩
          rcases mem_sUnion.1 hb with ⟨A₂, hA₂c, hbA₂⟩
          rcases hchain.total hA₁c hA₂c with h12 | h21
          · exact (hc hA₂c).2 a (h12 haA₁) b hbA₂ hab
          · exact (hc hA₁c).2 a haA₁ b (h21 hbA₂) hab
        have hAgt : ¬ #A ≤ 𝔠 := by
          intro hAle
          let U : Set ι := ⋃ a : A, (G a.val : Set ι)
          have hUle : #U ≤ 𝔠 := by
            calc
              #U ≤ Cardinal.sum (fun a : A ↦ #(G a.val : Set ι)) := Cardinal.mk_iUnion_le_sum_mk
              _ ≤ Cardinal.sum (fun _ : A ↦ (ℵ₀ : Cardinal.{u})) :=
                Cardinal.sum_le_sum _ _ fun a ↦ (G a.val).finite_toSet.countable.le_aleph0
              _ = #A * ℵ₀ := by simp
              _ ≤ 𝔠 * 𝔠 := mul_le_mul' hAle Cardinal.aleph0_lt_continuum.le
              _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
          let Bad : Set α := ⋃ x : U, {b ∈ T | x.val ∈ G b}
          have hBadle : #Bad ≤ 𝔠 := by
            calc
              #Bad ≤ Cardinal.sum (fun x : U ↦ #{b ∈ T | x.val ∈ G b}) :=
                Cardinal.mk_iUnion_le_sum_mk
              _ ≤ Cardinal.sum (fun _ : U ↦ (𝔠 : Cardinal.{u})) :=
                Cardinal.sum_le_sum _ _ fun x ↦ hheavy x.val
              _ = #U * 𝔠 := by simp
              _ ≤ 𝔠 * 𝔠 := mul_le_mul' hUle le_rfl
              _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
          have hnotSub : ¬ T ⊆ Bad := fun hsub ↦
            hT ((Cardinal.mk_le_mk_of_subset hsub).trans hBadle)
          rw [not_subset] at hnotSub
          obtain ⟨b, hbT, hbNotBad⟩ := hnotSub
          have hdisj_b : ∀ a ∈ A, Disjoint (G b) (G a) := fun a haA ↦ by
            rw [Finset.disjoint_left]
            intro x hxb hxa
            exact hbNotBad (mem_iUnion.2 ⟨⟨x, mem_iUnion.2 ⟨⟨a, haA⟩, hxa⟩⟩, hbT, hxb⟩)
          have hA' : insert b A ∈ P := by
            refine ⟨insert_subset hbT hAT, fun a₁ ha₁ a₂ ha₂ hne ↦ ?_⟩
            rcases ha₁ with rfl | ha₁A
            · rcases ha₂ with rfl | ha₂A
              · exact False.elim (hne rfl)
              · exact hdisj_b a₂ ha₂A
            · rcases ha₂ with rfl | ha₂A
              · exact (hdisj_b a₁ ha₁A).symm
              · exact hAdisj a₁ ha₁A a₂ ha₂A hne
          have hbA : b ∈ A := (hAmax hA' (subset_insert b A)) (mem_insert b A)
          have hne_Gb : (G b).Nonempty := Finset.card_pos.1 (by rw [hG b hbT]; omega)
          rcases hne_Gb with ⟨x, hxb⟩
          exact hbNotBad (mem_iUnion.2 ⟨⟨x, mem_iUnion.2 ⟨⟨b, hbA⟩, hxb⟩⟩, hbT, hxb⟩)
        refine ⟨A, ∅, hAT, hAgt, fun a ha b hb hab ↦ ?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.1 (hAdisj a ha b hb hab)
  have hdecom : S ⊆ ⋃ k : ULift.{u} ℕ, {a ∈ S | (F a).card = k.down} :=
    fun a ha ↦ mem_iUnion.2 ⟨ULift.up (F a).card, ha, rfl⟩
  have hex_k : ∃ k : ℕ, ¬ #{a ∈ S | (F a).card = k} ≤ 𝔠 := by
    by_contra h
    push Not at h
    have hle : #S ≤ 𝔠 := by
      have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
        rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      calc
        #S ≤ #(⋃ k : ULift.{u} ℕ, {a ∈ S | (F a).card = k.down}) :=
          Cardinal.mk_le_mk_of_subset hdecom
        _ ≤ Cardinal.sum (fun k : ULift.{u} ℕ ↦ #{a ∈ S | (F a).card = k.down}) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ (𝔠 : Cardinal.{u})) :=
          Cardinal.sum_le_sum _ _ fun k ↦ h k.down
        _ = #(ULift.{u} ℕ) * 𝔠 := by simp
        _ = ℵ₀ * 𝔠 := by rw [hnat]
        _ ≤ 𝔠 * 𝔠 := mul_le_mul' Cardinal.aleph0_lt_continuum.le le_rfl
        _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    exact hS hle
  rcases hex_k with ⟨k, hk⟩
  obtain ⟨A, R, hAS, hAgt, hAinter⟩ := hfixed k {a ∈ S | (F a).card = k} hk F (fun _ h ↦ h.2)
  exact ⟨A, R, hAS.trans fun _ h ↦ h.1, hAgt, hAinter⟩

/-- The finsets of a type of cardinality at most `𝔠` have cardinality at most `𝔠`. -/
private theorem mk_finset_le_continuum' {α : Type u} (hα : #α ≤ 𝔠) : #(Finset α) ≤ 𝔠 := by
  by_cases hinf : Infinite α
  · rw [Cardinal.mk_finset_of_infinite]
    exact hα
  · have : Finite α := not_infinite_iff_finite.1 hinf
    have : Countable (Finset α) := inferInstance
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le

/-- A continuous Hausdorff image of a compact space of weight at most `𝔠` has weight at most `𝔠`. -/
private theorem weightAtMostContinuum_of_continuous_surjective_compact_t2
    {Z : Type u} {Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactSpace Z] [hwZ : WeightAtMostContinuum Z] [T2Space Y]
    {g : Z → Y} (hg : Continuous g) (hsurj : Surjective g) :
    WeightAtMostContinuum Y := ⟨by
  classical
  obtain ⟨B, hB, hBcard⟩ := hwZ.out
  let finU : Finset B → Set Z := fun s ↦ ⋃ U ∈ s, U.val
  let B' : Set (Set Z) := range finU
  have hB'card : #B' ≤ 𝔠 := Cardinal.mk_range_le.trans (mk_finset_le_continuum' hBcard)
  let φ : Set Z → Set Y := fun W ↦ (g '' Wᶜ)ᶜ
  refine ⟨φ '' B', ?_, Cardinal.mk_image_le.trans hB'card⟩
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    have hWo : IsOpen (finU s) := isOpen_biUnion fun U _ ↦ hB.isOpen U.property
    exact (hWo.isClosed_compl.isCompact.image hg).isClosed.isOpen_compl
  · intro y O hyO hOo
    have hK : IsCompact (g ⁻¹' {y}) := (isClosed_singleton.preimage hg).isCompact
    have hU : ∀ z : ↥(g ⁻¹' {y}), ∃ U ∈ B, z.val ∈ U ∧ U ⊆ g ⁻¹' O := fun z ↦ by
      have hzO : z.val ∈ g ⁻¹' O := by
        have hgz : g z.val = y := z.property
        change g z.val ∈ O
        rw [hgz]
        exact hyO
      exact hB.exists_subset_of_mem_open hzO (hOo.preimage hg)
    choose U hUB hzU hUO using hU
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun z ↦ hB.isOpen (hUB z))
      (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
    let s : Finset B := t.image fun z ↦ ⟨U z, hUB z⟩
    have hKW : g ⁻¹' {y} ⊆ finU s := by
      intro z hz
      have hmem := ht hz
      simp only [mem_iUnion] at hmem
      rcases hmem with ⟨z₀, hz₀t, hzz₀⟩
      exact mem_iUnion₂.2 ⟨⟨U z₀, hUB z₀⟩, Finset.mem_image.2 ⟨z₀, hz₀t, rfl⟩, hzz₀⟩
    have hWO : finU s ⊆ g ⁻¹' O := by
      intro z hz
      rcases mem_iUnion₂.1 hz with ⟨V, hVs, hzV⟩
      rcases Finset.mem_image.1 hVs with ⟨z₀, _, hEq⟩
      have hVz₀ : V.val = U z₀ := congrArg Subtype.val hEq.symm
      rw [hVz₀] at hzV
      exact hUO z₀ hzV
    refine ⟨φ (finU s), ⟨finU s, ⟨s, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨z, hzW, hgz⟩
      exact hzW (hKW hgz)
    · intro y' hy'
      obtain ⟨z, rfl⟩ := hsurj y'
      have hzW : z ∈ finU s := by
        by_contra hznot
        exact hy' ⟨z, hznot, rfl⟩
      exact hWO hzW⟩

/-- A Cantor cube `J → Bool` with `#J ≤ 𝔠` has weight at most `𝔠`. -/
private theorem weightAtMostContinuum_cantorCube_of_card_le_continuum {J : Type u}
    (hJ : #J ≤ 𝔠) : WeightAtMostContinuum (J → Bool) := ⟨by
  classical
  let cyl : Finset (J × ULift.{u} Bool) → Set (J → Bool) :=
    fun F ↦ {x | ∀ p ∈ F, x p.1 = p.2.down}
  have hBool : #(ULift.{u} Bool) ≤ 𝔠 := by
    have : Countable (ULift.{u} Bool) := inferInstance
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  have hprod : #(J × ULift.{u} Bool) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hJ hBool).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le)
  refine ⟨range cyl, ?_, Cardinal.mk_range_le.trans (mk_finset_le_continuum' hprod)⟩
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨F, rfl⟩
    have hEq : cyl F = ⋂ p ∈ F, (fun x : J → Bool ↦ x p.1) ⁻¹' {p.2.down} := by
      ext x; simp [cyl]
    rw [hEq]
    exact isOpen_biInter_finset fun p _ ↦ (isOpen_discrete _).preimage (continuous_apply p.1)
  · intro x U hxU hUo
    have hnhd : U ∈ 𝓝 x := hUo.mem_nhds hxU
    rw [nhds_pi, Filter.mem_pi'] at hnhd
    rcases hnhd with ⟨I, t, ht, hIt⟩
    let F : Finset (J × ULift.{u} Bool) := I.image fun j ↦ (j, ULift.up (x j))
    refine ⟨cyl F, ⟨F, rfl⟩, fun p hp ↦ ?_, fun y hy ↦ hIt fun j hj ↦ ?_⟩
    · rcases Finset.mem_image.1 hp with ⟨j, _, rfl⟩; rfl
    · have hyj : y j = x j := hy (j, ULift.up (x j)) (Finset.mem_image.2 ⟨j, hj, rfl⟩)
      rw [hyj]
      exact mem_of_mem_nhds (ht j)⟩

/-- If a continuous surjection from a Cantor cube onto a compact Hausdorff space depends on at most
`𝔠` coordinates, then the target space has weight at most `𝔠`. -/
private theorem weightAtMostContinuum_of_cantorCube_depends {X : Type u} [TopologicalSpace X]
    [T2Space X] {ι : Type u} {f : (ι → Bool) → X}
    (hf : Continuous f) (hsurj : Surjective f)
    {J : Set ι} (hJcard : #J ≤ 𝔠)
    (hdep : ∀ a b : ι → Bool, (∀ i ∈ J, a i = b i) → f a = f b) :
    WeightAtMostContinuum X := by
  classical
  let π : (ι → Bool) → (J → Bool) := fun a j ↦ a j.val
  have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_apply j.val
  have hπ_surj : Surjective π := fun b ↦
    ⟨fun i ↦ if hi : i ∈ J then b ⟨i, hi⟩ else false, funext fun j ↦ by
      dsimp only [π]
      rw [dite_eq_left_of_eq_true (eq_true j.property)]⟩
  have hfact : ∀ a b : ι → Bool, π a = π b → f a = f b := fun a b hab ↦
    hdep a b fun i hi ↦ congrFun hab ⟨i, hi⟩
  let g : (J → Bool) → X := fun y ↦ f (surjInv hπ_surj y)
  have hgf : ∀ a : ι → Bool, g (π a) = f a := fun a ↦
    hfact (surjInv hπ_surj (π a)) a (surjInv_eq hπ_surj (π a))
  have hg_cont : Continuous g := by
    have hq : IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
    rw [hq.continuous_iff]
    simpa only [Function.comp_def, hgf] using hf
  have hg_surj : Surjective g := fun x ↦ let ⟨a, ha⟩ := hsurj x; ⟨π a, (hgf a).trans ha⟩
  have : WeightAtMostContinuum (J → Bool) :=
    weightAtMostContinuum_cantorCube_of_card_le_continuum hJcard
  exact weightAtMostContinuum_of_continuous_surjective_compact_t2 hg_cont hg_surj

/-- Transfinite recursion on `Stage 𝔠` (the initial ordinal of `𝔠⁺`) producing separated cylinders
for a continuous surjection from a Cantor cube onto a compact Hausdorff space of weight `> 𝔠`. -/
private theorem exists_stageC_separated_cylinders {X : Type u} [TopologicalSpace X]
    [T2Space X] (hw : ¬ WeightAtMostContinuum X)
    {ι : Type u} {f : (ι → Bool) → X} (hf : Continuous f) (hsurj : Surjective f) :
    ∃ (F : Stage (𝔠 : Cardinal.{u}) → Finset ι) (u v : Stage (𝔠 : Cardinal.{u}) → (ι → Bool)),
      ∀ α : Stage (𝔠 : Cardinal.{u}),
        (∀ β < α, ∀ i ∈ F β, u α i = v α i) ∧
        Disjoint (f '' {z : ι → Bool | ∀ i ∈ F α, z i = u α i})
          (f '' {z : ι → Bool | ∀ i ∈ F α, z i = v α i}) := by
  classical
  have hstep : ∀ J : Set ι, #J ≤ 𝔠 →
      ∃ (F : Finset ι) (u v : ι → Bool),
        (∀ i ∈ J, u i = v i) ∧
        Disjoint (f '' {z : ι → Bool | ∀ i ∈ F, z i = u i})
          (f '' {z : ι → Bool | ∀ i ∈ F, z i = v i}) := by
    intro J hJcard
    have hne_dep : ∃ x y : ι → Bool, (∀ i ∈ J, x i = y i) ∧ f x ≠ f y := by
      by_contra h
      push Not at h
      exact hw (weightAtMostContinuum_of_cantorCube_depends hf hsurj hJcard h)
    rcases hne_dep with ⟨x, y, hxyJ, hfxy⟩
    obtain ⟨U, V, hUo, hVo, hfxU, hfyV, hUV⟩ := t2_separation hfxy
    have hxnhd : f ⁻¹' U ∈ 𝓝 x := (hUo.preimage hf).mem_nhds hfxU
    have hynhd : f ⁻¹' V ∈ 𝓝 y := (hVo.preimage hf).mem_nhds hfyV
    rw [nhds_pi, Filter.mem_pi'] at hxnhd hynhd
    rcases hxnhd with ⟨F₁, t₁, ht₁, hF₁t⟩
    rcases hynhd with ⟨F₂, t₂, ht₂, hF₂t⟩
    refine ⟨F₁ ∪ F₂, x, y, hxyJ, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw', hEq⟩
    have hfzU : f z ∈ U := hF₁t fun i hi ↦ by
      rw [hz i (Finset.mem_union_left F₂ hi)]
      exact mem_of_mem_nhds (ht₁ i)
    have hfwV : f w ∈ V := hF₂t fun i hi ↦ by
      rw [hw' i (Finset.mem_union_right F₁ hi)]
      exact mem_of_mem_nhds (ht₂ i)
    exact (disjoint_left.1 hUV) hfzU (hEq ▸ hfwV)
  have hJcard_of : ∀ (α : Stage (𝔠 : Cardinal.{u})) (G : Iio α → Finset ι),
      #(⋃ β : Iio α, (G β : Set ι)) ≤ 𝔠 := fun α G ↦ by
    calc
      #(⋃ β : Iio α, (G β : Set ι))
          ≤ Cardinal.sum (fun β : Iio α ↦ #(G β : Set ι)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Iio α ↦ (ℵ₀ : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun β ↦ (G β).finite_toSet.countable.le_aleph0
      _ = #(Iio α) * ℵ₀ := by simp
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' (cardinal_Iio_le α) Cardinal.aleph0_lt_continuum.le
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  let data : Stage (𝔠 : Cardinal.{u}) → Finset ι × (ι → Bool) × (ι → Bool) :=
    wellFounded_lt.fix fun α rec ↦
      let J : Set ι := ⋃ β : Iio α, ((rec β.val β.property).1 : Set ι)
      have hJcard : #J ≤ 𝔠 := hJcard_of α fun β ↦ (rec β.val β.property).1
      let h := hstep J hJcard
      let F := Classical.choose h
      let u := Classical.choose (Classical.choose_spec h)
      let v := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      (F, u, v)
  refine ⟨fun α ↦ (data α).1, fun α ↦ (data α).2.1, fun α ↦ (data α).2.2, fun α ↦ ?_⟩
  let J : Set ι := ⋃ β : Iio α, ((data β.val).1 : Set ι)
  have hJcard : #J ≤ 𝔠 := hJcard_of α fun β ↦ (data β.val).1
  have hdata_eq : data α =
      (Classical.choose (hstep J hJcard),
        Classical.choose (Classical.choose_spec (hstep J hJcard)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep J hJcard)))) := by
    dsimp only [data]
    rw [WellFounded.fix_eq]
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep J hJcard)))
  have hFeq : (data α).1 = Classical.choose (hstep J hJcard) := congrArg Prod.fst hdata_eq
  have hueq : (data α).2.1 = Classical.choose (Classical.choose_spec (hstep J hJcard)) :=
    congrArg (fun p ↦ p.2.1) hdata_eq
  have hveq : (data α).2.2 =
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep J hJcard))) :=
    congrArg (fun p ↦ p.2.2) hdata_eq
  dsimp only
  rw [hFeq, hueq, hveq]
  exact ⟨fun β hβ i hi ↦ hspec.1 i (mem_iUnion.2 ⟨⟨β, hβ⟩, hi⟩), hspec.2⟩

/-- `Ultrafilter ℕ` embeds into any Cantor cube `B → Bool` with `𝔠 ≤ #B`. -/
private theorem containsBetaNat_of_cantorCube_embedding {X : Type u} [TopologicalSpace X]
    {B : Type u} (hB : 𝔠 ≤ #B) {g : (B → Bool) → X} (hg : IsEmbedding g) :
    ContainsBetaNat X := ⟨by
  classical
  have hSetNat : Cardinal.lift.{u, 0} #(Set ℕ) = (𝔠 : Cardinal.{u}) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.lift_power, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  have hle : Cardinal.lift.{u, 0} #(Set ℕ) ≤ Cardinal.lift.{0, u} #B := by
    rw [hSetNat, Cardinal.lift_id']
    exact hB
  obtain ⟨ψ⟩ := Cardinal.lift_mk_le'.1 hle
  let e₁ : Ultrafilter ℕ → (Set ℕ → Bool) := fun p A ↦ decide (A ∈ p)
  have he₁_cont : Continuous e₁ := by
    refine continuous_pi fun A ↦ ?_
    rw [continuous_discrete_rng]
    intro b
    cases b with
    | true =>
      have hEq : (fun p : Ultrafilter ℕ ↦ e₁ p A) ⁻¹' {true} = {p : Ultrafilter ℕ | A ∈ p} := by
        ext p; simp [e₁]
      rw [hEq]; exact ultrafilter_isOpen_basic A
    | false =>
      have hEq : (fun p : Ultrafilter ℕ ↦ e₁ p A) ⁻¹' {false} = {p : Ultrafilter ℕ | Aᶜ ∈ p} := by
        ext p; simp [e₁, Ultrafilter.compl_mem_iff_notMem]
      rw [hEq]; exact ultrafilter_isOpen_basic Aᶜ
  have he₁_inj : Injective e₁ := by
    intro p q hEq
    ext A
    have h := congrFun hEq A
    simp only [e₁, decide_eq_decide] at h
    exact h
  let e₂ : (Set ℕ → Bool) → (B → Bool) := fun f b ↦
    if h : ∃ A : Set ℕ, ψ A = b then f (Classical.choose h) else false
  have he₂_cont : Continuous e₂ := by
    refine continuous_pi fun b ↦ ?_
    dsimp only [e₂]
    by_cases h : ∃ A : Set ℕ, ψ A = b
    · simp only [dite_eq_left_of_eq_true (eq_true h)]
      exact continuous_apply (Classical.choose h)
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      exact continuous_const
  have he₂_inj : Injective e₂ := by
    intro f₁ f₂ hEq
    funext A
    have h := congrFun hEq (ψ A)
    have hex : ∃ A' : Set ℕ, ψ A' = ψ A := ⟨A, rfl⟩
    dsimp only [e₂] at h
    have hch : Classical.choose hex = A := ψ.injective (Classical.choose_spec hex)
    simpa only [dite_eq_left_of_eq_true (eq_true hex), hch] using h
  have hcomp_cont : Continuous (e₂ ∘ e₁) := he₂_cont.comp he₁_cont
  have hcomp_inj : Injective (e₂ ∘ e₁) := he₂_inj.comp he₁_inj
  exact ⟨g ∘ e₂ ∘ e₁, hg.comp (hcomp_cont.isClosedEmbedding hcomp_inj).isEmbedding⟩⟩

/-- **Efimov / Gerlits–Hagler theorem**: every dyadic compactum whose weight exceeds `𝔠` contains
a topological copy of `βℕ`. -/
theorem dyadic_not_weightAtMostContinuum_containsBetaNat {X : Type u} [TopologicalSpace X]
    [hD : DyadicSpace X] (hw : ¬ WeightAtMostContinuum X) :
    ContainsBetaNat X := by
  classical
  rcases hD.out with ⟨hK, hT2, hEmpty | ⟨ι, f, hf, hsurj⟩⟩
  · exfalso
    have : Finite X := inferInstance
    have : DiscreteTopology X := inferInstance
    have : SecondCountableTopology X := inferInstance
    exact hw secondCountable_weightAtMostContinuum
  · obtain ⟨F, u, v, hdata⟩ := exists_stageC_separated_cylinders hw hf hsurj
    have huniv_gt : ¬ #(Set.univ : Set (Stage (𝔠 : Cardinal.{u}))) ≤ 𝔠 := by
      rw [Cardinal.mk_univ, cardinal_stage]
      exact (lt_succ (𝔠 : Cardinal.{u})).not_ge
    obtain ⟨A, R, -, hAgt, hAinter⟩ := delta_system_gt_continuum Set.univ huniv_gt F
    have hAne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h] at hAgt
      exact hAgt (by simp)
    let α₀ : Stage (𝔠 : Cardinal.{u}) := wellFounded_lt.min A hAne
    have hα₀A : α₀ ∈ A := wellFounded_lt.min_mem A hAne
    let A' : Set (Stage (𝔠 : Cardinal.{u})) := A \ {α₀}
    have hA'gt : ¬ #A' ≤ 𝔠 := fun hle ↦ by
      have hsub : A ⊆ insert α₀ A' := fun α hα ↦ by
        by_cases h : α = α₀
        · exact Or.inl h
        · exact Or.inr ⟨hα, h⟩
      have hAle : #A ≤ 𝔠 := by
        calc
          #A ≤ #(insert α₀ A' : Set (Stage (𝔠 : Cardinal.{u}))) :=
            Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #A' + 1 := Cardinal.mk_insert_le
          _ ≤ 𝔠 + 𝔠 :=
            add_le_add hle (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
          _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
      exact hAgt hAle
    have hA'uv : ∀ α ∈ A', ∀ i ∈ R, u α i = v α i := by
      intro α ⟨hαA, hαne⟩ i hiR
      have hα₀lt : α₀ < α := lt_of_le_of_ne
        (le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min A hαA h) (Ne.symm hαne)
      have hiF₀ : i ∈ F α₀ := by
        have hEq : F α ∩ F α₀ = R := hAinter α hαA α₀ hα₀A hαne
        rw [← hEq] at hiR
        exact (Finset.mem_inter.1 hiR).2
      exact (hdata α).1 α₀ hα₀lt i hiF₀
    let res : Stage (𝔠 : Cardinal.{u}) → (R → ULift.{u} Bool) := fun α i ↦ ULift.up (u α i.val)
    have hRfin : #(R → ULift.{u} Bool) ≤ 𝔠 := by
      have : Finite (R → ULift.{u} Bool) := inferInstance
      have : Countable (R → ULift.{u} Bool) := inferInstance
      exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
    have hex_r : ∃ r : R → ULift.{u} Bool, ¬ #{α ∈ A' | res α = r} ≤ 𝔠 := by
      by_contra h
      push Not at h
      have hcov : A' ⊆ ⋃ r : R → ULift.{u} Bool, {α ∈ A' | res α = r} := fun α hα ↦
        mem_iUnion.2 ⟨res α, hα, rfl⟩
      have hle : #A' ≤ 𝔠 := by
        calc
          #A' ≤ #(⋃ r : R → ULift.{u} Bool, {α ∈ A' | res α = r}) :=
            Cardinal.mk_le_mk_of_subset hcov
          _ ≤ Cardinal.sum (fun r : R → ULift.{u} Bool ↦ #{α ∈ A' | res α = r}) :=
            Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : R → ULift.{u} Bool ↦ (𝔠 : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ h
          _ = #(R → ULift.{u} Bool) * 𝔠 := by simp
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' hRfin le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      exact hA'gt hle
    rcases hex_r with ⟨r, hr⟩
    let B : Set (Stage (𝔠 : Cardinal.{u})) := {α ∈ A' | res α = r}
    have hB_ge : (𝔠 : Cardinal.{u}) ≤ #B := le_of_not_ge hr
    have hB_disj : ∀ b₁ b₂ : B, b₁ ≠ b₂ → Disjoint (F b₁.val \ R) (F b₂.val \ R) := by
      intro b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_sdiff.1 hi₁ with ⟨hiF₁, hiR⟩
      rcases Finset.mem_sdiff.1 hi₂ with ⟨hiF₂, _⟩
      have hEq : F b₁.val ∩ F b₂.val = R :=
        hAinter b₁.val b₁.property.1.1 b₂.val b₂.property.1.1 (Subtype.coe_ne_coe.2 hne)
      exact hiR (hEq ▸ Finset.mem_inter.2 ⟨hiF₁, hiF₂⟩)
    let φ : (B → Bool) → (ι → Bool) := fun t i ↦
      if hiR : i ∈ R then (r ⟨i, hiR⟩).down
      else if hP : ∃ b : B, i ∈ F b.val then
        let b := Classical.choose hP
        if t b then u b.val i else v b.val i
      else false
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun i ↦ ?_
      dsimp only [φ]
      by_cases hiR : i ∈ R
      · simp only [dite_eq_left_of_eq_true (eq_true hiR)]
        exact continuous_const
      · simp only [dite_eq_right_of_eq_false (eq_false hiR)]
        by_cases hP : ∃ b : B, i ∈ F b.val
        · simp only [dite_eq_left_of_eq_true (eq_true hP)]
          let b := Classical.choose hP
          exact (continuous_of_discreteTopology
            (f := fun c : Bool ↦ if c then u b.val i else v b.val i)).comp (continuous_apply b)
        · simp only [dite_eq_right_of_eq_false (eq_false hP)]
          exact continuous_const
    have hφ_agree : ∀ (t : B → Bool) (b : B) (i : ι), i ∈ F b.val →
        φ t i = if t b then u b.val i else v b.val i := by
      intro t b i hiF
      dsimp only [φ]
      by_cases hiR : i ∈ R
      · rw [dite_eq_left_of_eq_true (eq_true hiR)]
        have hu : u b.val i = (r ⟨i, hiR⟩).down :=
          congrArg ULift.down (congrFun b.property.2 ⟨i, hiR⟩)
        have hv : v b.val i = (r ⟨i, hiR⟩).down := (hA'uv b.val b.property.1 i hiR).symm.trans hu
        cases t b <;> simp [hu, hv]
      · have hP : ∃ b' : B, i ∈ F b'.val := ⟨b, hiF⟩
        rw [dite_eq_right_of_eq_false (eq_false hiR), dite_eq_left_of_eq_true (eq_true hP)]
        have hb_eq : Classical.choose hP = b := by
          by_contra hne
          exact (Finset.disjoint_left.1 (hB_disj _ _ hne))
            (Finset.mem_sdiff.2 ⟨Classical.choose_spec hP, hiR⟩)
            (Finset.mem_sdiff.2 ⟨hiF, hiR⟩)
        rw [hb_eq]
    have hinj : Injective (f ∘ φ) := by
      intro t₁ t₂ hEq
      change f (φ t₁) = f (φ t₂) at hEq
      funext b
      by_contra hne
      have hdisj := (hdata b.val).2
      rcases Bool.eq_false_or_eq_true (t₁ b) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (t₂ b) with h2 | h2
      · exact hne (h1.trans h2.symm)
      · have hm₁ : f (φ t₁) ∈ f '' {z | ∀ i ∈ F b.val, z i = u b.val i} :=
          ⟨φ t₁, fun i hi ↦ by simpa [h1] using hφ_agree t₁ b i hi, rfl⟩
        have hm₂ : f (φ t₂) ∈ f '' {z | ∀ i ∈ F b.val, z i = v b.val i} :=
          ⟨φ t₂, fun i hi ↦ by simpa [h2] using hφ_agree t₂ b i hi, rfl⟩
        rw [hEq] at hm₁
        exact (disjoint_left.1 hdisj) hm₁ hm₂
      · have hm₁ : f (φ t₁) ∈ f '' {z | ∀ i ∈ F b.val, z i = v b.val i} :=
          ⟨φ t₁, fun i hi ↦ by simpa [h1] using hφ_agree t₁ b i hi, rfl⟩
        have hm₂ : f (φ t₂) ∈ f '' {z | ∀ i ∈ F b.val, z i = u b.val i} :=
          ⟨φ t₂, fun i hi ↦ by simpa [h2] using hφ_agree t₂ b i hi, rfl⟩
        rw [hEq] at hm₁
        exact (disjoint_left.1 hdisj) hm₂ hm₁
      · exact hne (h1.trans h2.symm)
    exact containsBetaNat_of_cantorCube_embedding hB_ge
      ((hf.comp hφ_cont).isClosedEmbedding hinj).isEmbedding

end DyadicBetaNat

/-! ### 5. Alster's theorem: scattered Corson compacta are Eberlein compact -/

section AlsterScatteredEberlein

open TopologyByExample.CardinalFunctions.SuccessorStages

variable {X : Type u} [TopologicalSpace X]

private theorem isClosed_derivedSet_inter' {s : Set X} (hs : IsClosed s) :
    IsClosed (derivedSet s ∩ s) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxs : x ∈ s := closure_minimal inter_subset_right hs hx
  refine ⟨?_, hxs⟩
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyO, hyD, hys⟩ := mem_closure_iff.1 hx O hOo hxO
  by_cases hyx : y = x
  · subst hyx
    exact (accPt_iff_nhds.1 hyD) U hU
  · exact ⟨y, ⟨hOU hyO, hys⟩, hyx⟩

private theorem isClosed_iteratedDerivedSet_univ' (α : Ordinal.{u}) :
    IsClosed (iteratedDerivedSet (Set.univ : Set X) α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [iteratedDerivedSet_zero]
    exact isClosed_univ
  | add_one β ih =>
    rw [iteratedDerivedSet_succ]
    exact isClosed_derivedSet_inter' ih
  | limit α hα ih =>
    rw [iteratedDerivedSet_limit hα]
    exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

private theorem antitone_iteratedDerivedSet_univ' :
    Antitone (iteratedDerivedSet (Set.univ : Set X)) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
    have hα : α = 0 := nonpos_iff_eq_zero.1 hαβ
    subst hα; exact Subset.rfl
  | add_one γ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · have hle : α ≤ γ := Order.le_of_lt_add_one hlt
      rw [iteratedDerivedSet_succ]
      exact inter_subset_right.trans (ih hle)
    · exact Subset.rfl
  | limit β hβ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [iteratedDerivedSet_limit hβ]
      exact iInter₂_subset α hlt
    · exact Subset.rfl

/-- In any scattered space `X`, the iterated Cantor–Bendixson derivative eventually reaches `∅`. -/
private theorem exists_iteratedDerivedSet_eq_empty_of_scattered [hS : ScatteredSpace X] :
    ∃ β : Ordinal.{u}, iteratedDerivedSet (Set.univ : Set X) β = ∅ := by
  classical
  by_contra h
  push Not at h
  let Idx := Stage (#X)
  have : IsWellOrder Idx (· < ·) := ⟨⟩
  let ordOf : Idx → Ordinal.{u} := fun a ↦ Ordinal.typein ((· < ·) : Idx → Idx → Prop) a
  have hord_mono : StrictMono ordOf := fun a b hab ↦
    (Ordinal.typein_lt_typein ((· < ·) : Idx → Idx → Prop)).2 hab
  have hpick : ∀ a : Idx, ∃ x ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf a),
      x ∉ iteratedDerivedSet (Set.univ : Set X) (ordOf a + 1) := by
    intro a
    have hne : (iteratedDerivedSet (Set.univ : Set X) (ordOf a)).Nonempty := h (ordOf a)
    obtain ⟨x, hxD, U, hUnhds, hUsub⟩ := (scatteredSpace_iff_exists_isolated.1 hS) _ hne
    refine ⟨x, hxD, fun hxsucc ↦ ?_⟩
    rw [iteratedDerivedSet_succ] at hxsucc
    obtain ⟨y, ⟨hyU, hyD⟩, hyx⟩ := (accPt_iff_nhds.1 hxsucc.1) U hUnhds
    exact hyx (mem_singleton_iff.1 (hUsub ⟨hyU, hyD⟩))
  choose p hp_mem hp_not using hpick
  have hp_inj : Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hle : ordOf a + 1 ≤ ordOf b := Order.add_one_le_of_lt (hord_mono hlt)
      have hb_in : p b ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf a + 1) :=
        antitone_iteratedDerivedSet_univ' hle (hp_mem b)
      exact hp_not a (hab ▸ hb_in)
    · rfl
    · exfalso
      have hle : ordOf b + 1 ≤ ordOf a := Order.add_one_le_of_lt (hord_mono hgt)
      have ha_in : p a ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf b + 1) :=
        antitone_iteratedDerivedSet_univ' hle (hp_mem a)
      exact hp_not b (hab.symm ▸ ha_in)
  have hle : succ #X ≤ #X := by
    rw [← cardinal_stage (#X)]
    exact Cardinal.mk_le_of_injective hp_inj
  exact (lt_succ #X).not_ge hle

/-- If `K` is closed in compact Hausdorff `X` and avoids `iteratedDerivedSet univ (β + 1)`, then
`K ∩ iteratedDerivedSet univ β` is finite. -/
private theorem finite_inter_iteratedDerivedSet' [CompactSpace X]
    {K : Set X} (hK : IsClosed K) {β : Ordinal.{u}}
    (hdisj : K ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) = ∅) :
    (K ∩ iteratedDerivedSet (Set.univ : Set X) β).Finite := by
  classical
  set A : Set X := K ∩ iteratedDerivedSet (Set.univ : Set X) β
  have hAc : IsClosed A := hK.inter (isClosed_iteratedDerivedSet_univ' β)
  have hiso : ∀ z ∈ A, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ∩ A = {z} := by
    intro z hzA
    have hnot : z ∉ iteratedDerivedSet (Set.univ : Set X) (β + 1) := fun h ↦ by
      have : z ∈ K ∩ iteratedDerivedSet (Set.univ : Set X) (β + 1) := ⟨hzA.1, h⟩
      rw [hdisj] at this
      exact this
    rw [iteratedDerivedSet_succ] at hnot
    have hnotacc : ¬ AccPt z (𝓟 (iteratedDerivedSet (Set.univ : Set X) β)) :=
      fun hacc ↦ hnot ⟨hacc, hzA.2⟩
    rw [accPt_iff_nhds] at hnotacc
    push Not at hnotacc
    rcases hnotacc with ⟨V, hVnhds, hV⟩
    obtain ⟨U, hUV, hUo, hzU⟩ := mem_nhds_iff.1 hVnhds
    refine ⟨U, hUo, hzU, Subset.antisymm (fun y ⟨hyU, hyA⟩ ↦ ?_)
      (singleton_subset_iff.2 ⟨hzU, hzA⟩)⟩
    exact hV y ⟨hUV hyU, hyA.2⟩
  choose U hUo hzU hUeq using hiso
  obtain ⟨t, ht⟩ := hAc.isCompact.elim_finite_subcover (fun z : A ↦ U z.val z.property)
    (fun z ↦ hUo z.val z.property) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU z hz⟩)
  have hsub : A ⊆ Subtype.val '' (t : Set A) := by
    intro y hyA
    rcases mem_iUnion₂.1 (ht hyA) with ⟨z, hzt, hyU⟩
    have hyz : y = z.val := mem_singleton_iff.1 ((hUeq z.val z.property) ▸ ⟨hyU, hyA⟩)
    exact ⟨z, hzt, hyz.symm⟩
  exact (t.finite_toSet.image Subtype.val).subset hsub

/-- Every nonempty closed subset `K` of a compact Hausdorff scattered space has a top
Cantor–Bendixson level `cbHeight K` where `K ∩ iteratedDerivedSet univ (cbHeight K)` is nonempty
and finite while `K ∩ iteratedDerivedSet univ (cbHeight K + 1) = ∅`. -/
private theorem exists_cbHeight [CompactSpace X] [ScatteredSpace X]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ γ : Ordinal.{u},
      (K ∩ iteratedDerivedSet (Set.univ : Set X) γ).Nonempty ∧
      (K ∩ iteratedDerivedSet (Set.univ : Set X) γ).Finite ∧
      K ∩ iteratedDerivedSet (Set.univ : Set X) (γ + 1) = ∅ := by
  obtain ⟨β, hβ⟩ := exists_iteratedDerivedSet_eq_empty_of_scattered (X := X)
  let S : Set Ordinal.{u} := {α | K ∩ iteratedDerivedSet (Set.univ : Set X) α = ∅}
  have hSne : S.Nonempty := ⟨β, by change K ∩ _ = ∅; rw [hβ, inter_empty]⟩
  let α₀ : Ordinal.{u} := wellFounded_lt.min S hSne
  have hα₀_mem : K ∩ iteratedDerivedSet (Set.univ : Set X) α₀ = ∅ :=
    wellFounded_lt.min_mem S hSne
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, iteratedDerivedSet_zero, inter_univ] at hα₀_mem
    exact hKne.ne_empty hα₀_mem
  have hnot_lim : ¬ Order.IsSuccLimit α₀ := by
    intro hlim
    have hnonempty : ∀ γ : Iio α₀,
        (K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val).Nonempty := fun γ ↦
      Set.nonempty_iff_ne_empty.2 fun hemp ↦ wellFounded_lt.not_lt_min S hemp γ.property
    have h0lt : (0 : Ordinal.{u}) < α₀ := pos_iff_ne_zero.2 hα₀_ne
    have : Nonempty (Iio α₀) := ⟨⟨0, h0lt⟩⟩
    have hdir : Directed (· ⊇ ·) fun γ : Iio α₀ ↦
        K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val := by
      intro γ₁ γ₂
      refine ⟨⟨max γ₁.val γ₂.val, mem_Iio.2 (max_lt γ₁.property γ₂.property)⟩, ?_, ?_⟩
      · exact inter_subset_inter_right K (antitone_iteratedDerivedSet_univ' (le_max_left _ _))
      · exact inter_subset_inter_right K (antitone_iteratedDerivedSet_univ' (le_max_right _ _))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun γ : Iio α₀ ↦ K ∩ iteratedDerivedSet (Set.univ : Set X) γ.val)
      hdir hnonempty
      (fun γ ↦ (hK.inter (isClosed_iteratedDerivedSet_univ' γ.val)).isCompact)
      (fun γ ↦ hK.inter (isClosed_iteratedDerivedSet_univ' γ.val))
    have hzK : z ∈ K := (mem_iInter.1 hz ⟨0, h0lt⟩).1
    have hzD : z ∈ iteratedDerivedSet (Set.univ : Set X) α₀ := by
      rw [iteratedDerivedSet_limit hlim]
      exact mem_iInter₂.2 fun γ hγ ↦ (mem_iInter.1 hz ⟨γ, hγ⟩).2
    have : z ∈ K ∩ iteratedDerivedSet (Set.univ : Set X) α₀ := ⟨hzK, hzD⟩
    rw [hα₀_mem] at this
    exact this
  have hsucc : ∃ γ, α₀ = γ + 1 := by
    revert hα₀_ne hnot_lim
    induction α₀ using Ordinal.limitRecOn with
    | zero => intro h _; exact (h rfl).elim
    | add_one γ _ => intro _ _; exact ⟨γ, rfl⟩
    | limit _ hlim _ => intro _ h; exact (h hlim).elim
  obtain ⟨γ, hγeq⟩ := hsucc
  rw [hγeq] at hα₀_mem
  have hγlt : γ < α₀ := by
    rw [hγeq, ← Order.succ_eq_add_one]
    exact Order.lt_succ γ
  have hγne : (K ∩ iteratedDerivedSet (Set.univ : Set X) γ).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun hemp ↦ wellFounded_lt.not_lt_min S hemp hγlt
  exact ⟨γ, hγne, finite_inter_iteratedDerivedSet' hK hα₀_mem, hα₀_mem⟩

/-- The Cantor–Bendixson height of a subset `K` of a compact Hausdorff scattered space (when `K`
is nonempty closed; `0` otherwise). -/
private def cbHeight [CompactSpace X] [ScatteredSpace X] (K : Set X) : Ordinal.{u} :=
  open Classical in
  if h : IsClosed K ∧ K.Nonempty then Classical.choose (exists_cbHeight h.1 h.2) else 0

/-- The finite top Cantor–Bendixson level of a subset `K`. -/
private def cbTop [CompactSpace X] [ScatteredSpace X] (K : Set X) : Set X :=
  K ∩ iteratedDerivedSet (Set.univ : Set X) (cbHeight K)

private theorem cbTop_finite [CompactSpace X] [ScatteredSpace X]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) : (cbTop K).Finite := by
  dsimp only [cbTop, cbHeight]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hK, hKne⟩)]
  exact (Classical.choose_spec (exists_cbHeight hK hKne)).2.1

private theorem cbHeight_lt_of_disjoint_cbTop [CompactSpace X] [ScatteredSpace X]
    {K K' : Set X} (hK : IsClosed K) (hKne : K.Nonempty)
    (hK' : IsClosed K') (hK'ne : K'.Nonempty) (hsub : K' ⊆ K) (hdisj : Disjoint K' (cbTop K)) :
    cbHeight K' < cbHeight K := by
  have hspec' := Classical.choose_spec (exists_cbHeight hK' hK'ne)
  have hEq' : cbHeight K' = Classical.choose (exists_cbHeight hK' hK'ne) := by
    dsimp only [cbHeight]; rw [dite_eq_left_of_eq_true (eq_true ⟨hK', hK'ne⟩)]
  have hEq : cbHeight K = Classical.choose (exists_cbHeight hK hKne) := by
    dsimp only [cbHeight]; rw [dite_eq_left_of_eq_true (eq_true ⟨hK, hKne⟩)]
  by_contra hge
  have hle : cbHeight K ≤ cbHeight K' := le_of_not_gt hge
  obtain ⟨x, hxK', hxD'⟩ := hEq' ▸ hspec'.1
  have hxD : x ∈ iteratedDerivedSet (Set.univ : Set X) (cbHeight K) :=
    antitone_iteratedDerivedSet_univ' hle hxD'
  exact (disjoint_left.1 hdisj) hxK' ⟨hsub hxK', hxD⟩

/-- Every infinite subset of a well-ordered type contains a strictly increasing sequence. -/
private theorem exists_strictMono_nat_of_infinite {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {S : Set α} (hS : S.Infinite) :
    ∃ f : ℕ → α, StrictMono f ∧ ∀ n : ℕ, f n ∈ S := by
  classical
  let State (n : ℕ) :=
    {f : Fin n → α //
      (∀ i, f i ∈ S) ∧
      (∀ i : Fin n, ∀ b ∈ S, (∀ j : Fin n, j < i → f j ≠ b) → f i ≤ b) ∧
      StrictMono f}
  let extState : ∀ (n : ℕ), State n → State (n + 1) := fun n st ↦
    let used : Set α := range st.val
    have hrem : (S \ used).Nonempty := (hS.sdiff (finite_range st.val)).nonempty
    let a : α := wellFounded_lt.min (S \ used) hrem
    have ha_mem : a ∈ S \ used := wellFounded_lt.min_mem (S \ used) hrem
    have ha_min : ∀ b ∈ S \ used, a ≤ b := fun b hb ↦
      le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min (S \ used) hb h
    have hlt_a : ∀ i : Fin n, st.val i < a := fun i ↦ by
      have hne : ∀ j : Fin n, st.val j ≠ a := fun j h ↦ ha_mem.2 ⟨j, h⟩
      have hle : st.val i ≤ a := st.property.2.1 i a ha_mem.1 fun j _ ↦ hne j
      exact lt_of_le_of_ne hle (hne i)
    ⟨Fin.snoc st.val a,
      ⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ha_mem.1)
          (fun j ↦ by simpa [Fin.snoc_castSucc] using st.property.1 j) i,
        fun i b hb ↦ by
          refine Fin.lastCases (fun hprev ↦ ?_) (fun j hprev ↦ ?_) i
          · simp only [Fin.snoc_last]
            refine ha_min b ⟨hb, ?_⟩
            rintro ⟨k, rfl⟩
            have hlt : k.castSucc < Fin.last n := Fin.castSucc_lt_last k
            have hneq := hprev k.castSucc hlt
            rw [Fin.snoc_castSucc] at hneq
            exact hneq rfl
          · simp only [Fin.snoc_castSucc]
            refine st.property.2.1 j b hb fun k hk ↦ ?_
            have hneq := hprev k.castSucc (Fin.castSucc_lt_castSucc_iff.2 hk)
            rwa [Fin.snoc_castSucc] at hneq,
        fun i j ↦ by
          refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
          · exfalso
            exact not_lt_of_ge (Fin.le_last j) hij
          · revert hij
            refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
            · simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact hlt_a i'
            · simp only [Fin.snoc_castSucc]
              exact st.property.2.2 (Fin.castSucc_lt_castSucc_iff.1 hij)⟩⟩
  let build : ∀ n : ℕ, State n :=
    Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ extState
  let f : ℕ → α := fun n ↦ (build (n + 1)).val (Fin.last n)
  have hf_prefix : ∀ {m n : ℕ} (hnm : n < m), (build m).val ⟨n, hnm⟩ = f n := by
    intro m
    induction m with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro n hnk
      by_cases hlt : n < k
      · have hcast : (⟨n, hnk⟩ : Fin (k + 1)) = Fin.castSucc ⟨n, hlt⟩ := rfl
        rw [hcast]
        change (extState k (build k)).val (Fin.castSucc ⟨n, hlt⟩) = f n
        dsimp only [extState]
        rw [Fin.snoc_castSucc]
        exact ih hlt
      · have heq : n = k := by omega
        subst heq
        rfl
  refine ⟨f, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ (build (n + 1)).property.1 (Fin.last n)⟩
  have h1 : (build (n + 2)).val ⟨n, by omega⟩ = f n := hf_prefix (by omega)
  have h2 : (build (n + 2)).val ⟨n + 1, by omega⟩ = f (n + 1) := hf_prefix (by omega)
  rw [← h1, ← h2]
  exact (build (n + 2)).property.2.2 (show (⟨n, by omega⟩ : Fin (n + 2)) < ⟨n + 1, by omega⟩ by
    simp [Fin.lt_def])

/-- Countable base case of Alster's refinement lemma: a countable family of clopen sets has a
pairwise disjoint (hence point-finite) clopen refinement with the same union. -/
private theorem alster_pointFinite_refinement_countable
    {𝒰 : Set (Set X)} (hUc : 𝒰.Countable) (hUclop : ∀ U ∈ 𝒰, IsClopen U) :
    ∃ 𝒱 : Set (Set X),
      (∀ V ∈ 𝒱, IsClopen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧
      (∀ x : X, {V ∈ 𝒱 | x ∈ V}.Finite) ∧
      ⋃₀ 𝒱 = ⋃₀ 𝒰 := by
  classical
  by_cases hUne : 𝒰.Nonempty
  · have : Countable 𝒰 := hUc.to_subtype
    have : Nonempty 𝒰 := hUne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat 𝒰
    let V : ℕ → Set X := fun n ↦ (e n).val \ ⋃ k < n, (e k).val
    have hVclop : ∀ n : ℕ, IsClopen (V n) := fun n ↦ by
      have hfin : (⋃ k < n, (e k).val) = ⋃ k ∈ Finset.range n, (e k).val := by
        ext x; simp [Finset.mem_range]
      have hcl : IsClopen (⋃ k < n, (e k).val) := by
        rw [hfin]
        exact ⟨isClosed_biUnion_finset fun k _ ↦ (hUclop _ (e k).property).isClosed,
          isOpen_biUnion fun k _ ↦ (hUclop _ (e k).property).isOpen⟩
      exact ⟨(hUclop _ (e n).property).isClosed.sdiff hcl.isOpen,
        (hUclop _ (e n).property).isOpen.sdiff hcl.isClosed⟩
    have hVdisj : Pairwise fun m n ↦ Disjoint (V m) (V n) := by
      intro m n hmn
      rw [disjoint_left]
      intro x hxm hxn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hxn.2 (mem_iUnion₂.2 ⟨m, hlt, hxm.1⟩)
      · exact hxm.2 (mem_iUnion₂.2 ⟨n, hgt, hxn.1⟩)
    refine ⟨range V, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨hVclop n, (e n).val, (e n).property, sdiff_subset⟩
    · intro x
      by_cases hx : ∃ n : ℕ, x ∈ V n
      · rcases hx with ⟨n, hxn⟩
        refine (finite_singleton (V n)).subset ?_
        rintro _ ⟨⟨m, rfl⟩, hxm⟩
        by_cases hmn : m = n
        · rw [hmn]; rfl
        · exact False.elim ((disjoint_left.1 (hVdisj hmn)) hxm hxn)
      · push Not at hx
        have hempty : {W ∈ range V | x ∈ W} = ∅ := by
          ext W; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨n, rfl⟩, hxn⟩
          exact hx n hxn
        rw [hempty]; exact finite_empty
    · ext x
      simp only [mem_sUnion, mem_range]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, hxn⟩
        exact ⟨(e n).val, (e n).property, hxn.1⟩
      · rintro ⟨U, hU𝒰, hxU⟩
        have hex : ∃ n : ℕ, x ∈ (e n).val := by
          obtain ⟨n, hn⟩ := he ⟨U, hU𝒰⟩
          exact ⟨n, by rwa [congrArg Subtype.val hn]⟩
        let n := Nat.find hex
        refine ⟨V n, ⟨n, rfl⟩, Nat.find_spec hex, ?_⟩
        intro hmem
        rcases mem_iUnion₂.1 hmem with ⟨k, hkn, hxk⟩
        exact Nat.find_min hex hkn hxk
  · have hUe : 𝒰 = ∅ := not_nonempty_iff_eq_empty.1 hUne
    subst hUe
    exact ⟨∅, fun _ h ↦ False.elim h, fun _ ↦ by simp, by simp⟩

/-- Closing a subfamily `𝒜 ⊆ 𝒰` under adding all members of `𝒰` that meet `cbTop (⋂ U ∈ F, U)`
for finite nonempty intersections `⋂ U ∈ F, U` of elements of the subfamily, while preserving any
infinite cardinality bound `λ`. -/
private theorem alster_cbTop_close [CompactSpace X] [ScatteredSpace X]
    {𝒰 : Set (Set X)} (hUclop : ∀ U ∈ 𝒰, IsClopen U)
    (hpc : ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Countable)
    {𝒜 : Set (Set X)} (hAsub : 𝒜 ⊆ 𝒰) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hAcard : #𝒜 ≤ μ) :
    ∃ 𝒜' : Set (Set X),
      𝒜 ⊆ 𝒜' ∧ 𝒜' ⊆ 𝒰 ∧ #𝒜' ≤ μ ∧
      ∀ (F : Finset (Set X)), (F : Set (Set X)) ⊆ 𝒜' → F.Nonempty →
        (⋂ U ∈ F, U).Nonempty →
        ∀ x ∈ cbTop (⋂ U ∈ F, U), ∀ W ∈ 𝒰, x ∈ W → W ∈ 𝒜' := by
  classical
  let piece : (ℬ : Set (Set X)) → Finset ℬ → Set (Set X) := fun ℬ F ↦
    if F.Nonempty ∧ (⋂ U ∈ F, U.val).Nonempty then
      ⋃ x ∈ cbTop (⋂ U ∈ F, U.val), {W ∈ 𝒰 | x ∈ W}
    else ∅
  let step : Set (Set X) → Set (Set X) := fun ℬ ↦ ℬ ∪ ⋃ F : Finset ℬ, piece ℬ F
  have hstep_sub : ∀ ℬ : Set (Set X), ℬ ⊆ 𝒰 → step ℬ ⊆ 𝒰 := fun ℬ hℬ ↦ by
    refine union_subset hℬ (iUnion_subset fun F ↦ ?_)
    dsimp only [piece]
    split_ifs
    · exact iUnion₂_subset fun x _ W hW ↦ hW.1
    · exact empty_subset _
  have hstep_card : ∀ ℬ : Set (Set X), ℬ ⊆ 𝒰 → #ℬ ≤ μ → #(step ℬ) ≤ μ := fun ℬ hℬ hℬc ↦ by
    have hfin_card : #(Finset ℬ) ≤ μ := by
      by_cases hinf : Infinite ℬ
      · rw [Cardinal.mk_finset_of_infinite]; exact hℬc
      · have : Finite ℬ := not_infinite_iff_finite.1 hinf
        have : Countable (Finset ℬ) := inferInstance
        exact Cardinal.mk_le_aleph0.trans hμ
    have hpiece : ∀ F : Finset ℬ, #(piece ℬ F) ≤ (ℵ₀ : Cardinal.{u}) := by
      intro F
      dsimp only [piece]
      split_ifs with h
      · have hcl : IsClosed (⋂ U ∈ F, U.val) :=
          isClosed_biInter fun U _ ↦ (hUclop U.val (hℬ U.property)).isClosed
        have htop_cnt : (cbTop (⋂ U ∈ F, U.val)).Countable :=
          (cbTop_finite hcl h.2).countable
        exact Cardinal.le_aleph0_iff_set_countable.2 (htop_cnt.biUnion fun x _ ↦ hpc x)
      · simp
    calc
      #(step ℬ) ≤ #ℬ + #(⋃ F : Finset ℬ, piece ℬ F) := Cardinal.mk_union_le _ _
      _ ≤ μ + Cardinal.sum (fun F : Finset ℬ ↦ #(piece ℬ F)) :=
        add_le_add hℬc Cardinal.mk_iUnion_le_sum_mk
      _ ≤ μ + Cardinal.sum (fun _ : Finset ℬ ↦ (ℵ₀ : Cardinal.{u})) :=
        add_le_add le_rfl (Cardinal.sum_le_sum _ _ hpiece)
      _ = μ + #(Finset ℬ) * ℵ₀ := by simp
      _ ≤ μ + μ * μ := add_le_add le_rfl (mul_le_mul' hfin_card hμ)
      _ = μ + μ := by rw [Cardinal.mul_eq_self hμ]
      _ = μ := Cardinal.add_eq_self hμ
  let seq : ℕ → Set (Set X) := Nat.rec 𝒜 fun _ ℬ ↦ step ℬ
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hseq_sub : ∀ n : ℕ, seq n ⊆ 𝒰 := by
    intro n; induction n with
    | zero => exact hAsub
    | succ k ih => exact hstep_sub (seq k) ih
  have hseq_card : ∀ n : ℕ, #(↥(seq n)) ≤ μ := by
    intro n; induction n with
    | zero => exact hAcard
    | succ k ih => exact hstep_card (seq k) (hseq_sub k) ih
  let 𝒜' : Set (Set X) := ⋃ n : ULift.{u} ℕ, seq n.down
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  refine ⟨𝒜', subset_iUnion (fun n : ULift.{u} ℕ ↦ seq n.down) (ULift.up 0),
    iUnion_subset fun n ↦ hseq_sub n.down, ?_, ?_⟩
  · calc
      #𝒜' ≤ Cardinal.sum (fun n : ULift.{u} ℕ ↦ #(↥(seq n.down))) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ μ) := Cardinal.sum_le_sum _ _ fun n ↦ hseq_card n.down
      _ = #(ULift.{u} ℕ) * μ := by simp
      _ = ℵ₀ * μ := by rw [hnat]
      _ ≤ μ * μ := mul_le_mul' hμ le_rfl
      _ = μ := Cardinal.mul_eq_self hμ
  · intro F hFA hFne hKne x hxTop W hW𝒰 hxW
    have hidx : ∀ U : F, ∃ n : ℕ, U.val ∈ seq n := fun U ↦ by
      rcases mem_iUnion.1 (hFA U.property) with ⟨n, hn⟩
      exact ⟨n.down, hn⟩
    choose idx hidx using hidx
    let N : ℕ := Finset.univ.sup idx
    have hFN : ∀ U ∈ F, U ∈ seq N := fun U hUF ↦
      hseq_mono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨U, hUF⟩)) (hidx ⟨U, hUF⟩)
    let F' : Finset (↥(seq N)) :=
      F.attach.image fun U ↦ (⟨U.val, hFN U.val U.property⟩ : ↥(seq N))
    have hF'ne : F'.Nonempty := by
      obtain ⟨U, hUF⟩ := hFne
      exact ⟨⟨U, hFN U hUF⟩, Finset.mem_image.2 ⟨⟨U, hUF⟩, Finset.mem_attach F _, rfl⟩⟩
    have hEq : (⋂ U ∈ F', U.val) = ⋂ U ∈ F, U := by
      ext z
      simp only [F', mem_iInter, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · intro h U hUF
        exact h ⟨U, hFN U hUF⟩ ⟨⟨U, hUF⟩, rfl⟩
      · rintro h _ ⟨U, rfl⟩
        exact h U.val U.property
    refine mem_iUnion.2 ⟨ULift.up (N + 1), Or.inr (mem_iUnion.2 ⟨F', ?_⟩)⟩
    have hcond : F'.Nonempty ∧ (⋂ U ∈ F', U.val).Nonempty := ⟨hF'ne, hEq.symm ▸ hKne⟩
    dsimp only [piece]
    rw [ite_eq_left_iff.2 fun h ↦ False.elim (h hcond)]
    exact mem_iUnion₂.2 ⟨x, hEq.symm ▸ hxTop, hW𝒰, hxW⟩

/-- **Alster's refinement lemma (1979)**: every point-countable family `𝒰` of clopen subsets of a
compact Hausdorff scattered space admits a point-finite clopen refinement `𝒱` with `⋃₀ 𝒱 = ⋃₀ 𝒰`. -/
private theorem alster_pointFinite_refinement [CompactSpace X] [ScatteredSpace X] :
    ∀ (κ : Cardinal.{u}) (𝒰 : Set (Set X)), #𝒰 ≤ κ →
      (∀ U ∈ 𝒰, IsClopen U) →
      (∀ x : X, {U ∈ 𝒰 | x ∈ U}.Countable) →
      ∃ 𝒱 : Set (Set X),
        (∀ V ∈ 𝒱, IsClopen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧
        (∀ x : X, {V ∈ 𝒱 | x ∈ V}.Finite) ∧
        ⋃₀ 𝒱 = ⋃₀ 𝒰 := by
  classical
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro 𝒰 hUcard hUclop hpc
    by_cases hcnt : #𝒰 ≤ (ℵ₀ : Cardinal.{u})
    · exact alster_pointFinite_refinement_countable
        (Cardinal.le_aleph0_iff_set_countable.1 hcnt) hUclop
    · by_cases hlt : #𝒰 < κ
      · exact ih (#𝒰) hlt 𝒰 le_rfl hUclop hpc
      · have hEqκ : #𝒰 = κ := le_antisymm hUcard (le_of_not_gt hlt)
        have hκ_gt : (ℵ₀ : Cardinal.{u}) < κ := lt_of_not_ge (hEqκ ▸ hcnt)
        let Idx := κ.ord.ToType
        have hIdx_card : #Idx = κ := Cardinal.mk_ord_toType κ
        have hinit : (Cardinal.ord #Idx) = Ordinal.type ((· < ·) : Idx → Idx → Prop) := by
          rw [hIdx_card, Ordinal.type_toType]
        have hIio_lt : ∀ α : Idx, #(Iio α) < κ := fun α ↦ by
          simpa only [hIdx_card] using Cardinal.mk_Iio_lt α hinit
        have hIic_lt : ∀ α : Idx, #(Iic α) < κ := fun α ↦ by
          have hsub : Iic α ⊆ insert α (Iio α) := fun β hβ ↦ by
            rcases (mem_Iic.1 hβ).lt_or_eq with h | rfl
            · exact Or.inr h
            · exact Or.inl rfl
          calc
            #(Iic α) ≤ #(insert α (Iio α) : Set Idx) := Cardinal.mk_le_mk_of_subset hsub
            _ ≤ #(Iio α) + 1 := Cardinal.mk_insert_le
            _ ≤ max ℵ₀ #(Iio α) + max ℵ₀ #(Iio α) :=
              add_le_add (le_max_right _ _) (one_le_aleph0.trans (le_max_left _ _))
            _ = max ℵ₀ #(Iio α) := Cardinal.add_eq_self (le_max_left _ _)
            _ < κ := max_lt hκ_gt (hIio_lt α)
        obtain ⟨e⟩ := Cardinal.eq.1 (hIdx_card.trans hEqκ.symm)
        -- Build the closed chain `𝒰_seq : Idx → Set (Set X)` of subfamilies of size `< κ`.
        let stepClose : ∀ (𝒜 : Set (Set X)) (μ : Cardinal.{u}), Set (Set X) := fun 𝒜 μ ↦
          if h : 𝒜 ⊆ 𝒰 ∧ ℵ₀ ≤ μ ∧ #𝒜 ≤ μ then
            Classical.choose (alster_cbTop_close hUclop hpc h.1 h.2.1 h.2.2)
          else ∅
        let 𝒰_seq : Idx → Set (Set X) :=
          wellFounded_lt.fix fun α rec ↦
            stepClose ((⋃ β : Iio α, rec β.val β.property) ∪ {(e α).val}) (max ℵ₀ #(Iic α))
        have h𝒰_props : ∀ α : Idx,
            ((⋃ β : Iio α, 𝒰_seq β.val) ∪ {(e α).val}) ⊆ 𝒰_seq α ∧
            𝒰_seq α ⊆ 𝒰 ∧
            #(𝒰_seq α) ≤ max ℵ₀ #(Iic α) ∧
            ∀ (F : Finset (Set X)), (F : Set (Set X)) ⊆ 𝒰_seq α → F.Nonempty →
              (⋂ U ∈ F, U).Nonempty →
              ∀ x ∈ cbTop (⋂ U ∈ F, U), ∀ W ∈ 𝒰, x ∈ W → W ∈ 𝒰_seq α := by
          intro α
          induction α using WellFoundedLT.induction with
          | ind α ihα =>
            set base : Set (Set X) := (⋃ β : Iio α, 𝒰_seq β.val) ∪ {(e α).val}
            set μ : Cardinal.{u} := max ℵ₀ #(Iic α)
            have hbase_sub : base ⊆ 𝒰 :=
              union_subset (iUnion_subset fun β ↦ (ihα β.val β.property).2.1)
                (singleton_subset_iff.2 (e α).property)
            have hμ_ge : ℵ₀ ≤ μ := le_max_left _ _
            have hbase_card : #base ≤ μ := by
              have hU_le : #(⋃ β : Iio α, 𝒰_seq β.val) ≤ μ := by
                calc
                  #(⋃ β : Iio α, 𝒰_seq β.val)
                      ≤ Cardinal.sum (fun β : Iio α ↦ #(𝒰_seq β.val)) :=
                    Cardinal.mk_iUnion_le_sum_mk
                  _ ≤ Cardinal.sum (fun _ : Iio α ↦ μ) := Cardinal.sum_le_sum _ _ fun β ↦
                    (ihα β.val β.property).2.2.1.trans (max_le_max_left ℵ₀
                      (Cardinal.mk_le_mk_of_subset (Iic_subset_Iic.2 β.property.le)))
                  _ = #(Iio α) * μ := by simp
                  _ ≤ μ * μ := mul_le_mul'
                    ((Cardinal.mk_le_mk_of_subset Iio_subset_Iic_self).trans (le_max_right _ _))
                    le_rfl
                  _ = μ := Cardinal.mul_eq_self hμ_ge
              calc
                #base ≤ #(⋃ β : Iio α, 𝒰_seq β.val) + #({(e α).val} : Set (Set X)) :=
                  Cardinal.mk_union_le _ _
                _ ≤ μ + μ := add_le_add hU_le (by simpa using one_le_aleph0.trans hμ_ge)
                _ = μ := Cardinal.add_eq_self hμ_ge
            have hEq : 𝒰_seq α =
                Classical.choose (alster_cbTop_close hUclop hpc hbase_sub hμ_ge hbase_card) := by
              dsimp only [𝒰_seq]
              rw [WellFounded.fix_eq]
              dsimp only [stepClose]
              exact dite_eq_left_of_eq_true (eq_true ⟨hbase_sub, hμ_ge, hbase_card⟩)
            have hspec :=
              Classical.choose_spec (alster_cbTop_close hUclop hpc hbase_sub hμ_ge hbase_card)
            rwa [← hEq] at hspec
        have h𝒰_mono : Monotone 𝒰_seq := fun β α hle ↦ by
          rcases hle.lt_or_eq with hlt | rfl
          · exact (subset_iUnion (fun γ : Iio α ↦ 𝒰_seq γ.val) ⟨β, hlt⟩).trans
              (subset_union_left.trans (h𝒰_props α).1)
          · exact Subset.rfl
        let 𝒮 : Idx → Set (Set X) := fun α ↦ 𝒰_seq α \ ⋃ β : Iio α, 𝒰_seq β.val
        have h𝒮_ex : ∀ α : Idx, ∃ 𝒱α : Set (Set X),
            (∀ V ∈ 𝒱α, IsClopen V ∧ ∃ U ∈ 𝒮 α, V ⊆ U) ∧
            (∀ x : X, {V ∈ 𝒱α | x ∈ V}.Finite) ∧
            ⋃₀ 𝒱α = ⋃₀ 𝒮 α := fun α ↦ by
          have hcard_lt : #(𝒮 α) < κ :=
            (Cardinal.mk_le_mk_of_subset sdiff_subset).trans_lt
              ((h𝒰_props α).2.2.1.trans_lt (max_lt hκ_gt (hIic_lt α)))
          have h𝒮_sub : 𝒮 α ⊆ 𝒰 := sdiff_subset.trans (h𝒰_props α).2.1
          exact ih (#(𝒮 α)) hcard_lt (𝒮 α) le_rfl (fun U hU ↦ hUclop U (h𝒮_sub hU))
            (fun x ↦ (hpc x).mono (show {U ∈ 𝒮 α | x ∈ U} ⊆ {U ∈ 𝒰 | x ∈ U} from
              fun U hU ↦ ⟨h𝒮_sub hU.1, hU.2⟩))
        choose 𝒱_seq h𝒱_ref h𝒱_pf h𝒱_un using h𝒮_ex
        let 𝒱 : Set (Set X) := ⋃ α : Idx, 𝒱_seq α
        refine ⟨𝒱, ?_, ?_, ?_⟩
        · intro V hV
          rcases mem_iUnion.1 hV with ⟨α, hVα⟩
          obtain ⟨hVclop, U, hU𝒮, hVU⟩ := h𝒱_ref α V hVα
          exact ⟨hVclop, U, (h𝒰_props α).2.1 hU𝒮.1, hVU⟩
        · intro x
          let Sx : Set Idx := {α : Idx | ∃ V ∈ 𝒱_seq α, x ∈ V}
          have hSx_fin : Sx.Finite := by
            by_contra hinf
            obtain ⟨α, hα_mono, hα_mem⟩ := exists_strictMono_nat_of_infinite hinf
            have hpickW : ∀ n : ℕ, ∃ W ∈ 𝒮 (α n), x ∈ W := fun n ↦ by
              rcases hα_mem n with ⟨V, hVα, hxV⟩
              obtain ⟨_, W, hW𝒮, hVW⟩ := h𝒱_ref (α n) V hVα
              exact ⟨W, hW𝒮, hVW hxV⟩
            choose W hW𝒮 hxW using hpickW
            let K : ℕ → Set X := fun n ↦ ⋂ k ∈ Finset.range (n + 1), W k
            have hKcl : ∀ n : ℕ, IsClosed (K n) := fun n ↦
              isClosed_biInter fun k _ ↦
                (hUclop (W k) ((h𝒰_props (α k)).2.1 (hW𝒮 k).1)).isClosed
            have hKne : ∀ n : ℕ, (K n).Nonempty := fun n ↦
              ⟨x, mem_iInter₂.2 fun k _ ↦ hxW k⟩
            have hdec : ∀ n : ℕ, cbHeight (K (n + 1)) < cbHeight (K n) := by
              intro n
              have hsub : K (n + 1) ⊆ K n := fun y hy ↦
                mem_iInter₂.2 fun k hk ↦
                  mem_iInter₂.1 hy k
                    (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
              refine cbHeight_lt_of_disjoint_cbTop (hKcl n) (hKne n) (hKcl (n + 1)) (hKne (n + 1))
                hsub ?_
              rw [disjoint_left]
              intro y hyK1 hyTop
              have hyWn1 : y ∈ W (n + 1) :=
                mem_iInter₂.1 hyK1 (n + 1) (Finset.mem_range.2 (Nat.lt_succ_self _))
              let F : Finset (Set X) := (Finset.range (n + 1)).image W
              have hFsub : (F : Set (Set X)) ⊆ 𝒰_seq (α n) := by
                rintro _ h
                rcases Finset.mem_image.1 (Finset.mem_coe.1 h) with ⟨k, hk, rfl⟩
                have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                exact h𝒰_mono (hα_mono.monotone hkn) (hW𝒮 k).1
              have hFne : F.Nonempty :=
                ⟨W 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
              have hFeq : (⋂ U ∈ F, U) = K n := by
                ext z
                simp only [F, K, mem_iInter, Finset.mem_image]
                constructor
                · intro h k hk
                  exact h (W k) ⟨k, hk, rfl⟩
                · rintro h _ ⟨k, hk, rfl⟩
                  exact h k hk
              have hWn1_in : W (n + 1) ∈ 𝒰_seq (α n) :=
                (h𝒰_props (α n)).2.2.2 F hFsub hFne (hFeq.symm ▸ hKne n) y (hFeq.symm ▸ hyTop)
                  (W (n + 1)) ((h𝒰_props (α (n + 1))).2.1 (hW𝒮 (n + 1)).1) hyWn1
              exact (hW𝒮 (n + 1)).2 (mem_iUnion.2 ⟨⟨α n, hα_mono (Nat.lt_succ_self n)⟩, hWn1_in⟩)
            let vals : Set Ordinal.{u} := range fun n : ℕ ↦ cbHeight (K n)
            have hne_vals : vals.Nonempty := ⟨cbHeight (K 0), 0, rfl⟩
            obtain ⟨n₀, hn₀⟩ := wellFounded_lt.min_mem vals hne_vals
            have hlt_min : cbHeight (K (n₀ + 1)) < wellFounded_lt.min vals hne_vals :=
              hn₀ ▸ hdec n₀
            exact wellFounded_lt.not_lt_min vals ⟨n₀ + 1, rfl⟩ hlt_min
          have hsub : {V ∈ 𝒱 | x ∈ V} ⊆ ⋃ α ∈ Sx, {V ∈ 𝒱_seq α | x ∈ V} := by
            intro V ⟨hV𝒱, hxV⟩
            rcases mem_iUnion.1 hV𝒱 with ⟨α, hVα⟩
            exact mem_iUnion₂.2 ⟨α, ⟨V, hVα, hxV⟩, hVα, hxV⟩
          exact (hSx_fin.biUnion fun α _ ↦ h𝒱_pf α x).subset hsub
        · ext x
          simp only [mem_sUnion, 𝒱, mem_iUnion]
          constructor
          · rintro ⟨V, ⟨α, hVα⟩, hxV⟩
            have hxS : x ∈ ⋃₀ 𝒮 α := (h𝒱_un α) ▸ mem_sUnion.2 ⟨V, hVα, hxV⟩
            rcases mem_sUnion.1 hxS with ⟨U, hU𝒮, hxU⟩
            exact ⟨U, (h𝒰_props α).2.1 hU𝒮.1, hxU⟩
          · rintro ⟨U, hU𝒰, hxU⟩
            have hex : ∃ α : Idx, U ∈ 𝒰_seq α := by
              let α := e.symm ⟨U, hU𝒰⟩
              refine ⟨α, (h𝒰_props α).1 (Or.inr ?_)⟩
              have hEq : (e α).val = U := congrArg Subtype.val (e.apply_symm_apply ⟨U, hU𝒰⟩)
              exact mem_singleton_iff.2 hEq.symm
            let α₀ : Idx := wellFounded_lt.min {α : Idx | U ∈ 𝒰_seq α} hex
            have hUα₀ : U ∈ 𝒰_seq α₀ := wellFounded_lt.min_mem {α : Idx | U ∈ 𝒰_seq α} hex
            have hU𝒮 : U ∈ 𝒮 α₀ := ⟨hUα₀, fun hmem ↦ by
              rcases mem_iUnion.1 hmem with ⟨β, hUβ⟩
              exact wellFounded_lt.not_lt_min {α : Idx | U ∈ 𝒰_seq α} hUβ β.property⟩
            have hxV : x ∈ ⋃₀ 𝒱_seq α₀ := (h𝒱_un α₀).symm ▸ mem_sUnion.2 ⟨U, hU𝒮, hxU⟩
            rcases mem_sUnion.1 hxV with ⟨V, hVα₀, hxV'⟩
            exact ⟨V, ⟨α₀, hVα₀⟩, hxV'⟩

/-- A compact Hausdorff space covered (up to at most one point) by a point-finite family of clopen
Eberlein compact subsets is Eberlein compact. -/
private theorem eberleinCompact_of_pointFinite_clopen_cover [CompactSpace X] [T2Space X]
    {𝒱 : Set (Set X)} (hVclop : ∀ V ∈ 𝒱, IsClopen V)
    (hVeb : ∀ V : 𝒱, EberleinCompactSpace V.val)
    (hpf : ∀ x : X, {V ∈ 𝒱 | x ∈ V}.Finite)
    (hcompl : ((⋃₀ 𝒱)ᶜ : Set X).Subsingleton) :
    EberleinCompactSpace X := ⟨by
  classical
  have hpack : ∀ V : 𝒱, ∃ (Γ : Type u) (f : V.val → (Γ → ℝ)), IsEmbedding f ∧
      ∀ (y : V.val) (ε : ℝ), 0 < ε → {γ : Γ | ε ≤ |f y γ|}.Finite :=
    fun V ↦ (hVeb V).out.2.2
  choose Γ f hf_emb hf_c0 using hpack
  let Δ : Type u := Σ V : 𝒱, Option (Γ V)
  let e : X → (Δ → ℝ) := fun x d ↦
    if hx : x ∈ d.1.val then
      match d.2 with
      | none => 1
      | some γ => f d.1 ⟨x, hx⟩ γ
    else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun ⟨V, opt⟩ ↦ ?_
    have hVopen : IsOpen V.val := (hVclop V.val V.property).isOpen
    have hVclosed : IsClosed V.val := (hVclop V.val V.property).isClosed
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxV : x ∈ V.val
    · have hnhd : V.val ∈ 𝓝 x := hVopen.mem_nhds hxV
      cases opt with
      | none =>
        have hev : (fun y : X ↦ e y ⟨V, none⟩) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset hnhd fun y hy ↦ by simp [e, hy]
        exact continuousAt_const.congr hev.symm
      | some γ =>
        have hcontOn : ContinuousOn (fun y : X ↦ e y ⟨V, some γ⟩) V.val := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hEq : V.val.domRestrict (fun y : X ↦ e y ⟨V, some γ⟩) =
              fun y : V.val ↦ f V y γ := by
            funext y
            simp [Set.domRestrict, e, y.property]
          rw [hEq]
          exact (continuous_apply γ).comp (hf_emb V).continuous
        exact hcontOn.continuousAt hnhd
    · have hnhd : V.valᶜ ∈ 𝓝 x := hVclosed.isOpen_compl.mem_nhds hxV
      have hev : (fun y : X ↦ e y ⟨V, opt⟩) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhd fun y hy ↦ by
          have hy' : y ∉ V.val := hy
          simp [e, hy']
      exact continuousAt_const.congr hev.symm
  have he_inj : Injective e := by
    intro x y hEq
    by_cases hx : x ∈ ⋃₀ 𝒱
    · rcases mem_sUnion.1 hx with ⟨V, hV𝒱, hxV⟩
      have hyV : y ∈ V := by
        by_contra hyV
        have h0 := congrFun hEq ⟨⟨V, hV𝒱⟩, none⟩
        simp only [e, hxV, hyV, ↓reduceDIte] at h0
        exact one_ne_zero h0
      have hsub : f ⟨V, hV𝒱⟩ ⟨x, hxV⟩ = f ⟨V, hV𝒱⟩ ⟨y, hyV⟩ := by
        funext γ
        have h0 := congrFun hEq ⟨⟨V, hV𝒱⟩, some γ⟩
        simpa only [e, hxV, hyV, ↓reduceDIte] using h0
      exact congrArg Subtype.val ((hf_emb ⟨V, hV𝒱⟩).injective hsub)
    · by_cases hy : y ∈ ⋃₀ 𝒱
      · rcases mem_sUnion.1 hy with ⟨V, hV𝒱, hyV⟩
        have hxV : x ∉ V := fun h ↦ hx (mem_sUnion.2 ⟨V, hV𝒱, h⟩)
        have h0 := congrFun hEq ⟨⟨V, hV𝒱⟩, none⟩
        simp only [e, hxV, hyV, ↓reduceDIte] at h0
        exact False.elim (zero_ne_one h0)
      · exact hcompl hx hy
  refine ⟨inferInstance, inferInstance, Δ, e, (he_cont.isClosedEmbedding he_inj).isEmbedding,
    fun x ε hε ↦ ?_⟩
  let F : Set 𝒱 := {V : 𝒱 | x ∈ V.val}
  have hFfin : F.Finite := by
    have hEq : F = Subtype.val ⁻¹' {U ∈ 𝒱 | x ∈ U} := by
      ext V; simp [F]
    rw [hEq]
    exact (hpf x).preimage Subtype.val_injective.injOn
  have : Finite F := hFfin.to_subtype
  have hsub : {d : Δ | ε ≤ |e x d|} ⊆
      ⋃ V : F, (Sigma.mk V.val ''
        ({none} ∪ Option.some '' {γ : Γ V.val | ε ≤ |f V.val ⟨x, V.property⟩ γ|})) := by
    intro ⟨V, opt⟩ hd
    have hxV : x ∈ V.val := by
      by_contra hnot
      have h0 : e x ⟨V, opt⟩ = 0 := by simp [e, hnot]
      have hge : ε ≤ |e x ⟨V, opt⟩| := hd
      rw [h0, abs_zero] at hge
      linarith
    refine mem_iUnion.2 ⟨⟨V, hxV⟩, opt, ?_, rfl⟩
    cases opt with
    | none => exact Or.inl rfl
    | some γ =>
      right
      refine ⟨γ, ?_, rfl⟩
      have hge : ε ≤ |e x ⟨V, some γ⟩| := hd
      exact show ε ≤ |f V ⟨x, hxV⟩ γ| from by simpa only [e, hxV, ↓reduceDIte] using hge
  exact (Set.finite_iUnion fun V : F ↦
    ((finite_singleton none).union ((hf_c0 V.val ⟨x, V.property⟩ ε hε).image Option.some)).image
      (Sigma.mk V.val)).subset hsub⟩

/-- Closed subspaces of Eberlein compact spaces are Eberlein compact. -/
private theorem eberleinCompact_of_isClosed {Y : Type u} [TopologicalSpace Y]
    [hE : EberleinCompactSpace Y] {K : Set Y} (hK : IsClosed K) : EberleinCompactSpace K := ⟨by
  rcases hE.out with ⟨hComp, hT2, Γ, e, he, hc0⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  exact ⟨inferInstance, inferInstance, Γ, e ∘ Subtype.val, he.comp IsEmbedding.subtypeVal,
    fun x ε hε ↦ hc0 x.val ε hε⟩⟩

/-- **Alster's theorem (1979)**: every scattered Corson compact space is Eberlein compact. -/
theorem corsonCompact_scattered_eberleinCompact [hC : CorsonCompactSpace X]
    [hS : ScatteredSpace X] : EberleinCompactSpace X := by
  classical
  have hComp : CompactSpace X := hC.out.1
  have hT2 : T2Space X := hC.out.2.1
  have : TotallyDisconnectedSpace X := ScatteredSpace.totallyDisconnectedSpace
  have : ZeroDimensionalSpace X := SigmaCompactSeparation.zeroDimensionalSpace_of_sigmaCompactSpace
  let E : Set X := {x : X | ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ EberleinCompactSpace U}
  have hEo : IsOpen E := isOpen_iff_forall_mem_open.2 fun x ⟨U, hUclop, hxU, hUEb⟩ ↦
    ⟨U, fun y hyU ↦ ⟨U, hUclop, hyU, hUEb⟩, hUclop.isOpen, hxU⟩
  have hEuniv : E = Set.univ := by
    by_contra hne
    let F : Set X := Eᶜ
    have hFne : F.Nonempty := nonempty_compl.2 hne
    obtain ⟨x₀, hx₀F, O₀, hO₀nhds, hO₀sub⟩ := (scatteredSpace_iff_exists_isolated.1 hS) F hFne
    obtain ⟨O, hOO₀, hOo, hx₀O⟩ := mem_nhds_iff.1 hO₀nhds
    obtain ⟨K, hKclop, hx₀K, hKO⟩ := exists_isClopen_mem_of_isOpen hOo hx₀O
    have hKF : ∀ y ∈ K, y ≠ x₀ → y ∈ E := fun y hyK hyx₀ ↦ by
      by_contra hyE
      exact hyx₀ (mem_singleton_iff.1 (hO₀sub ⟨hOO₀ (hKO hyK), hyE⟩))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKclop.isClosed.isCompact
    have : ScatteredSpace K := scatteredSpace_iff_exists_isolated.2 fun A hAne ↦ by
      obtain ⟨z, ⟨y, hyA, rfl⟩, U, hUnhds, hUsub⟩ :=
        (scatteredSpace_iff_exists_isolated.1 hS) (Subtype.val '' A) (hAne.image Subtype.val)
      refine ⟨y, hyA, Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hUnhds,
        fun y' ⟨hy'U, hy'A⟩ ↦ ?_⟩
      exact mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1
        (hUsub ⟨hy'U, mem_image_of_mem Subtype.val hy'A⟩)))
    have : ZeroDimensionalSpace K := zeroDimensionalSpace_of_isInducing IsInducing.subtypeVal
    rcases hC.out with ⟨_, _, Γ, e, he, hsupp⟩
    let x₀K : K := ⟨x₀, hx₀K⟩
    let g : K → (Γ → ℝ) := fun y γ ↦ e y.val γ - e x₀ γ
    have hg_cont : Continuous g :=
      continuous_pi fun γ ↦ (((continuous_apply γ).comp he.continuous).comp
        continuous_subtype_val).sub continuous_const
    have hg_inj : Injective g := fun y₁ y₂ hEq ↦ Subtype.ext <| he.injective <| funext fun γ ↦ by
      have h0 := congrFun hEq γ
      dsimp only [g] at h0
      linarith
    have hgsupp : ∀ y : K, {γ : Γ | g y γ ≠ 0}.Countable := fun y ↦
      ((hsupp y.val).union (hsupp x₀)).mono fun γ hγ ↦ by
        by_contra hnot
        rcases not_or.1 hnot with ⟨h1, h2⟩
        rw [mem_ofPred_eq, not_not] at h1 h2
        exact hγ (by simp [g, h1, h2])
    -- For each `(γ, n)`, build a clopen Eberlein compact `W (γ, n) ⊆ {y : K | g y γ ≠ 0}`
    -- covering `{y : K | 1 / (n + 1) ≤ |g y γ|}`.
    have hWex : ∀ p : Γ × ℕ, ∃ W : Set K, IsClopen W ∧ EberleinCompactSpace W ∧
        {y : K | 1 / ((p.2 : ℝ) + 1) ≤ |g y p.1|} ⊆ W ∧ W ⊆ {y : K | g y p.1 ≠ 0} := by
      intro ⟨γ, n⟩
      let C : Set K := {y : K | 1 / ((n : ℝ) + 1) ≤ |g y γ|}
      let Oγ : Set K := {y : K | g y γ ≠ 0}
      have hCc : IsClosed C :=
        isClosed_le continuous_const (continuous_abs.comp ((continuous_apply γ).comp hg_cont))
      have hOγo : IsOpen Oγ := isOpen_ne_fun ((continuous_apply γ).comp hg_cont) continuous_const
      have hCOγ : C ⊆ Oγ := fun y hyC h0 ↦ by
        have hge : 1 / ((n : ℝ) + 1) ≤ |g y γ| := hyC
        rw [h0, abs_zero] at hge
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.2 (Nat.cast_add_one_pos n)
        linarith
      have hloc : ∀ y : C, ∃ V : Set K, IsClopen V ∧ y.val ∈ V ∧ V ⊆ Oγ ∧
          EberleinCompactSpace V := fun y ↦ by
        have hyne : y.val.val ≠ x₀ := fun h ↦ by
          have : g y.val γ = 0 := by simp [g, h]
          exact hCOγ y.property this
        obtain ⟨U, hUclop, hyU, hUEb⟩ := hKF y.val.val y.val.property hyne
        let U' : Set K := Subtype.val ⁻¹' U
        have hU'clop : IsClopen U' := hUclop.preimage continuous_subtype_val
        obtain ⟨V, hVclop, hyV, hVsub⟩ := exists_isClopen_mem_of_isOpen (hOγo.inter hU'clop.isOpen)
          ⟨hCOγ y.property, hyU⟩
        have hVEb : EberleinCompactSpace V := by
          have hsubU : Subtype.val '' V ⊆ U := by
            rintro _ ⟨z, hzV, rfl⟩; exact (hVsub hzV).2
          have hVc : IsCompact V := hVclop.isClosed.isCompact
          let incl : V → U := fun z ↦ ⟨z.val.val, (hVsub z.property).2⟩
          have hincl_cont : Continuous incl :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          have hincl_inj : Injective incl := fun z₁ z₂ h ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → X) h))
          have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
          have hincl_emb : IsEmbedding incl := (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
          rcases hUEb.out with ⟨_, _, Δ, eU, heU, hc0U⟩
          exact ⟨inferInstance, inferInstance, Δ, eU ∘ incl, heU.comp hincl_emb,
            fun z ε hε ↦ hc0U (incl z) ε hε⟩
        exact ⟨V, hVclop, hyV, hVsub.trans inter_subset_left, hVEb⟩
      choose V hVclop hyV hVOγ hVEb using hloc
      obtain ⟨t, ht⟩ := hCc.isCompact.elim_finite_subcover V (fun y ↦ (hVclop y).isOpen)
        (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩)
      let W : Set K := ⋃ y ∈ t, V y
      have hWclop : IsClopen W :=
        ⟨isClosed_biUnion_finset fun y _ ↦ (hVclop y).isClosed,
          isOpen_biUnion fun y _ ↦ (hVclop y).isOpen⟩
      have hWEb : EberleinCompactSpace W := by
        have : CompactSpace W := isCompact_iff_compactSpace.1 hWclop.isClosed.isCompact
        let 𝒱w : Set (Set W) := (fun y : C ↦ (Subtype.val : W → K) ⁻¹' V y) '' (t : Set C)
        refine eberleinCompact_of_pointFinite_clopen_cover (𝒱 := 𝒱w) ?_ ?_ ?_ ?_
        · rintro _ ⟨y, _, rfl⟩
          exact (hVclop y).preimage continuous_subtype_val
        · rintro ⟨_, y, hyt, rfl⟩
          have hsub : V y ⊆ W := subset_biUnion_of_mem hyt
          let eVW : ((Subtype.val : W → K) ⁻¹' V y) ≃ₜ V y :=
            { toFun := fun z ↦ ⟨z.val.val, z.property⟩
              invFun := fun z ↦ ⟨⟨z.val, hsub z.property⟩, z.property⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
          exact (Homeomorph.eberleinCompactSpace_iff eVW).2 (hVEb y)
        · intro _
          exact (t.finite_toSet.image _).subset fun _ h ↦ h.1
        · have hun : ⋃₀ 𝒱w = Set.univ := by
            ext ⟨z, hzW⟩
            simp only [mem_sUnion, 𝒱w, mem_image, Finset.mem_coe, mem_univ, iff_true]
            rcases mem_iUnion₂.1 hzW with ⟨y, hyt, hzV⟩
            exact ⟨_, ⟨y, hyt, rfl⟩, hzV⟩
          rw [hun, compl_univ]
          exact subsingleton_empty
      exact ⟨W, hWclop, hWEb, ht, iUnion₂_subset fun y _ ↦ hVOγ y⟩
    choose W hWclop hWEb hCsubW hWsubO using hWex
    let 𝒰 : Set (Set K) := range W
    have h𝒰_pc : ∀ y : K, {U ∈ 𝒰 | y ∈ U}.Countable := fun y ↦ by
      let S : Set (Γ × ℕ) := {γ : Γ | g y γ ≠ 0} ×ˢ Set.univ
      have hSc : S.Countable := (hgsupp y).prod countable_univ
      have hsub : {U ∈ 𝒰 | y ∈ U} ⊆ W '' S := by
        rintro _ ⟨⟨⟨γ, n⟩, rfl⟩, hyW⟩
        exact ⟨(γ, n), ⟨hWsubO (γ, n) hyW, trivial⟩, rfl⟩
      exact (hSc.image W).mono hsub
    obtain ⟨𝒱, h𝒱ref, h𝒱pf, h𝒱un⟩ :=
      alster_pointFinite_refinement (#𝒰) 𝒰 le_rfl
        (by rintro _ ⟨p, rfl⟩; exact hWclop p) h𝒰_pc
    have hKEb : EberleinCompactSpace K := by
      refine eberleinCompact_of_pointFinite_clopen_cover (𝒱 := 𝒱)
        (fun V hV ↦ (h𝒱ref V hV).1) ?_ h𝒱pf ?_
      · intro V
        obtain ⟨hVclop, U, ⟨p, rfl⟩, hVW⟩ := h𝒱ref V.val V.property
        have hVcomp : CompactSpace V.val := isCompact_iff_compactSpace.1 hVclop.isClosed.isCompact
        let incl : V.val → W p := fun z ↦ ⟨z.val, hVW z.property⟩
        have hincl_cont : Continuous incl :=
          continuous_subtype_val.subtype_mk fun z ↦ hVW z.property
        have hincl_emb : IsEmbedding incl :=
          (hincl_cont.isClosedEmbedding fun z₁ z₂ h ↦
            Subtype.ext (congrArg (Subtype.val : W p → K) h)).isEmbedding
        rcases (hWEb p).out with ⟨_, _, Δ, eW, heW, hc0W⟩
        exact ⟨hVcomp, inferInstance, Δ, eW ∘ incl, heW.comp hincl_emb,
          fun z ε hε ↦ hc0W (incl z) ε hε⟩
      · intro y₁ hy₁ y₂ hy₂
        have hy_eq : ∀ y : K, y ∈ (⋃₀ 𝒱)ᶜ → y = x₀K := fun y hy ↦ by
          by_contra hne
          have hgne : g y ≠ g x₀K := fun h ↦ hne (hg_inj h)
          obtain ⟨γ, hγ⟩ := Function.ne_iff.1 hgne
          have hgy0 : g y γ ≠ 0 := by simpa [g, x₀K] using hγ
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hgy0)
          have hyW : y ∈ W (γ, n) := hCsubW (γ, n) (le_of_lt hn)
          have hyU : y ∈ ⋃₀ 𝒰 := mem_sUnion.2 ⟨W (γ, n), ⟨(γ, n), rfl⟩, hyW⟩
          rw [← h𝒱un] at hyU
          exact hy hyU
        exact (hy_eq y₁ hy₁).trans (hy_eq y₂ hy₂).symm
    exact hx₀F ⟨K, hKclop, hx₀K, hKEb⟩
  -- Now `E = univ`, so compactness yields a finite clopen Eberlein cover of `X`.
  have hcov : ∀ x : X, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ EberleinCompactSpace U :=
    fun x ↦ show x ∈ E from hEuniv ▸ mem_univ x
  choose U hUclop hxU hUEb using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hUclop x).isOpen)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩)
  let 𝒱 : Set (Set X) := U '' (t : Set X)
  refine eberleinCompact_of_pointFinite_clopen_cover (𝒱 := 𝒱) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, _, rfl⟩; exact hUclop x
  · rintro ⟨_, x, _, rfl⟩; exact hUEb x
  · intro _; exact (t.finite_toSet.image U).subset fun _ h ↦ h.1
  · have hun : ⋃₀ 𝒱 = Set.univ := by
      ext x
      simp only [mem_sUnion, 𝒱, mem_image, Finset.mem_coe, mem_univ, iff_true]
      rcases mem_iUnion₂.1 (ht (mem_univ x)) with ⟨y, hyt, hxy⟩
      exact ⟨U y, ⟨y, hyt, rfl⟩, hxy⟩
    rw [hun, compl_univ]
    exact subsingleton_empty

end AlsterScatteredEberlein

/-! ### 6. Šapirovskii's theorems on countably tight and Fréchet–Urysohn ccc compacta -/

section ShapirovskiiCountablyTightCCC

variable {X : Type u} [TopologicalSpace X]

/-- A subset `H ⊆ X` is a regularly nested closed `G_δ` set if `H = ⋂ n, V n` for open sets `V n`
with `closure (V (n + 1)) ⊆ V n` for every `n : ℕ`. -/
private def IsClosedGDelta (H : Set X) : Prop :=
  IsClosed H ∧ ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧
    (∀ n, closure (V (n + 1)) ⊆ V n) ∧ H = ⋂ n, V n

private theorem isClosedGDelta_biInter_finset {ι : Type*} (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i ∈ s, IsClosedGDelta (f i)) : IsClosedGDelta (⋂ i ∈ s, f i) := by
  classical
  refine ⟨isClosed_biInter fun i hi ↦ (hf i hi).1, ?_⟩
  have hpick : ∀ i : s, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧
      (∀ n, closure (V (n + 1)) ⊆ V n) ∧ f i.val = ⋂ n, V n :=
    fun i ↦ (hf i.val i.property).2
  choose V hVo hVcl hVeq using hpick
  refine ⟨fun n ↦ ⋂ i : s, V i n, fun n ↦ isOpen_iInter_of_finite fun i ↦ hVo i n,
    fun n ↦ subset_iInter fun i ↦ (closure_mono (iInter_subset _ i)).trans (hVcl i n), ?_⟩
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx n i
    have hfi : x ∈ f i.val := hx i.val i.property
    rw [hVeq i] at hfi
    exact mem_iInter.1 hfi n
  · intro hx i hi
    rw [hVeq ⟨i, hi⟩]
    exact mem_iInter.2 fun n ↦ hx n ⟨i, hi⟩

/-- In a compact Hausdorff space, a point `p` and the complement of an open neighbourhood `R` of `p`
can be separated by disjoint regularly nested closed `G_δ` sets. -/
private theorem exists_disjoint_closedGDelta [CompactSpace X] [T2Space X]
    {p : X} {R : Set X} (hRo : IsOpen R) (hpR : p ∈ R) :
    ∃ A B : Set X, IsClosedGDelta A ∧ IsClosedGDelta B ∧ p ∈ A ∧ Rᶜ ⊆ B ∧ Disjoint A B := by
  have hdisj : Disjoint ({p} : Set X) Rᶜ := by
    rw [disjoint_left]
    intro x hxp hxR
    exact hxR (mem_singleton_iff.1 hxp ▸ hpR)
  obtain ⟨g, hg0, hg1, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton hRo.isClosed_compl hdisj
  let A : Set X := {x : X | g x = 0}
  let B : Set X := {x : X | g x = 1}
  have hlt_inv : ∀ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    apply one_div_lt_one_div_of_lt (Nat.cast_add_one_pos n)
    push_cast
    linarith
  have hA : IsClosedGDelta A := by
    refine ⟨isClosed_eq g.continuous continuous_const,
      fun n ↦ {x : X | |g x| < 1 / ((n : ℝ) + 1)},
      fun n ↦ isOpen_lt (continuous_abs.comp g.continuous) continuous_const,
      fun n ↦ ?_, ?_⟩
    · refine (closure_minimal (fun x hx ↦ le_of_lt hx)
        (isClosed_le (continuous_abs.comp g.continuous) continuous_const)).trans fun x hx ↦ ?_
      exact lt_of_le_of_lt hx (hlt_inv n)
    · ext x
      simp only [A, mem_ofPred_eq, mem_iInter]
      constructor
      · intro hx n
        rw [hx, abs_zero]
        exact one_div_pos.2 (Nat.cast_add_one_pos n)
      · intro hx
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
        exact not_lt_of_gt (hx n) hn
  have hB : IsClosedGDelta B := by
    refine ⟨isClosed_eq g.continuous continuous_const,
      fun n ↦ {x : X | |g x - 1| < 1 / ((n : ℝ) + 1)},
      fun n ↦ isOpen_lt (continuous_abs.comp (g.continuous.sub continuous_const)) continuous_const,
      fun n ↦ ?_, ?_⟩
    · refine (closure_minimal (fun x hx ↦ le_of_lt hx)
        (isClosed_le (continuous_abs.comp (g.continuous.sub continuous_const))
          continuous_const)).trans fun x hx ↦ ?_
      exact lt_of_le_of_lt hx (hlt_inv n)
    · ext x
      simp only [B, mem_ofPred_eq, mem_iInter]
      constructor
      · intro hx n
        rw [hx, sub_self, abs_zero]
        exact one_div_pos.2 (Nat.cast_add_one_pos n)
      · intro hx
        by_contra hne
        have hsub : g x - 1 ≠ 0 := sub_ne_zero.2 hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hsub)
        exact not_lt_of_gt (hx n) hn
  refine ⟨A, B, hA, hB, hg0 rfl, fun x hx ↦ hg1 hx, ?_⟩
  rw [disjoint_left]
  intro x hxA hxB
  have h0 : g x = 0 := hxA
  have h1 : g x = 1 := hxB
  exact zero_ne_one (h0.symm.trans h1)

/-- Helper: in a compact space with no countable local `π`-base at `p`, every countable family of
nonempty closed `G_δ` sets avoids being trapped inside some open neighbourhood `R` of `p`. -/
private theorem exists_nhds_not_containing_closedGDelta [CompactSpace X]
    {p : X}
    (hno : ∀ ℬ : Set (Set X), ℬ.Countable → (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) →
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ P ∈ ℬ, ¬ P ⊆ U)
    {ℋ : Set (Set X)} (hℋc : ℋ.Countable) (hℋ : ∀ H ∈ ℋ, IsClosedGDelta H ∧ H.Nonempty) :
    ∃ R : Set X, IsOpen R ∧ p ∈ R ∧ ∀ H ∈ ℋ, (H \ R).Nonempty := by
  classical
  have hVex : ∀ H : ℋ, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧
      (∀ n, closure (V (n + 1)) ⊆ V n) ∧ H.val = ⋂ n, V n := fun H ↦ (hℋ H.val H.property).1.2
  choose V hVo hVcl hVeq using hVex
  have hVanti : ∀ (H : ℋ), Antitone (V H) := fun H ↦
    antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hVcl H n)
  let ℬ : Set (Set X) := ⋃ H : ℋ, range (V H)
  have hℬc : ℬ.Countable := by
    have : Countable ℋ := hℋc.to_subtype
    exact Set.countable_iUnion fun H ↦ countable_range (V H)
  have hℬopen : ∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty := by
    rintro P hP
    rcases mem_iUnion.1 hP with ⟨H, n, rfl⟩
    refine ⟨hVo H n, (hℋ H.val H.property).2.mono fun x hx ↦ ?_⟩
    rw [hVeq H] at hx
    exact mem_iInter.1 hx n
  obtain ⟨R, hRo, hpR, hRmiss⟩ := hno ℬ hℬc hℬopen
  refine ⟨R, hRo, hpR, fun H hHℋ ↦ ?_⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
  let Hs : ℋ := ⟨H, hHℋ⟩
  have hcov : Rᶜ ⊆ ⋃ n : ℕ, (closure (V Hs (n + 1)))ᶜ := by
    intro x hxRc
    by_contra hnot
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnot
    have hxH : x ∈ H := by
      change x ∈ Hs.val
      rw [hVeq Hs]
      exact mem_iInter.2 fun n ↦ hVcl Hs n (hnot n)
    exact hxRc (hemp hxH)
  obtain ⟨t, ht⟩ := hRo.isClosed_compl.isCompact.elim_finite_subcover
    (fun n ↦ (closure (V Hs (n + 1)))ᶜ) (fun n ↦ isClosed_closure.isOpen_compl) hcov
  let N : ℕ := t.sup id + 1
  have hsub : V Hs N ⊆ R := by
    intro x hxV
    by_contra hxRc
    rcases mem_iUnion₂.1 (ht hxRc) with ⟨n, hnt, hxnot⟩
    have hnle : n + 1 ≤ N := Nat.succ_le_succ (Finset.le_sup (f := id) hnt)
    exact hxnot (subset_closure (hVanti Hs hnle hxV))
  exact hRmiss (V Hs N) (mem_iUnion.2 ⟨Hs, N, rfl⟩) hsub

/-- **Arhangel'skii–Šapirovskii theorem**: in a compact Hausdorff countably tight space, every
point has a countable local `π`-base. -/
private theorem compact_t2_countablyTight_exists_countable_piBase
    [CompactSpace X] [T2Space X] [hct : CountablyTightSpace X] (p : X) :
    ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
      ∀ U : Set X, IsOpen U → p ∈ U → ∃ P ∈ ℬ, P ⊆ U := by
  classical
  by_contra hno
  push Not at hno
  let stepAB : ∀ (ℋ : Set (Set X)), Set X × Set X := fun ℋ ↦
    if h : ℋ.Countable ∧ ∀ H ∈ ℋ, IsClosedGDelta H ∧ H.Nonempty then
      let hR := exists_nhds_not_containing_closedGDelta hno h.1 h.2
      let hAB := exists_disjoint_closedGDelta (Classical.choose_spec hR).1
        (Classical.choose_spec hR).2.1
      (Classical.choose hAB, Classical.choose (Classical.choose_spec hAB))
    else (Set.univ, ∅)
  let finInter {α : OmegaOne} (prev : ∀ β < α, Set X × Set X)
      (F : Finset (Iio α × Bool)) : Set X :=
    ⋂ q ∈ F, if q.2 then (prev q.1.val q.1.property).2 else (prev q.1.val q.1.property).1
  let AB : OmegaOne → Set X × Set X :=
    wellFounded_lt.fix fun α rec ↦
      let ℋ : Set (Set X) :=
        {H : Set X | H.Nonempty ∧ ∃ F : Finset (Iio α × Bool), H = finInter rec F}
      stepAB ℋ
  let A : OmegaOne → Set X := fun α ↦ (AB α).1
  let B : OmegaOne → Set X := fun α ↦ (AB α).2
  have hAB_props : ∀ α : OmegaOne,
      IsClosedGDelta (A α) ∧ IsClosedGDelta (B α) ∧ p ∈ A α ∧ Disjoint (A α) (B α) ∧
      ∀ F : Finset (Iio α × Bool),
        (⋂ q ∈ F, if q.2 then B q.1.val else A q.1.val).Nonempty →
        ((⋂ q ∈ F, if q.2 then B q.1.val else A q.1.val) ∩ B α).Nonempty := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      let finF : Finset (Iio α × Bool) → Set X :=
        fun F ↦ ⋂ q ∈ F, if q.2 then B q.1.val else A q.1.val
      let ℋ : Set (Set X) := {H : Set X | H.Nonempty ∧ ∃ F : Finset (Iio α × Bool), H = finF F}
      have hℋc : ℋ.Countable := by
        have : Countable (Iio α) := (OmegaOne.countable_Iio α).to_subtype
        have : Countable (Finset (Iio α × Bool)) := inferInstance
        refine (countable_range finF).mono ?_
        rintro H ⟨_, F, hF⟩
        exact ⟨F, hF.symm⟩
      have hℋok : ∀ H ∈ ℋ, IsClosedGDelta H ∧ H.Nonempty := by
        rintro H ⟨hHne, F, rfl⟩
        refine ⟨isClosedGDelta_biInter_finset F _ fun q _ ↦ ?_, hHne⟩
        cases q.2 with
        | false => exact (ih q.1.val q.1.property).1
        | true => exact (ih q.1.val q.1.property).2.1
      have hABeq : AB α = stepAB ℋ := by
        dsimp only [AB]
        rw [WellFounded.fix_eq]
      have hR := exists_nhds_not_containing_closedGDelta hno hℋc hℋok
      have hRspec := Classical.choose_spec hR
      have hABex := exists_disjoint_closedGDelta hRspec.1 hRspec.2.1
      have hABspec := Classical.choose_spec (Classical.choose_spec hABex)
      have hstep : stepAB ℋ =
          (Classical.choose hABex, Classical.choose (Classical.choose_spec hABex)) := by
        dsimp only [stepAB]
        exact dite_eq_left_of_eq_true (eq_true ⟨hℋc, hℋok⟩)
      have hAeq : A α = Classical.choose hABex := by dsimp only [A]; rw [hABeq, hstep]
      have hBeq : B α = Classical.choose (Classical.choose_spec hABex) := by
        dsimp only [B]; rw [hABeq, hstep]
      rw [hAeq, hBeq]
      refine ⟨hABspec.1, hABspec.2.1, hABspec.2.2.1, hABspec.2.2.2.2, fun F hFne ↦ ?_⟩
      obtain ⟨z, hzF, hzR⟩ := hRspec.2.2 (finF F) ⟨hFne, F, rfl⟩
      exact ⟨z, hzF, hABspec.2.2.2.1 hzR⟩
  have hfin_ne : ∀ (α : OmegaOne) (FA FB : Finset OmegaOne),
      (∀ β ∈ FA, β ≤ α) → (∀ γ ∈ FB, α < γ) →
      ((⋂ β ∈ FA, A β) ∩ (⋂ γ ∈ FB, B γ)).Nonempty := by
    intro α FA FB
    induction FB using Finset.strongInduction with
    | H FB ih =>
      intro hFA hFB
      by_cases hFBe : FB = ∅
      · subst hFBe
        refine ⟨p, mem_iInter₂.2 fun β _ ↦ (hAB_props β).2.2.1, by simp⟩
      · have hFBne : FB.Nonempty := (Finset.nonempty_iff_ne_empty.symm).1 hFBe
        let γm : OmegaOne := FB.max' hFBne
        have hγm_mem : γm ∈ FB := Finset.max'_mem FB hFBne
        let FB' : Finset OmegaOne := FB.erase γm
        have hprev :=
          ih FB' (Finset.erase_ssubset hγm_mem) hFA fun γ hγ ↦ hFB γ (Finset.mem_of_mem_erase hγ)
        let F : Finset (Iio γm × Bool) :=
          (FA.attach.image fun β ↦
            (⟨β.val, lt_of_le_of_lt (hFA β.val β.property) (hFB γm hγm_mem)⟩, false)) ∪
          (FB'.attach.image fun γ ↦
            (⟨γ.val, lt_of_le_of_ne (Finset.le_max' FB γ.val (Finset.mem_of_mem_erase γ.property))
              (Finset.mem_erase.1 γ.property).1⟩, true))
        have hFeq : (⋂ q ∈ F, if q.2 then B q.1.val else A q.1.val) =
            (⋂ β ∈ FA, A β) ∩ (⋂ γ ∈ FB', B γ) := by
          ext z
          simp only [F, mem_iInter, mem_inter_iff, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and]
          constructor
          · intro h
            refine ⟨fun β hβ ↦ ?_, fun γ hγ ↦ ?_⟩
            · simpa using h _ (Or.inl ⟨⟨β, hβ⟩, rfl⟩)
            · simpa using h _ (Or.inr ⟨⟨γ, hγ⟩, rfl⟩)
          · rintro ⟨h1, h2⟩ q (⟨⟨β, hβ⟩, rfl⟩ | ⟨⟨γ, hγ⟩, rfl⟩)
            · simpa using h1 β hβ
            · simpa using h2 γ hγ
        obtain ⟨z, hzF, hzB⟩ := (hAB_props γm).2.2.2.2 F (hFeq.symm ▸ hprev)
        rw [hFeq] at hzF
        refine ⟨z, hzF.1, mem_iInter₂.2 fun γ hγ ↦ ?_⟩
        by_cases hEq : γ = γm
        · exact hEq ▸ hzB
        · exact mem_iInter₂.1 hzF.2 γ (Finset.mem_erase.2 ⟨hEq, hγ⟩)
  have hx_ex : ∀ α : OmegaOne,
      ∃ x : X, (∀ β ≤ α, x ∈ A β) ∧ ∀ γ > α, x ∈ B γ := by
    intro α
    let fam : (OmegaOne × Bool) → Set X := fun q ↦
      if q.2 then (if α < q.1 then B q.1 else Set.univ)
      else (if q.1 ≤ α then A q.1 else Set.univ)
    have hfam_cl : ∀ q, IsClosed (fam q) := fun q ↦ by
      dsimp only [fam]
      split_ifs
      · exact (hAB_props q.1).2.1.1
      · exact isClosed_univ
      · exact (hAB_props q.1).1.1
      · exact isClosed_univ
    let Kfin : Finset (OmegaOne × Bool) → Set X := fun t ↦ ⋂ q ∈ t, fam q
    have hKfin_cl : ∀ t, IsClosed (Kfin t) := fun t ↦ isClosed_biInter fun q _ ↦ hfam_cl q
    have hKfin_ne : ∀ t : Finset (OmegaOne × Bool), (Kfin t).Nonempty := by
      intro t
      let FA : Finset OmegaOne := (t.filter fun q ↦ !q.2 ∧ q.1 ≤ α).image Prod.fst
      let FB : Finset OmegaOne := (t.filter fun q ↦ q.2 ∧ α < q.1).image Prod.fst
      have hFA : ∀ β ∈ FA, β ≤ α := by
        intro β hβ
        rcases Finset.mem_image.1 hβ with ⟨q, hq, rfl⟩
        exact (Finset.mem_filter.1 hq).2.2
      have hFB : ∀ γ ∈ FB, α < γ := by
        intro γ hγ
        rcases Finset.mem_image.1 hγ with ⟨q, hq, rfl⟩
        exact (Finset.mem_filter.1 hq).2.2
      obtain ⟨z, hzA, hzB⟩ := hfin_ne α FA FB hFA hFB
      refine ⟨z, mem_iInter₂.2 fun q hqt ↦ ?_⟩
      dsimp only [fam]
      cases hq2 : q.2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle
        · exact mem_iInter₂.1 hzA q.1
            (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hqt, by simp [hq2], hle⟩, rfl⟩)
        · exact mem_univ z
      | true =>
        simp only [↓reduceIte]
        split_ifs with hlt
        · exact mem_iInter₂.1 hzB q.1
            (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hqt, hq2, hlt⟩, rfl⟩)
        · exact mem_univ z
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Kfin
      (fun t₁ t₂ ↦ ⟨t₁ ∪ t₂,
        fun z hz ↦ mem_iInter₂.2 fun q hq ↦ mem_iInter₂.1 hz q (Finset.mem_union_left _ hq),
        fun z hz ↦ mem_iInter₂.2 fun q hq ↦ mem_iInter₂.1 hz q (Finset.mem_union_right _ hq)⟩)
      hKfin_ne (fun t ↦ (hKfin_cl t).isCompact) hKfin_cl
    refine ⟨x, fun β hβα ↦ ?_, fun γ hαγ ↦ ?_⟩
    · have hmem : x ∈ fam (β, false) :=
        mem_iInter₂.1 (mem_iInter.1 hx {(β, false)}) (β, false) (Finset.mem_singleton_self _)
      simpa only [fam, Bool.false_eq_true, ↓reduceIte, hβα] using hmem
    · have hmem : x ∈ fam (γ, true) :=
        mem_iInter₂.1 (mem_iInter.1 hx {(γ, true)}) (γ, true) (Finset.mem_singleton_self _)
      simpa only [fam, ↓reduceIte, hαγ] using hmem
  choose x hxA hxB using hx_ex
  let K : OmegaOne → Set X := fun β ↦ closure {y : X | ∃ γ : OmegaOne, β ≤ γ ∧ y = x γ}
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun β₁ β₂ ↦ ⟨max β₁ β₂,
      closure_mono fun y ⟨γ, hγ, hy⟩ ↦ ⟨γ, le_trans (le_max_left _ _) hγ, hy⟩,
      closure_mono fun y ⟨γ, hγ, hy⟩ ↦ ⟨γ, le_trans (le_max_right _ _) hγ, hy⟩⟩)
    (fun β ↦ ⟨x β, subset_closure ⟨β, le_rfl, rfl⟩⟩)
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hq_cl : q ∈ closure (range x) := by
    let β₀ : OmegaOne := Classical.arbitrary OmegaOne
    refine closure_mono ?_ (mem_iInter.1 hq β₀)
    rintro y ⟨γ, _, hy⟩
    exact ⟨γ, hy.symm⟩
  obtain ⟨C, hCx, hCc, hqC⟩ := hct.out (range x) q hq_cl
  have hpre : ∀ c : C, ∃ α : OmegaOne, x α = c.val := fun c ↦ hCx c.property
  choose idx hidx using hpre
  have : Countable C := hCc.to_subtype
  obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range idx)
  obtain ⟨β, hβ⟩ := exists_gt m
  have hCsub : C ⊆ B β := by
    intro y hyC
    have hlt : idx ⟨y, hyC⟩ < β := lt_of_le_of_lt (hm ⟨⟨y, hyC⟩, rfl⟩) hβ
    have hy_eq : x (idx ⟨y, hyC⟩) = y := hidx ⟨y, hyC⟩
    rw [← hy_eq]
    exact hxB (idx ⟨y, hyC⟩) β hlt
  have hqB : q ∈ B β := closure_minimal hCsub (hAB_props β).2.1.1 hqC
  have hKsub : {y : X | ∃ γ : OmegaOne, β ≤ γ ∧ y = x γ} ⊆ A β := by
    rintro _ ⟨γ, hβγ, rfl⟩
    exact hxA γ β hβγ
  have hqA : q ∈ A β := closure_minimal hKsub (hAB_props β).1.1 (mem_iInter.1 hq β)
  exact (disjoint_left.1 (hAB_props β).2.2.2.1) hqA hqB

/-- In a ccc space, every union of open sets contains a countable subfamily with dense union. -/
private theorem ccc_exists_countable_dense_subfamily
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {𝒰 : Set (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) :
    ∃ 𝒞 ⊆ 𝒰, 𝒞.Countable ∧ ⋃₀ 𝒰 ⊆ closure (⋃₀ 𝒞) := by
  classical
  let Good : Set (Set X) := {V : Set X | IsOpen V ∧ V.Nonempty ∧ ∃ U ∈ 𝒰, V ⊆ U}
  obtain ⟨M, ⟨hMG, hMdisj⟩, hMmax⟩ :=
    zorn_subset {M : Set (Set X) | M ⊆ Good ∧ M.PairwiseDisjoint id} fun c hc hchain ↦ by
      refine ⟨⋃₀ c, ⟨sUnion_subset fun M hMc ↦ (hc hMc).1, ?_⟩,
        fun M hMc ↦ subset_sUnion_of_mem hMc⟩
      intro U₁ hU₁ U₂ hU₂ hne
      rcases mem_sUnion.1 hU₁ with ⟨M₁, hM₁c, hU₁M₁⟩
      rcases mem_sUnion.1 hU₂ with ⟨M₂, hM₂c, hU₂M₂⟩
      rcases hchain.total hM₁c hM₂c with h12 | h21
      · exact (hc hM₂c).2 (h12 hU₁M₁) hU₂M₂ hne
      · exact (hc hM₁c).2 hU₁M₁ (h21 hU₂M₂) hne
  have hMc : M.Countable := hccc M (fun V hVM ↦ ⟨(hMG hVM).1, (hMG hVM).2.1⟩) hMdisj
  have hpick : ∀ V : M, ∃ U ∈ 𝒰, V.val ⊆ U := fun V ↦ (hMG V.property).2.2
  choose Uof hUof𝒰 hVsubU using hpick
  let 𝒞 : Set (Set X) := range Uof
  have h𝒞c : 𝒞.Countable := by
    have : Countable M := hMc.to_subtype
    exact countable_range Uof
  refine ⟨𝒞, by rintro _ ⟨V, rfl⟩; exact hUof𝒰 V, h𝒞c, fun x hx ↦ ?_⟩
  rcases mem_sUnion.1 hx with ⟨U, hU𝒰, hxU⟩
  rw [mem_closure_iff]
  intro O hOo hxO
  by_contra hno
  let V : Set X := O ∩ U
  have hVgood : V ∈ Good := ⟨hOo.inter (h𝒰o U hU𝒰), ⟨x, hxO, hxU⟩, U, hU𝒰, inter_subset_right⟩
  have hdisj : ∀ W ∈ M, Disjoint V W := fun W hWM ↦ by
    rw [disjoint_left]
    intro y hyV hyW
    have hy𝒞 : y ∈ ⋃₀ 𝒞 := mem_sUnion.2 ⟨Uof ⟨W, hWM⟩, ⟨⟨W, hWM⟩, rfl⟩, hVsubU ⟨W, hWM⟩ hyW⟩
    exact hno ⟨y, hyV.1, hy𝒞⟩
  have hM' : insert V M ⊆ Good ∧ (insert V M).PairwiseDisjoint id := by
    refine ⟨insert_subset hVgood hMG, ?_⟩
    rw [pairwiseDisjoint_insert]
    exact ⟨hMdisj, fun W hWM _ ↦ hdisj W hWM⟩
  have hVM : V ∈ M := (hMmax hM' (subset_insert V M)) (mem_insert V M)
  have hx𝒞 : x ∈ ⋃₀ 𝒞 := mem_sUnion.2 ⟨Uof ⟨V, hVM⟩, ⟨⟨V, hVM⟩, rfl⟩, hVsubU ⟨V, hVM⟩ ⟨hxO, hxU⟩⟩
  exact hno ⟨x, hxO, hx𝒞⟩

/-- **Charlesworth–Šapirovskii density bound**: a regular ccc space in which every point has a
countable local `π`-base has a dense subset of cardinality at most `𝔠`. -/
private theorem regular_ccc_countablePiBase_exists_dense [RegularSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (hpi : ∀ p : X, ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
      ∀ U : Set X, IsOpen U → p ∈ U → ∃ P ∈ ℬ, P ⊆ U) :
    ∃ D : Set X, #D ≤ 𝔠 ∧ Dense D := by
  classical
  choose ℬ hℬc hℬo hℬbase using hpi
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hΩ₁ : Cardinal.lift.{u, 0} #OmegaOne ≤ (𝔠 : Cardinal.{u}) := by
    have h0 : #OmegaOne ≤ (𝔠 : Cardinal.{0}) := by
      have hmk : #OmegaOne = Cardinal.aleph 1 := by
        change #(ω₁ : Ordinal.{0}).ToType = _
        rw [Cardinal.mk_toType, Ordinal.card_omega]
      rw [hmk]
      exact Cardinal.aleph_one_le_continuum
    have h1 := Cardinal.lift_le.{u, 0}.2 h0
    rwa [Cardinal.lift_continuum] at h1
  let pickOut : Set X → Set X := fun W ↦
    if h : closure W ≠ Set.univ then {Classical.choose (nonempty_compl.2 h)} else ∅
  let stepA : Set X → Set X := fun S ↦
    let 𝒱 : Set (Set X) := ⋃ p ∈ S, ℬ p
    S ∪ ⋃ f : ULift.{u} ℕ → Option 𝒱,
      pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)
  let A : OmegaOne → Set X :=
    wellFounded_lt.fix fun α rec ↦ stepA (⋃ β : Iio α, rec β.val β.property)
  have hA_eq : ∀ α : OmegaOne, A α = stepA (⋃ β : Iio α, A β.val) := fun α ↦ by
    dsimp only [A]; rw [WellFounded.fix_eq]
  have hA_card : ∀ α : OmegaOne, #(A α) ≤ 𝔠 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hA_eq α]
      set S : Set X := ⋃ β : Iio α, A β.val
      have hIio : Cardinal.lift.{u, 0} #(Iio α) ≤ (ℵ₀ : Cardinal.{u}) := by
        have h0 : #(Iio α) ≤ (ℵ₀ : Cardinal.{0}) :=
          Cardinal.le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio α)
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 h0
      have hScard : #S ≤ 𝔠 := by
        let g : (Σ β : ULift.{u, 0} (Iio α), A β.down.val) → S :=
          fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
        have hsurj : Surjective g := by
          rintro ⟨x, hx⟩
          rcases mem_iUnion.1 hx with ⟨β, hβ⟩
          exact ⟨⟨ULift.up β, ⟨x, hβ⟩⟩, rfl⟩
        calc
          #S ≤ #(Σ β : ULift.{u, 0} (Iio α), A β.down.val) := Cardinal.mk_le_of_surjective hsurj
          _ = Cardinal.sum (fun β : ULift.{u, 0} (Iio α) ↦ #(A β.down.val)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} (Iio α) ↦ (𝔠 : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ fun β ↦ ih β.down.val β.down.property
          _ = Cardinal.lift.{u, 0} #(Iio α) * 𝔠 := by
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift]
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' (hIio.trans Cardinal.aleph0_lt_continuum.le) le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      set 𝒱 : Set (Set X) := ⋃ p ∈ S, ℬ p
      have h𝒱card : #𝒱 ≤ 𝔠 := by
        have hEq : 𝒱 = ⋃ p : S, ℬ p.val := by ext U; simp [𝒱]
        rw [hEq]
        calc
          #(⋃ p : S, ℬ p.val) ≤ Cardinal.sum (fun p : S ↦ #(ℬ p.val)) :=
            Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : S ↦ (ℵ₀ : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ fun p ↦ Cardinal.le_aleph0_iff_set_countable.2 (hℬc p.val)
          _ = #S * ℵ₀ := by simp
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' hScard Cardinal.aleph0_lt_continuum.le
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      have hOpt : #(Option 𝒱) ≤ 𝔠 := by
        rw [Cardinal.mk_option]
        calc
          #𝒱 + 1 ≤ 𝔠 + 𝔠 :=
            add_le_add h𝒱card (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
          _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
      have hFun : #(ULift.{u} ℕ → Option 𝒱) ≤ 𝔠 := by
        calc
          #(ULift.{u} ℕ → Option 𝒱) = #(Option 𝒱) ^ #(ULift.{u} ℕ) := by
            rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
          _ = #(Option 𝒱) ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
          _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hOpt
          _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
          _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
          _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
          _ = 𝔠 := Cardinal.two_power_aleph0
      have hpick_le : ∀ W : Set X, #(pickOut W) ≤ (1 : Cardinal.{u}) := fun W ↦ by
        dsimp only [pickOut]; split_ifs <;> simp
      calc
        #(stepA S) ≤ #S + #(⋃ f : ULift.{u} ℕ → Option 𝒱,
            pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)) :=
          Cardinal.mk_union_le _ _
        _ ≤ 𝔠 + Cardinal.sum (fun f : ULift.{u} ℕ → Option 𝒱 ↦
            #(pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅))) :=
          add_le_add hScard Cardinal.mk_iUnion_le_sum_mk
        _ ≤ 𝔠 + Cardinal.sum (fun _ : ULift.{u} ℕ → Option 𝒱 ↦ (1 : Cardinal.{u})) :=
          add_le_add le_rfl (Cardinal.sum_le_sum _ _ fun _ ↦ hpick_le _)
        _ = 𝔠 + #(ULift.{u} ℕ → Option 𝒱) := by simp
        _ ≤ 𝔠 + 𝔠 := add_le_add le_rfl hFun
        _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  let D : Set X := ⋃ α : OmegaOne, A α
  have hDcard : #D ≤ 𝔠 := by
    let g : (Σ α : ULift.{u, 0} OmegaOne, A α.down) → D :=
      fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
    have hsurj : Surjective g := by
      rintro ⟨x, hx⟩
      rcases mem_iUnion.1 hx with ⟨α, hα⟩
      exact ⟨⟨ULift.up α, ⟨x, hα⟩⟩, rfl⟩
    calc
      #D ≤ #(Σ α : ULift.{u, 0} OmegaOne, A α.down) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum (fun α : ULift.{u, 0} OmegaOne ↦ #(A α.down)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} OmegaOne ↦ (𝔠 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun α ↦ hA_card α.down
      _ = Cardinal.lift.{u, 0} #OmegaOne * 𝔠 := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift]
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hΩ₁ le_rfl
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  refine ⟨D, hDcard, ?_⟩
  rw [dense_iff_closure_eq]
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_compl.2 hne
  obtain ⟨K, hKnhds, hKc, hKsub⟩ :=
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds hy)
  obtain ⟨R, hRK, hRo, hyR⟩ := mem_nhds_iff.1 hKnhds
  have hclR : closure R ⊆ (closure D)ᶜ := (closure_minimal hRK hKc).trans hKsub
  let 𝒰 : Set (Set X) := {P : Set X | (∃ p ∈ D, P ∈ ℬ p) ∧ Disjoint P R}
  have h𝒰o : ∀ P ∈ 𝒰, IsOpen P := fun P ⟨⟨p, _, hP⟩, _⟩ ↦ (hℬo p P hP).1
  obtain ⟨𝒞, h𝒞𝒰, h𝒞c, h𝒞dense⟩ := ccc_exists_countable_dense_subfamily hccc h𝒰o
  have h𝒞pick : ∀ P : 𝒞, ∃ β : OmegaOne, ∃ p ∈ A β, P.val ∈ ℬ p := fun P ↦ by
    rcases (h𝒞𝒰 P.property).1 with ⟨p, hpD, hPp⟩
    rcases mem_iUnion.1 hpD with ⟨β, hpβ⟩
    exact ⟨β, p, hpβ, hPp⟩
  choose βof pof hpof hPof using h𝒞pick
  have : Countable 𝒞 := h𝒞c.to_subtype
  obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range βof)
  obtain ⟨α, hα⟩ := exists_gt m
  set Sα : Set X := ⋃ β : Iio α, A β.val
  set 𝒱α : Set (Set X) := ⋃ p ∈ Sα, ℬ p
  have h𝒞sub : 𝒞 ⊆ 𝒱α := fun P hP ↦ by
    have hlt : βof ⟨P, hP⟩ < α := lt_of_le_of_lt (hm ⟨⟨P, hP⟩, rfl⟩) hα
    exact mem_iUnion₂.2 ⟨pof ⟨P, hP⟩, mem_iUnion.2 ⟨⟨βof ⟨P, hP⟩, hlt⟩, hpof ⟨P, hP⟩⟩,
      hPof ⟨P, hP⟩⟩
  have hf_ex : ∃ f : ULift.{u} ℕ → Option 𝒱α,
      (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅) = ⋃₀ 𝒞 := by
    by_cases h𝒞ne : 𝒞.Nonempty
    · have : Nonempty 𝒞 := h𝒞ne.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒞
      refine ⟨fun n ↦ some ⟨(enum n.down).val, h𝒞sub (enum n.down).property⟩, ?_⟩
      ext z
      simp only [mem_iUnion, mem_sUnion]
      constructor
      · rintro ⟨n, hz⟩
        exact ⟨(enum n.down).val, (enum n.down).property, hz⟩
      · rintro ⟨P, hP𝒞, hzP⟩
        obtain ⟨k, hk⟩ := henum ⟨P, hP𝒞⟩
        exact ⟨ULift.up k, by rwa [congrArg Subtype.val hk]⟩
    · have h𝒞e : 𝒞 = ∅ := not_nonempty_iff_eq_empty.1 h𝒞ne
      subst h𝒞e
      exact ⟨fun _ ↦ none, by simp⟩
  obtain ⟨f, hfEq⟩ := hf_ex
  have hnot_univ : closure (⋃₀ 𝒞) ≠ Set.univ := by
    intro huniv
    have hycl : y ∈ closure (⋃₀ 𝒞) := huniv ▸ mem_univ y
    obtain ⟨z, hzR, hz𝒞⟩ := mem_closure_iff.1 hycl R hRo hyR
    rcases mem_sUnion.1 hz𝒞 with ⟨P, hP𝒞, hzP⟩
    exact (disjoint_left.1 (h𝒞𝒰 hP𝒞).2) hzP hzR
  let w : X := Classical.choose (nonempty_compl.2 hnot_univ)
  have hw_not : w ∉ closure (⋃₀ 𝒞) := Classical.choose_spec (nonempty_compl.2 hnot_univ)
  have hwA : w ∈ A α := by
    rw [hA_eq α]
    right
    refine mem_iUnion.2 ⟨f, ?_⟩
    change w ∈ pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)
    simp only [hfEq, pickOut, dite_eq_left_of_eq_true (eq_true hnot_univ), mem_singleton_iff]
    rfl
  have hwD : w ∈ D := mem_iUnion.2 ⟨α, hwA⟩
  have hw_notR : w ∉ closure R := fun h ↦ (hclR h) (subset_closure hwD)
  let O : Set X := (closure R)ᶜ ∩ (closure (⋃₀ 𝒞))ᶜ
  have hOo : IsOpen O := isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl
  obtain ⟨P, hPℬ, hPO⟩ := hℬbase w O hOo ⟨hw_notR, hw_not⟩
  have hP𝒰 : P ∈ 𝒰 :=
    ⟨⟨w, hwD, hPℬ⟩, disjoint_left.2 fun z hzP hzR ↦ (hPO hzP).1 (subset_closure hzR)⟩
  obtain ⟨z, hzP⟩ := (hℬo w P hPℬ).2
  have hzcl : z ∈ closure (⋃₀ 𝒞) := h𝒞dense (mem_sUnion.2 ⟨P, hP𝒰, hzP⟩)
  exact (hPO hzP).2 hzcl

/-- **Charlesworth–Šapirovskii weight bound**: a regular ccc space with a dense subset of
cardinality at most `𝔠` and a countable local `π`-base at every point has weight at most `𝔠`. -/
private theorem regular_ccc_countablePiBase_weightAtMostContinuum [RegularSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (hpi : ∀ p : X, ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
      ∀ U : Set X, IsOpen U → p ∈ U → ∃ P ∈ ℬ, P ⊆ U)
    {D : Set X} (hDcard : #D ≤ 𝔠) (hDd : Dense D) :
    WeightAtMostContinuum X := by
  classical
  choose ℬ hℬc hℬo hℬbase using hpi
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  let ℬall : Set (Set X) := ⋃ p : D, ℬ p.val
  have hℬall_card : #ℬall ≤ 𝔠 := by
    calc
      #ℬall ≤ Cardinal.sum (fun p : D ↦ #(ℬ p.val)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : D ↦ (ℵ₀ : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun p ↦ Cardinal.le_aleph0_iff_set_countable.2 (hℬc p.val)
      _ = #D * ℵ₀ := by simp
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hDcard Cardinal.aleph0_lt_continuum.le
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  let regOpen : (ULift.{u} ℕ → Option ℬall) → Set X := fun f ↦
    interior (closure (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅))
  have hOpt : #(Option ℬall) ≤ 𝔠 := by
    rw [Cardinal.mk_option]
    calc
      #ℬall + 1 ≤ 𝔠 + 𝔠 :=
        add_le_add hℬall_card (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
      _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  have hRanCard : #(range regOpen) ≤ 𝔠 := by
    calc
      #(range regOpen) ≤ #(ULift.{u} ℕ → Option ℬall) := Cardinal.mk_range_le
      _ = #(Option ℬall) ^ #(ULift.{u} ℕ) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #(Option ℬall) ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hOpt
      _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
      _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
      _ = 𝔠 := Cardinal.two_power_aleph0
  refine ⟨range regOpen, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, hRanCard⟩
  · rintro _ ⟨f, rfl⟩; exact isOpen_interior
  · intro x U hxU hUo
    obtain ⟨K, hKnhds, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hKnhds
    have hclV : closure V ⊆ U := (closure_minimal hVK hKc).trans hKU
    let 𝒰 : Set (Set X) := {P ∈ ℬall | P ⊆ V}
    have h𝒰o : ∀ P ∈ 𝒰, IsOpen P := fun P ⟨hP, _⟩ ↦ by
      rcases mem_iUnion.1 hP with ⟨d, hd⟩
      exact (hℬo d.val P hd).1
    obtain ⟨𝒞, h𝒞𝒰, h𝒞c, h𝒞dense⟩ := ccc_exists_countable_dense_subfamily hccc h𝒰o
    have hclEq : closure (⋃₀ 𝒞) = closure V := by
      apply Subset.antisymm
      · exact closure_minimal (sUnion_subset fun P hP ↦ (h𝒞𝒰 hP).2.trans subset_closure)
          isClosed_closure
      · refine closure_minimal (fun y hyV ↦ ?_) isClosed_closure
        rw [mem_closure_iff]
        intro O hOo hyO
        obtain ⟨d, ⟨hdO, hdV⟩, hdD⟩ :=
          hDd.inter_open_nonempty (O ∩ V) (hOo.inter hVo) ⟨y, hyO, hyV⟩
        obtain ⟨P, hPℬ, hPOV⟩ := hℬbase d (O ∩ V) (hOo.inter hVo) ⟨hdO, hdV⟩
        obtain ⟨z, hzP⟩ := (hℬo d P hPℬ).2
        have hzcl : z ∈ closure (⋃₀ 𝒞) :=
          h𝒞dense (mem_sUnion.2 ⟨P, ⟨mem_iUnion.2 ⟨⟨d, hdD⟩, hPℬ⟩, hPOV.trans inter_subset_right⟩,
            hzP⟩)
        exact mem_closure_iff.1 hzcl O hOo (hPOV hzP).1
    have hf_ex : ∃ f : ULift.{u} ℕ → Option ℬall,
        (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅) = ⋃₀ 𝒞 := by
      by_cases h𝒞ne : 𝒞.Nonempty
      · have : Countable 𝒞 := h𝒞c.to_subtype
        have : Nonempty 𝒞 := h𝒞ne.to_subtype
        obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒞
        refine ⟨fun n ↦ some ⟨(enum n.down).val, (h𝒞𝒰 (enum n.down).property).1⟩, ?_⟩
        ext z
        simp only [mem_iUnion, mem_sUnion]
        constructor
        · rintro ⟨n, hz⟩
          exact ⟨(enum n.down).val, (enum n.down).property, hz⟩
        · rintro ⟨P, hP𝒞, hzP⟩
          obtain ⟨k, hk⟩ := henum ⟨P, hP𝒞⟩
          exact ⟨ULift.up k, by rwa [congrArg Subtype.val hk]⟩
      · have h𝒞e : 𝒞 = ∅ := not_nonempty_iff_eq_empty.1 h𝒞ne
        subst h𝒞e
        exact ⟨fun _ ↦ none, by simp⟩
    obtain ⟨f, hfEq⟩ := hf_ex
    refine ⟨regOpen f, ⟨f, rfl⟩, ?_, ?_⟩
    · change x ∈ interior (closure _)
      rw [hfEq, hclEq]
      exact interior_maximal subset_closure hVo hxV
    · change interior (closure _) ⊆ U
      rw [hfEq, hclEq]
      exact interior_subset.trans hclV

/-- **Šapirovskii's theorem (1974)**: every compact Hausdorff countably tight space with the
countable chain condition has weight at most `𝔠`. -/
theorem compact_t2_countablyTight_ccc_weightAtMostContinuum [CompactSpace X] [T2Space X]
    [CountablyTightSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : WeightAtMostContinuum X := by
  obtain ⟨D, hDcard, hDd⟩ := regular_ccc_countablePiBase_exists_dense hccc
    compact_t2_countablyTight_exists_countable_piBase
  exact regular_ccc_countablePiBase_weightAtMostContinuum hccc
    compact_t2_countablyTight_exists_countable_piBase hDcard hDd

/-- Every compact Hausdorff Fréchet–Urysohn space with the countable chain condition has
cardinality at most `𝔠`. -/
theorem compact_t2_frechetUrysohn_ccc_cardAtMostContinuum [CompactSpace X] [T2Space X]
    [FrechetUrysohnSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : #X ≤ 𝔠 := by
  have : CountablyTightSpace X := sequential_countablyTight
  have : RadialSpace X := frechetUrysohn_radial
  obtain ⟨D, hDcard, hDd⟩ := regular_ccc_countablePiBase_exists_dense hccc
    compact_t2_countablyTight_exists_countable_piBase
  calc
    #X ≤ (max (ℵ₀ : Cardinal.{u}) #D) ^ (ℵ₀ : Cardinal.{u}) :=
      regular_t2_radial_ccc_card_le_density_pow_aleph0 hccc hDd
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) :=
      Cardinal.power_le_power_right (max_le Cardinal.aleph0_lt_continuum.le hDcard)
    _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
    _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
    _ = 𝔠 := Cardinal.two_power_aleph0

end ShapirovskiiCountablyTightCCC

end TopologyByExample.CompactHausdorff
