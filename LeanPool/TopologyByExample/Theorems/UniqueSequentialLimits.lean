/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint

/-!
# Unique sequential limits (US) and KC spaces

This file defines two standard separation properties lying strictly between `T₁` and `T₂`:

* `TopologyByExample.KCSpace`: every compact subset is closed.
* `TopologyByExample.UniqueSequentialLimitsSpace`: every convergent sequence has at most one limit.

It establishes the separation chain `T₂ → KC → US → T₁`, homeomorphism invariance of both
properties, and the theorem that every biconnected space with unique sequential limits is totally
path disconnected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A topological space has *unique sequential limits* (is *US*) if every convergent sequence has
at most one limit. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class UniqueSequentialLimitsSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two limits of the same sequence coincide. -/
  eq_of_tendsto : ∀ {u : ℕ → X} {a b : X},
    Tendsto u atTop (𝓝 a) → Tendsto u atTop (𝓝 b) → a = b

/-- A topological space is *KC* if every compact subset is closed. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class KCSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact set is closed. -/
  isClosed_of_isCompact : ∀ s : Set X, IsCompact s → IsClosed s

/-- Homeomorphism invariance of `UniqueSequentialLimitsSpace`. -/
theorem Homeomorph.uniqueSequentialLimitsSpace_iff (e : X ≃ₜ Y) :
    UniqueSequentialLimitsSpace X ↔ UniqueSequentialLimitsSpace Y := by
  constructor
  · intro h
    refine ⟨fun {u a b} ha hb ↦ ?_⟩
    have ha' : Tendsto (e.symm ∘ u) atTop (𝓝 (e.symm a)) :=
      (e.symm.continuous.tendsto a).comp ha
    have hb' : Tendsto (e.symm ∘ u) atTop (𝓝 (e.symm b)) :=
      (e.symm.continuous.tendsto b).comp hb
    exact e.symm.injective (h.eq_of_tendsto ha' hb')
  · intro h
    refine ⟨fun {u a b} ha hb ↦ ?_⟩
    have ha' : Tendsto (e ∘ u) atTop (𝓝 (e a)) := (e.continuous.tendsto a).comp ha
    have hb' : Tendsto (e ∘ u) atTop (𝓝 (e b)) := (e.continuous.tendsto b).comp hb
    exact e.injective (h.eq_of_tendsto ha' hb')

/-- Homeomorphism invariance of `KCSpace`. -/
theorem Homeomorph.kcSpace_iff (e : X ≃ₜ Y) : KCSpace X ↔ KCSpace Y := by
  constructor
  · intro h
    refine ⟨fun s hs ↦ ?_⟩
    have hpre : IsClosed (e ⁻¹' s) :=
      h.isClosed_of_isCompact (e ⁻¹' s) (e.isCompact_preimage.mpr hs)
    simpa only [← e.isClosed_preimage] using hpre
  · intro h
    refine ⟨fun s hs ↦ ?_⟩
    have hpre : IsClosed (e.symm ⁻¹' s) :=
      h.isClosed_of_isCompact (e.symm ⁻¹' s) (e.symm.isCompact_preimage.mpr hs)
    simpa only [← e.symm.isClosed_preimage] using hpre

/-- Every Hausdorff space is KC. -/
theorem kcSpace_of_t2Space [T2Space X] : KCSpace X :=
  ⟨fun _ hs ↦ hs.isClosed⟩

/-- A sequence converging to `a` together with `a` forms a compact set. -/
private theorem isCompact_range_union_singleton_of_tendsto {u : ℕ → X} {a : X}
    (ha : Tendsto u atTop (𝓝 a)) : IsCompact (range u ∪ {a}) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  have ha_cov : a ∈ ⋃ i, U i := hcov (Or.inr (mem_singleton a))
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ha_cov
  have hev : ∀ᶠ n in atTop, u n ∈ U i₀ := ha.eventually ((hUo i₀).mem_nhds hi₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hpick : ∀ k : Fin N, ∃ i : ι, u k.val ∈ U i := fun k ↦
    mem_iUnion.mp (hcov (Or.inl ⟨k.val, rfl⟩))
  classical
  let s : Finset ι := insert i₀ (Finset.univ.image fun k : Fin N ↦ (hpick k).choose)
  refine ⟨s, fun x hx ↦ ?_⟩
  rcases hx with ⟨n, rfl⟩ | rfl
  · by_cases hn : n < N
    · refine mem_iUnion₂.mpr ⟨(hpick ⟨n, hn⟩).choose, ?_, (hpick ⟨n, hn⟩).choose_spec⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩)
    · refine mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hN n (not_lt.mp hn)⟩
  · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩

/-- Every KC space has unique sequential limits. -/
theorem uniqueSequentialLimitsSpace_of_kcSpace [KCSpace X] : UniqueSequentialLimitsSpace X := by
  refine ⟨fun {u a b} ha hb ↦ ?_⟩
  by_contra hab
  have hb_closed : IsClosed ({b} : Set X) := KCSpace.isClosed_of_isCompact {b} isCompact_singleton
  have hev_ne_b : ∀ᶠ n in atTop, u n ≠ b := by
    have hopen : IsOpen ({b}ᶜ : Set X) := hb_closed.isOpen_compl
    exact ha.eventually (hopen.mem_nhds fun h ↦ hab h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_ne_b
  let v : ℕ → X := fun n ↦ u (n + N)
  have hva : Tendsto v atTop (𝓝 a) := ha.comp (tendsto_add_atTop_nat N)
  have hvb : Tendsto v atTop (𝓝 b) := hb.comp (tendsto_add_atTop_nat N)
  have hK_closed : IsClosed (range v ∪ {a}) :=
    KCSpace.isClosed_of_isCompact _ (isCompact_range_union_singleton_of_tendsto hva)
  have hb_mem : b ∈ range v ∪ {a} :=
    hK_closed.mem_of_tendsto hvb (Eventually.of_forall fun n ↦ Or.inl ⟨n, rfl⟩)
  rcases hb_mem with ⟨n, hvn⟩ | hba
  · exact hN (n + N) (Nat.le_add_left N n) hvn
  · exact hab (mem_singleton_iff.mp hba).symm

/-- Every space with unique sequential limits is `T₁`. -/
theorem t1Space_of_uniqueSequentialLimitsSpace [UniqueSequentialLimitsSpace X] : T1Space X := by
  refine ⟨fun x ↦ ?_⟩
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun y hy ↦ ?_) subset_closure
  have hx : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
  have hy' : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 y) := by
    rw [tendsto_nhds]
    intro U hUo hyU
    obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hy U hUo hyU
    exact Eventually.of_forall fun _ ↦ (mem_singleton_iff.mp hzx) ▸ hzU
  exact (UniqueSequentialLimitsSpace.eq_of_tendsto hx hy').symm

/-- Every biconnected space with unique sequential limits is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_of_biconnectedSpace_of_uniqueSequentialLimitsSpace
    [BiconnectedSpace X] [UniqueSequentialLimitsSpace X] : TotallyPathDisconnectedSpace X := by
  refine ⟨fun x y ⟨γ⟩ ↦ ?_⟩
  by_contra hxy
  let s : Setoid I := Setoid.ker γ
  let Q := Quotient s
  let π : I → Q := Quotient.mk s
  let f : Q → X := Quotient.lift γ fun _ _ h ↦ h
  have hπ_cont : Continuous π := continuous_quotient_mk'
  have hπ_surj : Function.Surjective π := Quotient.mk_surjective
  have hf_cont : Continuous f := Continuous.quotient_lift γ.continuous _
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun t₁ t₂ h ↦ ?_) hab
    exact Quotient.sound h
  have hR_closed : IsClosed {p : I × I | γ p.1 = γ p.2} := by
    apply IsSeqClosed.isClosed
    intro u p hu hlim
    have h1 : Tendsto (fun n ↦ γ (u n).1) atTop (𝓝 (γ p.1)) :=
      (γ.continuous.tendsto p.1).comp (continuous_fst.tendsto p |>.comp hlim)
    have h2 : Tendsto (fun n ↦ γ (u n).2) atTop (𝓝 (γ p.2)) :=
      (γ.continuous.tendsto p.2).comp (continuous_snd.tendsto p |>.comp hlim)
    have h1' : Tendsto (fun n ↦ γ (u n).1) atTop (𝓝 (γ p.2)) := by
      simpa only [show ∀ n, γ (u n).1 = γ (u n).2 from hu] using h2
    exact UniqueSequentialLimitsSpace.eq_of_tendsto h1 h1'
  have hπ_closed : IsClosedMap π := by
    intro C hC
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    have hsat : π ⁻¹' (π '' C) = Prod.snd '' ({p : I × I | γ p.1 = γ p.2} ∩ (C ×ˢ univ)) := by
      ext t
      constructor
      · rintro ⟨c, hcC, hct⟩
        refine ⟨(c, t), ⟨?_, hcC, mem_univ t⟩, rfl⟩
        exact Quotient.exact hct
      · rintro ⟨⟨c, t'⟩, ⟨heq, hcC, -⟩, rfl⟩
        exact ⟨c, hcC, Quotient.sound heq⟩
    change IsClosed (π ⁻¹' (π '' C))
    rw [hsat]
    have hcomp : IsCompact ({p : I × I | γ p.1 = γ p.2} ∩ (C ×ˢ univ)) :=
      (hC.isCompact.prod isCompact_univ).inter_left hR_closed
    exact (hcomp.image continuous_snd).isClosed
  have : T1Space Q := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hπ_surj q
    have : ({π t} : Set Q) = π '' {t} := by simp
    rw [this]
    exact hπ_closed _ isClosed_singleton
  have : T2Space Q := by
    refine ⟨fun a b hab ↦ ?_⟩
    have ha_cl : IsClosed (π ⁻¹' {a}) := isClosed_singleton.preimage hπ_cont
    have hb_cl : IsClosed (π ⁻¹' {b}) := isClosed_singleton.preimage hπ_cont
    have hdisj : Disjoint (π ⁻¹' {a}) (π ⁻¹' {b}) :=
      Set.disjoint_left.mpr fun t hta htb ↦ hab ((mem_singleton_iff.mp hta).symm.trans htb)
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := normal_separation ha_cl hb_cl hdisj
    let U' : Set Q := (π '' Uᶜ)ᶜ
    let V' : Set Q := (π '' Vᶜ)ᶜ
    have hU'o : IsOpen U' := (hπ_closed _ hUo.isClosed_compl).isOpen_compl
    have hV'o : IsOpen V' := (hπ_closed _ hVo.isClosed_compl).isOpen_compl
    have haU' : a ∈ U' := by
      rintro ⟨t, htUc, hta⟩
      exact htUc (haU hta)
    have hbV' : b ∈ V' := by
      rintro ⟨t, htVc, htb⟩
      exact htVc (hbV htb)
    have hU'V' : Disjoint U' V' := by
      rw [Set.disjoint_left]
      intro q hqU' hqV'
      obtain ⟨t, rfl⟩ := hπ_surj q
      have htU : t ∈ U := by_contra fun htUc ↦ hqU' ⟨t, htUc, rfl⟩
      have htV : t ∈ V := by_contra fun htVc ↦ hqV' ⟨t, htVc, rfl⟩
      exact Set.disjoint_left.mp hUV htU htV
    exact ⟨U', V', hU'o, hV'o, haU', hbV', hU'V'⟩
  have hQ_conn : PreconnectedSpace Q := by
    have : IsPreconnected (range π) := by
      rw [← image_univ]
      exact isPreconnected_univ.image π hπ_cont.continuousOn
    rw [hπ_surj.range_eq] at this
    exact ⟨this⟩
  have hQ_not_bic : ¬BiconnectedSpace Q := by
    intro hbic
    let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    have heq : π 0 = π 1 := BiconnectedSpace.eq_of_continuous hπ_cont 0 1
    have hγeq : γ 0 = γ 1 := Quotient.exact heq
    exact hxy (γ.source.symm.trans (hγeq.trans γ.target))
  have hpart : ∃ A B : Set Q, IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧
      ¬A.Subsingleton ∧ ¬B.Subsingleton := by
    by_contra hall
    push Not at hall
    apply hQ_not_bic
    refine ⟨fun A B hA hB hdisj _ ↦ ?_⟩
    by_cases hAs : A.Subsingleton
    · exact Or.inl hAs
    · exact Or.inr (hall A B hA hB hdisj (Set.not_subsingleton_iff.mp hAs))
  obtain ⟨A, B, hAc, hBc, hAB, hAns, hBns⟩ := hpart
  have hfA_conn : IsPreconnected (f '' A) := hAc.image f hf_cont.continuousOn
  have hfB_conn : IsPreconnected (f '' B) := hBc.image f hf_cont.continuousOn
  have hfAB : Disjoint (f '' A) (f '' B) := Set.disjoint_image_of_injective hf_inj hAB
  have hfAns : ¬(f '' A).Subsingleton := fun hs ↦
    hAns fun a ha b hb ↦ hf_inj (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  have hfBns : ¬(f '' B).Subsingleton := fun hs ↦
    hBns fun a ha b hb ↦ hf_inj (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  rcases BiconnectedSpace.subsingleton_or_subsingleton hfA_conn hfB_conn hfAB with h1 | h2
  · exact hfAns h1
  · exact hfBns h2

end TopologyByExample
