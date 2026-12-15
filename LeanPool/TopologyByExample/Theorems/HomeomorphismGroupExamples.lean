/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Spaces.RealProjectivePlane
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine
public import LeanPool.TopologyByExample.Theorems.CocountableTopology
public import LeanPool.TopologyByExample.Theorems.CofiniteTopology
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupOperators
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies

/-!
# Homeomorphism group properties of landmark spaces

This file proves homeomorphism-group properties of landmark spaces in the repository across
non-`T₁` `T₀` spaces (`Prop`, `Prop × Prop`, `Topology.WithUpper ℕ`, `Topology.WithUpper ℕᵒᵈ`,
`Topology.WithUpper ℝ`, `ClosedExtension ℕ`), `T₁` non-Hausdorff spaces (`CofiniteTopology ℕ`,
`CocountableTopology ℝ`), and Hausdorff/metrizable spaces (`Bool`, `ℝ`, `ℚ`, `unitInterval`,
`Set.Ico (0 : ℝ) 1`, `Circle`, `ℕ → Bool`, `ℕ → ℕ`, `ℕ → ℝ`, `SorgenfreyLine`,
`RealProjectivePlane`, and `S²`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.HomeoGroups

/-! ### 1. Sierpiński space (`Prop`) and Sierpiński square (`Prop × Prop`) -/

/-- The Sierpiński space `Prop` is rigid. -/
theorem sierpinski_rigid : RigidSpace Prop := by
  refine ⟨fun h ↦ ?_⟩
  have hT_open : IsOpen ({True} : Set Prop) := isOpen_singleton_true
  have hF_not_open : ¬IsOpen ({False} : Set Prop) := fun hF ↦ by
    have hmem : True ∈ ({False} : Set Prop) :=
      Topology.IsUpper.isUpperSet_of_isOpen hF (False.elim : False ≤ True) rfl
    exact Eq.mp (mem_singleton_iff.1 hmem) trivial
  have hT : h True = True := by
    by_cases hp : h True
    · exact propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
    · have hF : h True = False := propext ⟨hp, False.elim⟩
      have hopen : IsOpen ({h True} : Set Prop) := by
        rw [← image_singleton]
        exact h.isOpenMap _ hT_open
      rw [hF] at hopen
      exact absurd hopen hF_not_open
  have hF : h False = False := by
    by_cases hp : h False
    · have heq : h False = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
      have hFT : False = True := h.injective (heq.trans hT.symm)
      exact absurd (Eq.mp hFT.symm trivial) id
    · exact propext ⟨hp, False.elim⟩
  ext p
  by_cases hp : p
  · have : p = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
    rw [this, hT]; rfl
  · have : p = False := propext ⟨hp, False.elim⟩
    rw [this, hF]; rfl

/-- The Sierpiński space `Prop` is not countable dense homogeneous. -/
theorem sierpinski_not_cdh : ¬CountableDenseHomogeneousSpace Prop := by
  intro hcdh
  have hTd : Dense ({True} : Set Prop) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨p, hpU⟩
    exact ⟨True, Topology.IsUpper.isUpperSet_of_isOpen hUo (fun _ ↦ trivial) hpU, rfl⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out {True} univ
    (Set.to_countable _) hTd (Set.to_countable _) dense_univ
  have h1 : False ∈ h '' {True} := hh ▸ mem_univ False
  have h2 : True ∈ h '' {True} := hh ▸ mem_univ True
  obtain ⟨a, ha, hae⟩ := h1
  obtain ⟨b, hb, hbe⟩ := h2
  rw [mem_singleton_iff.1 ha] at hae
  rw [mem_singleton_iff.1 hb] at hbe
  exact Eq.mp (hae.symm.trans hbe).symm trivial

/-- Helper: every autohomeomorphism of `Prop × Prop` fixes `(True, True)` and `(False, False)`. -/
private theorem sierpinskiSquare_fixes_top_bot (h : (Prop × Prop) ≃ₜ (Prop × Prop)) :
    h (True, True) = (True, True) ∧ h (False, False) = (False, False) := by
  have hTT_open : IsOpen ({(True, True)} : Set (Prop × Prop)) := by
    have : ({(True, True)} : Set (Prop × Prop)) = ({True} : Set Prop) ×ˢ ({True} : Set Prop) := by
      ext ⟨p, q⟩; simp
    rw [this]
    exact isOpen_singleton_true.prod isOpen_singleton_true
  have hFF_closed : IsClosed ({(False, False)} : Set (Prop × Prop)) := by
    have hFc : IsClosed ({False} : Set Prop) := by
      rw [← isOpen_compl_iff]
      have : ({False} : Set Prop)ᶜ = {True} := by
        ext p; simp only [mem_compl_iff, mem_singleton_iff]
        constructor
        · intro h; by_cases hp : p; · exact propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
          · exact absurd (propext ⟨hp, False.elim⟩) h
        · rintro rfl h; exact Eq.mp h trivial
      rw [this]; exact isOpen_singleton_true
    have : ({(False, False)} : Set (Prop × Prop)) =
        ({False} : Set Prop) ×ˢ ({False} : Set Prop) := by
      ext ⟨p, q⟩; simp
    rw [this]
    exact hFc.prod hFc
  have hopen_only : ∀ p : Prop × Prop, IsOpen ({p} : Set (Prop × Prop)) → p = (True, True) := by
    intro ⟨a, b⟩ hab
    have hupper : ∀ x y : Prop × Prop, (x.1 → y.1) → (x.2 → y.2) →
        ∀ U : Set (Prop × Prop), IsOpen U → x ∈ U → y ∈ U := fun x y h1 h2 U hUo hxU ↦ by
      rw [isOpen_prod_iff] at hUo
      obtain ⟨u, v, huo, hvo, hxu, hxv, huv⟩ := hUo x.1 x.2 hxU
      exact huv ⟨Topology.IsUpper.isUpperSet_of_isOpen huo h1 hxu,
        Topology.IsUpper.isUpperSet_of_isOpen hvo h2 hxv⟩
    have hmem : (True, True) ∈ ({(a, b)} : Set (Prop × Prop)) :=
      hupper (a, b) (True, True) (fun _ ↦ trivial) (fun _ ↦ trivial) _ hab rfl
    exact (mem_singleton_iff.1 hmem).symm
  have hclosed_only : ∀ p : Prop × Prop,
      IsClosed ({p} : Set (Prop × Prop)) → p = (False, False) := by
    intro ⟨a, b⟩ hab
    have hupper : ∀ x y : Prop × Prop, (x.1 → y.1) → (x.2 → y.2) →
        ∀ U : Set (Prop × Prop), IsOpen U → x ∈ U → y ∈ U := fun x y h1 h2 U hUo hxU ↦ by
      rw [isOpen_prod_iff] at hUo
      obtain ⟨u, v, huo, hvo, hxu, hxv, huv⟩ := hUo x.1 x.2 hxU
      exact huv ⟨Topology.IsUpper.isUpperSet_of_isOpen huo h1 hxu,
        Topology.IsUpper.isUpperSet_of_isOpen hvo h2 hxv⟩
    by_contra hne
    have hnot : (False, False) ∈ ({(a, b)} : Set (Prop × Prop))ᶜ := fun h ↦
      hne (mem_singleton_iff.1 h).symm
    have hmem : (a, b) ∈ ({(a, b)} : Set (Prop × Prop))ᶜ :=
      hupper (False, False) (a, b) False.elim False.elim _ hab.isOpen_compl hnot
    exact hmem rfl
  constructor
  · apply hopen_only
    rw [← image_singleton]
    exact h.isOpenMap _ hTT_open
  · apply hclosed_only
    rw [← image_singleton]
    exact (h.isClosed_image (s := {(False, False)})).2 hFF_closed

/-- Every autohomeomorphism of `Prop × Prop` is either `refl` or `prodComm`. -/
private theorem sierpinskiSquare_eq_refl_or_swap (h : (Prop × Prop) ≃ₜ (Prop × Prop)) :
    h = Homeomorph.refl (Prop × Prop) ∨ h = Homeomorph.prodComm Prop Prop := by
  obtain ⟨hTT, hFF⟩ := sierpinskiSquare_fixes_top_bot h
  have hprop : ∀ p : Prop, p = True ∨ p = False := fun p ↦ by
    by_cases hp : p
    · exact Or.inl (propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩)
    · exact Or.inr (propext ⟨hp, False.elim⟩)
  have hmid : ∀ x : Prop × Prop, x = (True, False) ∨ x = (False, True) →
      h x = (True, False) ∨ h x = (False, True) := fun x hx ↦ by
    rcases hprop (h x).1 with h1 | h1 <;> rcases hprop (h x).2 with h2 | h2
    · exfalso
      have heq : h x = (True, True) := Prod.ext h1 h2
      have := h.injective (heq.trans hTT.symm)
      rcases hx with rfl | rfl
      · exact Eq.mp (congrArg Prod.snd this).symm trivial
      · exact Eq.mp (congrArg Prod.fst this).symm trivial
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
    · exfalso
      have heq : h x = (False, False) := Prod.ext h1 h2
      have := h.injective (heq.trans hFF.symm)
      rcases hx with rfl | rfl
      · exact Eq.mp (congrArg Prod.fst this) trivial
      · exact Eq.mp (congrArg Prod.snd this) trivial
  rcases hmid (True, False) (Or.inl rfl) with hTF | hTF
  · left
    have hFT : h (False, True) = (False, True) := by
      rcases hmid (False, True) (Or.inr rfl) with h1 | h1
      · exfalso
        have := h.injective (h1.trans hTF.symm)
        exact Eq.mp (congrArg Prod.fst this).symm trivial
      · exact h1
    ext ⟨a, b⟩ <;> rcases hprop a with rfl | rfl <;> rcases hprop b with rfl | rfl <;>
      simp [hTT, hFF, hTF, hFT]
  · right
    have hFT : h (False, True) = (True, False) := by
      rcases hmid (False, True) (Or.inr rfl) with h1 | h1
      · exact h1
      · exfalso
        have := h.injective (h1.trans hTF.symm)
        exact Eq.mp (congrArg Prod.fst this).symm trivial
    ext ⟨a, b⟩ <;> rcases hprop a with rfl | rfl <;> rcases hprop b with rfl | rfl <;>
      simp [hTT, hFF, hTF, hFT]

/-- The Sierpiński square has an abelian homeomorphism group (`ℤ/2ℤ`). -/
theorem sierpinskiSquare_abelian : AbelianHomeomorphismGroup (Prop × Prop) := by
  refine ⟨fun f g ↦ ?_⟩
  rcases sierpinskiSquare_eq_refl_or_swap f with rfl | rfl <;>
    rcases sierpinskiSquare_eq_refl_or_swap g with rfl | rfl <;>
    ext ⟨a, b⟩ <;> rfl

/-- The Sierpiński square is not rigid (`Prod.swap` is a nontrivial autohomeomorphism). -/
theorem sierpinskiSquare_not_rigid : ¬RigidSpace (Prop × Prop) := by
  intro hrig
  have h := congrArg (fun k : (Prop × Prop) ≃ₜ (Prop × Prop) ↦ (k (True, False)).1)
    (RigidSpace.out (Homeomorph.prodComm Prop Prop))
  exact Eq.mp h.symm trivial

/-- The Sierpiński square has the homeomorphism fixed-point property (every homeo fixes
`(True, True)`). -/
theorem sierpinskiSquare_hfpp : HomeomorphismFixedPointProperty (Prop × Prop) :=
  ⟨fun h ↦ ⟨(True, True), (sierpinskiSquare_fixes_top_bot h).1⟩⟩

/-- The Sierpiński square is not countable dense homogeneous. -/
theorem sierpinskiSquare_not_cdh : ¬CountableDenseHomogeneousSpace (Prop × Prop) := by
  intro hcdh
  have hTTd : Dense ({(True, True)} : Set (Prop × Prop)) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨⟨a, b⟩, habU⟩
    rw [isOpen_prod_iff] at hUo
    obtain ⟨u, v, huo, hvo, hau, hbv, huv⟩ := hUo a b habU
    exact ⟨(True, True), huv ⟨Topology.IsUpper.isUpperSet_of_isOpen huo (fun _ ↦ trivial) hau,
      Topology.IsUpper.isUpperSet_of_isOpen hvo (fun _ ↦ trivial) hbv⟩, rfl⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out {(True, True)} univ
    (Set.to_countable _) hTTd (Set.to_countable _) dense_univ
  have h1 : (False, False) ∈ h '' {(True, True)} := hh ▸ mem_univ _
  obtain ⟨p, hp, hpe⟩ := h1
  rw [mem_singleton_iff.1 hp, (sierpinskiSquare_fixes_top_bot h).1] at hpe
  exact Eq.mp (congrArg Prod.fst hpe) trivial

/-- The Sierpiński square does not have open orbits. -/
theorem sierpinskiSquare_not_openOrbits : ¬OpenOrbitsSpace (Prop × Prop) := by
  intro ho
  have : PreconnectedSpace (Prop × Prop) := by
    have : PreconnectedSpace Prop := ⟨isPreconnected_iff_subset_of_disjoint_closed.2
      fun u v hu hv huv hdisj ↦ by
      by_cases hTu : True ∈ u
      · left; intro p _
        by_cases hp : p
        · have : p = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩; rwa [this]
        · have : p = False := propext ⟨hp, False.elim⟩
          subst this
          by_contra hFu
          have hTc : True ∈ uᶜ := Topology.IsUpper.isUpperSet_of_isOpen hu.isOpen_compl
            (fun _ ↦ trivial) hFu
          exact hTc hTu
      · right; intro p _
        have hTv : True ∈ v := (huv (mem_univ True)).resolve_left hTu
        by_cases hp : p
        · have : p = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩; rwa [this]
        · have : p = False := propext ⟨hp, False.elim⟩
          subst this
          by_contra hFv
          have hTc : True ∈ vᶜ := Topology.IsUpper.isUpperSet_of_isOpen hv.isOpen_compl
            (fun _ ↦ trivial) hFv
          exact hTc hTv⟩
    infer_instance
  have hhom : HomogeneousSpace (Prop × Prop) := openOrbits_connected_homogeneous
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (True, True) (False, False)
  rw [(sierpinskiSquare_fixes_top_bot h).1] at hh
  exact Eq.mp (congrArg Prod.fst hh) trivial

/-! ### 2. Two-point discrete space (`Bool`) -/

/-- The two-point discrete space `Bool` has an abelian homeomorphism group (`ℤ/2ℤ`). -/
theorem bool_abelian : AbelianHomeomorphismGroup Bool := by
  refine ⟨fun f g ↦ ?_⟩
  ext b
  cases hb : b <;> cases hf0 : f false <;> cases hf1 : f true <;>
    cases hg0 : g false <;> cases hg1 : g true <;>
    first
    | exact absurd (f.injective (hf0.trans hf1.symm)) Bool.false_ne_true
    | exact absurd (g.injective (hg0.trans hg1.symm)) Bool.false_ne_true
    | (change g (f _) = f (g _); simp only [hf0, hf1, hg0, hg1])

/-- The two-point discrete space `Bool` is uniquely homogeneous. -/
theorem bool_uniquelyHomogeneous : UniquelyHomogeneousSpace Bool := by
  refine ⟨fun x y ↦ ?_⟩
  refine ⟨if x = y then Homeomorph.refl Bool else discreteHomeomorph (Equiv.swap true false),
    ?_, fun h hh ↦ ?_⟩
  · cases x <;> cases y <;> rfl
  · ext b
    by_cases hbx : b = x
    · subst hbx
      rw [hh]
      cases b <;> cases y <;> rfl
    · have hby : h b ≠ y := fun heq ↦ hbx (h.injective (heq.trans hh.symm))
      cases hx : x <;> cases hy : y <;> cases hb : b <;> cases hhb : h b <;>
        simp_all [discreteHomeomorph]

/-! ### 3. Right order topologies on `ℕ`, `ℕᵒᵈ`, and `ℝ` -/

/-- `Topology.WithUpper ℕ` is rigid. -/
theorem rightOrderNat_rigid : RigidSpace (Topology.WithUpper ℕ) := by
  refine ⟨fun h ↦ ?_⟩
  have hle : ∀ x y : Topology.WithUpper ℕ, x ≤ y ↔ h x ≤ h y := fun x y ↦ by
    rw [← Topology.IsUpper.specializes_iff, ← Topology.IsUpper.specializes_iff]
    refine ⟨fun hs ↦ hs.map h.continuous, fun hs ↦ ?_⟩
    have h1 := hs.map h.symm.continuous
    rwa [h.symm_apply_apply, h.symm_apply_apply] at h1
  have hlt : ∀ x y : Topology.WithUpper ℕ, x < y ↔ h x < h y := fun x y ↦
    ⟨fun h1 ↦ lt_of_le_of_ne ((hle x y).1 h1.le) (h.injective.ne h1.ne),
     fun h1 ↦ lt_of_le_of_ne ((hle x y).2 h1.le) (fun heq ↦ h1.ne (congrArg h heq))⟩
  have hnat : ∀ n : ℕ, Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper n)) = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      set m := Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper n))
      have hge : n ≤ m := by
        by_contra hlt_nm
        push Not at hlt_nm
        have hm_lt : m < n := hlt_nm
        have heq := ih m hm_lt
        have h1 : h (Topology.WithUpper.toUpper m) = h (Topology.WithUpper.toUpper n) := by
          apply Topology.WithUpper.ofUpper.injective
          exact heq
        exact hm_lt.ne (congrArg Topology.WithUpper.ofUpper (h.injective h1))
      have hle_nm : m ≤ n := by
        by_contra hgt_nm
        push Not at hgt_nm
        let p := Topology.WithUpper.ofUpper (h.symm (Topology.WithUpper.toUpper n))
        have hpn : p < n := by
          have : h (Topology.WithUpper.toUpper p) < h (Topology.WithUpper.toUpper n) := by
            have e : h (Topology.WithUpper.toUpper p) = Topology.WithUpper.toUpper n :=
              h.apply_symm_apply _
            rw [e]
            exact hgt_nm
          exact (hlt _ _).2 this
        have hpeq := ih p hpn
        have h1 : Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper p)) = n := by
          have e : h (Topology.WithUpper.toUpper p) = Topology.WithUpper.toUpper n :=
            h.apply_symm_apply _
          exact congrArg Topology.WithUpper.ofUpper e
        omega
      omega
  ext x
  exact hnat (Topology.WithUpper.ofUpper x)

/-- `Topology.WithUpper ℕ` is not countable dense homogeneous. -/
theorem rightOrderNat_not_cdh : ¬CountableDenseHomogeneousSpace (Topology.WithUpper ℕ) := by
  intro hcdh
  let D₁ : Set (Topology.WithUpper ℕ) := {x | 1 ≤ Topology.WithUpper.ofUpper x}
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hUo.mem_nhds huU) with
      ⟨a, _, haU⟩ | hUuniv
    · exact ⟨Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper a + 1),
        haU (by change Topology.WithUpper.ofUpper a < Topology.WithUpper.ofUpper a + 1; omega),
        by change 1 ≤ Topology.WithUpper.ofUpper a + 1; omega⟩
    · exact ⟨Topology.WithUpper.toUpper 1, hUuniv ▸ mem_univ _, by change 1 ≤ 1; omega⟩
  have : Countable (Topology.WithUpper ℕ) := Countable.of_equiv ℕ Topology.WithUpper.toUpper
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ univ
    (Set.to_countable _) hD₁d (Set.to_countable _) dense_univ
  rw [RigidSpace.out (self := rightOrderNat_rigid) h] at hh
  have h0 : Topology.WithUpper.toUpper (0 : ℕ) ∈ D₁ := by
    have : Topology.WithUpper.toUpper (0 : ℕ) ∈ Homeomorph.refl _ '' D₁ := hh ▸ mem_univ _
    simpa using this
  change 1 ≤ (0 : ℕ) at h0
  omega

/-- `Topology.WithUpper ℕᵒᵈ` is rigid. -/
theorem rightOrderRevNat_rigid : RigidSpace (Topology.WithUpper ℕᵒᵈ) := by
  refine ⟨fun h ↦ ?_⟩
  have hle : ∀ x y : Topology.WithUpper ℕᵒᵈ, x ≤ y ↔ h x ≤ h y := fun x y ↦ by
    rw [← Topology.IsUpper.specializes_iff, ← Topology.IsUpper.specializes_iff]
    refine ⟨fun hs ↦ hs.map h.continuous, fun hs ↦ ?_⟩
    have h1 := hs.map h.symm.continuous
    rwa [h.symm_apply_apply, h.symm_apply_apply] at h1
  -- Pull back to an order-automorphism of `ℕ`!
  let f : ℕ → ℕ := fun n ↦ OrderDual.ofDual (Topology.WithUpper.ofUpper
    (h (Topology.WithUpper.toUpper (OrderDual.toDual n))))
  have hf_inj : Injective f := fun a b hab ↦ by
    have h1 : h (Topology.WithUpper.toUpper (OrderDual.toDual a)) =
        h (Topology.WithUpper.toUpper (OrderDual.toDual b)) := by
      apply Topology.WithUpper.ofUpper.injective
      exact OrderDual.ofDual.injective hab
    exact OrderDual.toDual.injective (Topology.WithUpper.toUpper.injective (h.injective h1))
  have hf_lt : ∀ a b : ℕ, a < b ↔ f a < f b := fun a b ↦ by
    have h1 := hle (Topology.WithUpper.toUpper (OrderDual.toDual b))
      (Topology.WithUpper.toUpper (OrderDual.toDual a))
    have hle_nat : a ≤ b ↔ f a ≤ f b := h1
    exact ⟨fun hlt ↦ lt_of_le_of_ne (hle_nat.1 hlt.le) (hf_inj.ne hlt.ne),
      fun hlt ↦ lt_of_le_of_ne (hle_nat.2 hlt.le) (fun heq ↦ hlt.ne (congrArg f heq))⟩
  have hf_id : ∀ n : ℕ, f n = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hge : n ≤ f n := by
        by_contra hlt_nm
        push Not at hlt_nm
        exact hlt_nm.ne (hf_inj ((ih (f n) hlt_nm).trans rfl))
      have hle_nm : f n ≤ n := by
        by_contra hgt_nm
        push Not at hgt_nm
        let p := OrderDual.ofDual (Topology.WithUpper.ofUpper
          (h.symm (Topology.WithUpper.toUpper (OrderDual.toDual n))))
        have hfp : f p = n := by
          change OrderDual.ofDual (Topology.WithUpper.ofUpper
            (h (h.symm (Topology.WithUpper.toUpper (OrderDual.toDual n))))) = n
          rw [h.apply_symm_apply]
          rfl
        have hpn : p < n := (hf_lt p n).2 (hfp.symm ▸ hgt_nm)
        have := ih p hpn
        omega
      omega
  ext x
  exact congrArg OrderDual.toDual (hf_id (OrderDual.ofDual (Topology.WithUpper.ofUpper x)))

/-- `Topology.WithUpper ℕᵒᵈ` is not countable dense homogeneous. -/
theorem rightOrderRevNat_not_cdh : ¬CountableDenseHomogeneousSpace (Topology.WithUpper ℕᵒᵈ) := by
  intro hcdh
  let top : Topology.WithUpper ℕᵒᵈ := Topology.WithUpper.toUpper (OrderDual.toDual (0 : ℕ))
  have htopd : Dense ({top} : Set (Topology.WithUpper ℕᵒᵈ)) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    refine ⟨top, ?_, rfl⟩
    have hle : u ≤ top := by
      change (0 : ℕ) ≤ OrderDual.ofDual (Topology.WithUpper.ofUpper u)
      exact Nat.zero_le _
    exact Topology.IsUpper.isUpperSet_of_isOpen hUo hle huU
  have : Countable (Topology.WithUpper ℕᵒᵈ) :=
    Countable.of_equiv ℕ (OrderDual.toDual.trans Topology.WithUpper.toUpper)
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out {top} univ
    (Set.to_countable _) htopd (Set.to_countable _) dense_univ
  rw [RigidSpace.out (self := rightOrderRevNat_rigid) h] at hh
  have h1 : Topology.WithUpper.toUpper (OrderDual.toDual (1 : ℕ)) ∈ ({top} : Set _) := by
    have : Topology.WithUpper.toUpper (OrderDual.toDual (1 : ℕ)) ∈
        Homeomorph.refl _ '' {top} := hh ▸ mem_univ _
    simpa using this
  have h10 : (1 : ℕ) = 0 :=
    OrderDual.toDual.injective (Topology.WithUpper.toUpper.injective (mem_singleton_iff.1 h1))
  omega

/-- Helper: any strictly increasing bijection `e : ℝ ≃o ℝ` induces an autohomeomorphism of
`Topology.WithUpper ℝ`. -/
def rightOrderRealOfOrderIso (e : ℝ ≃o ℝ) :
    Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ where
  toEquiv := Topology.WithUpper.ofUpper.trans (e.toEquiv.trans Topology.WithUpper.toUpper)
  continuous_toFun := by
    rw [Topology.IsUpper.isTopologicalBasis_insert_univ_subbasis.continuous_iff]
    intro s hs
    rcases hs with rfl | ⟨a, rfl⟩
    · exact isOpen_univ
    · have heq : (Topology.WithUpper.ofUpper.trans
            (e.toEquiv.trans Topology.WithUpper.toUpper)) ⁻¹' (Iic a)ᶜ =
          (Iic (Topology.WithUpper.toUpper (e.symm (Topology.WithUpper.ofUpper a))))ᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_Iic]
        change ¬(e (Topology.WithUpper.ofUpper x) ≤ Topology.WithUpper.ofUpper a) ↔
          ¬(Topology.WithUpper.ofUpper x ≤ e.symm (Topology.WithUpper.ofUpper a))
        rw [OrderIso.le_symm_apply]
      change IsOpen ((Topology.WithUpper.ofUpper.trans
        (e.toEquiv.trans Topology.WithUpper.toUpper)) ⁻¹' (Iic a)ᶜ)
      rw [heq]
      exact isClosed_Iic.isOpen_compl
  continuous_invFun := by
    rw [Topology.IsUpper.isTopologicalBasis_insert_univ_subbasis.continuous_iff]
    intro s hs
    rcases hs with rfl | ⟨a, rfl⟩
    · exact isOpen_univ
    · have heq : (Topology.WithUpper.ofUpper.trans
            (e.toEquiv.trans Topology.WithUpper.toUpper)).symm ⁻¹' (Iic a)ᶜ =
          (Iic (Topology.WithUpper.toUpper (e (Topology.WithUpper.ofUpper a))))ᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_Iic]
        change ¬(e.symm (Topology.WithUpper.ofUpper x) ≤ Topology.WithUpper.ofUpper a) ↔
          ¬(Topology.WithUpper.ofUpper x ≤ e (Topology.WithUpper.ofUpper a))
        rw [OrderIso.symm_apply_le]
      change IsOpen ((Topology.WithUpper.ofUpper.trans
        (e.toEquiv.trans Topology.WithUpper.toUpper)).symm ⁻¹' (Iic a)ᶜ)
      rw [heq]
      exact isClosed_Iic.isOpen_compl

/-- `Topology.WithUpper ℝ` is strongly locally homogeneous (via piecewise-linear rays). -/
theorem rightOrderReal_slh : StronglyLocallyHomogeneousSpace (Topology.WithUpper ℝ) := by
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hWo.mem_nhds hxW) with
    ⟨a, hax, haW⟩ | hWuniv
  · refine ⟨Ioi a, isOpen_Ioi, hax, haW, fun p hp q hq ↦ ?_⟩
    set r : ℝ := Topology.WithUpper.ofUpper a
    set u : ℝ := Topology.WithUpper.ofUpper p
    set v : ℝ := Topology.WithUpper.ofUpper q
    have hru : r < u := hp
    have hrv : r < v := hq
    have hpos : 0 < (v - r) / (u - r) := div_pos (sub_pos.2 hrv) (sub_pos.2 hru)
    have hpos' : 0 < (u - r) / (v - r) := div_pos (sub_pos.2 hru) (sub_pos.2 hrv)
    let f : ℝ → ℝ := fun t ↦ if t ≤ r then t else r + ((v - r) / (u - r)) * (t - r)
    let g : ℝ → ℝ := fun t ↦ if t ≤ r then t else r + ((u - r) / (v - r)) * (t - r)
    have hf_mono : StrictMono f := fun t₁ t₂ h₁₂ ↦ by
      by_cases ht1 : t₁ ≤ r
      · by_cases ht2 : t₂ ≤ r
        · simp [f, ht1, ht2, h₁₂]
        · simp only [f, ht1, ht2, ↓reduceIte]
          have h2r : 0 < t₂ - r := sub_pos.2 (not_le.1 ht2)
          have := mul_pos hpos h2r
          linarith
      · have ht2 : ¬t₂ ≤ r := fun h ↦ ht1 (h₁₂.le.trans h)
        simp only [f, ht1, ht2, ↓reduceIte]
        have : ((v - r) / (u - r)) * (t₁ - r) < ((v - r) / (u - r)) * (t₂ - r) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right h₁₂ r) hpos
        linarith
    have hfg : LeftInverse g f := fun t ↦ by
      by_cases ht : t ≤ r
      · simp [f, g, ht]
      · have hgt : ¬(r + ((v - r) / (u - r)) * (t - r) ≤ r) := by
          have := mul_pos hpos (sub_pos.2 (not_le.1 ht))
          linarith
        simp only [f, g, ht, hgt, ↓reduceIte]
        have hu0 : u - r ≠ 0 := (sub_pos.2 hru).ne'
        have hv0 : v - r ≠ 0 := (sub_pos.2 hrv).ne'
        field_simp [hu0, hv0]
        ring
    have hgf : RightInverse g f := fun t ↦ by
      by_cases ht : t ≤ r
      · simp [f, g, ht]
      · have hgt : ¬(r + ((u - r) / (v - r)) * (t - r) ≤ r) := by
          have := mul_pos hpos' (sub_pos.2 (not_le.1 ht))
          linarith
        simp only [f, g, ht, hgt, ↓reduceIte]
        have hu0 : u - r ≠ 0 := (sub_pos.2 hru).ne'
        have hv0 : v - r ≠ 0 := (sub_pos.2 hrv).ne'
        field_simp [hu0, hv0]
        ring
    let e : ℝ ≃o ℝ :=
      { toEquiv := ⟨f, g, hfg, hgf⟩
        map_rel_iff' := fun {t₁ t₂} ↦ hf_mono.le_iff_le }
    refine ⟨rightOrderRealOfOrderIso e, ?_, ?_⟩
    · apply Topology.WithUpper.ofUpper.injective
      change f u = v
      have hnot : ¬u ≤ r := not_le.2 hru
      simp only [f, hnot, ↓reduceIte]
      have hu0 : u - r ≠ 0 := (sub_pos.2 hru).ne'
      field_simp [hu0]
      ring
    · intro z hz
      have hzr : Topology.WithUpper.ofUpper z ≤ r := not_lt.1 hz
      apply Topology.WithUpper.ofUpper.injective
      change f (Topology.WithUpper.ofUpper z) = Topology.WithUpper.ofUpper z
      simp [f, hzr]
  · refine ⟨univ, isOpen_univ, mem_univ x, hWuniv ▸ Subset.rfl, fun p _ q _ ↦ ?_⟩
    let d : ℝ := Topology.WithUpper.ofUpper q - Topology.WithUpper.ofUpper p
    refine ⟨rightOrderRealOfOrderIso (OrderIso.addRight d), ?_, fun _ hz ↦ absurd (mem_univ _) hz⟩
    apply Topology.WithUpper.ofUpper.injective
    change Topology.WithUpper.ofUpper p + d = Topology.WithUpper.ofUpper q
    simp [d]

/-- `Topology.WithUpper ℝ` is not bihomogeneous (every autohomeomorphism is order-preserving). -/
theorem rightOrderReal_not_bihomogeneous : ¬BihomogeneousSpace (Topology.WithUpper ℝ) := by
  intro hbi
  obtain ⟨h, h01, h10⟩ := BihomogeneousSpace.out
    (Topology.WithUpper.toUpper (0 : ℝ)) (Topology.WithUpper.toUpper (1 : ℝ))
  have hspec : Topology.WithUpper.toUpper (1 : ℝ) ⤳ Topology.WithUpper.toUpper (0 : ℝ) := by
    rw [Topology.IsUpper.specializes_iff]
    change (0 : ℝ) ≤ 1; norm_num
  have hmap : Topology.WithUpper.toUpper (0 : ℝ) ⤳ Topology.WithUpper.toUpper (1 : ℝ) := by
    have := hspec.map h.continuous
    rwa [h10, h01] at this
  rw [Topology.IsUpper.specializes_iff] at hmap
  change (1 : ℝ) ≤ 0 at hmap
  linarith

/-- `Topology.WithUpper ℝ` has an uncountable homeomorphism group (translations inject `ℝ`). -/
theorem rightOrderReal_not_countableHomeo :
    ¬CountableHomeomorphismGroup (Topology.WithUpper ℝ) := by
  intro hcnt
  have := hcnt.out
  let φ : ℝ → (Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ) :=
    fun c ↦ rightOrderRealOfOrderIso (OrderIso.addRight c)
  have hφ : Injective φ := fun a b hab ↦ by
    have := congrArg (fun k : Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ ↦
      Topology.WithUpper.ofUpper (k (Topology.WithUpper.toUpper 0))) hab
    change (0 : ℝ) + a = (0 : ℝ) + b at this
    linarith
  exact not_countable (hφ.countable)

/-- `Topology.WithUpper ℝ` does not have a torsion homeomorphism group (`x ↦ x + 1`). -/
theorem rightOrderReal_not_torsion : ¬TorsionHomeomorphismGroup (Topology.WithUpper ℝ) := by
  intro htor
  let h := rightOrderRealOfOrderIso (OrderIso.addRight (1 : ℝ))
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ,
      Topology.WithUpper.ofUpper ((h : Topology.WithUpper ℝ → Topology.WithUpper ℝ)^[m]
        (Topology.WithUpper.toUpper 0)) = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change Topology.WithUpper.ofUpper ((h : _)^[m] _) + 1 = _
      rw [ih]; push_cast; rfl
  have h0 := congrArg Topology.WithUpper.ofUpper (congrFun hiter (Topology.WithUpper.toUpper 0))
  rw [hpow n] at h0
  change (n : ℝ) = 0 at h0
  have : (n : ℝ) > 0 := Nat.cast_pos.2 hn
  linarith

/-- `Topology.WithUpper ℝ` fails the homeomorphism fixed-point property (`x ↦ x + 1`). -/
theorem rightOrderReal_not_hfpp : ¬HomeomorphismFixedPointProperty (Topology.WithUpper ℝ) := by
  intro h
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out
    (rightOrderRealOfOrderIso (OrderIso.addRight (1 : ℝ)))
  have e := congrArg Topology.WithUpper.ofUpper hx
  change Topology.WithUpper.ofUpper x + 1 = Topology.WithUpper.ofUpper x at e
  linarith

/-- `Topology.WithUpper ℝ` is not countable dense homogeneous (`ℕ` vs `ℤ`). -/
theorem rightOrderReal_not_cdh : ¬CountableDenseHomogeneousSpace (Topology.WithUpper ℝ) := by
  intro hcdh
  let D₁ : Set (Topology.WithUpper ℝ) := range (fun n : ℕ ↦ Topology.WithUpper.toUpper (n : ℝ))
  let D₂ : Set (Topology.WithUpper ℝ) := range (fun k : ℤ ↦ Topology.WithUpper.toUpper (k : ℝ))
  have hdense : ∀ (D : Set (Topology.WithUpper ℝ)),
      (∀ a : ℝ, ∃ x ∈ D, a < Topology.WithUpper.ofUpper x) → Dense D := fun D hD ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hUo.mem_nhds huU) with
      ⟨a, _, haU⟩ | hUuniv
    · obtain ⟨x, hxD, hax⟩ := hD (Topology.WithUpper.ofUpper a)
      exact ⟨x, haU hax, hxD⟩
    · obtain ⟨x, hxD, _⟩ := hD 0
      exact ⟨x, hUuniv ▸ mem_univ x, hxD⟩
  have hD₁d : Dense D₁ := hdense D₁ fun a ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    exact ⟨Topology.WithUpper.toUpper (n : ℝ), ⟨n, rfl⟩, hn⟩
  have hD₂d : Dense D₂ := hdense D₂ fun a ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    exact ⟨Topology.WithUpper.toUpper ((n : ℤ) : ℝ), ⟨(n : ℤ), rfl⟩, by simpa using hn⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂
    (countable_range _) hD₁d (countable_range _) hD₂d
  have hle : ∀ x y : Topology.WithUpper ℝ, x ≤ y → h x ≤ h y := fun x y hxy ↦ by
    rw [← Topology.IsUpper.specializes_iff] at hxy ⊢
    exact hxy.map h.continuous
  -- `h (toUpper 0)` is a least element of `D₂ = ℤ`, impossible!
  have h0_mem : h (Topology.WithUpper.toUpper (0 : ℝ)) ∈ D₂ :=
    hh ▸ ⟨Topology.WithUpper.toUpper (0 : ℝ), ⟨0, by simp⟩, rfl⟩
  obtain ⟨k₀, hk₀⟩ := h0_mem
  have hprev : Topology.WithUpper.toUpper ((k₀ - 1 : ℤ) : ℝ) ∈ h '' D₁ :=
    hh.symm ▸ ⟨k₀ - 1, rfl⟩
  obtain ⟨x, ⟨n, rfl⟩, hx⟩ := hprev
  have h0le : Topology.WithUpper.toUpper (0 : ℝ) ≤ Topology.WithUpper.toUpper (n : ℝ) := by
    change (0 : ℝ) ≤ (n : ℝ); exact Nat.cast_nonneg n
  have h1 := hle _ _ h0le
  rw [← hk₀, hx] at h1
  change ((k₀ : ℤ) : ℝ) ≤ ((k₀ - 1 : ℤ) : ℝ) at h1
  push_cast at h1
  linarith

/-- `Topology.WithUpper ℝ` does not have a compact-open topological homeomorphism group. -/
theorem rightOrderReal_not_compactOpenHomeoGroup :
    ¬CompactOpenHomeoGroup (Topology.WithUpper ℝ) := by
  intro hco
  let : TopologicalSpace (Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ) :=
    compactOpenHomeoTopology (Topology.WithUpper ℝ)
  let U₀ : Set (Topology.WithUpper ℝ) := Ioi (Topology.WithUpper.toUpper (-1 : ℝ))
  have hU₀o : IsOpen U₀ := isOpen_Ioi
  let W : Set (Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ) :=
    (fun h : Topology.WithUpper ℝ ≃ₜ Topology.WithUpper ℝ ↦ h.symm) ⁻¹'
      (Homeomorph.asContinuousMap ⁻¹' {f : C(Topology.WithUpper ℝ, Topology.WithUpper ℝ) |
        MapsTo f {Topology.WithUpper.toUpper (0 : ℝ)} U₀})
  have hWo : IsOpen W :=
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hU₀o).preimage
      continuous_induced_dom).preimage hco.continuous_symm
  have hreflW : Homeomorph.refl (Topology.WithUpper ℝ) ∈ W := by
    simp only [W, mem_preimage, mem_ofPred_eq, MapsTo, mem_singleton_iff,
      Homeomorph.coe_asContinuousMap, forall_eq]
    change (-1 : ℝ) < 0; norm_num
  rw [isOpen_induced_iff] at hWo
  obtain ⟨V, hVo, hVW⟩ := hWo
  have hreflV : (Homeomorph.refl (Topology.WithUpper ℝ)).asContinuousMap ∈ V := by
    rw [← hVW] at hreflW; exact hreflW
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set (Topology.WithUpper ℝ)) (U : Set (Topology.WithUpper ℝ)) ↦
      {f : C(Topology.WithUpper ℝ, Topology.WithUpper ℝ) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨_, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  let s1 := rightOrderRealOfOrderIso (OrderIso.addRight (1 : ℝ))
  have hs1 : s1.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    obtain ⟨K, _, U, hUo, rfl⟩ := hSsub hs
    have hid : MapsTo (Homeomorph.refl (Topology.WithUpper ℝ)) K U := hreflS _ hs
    intro x hxK
    have hle : x ≤ s1 x := by
      change Topology.WithUpper.ofUpper x ≤ Topology.WithUpper.ofUpper x + 1
      linarith
    exact Topology.IsUpper.isUpperSet_of_isOpen hUo hle (hid hxK)
  have hs1W : s1 ∈ W := hVW ▸ hSV hs1
  have hlt : (-1 : ℝ) < (0 : ℝ) - 1 := hs1W (mem_singleton _)
  linarith

/-! ### 4. Cofinite topology on `ℕ` and Cocountable topology on `ℝ` -/

/-- Any bijection of `X` is an autohomeomorphism of `CofiniteTopology X`. -/
def cofiniteHomeo {X : Type*} (e : X ≃ X) : CofiniteTopology X ≃ₜ CofiniteTopology X where
  toEquiv := (CofiniteTopology.of : X ≃ CofiniteTopology X).symm.trans
    (e.trans (CofiniteTopology.of : X ≃ CofiniteTopology X))
  continuous_toFun := CofiniteTopology.continuous_of_injective
    ((CofiniteTopology.of : X ≃ CofiniteTopology X).symm.trans
      (e.trans (CofiniteTopology.of : X ≃ CofiniteTopology X))).injective
  continuous_invFun := CofiniteTopology.continuous_of_injective
    ((CofiniteTopology.of : X ≃ CofiniteTopology X).symm.trans
      (e.trans (CofiniteTopology.of : X ≃ CofiniteTopology X))).symm.injective

/-- Evaluation of `cofiniteHomeo`. -/
@[simp]
theorem cofiniteHomeo_apply {X : Type*} (e : X ≃ X) (x : CofiniteTopology X) :
    cofiniteHomeo e x = CofiniteTopology.of (e (CofiniteTopology.of.symm x)) := rfl

/-- `CofiniteTopology ℕ` is strongly 2-homogeneous. -/
theorem cofiniteNat_stronglyTwoHomogeneous :
    StronglyTwoHomogeneousSpace (CofiniteTopology ℕ) := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let s₁ : Equiv.Perm ℕ := Equiv.swap (CofiniteTopology.of.symm x₁) (CofiniteTopology.of.symm y₁)
  let s₂ : Equiv.Perm ℕ :=
    Equiv.swap (s₁ (CofiniteTopology.of.symm x₂)) (CofiniteTopology.of.symm y₂)
  refine ⟨cofiniteHomeo (s₁.trans s₂), ?_, ?_⟩
  · apply CofiniteTopology.of.symm.injective
    simp only [cofiniteHomeo_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    have h1 : s₁ (CofiniteTopology.of.symm x₁) = CofiniteTopology.of.symm y₁ :=
      Equiv.swap_apply_left _ _
    have hne : s₁ (CofiniteTopology.of.symm x₂) ≠ CofiniteTopology.of.symm y₁ := fun h ↦
      hx (CofiniteTopology.of.symm.injective (s₁.injective (h1.trans h.symm)))
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm (CofiniteTopology.of.symm.injective.ne hy)
  · apply CofiniteTopology.of.symm.injective
    simp only [cofiniteHomeo_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- `CofiniteTopology ℕ` is strongly locally homogeneous. -/
theorem cofiniteNat_slh : StronglyLocallyHomogeneousSpace (CofiniteTopology ℕ) := by
  refine ⟨fun x W hWo hxW ↦ ⟨W, hWo, hxW, Subset.rfl, fun a ha b hb ↦ ?_⟩⟩
  refine ⟨cofiniteHomeo (Equiv.swap (CofiniteTopology.of.symm a) (CofiniteTopology.of.symm b)),
    ?_, fun z hz ↦ ?_⟩
  · apply CofiniteTopology.of.symm.injective
    simp only [cofiniteHomeo_apply, Equiv.symm_apply_apply]
    exact Equiv.swap_apply_left _ _
  · apply CofiniteTopology.of.symm.injective
    simp only [cofiniteHomeo_apply, Equiv.symm_apply_apply]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hz (CofiniteTopology.of.symm.injective h ▸ ha))
      (fun h ↦ hz (CofiniteTopology.of.symm.injective h ▸ hb))

/-- `CofiniteTopology ℕ` has an uncountable homeomorphism group. -/
theorem cofiniteNat_not_countableHomeo : ¬CountableHomeomorphismGroup (CofiniteTopology ℕ) := by
  intro hcnt
  have := hcnt.out
  let swapPerm (f : ℕ → Bool) : Equiv.Perm ℕ :=
    { toFun := fun k ↦ if f (k / 2) then (if k % 2 = 0 then k + 1 else k - 1) else k
      invFun := fun k ↦ if f (k / 2) then (if k % 2 = 0 then k + 1 else k - 1) else k
      left_inv := fun k ↦ by
        by_cases hfk : f (k / 2) = true
        · by_cases hmod : k % 2 = 0
          · have hdiv : (k + 1) / 2 = k / 2 := by omega
            have hmod' : (k + 1) % 2 ≠ 0 := by omega
            simp [hfk, hmod, hdiv, hmod']
          · have hdiv : (k - 1) / 2 = k / 2 := by omega
            have hmod' : (k - 1) % 2 = 0 := by omega
            have hkpos : 1 ≤ k := by omega
            simp [hfk, hmod, hdiv, hmod', Nat.sub_add_cancel hkpos]
        · simp [hfk]
      right_inv := fun k ↦ by
        by_cases hfk : f (k / 2) = true
        · by_cases hmod : k % 2 = 0
          · have hdiv : (k + 1) / 2 = k / 2 := by omega
            have hmod' : (k + 1) % 2 ≠ 0 := by omega
            simp [hfk, hmod, hdiv, hmod']
          · have hdiv : (k - 1) / 2 = k / 2 := by omega
            have hmod' : (k - 1) % 2 = 0 := by omega
            have hkpos : 1 ≤ k := by omega
            simp [hfk, hmod, hdiv, hmod', Nat.sub_add_cancel hkpos]
        · simp [hfk] }
  let φ : (ℕ → Bool) → (CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ) :=
    fun f ↦ cofiniteHomeo (swapPerm f)
  have hφ : Injective φ := fun f g hfg ↦ by
    funext n
    have hpt := congrArg (fun k : CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ ↦
      CofiniteTopology.of.symm (k (CofiniteTopology.of (2 * n)))) hfg
    simp only [φ, cofiniteHomeo_apply, Equiv.symm_apply_apply] at hpt
    have hdiv : (2 * n) / 2 = n := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    simp only [swapPerm, Equiv.coe_fn_mk, hdiv, hmod, ↓reduceIte] at hpt
    cases hf : f n <;> cases hg : g n
    · rfl
    · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hpt; omega
    · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hpt; omega
    · rfl
  have : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases hb : g n n <;> simp [hb] at hnn

/-- `CofiniteTopology ℕ` does not have a torsion homeomorphism group. -/
theorem cofiniteNat_not_torsion : ¬TorsionHomeomorphismGroup (CofiniteTopology ℕ) := by
  intro htor
  let σ : Equiv.Perm ℕ :=
    Equiv.intEquivNat.symm.trans ((Equiv.addRight (1 : ℤ)).trans Equiv.intEquivNat)
  let h : CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ := cofiniteHomeo σ
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, CofiniteTopology.of.symm
      ((h : CofiniteTopology ℕ → CofiniteTopology ℕ)^[m]
        (CofiniteTopology.of (Equiv.intEquivNat 0))) = Equiv.intEquivNat m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp only [h, cofiniteHomeo_apply, Equiv.symm_apply_apply]
      rw [ih]
      simp [σ]
  have h0 := (hpow n).symm.trans
    (congrArg CofiniteTopology.of.symm (congrFun hiter (CofiniteTopology.of (Equiv.intEquivNat 0))))
  have h1 : (n : ℤ) = (0 : ℤ) := Equiv.intEquivNat.injective (by simpa using h0)
  omega

/-- `CofiniteTopology ℕ` fails the homeomorphism fixed-point property. -/
theorem cofiniteNat_not_hfpp : ¬HomeomorphismFixedPointProperty (CofiniteTopology ℕ) := by
  intro h
  let σ : Equiv.Perm ℕ :=
    { toFun := fun k ↦ if k % 2 = 0 then k + 1 else k - 1
      invFun := fun k ↦ if k % 2 = 0 then k + 1 else k - 1
      left_inv := fun k ↦ by
        by_cases hm : k % 2 = 0
        · have : (k + 1) % 2 ≠ 0 := by omega
          simp [hm, this]
        · have : (k - 1) % 2 = 0 := by omega
          have hk : 1 ≤ k := by omega
          simp [hm, this, Nat.sub_add_cancel hk]
      right_inv := fun k ↦ by
        by_cases hm : k % 2 = 0
        · have : (k + 1) % 2 ≠ 0 := by omega
          simp [hm, this]
        · have : (k - 1) % 2 = 0 := by omega
          have hk : 1 ≤ k := by omega
          simp [hm, this, Nat.sub_add_cancel hk] }
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out (cofiniteHomeo σ)
  have h1 := congrArg CofiniteTopology.of.symm hx
  simp only [cofiniteHomeo_apply, Equiv.symm_apply_apply] at h1
  set k := CofiniteTopology.of.symm x
  change (if k % 2 = 0 then k + 1 else k - 1) = k at h1
  by_cases hm : k % 2 = 0
  · simp [hm] at h1
  · simp [hm] at h1; omega

/-- `CofiniteTopology ℕ` is not countable dense homogeneous (`univ` vs `{0}ᶜ`). -/
theorem cofiniteNat_not_cdh : ¬CountableDenseHomogeneousSpace (CofiniteTopology ℕ) := by
  intro hcdh
  have hinf : ({CofiniteTopology.of (0 : ℕ)}ᶜ : Set (CofiniteTopology ℕ)).Infinite :=
    (finite_singleton _).infinite_compl
  have hd : Dense ({CofiniteTopology.of (0 : ℕ)}ᶜ : Set (CofiniteTopology ℕ)) :=
    CofiniteTopology.dense_of_infinite hinf
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out univ {CofiniteTopology.of (0 : ℕ)}ᶜ
    (Set.to_countable _) dense_univ (Set.to_countable _) hd
  have hsurj : h '' univ = univ := image_univ.trans h.surjective.range_eq
  rw [hsurj] at hh
  have : CofiniteTopology.of (0 : ℕ) ∈
      ({CofiniteTopology.of (0 : ℕ)}ᶜ : Set (CofiniteTopology ℕ)) :=
    hh ▸ mem_univ _
  exact this rfl

/-- On `CofiniteTopology ℕ`, the compact-open topology on `Homeo` equals the pointwise
convergence topology (since `{h | h x = y} = S({x}ᶜ, {y}ᶜ)`), hence is a topological group! -/
theorem cofiniteNat_compactOpenHomeoGroup : CompactOpenHomeoGroup (CofiniteTopology ℕ) := by
  let : TopologicalSpace (CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ) :=
    compactOpenHomeoTopology (CofiniteTopology ℕ)
  have hsub : ∀ x y : CofiniteTopology ℕ,
      IsOpen {h : CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ | h x = y} := fun x y ↦ by
    have hK : IsCompact ({x}ᶜ : Set (CofiniteTopology ℕ)) := CofiniteTopology.isCompact _
    have hU : IsOpen ({y}ᶜ : Set (CofiniteTopology ℕ)) := isClosed_singleton.isOpen_compl
    have heq : {h : CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ | h x = y} =
        Homeomorph.asContinuousMap ⁻¹'
          {f : C(CofiniteTopology ℕ, CofiniteTopology ℕ) | MapsTo f {x}ᶜ {y}ᶜ} := by
      ext h
      simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap,
        mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hxy z hzx hzy
        exact hzx (h.injective (hzy.trans hxy.symm))
      · intro hm
        by_contra hne
        have h1 : h.symm y ≠ x := fun heq ↦ hne (by rw [← heq, h.apply_symm_apply])
        have h2 := hm h1
        rw [h.apply_symm_apply] at h2
        exact h2 rfl
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage continuous_induced_dom
  have hcont_iff : ∀ {Y : Type} [TopologicalSpace Y]
      (φ : Y → (CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ)),
      Continuous φ ↔ ∀ x y : CofiniteTopology ℕ, IsOpen {p : Y | φ p x = y} := fun {Y} _ φ ↦ by
    constructor
    · intro hφ x y
      exact (hsub x y).preimage hφ
    · intro hopen
      rw [continuous_induced_rng]
      change Continuous (fun p : Y ↦ (φ p).asContinuousMap)
      rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
      rintro _ ⟨K, _, U, hUo, rfl⟩
      by_cases hUemp : U = ∅
      · subst hUemp
        by_cases hKemp : K = ∅
        · subst hKemp
          have : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f | MapsTo f ∅ ∅} = univ := by
            ext p; simp [MapsTo]
          rw [this]; exact isOpen_univ
        · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hKemp
          have : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f | MapsTo f K ∅} = ∅ := by
            ext p; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hm; exact hm hx₀
          rw [this]; exact isOpen_empty
      · have hUfin : Uᶜ.Finite := by
          have hc : IsClosed Uᶜ := hUo.isClosed_compl
          rcases _root_.CofiniteTopology.isClosed_iff.1 hc with h | h
          · exact absurd (by rw [← compl_compl U, h, compl_univ]) hUemp
          · exact h
        have heq : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f | MapsTo f K U} =
            ⋂ y ∈ Uᶜ, ⋃ z ∈ Kᶜ, {p : Y | φ p z = y} := by
          ext p
          simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap,
            mem_iInter, mem_iUnion, mem_compl_iff]
          constructor
          · intro hm y hyU
            refine ⟨(φ p).symm y, fun hmem ↦ hyU ?_, (φ p).apply_symm_apply y⟩
            have := hm hmem
            rwa [(φ p).apply_symm_apply] at this
          · intro hall x hxK
            by_contra hnot
            obtain ⟨z, hzK, hzeq⟩ := hall (φ p x) hnot
            exact hzK ((φ p).injective hzeq ▸ hxK)
        rw [heq]
        exact hUfin.isOpen_biInter fun y _ ↦ isOpen_biUnion fun z _ ↦ hopen z y
  refine ⟨?_, ?_⟩
  · rw [hcont_iff]
    intro x z
    have heq : {p : (CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ) ×
          (CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ) | (p.1.trans p.2) x = z} =
        ⋃ y : CofiniteTopology ℕ, ({f | f x = y} ×ˢ {g | g y = z}) := by
      ext ⟨f, g⟩; simp
    rw [heq]
    exact isOpen_iUnion fun y ↦ (hsub x y).prod (hsub y z)
  · rw [hcont_iff]
    intro x y
    have heq : {h : CofiniteTopology ℕ ≃ₜ CofiniteTopology ℕ | h.symm x = y} =
        {h | h y = x} := by
      ext h
      change h.symm x = y ↔ h y = x
      rw [Homeomorph.symm_apply_eq, eq_comm]
    rw [heq]
    exact hsub y x

/-- Any bijection of `X` is an autohomeomorphism of `CocountableTopology X`. -/
def cocountableHomeo {X : Type*} (e : X ≃ X) :
    CocountableTopology X ≃ₜ CocountableTopology X where
  toEquiv := (CocountableTopology.of (X := X)).symm.trans
    (e.trans (CocountableTopology.of (X := X)))
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    rcases CocountableTopology.isClosed_iff.1 hs with rfl | hcnt
    · exact isClosed_univ
    · exact CocountableTopology.isClosed_iff.2 (Or.inr (hcnt.preimage
        ((CocountableTopology.of (X := X)).symm.trans
          (e.trans (CocountableTopology.of (X := X)))).injective))
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    rcases CocountableTopology.isClosed_iff.1 hs with rfl | hcnt
    · exact isClosed_univ
    · exact CocountableTopology.isClosed_iff.2 (Or.inr (hcnt.preimage
        ((CocountableTopology.of (X := X)).symm.trans
          (e.trans (CocountableTopology.of (X := X)))).symm.injective))

/-- `CocountableTopology ℝ` is strongly 2-homogeneous. -/
theorem cocountableReal_stronglyTwoHomogeneous :
    StronglyTwoHomogeneousSpace (CocountableTopology ℝ) := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  classical
  let s₁ : Equiv.Perm ℝ :=
    Equiv.swap (CocountableTopology.of.symm x₁) (CocountableTopology.of.symm y₁)
  let s₂ : Equiv.Perm ℝ :=
    Equiv.swap (s₁ (CocountableTopology.of.symm x₂)) (CocountableTopology.of.symm y₂)
  refine ⟨cocountableHomeo (s₁.trans s₂), ?_, ?_⟩
  · apply CocountableTopology.of.symm.injective
    change s₂ (s₁ (CocountableTopology.of.symm x₁)) = CocountableTopology.of.symm y₁
    have h1 : s₁ (CocountableTopology.of.symm x₁) = CocountableTopology.of.symm y₁ :=
      Equiv.swap_apply_left _ _
    have hne : s₁ (CocountableTopology.of.symm x₂) ≠ CocountableTopology.of.symm y₁ := fun h ↦
      hx (CocountableTopology.of.symm.injective (s₁.injective (h1.trans h.symm)))
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm (CocountableTopology.of.symm.injective.ne hy)
  · apply CocountableTopology.of.symm.injective
    change s₂ (s₁ (CocountableTopology.of.symm x₂)) = CocountableTopology.of.symm y₂
    exact Equiv.swap_apply_left _ _

/-- `CocountableTopology ℝ` is strongly locally homogeneous. -/
theorem cocountableReal_slh : StronglyLocallyHomogeneousSpace (CocountableTopology ℝ) := by
  refine ⟨fun x W hWo hxW ↦ ⟨W, hWo, hxW, Subset.rfl, fun a ha b hb ↦ ?_⟩⟩
  classical
  refine ⟨cocountableHomeo
      (Equiv.swap (CocountableTopology.of.symm a) (CocountableTopology.of.symm b)),
    ?_, fun z hz ↦ ?_⟩
  · apply CocountableTopology.of.symm.injective
    change Equiv.swap _ _ (CocountableTopology.of.symm a) = CocountableTopology.of.symm b
    exact Equiv.swap_apply_left _ _
  · apply CocountableTopology.of.symm.injective
    change Equiv.swap _ _ (CocountableTopology.of.symm z) = CocountableTopology.of.symm z
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hz (CocountableTopology.of.symm.injective h ▸ ha))
      (fun h ↦ hz (CocountableTopology.of.symm.injective h ▸ hb))

/-- `CocountableTopology ℝ` is vacuously countable dense homogeneous (no countable set is dense). -/
theorem cocountableReal_cdh : CountableDenseHomogeneousSpace (CocountableTopology ℝ) := by
  refine ⟨fun D₁ _ hD₁c hD₁d _ _ ↦ ?_⟩
  exfalso
  have hcl : IsClosed D₁ := CocountableTopology.isClosed_iff.2 (Or.inr hD₁c)
  have huniv : D₁ = univ := hcl.closure_eq.symm.trans hD₁d.closure_eq
  have : Countable ℝ := by
    have : Countable (univ : Set (CocountableTopology ℝ)) := huniv ▸ hD₁c.to_subtype
    have : Countable (CocountableTopology ℝ) := Countable.of_equiv _ (Equiv.Set.univ _)
    exact Countable.of_equiv _ CocountableTopology.of.symm
  exact not_countable this

/-- `CocountableTopology ℝ` has an uncountable homeomorphism group. -/
theorem cocountableReal_not_countableHomeo :
    ¬CountableHomeomorphismGroup (CocountableTopology ℝ) := by
  intro hcnt
  have := hcnt.out
  let φ : ℝ → (CocountableTopology ℝ ≃ₜ CocountableTopology ℝ) :=
    fun c ↦ cocountableHomeo (Equiv.addRight c)
  have hφ : Injective φ := fun a b hab ↦ by
    have := congrArg (fun k : CocountableTopology ℝ ≃ₜ CocountableTopology ℝ ↦
      CocountableTopology.of.symm (k (CocountableTopology.of (0 : ℝ)))) hab
    change (0 : ℝ) + a = (0 : ℝ) + b at this
    linarith
  exact not_countable hφ.countable

/-- `CocountableTopology ℝ` does not have a torsion homeomorphism group. -/
theorem cocountableReal_not_torsion : ¬TorsionHomeomorphismGroup (CocountableTopology ℝ) := by
  intro htor
  let h : CocountableTopology ℝ ≃ₜ CocountableTopology ℝ :=
    cocountableHomeo (Equiv.addRight (1 : ℝ))
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, CocountableTopology.of.symm
      ((h : CocountableTopology ℝ → CocountableTopology ℝ)^[m]
        (CocountableTopology.of (0 : ℝ))) = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change CocountableTopology.of.symm ((h : _)^[m] _) + 1 = _
      rw [ih]; push_cast; rfl
  have h0 := (hpow n).symm.trans
    (congrArg CocountableTopology.of.symm (congrFun hiter (CocountableTopology.of (0 : ℝ))))
  change (n : ℝ) = (0 : ℝ) at h0
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  linarith

/-- `CocountableTopology ℝ` fails the homeomorphism fixed-point property. -/
theorem cocountableReal_not_hfpp : ¬HomeomorphismFixedPointProperty (CocountableTopology ℝ) := by
  intro h
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out (cocountableHomeo (Equiv.addRight (1 : ℝ)))
  have h1 := congrArg CocountableTopology.of.symm hx
  change CocountableTopology.of.symm x + 1 = CocountableTopology.of.symm x at h1
  linarith

/-- Inversion is discontinuous in the compact-open topology on `Homeo(CocountableTopology ℝ)`
(via a 3-cycle `0 ↦ z ↦ y ↦ 0`). -/
theorem cocountableReal_not_compactOpenHomeoGroup :
    ¬CompactOpenHomeoGroup (CocountableTopology ℝ) := by
  intro hco
  let : TopologicalSpace (CocountableTopology ℝ ≃ₜ CocountableTopology ℝ) :=
    compactOpenHomeoTopology (CocountableTopology ℝ)
  let Npos : Set (CocountableTopology ℝ) :=
    range (fun n : ℕ ↦ CocountableTopology.of ((n + 1 : ℕ) : ℝ))
  let U₀ : Set (CocountableTopology ℝ) := Nposᶜ
  have hU₀o : IsOpen U₀ := by
    rw [← isClosed_compl_iff, compl_compl]
    exact CocountableTopology.isClosed_iff.2 (Or.inr (countable_range _))
  let p0 : CocountableTopology ℝ := CocountableTopology.of (0 : ℝ)
  let W : Set (CocountableTopology ℝ ≃ₜ CocountableTopology ℝ) :=
    (fun h : CocountableTopology ℝ ≃ₜ CocountableTopology ℝ ↦ h.symm) ⁻¹'
      (Homeomorph.asContinuousMap ⁻¹' {f : C(CocountableTopology ℝ, CocountableTopology ℝ) |
        MapsTo f {p0} U₀})
  have hWo : IsOpen W :=
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hU₀o).preimage
      continuous_induced_dom).preimage hco.continuous_symm
  have hreflW : Homeomorph.refl (CocountableTopology ℝ) ∈ W := by
    simp only [W, mem_preimage, mem_ofPred_eq, MapsTo, mem_singleton_iff,
      Homeomorph.coe_asContinuousMap, forall_eq, U₀, mem_compl_iff]
    rintro ⟨n, hn⟩
    have h1 := congrArg CocountableTopology.of.symm hn
    change ((n + 1 : ℕ) : ℝ) = 0 at h1
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    linarith
  rw [isOpen_induced_iff] at hWo
  obtain ⟨V, hVo, hVW⟩ := hWo
  have hreflV : (Homeomorph.refl (CocountableTopology ℝ)).asContinuousMap ∈ V := by
    rw [← hVW] at hreflW; exact hreflW
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set (CocountableTopology ℝ)) (U : Set (CocountableTopology ℝ)) ↦
      {f : C(CocountableTopology ℝ, CocountableTopology ℝ) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨hSfin, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  have hKU : ∀ s : S, ∃ K U : Set (CocountableTopology ℝ),
      IsCompact K ∧ IsOpen U ∧ s.val = {f : C(CocountableTopology ℝ, CocountableTopology ℝ) |
        MapsTo f K U} := fun s ↦ by
    obtain ⟨K, hKc, U, hUo, hse⟩ := hSsub s.property
    exact ⟨K, U, hKc, hUo, hse.symm⟩
  choose Kf Uf hKf hUf hs_eq using hKU
  have : Finite S := hSfin.to_subtype
  have hKf_fin : ∀ s : S, (Kf s).Finite := fun s ↦
    CocountableTopology.isCompact_iff_finite.1 (hKf s)
  let F : Set (CocountableTopology ℝ) := ⋃ s : S, Kf s
  let B : Set (CocountableTopology ℝ) :=
    ⋃ s : S, if Uf s = ∅ then (∅ : Set (CocountableTopology ℝ)) else (Uf s)ᶜ
  have hFfin : F.Finite := finite_iUnion hKf_fin
  have hBcnt : B.Countable := countable_iUnion fun s ↦ by
    by_cases hUe : Uf s = ∅
    · simp [hUe]
    · simp only [hUe, ↓reduceIte]
      rcases CocountableTopology.isClosed_iff.1 (hUf s).isClosed_compl with h | h
      · exact absurd (by rw [← compl_compl (Uf s), h, compl_univ]) hUe
      · exact h
  have hNpos_inf : Npos.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by
    have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := CocountableTopology.of.injective hab
    have : (a + 1 : ℕ) = (b + 1 : ℕ) := Nat.cast_injective h1
    omega
  obtain ⟨y, hyN, hyF⟩ := (hNpos_inf.sdiff hFfin).nonempty
  have hy0 : y ≠ p0 := by
    obtain ⟨n, rfl⟩ := hyN
    intro h
    have h1 : ((n + 1 : ℕ) : ℝ) = 0 := CocountableTopology.of.injective h
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    linarith
  have hbad_cnt : (F ∪ B ∪ {p0, y}).Countable :=
    (hFfin.countable.union hBcnt).union ((countable_singleton y).insert p0)
  have hex_z : ∃ z : CocountableTopology ℝ, z ∉ F ∪ B ∪ {p0, y} := by
    by_contra hall
    push Not at hall
    have huniv : F ∪ B ∪ {p0, y} = univ := eq_univ_iff_forall.2 hall
    have : Countable ℝ := by
      have : Countable (univ : Set (CocountableTopology ℝ)) := huniv ▸ hbad_cnt.to_subtype
      have : Countable (CocountableTopology ℝ) := Countable.of_equiv _ (Equiv.Set.univ _)
      exact Countable.of_equiv _ CocountableTopology.of.symm
    exact not_countable this
  obtain ⟨z, hz⟩ := hex_z
  have hzF : z ∉ F := fun h ↦ hz (Or.inl (Or.inl h))
  have hzB : z ∉ B := fun h ↦ hz (Or.inl (Or.inr h))
  have hz0 : z ≠ p0 := fun h ↦ hz (Or.inr (Or.inl h))
  have hzy : z ≠ y := fun h ↦ hz (Or.inr (Or.inr h))
  classical
  let τ : Equiv.Perm ℝ :=
    (Equiv.swap (CocountableTopology.of.symm y) (CocountableTopology.of.symm z)).trans
      (Equiv.swap (0 : ℝ) (CocountableTopology.of.symm z))
  let h : CocountableTopology ℝ ≃ₜ CocountableTopology ℝ := cocountableHomeo τ
  have h_p0 : h p0 = z := by
    apply CocountableTopology.of.symm.injective
    change Equiv.swap (0 : ℝ) (CocountableTopology.of.symm z)
      (Equiv.swap (CocountableTopology.of.symm y) (CocountableTopology.of.symm z) 0) =
      CocountableTopology.of.symm z
    have h0y : (0 : ℝ) ≠ CocountableTopology.of.symm y :=
      fun heq ↦ hy0 (CocountableTopology.of.symm.injective heq.symm)
    have h0z : (0 : ℝ) ≠ CocountableTopology.of.symm z :=
      fun heq ↦ hz0 (CocountableTopology.of.symm.injective heq.symm)
    rw [Equiv.swap_apply_of_ne_of_ne h0y h0z, Equiv.swap_apply_left]
  have h_y : h y = p0 := by
    apply CocountableTopology.of.symm.injective
    change Equiv.swap (0 : ℝ) (CocountableTopology.of.symm z)
      (Equiv.swap (CocountableTopology.of.symm y) (CocountableTopology.of.symm z)
        (CocountableTopology.of.symm y)) = 0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h_fix : ∀ x : CocountableTopology ℝ, x ≠ p0 → x ≠ y → x ≠ z → h x = x :=
    fun x hx0 hxy hxz ↦ by
      apply CocountableTopology.of.symm.injective
      change Equiv.swap (0 : ℝ) (CocountableTopology.of.symm z)
        (Equiv.swap (CocountableTopology.of.symm y) (CocountableTopology.of.symm z)
          (CocountableTopology.of.symm x)) = CocountableTopology.of.symm x
      rw [Equiv.swap_apply_of_ne_of_ne (CocountableTopology.of.symm.injective.ne hxy)
            (CocountableTopology.of.symm.injective.ne hxz),
          Equiv.swap_apply_of_ne_of_ne
            (show CocountableTopology.of.symm x ≠ 0 from
              fun heq ↦ hx0 (CocountableTopology.of.symm.injective heq))
            (CocountableTopology.of.symm.injective.ne hxz)]
  have hhS : h.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    let si : S := ⟨s, hs⟩
    change h.asContinuousMap ∈ si.val
    rw [hs_eq si]
    intro x hxK
    have hid := hreflS s hs
    change (Homeomorph.refl _).asContinuousMap ∈ si.val at hid
    rw [hs_eq si] at hid
    have hxU : x ∈ Uf si := hid hxK
    have hxF : x ∈ F := mem_iUnion.2 ⟨si, hxK⟩
    by_cases hx0 : x = p0
    · subst hx0
      have hUne : Uf si ≠ ∅ := fun hUe ↦ by rw [hUe] at hxU; exact hxU
      change h p0 ∈ Uf si
      rw [h_p0]
      by_contra hnot
      refine hzB (mem_iUnion.2 ⟨si, ?_⟩)
      simp only [hUne, ↓reduceIte]
      exact hnot
    · have hxy : x ≠ y := fun heq ↦ hyF (heq ▸ hxF)
      have hxz : x ≠ z := fun heq ↦ hzF (heq ▸ hxF)
      change h x ∈ Uf si
      rw [h_fix x hx0 hxy hxz]
      exact hxU
  have hhW : h ∈ W := by rw [← hVW]; exact hSV hhS
  have h0U : h.symm p0 ∈ U₀ := hhW (mem_singleton _)
  have hsymm0 : h.symm p0 = y := by
    apply h.injective
    rw [h.apply_symm_apply]
    exact h_y.symm
  rw [hsymm0] at h0U
  exact h0U hyN

/-! ### 5. Real line (`ℝ`), Unit interval (`[0, 1]`), Half-open interval (`[0, 1)`), and `ℚ` -/

/-- `ℝ` is strongly 2-homogeneous (via affine homeomorphisms). -/
theorem real_stronglyTwoHomogeneous : StronglyTwoHomogeneousSpace ℝ := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let a : ℝ := (y₂ - y₁) / (x₂ - x₁)
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.2 hy.symm) (sub_ne_zero.2 hx.symm)
  let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight (y₁ - a * x₁))
  refine ⟨h, ?_, ?_⟩
  · change a * x₁ + (y₁ - a * x₁) = y₁; ring
  · change a * x₂ + (y₁ - a * x₁) = y₂
    have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.2 hx.symm
    have : a * (x₂ - x₁) = y₂ - y₁ := div_mul_cancel₀ _ hdx
    linarith

/-- `ℝ` is strongly locally homogeneous (via piecewise-linear bump homeomorphisms on `(c, d)`). -/
theorem real_slh : StronglyLocallyHomogeneousSpace ℝ := by
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hxW
  refine ⟨Ioo (x - ε) (x + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_, fun a ha b hb ↦ ?_⟩
  · intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · set c := x - ε
    set d := x + ε
    have hca : c < a := ha.1
    have had : a < d := ha.2
    have hcb : c < b := hb.1
    have hbd : b < d := hb.2
    let f : ℝ → ℝ := fun t ↦
      if t ≤ c then t
      else if t ≤ a then c + ((b - c) / (a - c)) * (t - c)
      else if t ≤ d then b + ((d - b) / (d - a)) * (t - a)
      else t
    let g : ℝ → ℝ := fun t ↦
      if t ≤ c then t
      else if t ≤ b then c + ((a - c) / (b - c)) * (t - c)
      else if t ≤ d then a + ((d - a) / (d - b)) * (t - b)
      else t
    have h1pos : 0 < (b - c) / (a - c) := div_pos (sub_pos.2 hcb) (sub_pos.2 hca)
    have h2pos : 0 < (d - b) / (d - a) := div_pos (sub_pos.2 hbd) (sub_pos.2 had)
    have h1pos' : 0 < (a - c) / (b - c) := div_pos (sub_pos.2 hca) (sub_pos.2 hcb)
    have h2pos' : 0 < (d - a) / (d - b) := div_pos (sub_pos.2 had) (sub_pos.2 hbd)
    have hca0 : a - c ≠ 0 := (sub_pos.2 hca).ne'
    have hcb0 : b - c ≠ 0 := (sub_pos.2 hcb).ne'
    have had0 : d - a ≠ 0 := (sub_pos.2 had).ne'
    have hbd0 : d - b ≠ 0 := (sub_pos.2 hbd).ne'
    have hcont_f : Continuous f := by
      have h1 : ContinuousOn (fun t ↦ t) (Iic c) := continuousOn_id
      have h2 : ContinuousOn (fun t ↦ c + ((b - c) / (a - c)) * (t - c)) (Icc c a) :=
        by fun_prop
      have h3 : ContinuousOn (fun t ↦ b + ((d - b) / (d - a)) * (t - a)) (Icc a d) :=
        by fun_prop
      have h4 : ContinuousOn (fun t ↦ t) (Ici d) := continuousOn_id
      -- Use piecewise gluing at `c`, `a`, `d` via `Continuous.if_le`!
      have hg1 : Continuous (fun t ↦ if t ≤ d then b + ((d - b) / (d - a)) * (t - a) else t) := by
        refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
        intro t ht; rw [ht]; field_simp [had0]; ring
      have hg2 : Continuous (fun t ↦ if t ≤ a then c + ((b - c) / (a - c)) * (t - c) else
          if t ≤ d then b + ((d - b) / (d - a)) * (t - a) else t) := by
        refine Continuous.if_le (by fun_prop) hg1 continuous_id continuous_const ?_
        intro t ht; rw [ht]; simp only [had.le, ↓reduceIte]; field_simp [hca0]; ring
      refine Continuous.if_le continuous_id hg2 continuous_id continuous_const ?_
      intro t ht; rw [ht]; simp only [hca.le, ↓reduceIte]; ring
    have hcont_g : Continuous g := by
      have hg1 : Continuous (fun t ↦ if t ≤ d then a + ((d - a) / (d - b)) * (t - b) else t) := by
        refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
        intro t ht; rw [ht]; field_simp [hbd0]; ring
      have hg2 : Continuous (fun t ↦ if t ≤ b then c + ((a - c) / (b - c)) * (t - c) else
          if t ≤ d then a + ((d - a) / (d - b)) * (t - b) else t) := by
        refine Continuous.if_le (by fun_prop) hg1 continuous_id continuous_const ?_
        intro t ht; rw [ht]; simp only [hbd.le, ↓reduceIte]; field_simp [hcb0]; ring
      refine Continuous.if_le continuous_id hg2 continuous_id continuous_const ?_
      intro t ht; rw [ht]; simp only [hcb.le, ↓reduceIte]; ring
    have hfg : LeftInverse g f := fun t ↦ by
      by_cases htc : t ≤ c
      · simp [f, g, htc]
      · by_cases hta : t ≤ a
        · have h1 : c < c + ((b - c) / (a - c)) * (t - c) := by
            have := mul_pos h1pos (sub_pos.2 (not_le.1 htc)); linarith
          have h2 : c + ((b - c) / (a - c)) * (t - c) ≤ b := by
            have : ((b - c) / (a - c)) * (t - c) ≤ ((b - c) / (a - c)) * (a - c) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hta c) h1pos.le
            rw [div_mul_cancel₀ _ hca0] at this; linarith
          simp only [f, g, htc, hta, not_le.2 h1, h2, ↓reduceIte]
          field_simp [hca0, hcb0]; ring
        · by_cases htd : t ≤ d
          · have h1 : b < b + ((d - b) / (d - a)) * (t - a) := by
              have := mul_pos h2pos (sub_pos.2 (not_le.1 hta)); linarith
            have h2 : b + ((d - b) / (d - a)) * (t - a) ≤ d := by
              have : ((d - b) / (d - a)) * (t - a) ≤ ((d - b) / (d - a)) * (d - a) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right htd a) h2pos.le
              rw [div_mul_cancel₀ _ had0] at this; linarith
            have h1c : c < b + ((d - b) / (d - a)) * (t - a) := hcb.trans h1
            simp only [f, g, htc, hta, htd, not_le.2 h1c, not_le.2 h1, h2, ↓reduceIte]
            field_simp [had0, hbd0]; ring
          · have htb : ¬t ≤ b := fun h ↦ htd (h.trans hbd.le)
            simp [f, g, htc, hta, htd, htb]
    have hgf : RightInverse g f := fun t ↦ by
      by_cases htc : t ≤ c
      · simp [f, g, htc]
      · by_cases htb : t ≤ b
        · have h1 : c < c + ((a - c) / (b - c)) * (t - c) := by
            have := mul_pos h1pos' (sub_pos.2 (not_le.1 htc)); linarith
          have h2 : c + ((a - c) / (b - c)) * (t - c) ≤ a := by
            have : ((a - c) / (b - c)) * (t - c) ≤ ((a - c) / (b - c)) * (b - c) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right htb c) h1pos'.le
            rw [div_mul_cancel₀ _ hcb0] at this; linarith
          simp only [f, g, htc, htb, not_le.2 h1, h2, ↓reduceIte]
          field_simp [hca0, hcb0]; ring
        · by_cases htd : t ≤ d
          · have h1 : a < a + ((d - a) / (d - b)) * (t - b) := by
              have := mul_pos h2pos' (sub_pos.2 (not_le.1 htb)); linarith
            have h2 : a + ((d - a) / (d - b)) * (t - b) ≤ d := by
              have : ((d - a) / (d - b)) * (t - b) ≤ ((d - a) / (d - b)) * (d - b) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right htd b) h2pos'.le
              rw [div_mul_cancel₀ _ hbd0] at this; linarith
            have h1c : c < a + ((d - a) / (d - b)) * (t - b) := hca.trans h1
            simp only [f, g, htc, htb, htd, not_le.2 h1c, not_le.2 h1, h2, ↓reduceIte]
            field_simp [had0, hbd0]; ring
          · have hta : ¬t ≤ a := fun h ↦ htd (h.trans had.le)
            simp [f, g, htc, htb, htd, hta]
    refine ⟨⟨⟨f, g, hfg, hgf⟩, hcont_f, hcont_g⟩, ?_, fun z hz ↦ ?_⟩
    · change f a = b
      simp only [f, not_le.2 hca, le_rfl, ↓reduceIte]
      field_simp [hca0]; ring
    · change f z = z
      rw [mem_Ioo, not_and_or] at hz
      rcases hz with hzc | hzd
      · simp [f, not_lt.1 hzc]
      · have hzc' : ¬z ≤ c := fun h ↦ hzd (lt_of_le_of_lt h (hca.trans had))
        have hza' : ¬z ≤ a := fun h ↦ hzd (lt_of_le_of_lt h had)
        by_cases hzd_eq : z = d
        · subst hzd_eq
          simp only [f, hzc', hza', le_rfl, ↓reduceIte]
          field_simp [had0]; ring
        · have hzd' : ¬z ≤ d := not_le.2 (lt_of_le_of_ne (not_lt.1 hzd) (Ne.symm hzd_eq))
          simp [f, hzc', hza', hzd']

/-- `ℝ` has an uncountable homeomorphism group. -/
theorem real_not_countableHomeo : ¬CountableHomeomorphismGroup ℝ := by
  intro hcnt
  have := hcnt.out
  let φ : ℝ → (ℝ ≃ₜ ℝ) := fun c ↦ Homeomorph.addRight c
  have hφ : Injective φ := fun a b hab ↦ by
    have := congrArg (fun k : ℝ ≃ₜ ℝ ↦ k 0) hab
    simpa [φ] using this
  exact not_countable hφ.countable

/-- `ℝ` does not have a torsion homeomorphism group (`x ↦ x + 1`). -/
theorem real_not_torsion : ¬TorsionHomeomorphismGroup ℝ := by
  intro htor
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (Homeomorph.addRight (1 : ℝ))
  have hpow : ∀ m : ℕ, ((Homeomorph.addRight (1 : ℝ) : ℝ → ℝ)^[m] 0) = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((Homeomorph.addRight (1 : ℝ) : ℝ → ℝ)^[m] 0) + 1 = _
      rw [ih]; push_cast; rfl
  have h0 : (n : ℝ) = 0 := (hpow n).symm.trans (congrFun hiter (0 : ℝ))
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  linarith

/-- `ℝ` has a compact-open topological homeomorphism group (Arens's theorem on `ℝ`, using
monotonicity of autohomeomorphisms of `ℝ`). -/
theorem real_compactOpenHomeoGroup : CompactOpenHomeoGroup ℝ := by
  let : TopologicalSpace (ℝ ≃ₜ ℝ) := compactOpenHomeoTopology ℝ
  refine ⟨?_, ?_⟩
  · -- Composition is continuous since `ℝ` is locally compact.
    rw [continuous_induced_rng]
    have h1 : Continuous (fun p : (ℝ ≃ₜ ℝ) × (ℝ ≃ₜ ℝ) ↦
        (p.1.asContinuousMap, p.2.asContinuousMap)) := by
      have hcoe : Continuous (Homeomorph.asContinuousMap :
          (ℝ ≃ₜ ℝ) → C(ℝ, ℝ)) :=
        continuous_induced_dom
      exact (hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd)
    have h2 : Continuous (fun q : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ q.2.comp q.1) :=
      ContinuousMap.continuous_comp'
    convert h2.comp h1 using 1
    funext ⟨f, g⟩; ext x; rfl
  · -- Inversion is continuous: check preimage of every subbasic `S(K, U)` is open via IVT.
    rw [continuous_induced_rng]
    change Continuous (fun h : ℝ ≃ₜ ℝ ↦ h.symm.asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    -- For each `y ∈ K`, `x = f₀.symm y ∈ U` has `[x - ε, x + ε] ⊆ U` with `y` strictly between
    -- `f₀ (x - ε)` and `f₀ (x + ε)`.
    have hloc : ∀ y ∈ K, ∃ (p q a b : ℝ), p < q ∧ Icc p q ⊆ U ∧ a < y ∧ y < b ∧
        ((f₀ p < a ∧ b < f₀ q) ∨ (f₀ q < a ∧ b < f₀ p)) := fun y hyK ↦ by
      set x := f₀.symm y
      have hxU : x ∈ U := hf₀ hyK
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
      have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun t ht ↦ by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      let p := x - ε / 2
      let q := x + ε / 2
      have hpx : p < x := by dsimp [p]; linarith
      have hxq : x < q := by dsimp [q]; linarith
      have hfx : f₀ x = y := f₀.apply_symm_apply y
      have hfp_ne : f₀ p ≠ y := fun h ↦ hpx.ne (f₀.injective (h.trans hfx.symm))
      have hfq_ne : f₀ q ≠ y := fun h ↦ hxq.ne' (f₀.injective (h.trans hfx.symm))
      have hbetween : (f₀ p < y ∧ y < f₀ q) ∨ (f₀ q < y ∧ y < f₀ p) := by
        rcases lt_or_gt_of_ne hfp_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hfq_ne with h2 | h2
        · exfalso
          let m := (max (f₀ p) (f₀ q) + y) / 2
          have hm1 : f₀ p < m := by
            have : f₀ p ≤ max (f₀ p) (f₀ q) := le_max_left _ _
            have : max (f₀ p) (f₀ q) < y := max_lt h1 h2
            dsimp [m]; linarith
          have hm2 : f₀ q < m := by
            have : f₀ q ≤ max (f₀ p) (f₀ q) := le_max_right _ _
            have : max (f₀ p) (f₀ q) < y := max_lt h1 h2
            dsimp [m]; linarith
          have hmy : m < y := by
            have : max (f₀ p) (f₀ q) < y := max_lt h1 h2
            dsimp [m]; linarith
          have h1m : m ∈ Icc (f₀ p) (f₀ x) := ⟨hm1.le, hfx.symm ▸ hmy.le⟩
          have h2m : m ∈ Icc (f₀ q) (f₀ x) := ⟨hm2.le, hfx.symm ▸ hmy.le⟩
          obtain ⟨t₁, ht₁, hft₁⟩ :=
            intermediate_value_Icc hpx.le f₀.continuous.continuousOn h1m
          obtain ⟨t₂, ht₂, hft₂⟩ :=
            intermediate_value_Icc' hxq.le f₀.continuous.continuousOn h2m
          have ht12 : t₁ = t₂ := f₀.injective (hft₁.trans hft₂.symm)
          have ht1x : t₁ = x := le_antisymm ht₁.2 (ht12 ▸ ht₂.1)
          rw [ht1x, hfx] at hft₁
          linarith
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exfalso
          let m := (y + min (f₀ p) (f₀ q)) / 2
          have hm1 : m < f₀ p := by
            have : min (f₀ p) (f₀ q) ≤ f₀ p := min_le_left _ _
            have : y < min (f₀ p) (f₀ q) := lt_min h1 h2
            dsimp [m]; linarith
          have hm2 : m < f₀ q := by
            have : min (f₀ p) (f₀ q) ≤ f₀ q := min_le_right _ _
            have : y < min (f₀ p) (f₀ q) := lt_min h1 h2
            dsimp [m]; linarith
          have hmy : y < m := by
            have : y < min (f₀ p) (f₀ q) := lt_min h1 h2
            dsimp [m]; linarith
          have h1m : m ∈ Icc (f₀ x) (f₀ p) := ⟨hfx.symm ▸ hmy.le, hm1.le⟩
          have h2m : m ∈ Icc (f₀ x) (f₀ q) := ⟨hfx.symm ▸ hmy.le, hm2.le⟩
          obtain ⟨t₁, ht₁, hft₁⟩ :=
            intermediate_value_Icc' hpx.le f₀.continuous.continuousOn h1m
          obtain ⟨t₂, ht₂, hft₂⟩ :=
            intermediate_value_Icc hxq.le f₀.continuous.continuousOn h2m
          have ht12 : t₁ = t₂ := f₀.injective (hft₁.trans hft₂.symm)
          have ht1x : t₁ = x := le_antisymm ht₁.2 (ht12 ▸ ht₂.1)
          rw [ht1x, hfx] at hft₁
          linarith
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p, q, (f₀ p + y) / 2, (y + f₀ q) / 2, hpx.trans hxq, hsub,
          by linarith, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
      · exact ⟨p, q, (f₀ q + y) / 2, (y + f₀ p) / 2, hpx.trans hxq, hsub,
          by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    choose pf qf af bf hlt hsub hya hyb hside using hloc
    have hcov : K ⊆ ⋃ (y : K), Ioo (af y.val y.property) (bf y.val y.property) := fun y hy ↦
      mem_iUnion.2 ⟨⟨y, hy⟩, hya y hy, hyb y hy⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover
      (fun y : K ↦ Ioo (af y.val y.property) (bf y.val y.property))
      (fun _ ↦ isOpen_Ioo) hcov
    let W : Set (ℝ ≃ₜ ℝ) := ⋂ i ∈ s,
      if f₀ (pf i.val i.property) < af i.val i.property ∧
          bf i.val i.property < f₀ (qf i.val i.property) then
        (Homeomorph.asContinuousMap ⁻¹' {f : C(ℝ, ℝ) | MapsTo f {pf i.val i.property}
            (Iio (af i.val i.property))}) ∩
        (Homeomorph.asContinuousMap ⁻¹' {f : C(ℝ, ℝ) | MapsTo f {qf i.val i.property}
            (Ioi (bf i.val i.property))})
      else
        (Homeomorph.asContinuousMap ⁻¹' {f : C(ℝ, ℝ) | MapsTo f {qf i.val i.property}
            (Iio (af i.val i.property))}) ∩
        (Homeomorph.asContinuousMap ⁻¹' {f : C(ℝ, ℝ) | MapsTo f {pf i.val i.property}
            (Ioi (bf i.val i.property))})
    refine ⟨W, ?_, ?_, ?_⟩
    · intro f hfW y hyK
      have hycov := hs hyK
      simp only [mem_iUnion] at hycov
      obtain ⟨i, his, hyIoo⟩ := hycov
      have hfi := mem_iInter₂.1 hfW i his
      by_cases hcond : f₀ (pf i.val i.property) < af i.val i.property ∧
          bf i.val i.property < f₀ (qf i.val i.property)
      · simp only [hcond] at hfi
        have hyIcc : y ∈ Icc (f (pf i.val i.property)) (f (qf i.val i.property)) :=
          ⟨((hfi.1 (mem_singleton _)).trans hyIoo.1).le,
            (hyIoo.2.trans (hfi.2 (mem_singleton _))).le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (hlt i.val i.property).le
          f.continuous.continuousOn hyIcc
        have hsymm : f.symm y = t := f.injective (by rw [f.apply_symm_apply, hft])
        exact hsymm ▸ hsub i.val i.property ht
      · simp only [hcond, ↓reduceIte] at hfi
        have hyIcc : y ∈ Icc (f (qf i.val i.property)) (f (pf i.val i.property)) :=
          ⟨((hfi.1 (mem_singleton _)).trans hyIoo.1).le,
            (hyIoo.2.trans (hfi.2 (mem_singleton _))).le⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (hlt i.val i.property).le
          f.continuous.continuousOn hyIcc
        have hsymm : f.symm y = t := f.injective (by rw [f.apply_symm_apply, hft])
        exact hsymm ▸ hsub i.val i.property ht
    · refine s.finite_toSet.isOpen_biInter fun i _ ↦ ?_
      split_ifs
      · exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_Iio).preimage
            continuous_induced_dom).inter
          ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_Ioi).preimage
            continuous_induced_dom)
      · exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_Iio).preimage
            continuous_induced_dom).inter
          ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_Ioi).preimage
            continuous_induced_dom)
    · refine mem_iInter₂.2 fun i _ ↦ ?_
      rcases hside i.val i.property with h1 | h2
      · simp only [h1, and_self, ↓reduceIte]
        exact ⟨fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.1,
          fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.2⟩
      · by_cases h1 : f₀ (pf i.val i.property) < af i.val i.property ∧
            bf i.val i.property < f₀ (qf i.val i.property)
        · simp only [h1]
          exact ⟨fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.1,
            fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.2⟩
        · simp only [h1, ↓reduceIte]
          exact ⟨fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h2.1,
            fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h2.2⟩

/-! ### 6. Countable power of `ℝ` (`ℕ → ℝ`) -/

private lemma continuous_finset_prod_real {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (1 : ℝ))
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def realPowerShear1 (I : Finset ℕ) (N : ℕ) (hNI : N ∉ I) (ε M : ℝ) :
    (ℕ → ℝ) ≃ₜ (ℕ → ℝ) :=
  let φ : (ℕ → ℝ) → ℝ := fun x ↦ ∏ i ∈ I, max (0 : ℝ) (1 - 2 * |x i| / ε)
  have hφ_cont : Continuous φ :=
    continuous_finset_prod_real (X := ℕ → ℝ) I (fun i x ↦ max (0 : ℝ) (1 - 2 * |x i| / ε))
      fun i _ ↦ by fun_prop
  have hφ_indep : ∀ (x : ℕ → ℝ) (t : ℝ), φ (Function.update x N t) = φ x := fun x t ↦ by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiN : i ≠ N := fun h ↦ hNI (h ▸ hi)
    simp [Function.update_of_ne hiN]
  { toEquiv :=
      { toFun := fun x ↦ Function.update x N (x N + (M + 1) * φ x)
        invFun := fun x ↦ Function.update x N (x N - (M + 1) * φ x)
        left_inv := fun x ↦ by
          ext i
          by_cases hi : i = N
          · subst hi; simp [hφ_indep]
          · simp [hi]
        right_inv := fun x ↦ by
          ext i
          by_cases hi : i = N
          · subst hi; simp [hφ_indep]
          · simp [hi] }
    continuous_toFun := continuous_pi fun i ↦ by
      by_cases hi : i = N
      · subst hi; simp only [Function.update_self]
        exact (continuous_apply i).add (continuous_const.mul hφ_cont)
      · simp only [Function.update_of_ne hi]; exact continuous_apply i
    continuous_invFun := continuous_pi fun i ↦ by
      by_cases hi : i = N
      · subst hi; simp only [Function.update_self]
        exact (continuous_apply i).sub (continuous_const.mul hφ_cont)
      · simp only [Function.update_of_ne hi]; exact continuous_apply i }

private def realPowerShear2 (N : ℕ) (hN0 : N ≠ 0) (M : ℝ) : (ℕ → ℝ) ≃ₜ (ℕ → ℝ) where
  toEquiv :=
    { toFun := fun x ↦ Function.update x 0 (x 0 + 2 * max (0 : ℝ) (x N - M))
      invFun := fun x ↦ Function.update x 0 (x 0 - 2 * max (0 : ℝ) (x N - M))
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [hN0]
        · simp [hi]
      right_inv := fun x ↦ by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [hN0]
        · simp [hi] }
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
      exact (continuous_apply 0).add
        (continuous_const.mul
          (continuous_const.max ((continuous_apply N).sub continuous_const)))
    · simp only [Function.update_of_ne hi]; exact continuous_apply i
  continuous_invFun := continuous_pi fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
      exact (continuous_apply 0).sub
        (continuous_const.mul
          (continuous_const.max ((continuous_apply N).sub continuous_const)))
    · simp only [Function.update_of_ne hi]; exact continuous_apply i

/-- Composition is discontinuous in `Homeo_{co}(ℕ → ℝ)` (via two global coordinate shears). -/
theorem realPower_not_compactOpenHomeoGroup : ¬CompactOpenHomeoGroup (ℕ → ℝ) := by
  intro hco
  let : TopologicalSpace ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) := compactOpenHomeoTopology (ℕ → ℝ)
  let U₀ : Set (ℕ → ℝ) := {x : ℕ → ℝ | |x 0| < 1}
  have hU₀o : IsOpen U₀ :=
    isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  let W : Set ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) :=
    Homeomorph.asContinuousMap ⁻¹' {f : C(ℕ → ℝ, ℕ → ℝ) | MapsTo f {(0 : ℕ → ℝ)} U₀}
  have hWo : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hU₀o).preimage continuous_induced_dom
  have hreflW : (Homeomorph.refl (ℕ → ℝ), Homeomorph.refl (ℕ → ℝ)) ∈
      (fun p : ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) × ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) ↦ p.1.trans p.2) ⁻¹' W := by
    simp [W, MapsTo, U₀]
  have hcomp_open : IsOpen
      ((fun p : ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) × ((ℕ → ℝ) ≃ₜ (ℕ → ℝ)) ↦ p.1.trans p.2) ⁻¹' W) :=
    hWo.preimage hco.continuous_comp
  rw [isOpen_prod_iff] at hcomp_open
  obtain ⟨A, B, hAo, hBo, hreflA, hreflB, hAB⟩ := hcomp_open _ _ hreflW
  let A' := A ∩ B
  have hA'o : IsOpen A' := hAo.inter hBo
  have hreflA' : Homeomorph.refl (ℕ → ℝ) ∈ A' := ⟨hreflA, hreflB⟩
  rw [isOpen_induced_iff] at hA'o
  obtain ⟨V, hVo, hVA'⟩ := hA'o
  have hreflV : (Homeomorph.refl (ℕ → ℝ)).asContinuousMap ∈ V := by
    rw [← hVA'] at hreflA'; exact hreflA'
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set (ℕ → ℝ)) (U : Set (ℕ → ℝ)) ↦
      {f : C(ℕ → ℝ, ℕ → ℝ) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨hSfin, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  -- Collect the finite list of `(Kᵢ, Uᵢ)` from `S`.
  have hKU : ∀ s : S, ∃ K U : Set (ℕ → ℝ),
      IsCompact K ∧ IsOpen U ∧ s.val = {f : C(ℕ → ℝ, ℕ → ℝ) | MapsTo f K U} :=
    fun s ↦ by obtain ⟨K, hK, U, hU, hse⟩ := hSsub s.property; exact ⟨K, U, hK, hU, hse.symm⟩
  choose Kf Uf hKf hUf hs_eq using hKU
  have : Finite S := hSfin.to_subtype
  let K : Set (ℕ → ℝ) := ⋃ s : S, Kf s
  have hKcmp : IsCompact K := isCompact_iUnion hKf
  classical
  -- Neighbourhood of `0` inside `⋂_{0 ∈ Kᵢ} Uᵢ ∩ ⋂_{0 ∉ Kⱼ} Kⱼᶜ`.
  let G : Set (ℕ → ℝ) :=
    ⋂ s : S, if (0 : ℕ → ℝ) ∈ Kf s then Uf s else (Kf s)ᶜ
  have hGo : IsOpen G := isOpen_iInter_of_finite fun s ↦ by
    by_cases h0 : (0 : ℕ → ℝ) ∈ Kf s
    · simp only [h0, ↓reduceIte]; exact hUf s
    · simp only [h0, ↓reduceIte]; exact (hKf s).isClosed.isOpen_compl
  have h0G : (0 : ℕ → ℝ) ∈ G := by
    refine mem_iInter.2 fun s ↦ ?_
    by_cases h0 : (0 : ℕ → ℝ) ∈ Kf s
    · simp only [h0, ↓reduceIte]
      have hid := hreflS s.val s.property
      change (Homeomorph.refl _).asContinuousMap ∈ s.val at hid
      rw [hs_eq s] at hid
      exact hid h0
    · simp only [h0, ↓reduceIte]; exact h0
  rw [isOpen_pi_iff] at hGo
  obtain ⟨I, u, hu, hIG⟩ := hGo 0 h0G
  -- Pick coordinate `N ∉ I` and `N ≠ 0`!
  let N : ℕ := (insert 0 I).sup id + 1
  have hN0 : N ≠ 0 := by
    have : 0 ≤ (insert 0 I).sup id := Finset.le_sup (f := id) (Finset.mem_insert_self 0 I)
    omega
  have hNI : N ∉ I := fun hmem ↦ by
    have : N ≤ (insert 0 I).sup id :=
      Finset.le_sup (f := id) (Finset.mem_insert_of_mem hmem)
    omega
  -- Pick `ε > 0` such that `∀ i ∈ I, (-ε, ε) ⊆ u i`.
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ I, ∀ t : ℝ, |t| < ε → t ∈ u i := by
    have hball : ∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ∈ u i := fun i hi ↦ by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hu i hi).1 0 (hu i hi).2
      exact ⟨δ, hδ, fun t ht ↦ hsub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
    choose δ hδpos hδsub using hball
    by_cases hIemp : I.Nonempty
    · have hne : (I.attach.image fun i ↦ δ i.val i.property).Nonempty := by
        obtain ⟨i, hi⟩ := hIemp
        exact ⟨δ i hi, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩
      let ε := (I.attach.image fun i ↦ δ i.val i.property).min' hne
      refine ⟨ε, ?_, fun i hi t ht ↦ hδsub i hi t (lt_of_lt_of_le ht ?_)⟩
      · have hmem := Finset.min'_mem (I.attach.image fun i ↦ δ i.val i.property) hne
        obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.1 hmem
        change 0 < (I.attach.image fun i ↦ δ i.val i.property).min' hne
        rw [← heq]
        exact hδpos i hi
      · exact Finset.min'_le (I.attach.image fun j ↦ δ j.val j.property) (δ i hi)
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach I _, rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hIemp
      exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hIemp] at hi⟩
  obtain ⟨ε, hεpos, hεsub⟩ := hε_ex
  -- Bound coordinate `N` on the compact set `K`.
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |x N| ≤ M := by
    have hKc : IsCompact ((fun x : ℕ → ℝ ↦ |x N|) '' K) :=
      hKcmp.image (continuous_abs.comp (continuous_apply N))
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 0 M, le_max_left _ _, fun x hx ↦ ?_⟩
    have hm := hM ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
    exact hm.trans (le_max_right _ _)
  obtain ⟨M, hM0, hM⟩ := hM_ex
  -- Define bump function `φ(x) = ∏_{i ∈ I} max 0 (1 - 2 * |x i| / ε)` supported in `(-ε/2, ε/2)^I`.
  let φ : (ℕ → ℝ) → ℝ := fun x ↦ ∏ i ∈ I, max (0 : ℝ) (1 - 2 * |x i| / ε)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ_zero_of_out : ∀ x : ℕ → ℝ, x ∉ (I : Set ℕ).pi u → φ x = 0 := fun x hx ↦ by
    rw [Set.mem_pi] at hx
    push Not at hx
    obtain ⟨i, hiI, hxu⟩ := hx
    have hge : ε ≤ |x i| := by
      by_contra hlt
      exact hxu (hεsub i hiI (x i) (not_le.1 hlt))
    have hle0 : 1 - 2 * |x i| / ε ≤ 0 := by
      have : 1 ≤ |x i| / ε := (one_le_div hεpos).2 hge
      rw [mul_div_assoc]
      linarith
    exact Finset.prod_eq_zero hiI (max_eq_left hle0)
  let g : (ℕ → ℝ) ≃ₜ (ℕ → ℝ) := realPowerShear1 I N hNI ε M
  let f : (ℕ → ℝ) ≃ₜ (ℕ → ℝ) := realPowerShear2 N hN0 M
  -- Both `g` and `f` lie in `⋂₀ S ⊆ V`, hence in `A' = A ∩ B`!
  have hgS : g.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    let si : S := ⟨s, hs⟩
    change g.asContinuousMap ∈ si.val
    rw [hs_eq si]
    intro x hxK
    by_cases hxI : x ∈ (I : Set ℕ).pi u
    · have hgxI : g x ∈ (I : Set ℕ).pi u := fun i hi ↦ by
        have hiN : i ≠ N := fun h ↦ hNI (h ▸ hi)
        change Function.update x N _ i ∈ u i
        rw [Function.update_of_ne hiN]
        exact hxI i hi
      have hgxG : g x ∈ G := hIG hgxI
      have h0in : (0 : ℕ → ℝ) ∈ Kf si := by
        by_contra h0not
        have hxG : x ∈ G := hIG hxI
        have hmem := mem_iInter.1 hxG si
        simp only [h0not, ↓reduceIte] at hmem
        exact hmem hxK
      have hmem := mem_iInter.1 hgxG si
      simp only [h0in, ↓reduceIte] at hmem
      exact hmem
    · have hgx : g x = x := by
        ext i
        by_cases hi : i = N
        · subst hi
          change Function.update x N (x N + (M + 1) * φ x) N = x N
          rw [Function.update_self, hφ_zero_of_out x hxI]; ring
        · change Function.update x N _ i = x i
          rw [Function.update_of_ne hi]
      change g x ∈ Uf si
      rw [hgx]
      have hid := hreflS s hs
      change (Homeomorph.refl _).asContinuousMap ∈ si.val at hid
      rw [hs_eq si] at hid
      exact hid hxK
  have hfS : f.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    let si : S := ⟨s, hs⟩
    change f.asContinuousMap ∈ si.val
    rw [hs_eq si]
    intro x hxK
    have hxK' : x ∈ K := mem_iUnion.2 ⟨si, hxK⟩
    have hle : x N ≤ M := (le_abs_self (x N)).trans (hM x hxK')
    have hfx : f x = x := by
      ext i
      by_cases hi : i = 0
      · subst hi
        change Function.update x 0 (x 0 + 2 * max (0 : ℝ) (x N - M)) 0 = x 0
        rw [Function.update_self, max_eq_left (sub_nonpos.2 hle)]; ring
      · change Function.update x 0 _ i = x i
        rw [Function.update_of_ne hi]
    change f x ∈ Uf si
    rw [hfx]
    have hid := hreflS s hs
    change (Homeomorph.refl _).asContinuousMap ∈ si.val at hid
    rw [hs_eq si] at hid
    exact hid hxK
  have hgA' : g ∈ A' := by rw [← hVA']; exact hSV hgS
  have hfA' : f ∈ A' := by rw [← hVA']; exact hSV hfS
  have hgfW : g.trans f ∈ W := hAB (mk_mem_prod hgA'.1 hfA'.2)
  have hlt1 : |(f (g 0)) 0| < 1 := hgfW (mem_singleton _)
  have hg0N : g 0 N = M + 1 := by
    change Function.update (0 : ℕ → ℝ) N ((0 : ℕ → ℝ) N + (M + 1) * φ 0) N = M + 1
    simp [hφ0]
  have hg00 : g 0 0 = 0 := by
    change Function.update (0 : ℕ → ℝ) N ((0 : ℕ → ℝ) N + (M + 1) * φ 0) 0 = 0
    simp [hN0.symm]
  have hfg0 : (f (g 0)) 0 = 2 := by
    change g 0 0 + 2 * max (0 : ℝ) (g 0 N - M) = 2
    rw [hg00, hg0N]
    have : max (0 : ℝ) (M + 1 - M) = 1 := by norm_num
    rw [this]; norm_num
  rw [hfg0] at hlt1
  norm_num at hlt1

/-! ### 7. Unit interval (`[0, 1]`) and half-open interval (`[0, 1)`) -/

/-- `unitInterval` has finitely many homeomorphism orbits (endpoints `{0, 1}` and `(0, 1)`). -/
theorem unitInterval_finitelyManyOrbits : FinitelyManyOrbitsSpace unitInterval := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨{0, half}, (finite_singleton _).union (finite_singleton _), fun x ↦ ?_⟩
  by_cases h0 : x = 0
  · exact ⟨0, Or.inl rfl, Homeomorph.refl _, h0.symm⟩
  · by_cases h1 : x = 1
    · refine ⟨0, Or.inl rfl,
        { toEquiv :=
            { toFun := fun t ↦ ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
              invFun := fun t ↦ ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
              left_inv := fun t ↦ Subtype.ext (by simp)
              right_inv := fun t ↦ Subtype.ext (by simp) }
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }, ?_⟩
      ext; simp [h1]
    · -- `0 < x.val < 1`: piecewise linear homeomorphism of `[0, 1]` sending `1/2 ↦ x`.
      have hx0 : 0 < x.val := lt_of_le_of_ne x.property.1 (fun h ↦ h0 (Subtype.ext h.symm))
      have hx1 : x.val < 1 := lt_of_le_of_ne x.property.2 (fun h ↦ h1 (Subtype.ext h))
      let f : ℝ → ℝ := fun t ↦
        if t ≤ 1 / 2 then (2 * x.val) * t else x.val + (2 * (1 - x.val)) * (t - 1 / 2)
      let g : ℝ → ℝ := fun t ↦
        if t ≤ x.val then t / (2 * x.val) else 1 / 2 + (t - x.val) / (2 * (1 - x.val))
      have hf_mem : ∀ t : unitInterval, f t.val ∈ Icc (0 : ℝ) 1 := fun t ↦ by
        by_cases ht : t.val ≤ 1 / 2
        · simp only [f, ht, ↓reduceIte]
          exact ⟨by nlinarith [t.property.1], by nlinarith⟩
        · simp only [f, ht, ↓reduceIte]
          exact ⟨by nlinarith, by nlinarith [t.property.2]⟩
      have hg_mem : ∀ t : unitInterval, g t.val ∈ Icc (0 : ℝ) 1 := fun t ↦ by
        by_cases ht : t.val ≤ x.val
        · simp only [g, ht, ↓reduceIte]
          refine ⟨div_nonneg t.property.1 (by linarith), ?_⟩
          rw [div_le_iff₀ (by linarith)]; linarith
        · simp only [g, ht, ↓reduceIte]
          refine ⟨by
            have := div_nonneg (sub_nonneg.2 (not_le.1 ht).le)
              (by linarith : (0 : ℝ) ≤ 2 * (1 - x.val))
            linarith, ?_⟩
          have : (t.val - x.val) / (2 * (1 - x.val)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith [t.property.2]
          linarith
      have hcf : Continuous f := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro t ht; rw [ht]; ring
      have hcg : Continuous g := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro t ht; rw [ht]; field_simp [hx0.ne']; ring
      refine ⟨half, Or.inr rfl,
        { toEquiv :=
            { toFun := fun t ↦ ⟨f t.val, hf_mem t⟩
              invFun := fun t ↦ ⟨g t.val, hg_mem t⟩
              left_inv := fun t ↦ Subtype.ext (by
                by_cases ht : t.val ≤ 1 / 2
                · have h1 : (2 * x.val) * t.val ≤ x.val := by nlinarith
                  simp only [f, g, ht, h1, ↓reduceIte]; field_simp [hx0.ne']
                · have h1 : ¬(x.val + 2 * (1 - x.val) * (t.val - 1 / 2) ≤ x.val) := by nlinarith
                  simp only [f, g, ht, h1, ↓reduceIte]
                  have h1x : 1 - x.val ≠ 0 := (sub_pos.2 hx1).ne'
                  field_simp [h1x]; ring)
              right_inv := fun t ↦ Subtype.ext (by
                by_cases ht : t.val ≤ x.val
                · have h1 : t.val / (2 * x.val) ≤ 1 / 2 := by
                    rw [div_le_iff₀ (by linarith)]; linarith
                  simp only [f, g, ht, h1, ↓reduceIte]; field_simp [hx0.ne']
                · have h1 : ¬(1 / 2 + (t.val - x.val) / (2 * (1 - x.val)) ≤ 1 / 2) := by
                    have := div_pos (sub_pos.2 (not_le.1 ht))
                      (by linarith : (0 : ℝ) < 2 * (1 - x.val))
                    linarith
                  simp only [f, g, ht, h1, ↓reduceIte]
                  have h1x : 1 - x.val ≠ 0 := (sub_pos.2 hx1).ne'
                  field_simp [h1x]; ring) }
          continuous_toFun := (hcf.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (hcg.comp continuous_subtype_val).subtype_mk _ }, ?_⟩
      ext
      change f (1 / 2) = x.val
      simp only [f, le_rfl, ↓reduceIte]
      ring

/-- `unitInterval` does not have open orbits (since it is connected and not homogeneous). -/
theorem unitInterval_not_openOrbits : ¬OpenOrbitsSpace unitInterval := by
  intro ho
  have hhom : HomogeneousSpace unitInterval := openOrbits_connected_homogeneous
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (0 : unitInterval) ⟨1 / 2, by norm_num, by norm_num⟩
  have hconn : IsPreconnected (({(0 : unitInterval)}ᶜ : Set unitInterval)) := by
    have : IsPreconnected (Ioc (0 : ℝ) 1) := isPreconnected_Ioc
    have hsub : IsPreconnected (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set unitInterval) := by
      have heq : (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set unitInterval) =
          (fun x : ℝ ↦ (⟨max 0 (min x 1), le_max_left _ _,
            max_le zero_le_one (min_le_right _ _)⟩ : unitInterval)) '' Ioc (0 : ℝ) 1 := by
        ext t
        constructor
        · intro ht
          refine ⟨t.val, ht, Subtype.ext ?_⟩
          change max 0 (min t.val 1) = t.val
          rw [min_eq_left t.property.2, max_eq_right t.property.1]
        · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
          change max 0 (min v 1) ∈ Ioc (0 : ℝ) 1
          rw [min_eq_left hv1, max_eq_right hv0.le]
          exact ⟨hv0, hv1⟩
      rw [heq]
      exact this.image _ (by fun_prop : Continuous _).continuousOn
    convert hsub using 1
    ext t
    simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioc]
    constructor
    · intro ht
      exact ⟨lt_of_le_of_ne t.property.1 (fun heq ↦ ht (Subtype.ext heq.symm)), t.property.2⟩
    · intro ⟨hpos, _⟩ h0
      have : t.val = 0 := congrArg Subtype.val h0
      linarith
  have himg : h '' ({(0 : unitInterval)}ᶜ) = ({⟨1 / 2, by norm_num, by norm_num⟩}ᶜ) := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx0, rfl⟩ heq
      exact hx0 (h.injective (heq.trans hh.symm))
    · intro hy
      exact ⟨h.symm y, fun heq ↦ hy (by rw [← hh, ← heq, h.apply_symm_apply]), h.apply_symm_apply y⟩
  have hconn2 : IsPreconnected (({⟨1 / 2, by norm_num, by norm_num⟩}ᶜ : Set unitInterval)) :=
    himg ▸ hconn.image h h.continuous.continuousOn
  let U : Set unitInterval := {t | t.val < 1 / 2}
  let V : Set unitInterval := {t | 1 / 2 < t.val}
  have hUo : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
  have hcov : ({⟨1 / 2, by norm_num, by norm_num⟩}ᶜ : Set unitInterval) ⊆ U ∪ V := fun t ht ↦ by
    rcases lt_trichotomy t.val (1 / 2) with h | h | h
    · exact Or.inl h
    · exact absurd (Subtype.ext h) ht
    · exact Or.inr h
  obtain ⟨z, _, hzU, hzV⟩ := hconn2 U V hUo hVo hcov
    ⟨0, by intro h; have := congrArg Subtype.val h; norm_num at this, by norm_num [U]⟩
    ⟨1, by intro h; have := congrArg Subtype.val h; norm_num at this, by norm_num [V]⟩
  linarith [show z.val < 1 / 2 from hzU, show 1 / 2 < z.val from hzV]

/-- `unitInterval` has an uncountable, non-torsion, non-abelian homeomorphism group (`x ↦ x^c`). -/
def unitIntervalPow (c : ℝ) (hc : 0 < c) : unitInterval ≃ₜ unitInterval where
  toEquiv :=
    { toFun := fun t ↦ ⟨t.val ^ c, Real.rpow_nonneg t.property.1 c,
        Real.rpow_le_one t.property.1 t.property.2 hc.le⟩
      invFun := fun t ↦ ⟨t.val ^ c⁻¹, Real.rpow_nonneg t.property.1 c⁻¹,
        Real.rpow_le_one t.property.1 t.property.2 (inv_pos.2 hc).le⟩
      left_inv := fun t ↦ Subtype.ext (Real.rpow_rpow_inv t.property.1 hc.ne')
      right_inv := fun t ↦ Subtype.ext (Real.rpow_inv_rpow t.property.1 hc.ne') }
  continuous_toFun :=
    (continuous_subtype_val.rpow_const fun _ ↦ Or.inr hc.le).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (inv_pos.2 hc).le).subtype_mk _

theorem unitInterval_not_countableHomeo : ¬CountableHomeomorphismGroup unitInterval := by
  intro hcnt
  have := hcnt.out
  let φ : Set.Ioi (0 : ℝ) → (unitInterval ≃ₜ unitInterval) :=
    fun c ↦ unitIntervalPow c.val c.property
  have hφ : Injective φ := fun a b hab ↦ Subtype.ext (by
    have hpt := congrArg (fun k : unitInterval ≃ₜ unitInterval ↦
      (k ⟨1 / 2, by norm_num, by norm_num⟩).val) hab
    change (1 / 2 : ℝ) ^ a.val = (1 / 2 : ℝ) ^ b.val at hpt
    have hlog := congrArg Real.log hpt
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hne : Real.log (1 / 2 : ℝ) ≠ 0 := by
      have : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    exact mul_right_cancel₀ hne hlog)
  have hcnt_pos : Countable (Set.Ioi (0 : ℝ)) := hφ.countable
  have hcnt_real : Countable ℝ := by
    let e : ℝ ≃ Set.Ioi (0 : ℝ) :=
      { toFun := fun x ↦ ⟨Real.exp x, Real.exp_pos x⟩
        invFun := fun y ↦ Real.log y.val
        left_inv := fun x ↦ Real.log_exp x
        right_inv := fun y ↦ Subtype.ext (Real.exp_log y.property) }
    exact Countable.of_equiv _ e.symm
  exact not_countable hcnt_real

theorem unitInterval_not_torsion : ¬TorsionHomeomorphismGroup unitInterval := by
  intro htor
  let h := unitIntervalPow 2 (by norm_num)
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, ((h : unitInterval → unitInterval)^[m]
      ⟨1 / 2, by norm_num, by norm_num⟩).val = (1 / 2 : ℝ) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change (((h : _)^[m] _).val) ^ (2 : ℝ) = _
      rw [ih, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_cast
  have h0 := congrArg Subtype.val (congrFun hiter ⟨1 / 2, by norm_num, by norm_num⟩)
  rw [hpow n] at h0
  change (1 / 2 : ℝ) ^ (2 ^ n) = (1 / 2 : ℝ) at h0
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hlt : (1 / 2 : ℝ) ^ (2 ^ n) < 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (2 ^ n) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2n
    _ < 1 / 2 := by norm_num
  linarith

theorem unitInterval_not_abelian : ¬AbelianHomeomorphismGroup unitInterval := by
  intro hab
  let f := unitIntervalPow 2 (by norm_num)
  let g : unitInterval ≃ₜ unitInterval :=
    { toEquiv :=
        { toFun := fun t ↦ ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
          invFun := fun t ↦ ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
          left_inv := fun t ↦ Subtype.ext (by simp)
          right_inv := fun t ↦ Subtype.ext (by simp) }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomm := congrArg (fun k : unitInterval ≃ₜ unitInterval ↦
    (k ⟨1 / 2, by norm_num, by norm_num⟩).val) (AbelianHomeomorphismGroup.out f g)
  have h1 : ((f.trans g) ⟨1 / 2, by norm_num, by norm_num⟩).val = 3 / 4 := by
    change 1 - (1 / 2 : ℝ) ^ (2 : ℝ) = 3 / 4; norm_num
  have h2 : ((g.trans f) ⟨1 / 2, by norm_num, by norm_num⟩).val = 1 / 4 := by
    change (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 / 4; norm_num
  rw [h1, h2] at hcomm
  norm_num at hcomm

/-- Every autohomeomorphism of `[0, 1)` fixes `0` (unique non-cut point). -/
theorem halfOpenInterval_fixes_zero (h : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) :
    h ⟨0, le_rfl, zero_lt_one⟩ = ⟨0, le_rfl, zero_lt_one⟩ := by
  by_contra hne
  let p : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  let q : Set.Ico (0 : ℝ) 1 := h p
  have hq0 : 0 < q.val := lt_of_le_of_ne q.property.1 (fun heq ↦ hne (Subtype.ext heq.symm))
  have hq1 : q.val < 1 := q.property.2
  have hconn : IsPreconnected (({p}ᶜ : Set (Set.Ico (0 : ℝ) 1))) := by
    have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have heq : ({p}ᶜ : Set (Set.Ico (0 : ℝ) 1)) =
        (fun x : Set.Ioo (0 : ℝ) 1 ↦
          (⟨x.val, x.property.1.le, x.property.2⟩ : Set.Ico (0 : ℝ) 1)) '' univ := by
      ext t
      constructor
      · intro ht
        have hpos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun heq ↦ ht (Subtype.ext heq.symm))
        exact ⟨⟨t.val, hpos, t.property.2⟩, mem_univ _, rfl⟩
      · rintro ⟨⟨v, hv0, hv1⟩, _, rfl⟩ h0
        have : v = 0 := congrArg Subtype.val h0
        linarith
    rw [heq]
    exact isPreconnected_univ.image _ (by fun_prop : Continuous _).continuousOn
  have himg : h '' ({p}ᶜ) = ({q}ᶜ) := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hxp, rfl⟩ heq
      exact hxp (h.injective heq)
    · intro hy
      exact ⟨h.symm y, fun heq ↦ hy (by rw [← h.apply_symm_apply y, heq]), h.apply_symm_apply y⟩
  have hconn2 : IsPreconnected (({q}ᶜ : Set (Set.Ico (0 : ℝ) 1))) :=
    himg ▸ hconn.image h h.continuous.continuousOn
  let U : Set (Set.Ico (0 : ℝ) 1) := {t | t.val < q.val}
  let V : Set (Set.Ico (0 : ℝ) 1) := {t | q.val < t.val}
  have hUo : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
  have hcov : ({q}ᶜ : Set (Set.Ico (0 : ℝ) 1)) ⊆ U ∪ V := fun t ht ↦ by
    rcases lt_trichotomy t.val q.val with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd (Subtype.ext heq) ht
    · exact Or.inr hgt
  let r : Set.Ico (0 : ℝ) 1 := ⟨(q.val + 1) / 2, by linarith, by linarith⟩
  obtain ⟨z, _, hzU, hzV⟩ := hconn2 U V hUo hVo hcov
    ⟨p, fun heq ↦ hne heq.symm, hq0⟩
    ⟨r, fun heq ↦ by have := congrArg Subtype.val heq; simp [r] at this; linarith,
      by change q.val < (q.val + 1) / 2; linarith⟩
  linarith [show z.val < q.val from hzU, show q.val < z.val from hzV]

/-- `[0, 1)` has the homeomorphism fixed-point property. -/
theorem halfOpenInterval_hfpp : HomeomorphismFixedPointProperty (Set.Ico (0 : ℝ) 1) :=
  ⟨fun h ↦ ⟨⟨0, le_rfl, zero_lt_one⟩, halfOpenInterval_fixes_zero h⟩⟩

/-- `[0, 1)` has finitely many homeomorphism orbits (`{0}` and `(0, 1)`). -/
theorem halfOpenInterval_finitelyManyOrbits : FinitelyManyOrbitsSpace (Set.Ico (0 : ℝ) 1) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  let p : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  let half : Set.Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨{p, half}, (finite_singleton _).union (finite_singleton _), fun x ↦ ?_⟩
  by_cases h0 : x = p
  · exact ⟨p, Or.inl rfl, Homeomorph.refl _, h0.symm⟩
  · have hx0 : 0 < x.val := lt_of_le_of_ne x.property.1 (fun h ↦ h0 (Subtype.ext h.symm))
    have hx1 : x.val < 1 := x.property.2
    let f : ℝ → ℝ := fun t ↦
      if t ≤ 1 / 2 then (2 * x.val) * t else x.val + (2 * (1 - x.val)) * (t - 1 / 2)
    let g : ℝ → ℝ := fun t ↦
      if t ≤ x.val then t / (2 * x.val) else 1 / 2 + (t - x.val) / (2 * (1 - x.val))
    have hf_mem : ∀ t : Set.Ico (0 : ℝ) 1, f t.val ∈ Ico (0 : ℝ) 1 := fun t ↦ by
      by_cases ht : t.val ≤ 1 / 2
      · simp only [f, ht, ↓reduceIte]
        exact ⟨by nlinarith [t.property.1], by nlinarith⟩
      · simp only [f, ht, ↓reduceIte]
        exact ⟨by nlinarith, by nlinarith [t.property.2]⟩
    have hg_mem : ∀ t : Set.Ico (0 : ℝ) 1, g t.val ∈ Ico (0 : ℝ) 1 := fun t ↦ by
      by_cases ht : t.val ≤ x.val
      · simp only [g, ht, ↓reduceIte]
        refine ⟨div_nonneg t.property.1 (by linarith), ?_⟩
        have : t.val / (2 * x.val) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      · simp only [g, ht, ↓reduceIte]
        refine ⟨by
          have := div_nonneg (sub_nonneg.2 (not_le.1 ht).le)
            (by linarith : (0 : ℝ) ≤ 2 * (1 - x.val))
          linarith, ?_⟩
        have : (t.val - x.val) / (2 * (1 - x.val)) < 1 / 2 := by
          rw [div_lt_iff₀ (by linarith)]; linarith [t.property.2]
        linarith
    have hcf : Continuous f := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro t ht; rw [ht]; ring
    have hcg : Continuous g := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro t ht; rw [ht]; field_simp [hx0.ne']; ring
    refine ⟨half, Or.inr rfl,
      { toEquiv :=
          { toFun := fun t ↦ ⟨f t.val, hf_mem t⟩
            invFun := fun t ↦ ⟨g t.val, hg_mem t⟩
            left_inv := fun t ↦ Subtype.ext (by
              by_cases ht : t.val ≤ 1 / 2
              · have h1 : (2 * x.val) * t.val ≤ x.val := by nlinarith
                simp only [f, g, ht, h1, ↓reduceIte]; field_simp [hx0.ne']
              · have h1 : ¬(x.val + 2 * (1 - x.val) * (t.val - 1 / 2) ≤ x.val) := by nlinarith
                simp only [f, g, ht, h1, ↓reduceIte]
                have h1x : 1 - x.val ≠ 0 := (sub_pos.2 hx1).ne'
                field_simp [h1x]; ring)
            right_inv := fun t ↦ Subtype.ext (by
              by_cases ht : t.val ≤ x.val
              · have h1 : t.val / (2 * x.val) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                simp only [f, g, ht, h1, ↓reduceIte]; field_simp [hx0.ne']
              · have h1 : ¬(1 / 2 + (t.val - x.val) / (2 * (1 - x.val)) ≤ 1 / 2) := by
                  have := div_pos (sub_pos.2 (not_le.1 ht))
                    (by linarith : (0 : ℝ) < 2 * (1 - x.val))
                  linarith
                simp only [f, g, ht, h1, ↓reduceIte]
                have h1x : 1 - x.val ≠ 0 := (sub_pos.2 hx1).ne'
                field_simp [h1x]; ring) }
        continuous_toFun := (hcf.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hcg.comp continuous_subtype_val).subtype_mk _ }, ?_⟩
    ext; change f (1 / 2) = x.val; simp only [f, le_rfl, ↓reduceIte]; ring

/-- `[0, 1)` does not have open orbits. -/
theorem halfOpenInterval_not_openOrbits : ¬OpenOrbitsSpace (Set.Ico (0 : ℝ) 1) := by
  intro ho
  have : PreconnectedSpace (Set.Ico (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_Ico
  have hhom : HomogeneousSpace (Set.Ico (0 : ℝ) 1) := openOrbits_connected_homogeneous
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)
    ⟨1 / 2, by norm_num, by norm_num⟩
  rw [halfOpenInterval_fixes_zero h] at hh
  have := congrArg Subtype.val hh
  norm_num at this

end TopologyByExample.HomeoGroups
