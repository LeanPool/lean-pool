/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Topology.Order.LowerUpperTopology
public import LeanPool.TopologyByExample.Spaces.RigidDendrite
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupOperators
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies

/-!
# Spaces for the homeomorphism groups study

This file defines four compact and order-theoretic spaces with explicitly determined
autohomeomorphism groups, together with general self-sum theorems (`X ⊕ X` and `X ⊕ (X ⊕ X)`)
producing `ℤ/2ℤ` and `S₃` homeomorphism groups from any rigid connected space:

* `TopologyByExample.ThreePointDiscrete`: `Fin 3` with the discrete topology (`Homeo ≅ S₃`).
* `TopologyByExample.RightOrderIntegers`: `Topology.WithUpper ℤ` (`Homeo ≅ (ℤ, +)`, uniquely
  homogeneous, abelian, countably infinite, non-torsion, not a compact-open topological group).
* `TopologyByExample.FourPointCrown`: the 4-point crown poset (`Homeo ≅ ℤ/2ℤ × ℤ/2ℤ`, finite
  connected `T₀` non-`T₁`, abelian, non-rigid, failing the homeomorphism fixed-point property).
* `TopologyByExample.SierpinskiCube`: `Fin 3 → Prop` (`Homeo ≅ S₃`, finite connected `T₀`
  non-`T₁`, non-abelian, with the homeomorphism fixed-point property).
* `TopologyByExample.HomeoGroups.selfSum_*` and `tripleSum_*`: `Homeo(X ⊕ X) ≅ ℤ/2ℤ` and
  `Homeo(X ⊕ (X ⊕ X)) ≅ S₃` for any rigid nonempty connected space `X`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample

universe u

/-! ### 1. Three-point discrete space (`Fin 3`) -/

/-- The three-point discrete space `Fin 3`. -/
abbrev ThreePointDiscrete : Type := Fin 3

namespace ThreePointDiscrete

theorem not_abelian : ¬AbelianHomeomorphismGroup ThreePointDiscrete := by
  intro hab
  let f : ThreePointDiscrete ≃ₜ ThreePointDiscrete :=
    HomeoGroups.discreteHomeomorph (Equiv.swap (0 : Fin 3) 1)
  let g : ThreePointDiscrete ≃ₜ ThreePointDiscrete :=
    HomeoGroups.discreteHomeomorph (Equiv.swap (0 : Fin 3) 2)
  have hcomm := congrArg (fun k : ThreePointDiscrete ≃ₜ ThreePointDiscrete ↦ k 0)
    (AbelianHomeomorphismGroup.out f g)
  have h1 : (f.trans g) 0 = 1 := by decide
  have h2 : (g.trans f) 0 = 2 := by decide
  rw [h1, h2] at hcomm
  exact absurd hcomm (by decide)

theorem not_uniquelyHomogeneous : ¬UniquelyHomogeneousSpace ThreePointDiscrete := by
  intro huh
  exact not_abelian HomeoGroups.discrete_uniquelyHomogeneous_abelian

theorem not_rigid : ¬RigidSpace ThreePointDiscrete := by
  intro hrig
  have h := RigidSpace.out (HomeoGroups.discreteHomeomorph (Equiv.swap (0 : Fin 3) 1))
  have h0 := congrArg (fun k : ThreePointDiscrete ≃ₜ ThreePointDiscrete ↦ k 0) h
  exact absurd h0 (by decide)

theorem admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure ThreePointDiscrete := by
  let : Group ThreePointDiscrete := inferInstanceAs (Group (Multiplicative (ZMod 3)))
  refine ⟨inferInstance, ?_⟩
  exact
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }

end ThreePointDiscrete

/-! ### 2. Right order topology on `ℤ` (`Homeo ≅ (ℤ, +)`) -/

/-- The integers `ℤ` with the right order topology (`Topology.WithUpper ℤ`). -/
abbrev RightOrderIntegers : Type := Topology.WithUpper ℤ

namespace RightOrderIntegers

instance : Nontrivial RightOrderIntegers :=
  ⟨⟨Topology.WithUpper.toUpper 0, Topology.WithUpper.toUpper 1, fun h ↦ by
    have := congrArg Topology.WithUpper.ofUpper h
    change (0 : ℤ) = 1 at this
    omega⟩⟩

instance : PreconnectedSpace RightOrderIntegers :=
  (preconnectedSpace_iff_clopen (α := RightOrderIntegers)).2 fun U hU ↦ by
    by_cases hU' : U.Nonempty
    · right
      by_contra hne
      have hUc : Uᶜ.Nonempty := Set.nonempty_compl.2 hne
      obtain ⟨x, hxU, hxUc⟩ :=
        Topology.IsUpper.inter_nonempty_of_isOpen hU.isOpen hU.isClosed.isOpen_compl hU' hUc
      exact hxUc hxU
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hU')

/-- Translation by `k : ℤ` is an autohomeomorphism of `Topology.WithUpper ℤ`. -/
def shift (k : ℤ) : RightOrderIntegers ≃ₜ RightOrderIntegers where
  toEquiv :=
    { toFun := fun x ↦ Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper x + k)
      invFun := fun x ↦ Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper x - k)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  continuous_toFun := by
    let e : ℤ ≃o ℤ := OrderIso.addRight k
    have hc : Continuous (fun x : Topology.WithUpper ℤ ↦
        Topology.WithUpper.toUpper (e (Topology.WithUpper.ofUpper x))) := by
      rw [Topology.IsUpper.isTopologicalBasis_insert_univ_subbasis.continuous_iff]
      intro s hs
      rcases hs with rfl | ⟨a, rfl⟩
      · exact isOpen_univ
      · have heq : (fun x : Topology.WithUpper ℤ ↦
              Topology.WithUpper.toUpper (e (Topology.WithUpper.ofUpper x))) ⁻¹'
            (Iic a)ᶜ =
            (Iic (Topology.WithUpper.toUpper (e.symm (Topology.WithUpper.ofUpper a))))ᶜ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_Iic]
          change ¬(Topology.WithUpper.ofUpper x + k ≤ Topology.WithUpper.ofUpper a) ↔
            ¬(Topology.WithUpper.ofUpper x ≤ Topology.WithUpper.ofUpper a - k)
          omega
        rw [heq]
        exact isClosed_Iic.isOpen_compl
    exact hc
  continuous_invFun := by
    rw [Topology.IsUpper.isTopologicalBasis_insert_univ_subbasis.continuous_iff]
    intro s hs
    rcases hs with rfl | ⟨a, rfl⟩
    · exact isOpen_univ
    · have heq : (fun x : Topology.WithUpper ℤ ↦
            Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper x - k)) ⁻¹'
          (Iic a)ᶜ = (Iic (Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper a + k)))ᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_Iic]
        change ¬(Topology.WithUpper.ofUpper x - k ≤ Topology.WithUpper.ofUpper a) ↔
          ¬(Topology.WithUpper.ofUpper x ≤ Topology.WithUpper.ofUpper a + k)
        omega
      rw [heq]
      exact isClosed_Iic.isOpen_compl

/-- Every autohomeomorphism of `Topology.WithUpper ℤ` is an order isomorphism of `ℤ`, hence a
translation `x ↦ x + k`. -/
theorem eq_shift (h : RightOrderIntegers ≃ₜ RightOrderIntegers) :
    ∃ k : ℤ, h = shift k := by
  have hle : ∀ x y : RightOrderIntegers, x ≤ y ↔ h x ≤ h y := fun x y ↦ by
    rw [← Topology.IsUpper.specializes_iff, ← Topology.IsUpper.specializes_iff]
    refine ⟨fun hs ↦ hs.map h.continuous, fun hs ↦ ?_⟩
    have h1 := hs.map h.symm.continuous
    rwa [h.symm_apply_apply, h.symm_apply_apply] at h1
  have hlt : ∀ x y : RightOrderIntegers, x < y ↔ h x < h y := fun x y ↦
    ⟨fun h1 ↦ lt_of_le_of_ne ((hle x y).1 h1.le) (h.injective.ne h1.ne),
     fun h1 ↦ lt_of_le_of_ne ((hle x y).2 h1.le) (fun heq ↦ h1.ne (congrArg h heq))⟩
  have hsucc : ∀ n : ℤ,
      Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (n + 1))) =
      Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper n)) + 1 := fun n ↦ by
    set a := Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper n))
    set b := Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (n + 1)))
    have hab : a < b := (hlt (Topology.WithUpper.toUpper n)
      (Topology.WithUpper.toUpper (n + 1))).1 (by change n < n + 1; omega)
    by_contra hne
    have hgt : a + 1 < b := by omega
    let m : RightOrderIntegers := Topology.WithUpper.toUpper (a + 1)
    let p : ℤ := Topology.WithUpper.ofUpper (h.symm m)
    have h1 : n < p := by
      have : h (Topology.WithUpper.toUpper n) < h (h.symm m) := by
        rw [h.apply_symm_apply]
        change a < a + 1
        omega
      exact (hlt _ _).2 this
    have h2 : p < n + 1 := by
      have : h (h.symm m) < h (Topology.WithUpper.toUpper (n + 1)) := by
        rw [h.apply_symm_apply]
        exact hgt
      exact (hlt _ _).2 this
    omega
  let k : ℤ := Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper 0))
  refine ⟨k, ?_⟩
  have hnat : ∀ m : ℕ,
      Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (m : ℤ))) = (m : ℤ) + k := by
    intro m
    induction m with
    | zero => simp [k]
    | succ m ih =>
      have := hsucc (m : ℤ)
      push_cast at this ⊢
      omega
  have hneg : ∀ m : ℕ,
      Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (-(m : ℤ)))) = -(m : ℤ) + k := by
    intro m
    induction m with
    | zero => simp [k]
    | succ m ih =>
      have := hsucc (-(m + 1 : ℤ))
      have heq : -(m + 1 : ℤ) + 1 = -(m : ℤ) := by omega
      rw [heq] at this
      push_cast at this ⊢
      omega
  ext x
  cases hx : Topology.WithUpper.ofUpper x with
  | ofNat m =>
    have hx' : x = Topology.WithUpper.toUpper (m : ℤ) := by
      apply Topology.WithUpper.ofUpper.injective
      simpa using hx
    rw [hx']
    change Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (m : ℤ))) = (m : ℤ) + k
    exact hnat m
  | negSucc m =>
    have hx' : x = Topology.WithUpper.toUpper (-((m + 1 : ℕ) : ℤ)) := by
      apply Topology.WithUpper.ofUpper.injective
      change Topology.WithUpper.ofUpper x = -((m + 1 : ℕ) : ℤ)
      rw [hx]
      omega
    rw [hx']
    change Topology.WithUpper.ofUpper (h (Topology.WithUpper.toUpper (-((m + 1 : ℕ) : ℤ)))) =
      -((m + 1 : ℕ) : ℤ) + k
    exact hneg (m + 1)

theorem uniquelyHomogeneous : UniquelyHomogeneousSpace RightOrderIntegers := by
  refine ⟨fun x y ↦ ?_⟩
  let k : ℤ := Topology.WithUpper.ofUpper y - Topology.WithUpper.ofUpper x
  refine ⟨shift k, ?_, fun h hh ↦ ?_⟩
  · apply Topology.WithUpper.ofUpper.injective
    change Topology.WithUpper.ofUpper x + k = Topology.WithUpper.ofUpper y
    omega
  · obtain ⟨k', rfl⟩ := eq_shift h
    have hk : k' = k := by
      have := congrArg Topology.WithUpper.ofUpper hh
      change Topology.WithUpper.ofUpper x + k' = Topology.WithUpper.ofUpper y at this
      omega
    rw [hk]

theorem abelian : AbelianHomeomorphismGroup RightOrderIntegers := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := eq_shift f
  obtain ⟨b, rfl⟩ := eq_shift g
  ext x
  change Topology.WithUpper.ofUpper x + a + b = Topology.WithUpper.ofUpper x + b + a
  omega

theorem countableHomeo : CountableHomeomorphismGroup RightOrderIntegers := by
  refine ⟨Function.Surjective.countable (f := shift) fun h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := eq_shift h
  exact ⟨k, rfl⟩

theorem not_finiteHomeo : ¬FiniteHomeomorphismGroup RightOrderIntegers := by
  intro hfin
  have := hfin.out
  have hinj : Injective shift := fun a b hab ↦ by
    have := congrArg (fun f : RightOrderIntegers ≃ₜ RightOrderIntegers ↦
      Topology.WithUpper.ofUpper (f (Topology.WithUpper.toUpper 0))) hab
    change (0 : ℤ) + a = (0 : ℤ) + b at this
    omega
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ) (Finite.of_injective shift hinj)

theorem not_torsion : ¬TorsionHomeomorphismGroup RightOrderIntegers := by
  intro htor
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (shift 1)
  have hpow : ∀ m : ℕ,
      Topology.WithUpper.ofUpper ((shift 1 : RightOrderIntegers → RightOrderIntegers)^[m]
        (Topology.WithUpper.toUpper 0)) = (m : ℤ) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change Topology.WithUpper.ofUpper ((shift 1 : _)^[m] _) + 1 = _
      rw [ih]
      push_cast
      rfl
  have h0 := congrArg Topology.WithUpper.ofUpper (congrFun hiter (Topology.WithUpper.toUpper 0))
  rw [hpow n] at h0
  change (n : ℤ) = 0 at h0
  omega

theorem not_bihomogeneous : ¬BihomogeneousSpace RightOrderIntegers := by
  intro hbi
  obtain ⟨h, h01, h10⟩ := BihomogeneousSpace.out
    (Topology.WithUpper.toUpper (0 : ℤ)) (Topology.WithUpper.toUpper (1 : ℤ))
  obtain ⟨k, rfl⟩ := eq_shift h
  have e1 := congrArg Topology.WithUpper.ofUpper h01
  have e2 := congrArg Topology.WithUpper.ofUpper h10
  change (0 : ℤ) + k = 1 at e1
  change (1 : ℤ) + k = 0 at e2
  omega

theorem not_hfpp : ¬HomeomorphismFixedPointProperty RightOrderIntegers := by
  intro h
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out (shift 1)
  have e := congrArg Topology.WithUpper.ofUpper hx
  change Topology.WithUpper.ofUpper x + 1 = Topology.WithUpper.ofUpper x at e
  omega

theorem not_cdh : ¬CountableDenseHomogeneousSpace RightOrderIntegers := by
  intro hcdh
  let D₁ : Set RightOrderIntegers := {x | 0 ≤ Topology.WithUpper.ofUpper x}
  let D₂ : Set RightOrderIntegers :=
    {x | 0 ≤ Topology.WithUpper.ofUpper x ∧ Even (Topology.WithUpper.ofUpper x)}
  have hdense : ∀ (D : Set RightOrderIntegers),
      (∀ a : ℤ, ∃ x ∈ D, a < Topology.WithUpper.ofUpper x) → Dense D := fun D hD ↦ by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨u, hu⟩ := hUne
    rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hUo.mem_nhds hu) with
      ⟨a, _, haU⟩ | hUuniv
    · obtain ⟨x, hxD, hax⟩ := hD (Topology.WithUpper.ofUpper a)
      exact ⟨x, haU hax, hxD⟩
    · obtain ⟨x, hxD, _⟩ := hD 0
      exact ⟨x, hUuniv ▸ mem_univ x, hxD⟩
  have : Countable RightOrderIntegers := Countable.of_equiv ℤ Topology.WithUpper.toUpper
  have hD₁d : Dense D₁ := hdense D₁ fun a ↦
    ⟨Topology.WithUpper.toUpper (max 0 (a + 1)), by simp [D₁], by
      change a < max 0 (a + 1); omega⟩
  have hD₂d : Dense D₂ := hdense D₂ fun a ↦
    ⟨Topology.WithUpper.toUpper (2 * max 0 (a + 1)),
      ⟨by change 0 ≤ 2 * max 0 (a + 1); omega,
       ⟨max 0 (a + 1), by change 2 * max 0 (a + 1) = max 0 (a + 1) + max 0 (a + 1); omega⟩⟩,
      by change a < 2 * max 0 (a + 1); omega⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂
    (Set.to_countable D₁) hD₁d (Set.to_countable D₂) hD₂d
  obtain ⟨k, rfl⟩ := eq_shift h
  have hm0 : shift k (Topology.WithUpper.toUpper 0) ∈ D₂ :=
    hh ▸ ⟨Topology.WithUpper.toUpper 0, by simp [D₁], rfl⟩
  have hm1 : shift k (Topology.WithUpper.toUpper 1) ∈ D₂ :=
    hh ▸ ⟨Topology.WithUpper.toUpper 1, by simp [D₁], rfl⟩
  obtain ⟨r, hr⟩ := hm0.2
  obtain ⟨s, hs⟩ := hm1.2
  change (0 : ℤ) + k = r + r at hr
  change (1 : ℤ) + k = s + s at hs
  omega

/-- Inversion `k ↦ -k` is discontinuous in the compact-open topology on `Homeo(WithUpper ℤ)`. -/
theorem not_compactOpenHomeoGroup : ¬CompactOpenHomeoGroup RightOrderIntegers := by
  intro hco
  let : TopologicalSpace (RightOrderIntegers ≃ₜ RightOrderIntegers) :=
    compactOpenHomeoTopology RightOrderIntegers
  -- `W := {h | h⁻¹(0) ∈ ( -1, ∞ )} = {h | 0 ≤ h⁻¹(0)} = {shift k | k ≤ 0}` is the preimage
  -- of `S({0}, (-1, ∞))` under `symm`, so if `symm` were continuous, `W` would be an open nhd
  -- of `refl = shift 0`.
  let U₀ : Set RightOrderIntegers := Ioi (Topology.WithUpper.toUpper (-1 : ℤ))
  have hU₀o : IsOpen U₀ := isOpen_Ioi
  let W : Set (RightOrderIntegers ≃ₜ RightOrderIntegers) :=
    (fun h : RightOrderIntegers ≃ₜ RightOrderIntegers ↦ h.symm) ⁻¹'
      (Homeomorph.asContinuousMap ⁻¹' {f : C(RightOrderIntegers, RightOrderIntegers) |
        MapsTo f {Topology.WithUpper.toUpper (0 : ℤ)} U₀})
  have hWo : IsOpen W :=
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hU₀o).preimage
      continuous_induced_dom).preimage hco.continuous_symm
  have hreflW : Homeomorph.refl RightOrderIntegers ∈ W := by
    simp only [W, mem_preimage, mem_ofPred_eq, MapsTo, mem_singleton_iff,
      Homeomorph.coe_asContinuousMap, forall_eq]
    change (-1 : ℤ) < 0
    omega
  -- Since `W` is open in the induced topology from `C(X, X)`, find a finite intersection of
  -- subbasic open sets `S(K_i, U_i)` containing `refl` inside `W`.
  rw [isOpen_induced_iff] at hWo
  obtain ⟨V, hVo, hVW⟩ := hWo
  have hreflV : (Homeomorph.refl RightOrderIntegers).asContinuousMap ∈ V := by
    have : Homeomorph.refl RightOrderIntegers ∈ Homeomorph.asContinuousMap ⁻¹' V :=
      hVW.symm ▸ hreflW
    exact this
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set RightOrderIntegers) (U : Set RightOrderIntegers) ↦
      {f : C(RightOrderIntegers, RightOrderIntegers) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨_, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  have hshift1 : (shift 1).asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    obtain ⟨K, _, U, hUo, rfl⟩ := hSsub hs
    have hid : MapsTo (Homeomorph.refl RightOrderIntegers) K U := hreflS _ hs
    intro x hxK
    have hxU : x ∈ U := hid hxK
    have hle : x ≤ shift 1 x := by
      change Topology.WithUpper.ofUpper x ≤ Topology.WithUpper.ofUpper x + 1
      omega
    exact Topology.IsUpper.isUpperSet_of_isOpen hUo hle hxU
  have hshift1W : shift 1 ∈ W := hVW ▸ hSV hshift1
  have hlt : (-1 : ℤ) < (0 : ℤ) - 1 := hshift1W (mem_singleton _)
  omega

theorem not_compact : ¬CompactSpace RightOrderIntegers := by
  rw [Topology.IsUpper.compactSpace_iff]
  push Not
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have := hx (Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper x - 1))
  change Topology.WithUpper.ofUpper x ≤ Topology.WithUpper.ofUpper x - 1 at this
  omega

theorem not_t1 : ¬T1Space RightOrderIntegers := by
  intro ht1
  have hcl : IsClosed ({Topology.WithUpper.toUpper (1 : ℤ)} : Set RightOrderIntegers) :=
    isClosed_singleton
  have hmem : Topology.WithUpper.toUpper (0 : ℤ) ∈
      closure ({Topology.WithUpper.toUpper (1 : ℤ)} : Set RightOrderIntegers) := by
    rw [← specializes_iff_mem_closure, Topology.IsUpper.specializes_iff]
    change (0 : ℤ) ≤ 1
    omega
  rw [hcl.closure_eq] at hmem
  have : (0 : ℤ) = 1 := congrArg Topology.WithUpper.ofUpper hmem
  omega

theorem not_finite : ¬Finite RightOrderIntegers := by
  intro hfin
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ)
    (Finite.of_equiv RightOrderIntegers Topology.WithUpper.ofUpper)

end RightOrderIntegers

/-! ### 3. Four-point crown (`Homeo ≅ ℤ/2ℤ × ℤ/2ℤ`) -/

/-- The 4-point crown poset `{a₀, a₁} < {b₀, b₁}` represented as `Bool × Bool`, where `fst = false`
are the two minimal elements and `fst = true` are the two maximal elements. -/
@[ext]
structure FourPointCrown where
  /-- Level: `false` for bottom points, `true` for top points. -/
  top : Bool
  /-- Side: `false` for left, `true` for right. -/
  side : Bool
  deriving DecidableEq

namespace FourPointCrown

/-- Specialization preorder: `x ≤ y` iff `x = y` or (`x.top = false ∧ y.top = true`). -/
def le (x y : FourPointCrown) : Prop :=
  x = y ∨ (x.top = false ∧ y.top = true)

instance : TopologicalSpace FourPointCrown where
  IsOpen U := ∀ x ∈ U, x.top = false → ∀ y : FourPointCrown, y.top = true → y ∈ U
  isOpen_univ := fun _ _ _ _ _ ↦ trivial
  isOpen_inter _ _ hU hV := fun x ⟨hxU, hxV⟩ hx y hy ↦ ⟨hU x hxU hx y hy, hV x hxV hx y hy⟩
  isOpen_sUnion _ hS := fun x ⟨U, hUS, hxU⟩ hx y hy ↦ ⟨U, hUS, hS U hUS x hxU hx y hy⟩

instance : Finite FourPointCrown :=
  Finite.of_equiv (Bool × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.top, x.side)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance : Nonempty FourPointCrown := ⟨⟨false, false⟩⟩

instance : Nontrivial FourPointCrown :=
  ⟨⟨⟨false, false⟩, ⟨true, false⟩, fun h ↦ by cases h⟩⟩

theorem t0Space : T0Space FourPointCrown := by
  refine (t0Space_iff_exists_isOpen_xor_mem FourPointCrown).2 fun x y hxy ↦ ?_
  by_cases hx : x.top = true
  · refine ⟨{x}, fun z hz hzf ↦ by rw [mem_singleton_iff.1 hz] at hzf; simp [hx] at hzf,
      Or.inl ⟨rfl, fun h ↦ hxy (mem_singleton_iff.1 h).symm⟩⟩
  · by_cases hy : y.top = true
    · refine ⟨{y}, fun z hz hzf ↦ by rw [mem_singleton_iff.1 hz] at hzf; simp [hy] at hzf,
        Or.inr ⟨rfl, fun h ↦ hxy (mem_singleton_iff.1 h)⟩⟩
    · refine ⟨{z | z = x ∨ z.top = true},
        fun _ _ _ _ hw ↦ Or.inr hw,
        Or.inl ⟨Or.inl rfl, fun h ↦ by
          rcases h with rfl | hyt
          · exact hxy rfl
          · exact hy hyt⟩⟩

theorem not_t1Space : ¬T1Space FourPointCrown := by
  intro ht1
  have ho : IsOpen (({⟨true, false⟩} : Set FourPointCrown)ᶜ) := isClosed_singleton.isOpen_compl
  have h1 : (⟨false, false⟩ : FourPointCrown) ∈ (({⟨true, false⟩} : Set FourPointCrown)ᶜ) := by
    intro h; cases h
  exact ho ⟨false, false⟩ h1 rfl ⟨true, false⟩ rfl rfl

theorem preconnectedSpace : PreconnectedSpace FourPointCrown := by
  refine (preconnectedSpace_iff_clopen (α := FourPointCrown)).2 fun U hU ↦ ?_
  by_cases hbot : ∃ x ∈ U, x.top = false
  · obtain ⟨x, hxU, hxf⟩ := hbot
    have htop : ∀ y : FourPointCrown, y.top = true → y ∈ U := fun y hy ↦ hU.isOpen x hxU hxf y hy
    -- Any bottom point `z` must also lie in `U`, else `z ∈ Uᶜ` (open!) puts all top points in `Uᶜ`.
    right
    ext z
    simp only [mem_univ, iff_true]
    cases hz : z.top with
    | true => exact htop z hz
    | false =>
      by_contra hzU
      have htop' := hU.isClosed.isOpen_compl z hzU hz ⟨true, false⟩ rfl
      exact htop' (htop ⟨true, false⟩ rfl)
  · push Not at hbot
    by_cases htop : ∃ y ∈ U, y.top = true
    · obtain ⟨y, hyU, hyt⟩ := htop
      have h1 : (⟨false, false⟩ : FourPointCrown) ∉ U := fun h ↦ by
        have := hbot ⟨false, false⟩ h; simp at this
      have h2 := hU.isClosed.isOpen_compl ⟨false, false⟩ h1 rfl y hyt
      exact absurd hyU h2
    · push Not at htop
      left
      ext z
      simp only [mem_empty_iff_false, iff_false]
      intro hzU
      cases hz : z.top with
      | false => exact absurd hz (by have := hbot z hzU; simp [this])
      | true => exact absurd hz (by have := htop z hzU; simp [this])

/-- Independent side swaps `(sBot, sTop)` give all four autohomeomorphisms of `FourPointCrown`. -/
def swapMap (sBot sTop : Bool) : FourPointCrown ≃ₜ FourPointCrown where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.top, if x.top then xor x.side sTop else xor x.side sBot⟩
      invFun := fun x ↦ ⟨x.top, if x.top then xor x.side sTop else xor x.side sBot⟩
      left_inv := fun ⟨t, s⟩ ↦ by cases t <;> cases s <;> cases sBot <;> cases sTop <;> rfl
      right_inv := fun ⟨t, s⟩ ↦ by cases t <;> cases s <;> cases sBot <;> cases sTop <;> rfl }
  continuous_toFun := by
    rw [continuous_def]
    intro U hUo x hx hxf y hyt
    have hx' : (⟨false, xor x.side sBot⟩ : FourPointCrown) ∈ U := by
      simpa [hxf] using hx
    have hy' := hUo ⟨false, xor x.side sBot⟩ hx' rfl
      ⟨true, xor y.side sTop⟩ rfl
    simpa [hyt] using hy'
  continuous_invFun := by
    rw [continuous_def]
    intro U hUo x hx hxf y hyt
    have hx' : (⟨false, xor x.side sBot⟩ : FourPointCrown) ∈ U := by
      simpa [hxf] using hx
    have hy' := hUo ⟨false, xor x.side sBot⟩ hx' rfl
      ⟨true, xor y.side sTop⟩ rfl
    simpa [hyt] using hy'

/-- Every autohomeomorphism of `FourPointCrown` preserves `top`, hence equals
`swapMap sBot sTop`. -/
theorem eq_swapMap (h : FourPointCrown ≃ₜ FourPointCrown) :
    ∃ sBot sTop : Bool, h = swapMap sBot sTop := by
  have htop_pres : ∀ x : FourPointCrown, (h x).top = x.top := fun x ↦ by
    -- Top points are precisely the points whose singleton is open!
    have hiso : ∀ z : FourPointCrown,
        IsOpen ({z} : Set FourPointCrown) ↔ z.top = true := fun z ↦ by
      constructor
      · intro hzo
        by_contra hzf
        have hzf' : z.top = false := Bool.eq_false_iff.2 hzf
        have h1 : (⟨true, false⟩ : FourPointCrown) ∈ ({z} : Set FourPointCrown) :=
          hzo z rfl hzf' ⟨true, false⟩ rfl
        have : z.top = true := congrArg FourPointCrown.top (mem_singleton_iff.1 h1).symm
        exact hzf this
      · intro hzt w hw hwf
        rw [mem_singleton_iff.1 hw] at hwf
        simp [hzt] at hwf
    have hiff : IsOpen ({h x} : Set FourPointCrown) ↔ IsOpen ({x} : Set FourPointCrown) := by
      rw [← image_singleton, h.isOpen_image]
    rw [hiso, hiso] at hiff
    cases hx1 : (h x).top <;> cases hx2 : x.top <;> simp_all
  let sBot : Bool := (h ⟨false, false⟩).side
  let sTop : Bool := (h ⟨true, false⟩).side
  refine ⟨sBot, sTop, ?_⟩
  ext x
  · exact htop_pres x
  · cases hx : x with
    | mk t s =>
      cases t with
      | false =>
        cases s with
        | false => simp [swapMap, sBot]
        | true =>
          have hne : h ⟨false, true⟩ ≠ h ⟨false, false⟩ := h.injective.ne (by decide)
          have ht1 : (h ⟨false, true⟩).top = false := htop_pres ⟨false, true⟩
          have ht0 : (h ⟨false, false⟩).top = false := htop_pres ⟨false, false⟩
          cases hs1 : (h ⟨false, true⟩).side <;> cases hs0 : (h ⟨false, false⟩).side
          · exact absurd (FourPointCrown.ext (ht1.trans ht0.symm) (hs1.trans hs0.symm)) hne
          · simp [swapMap, sBot, hs0]
          · simp [swapMap, sBot, hs0]
          · exact absurd (FourPointCrown.ext (ht1.trans ht0.symm) (hs1.trans hs0.symm)) hne
      | true =>
        cases s with
        | false => simp [swapMap, sTop]
        | true =>
          have hne : h ⟨true, true⟩ ≠ h ⟨true, false⟩ := h.injective.ne (by decide)
          have ht1 : (h ⟨true, true⟩).top = true := htop_pres ⟨true, true⟩
          have ht0 : (h ⟨true, false⟩).top = true := htop_pres ⟨true, false⟩
          cases hs1 : (h ⟨true, true⟩).side <;> cases hs0 : (h ⟨true, false⟩).side
          · exact absurd (FourPointCrown.ext (ht1.trans ht0.symm) (hs1.trans hs0.symm)) hne
          · simp [swapMap, sTop, hs0]
          · simp [swapMap, sTop, hs0]
          · exact absurd (FourPointCrown.ext (ht1.trans ht0.symm) (hs1.trans hs0.symm)) hne

theorem abelian : AbelianHomeomorphismGroup FourPointCrown := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨a₁, b₁, rfl⟩ := eq_swapMap f
  obtain ⟨a₂, b₂, rfl⟩ := eq_swapMap g
  ext ⟨t, s⟩
  · rfl
  · cases t <;> cases s <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

theorem not_rigid : ¬RigidSpace FourPointCrown := by
  intro hrig
  have h := congrArg (fun k : FourPointCrown ≃ₜ FourPointCrown ↦ k ⟨false, false⟩)
    (RigidSpace.out (swapMap true true))
  exact absurd (congrArg FourPointCrown.side h) (by decide)

theorem not_hfpp : ¬HomeomorphismFixedPointProperty FourPointCrown := by
  intro h
  obtain ⟨⟨t, s⟩, hfix⟩ := HomeomorphismFixedPointProperty.out (swapMap true true)
  have hs := congrArg FourPointCrown.side hfix
  cases t <;> cases s <;> simp [swapMap] at hs

theorem not_homogeneous : ¬HomogeneousSpace FourPointCrown := by
  intro hhom
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (⟨false, false⟩ : FourPointCrown) ⟨true, false⟩
  obtain ⟨a, b, rfl⟩ := eq_swapMap h
  have ht : (swapMap a b ⟨false, false⟩).top = (⟨true, false⟩ : FourPointCrown).top :=
    congrArg FourPointCrown.top hh
  change false = true at ht
  exact Bool.false_ne_true ht

theorem not_openOrbits : ¬OpenOrbitsSpace FourPointCrown := by
  intro ho
  exact not_homogeneous (by
    have : PreconnectedSpace FourPointCrown := preconnectedSpace
    exact HomeoGroups.openOrbits_connected_homogeneous)

theorem not_cdh : ¬CountableDenseHomogeneousSpace FourPointCrown := by
  intro hcdh
  let D₁ : Set FourPointCrown := {x | x.top = true}
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    cases hx : x.top with
    | true => exact ⟨x, hxU, hx⟩
    | false => exact ⟨⟨true, false⟩, hUo x hxU hx ⟨true, false⟩ rfl, rfl⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ univ
    (Set.to_countable D₁) hD₁d (Set.to_countable univ) dense_univ
  have hmem : (⟨false, false⟩ : FourPointCrown) ∈ h '' D₁ := hh ▸ mem_univ _
  obtain ⟨x, hxD₁, hxe⟩ := hmem
  obtain ⟨a, b, rfl⟩ := eq_swapMap h
  have ht : (swapMap a b x).top = false := congrArg FourPointCrown.top hxe
  change x.top = false at ht
  have hxtrue : x.top = true := hxD₁
  rw [hxtrue] at ht
  exact Bool.false_ne_true ht.symm

end FourPointCrown

/-! ### 4. Sierpiński cube (`Fin 3 → Prop`, `Homeo ≅ S₃`) -/

/-- The cube of the Sierpiński space `Fin 3 → Prop`. -/
abbrev SierpinskiCube : Type := Fin 3 → Prop

namespace SierpinskiCube

theorem t0Space : T0Space SierpinskiCube := inferInstance
theorem compactSpace : CompactSpace SierpinskiCube := inferInstance
theorem finite : Finite SierpinskiCube := inferInstance

theorem preconnectedSpace : PreconnectedSpace SierpinskiCube := by
  refine (preconnectedSpace_iff_clopen (α := SierpinskiCube)).2 fun U hU ↦ ?_
  have htop_mem : ∀ V : Set SierpinskiCube, IsOpen V → V.Nonempty → (fun _ : Fin 3 ↦ True) ∈ V := by
    intro V hVo ⟨f, hfV⟩
    rw [isOpen_pi_iff] at hVo
    obtain ⟨I, u, hu, hIU⟩ := hVo f hfV
    refine hIU fun i hi ↦ ?_
    exact Topology.IsUpper.isUpperSet_of_isOpen (hu i hi).1 (fun _ ↦ trivial) (hu i hi).2
  by_cases h1 : U.Nonempty
  · right
    by_contra hne
    have h2 : Uᶜ.Nonempty := Set.nonempty_compl.2 hne
    exact htop_mem Uᶜ hU.isClosed.isOpen_compl h2 (htop_mem U hU.isOpen h1)
  · left
    exact Set.not_nonempty_iff_eq_empty.1 h1

theorem not_t1Space : ¬T1Space SierpinskiCube := by
  intro ht1
  have hcl : IsClosed ({(fun _ : Fin 3 ↦ True)} : Set SierpinskiCube) := isClosed_singleton
  have ho : IsOpen ({(fun _ : Fin 3 ↦ True)}ᶜ : Set SierpinskiCube) := hcl.isOpen_compl
  have hmem : (fun _ : Fin 3 ↦ False) ∈ ({(fun _ : Fin 3 ↦ True)}ᶜ : Set SierpinskiCube) := by
    intro h
    have := congrFun h 0
    simp at this
  have hspec : (fun _ : Fin 3 ↦ True) ⤳ (fun _ : Fin 3 ↦ False) := by
    rw [specializes_iff_forall_open]
    intro U hUo hU
    rw [isOpen_pi_iff] at hUo
    obtain ⟨I, u, hu, hIU⟩ := hUo _ hU
    refine hIU fun i hi ↦ ?_
    have : u i = univ := by
      rcases (isOpen_iff_sierpinski (u i)).1 (hu i hi).1 with h | h | h
      · have hF := (hu i hi).2
        rw [h] at hF
        exact False.elim hF
      · have hF := (hu i hi).2
        rw [h] at hF
        exact False.elim (Eq.mp hF.symm trivial)
      · exact h
    rw [this]
    trivial
  exact hspec.mem_open ho hmem rfl
where
  isOpen_iff_sierpinski (s : Set Prop) :
      IsOpen s ↔ s = ∅ ∨ s = {True} ∨ s = univ := by
    constructor
    · intro hs
      by_cases hF : False ∈ s
      · right; right
        ext p
        simp only [mem_univ, iff_true]
        by_cases hp : p
        · have hle : False ≤ p := False.elim
          exact Topology.IsUpper.isUpperSet_of_isOpen hs hle hF
        · have : p = False := propext ⟨hp, False.elim⟩
          rwa [this]
      · by_cases hT : True ∈ s
        · right; left
          ext p
          simp only [mem_singleton_iff]
          constructor
          · intro hp
            by_cases hp' : p
            · exact propext ⟨fun _ ↦ trivial, fun _ ↦ hp'⟩
            · have : p = False := propext ⟨hp', False.elim⟩
              rw [this] at hp
              exact absurd hp hF
          · rintro rfl; exact hT
        · left
          ext p
          simp only [mem_empty_iff_false, iff_false]
          intro hp
          by_cases hp' : p
          · have : p = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp'⟩
            rw [this] at hp
            exact hT hp
          · have : p = False := propext ⟨hp', False.elim⟩
            rw [this] at hp
            exact hF hp
    · rintro (rfl | rfl | rfl)
      · exact isOpen_empty
      · exact isOpen_singleton_true
      · exact isOpen_univ

/-- Coordinate permutation homeomorphism of `Fin 3 → Prop`. -/
def permHomeo (σ : Equiv.Perm (Fin 3)) : SierpinskiCube ≃ₜ SierpinskiCube where
  toEquiv :=
    { toFun := fun f i ↦ f (σ i)
      invFun := fun f i ↦ f (σ.symm i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp }
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)

theorem not_abelian : ¬AbelianHomeomorphismGroup SierpinskiCube := by
  intro hab
  let h₁ : SierpinskiCube ≃ₜ SierpinskiCube := permHomeo (Equiv.swap 0 1)
  let h₂ : SierpinskiCube ≃ₜ SierpinskiCube := permHomeo (Equiv.swap 0 2)
  let x : SierpinskiCube := fun i ↦ i = 1
  have hcomm := congrFun (congrArg (fun k : SierpinskiCube ≃ₜ SierpinskiCube ↦ k x)
    (AbelianHomeomorphismGroup.out h₁ h₂)) 0
  have h1 : (h₁.trans h₂) x 0 = False := by
    change (Equiv.swap (0 : Fin 3) 1 (Equiv.swap (0 : Fin 3) 2 0) = 1) = False
    exact propext ⟨fun h ↦ absurd h (by decide), False.elim⟩
  have h2 : (h₂.trans h₁) x 0 = True := by
    change (Equiv.swap (0 : Fin 3) 2 (Equiv.swap (0 : Fin 3) 1 0) = 1) = True
    exact propext ⟨fun _ ↦ trivial, fun _ ↦ by decide⟩
  rw [h1, h2] at hcomm
  exact absurd (Eq.mp hcomm.symm trivial) id

/-- Every autohomeomorphism of `Fin 3 → Prop` fixes the unique open singleton `fun _ ↦ True`. -/
theorem hfpp : HomeomorphismFixedPointProperty SierpinskiCube := by
  refine ⟨fun h ↦ ⟨fun _ ↦ True, ?_⟩⟩
  have hopen_top : IsOpen ({(fun _ : Fin 3 ↦ True)} : Set SierpinskiCube) := by
    have heq : ({(fun _ : Fin 3 ↦ True)} : Set SierpinskiCube) =
        univ.pi (fun _ : Fin 3 ↦ ({True} : Set Prop)) := by
      ext f
      simp only [mem_singleton_iff, mem_univ_pi, mem_singleton_iff]
      constructor
      · rintro rfl _; rfl
      · intro hf; funext i; exact hf i
    rw [heq]
    exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_singleton_true
  have hopen_img : IsOpen ({h (fun _ ↦ True)} : Set SierpinskiCube) := by
    rw [← image_singleton]
    exact h.isOpenMap _ hopen_top
  ext i
  simp only [iff_true]
  by_contra hfi
  have hmem : h (fun _ ↦ True) ∈ ({h (fun _ ↦ True)} : Set SierpinskiCube) := rfl
  rw [isOpen_pi_iff] at hopen_img
  obtain ⟨I, u, hu, hIU⟩ := hopen_img _ hmem
  let y : SierpinskiCube := fun j ↦ if j = i then True else h (fun _ ↦ True) j
  have hy : y ∈ ({h (fun _ ↦ True)} : Set SierpinskiCube) := by
    refine hIU fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hle : h (fun _ ↦ True) j ≤ True := fun _ ↦ trivial
      simpa [y] using Topology.IsUpper.isUpperSet_of_isOpen (hu j hj).1 hle (hu j hj).2
    · simpa [y, hji] using (hu j hj).2
  have hyi := congrFun (mem_singleton_iff.1 hy) i
  simp only [y, ↓reduceIte] at hyi
  exact hfi (Eq.mp hyi trivial)

theorem not_homogeneous : ¬HomogeneousSpace SierpinskiCube := by
  intro hhom
  have : DiscreteTopology SierpinskiCube := HomeoGroups.finite_t0_homogeneous_discrete
  exact not_t1Space inferInstance

theorem not_openOrbits : ¬OpenOrbitsSpace SierpinskiCube := by
  intro ho
  have : PreconnectedSpace SierpinskiCube := preconnectedSpace
  exact not_homogeneous HomeoGroups.openOrbits_connected_homogeneous

theorem not_cdh : ¬CountableDenseHomogeneousSpace SierpinskiCube := by
  intro hcdh
  let top : SierpinskiCube := fun _ ↦ True
  have htopd : Dense ({top} : Set SierpinskiCube) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨f, hfU⟩
    refine ⟨top, ?_, rfl⟩
    rw [isOpen_pi_iff] at hUo
    obtain ⟨I, u, hu, hIU⟩ := hUo f hfU
    refine hIU fun i hi ↦ ?_
    exact Topology.IsUpper.isUpperSet_of_isOpen (hu i hi).1 (fun _ ↦ trivial) (hu i hi).2
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out {top} univ
    (Set.to_countable _) htopd (Set.to_countable _) dense_univ
  have h1 : (fun _ : Fin 3 ↦ False) ∈ h '' {top} := hh ▸ mem_univ _
  have h2 : top ∈ h '' {top} := hh ▸ mem_univ _
  obtain ⟨a, ha, hae⟩ := h1
  obtain ⟨b, hb, hbe⟩ := h2
  rw [mem_singleton_iff.1 ha] at hae
  rw [mem_singleton_iff.1 hb] at hbe
  have heq : (fun _ : Fin 3 ↦ False) = top := hae.symm.trans hbe
  exact absurd (Eq.mp (congrFun heq 0).symm trivial) id

end SierpinskiCube

/-! ### 5. Self-sums of rigid connected spaces (`Homeo(X ⊕ X) ≅ ℤ/2ℤ`, `Homeo(X ⊕ X ⊕ X) ≅ S₃`) -/

namespace HomeoGroups

/-- For any rigid, nonempty, connected space `X`, `X ⊕ X` has exactly two autohomeomorphisms
(the identity and the swap), so `Homeo(X ⊕ X) ≅ ℤ/2ℤ`. -/
theorem selfSum_eq_refl_or_swap {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nonempty X]
    (h : (X ⊕ X) ≃ₜ (X ⊕ X)) :
    h = Homeomorph.refl (X ⊕ X) ∨ h = Homeomorph.sumComm X X := by
  have hconnL : IsPreconnected (h '' range (Sum.inl : X → X ⊕ X)) := by
    rw [← Set.image_univ]
    exact (isPreconnected_univ.image Sum.inl continuous_inl.continuousOn).image h
      h.continuous.continuousOn
  have hconnR : IsPreconnected (h '' range (Sum.inr : X → X ⊕ X)) := by
    rw [← Set.image_univ]
    exact (isPreconnected_univ.image Sum.inr continuous_inr.continuousOn).image h
      h.continuous.continuousOn
  have hsplit : ∀ s : Set (X ⊕ X), IsPreconnected s →
      s ⊆ range Sum.inl ∨ s ⊆ range Sum.inr := fun s hs ↦ by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨a, ha, ha_not⟩ := not_subset.1 h1
    obtain ⟨b, hb, hb_not⟩ := not_subset.1 h2
    have hcov : s ⊆ range Sum.inl ∪ range Sum.inr := fun z _ ↦ by
      cases z with
      | inl x => exact Or.inl ⟨x, rfl⟩
      | inr y => exact Or.inr ⟨y, rfl⟩
    have ha_inr : a ∈ range Sum.inr := by
      cases a with
      | inl x => exact absurd ⟨x, rfl⟩ ha_not
      | inr y => exact ⟨y, rfl⟩
    have hb_inl : b ∈ range Sum.inl := by
      cases b with
      | inl x => exact ⟨x, rfl⟩
      | inr y => exact absurd ⟨y, rfl⟩ hb_not
    obtain ⟨z, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
      hs (range Sum.inl) (range Sum.inr) IsOpenEmbedding.inl.isOpen_range
        IsOpenEmbedding.inr.isOpen_range hcov ⟨b, hb, hb_inl⟩ ⟨a, ha, ha_inr⟩
    exact Sum.inl_ne_inr (hx.trans hy.symm)
  -- Helper: if `k '' range inl ⊆ range inl` and `k '' range inr ⊆ range inr`, then `k = refl`.
  have hdiag : ∀ k : (X ⊕ X) ≃ₜ (X ⊕ X),
      k '' range Sum.inl ⊆ range Sum.inl → k '' range Sum.inr ⊆ range Sum.inr →
      k = Homeomorph.refl (X ⊕ X) := fun k hL hR ↦ by
    have hinv : k '' range Sum.inl = range Sum.inl := by
      apply Subset.antisymm hL
      rintro _ ⟨x, rfl⟩
      cases hval : k.symm (Sum.inl x) with
      | inl x₀ => exact ⟨Sum.inl x₀, ⟨x₀, rfl⟩, by rw [← hval, k.apply_symm_apply]⟩
      | inr y₀ =>
        exfalso
        obtain ⟨y', hy'⟩ := hR ⟨Sum.inr y₀, ⟨y₀, rfl⟩, rfl⟩
        rw [← hval, k.apply_symm_apply] at hy'
        exact Sum.inr_ne_inl hy'
    have hL' : ∀ x : X, ∃ x' : X, k (Sum.inl x) = Sum.inl x' := fun x ↦ by
      obtain ⟨x', hx'⟩ := hL ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
      exact ⟨x', hx'.symm⟩
    have hR' : ∀ y : X, ∃ y' : X, k (Sum.inr y) = Sum.inr y' := fun y ↦ by
      obtain ⟨y', hy'⟩ := hR ⟨Sum.inr y, ⟨y, rfl⟩, rfl⟩
      exact ⟨y', hy'.symm⟩
    have hLsymm : ∀ x : X, ∃ x' : X, k.symm (Sum.inl x) = Sum.inl x' := fun x ↦ by
      cases hval : k.symm (Sum.inl x) with
      | inl x' => exact ⟨x', rfl⟩
      | inr y' =>
        exfalso
        obtain ⟨y'', hy''⟩ := hR ⟨Sum.inr y', ⟨y', rfl⟩, rfl⟩
        rw [← hval, k.apply_symm_apply] at hy''
        exact Sum.inr_ne_inl hy''
    have hRsymm : ∀ y : X, ∃ y' : X, k.symm (Sum.inr y) = Sum.inr y' := fun y ↦ by
      cases hval : k.symm (Sum.inr y) with
      | inr y' => exact ⟨y', rfl⟩
      | inl x' =>
        exfalso
        obtain ⟨x'', hx''⟩ := hL ⟨Sum.inl x', ⟨x', rfl⟩, rfl⟩
        rw [← hval, k.apply_symm_apply] at hx''
        exact Sum.inl_ne_inr hx''
    let fL : X ≃ₜ X :=
      { toEquiv :=
          { toFun := fun x ↦ (hL' x).choose
            invFun := fun x ↦ (hLsymm x).choose
            left_inv := fun x ↦ Sum.inl_injective (β := X) (by
              have e1 := (hL' x).choose_spec
              have e2 := (hLsymm (hL' x).choose).choose_spec
              rw [← e2, ← e1, k.symm_apply_apply])
            right_inv := fun x ↦ Sum.inl_injective (β := X) (by
              have e1 := (hLsymm x).choose_spec
              have e2 := (hL' (hLsymm x).choose).choose_spec
              rw [← e2, ← e1, k.apply_symm_apply]) }
        continuous_toFun := (IsOpenEmbedding.inl (X := X) (Y := X)).continuous_iff.2 (by
          convert k.continuous.comp continuous_inl using 1
          funext x; exact ((hL' x).choose_spec).symm)
        continuous_invFun := (IsOpenEmbedding.inl (X := X) (Y := X)).continuous_iff.2 (by
          convert k.symm.continuous.comp continuous_inl using 1
          funext x; exact ((hLsymm x).choose_spec).symm) }
    let fR : X ≃ₜ X :=
      { toEquiv :=
          { toFun := fun y ↦ (hR' y).choose
            invFun := fun y ↦ (hRsymm y).choose
            left_inv := fun y ↦ Sum.inr_injective (α := X) (by
              have e1 := (hR' y).choose_spec
              have e2 := (hRsymm (hR' y).choose).choose_spec
              rw [← e2, ← e1, k.symm_apply_apply])
            right_inv := fun y ↦ Sum.inr_injective (α := X) (by
              have e1 := (hRsymm y).choose_spec
              have e2 := (hR' (hRsymm y).choose).choose_spec
              rw [← e2, ← e1, k.apply_symm_apply]) }
        continuous_toFun := (IsOpenEmbedding.inr (X := X) (Y := X)).continuous_iff.2 (by
          convert k.continuous.comp continuous_inr using 1
          funext y; exact ((hR' y).choose_spec).symm)
        continuous_invFun := (IsOpenEmbedding.inr (X := X) (Y := X)).continuous_iff.2 (by
          convert k.symm.continuous.comp continuous_inr using 1
          funext y; exact ((hRsymm y).choose_spec).symm) }
    have hfL : fL = Homeomorph.refl X := RigidSpace.out fL
    have hfR : fR = Homeomorph.refl X := RigidSpace.out fR
    ext z
    cases z with
    | inl x =>
      have e1 : k (Sum.inl x) = Sum.inl (fL x) := (hL' x).choose_spec
      rw [e1, hfL]; rfl
    | inr y =>
      have e1 : k (Sum.inr y) = Sum.inr (fR y) := (hR' y).choose_spec
      rw [e1, hfR]; rfl
  rcases hsplit _ hconnL with hL | hL
  · rcases hsplit _ hconnR with hR | hR
    · exfalso
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨z, hz⟩ : ∃ z, h z = Sum.inr x := ⟨h.symm (Sum.inr x), h.apply_symm_apply _⟩
      cases z with
      | inl a =>
        obtain ⟨b, hb⟩ := hL ⟨Sum.inl a, ⟨a, rfl⟩, hz⟩
        exact Sum.inl_ne_inr hb
      | inr a =>
        obtain ⟨b, hb⟩ := hR ⟨Sum.inr a, ⟨a, rfl⟩, hz⟩
        exact Sum.inl_ne_inr hb
    · exact Or.inl (hdiag h hL hR)
  · rcases hsplit _ hconnR with hR | hR
    · right
      let k := h.trans (Homeomorph.sumComm X X)
      have hkL : k '' range Sum.inl ⊆ range Sum.inl := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        obtain ⟨y, hy⟩ := hL ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
        refine ⟨y, ?_⟩
        change Sum.inl y = (Homeomorph.sumComm X X) (h (Sum.inl x))
        rw [← hy]; rfl
      have hkR : k '' range Sum.inr ⊆ range Sum.inr := by
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        obtain ⟨x, hx⟩ := hR ⟨Sum.inr y, ⟨y, rfl⟩, rfl⟩
        refine ⟨x, ?_⟩
        change Sum.inr x = (Homeomorph.sumComm X X) (h (Sum.inr y))
        rw [← hx]; rfl
      have hk := hdiag k hkL hkR
      ext z
      have := congrArg (fun f : (X ⊕ X) ≃ₜ (X ⊕ X) ↦ (Homeomorph.sumComm X X) (f z)) hk
      simpa [k] using this
    · exfalso
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨z, hz⟩ : ∃ z, h z = Sum.inl x := ⟨h.symm (Sum.inl x), h.apply_symm_apply _⟩
      cases z with
      | inl a =>
        obtain ⟨b, hb⟩ := hL ⟨Sum.inl a, ⟨a, rfl⟩, hz⟩
        exact Sum.inr_ne_inl hb
      | inr a =>
        obtain ⟨b, hb⟩ := hR ⟨Sum.inr a, ⟨a, rfl⟩, hz⟩
        exact Sum.inr_ne_inl hb

/-- For rigid nonempty connected `X`, `X ⊕ X` has a finite homeomorphism group (`ℤ/2ℤ`). -/
theorem selfSum_finiteHomeo {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nonempty X] :
    FiniteHomeomorphismGroup (X ⊕ X) := by
  refine ⟨Finite.of_surjective
    (fun b : Bool ↦ if b then Homeomorph.refl (X ⊕ X) else Homeomorph.sumComm X X) fun h ↦ ?_⟩
  rcases selfSum_eq_refl_or_swap h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- For rigid nonempty connected `X`, `X ⊕ X` has an abelian homeomorphism group (`ℤ/2ℤ`). -/
theorem selfSum_abelian {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nonempty X] :
    AbelianHomeomorphismGroup (X ⊕ X) := by
  refine ⟨fun f g ↦ ?_⟩
  rcases selfSum_eq_refl_or_swap f with rfl | rfl <;>
    rcases selfSum_eq_refl_or_swap g with rfl | rfl <;>
    ext z <;> cases z <;> rfl

/-- For nonempty `X`, `X ⊕ X` is not rigid. -/
theorem selfSum_not_rigid {X : Type u} [TopologicalSpace X] [Nonempty X] :
    ¬RigidSpace (X ⊕ X) := by
  intro hrig
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := congrArg (fun f : (X ⊕ X) ≃ₜ (X ⊕ X) ↦ f (Sum.inl x))
    (RigidSpace.out (Homeomorph.sumComm X X))
  exact Sum.inr_ne_inl h

/-- For any `X`, `X ⊕ X` fails the homeomorphism fixed-point property (via `sumComm`). -/
theorem selfSum_not_hfpp {X : Type u} [TopologicalSpace X] :
    ¬HomeomorphismFixedPointProperty (X ⊕ X) := by
  intro h
  obtain ⟨z, hz⟩ := HomeomorphismFixedPointProperty.out (Homeomorph.sumComm X X)
  cases z with
  | inl x => exact Sum.inr_ne_inl hz
  | inr x => exact Sum.inl_ne_inr hz

/-- For rigid nonempty connected `X`, `X ⊕ X` has finitely many orbits iff `X` is finite. -/
theorem selfSum_not_finitelyManyOrbits {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nonempty X] (hinf : ¬Finite X) :
    ¬FinitelyManyOrbitsSpace (X ⊕ X) := by
  intro hfin
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set] at hfin
  obtain ⟨S, hSfin, hScov⟩ := hfin
  let T : Set X := (Sum.inl ⁻¹' S) ∪ (Sum.inr ⁻¹' S)
  have hTfin : T.Finite :=
    (hSfin.preimage Sum.inl_injective.injOn).union (hSfin.preimage Sum.inr_injective.injOn)
  have hTuniv : T = univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨s, hs, h, hh⟩ := hScov (Sum.inl x)
    rcases selfSum_eq_refl_or_swap h with rfl | rfl
    · cases s with
      | inl x₀ =>
        have : x₀ = x := Sum.inl_injective hh
        exact Or.inl (this ▸ hs)
      | inr y₀ => exact absurd hh Sum.inr_ne_inl
    · cases s with
      | inl x₀ => exact absurd hh Sum.inr_ne_inl
      | inr y₀ =>
        have : y₀ = x := Sum.inl_injective hh
        exact Or.inr (this ▸ hs)
  exact hinf (Set.finite_univ_iff.1 (hTuniv ▸ hTfin))

/-- For rigid nonempty connected `X` with at least two points, `X ⊕ X` does not have open orbits. -/
theorem selfSum_not_openOrbits {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nontrivial X] :
    ¬OpenOrbitsSpace (X ⊕ X) := by
  intro ho
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hO := OpenOrbitsSpace.out (Sum.inl x : X ⊕ X)
    have hpre : Sum.inl ⁻¹' {z : X ⊕ X | ∃ h : (X ⊕ X) ≃ₜ (X ⊕ X), h (Sum.inl x) = z} = {x} := by
      ext x'
      constructor
      · rintro ⟨h, hh⟩
        rcases selfSum_eq_refl_or_swap h with rfl | rfl
        · exact mem_singleton_iff.2 (Sum.inl_injective hh).symm
        · exact absurd hh Sum.inr_ne_inl
      · rintro rfl
        exact ⟨Homeomorph.refl _, rfl⟩
    rw [← hpre]
    exact hO.preimage continuous_inl
  obtain ⟨a, b, hab⟩ := ‹Nontrivial X›
  classical
  have := RigidSpace.out (discreteHomeomorph (Equiv.swap a b))
  have h1 := congrArg (fun f : X ≃ₜ X ↦ f a) this
  change Equiv.swap a b a = a at h1
  rw [Equiv.swap_apply_left] at h1
  exact hab h1.symm

/-- For rigid nonempty connected `X`, `X ⊕ (X ⊕ X)` has a finite non-abelian homeomorphism group
(`S₃`). -/
theorem tripleSum_not_abelian {X : Type u} [TopologicalSpace X] [Nonempty X] :
    ¬AbelianHomeomorphismGroup (X ⊕ (X ⊕ X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro hab
  let s₁₂ : (X ⊕ (X ⊕ X)) ≃ₜ (X ⊕ (X ⊕ X)) :=
    (Homeomorph.sumAssoc X X X).symm.trans
      (((Homeomorph.sumComm X X).sumCongr (Homeomorph.refl X)).trans (Homeomorph.sumAssoc X X X))
  let s₂₃ : (X ⊕ (X ⊕ X)) ≃ₜ (X ⊕ (X ⊕ X)) :=
    (Homeomorph.refl X).sumCongr (Homeomorph.sumComm X X)
  have hcomm := congrArg (fun f : (X ⊕ (X ⊕ X)) ≃ₜ (X ⊕ (X ⊕ X)) ↦ f (Sum.inl x))
    (AbelianHomeomorphismGroup.out s₁₂ s₂₃)
  have h1 : (s₁₂.trans s₂₃) (Sum.inl x) = Sum.inr (Sum.inr x) := rfl
  have h2 : (s₂₃.trans s₁₂) (Sum.inl x) = Sum.inr (Sum.inl x) := rfl
  rw [h1, h2] at hcomm
  exact Sum.inr_ne_inl (Sum.inr_injective hcomm)

/-- For rigid nonempty connected `X`, `X ⊕ (X ⊕ X)` has a finite homeomorphism group (`S₃`). -/
theorem tripleSum_finiteHomeo {X : Type u} [TopologicalSpace X]
    [RigidSpace X] [PreconnectedSpace X] [Nonempty X] :
    FiniteHomeomorphismGroup (X ⊕ (X ⊕ X)) := by
  -- Use equivalence `X ⊕ (X ⊕ X) ≃ₜ Fin 3 × X`!
  let e : (X ⊕ (X ⊕ X)) ≃ₜ (Fin 3 × X) :=
    { toEquiv :=
        { toFun := fun z ↦ match z with
            | Sum.inl x => (0, x)
            | Sum.inr (Sum.inl x) => (1, x)
            | Sum.inr (Sum.inr x) => (2, x)
          invFun := fun p ↦ match p.1 with
            | 0 => Sum.inl p.2
            | 1 => Sum.inr (Sum.inl p.2)
            | 2 => Sum.inr (Sum.inr p.2)
          left_inv := fun z ↦ by rcases z with x | x | x <;> rfl
          right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> rfl }
      continuous_toFun := by
        refine continuous_sum_dom.2 ⟨continuous_const.prodMk continuous_id,
          continuous_sum_dom.2 ⟨continuous_const.prodMk continuous_id,
            continuous_const.prodMk continuous_id⟩⟩
      continuous_invFun := by
        rw [continuous_def]
        intro U hUo
        have heq : (fun p : Fin 3 × X ↦ match p.1 with
            | 0 => Sum.inl p.2
            | 1 => Sum.inr (Sum.inl p.2)
            | 2 => Sum.inr (Sum.inr p.2)) ⁻¹' U =
            ⋃ i : Fin 3, ({i} ×ˢ (match i with
              | 0 => Sum.inl ⁻¹' U
              | 1 => (fun x ↦ Sum.inr (Sum.inl x)) ⁻¹' U
              | 2 => (fun x ↦ Sum.inr (Sum.inr x)) ⁻¹' U)) := by
          ext ⟨i, x⟩
          fin_cases i <;> simp
        rw [heq]
        refine isOpen_iUnion fun i ↦ (isOpen_discrete _).prod ?_
        fin_cases i
        · exact hUo.preimage continuous_inl
        · exact hUo.preimage (continuous_inr.comp continuous_inl)
        · exact hUo.preimage (continuous_inr.comp continuous_inr) }
  rw [Homeomorph.finiteHomeomorphismGroup_iff e]
  -- Every autohomeomorphism `h` of `Fin 3 × X` sends each connected slice `{i} × X` onto
  -- `{σ i} × X` by rigidity of `X`.
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hinj : Injective (fun (h : (Fin 3 × X) ≃ₜ (Fin 3 × X)) (i : Fin 3) ↦ (h (i, x₀)).1) := by
    intro h₁ h₂ heq
    have hslice : ∀ (h : (Fin 3 × X) ≃ₜ (Fin 3 × X)) (i : Fin 3) (x : X),
        (h (i, x)).1 = (h (i, x₀)).1 := fun h i x ↦ by
      have hconn : IsPreconnected ((fun a : X ↦ (h (i, a)).1) '' univ) :=
        isPreconnected_univ.image _ (continuous_fst.comp (h.continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn
      have hsub : ((fun a : X ↦ (h (i, a)).1) '' univ).Subsingleton :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hconn
      exact hsub ⟨x, mem_univ _, rfl⟩ ⟨x₀, mem_univ _, rfl⟩
    have hcomp_id : ∀ (h : (Fin 3 × X) ≃ₜ (Fin 3 × X)) (i : Fin 3) (x : X),
        (h (i, x)).2 = x := fun h i x ↦ by
      -- For fixed `i`, `j := (h (i, x₀)).1`, the map `a ↦ (h (i, a)).2` is an autohomeo of `X`.
      let j := (h (i, x₀)).1
      have h_fwd : ∀ a : X, (h (i, a)).1 = j := hslice h i
      have h_bwd : ∀ b : X, (h.symm (j, b)).1 = i := fun b ↦ by
        have h1 := hslice h.symm j b
        have h2 : (h.symm (j, (h (i, x₀)).2)).1 = i := by
          have : h.symm (h (i, x₀)) = (i, x₀) := h.symm_apply_apply (i, x₀)
          have hpair : (j, (h (i, x₀)).2) = h (i, x₀) := Prod.ext rfl rfl
          rw [hpair, this]
        have h3 := hslice h.symm j (h (i, x₀)).2
        rw [h1, ← h3, h2]
      let f : X ≃ₜ X :=
        { toEquiv :=
            { toFun := fun a ↦ (h (i, a)).2
              invFun := fun b ↦ (h.symm (j, b)).2
              left_inv := fun a ↦ by
                dsimp only
                have hp : (j, (h (i, a)).2) = h (i, a) := Prod.ext (h_fwd a).symm rfl
                rw [hp, h.symm_apply_apply]
              right_inv := fun b ↦ by
                dsimp only
                have hp : (i, (h.symm (j, b)).2) = h.symm (j, b) := Prod.ext (h_bwd b).symm rfl
                rw [hp, h.apply_symm_apply] }
          continuous_toFun := continuous_snd.comp (h.continuous.comp
            (continuous_const.prodMk continuous_id))
          continuous_invFun := continuous_snd.comp (h.symm.continuous.comp
            (continuous_const.prodMk continuous_id)) }
      have hf := RigidSpace.out f
      exact congrArg (fun k : X ≃ₜ X ↦ k x) hf
    ext ⟨i, x⟩
    · rw [hslice h₁ i x, hslice h₂ i x]
      exact congrArg Fin.val (congrFun heq i)
    · rw [hcomp_id h₁ i x, hcomp_id h₂ i x]
  exact ⟨Finite.of_injective _ hinj⟩

/-- For any `X`, `X ⊕ (X ⊕ X)` fails the homeomorphism fixed-point property (via 3-cycle). -/
theorem tripleSum_not_hfpp {X : Type u} [TopologicalSpace X] :
    ¬HomeomorphismFixedPointProperty (X ⊕ (X ⊕ X)) := by
  let rot : (X ⊕ (X ⊕ X)) ≃ₜ (X ⊕ (X ⊕ X)) :=
    { toEquiv :=
        { toFun := fun z ↦ match z with
            | Sum.inl x => Sum.inr (Sum.inl x)
            | Sum.inr (Sum.inl x) => Sum.inr (Sum.inr x)
            | Sum.inr (Sum.inr x) => Sum.inl x
          invFun := fun z ↦ match z with
            | Sum.inl x => Sum.inr (Sum.inr x)
            | Sum.inr (Sum.inl x) => Sum.inl x
            | Sum.inr (Sum.inr x) => Sum.inr (Sum.inl x)
          left_inv := fun z ↦ by rcases z with x | x | x <;> rfl
          right_inv := fun z ↦ by rcases z with x | x | x <;> rfl }
      continuous_toFun := continuous_sum_dom.2
        ⟨continuous_inr.comp continuous_inl,
          continuous_sum_dom.2 ⟨continuous_inr.comp continuous_inr, continuous_inl⟩⟩
      continuous_invFun := continuous_sum_dom.2
        ⟨continuous_inr.comp continuous_inr,
          continuous_sum_dom.2 ⟨continuous_inl, continuous_inr.comp continuous_inl⟩⟩ }
  intro h
  obtain ⟨z, hz⟩ := HomeomorphismFixedPointProperty.out rot
  rcases z with x | x | x
  · exact Sum.inr_ne_inl hz
  · exact Sum.inr_ne_inl (Sum.inr_injective hz)
  · exact Sum.inl_ne_inr hz

end HomeoGroups

end TopologyByExample
