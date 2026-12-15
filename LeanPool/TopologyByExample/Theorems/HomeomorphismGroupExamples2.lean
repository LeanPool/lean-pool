/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.DyadicSolenoid
public import LeanPool.TopologyByExample.Spaces.Rationals
public import LeanPool.TopologyByExample.Spaces.RealProjectivePlane
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine
public import LeanPool.TopologyByExample.Spaces.Sphere
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupOperators
public import LeanPool.TopologyByExample.Theorems.PolishSpacesSphereRP2

/-!
# Additional landmark space evaluations for homeomorphism group properties

This file establishes homeomorphism-group properties for a second collection of landmark spaces:
the circle (`Circle`), Cantor space (`ℕ → Bool`), Baire space (`ℕ → ℕ`), the rationals (`ℚ`),
the two-sphere (`S²`), the real projective plane (`ℝP²`), the half-open interval (`[0, 1)`),
and the dyadic solenoid (`DyadicSolenoid.Space`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped LinearAlgebra.Projectivization

namespace TopologyByExample.HomeoGroups

/-! ### 1. One-point compactification lift and Circle (`S¹`) -/

/-- Lift an autohomeomorphism of `X` to `OnePoint X` fixing `∞`. -/
def onePointHomeoLift {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    OnePoint X ≃ₜ OnePoint X :=
  let e : OnePoint X ≃ OnePoint X := Equiv.optionCongr f.toEquiv
  { toEquiv := e
    continuous_toFun := by
      rw [continuous_def]
      intro s hs
      by_cases hinf : (OnePoint.infty : OnePoint X) ∈ s
      · have hmem : (OnePoint.infty : OnePoint X) ∈ e ⁻¹' s := hinf
        change IsOpen (e ⁻¹' s)
        rw [OnePoint.isOpen_iff_of_mem hmem]
        rw [OnePoint.isOpen_iff_of_mem hinf] at hs
        have hcompl : ((OnePoint.some : X → OnePoint X) ⁻¹' (e ⁻¹' s))ᶜ =
            f ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' s)ᶜ := by ext x; rfl
        rw [hcompl]
        exact ⟨hs.1.preimage f.continuous, f.isCompact_preimage.2 hs.2⟩
      · have hnot : (OnePoint.infty : OnePoint X) ∉ e ⁻¹' s := hinf
        change IsOpen (e ⁻¹' s)
        rw [OnePoint.isOpen_iff_of_notMem hnot]
        rw [OnePoint.isOpen_iff_of_notMem hinf] at hs
        have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' (e ⁻¹' s) =
            f ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' s) := by ext x; rfl
        rw [hpre]
        exact hs.preimage f.continuous
    continuous_invFun := by
      rw [continuous_def]
      intro s hs
      by_cases hinf : (OnePoint.infty : OnePoint X) ∈ s
      · have hmem : (OnePoint.infty : OnePoint X) ∈ e.symm ⁻¹' s := hinf
        change IsOpen (e.symm ⁻¹' s)
        rw [OnePoint.isOpen_iff_of_mem hmem]
        rw [OnePoint.isOpen_iff_of_mem hinf] at hs
        have hcompl : ((OnePoint.some : X → OnePoint X) ⁻¹' (e.symm ⁻¹' s))ᶜ =
            f.symm ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' s)ᶜ := by ext x; rfl
        rw [hcompl]
        exact ⟨hs.1.preimage f.symm.continuous, f.symm.isCompact_preimage.2 hs.2⟩
      · have hnot : (OnePoint.infty : OnePoint X) ∉ e.symm ⁻¹' s := hinf
        change IsOpen (e.symm ⁻¹' s)
        rw [OnePoint.isOpen_iff_of_notMem hnot]
        rw [OnePoint.isOpen_iff_of_notMem hinf] at hs
        have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' (e.symm ⁻¹' s) =
            f.symm ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' s) := by ext x; rfl
        rw [hpre]
        exact hs.preimage f.symm.continuous }

/-- `Circle` is strongly 2-homogeneous (via rotations and `OnePoint ℝ ≃ₜ Circle`). -/
theorem circle_stronglyTwoHomogeneous : StronglyTwoHomogeneousSpace Circle := by
  obtain ⟨e⟩ := TopologyByExample.Circle.nonempty_onePoint_real_homeomorph
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let z₀ : Circle := e OnePoint.infty
  let r₁ : Circle ≃ₜ Circle := Homeomorph.mulLeft (z₀ * x₁⁻¹)
  let r₂ : Circle ≃ₜ Circle := Homeomorph.mulLeft (y₁ * z₀⁻¹)
  have hr₁ : r₁ x₁ = z₀ := by change (z₀ * x₁⁻¹) * x₁ = z₀; group
  have hr₂ : r₂ z₀ = y₁ := by change (y₁ * z₀⁻¹) * z₀ = y₁; group
  have hne₁ : e.symm (r₁ x₂) ≠ OnePoint.infty := fun heq ↦ by
    have : r₁ x₂ = z₀ := by rw [← e.apply_symm_apply (r₁ x₂), heq]
    exact hx (r₁.injective (hr₁.trans this.symm))
  have hne₂ : e.symm (r₂.symm y₂) ≠ OnePoint.infty := fun heq ↦ by
    have : r₂.symm y₂ = z₀ := by rw [← e.apply_symm_apply (r₂.symm y₂), heq]
    have hy2 : y₂ = y₁ := by rw [← r₂.apply_symm_apply y₂, this, hr₂]
    exact hy hy2.symm
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hne₁
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne₂
  let t : OnePoint ℝ ≃ₜ OnePoint ℝ := onePointHomeoLift (Homeomorph.addRight (v - u))
  let h : Circle ≃ₜ Circle := ((r₁.trans e.symm).trans t).trans (e.trans r₂)
  refine ⟨h, ?_, ?_⟩
  · change r₂ (e (t (e.symm (r₁ x₁)))) = y₁
    rw [hr₁, e.symm_apply_apply]
    change r₂ (e OnePoint.infty) = y₁
    exact hr₂
  · change r₂ (e (t (e.symm (r₁ x₂)))) = y₂
    rw [← hu]
    have htu : t (OnePoint.some u) = OnePoint.some v := by
      change OnePoint.some (u + (v - u)) = OnePoint.some v
      congr 1; ring
    rw [htu, hv, e.apply_symm_apply, r₂.apply_symm_apply]

/-- `Circle` is strongly locally homogeneous (via `OnePoint ℝ ≃ₜ Circle` and `real_slh`). -/
theorem circle_slh : StronglyLocallyHomogeneousSpace Circle := by
  obtain ⟨e⟩ := TopologyByExample.Circle.nonempty_onePoint_real_homeomorph
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  let z₀ : Circle := e (OnePoint.some (0 : ℝ))
  let rot : Circle ≃ₜ Circle := Homeomorph.mulLeft (z₀ * x⁻¹)
  have hrx : rot x = z₀ := by change (z₀ * x⁻¹) * x = z₀; group
  let W' : Set ℝ := (fun t : ℝ ↦ e (OnePoint.some t)) ⁻¹' (rot.symm ⁻¹' W)
  have hW'o : IsOpen W' := (hWo.preimage rot.symm.continuous).preimage
    (e.continuous.comp OnePoint.continuous_coe)
  have h0W' : (0 : ℝ) ∈ W' := by
    change rot.symm (e (OnePoint.some (0 : ℝ))) ∈ W
    have : rot.symm z₀ = x := by rw [← hrx, rot.symm_apply_apply]
    rwa [this]
  obtain ⟨U, hUo, h0U, hUW', hUslh⟩ := real_slh.out 0 W' hW'o h0W'
  let V : Set Circle := rot.symm '' (e '' (OnePoint.some '' U))
  have hVo : IsOpen V :=
    rot.symm.isOpenMap _ (e.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hUo))
  have hxV : x ∈ V := by
    refine ⟨z₀, ⟨OnePoint.some 0, ⟨0, h0U, rfl⟩, rfl⟩, ?_⟩
    rw [← hrx, rot.symm_apply_apply]
  have hVW : V ⊆ W := by
    rintro _ ⟨_, ⟨_, ⟨t, htU, rfl⟩, rfl⟩, rfl⟩
    exact hUW' htU
  refine ⟨V, hVo, hxV, hVW, fun a ha b hb ↦ ?_⟩
  obtain ⟨_, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨_, ⟨v, hvU, rfl⟩, rfl⟩, rfl⟩ := hb
  obtain ⟨f, hfu, hfsupp⟩ := hUslh u huU v hvU
  let h : Circle ≃ₜ Circle :=
    ((rot.trans e.symm).trans (onePointHomeoLift f)).trans (e.trans rot.symm)
  refine ⟨h, ?_, fun z hz ↦ ?_⟩
  · change rot.symm (e (onePointHomeoLift f (e.symm (rot (rot.symm (e (OnePoint.some u))))))) =
      rot.symm (e (OnePoint.some v))
    rw [rot.apply_symm_apply, e.symm_apply_apply]
    change rot.symm (e (OnePoint.some (f u))) = rot.symm (e (OnePoint.some v))
    rw [hfu]
  · change rot.symm (e (onePointHomeoLift f (e.symm (rot z)))) = z
    cases hrz : e.symm (rot z) with
    | infty =>
      change rot.symm (e OnePoint.infty) = z
      rw [← hrz, e.apply_symm_apply, rot.symm_apply_apply]
    | coe t =>
      have htU : t ∉ U := fun ht ↦ hz ⟨e (OnePoint.some t),
        ⟨OnePoint.some t, ⟨t, ht, rfl⟩, rfl⟩,
        by rw [← hrz, e.apply_symm_apply, rot.symm_apply_apply]⟩
      change rot.symm (e (OnePoint.some (f t))) = z
      rw [hfsupp t htU]
      rw [← hrz, e.apply_symm_apply, rot.symm_apply_apply]

/-- `Circle` does not have a torsion homeomorphism group
(conjugate `x ↦ x + 1` via `OnePoint ℝ`). -/
theorem circle_not_torsion : ¬TorsionHomeomorphismGroup Circle := by
  obtain ⟨e⟩ := TopologyByExample.Circle.nonempty_onePoint_real_homeomorph
  intro htor
  let h : Circle ≃ₜ Circle :=
    (e.symm.trans (onePointHomeoLift (Homeomorph.addRight (1 : ℝ)))).trans e
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, (h : Circle → Circle)^[m] (e (OnePoint.some (0 : ℝ))) =
      e (OnePoint.some (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change e (onePointHomeoLift (Homeomorph.addRight (1 : ℝ))
          (e.symm (e (OnePoint.some (m : ℝ))))) =
        e (OnePoint.some ((m + 1 : ℕ) : ℝ))
      rw [e.symm_apply_apply]
      change e (OnePoint.some ((m : ℝ) + 1)) = e (OnePoint.some ((m + 1 : ℕ) : ℝ))
      push_cast; rfl
  have h0 := (hpow n).symm.trans (congrFun hiter (e (OnePoint.some (0 : ℝ))))
  have h1 : (n : ℝ) = 0 := OnePoint.coe_injective (e.injective h0)
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  linarith

/-! ### 2. Cantor space (`ℕ → Bool`) and Baire space (`ℕ → ℕ`) -/

/-- General coordinatewise-cylinder swap homeomorphism on `ℕ → α` for discrete `α`. -/
def piDiscreteCylinderSwap {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (N : ℕ) (a b : ℕ → α) : (ℕ → α) ≃ₜ (ℕ → α) := by
  classical
  let ca (x : ℕ → α) : Prop := ∀ i ∈ Finset.range N, x i = a i
  let cb (x : ℕ → α) : Prop := ∀ i ∈ Finset.range N, x i = b i
  let f (x : ℕ → α) : ℕ → α :=
    if ca x then fun k ↦ if k < N then b k else Equiv.swap (a k) (b k) (x k)
    else if cb x then fun k ↦ if k < N then a k else Equiv.swap (a k) (b k) (x k)
    else x
  have hca_clopen : IsClopen {x : ℕ → α | ca x} := by
    have heq : {x : ℕ → α | ca x} = ⋂ i ∈ Finset.range N, (fun x : ℕ → α ↦ x i) ⁻¹' {a i} := by
      ext x; simp [ca]
    rw [heq]
    exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete {a i}).preimage (continuous_apply i),
      (Finset.range N).finite_toSet.isOpen_biInter fun i _ ↦
        (isOpen_discrete {a i}).preimage (continuous_apply i)⟩
  have hcb_clopen : IsClopen {x : ℕ → α | cb x} := by
    have heq : {x : ℕ → α | cb x} = ⋂ i ∈ Finset.range N, (fun x : ℕ → α ↦ x i) ⁻¹' {b i} := by
      ext x; simp [cb]
    rw [heq]
    exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete {b i}).preimage (continuous_apply i),
      (Finset.range N).finite_toSet.isOpen_biInter fun i _ ↦
        (isOpen_discrete {b i}).preimage (continuous_apply i)⟩
  have hf_inv : Involutive f := fun x ↦ by
    by_cases hax : ca x
    · have hfx : f x = fun k ↦ if k < N then b k else Equiv.swap (a k) (b k) (x k) := by
        simp only [f, hax, ↓reduceIte]
      have hfa : cb (f x) := fun i hi ↦ by rw [hfx]; simp [Finset.mem_range.1 hi]
      by_cases hab : ∀ i ∈ Finset.range N, a i = b i
      · have hcfa : ca (f x) := fun i hi ↦ by rw [hfa i hi, hab i hi]
        ext k
        have hffx : f (f x) = fun k ↦ if k < N then b k else Equiv.swap (a k) (b k) (f x k) := by
          simp only [f, hcfa, ↓reduceIte]
        rw [hffx, hfx]
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte]
          rw [hax k (Finset.mem_range.2 hk), hab k (Finset.mem_range.2 hk)]
        · simp only [hk, ↓reduceIte]
          rw [← Equiv.symm_swap (a k) (b k)]; exact (Equiv.swap (a k) (b k)).symm_apply_apply (x k)
      · have hcfa : ¬ca (f x) := fun h ↦ hab fun i hi ↦ by rw [← h i hi, hfa i hi]
        ext k
        have hffx : f (f x) = fun k ↦ if k < N then a k else Equiv.swap (a k) (b k) (f x k) := by
          simp only [f, hcfa, hfa, ↓reduceIte]
        rw [hffx, hfx]
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte]
          exact (hax k (Finset.mem_range.2 hk)).symm
        · simp only [hk, ↓reduceIte]
          rw [← Equiv.symm_swap (a k) (b k)]; exact (Equiv.swap (a k) (b k)).symm_apply_apply (x k)
    · by_cases hbx : cb x
      · have hfx : f x = fun k ↦ if k < N then a k else Equiv.swap (a k) (b k) (x k) := by
          simp only [f, hax, hbx, ↓reduceIte]
        have hfb : ca (f x) := fun i hi ↦ by rw [hfx]; simp [Finset.mem_range.1 hi]
        ext k
        have hffx : f (f x) = fun k ↦ if k < N then b k else Equiv.swap (a k) (b k) (f x k) := by
          simp only [f, hfb, ↓reduceIte]
        rw [hffx, hfx]
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte]
          exact (hbx k (Finset.mem_range.2 hk)).symm
        · simp only [hk, ↓reduceIte]
          rw [← Equiv.symm_swap (a k) (b k)]; exact (Equiv.swap (a k) (b k)).symm_apply_apply (x k)
      · simp only [f, hax, hbx, ↓reduceIte]
  have hf_cont : Continuous f := by
    refine continuous_pi fun k ↦ ?_
    have hfk : (fun x ↦ f x k) = fun x ↦
        if ca x then (if k < N then b k else Equiv.swap (a k) (b k) (x k))
        else if cb x then (if k < N then a k else Equiv.swap (a k) (b k) (x k))
        else x k := funext fun x ↦ by
      by_cases h1 : ca x
      · simp only [f, h1, ↓reduceIte]
      · by_cases h2 : cb x
        · simp only [f, h1, h2, ↓reduceIte]
        · simp only [f, h1, h2, ↓reduceIte]
    rw [hfk]
    have h1 : Continuous (fun x : ℕ → α ↦
        if k < N then b k else Equiv.swap (a k) (b k) (x k)) := by
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte]; exact continuous_const
      · simp only [hk, ↓reduceIte]
        exact continuous_of_discreteTopology.comp (continuous_apply k)
    have h2 : Continuous (fun x : ℕ → α ↦
        if k < N then a k else Equiv.swap (a k) (b k) (x k)) := by
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte]; exact continuous_const
      · simp only [hk, ↓reduceIte]
        exact continuous_of_discreteTopology.comp (continuous_apply k)
    refine Continuous.if (fun x hx ↦ False.elim (by
      rw [hca_clopen.frontier_eq] at hx; exact hx)) h1 ?_
    exact Continuous.if (fun x hx ↦ False.elim (by
      rw [hcb_clopen.frontier_eq] at hx; exact hx)) h2 (continuous_apply k)
  exact
    { toEquiv := hf_inv.toPerm f
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }

theorem piDiscreteCylinderSwap_apply_left {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (N : ℕ) (a b : ℕ → α) : piDiscreteCylinderSwap N a b a = b := by
  classical
  ext k
  change (if ∀ i ∈ Finset.range N, a i = a i then
      fun k ↦ if k < N then b k else Equiv.swap (a k) (b k) (a k) else _) k = b k
  have h1 : ∀ i ∈ Finset.range N, a i = a i := fun _ _ ↦ rfl
  rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h]
  by_cases hk : k < N
  · exact ite_eq_left_iff.2 fun h ↦ absurd hk h
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hk]
    exact Equiv.swap_apply_left (a k) (b k)

theorem piDiscreteCylinderSwap_apply_outside {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (N : ℕ) (a b z : ℕ → α)
    (hza : ¬∀ i ∈ Finset.range N, z i = a i) (hzb : ¬∀ i ∈ Finset.range N, z i = b i) :
    piDiscreteCylinderSwap N a b z = z := by
  classical
  change (if ∀ i ∈ Finset.range N, z i = a i then _
    else if ∀ i ∈ Finset.range N, z i = b i then _ else z) = z
  simp only [hza, hzb, ↓reduceIte]

/-- For any discrete type `α`, `ℕ → α` is strongly locally homogeneous. -/
theorem piDiscrete_slh {α : Type*} [TopologicalSpace α] [DiscreteTopology α] :
    StronglyLocallyHomogeneousSpace (ℕ → α) := by
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  rw [isOpen_pi_iff] at hWo
  obtain ⟨I, u, hu, hIW⟩ := hWo x hxW
  let N : ℕ := I.sup id + 1
  let U : Set (ℕ → α) := ⋂ i ∈ Finset.range N, (fun y : ℕ → α ↦ y i) ⁻¹' {x i}
  have hUo : IsOpen U := (Finset.range N).finite_toSet.isOpen_biInter fun i _ ↦
    (isOpen_discrete {x i}).preimage (continuous_apply i)
  have hxU : x ∈ U := by simp [U]
  have hUW : U ⊆ W := fun y hy ↦ hIW fun i hiI ↦ by
    have hiN : i ∈ Finset.range N :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI))
    have hyi : y i = x i := mem_iInter₂.1 hy i hiN
    rw [hyi]
    exact (hu i hiI).2
  refine ⟨U, hUo, hxU, hUW, fun a ha b hb ↦ ?_⟩
  refine ⟨piDiscreteCylinderSwap N a b, piDiscreteCylinderSwap_apply_left N a b, fun z hz ↦ ?_⟩
  have ha_eq : ∀ i ∈ Finset.range N, a i = x i := fun i hi ↦ mem_iInter₂.1 ha i hi
  have hb_eq : ∀ i ∈ Finset.range N, b i = x i := fun i hi ↦ mem_iInter₂.1 hb i hi
  exact piDiscreteCylinderSwap_apply_outside N a b z
    (fun h ↦ hz (mem_iInter₂.2 fun i hi ↦ (h i hi).trans (ha_eq i hi)))
    (fun h ↦ hz (mem_iInter₂.2 fun i hi ↦ (h i hi).trans (hb_eq i hi)))

/-- For any discrete type `α`, `ℕ → α` is strongly 2-homogeneous. -/
theorem piDiscrete_stronglyTwoHomogeneous {α : Type*} [TopologicalSpace α] [DiscreteTopology α] :
    StronglyTwoHomogeneousSpace (ℕ → α) := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let g : (ℕ → α) ≃ₜ (ℕ → α) := piDiscreteCylinderSwap 0 x₁ y₁
  have hg₁ : g x₁ = y₁ := piDiscreteCylinderSwap_apply_left 0 x₁ y₁
  have hne₁ : g x₂ ≠ y₁ := fun heq ↦ hx (g.injective (hg₁.trans heq.symm))
  obtain ⟨i₁, hi₁⟩ : ∃ i, g x₂ i ≠ y₁ i := by
    by_contra hall; push Not at hall; exact hne₁ (funext hall)
  obtain ⟨i₂, hi₂⟩ : ∃ i, y₂ i ≠ y₁ i := by
    by_contra hall; push Not at hall; exact hy (funext hall).symm
  let N := max i₁ i₂ + 1
  let f : (ℕ → α) ≃ₜ (ℕ → α) := piDiscreteCylinderSwap N (g x₂) y₂
  refine ⟨g.trans f, ?_, ?_⟩
  · change f (g x₁) = y₁
    rw [hg₁]
    exact piDiscreteCylinderSwap_apply_outside N (g x₂) y₂ y₁
      (fun h ↦ hi₁ (h i₁ (Finset.mem_range.2 (by omega))).symm)
      (fun h ↦ hi₂ (h i₂ (Finset.mem_range.2 (by omega))).symm)
  · exact piDiscreteCylinderSwap_apply_left N (g x₂) y₂

/-- `ℕ → Bool` (Cantor space) is strongly locally homogeneous. -/
theorem cantor_slh : StronglyLocallyHomogeneousSpace (ℕ → Bool) := piDiscrete_slh

/-- `ℕ → Bool` (Cantor space) is strongly 2-homogeneous. -/
theorem cantor_stronglyTwoHomogeneous : StronglyTwoHomogeneousSpace (ℕ → Bool) :=
  piDiscrete_stronglyTwoHomogeneous

/-- `ℕ → ℕ` (Baire space) is strongly locally homogeneous. -/
theorem baire_slh : StronglyLocallyHomogeneousSpace (ℕ → ℕ) := piDiscrete_slh

/-- `ℕ → ℕ` (Baire space) is strongly 2-homogeneous. -/
theorem baire_stronglyTwoHomogeneous : StronglyTwoHomogeneousSpace (ℕ → ℕ) :=
  piDiscrete_stronglyTwoHomogeneous

/-- Helper clopen involutions for `baire_not_compactOpenHomeoGroup`. -/
private def baireShear1 (I : Finset ℕ) (N M : ℕ) (hNI : N ∉ I) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  let c (x : ℕ → ℕ) : Prop := ∀ i ∈ I, x i = 0
  let f (x : ℕ → ℕ) : ℕ → ℕ :=
    if c x then Function.update x N (Equiv.swap 0 (M + 1) (x N)) else x
  have hc_clopen : IsClopen {x : ℕ → ℕ | c x} := by
    have heq : {x : ℕ → ℕ | c x} = ⋂ i ∈ I, (fun x : ℕ → ℕ ↦ x i) ⁻¹' {0} := by ext x; simp [c]
    rw [heq]
    exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete {0}).preimage (continuous_apply i),
      I.finite_toSet.isOpen_biInter fun i _ ↦ (isOpen_discrete {0}).preimage (continuous_apply i)⟩
  have hf_inv : Involutive f := fun x ↦ by
    by_cases hcx : c x
    · have hfx : f x = Function.update x N (Equiv.swap 0 (M + 1) (x N)) := by
        simp only [f, hcx, ↓reduceIte]
      have hcf : c (f x) := fun i hi ↦ by
        have hiN : i ≠ N := fun h ↦ hNI (h ▸ hi)
        rw [hfx, Function.update_of_ne hiN]
        exact hcx i hi
      have hffx : f (f x) = Function.update (f x) N (Equiv.swap 0 (M + 1) (f x N)) := by
        simp only [f, hcf, ↓reduceIte]
      ext k
      rw [hffx, hfx]
      by_cases hk : k = N
      · subst hk
        rw [Function.update_self, Function.update_self]
        rw [← Equiv.symm_swap 0 (M + 1)]; exact (Equiv.swap 0 (M + 1)).symm_apply_apply (x k)
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    · simp only [f, hcx, ↓reduceIte]
  have hf_cont : Continuous f := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = N
    · subst hk
      have hfk : (fun x ↦ f x k) = fun x ↦
          if c x then Equiv.swap 0 (M + 1) (x k) else x k := funext fun x ↦ by
        by_cases h : c x <;> simp only [f, h, ↓reduceIte, Function.update_self]
      rw [hfk]
      exact Continuous.if (fun x hx ↦ False.elim (by rw [hc_clopen.frontier_eq] at hx; exact hx))
        (continuous_of_discreteTopology.comp (continuous_apply k)) (continuous_apply k)
    · have hfk : (fun x ↦ f x k) = fun x ↦ x k := funext fun x ↦ by
        by_cases h : c x <;> simp only [f, h, ↓reduceIte, Function.update_of_ne hk]
      rw [hfk]; exact continuous_apply k
  { toEquiv := hf_inv.toPerm f
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont }

private def baireShear2 (N M : ℕ) (hN0 : N ≠ 0) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  let f (x : ℕ → ℕ) : ℕ → ℕ :=
    if x N = M + 1 then Function.update x 0 (Equiv.swap 0 1 (x 0)) else x
  have hf_inv : Involutive f := fun x ↦ by
    by_cases h : x N = M + 1
    · have hfx : f x = Function.update x 0 (Equiv.swap 0 1 (x 0)) := by simp only [f, h, ↓reduceIte]
      have h2 : f x N = M + 1 := by rw [hfx, Function.update_of_ne hN0]; exact h
      have hffx : f (f x) = Function.update (f x) 0 (Equiv.swap 0 1 (f x 0)) := by
        simp only [f, h2, ↓reduceIte]
      ext k
      rw [hffx, hfx]
      by_cases hk : k = 0
      · subst hk
        rw [Function.update_self, Function.update_self]
        rw [← Equiv.symm_swap 0 1]; exact (Equiv.swap 0 1).symm_apply_apply (x 0)
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    · simp only [f, h, ↓reduceIte]
  have hf_cont : Continuous f := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have hfk : (fun x ↦ f x 0) = fun x ↦
          if x N = M + 1 then Equiv.swap 0 1 (x 0) else x 0 := funext fun x ↦ by
        by_cases h : x N = M + 1 <;> simp only [f, h, ↓reduceIte, Function.update_self]
      rw [hfk]
      have hcl : IsClopen {x : ℕ → ℕ | x N = M + 1} := by
        have heq : {x : ℕ → ℕ | x N = M + 1} = (fun x : ℕ → ℕ ↦ x N) ⁻¹' {M + 1} := rfl
        rw [heq]
        exact ⟨(isClosed_discrete {M + 1}).preimage (continuous_apply N),
         (isOpen_discrete {M + 1}).preimage (continuous_apply N)⟩
      exact Continuous.if (fun x hx ↦ False.elim (by rw [hcl.frontier_eq] at hx; exact hx))
        (continuous_of_discreteTopology.comp (continuous_apply 0)) (continuous_apply 0)
    · have hfk : (fun x ↦ f x k) = fun x ↦ x k := funext fun x ↦ by
        by_cases h : x N = M + 1 <;> simp only [f, h, ↓reduceIte, Function.update_of_ne hk]
      rw [hfk]; exact continuous_apply k
  { toEquiv := hf_inv.toPerm f
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont }

/-- Composition is discontinuous in `Homeo_{co}(ℕ → ℕ)` (Baire space). -/
theorem baire_not_compactOpenHomeoGroup : ¬CompactOpenHomeoGroup (ℕ → ℕ) := by
  intro hco
  let : TopologicalSpace ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) := compactOpenHomeoTopology (ℕ → ℕ)
  let U₀ : Set (ℕ → ℕ) := {x : ℕ → ℕ | x 0 = 0}
  have hU₀o : IsOpen U₀ := (isOpen_discrete {0}).preimage (continuous_apply 0)
  let W : Set ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) :=
    Homeomorph.asContinuousMap ⁻¹' {f : C(ℕ → ℕ, ℕ → ℕ) | MapsTo f {(0 : ℕ → ℕ)} U₀}
  have hWo : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hU₀o).preimage continuous_induced_dom
  have hreflW : (Homeomorph.refl (ℕ → ℕ), Homeomorph.refl (ℕ → ℕ)) ∈
      (fun p : ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) × ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) ↦ p.1.trans p.2) ⁻¹' W := by
    simp [W, MapsTo, U₀]
  have hcomp_open : IsOpen
      ((fun p : ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) × ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) ↦ p.1.trans p.2) ⁻¹' W) :=
    hWo.preimage hco.continuous_comp
  rw [isOpen_prod_iff] at hcomp_open
  obtain ⟨A, B, hAo, hBo, hreflA, hreflB, hAB⟩ := hcomp_open _ _ hreflW
  let A' := A ∩ B
  have hA'o : IsOpen A' := hAo.inter hBo
  have hreflA' : Homeomorph.refl (ℕ → ℕ) ∈ A' := ⟨hreflA, hreflB⟩
  rw [isOpen_induced_iff] at hA'o
  obtain ⟨V, hVo, hVA'⟩ := hA'o
  have hreflV : (Homeomorph.refl (ℕ → ℕ)).asContinuousMap ∈ V := by
    rw [← hVA'] at hreflA'; exact hreflA'
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set (ℕ → ℕ)) (U : Set (ℕ → ℕ)) ↦ {f : C(ℕ → ℕ, ℕ → ℕ) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨hSfin, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  have hKU : ∀ s : S, ∃ K U : Set (ℕ → ℕ),
      IsCompact K ∧ IsOpen U ∧ s.val = {f : C(ℕ → ℕ, ℕ → ℕ) | MapsTo f K U} :=
    fun s ↦ by obtain ⟨K, hK, U, hU, hse⟩ := hSsub s.property; exact ⟨K, U, hK, hU, hse.symm⟩
  choose Kf Uf hKf hUf hs_eq using hKU
  have : Finite S := hSfin.to_subtype
  let K : Set (ℕ → ℕ) := ⋃ s : S, Kf s
  have hKcmp : IsCompact K := isCompact_iUnion hKf
  classical
  let G : Set (ℕ → ℕ) := ⋂ s : S, if (0 : ℕ → ℕ) ∈ Kf s then Uf s else (Kf s)ᶜ
  have hGo : IsOpen G := isOpen_iInter_of_finite fun s ↦ by
    by_cases h0 : (0 : ℕ → ℕ) ∈ Kf s
    · simp only [h0, ↓reduceIte]; exact hUf s
    · simp only [h0, ↓reduceIte]; exact (hKf s).isClosed.isOpen_compl
  have h0G : (0 : ℕ → ℕ) ∈ G := by
    refine mem_iInter.2 fun s ↦ ?_
    by_cases h0 : (0 : ℕ → ℕ) ∈ Kf s
    · simp only [h0, ↓reduceIte]
      have hid := hreflS s.val s.property
      change (Homeomorph.refl _).asContinuousMap ∈ s.val at hid
      rw [hs_eq s] at hid
      exact hid h0
    · simp only [h0, ↓reduceIte]; exact h0
  rw [isOpen_pi_iff] at hGo
  obtain ⟨I, u, hu, hIG⟩ := hGo 0 h0G
  let N : ℕ := (insert 0 I).sup id + 1
  have hN0 : N ≠ 0 := by
    have : 0 ≤ (insert 0 I).sup id := Finset.le_sup (f := id) (Finset.mem_insert_self 0 I)
    omega
  have hNI : N ∉ I := fun hmem ↦ by
    have : N ≤ (insert 0 I).sup id := Finset.le_sup (f := id) (Finset.mem_insert_of_mem hmem)
    omega
  have hKN_fin : ((fun x : ℕ → ℕ ↦ x N) '' K).Finite :=
    (hKcmp.image (continuous_apply N)).finite_of_discrete
  let M : ℕ := hKN_fin.toFinset.sup id
  have hM : ∀ x ∈ K, x N ≤ M := fun x hx ↦
    Finset.le_sup (f := id) (hKN_fin.mem_toFinset.2 ⟨x, hx, rfl⟩)
  let g : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) := baireShear1 I N M hNI
  let f : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) := baireShear2 N M hN0
  have hgS : g.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    let si : S := ⟨s, hs⟩
    change g.asContinuousMap ∈ si.val
    rw [hs_eq si]
    intro x hxK
    by_cases hxI : ∀ i ∈ I, x i = 0
    · have hxC : x ∈ (I : Set ℕ).pi u := fun i hi ↦ by
        rw [hxI i hi]; exact (hu i hi).2
      have hgxC : g x ∈ (I : Set ℕ).pi u := fun i hi ↦ by
        have hiN : i ≠ N := fun h ↦ hNI (h ▸ hi)
        have hgi : g x i = 0 := by
          change (if ∀ j ∈ I, x j = 0 then
            Function.update x N (Equiv.swap 0 (M + 1) (x N)) else x) i = 0
          rw [ite_eq_left_iff.2 fun h ↦ absurd hxI h, Function.update_of_ne hiN]
          exact hxI i hi
        rw [hgi]; exact (hu i hi).2
      have h0in : (0 : ℕ → ℕ) ∈ Kf si := by
        by_contra h0not
        have hmem := mem_iInter.1 (hIG hxC) si
        simp only [h0not, ↓reduceIte] at hmem
        exact hmem hxK
      have hmem := mem_iInter.1 (hIG hgxC) si
      simp only [h0in, ↓reduceIte] at hmem
      exact hmem
    · have hgx : g x = x := by
        change (if ∀ j ∈ I, x j = 0 then _ else x) = x
        exact ite_eq_right_iff.2 fun h ↦ absurd h hxI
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
    have hle : x N ≤ M := hM x (mem_iUnion.2 ⟨si, hxK⟩)
    have hne : x N ≠ M + 1 := by omega
    have hfx : f x = x := by
      change (if x N = M + 1 then _ else x) = x
      exact ite_eq_right_iff.2 fun h ↦ absurd h hne
    change f x ∈ Uf si
    rw [hfx]
    have hid := hreflS s hs
    change (Homeomorph.refl _).asContinuousMap ∈ si.val at hid
    rw [hs_eq si] at hid
    exact hid hxK
  have hgA' : g ∈ A' := by rw [← hVA']; exact hSV hgS
  have hfA' : f ∈ A' := by rw [← hVA']; exact hSV hfS
  have hgfW : g.trans f ∈ W := hAB (mk_mem_prod hgA'.1 hfA'.2)
  have h0eq : (f (g 0)) 0 = 0 := hgfW (mem_singleton _)
  have hg0N : g 0 N = M + 1 := by
    have h0I : ∀ j ∈ I, (0 : ℕ → ℕ) j = 0 := fun _ _ ↦ rfl
    change (if ∀ j ∈ I, (0 : ℕ → ℕ) j = 0 then
      Function.update (0 : ℕ → ℕ) N (Equiv.swap 0 (M + 1) ((0 : ℕ → ℕ) N)) else 0) N = M + 1
    rw [ite_eq_left_iff.2 fun h ↦ absurd h0I h, Function.update_self]
    exact Equiv.swap_apply_left 0 (M + 1)
  have hg00 : g 0 0 = 0 := by
    have h0I : ∀ j ∈ I, (0 : ℕ → ℕ) j = 0 := fun _ _ ↦ rfl
    change (if ∀ j ∈ I, (0 : ℕ → ℕ) j = 0 then
      Function.update (0 : ℕ → ℕ) N (Equiv.swap 0 (M + 1) ((0 : ℕ → ℕ) N)) else 0) 0 = 0
    rw [ite_eq_left_iff.2 fun h ↦ absurd h0I h, Function.update_of_ne hN0.symm]
    rfl
  have hfg0 : (f (g 0)) 0 = 1 := by
    change (if g 0 N = M + 1 then Function.update (g 0) 0 (Equiv.swap 0 1 (g 0 0)) else g 0) 0 = 1
    rw [ite_eq_left_iff.2 fun h ↦ absurd hg0N h, Function.update_self, hg00]
    exact Equiv.swap_apply_left 0 1
  omega

/-! ### 3. Rational numbers (`ℚ`) -/

private lemma continuous_ratCast_real : Continuous ((↑) : ℚ → ℝ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  exact ⟨ε, hε, fun y hy ↦ by rwa [Rat.dist_eq] at hy⟩

/-- `ℚ` admits a topological group structure (`(ℚ, +)`). -/
theorem rat_admitsGroup : AdmitsTopologicalGroupStructure ℚ :=
  letI : Group ℚ := inferInstanceAs (Group (Multiplicative ℚ))
  ⟨this, { continuous_mul := continuous_add, continuous_inv := continuous_neg }⟩

/-- `ℚ` is strongly 2-homogeneous (via rational affine homeomorphisms). -/
theorem rat_stronglyTwoHomogeneous : StronglyTwoHomogeneousSpace ℚ := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let a : ℚ := (y₂ - y₁) / (x₂ - x₁)
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.2 hy.symm) (sub_ne_zero.2 hx.symm)
  let h : ℚ ≃ₜ ℚ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight (y₁ - a * x₁))
  refine ⟨h, ?_, ?_⟩
  · change a * x₁ + (y₁ - a * x₁) = y₁; ring
  · change a * x₂ + (y₁ - a * x₁) = y₂
    have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.2 hx.symm
    have : a * (x₂ - x₁) = y₂ - y₁ := div_mul_cancel₀ _ hdx
    linarith

/-- Piecewise-linear bump homeomorphism of `ℚ` supported on `(c, d)` sending `a ↦ b`. -/
private def ratBumpHomeo {c d a b : ℚ} (hca : c < a) (had : a < d) (hcb : c < b) (hbd : b < d) :
    ℚ ≃ₜ ℚ :=
  let f : ℚ → ℚ := fun t ↦
    if t ≤ c then t
    else if t ≤ a then c + ((b - c) / (a - c)) * (t - c)
    else if t ≤ d then b + ((d - b) / (d - a)) * (t - a)
    else t
  let g : ℚ → ℚ := fun t ↦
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
  have hcf : Continuous f := by
    have hg1 : Continuous (fun t : ℚ ↦ if t ≤ d then b + ((d - b) / (d - a)) * (t - a) else t) := by
      refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
      intro t ht; rw [ht]; field_simp [had0]; ring
    have hg2 : Continuous (fun t : ℚ ↦ if t ≤ a then c + ((b - c) / (a - c)) * (t - c) else
        if t ≤ d then b + ((d - b) / (d - a)) * (t - a) else t) := by
      refine Continuous.if_le (by fun_prop) hg1 continuous_id continuous_const ?_
      intro t ht; rw [ht]; simp only [had.le, ↓reduceIte]; field_simp [hca0]; ring
    refine Continuous.if_le continuous_id hg2 continuous_id continuous_const ?_
    intro t ht; rw [ht]; simp only [hca.le, ↓reduceIte]; ring
  have hcg : Continuous g := by
    have hg1 : Continuous (fun t : ℚ ↦ if t ≤ d then a + ((d - a) / (d - b)) * (t - b) else t) := by
      refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
      intro t ht; rw [ht]; field_simp [hbd0]; ring
    have hg2 : Continuous (fun t : ℚ ↦ if t ≤ b then c + ((a - c) / (b - c)) * (t - c) else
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
  { toEquiv := ⟨f, g, hfg, hgf⟩
    continuous_toFun := hcf
    continuous_invFun := hcg }

/-- `ℚ` is strongly locally homogeneous. -/
theorem rat_slh : StronglyLocallyHomogeneousSpace ℚ := by
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hxW
  obtain ⟨r, hr0_r, hrε⟩ := exists_rat_btwn hε
  have hr0 : (0 : ℚ) < r := Rat.cast_pos.1 hr0_r
  refine ⟨Ioo (x - r) (x + r), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_, fun a ha b hb ↦ ?_⟩
  · intro z hz
    apply hball
    rw [Metric.mem_ball, Rat.dist_eq, abs_lt]
    have h1 : ((x - r : ℚ) : ℝ) < (z : ℝ) := Rat.cast_lt.2 hz.1
    have h2 : (z : ℝ) < ((x + r : ℚ) : ℝ) := Rat.cast_lt.2 hz.2
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · refine ⟨ratBumpHomeo ha.1 ha.2 hb.1 hb.2, ?_, fun z hz ↦ ?_⟩
    · change (if a ≤ x - r then a
        else if a ≤ a then (x - r) + ((b - (x - r)) / (a - (x - r))) * (a - (x - r))
        else _) = b
      have hca : x - r < a := ha.1
      have hca0 : a - (x - r) ≠ 0 := (sub_pos.2 hca).ne'
      simp only [not_le.2 hca, le_rfl, ↓reduceIte]
      field_simp [hca0]; ring
    · rw [mem_Ioo, not_and_or] at hz
      change (if z ≤ x - r then z
        else if z ≤ a then (x - r) + ((b - (x - r)) / (a - (x - r))) * (z - (x - r))
        else if z ≤ x + r then b + (((x + r) - b) / ((x + r) - a)) * (z - a)
        else z) = z
      rcases hz with hzc | hzd
      · simp [not_lt.1 hzc]
      · have hzc' : ¬z ≤ x - r := fun h ↦ hzd (lt_of_le_of_lt h (ha.1.trans ha.2))
        have hza' : ¬z ≤ a := fun h ↦ hzd (lt_of_le_of_lt h ha.2)
        by_cases hzd_eq : z = x + r
        · subst hzd_eq
          have had0 : (x + r) - a ≠ 0 := (sub_pos.2 ha.2).ne'
          simp only [hzc', hza', le_rfl, ↓reduceIte]
          field_simp [had0]; ring
        · have hzd' : ¬z ≤ x + r := not_le.2 (lt_of_le_of_ne (not_lt.1 hzd) (Ne.symm hzd_eq))
          simp [hzc', hza', hzd']

/-- `ℚ` does not have a torsion homeomorphism group (`x ↦ x + 1`). -/
theorem rat_not_torsion : ¬TorsionHomeomorphismGroup ℚ := by
  intro htor
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (Homeomorph.addRight (1 : ℚ))
  have hpow : ∀ m : ℕ, ((Homeomorph.addRight (1 : ℚ) : ℚ → ℚ)^[m] 0) = (m : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((Homeomorph.addRight (1 : ℚ) : ℚ → ℚ)^[m] 0) + 1 = _
      rw [ih]; push_cast; rfl
  have h0 : (n : ℚ) = 0 := (hpow n).symm.trans (congrFun hiter (0 : ℚ))
  have : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.2 hn
  linarith

/-- Helper: swap two disjoint open irrational-radius balls in `ℚ`. -/
private def ratSwapClopenBalls (q c : ℚ) (δ : ℝ) (hirr : Irrational δ)
    (hdisj : 2 * δ < |(c : ℝ) - (q : ℝ)|) : ℚ ≃ₜ ℚ :=
  let f : ℚ → ℚ := fun x ↦
    if |(x : ℝ) - (q : ℝ)| < δ then x + (c - q)
    else if |(x : ℝ) - (c : ℝ)| < δ then x + (q - c)
    else x
  have hclopen : ∀ (a : ℚ), IsClopen {x : ℚ | |(x : ℝ) - (a : ℝ)| < δ} := fun a ↦ by
    have hcont : Continuous (fun x : ℚ ↦ |(x : ℝ) - (a : ℝ)|) :=
      continuous_abs.comp (continuous_ratCast_real.sub continuous_const)
    refine ⟨?_, isOpen_lt hcont continuous_const⟩
    have heq : {x : ℚ | |(x : ℝ) - (a : ℝ)| < δ} = {x : ℚ | |(x : ℝ) - (a : ℝ)| ≤ δ} := by
      ext x
      simp only [mem_ofPred_eq]
      refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
      exact hirr ⟨|x - a|, by
        have h1 : ((|x - a| : ℚ) : ℝ) = |(x : ℝ) - (a : ℝ)| := by rw [Rat.cast_abs, Rat.cast_sub]
        exact h1.trans heq⟩
    rw [heq]
    exact isClosed_le hcont continuous_const
  have hf_inv : Involutive f := fun x ↦ by
    by_cases h1 : |(x : ℝ) - (q : ℝ)| < δ
    · have h2 : ¬|((x + (c - q) : ℚ) : ℝ) - (q : ℝ)| < δ := by
        push_cast
        intro hlt
        have htri : |(c : ℝ) - (q : ℝ)| ≤
            |(x : ℝ) + ((c : ℝ) - (q : ℝ)) - (q : ℝ)| + |(x : ℝ) - (q : ℝ)| := by
          convert abs_sub ((x : ℝ) + ((c : ℝ) - (q : ℝ)) - (q : ℝ)) ((x : ℝ) - (q : ℝ)) using 2
          ring
        linarith
      have h3 : |((x + (c - q) : ℚ) : ℝ) - (c : ℝ)| < δ := by
        push_cast
        have : (x : ℝ) + ((c : ℝ) - (q : ℝ)) - (c : ℝ) = (x : ℝ) - (q : ℝ) := by ring
        rwa [this]
      simp only [f, h1, h2, h3, ↓reduceIte]
      ring
    · by_cases h2 : |(x : ℝ) - (c : ℝ)| < δ
      · have h3 : |((x + (q - c) : ℚ) : ℝ) - (q : ℝ)| < δ := by
          push_cast
          have : (x : ℝ) + ((q : ℝ) - (c : ℝ)) - (q : ℝ) = (x : ℝ) - (c : ℝ) := by ring
          rwa [this]
        simp only [f, h1, h2, h3, ↓reduceIte]
        ring
      · simp only [f, h1, h2, ↓reduceIte]
  have hf_cont : Continuous f := by
    refine Continuous.if (fun x hx ↦ False.elim (by
      rw [(hclopen q).frontier_eq] at hx; exact hx)) (continuous_id.add continuous_const) ?_
    exact Continuous.if (fun x hx ↦ False.elim (by
      rw [(hclopen c).frontier_eq] at hx; exact hx))
      (continuous_id.add continuous_const) continuous_id
  { toEquiv := hf_inv.toPerm f
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont }

private lemma ratSwapClopenBalls_apply_center (q c : ℚ) (δ : ℝ) (hδ : 0 < δ)
    (hirr : Irrational δ) (hdisj : 2 * δ < |(c : ℝ) - (q : ℝ)|) :
    ratSwapClopenBalls q c δ hirr hdisj q = c := by
  change (if |(q : ℝ) - (q : ℝ)| < δ then q + (c - q) else _) = c
  rw [sub_self, abs_zero, ite_eq_left_iff.2 fun h ↦ absurd hδ h]
  ring

private lemma ratSwapClopenBalls_apply_outside (q c : ℚ) (δ : ℝ)
    (hirr : Irrational δ) (hdisj : 2 * δ < |(c : ℝ) - (q : ℝ)|) (x : ℚ)
    (h1 : ¬|(x : ℝ) - (q : ℝ)| < δ) (h2 : ¬|(x : ℝ) - (c : ℝ)| < δ) :
    ratSwapClopenBalls q c δ hirr hdisj x = x := by
  change (if |(x : ℝ) - (q : ℝ)| < δ then _ else if |(x : ℝ) - (c : ℝ)| < δ then _ else x) = x
  rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_right_iff.2 fun h ↦ absurd h h2]

/-- `ℚ` has an uncountable homeomorphism group
(independent swaps of irrational-endpoint intervals). -/
theorem rat_not_countableHomeo : ¬CountableHomeomorphismGroup ℚ := by
  intro hcnt
  have := hcnt.out
  let idx (x : ℚ) : ℤ := ⌊(x : ℝ) - Real.sqrt 2 / 2⌋
  have hidx_cont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro k
    have heq : idx ⁻¹' {k} = {x : ℚ |
        (k : ℝ) + Real.sqrt 2 / 2 < (x : ℝ) ∧ (x : ℝ) < (k + 1 : ℝ) + Real.sqrt 2 / 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, idx, Int.floor_eq_iff]
      constructor
      · intro ⟨h1, h2⟩
        have hne : (k : ℝ) ≠ (x : ℝ) - Real.sqrt 2 / 2 := fun heq ↦ by
          refine irrational_sqrt_two ⟨2 * (x - k), ?_⟩
          push_cast; linarith
        exact ⟨lt_of_le_of_ne (by linarith) (fun h ↦ hne (by linarith)), by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact (isOpen_lt continuous_const continuous_ratCast_real).inter
      (isOpen_lt continuous_ratCast_real continuous_const)
  let φ (s : ℕ → Bool) : ℚ ≃ₜ ℚ :=
    let g (x : ℚ) : ℚ :=
      if 0 ≤ idx x ∧ s ((idx x).toNat / 2) = true then
        if (idx x).toNat % 2 = 0 then x + 1 else x - 1
      else x
    have hg_inv : Involutive g := fun x ↦ by
      by_cases h : 0 ≤ idx x ∧ s ((idx x).toNat / 2) = true
      · by_cases hm : (idx x).toNat % 2 = 0
        · have hidx1 : idx (x + 1) = idx x + 1 := by
            dsimp [idx]; push_cast
            have : (x : ℝ) + 1 - Real.sqrt 2 / 2 = ((x : ℝ) - Real.sqrt 2 / 2) + 1 := by ring
            rw [this, Int.floor_add_one]
          have h1 : 0 ≤ idx (x + 1) := by omega
          have hdiv : (idx (x + 1)).toNat / 2 = (idx x).toNat / 2 := by omega
          have hmod : (idx (x + 1)).toNat % 2 ≠ 0 := by omega
          simp only [g, h, hm, h1, hdiv, hmod, and_self, ↓reduceIte]
          ring
        · have hidx1 : idx (x - 1) = idx x - 1 := by
            dsimp [idx]; push_cast
            have : (x : ℝ) - 1 - Real.sqrt 2 / 2 = ((x : ℝ) - Real.sqrt 2 / 2) - 1 := by ring
            rw [this, Int.floor_sub_one]
          have h1 : 0 ≤ idx (x - 1) := by omega
          have hdiv : (idx (x - 1)).toNat / 2 = (idx x).toNat / 2 := by omega
          have hmod : (idx (x - 1)).toNat % 2 = 0 := by omega
          simp only [g, h, hm, h1, hdiv, hmod, and_self, ↓reduceIte]
          ring
      · simp only [g, h, ↓reduceIte]
    have hg_cont : Continuous g := by
      have hopen : ∀ k : ℤ, IsOpen (idx ⁻¹' {k}) := fun k ↦ (isOpen_discrete {k}).preimage hidx_cont
      rw [continuous_iff_continuousAt]
      intro x
      have hnhd : idx ⁻¹' {idx x} ∈ 𝓝 x := (hopen (idx x)).mem_nhds rfl
      have heq : g =ᶠ[𝓝 x] fun y ↦
          if 0 ≤ idx x ∧ s ((idx x).toNat / 2) = true then
            if (idx x).toNat % 2 = 0 then y + 1 else y - 1
          else y := by
        filter_upwards [hnhd] with y hy
        have hy' : idx y = idx x := hy
        simp [g, hy']
      exact ContinuousAt.congr (by split_ifs <;> fun_prop) heq.symm
    { toEquiv := hg_inv.toPerm g
      continuous_toFun := hg_cont
      continuous_invFun := hg_cont }
  have hφ : Injective φ := fun s₁ s₂ hs ↦ by
    funext n
    have hidxn : idx ((2 * n + 1 : ℕ) : ℚ) = (2 * n : ℤ) := by
      dsimp [idx]; push_cast
      rw [Int.floor_eq_iff]
      have hsq1 : (1 : ℝ) < Real.sqrt 2 := by
        have := Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num); simpa using this
      have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hcast : (((2 * n + 1 : ℕ) : ℚ) : ℝ) = (2 * n : ℝ) + 1 := by push_cast; ring
      have hcast2 : (((2 * n : ℤ) : ℝ)) = (2 * n : ℝ) := by push_cast; ring
      constructor <;> linarith
    have hpt := congrArg (fun k : ℚ ≃ₜ ℚ ↦ k ((2 * n + 1 : ℕ) : ℚ)) hs
    change (if 0 ≤ idx _ ∧ s₁ ((idx _).toNat / 2) = true then _ else _) =
      (if 0 ≤ idx _ ∧ s₂ ((idx _).toNat / 2) = true then _ else _) at hpt
    rw [hidxn] at hpt
    have hge0 : (0 : ℤ) ≤ (2 * n : ℤ) := by omega
    have hdiv : (2 * n : ℤ).toNat / 2 = n := by omega
    have hmod : (2 * n : ℤ).toNat % 2 = 0 := by omega
    simp only [hge0, hdiv, hmod, true_and, ↓reduceIte] at hpt
    cases h1 : s₁ n <;> cases h2 : s₂ n
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hpt; linarith
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hpt; linarith
    · rfl
  have : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases hb : g n n <;> simp [hb] at hnn

/-- Helper: properties of `ratBumpHomeo` on `(-r, r)` sending `0 ↦ q`. -/
private lemma ratBump_maps_Ioo {r q : ℚ} (hq0 : 0 < q) (hqr : q < r) (hr0 : 0 < r)
    (hneg : -r < 0) (hnegq : -r < q) :
    let g := ratBumpHomeo (c := -r) (d := r) (a := 0) (b := q) hneg hr0 hnegq hqr
    g 0 = q ∧ (∀ x ∈ Ioo (-r) r, g x ∈ Ioo (-r) r) ∧ (∀ x ∉ Ioo (-r) r, g x = x) := by
  intro g
  refine ⟨?_, fun x hxI ↦ ?_, fun x hxI ↦ ?_⟩
  · change (if (0 : ℚ) ≤ -r then 0
      else if (0 : ℚ) ≤ 0 then -r + ((q - -r) / (0 - -r)) * (0 - -r) else _) = q
    have h1 : ¬(0 : ℚ) ≤ -r := by linarith
    have hr0' : (0 : ℚ) - -r ≠ 0 := by linarith
    simp only [h1, le_rfl, ↓reduceIte]
    field_simp [hr0']; ring
  · change (if x ≤ -r then x
      else if x ≤ 0 then -r + ((q - -r) / (0 - -r)) * (x - -r)
      else if x ≤ r then q + ((r - q) / (r - 0)) * (x - 0) else x) ∈ Ioo (-r) r
    have h1 : ¬x ≤ -r := not_le.2 hxI.1
    have h2 : x ≤ r := hxI.2.le
    by_cases hx0 : x ≤ 0
    · simp only [h1, hx0, ↓reduceIte, mem_Ioo]
      have hpos : 0 < (q - -r) / (0 - -r) := div_pos (by linarith) (by linarith)
      constructor
      · have := mul_pos hpos (sub_pos.2 hxI.1); linarith
      · have : ((q - -r) / (0 - -r)) * (x - -r) ≤ ((q - -r) / (0 - -r)) * (0 - -r) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
        have hr0' : (0 : ℚ) - -r ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hr0'] at this
        linarith
    · simp only [h1, hx0, h2, ↓reduceIte, mem_Ioo]
      have hpos : 0 < (r - q) / (r - 0) := div_pos (by linarith) (by linarith)
      constructor
      · have := mul_pos hpos (sub_pos.2 (not_le.1 hx0)); linarith
      · have : ((r - q) / (r - 0)) * (x - 0) < ((r - q) / (r - 0)) * (r - 0) :=
          mul_lt_mul_of_pos_left (by linarith [hxI.2]) hpos
        have hr0' : r - 0 ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hr0'] at this
        linarith
  · rw [mem_Ioo, not_and_or] at hxI
    change (if x ≤ -r then x
      else if x ≤ 0 then -r + ((q - -r) / (0 - -r)) * (x - -r)
      else if x ≤ r then q + ((r - q) / (r - 0)) * (x - 0) else x) = x
    rcases hxI with hle | hge
    · simp [not_lt.1 hle]
    · have h1 : ¬x ≤ -r := fun h ↦ hge (by linarith)
      have h2 : ¬x ≤ 0 := fun h ↦ hge (by linarith)
      by_cases hxr : x = r
      · subst hxr
        have hr0' : x - 0 ≠ 0 := by linarith
        simp only [h1, h2, le_rfl, ↓reduceIte]
        field_simp [hr0']; ring
      · have h3 : ¬x ≤ r := not_le.2 (lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxr))
        simp [h1, h2, h3]

/-- Helper: given a compact subset `K ⊆ ℚ` and `r > 0`, construct two autohomeomorphisms `g, f`
of `ℚ` such that `g` is supported in `(-r, r)`, `f` fixes `K`, and `2 ≤ f (g 0)`. -/
private lemma exists_rat_bump_and_swap {K : Set ℚ} (hKcmp : IsCompact K) {r : ℚ} (hr0 : 0 < r) :
    ∃ (g f : ℚ ≃ₜ ℚ),
      (∀ x ∈ Ioo (-r) r, g x ∈ Ioo (-r) r) ∧
      (∀ x ∉ Ioo (-r) r, g x = x) ∧
      (∀ x ∈ K, f x = x) ∧
      (2 : ℚ) ≤ f (g 0) := by
  have hex_q : ∃ q : ℚ, q ∈ Ioo (0 : ℚ) r ∧ q ∉ K := by
    by_contra hall
    push Not at hall
    have hsub_int : Ioo (0 : ℚ) r ⊆ interior K :=
      interior_maximal (fun q hq ↦ hall q hq) isOpen_Ioo
    rw [Rat.interior_compact_eq_empty hKcmp] at hsub_int
    exact hsub_int (show r / 2 ∈ Ioo (0 : ℚ) r by constructor <;> linarith)
  obtain ⟨q, ⟨hq0, hqr⟩, hqK⟩ := hex_q
  obtain ⟨M₀, hM₀⟩ := hKcmp.isBounded.subset_closedBall (0 : ℚ)
  obtain ⟨M, hMgt⟩ := exists_nat_gt (max (max M₀ 2) ((r : ℝ) + 1))
  have hKM : ∀ x ∈ K, |(x : ℝ)| ≤ (M : ℝ) := fun x hx ↦ by
    have hm := hM₀ hx
    rw [Metric.mem_closedBall, Rat.dist_eq, Rat.cast_zero, sub_zero] at hm
    exact hm.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMgt.le)
  obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.1 hKcmp.isClosed.isOpen_compl q hqK
  obtain ⟨m, hmgt⟩ := exists_nat_gt (Real.sqrt 2 / min δ₀ (1 / 2))
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < Real.sqrt 2 / min δ₀ (1 / 2) :=
      div_pos (Real.sqrt_pos.2 (by norm_num)) (lt_min hδ₀pos (by norm_num))
    linarith
  let δ : ℝ := Real.sqrt 2 / (m : ℝ)
  have hδpos : 0 < δ := div_pos (Real.sqrt_pos.2 (by norm_num)) hmpos
  have hδlt : δ < min δ₀ (1 / 2) := by
    have hminpos : 0 < min δ₀ (1 / 2) := lt_min hδ₀pos (by norm_num)
    rw [div_lt_iff₀ hmpos]
    linarith [(div_lt_iff₀ hminpos).1 hmgt]
  have hirr : Irrational δ := by
    rintro ⟨a, ha⟩
    apply irrational_sqrt_two
    refine ⟨a * (m : ℚ), ?_⟩
    push_cast
    have h1 : (a : ℝ) * (m : ℝ) = δ * (m : ℝ) := by rw [ha]
    rw [h1]
    exact div_mul_cancel₀ _ hmpos.ne'
  let c : ℚ := (M : ℚ) + 2
  have hdisj : 2 * δ < |(c : ℝ) - (q : ℝ)| := by
    have hqM : (q : ℝ) < (M : ℝ) := by
      have h1 : (q : ℝ) < (r : ℝ) := Rat.cast_lt.2 hqr
      have h2 : (r : ℝ) + 1 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hMgt
      linarith
    have hc_gt : (c : ℝ) - (q : ℝ) > 2 := by
      have : (c : ℝ) = (M : ℝ) + 2 := by dsimp [c]; push_cast; rfl
      linarith
    have habs : |(c : ℝ) - (q : ℝ)| = (c : ℝ) - (q : ℝ) := abs_of_pos (by linarith)
    have hδhalf : δ < 1 / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
    linarith
  have hneg : -r < 0 := by linarith
  have hnegq : -r < q := by linarith
  obtain ⟨hg0, hg_maps, hg_fix⟩ := ratBump_maps_Ioo hq0 hqr hr0 hneg hnegq
  refine ⟨ratBumpHomeo (c := -r) (d := r) (a := 0) (b := q) hneg hr0 hnegq hqr,
    ratSwapClopenBalls q c δ hirr hdisj, hg_maps, hg_fix, fun x hxK' ↦ ?_, ?_⟩
  · have hnot1 : ¬|(x : ℝ) - (q : ℝ)| < δ := fun hlt ↦ by
      have hlt0 : |(x : ℝ) - (q : ℝ)| < δ₀ := lt_of_lt_of_le (lt_trans hlt hδlt) (min_le_left _ _)
      have : x ∉ K := hδ₀sub (by simpa [Metric.mem_ball, Rat.dist_eq] using hlt0)
      exact this hxK'
    have hnot2 : ¬|(x : ℝ) - (c : ℝ)| < δ := fun hlt ↦ by
      have hleM : |(x : ℝ)| ≤ (M : ℝ) := hKM x hxK'
      have hδhalf : δ < 1 / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
      have hcx : (c : ℝ) - (x : ℝ) ≥ 2 := by
        have h1 : (x : ℝ) ≤ (M : ℝ) := (le_abs_self _).trans hleM
        have h2 : (c : ℝ) = (M : ℝ) + 2 := by dsimp [c]; push_cast; rfl
        linarith
      have habs : |(x : ℝ) - (c : ℝ)| ≥ 2 := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      linarith
    exact ratSwapClopenBalls_apply_outside q c δ hirr hdisj x hnot1 hnot2
  · rw [hg0, ratSwapClopenBalls_apply_center q c δ hδpos hirr hdisj]
    change (2 : ℚ) ≤ (M : ℚ) + 2
    linarith [Nat.cast_nonneg (α := ℚ) M]

/-- Composition is discontinuous in `Homeo_{co}(ℚ)` (Arens's counterexample via
`Rat.interior_compact_eq_empty`). -/
theorem rat_not_compactOpenHomeoGroup : ¬CompactOpenHomeoGroup ℚ := by
  intro hco
  let : TopologicalSpace (ℚ ≃ₜ ℚ) := compactOpenHomeoTopology ℚ
  let U₀ : Set ℚ := Ioo (-1 : ℚ) 1
  let W : Set (ℚ ≃ₜ ℚ) := Homeomorph.asContinuousMap ⁻¹' {f : C(ℚ, ℚ) | MapsTo f {(0 : ℚ)} U₀}
  have hWo : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_Ioo).preimage
      continuous_induced_dom
  have hreflW : (Homeomorph.refl ℚ, Homeomorph.refl ℚ) ∈
      (fun p : (ℚ ≃ₜ ℚ) × (ℚ ≃ₜ ℚ) ↦ p.1.trans p.2) ⁻¹' W := by simp [W, MapsTo, U₀]
  have hcomp_open : IsOpen ((fun p : (ℚ ≃ₜ ℚ) × (ℚ ≃ₜ ℚ) ↦ p.1.trans p.2) ⁻¹' W) :=
    hWo.preimage hco.continuous_comp
  rw [isOpen_prod_iff] at hcomp_open
  obtain ⟨A, B, hAo, hBo, hreflA, hreflB, hAB⟩ := hcomp_open _ _ hreflW
  let A' := A ∩ B
  have hA'o : IsOpen A' := hAo.inter hBo
  have hreflA' : Homeomorph.refl ℚ ∈ A' := ⟨hreflA, hreflB⟩
  rw [isOpen_induced_iff] at hA'o
  obtain ⟨V, hVo, hVA'⟩ := hA'o
  have hreflV : (Homeomorph.refl ℚ).asContinuousMap ∈ V := by rw [← hVA'] at hreflA'; exact hreflA'
  rw [ContinuousMap.compactOpen_eq] at hVo
  have hbasis := isTopologicalBasis_of_subbasis (s := Set.image2
    (fun (K : Set ℚ) (U : Set ℚ) ↦ {f : C(ℚ, ℚ) | MapsTo f K U})
    {K | IsCompact K} {U | IsOpen U}) rfl
  obtain ⟨_, ⟨S, ⟨hSfin, hSsub⟩, rfl⟩, hreflS, hSV⟩ := hbasis.isOpen_iff.1 hVo _ hreflV
  have hKU : ∀ s : S, ∃ K U : Set ℚ,
      IsCompact K ∧ IsOpen U ∧ s.val = {f : C(ℚ, ℚ) | MapsTo f K U} :=
    fun s ↦ by obtain ⟨K, hK, U, hU, hse⟩ := hSsub s.property; exact ⟨K, U, hK, hU, hse.symm⟩
  choose Kf Uf hKf hUf hs_eq using hKU
  have : Finite S := hSfin.to_subtype
  let K : Set ℚ := ⋃ s : S, Kf s
  have hKcmp : IsCompact K := isCompact_iUnion hKf
  classical
  let G : Set ℚ := ⋂ s : S, if (0 : ℚ) ∈ Kf s then Uf s else (Kf s)ᶜ
  have hGo : IsOpen G := isOpen_iInter_of_finite fun s ↦ by
    by_cases h0 : (0 : ℚ) ∈ Kf s
    · simp only [h0, ↓reduceIte]; exact hUf s
    · simp only [h0, ↓reduceIte]; exact (hKf s).isClosed.isOpen_compl
  have h0G : (0 : ℚ) ∈ G := by
    refine mem_iInter.2 fun s ↦ ?_
    by_cases h0 : (0 : ℚ) ∈ Kf s
    · simp only [h0, ↓reduceIte]
      have hid := hreflS s.val s.property
      change (Homeomorph.refl _).asContinuousMap ∈ s.val at hid
      rw [hs_eq s] at hid
      exact hid h0
    · simp only [h0, ↓reduceIte]; exact h0
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hGo 0 h0G
  obtain ⟨r, hr0_r, hrε⟩ := exists_rat_btwn hε
  have hr0 : (0 : ℚ) < r := Rat.cast_pos.1 hr0_r
  obtain ⟨g, f, hg_maps, hg_fix, hfx_eq, hfg0⟩ := exists_rat_bump_and_swap hKcmp hr0
  have hIooG : ∀ z ∈ Ioo (-r) r, z ∈ G := fun z hz ↦ hεG (by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_lt]
    have h1 : ((-r : ℚ) : ℝ) < (z : ℝ) := Rat.cast_lt.2 hz.1
    have h2 : (z : ℝ) < (r : ℝ) := Rat.cast_lt.2 hz.2
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩)
  have hgS : g.asContinuousMap ∈ ⋂₀ S := by
    intro s hs
    let si : S := ⟨s, hs⟩
    change g.asContinuousMap ∈ si.val
    rw [hs_eq si]
    intro x hxK
    by_cases hxI : x ∈ Ioo (-r) r
    · have h0in : (0 : ℚ) ∈ Kf si := by
        by_contra h0not
        have hmem := mem_iInter.1 (hIooG x hxI) si
        simp only [h0not, ↓reduceIte] at hmem
        exact hmem hxK
      have hmem := mem_iInter.1 (hIooG (g x) (hg_maps x hxI)) si
      simp only [h0in, ↓reduceIte] at hmem
      exact hmem
    · change g x ∈ Uf si
      rw [hg_fix x hxI]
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
    change f x ∈ Uf si
    rw [hfx_eq x (mem_iUnion.2 ⟨si, hxK⟩)]
    have hid := hreflS s hs
    change (Homeomorph.refl _).asContinuousMap ∈ si.val at hid
    rw [hs_eq si] at hid
    exact hid hxK
  have hgA' : g ∈ A' := by rw [← hVA']; exact hSV hgS
  have hfA' : f ∈ A' := by rw [← hVA']; exact hSV hfS
  have hgfW : g.trans f ∈ W := hAB (mk_mem_prod hgA'.1 hfA'.2)
  have hfg0_mem : f (g 0) ∈ U₀ := hgfW (mem_singleton _)
  linarith [hfg0_mem.2]

/-! ### 4. Two-sphere (`S²`), Real projective plane (`ℝP²`), and Dyadic solenoid -/

/-- `S²` is strongly 2-homogeneous (via `OnePoint (ℝ × ℝ) ≃ₜ S²` and rotations/translations). -/
theorem sphere_stronglyTwoHomogeneous :
    StronglyTwoHomogeneousSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := TopologyByExample.Sphere.nonempty_onePoint_plane_homeomorph
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  let z₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := e OnePoint.infty
  obtain ⟨r₁, hr₁⟩ := TopologyByExample.PolishSpaces.sphere_homogeneous.out x₁ z₀
  obtain ⟨r₂, hr₂⟩ := TopologyByExample.PolishSpaces.sphere_homogeneous.out z₀ y₁
  have hne₁ : e.symm (r₁ x₂) ≠ OnePoint.infty := fun heq ↦ by
    have : r₁ x₂ = z₀ := by rw [← e.apply_symm_apply (r₁ x₂), heq]
    exact hx (r₁.injective (hr₁.trans this.symm))
  have hne₂ : e.symm (r₂.symm y₂) ≠ OnePoint.infty := fun heq ↦ by
    have : r₂.symm y₂ = z₀ := by rw [← e.apply_symm_apply (r₂.symm y₂), heq]
    have hy2 : y₂ = y₁ := by rw [← r₂.apply_symm_apply y₂, this, hr₂]
    exact hy hy2.symm
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hne₁
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne₂
  let t : OnePoint (ℝ × ℝ) ≃ₜ OnePoint (ℝ × ℝ) := onePointHomeoLift (Homeomorph.addRight (v - u))
  refine ⟨((r₁.trans e.symm).trans t).trans (e.trans r₂), ?_, ?_⟩
  · change r₂ (e (t (e.symm (r₁ x₁)))) = y₁
    rw [hr₁, e.symm_apply_apply]
    exact hr₂
  · change r₂ (e (t (e.symm (r₁ x₂)))) = y₂
    rw [← hu]
    have htu : t (OnePoint.some u) = OnePoint.some v := by
      change OnePoint.some (u + (v - u)) = OnePoint.some v
      congr 1; exact add_sub_cancel u v
    rw [htu, hv, e.apply_symm_apply, r₂.apply_symm_apply]

/-- `S²` does not have a torsion homeomorphism group. -/
theorem sphere_not_torsion :
    ¬TorsionHomeomorphismGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := TopologyByExample.Sphere.nonempty_onePoint_plane_homeomorph
  intro htor
  let step : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight ((1 : ℝ), (0 : ℝ))
  let h := (e.symm.trans (onePointHomeoLift step)).trans e
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, (h : _ → _)^[m] (e (OnePoint.some ((0 : ℝ), (0 : ℝ)))) =
      e (OnePoint.some ((m : ℝ), (0 : ℝ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change e (onePointHomeoLift step (e.symm (e (OnePoint.some ((m : ℝ), (0 : ℝ)))))) =
        e (OnePoint.some (((m + 1 : ℕ) : ℝ), (0 : ℝ)))
      rw [e.symm_apply_apply]
      change e (OnePoint.some (((m : ℝ) + 1), ((0 : ℝ) + 0))) =
        e (OnePoint.some (((m + 1 : ℕ) : ℝ), (0 : ℝ)))
      simp [Nat.cast_add]
  have h0 := (hpow n).symm.trans (congrFun hiter (e (OnePoint.some ((0 : ℝ), (0 : ℝ)))))
  have h1 : (n : ℝ) = 0 := congrArg Prod.fst (OnePoint.coe_injective (e.injective h0))
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  linarith

/-- `S²` fails the homeomorphism fixed-point property (antipodal map `x ↦ -x`). -/
theorem sphere_not_hfpp :
    ¬HomeomorphismFixedPointProperty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  let antip : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨-x.val, by simp⟩
          invFun := fun x ↦ ⟨-x.val, by simp⟩
          left_inv := fun x ↦ Subtype.ext (neg_neg x.val)
          right_inv := fun x ↦ Subtype.ext (neg_neg x.val) }
      continuous_toFun := (continuous_subtype_val.neg).subtype_mk fun x ↦ by simp
      continuous_invFun := (continuous_subtype_val.neg).subtype_mk fun x ↦ by simp }
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out antip
  have hx0 : x.val = 0 := by
    have h1 : -x.val = x.val := congrArg Subtype.val hx
    have h2 : (2 : ℝ) • x.val = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.2 h1
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

/-- Descend a continuous linear equivalence `L : E ≃L[ℝ] E` to an autohomeomorphism of `ℙ ℝ E`. -/
def projHomeoOfCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) : ℙ ℝ E ≃ₜ ℙ ℝ E where
  toEquiv :=
    { toFun := Projectivization.map L.toLinearMap L.injective
      invFun := Projectivization.map L.symm.toLinearMap L.symm.injective
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with
        | h v hv => simp [Projectivization.map_mk]
      right_inv := fun p ↦ by
        induction p using Projectivization.ind with
        | h v hv => simp [Projectivization.map_mk] }
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((L.continuous.comp continuous_subtype_val).subtype_mk fun v ↦
        (map_ne_zero_iff L.toLinearMap L.injective).2 v.property))
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((L.symm.continuous.comp continuous_subtype_val).subtype_mk fun v ↦
        (map_ne_zero_iff L.symm.toLinearMap L.symm.injective).2 v.property))

/-- `RealProjectivePlane` does not have a torsion homeomorphism group (`diag(2, 1, 1)`). -/
theorem realProjectivePlane_not_torsion : ¬TorsionHomeomorphismGroup RealProjectivePlane := by
  intro htor
  let E := EuclideanSpace ℝ (Fin 3)
  let scale : E ≃L[ℝ] E :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 2 * v 0 else v i
        invFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 0 / 2 else v i
        map_add' := fun u v ↦ by
          ext i; by_cases hi : i = 0
          · subst hi; change 2 * (u 0 + v 0) = 2 * u 0 + 2 * v 0; ring
          · change (if i = 0 then 2 * (u 0 + v 0) else u i + v i) =
              (if i = 0 then 2 * u 0 else u i) + (if i = 0 then 2 * v 0 else v i)
            simp [hi]
        map_smul' := fun c v ↦ by
          ext i; by_cases hi : i = 0
          · subst hi; change 2 * (c * v 0) = c * (2 * v 0); ring
          · change (if i = 0 then 2 * (c * v 0) else c * v i) =
              c * (if i = 0 then 2 * v 0 else v i)
            simp [hi]
        left_inv := fun v ↦ by ext i; by_cases hi : i = 0 <;> simp [hi]
        right_inv := fun v ↦ by
          ext i; by_cases hi : i = 0
          · subst hi; simp; ring
          · simp [hi] }
  let h : RealProjectivePlane ≃ₜ RealProjectivePlane := projHomeoOfCLE scale
  let vec (a : ℝ) : E := WithLp.toLp 2 fun i ↦ if i = 0 then a else if i = 1 then 1 else 0
  have hvec_ne : ∀ a : ℝ, vec a ≠ 0 := fun a h0 ↦ by
    have := congrArg (fun v : E ↦ v 1) h0
    simp [vec] at this
  let p₀ : RealProjectivePlane := Projectivization.mk ℝ (vec 1) (hvec_ne 1)
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, (h : RealProjectivePlane → RealProjectivePlane)^[m] p₀ =
      Projectivization.mk ℝ (vec (2 ^ m)) (hvec_ne (2 ^ m)) := by
    intro m
    induction m with
    | zero => simp [p₀]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change Projectivization.map scale.toLinearMap scale.injective
        (Projectivization.mk ℝ (vec (2 ^ m)) (hvec_ne (2 ^ m))) = _
      rw [Projectivization.map_mk]
      congr 1
      ext i
      fin_cases i
      · simp [scale, vec, pow_succ]; ring
      · simp [scale, vec]
      · simp [scale, vec]
  have h0 : Projectivization.mk ℝ (vec (2 ^ n)) (hvec_ne (2 ^ n)) =
      Projectivization.mk ℝ (vec 1) (hvec_ne 1) :=
    (hpow n).symm.trans (congrFun hiter p₀)
  rw [Projectivization.mk_eq_mk_iff] at h0
  obtain ⟨c, hc⟩ := h0
  have hc1 : (c : ℝ) = 1 := by
    have h1 := congrArg (fun v : E ↦ v 1) hc
    change (c : ℝ) * (vec 1 1) = vec (2 ^ n) 1 at h1
    simpa [vec] using h1
  have hc0 : (c : ℝ) * 1 = (2 : ℝ) ^ n := by
    have h1 := congrArg (fun v : E ↦ v 0) hc
    change (c : ℝ) * (vec 1 0) = vec (2 ^ n) 0 at h1
    simpa [vec] using h1
  rw [hc1, mul_one] at hc0
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

/-- `DyadicSolenoid.Space` does not have a torsion homeomorphism group (translation by
`(exp(π / 2^n))_{n ∈ ℕ}`). -/
theorem dyadicSolenoid_not_torsion :
    ¬TorsionHomeomorphismGroup TopologyByExample.DyadicSolenoid.Space := by
  intro htor
  let g : TopologyByExample.DyadicSolenoid.Space :=
    ⟨fun n ↦ Circle.exp (Real.pi / (2 : ℝ) ^ n), fun n ↦ by
      change Circle.exp (Real.pi / (2 : ℝ) ^ (n + 1)) ^ 2 = Circle.exp (Real.pi / (2 : ℝ) ^ n)
      rw [← Circle.exp_natCast_mul]
      congr 1
      push_cast
      rw [pow_succ]
      have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hne]⟩
  let step : TopologyByExample.DyadicSolenoid.Space ≃ₜ TopologyByExample.DyadicSolenoid.Space :=
    Homeomorph.mulLeft g
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out step
  have hpow : ∀ m : ℕ, (step : _ → _)^[m] (1 : TopologyByExample.DyadicSolenoid.Space) = g ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have hgn : g ^ n = 1 := (hpow n).symm.trans (congrFun hiter 1)
  have hcoord : (g.val n) ^ n = 1 := by
    have h1 := congrArg (fun x : TopologyByExample.DyadicSolenoid.Space ↦ x.val n) hgn
    simpa using h1
  change Circle.exp (Real.pi / (2 : ℝ) ^ n) ^ n = 1 at hcoord
  rw [← Circle.exp_natCast_mul] at hcoord
  have hcexp : Complex.exp (((n : ℝ) * (Real.pi / (2 : ℝ) ^ n) : ℝ) * Complex.I) = 1 := by
    have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) hcoord
    rw [Circle.coe_exp] at h1
    exact h1
  rw [Complex.exp_eq_one_iff] at hcexp
  obtain ⟨k, hk⟩ := hcexp
  have hreal : (n : ℝ) * (Real.pi / (2 : ℝ) ^ n) = (k : ℝ) * (2 * Real.pi) := by
    have h1 : (((n : ℝ) * (Real.pi / (2 : ℝ) ^ n) : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      convert hk using 1; push_cast; ring
    have h2 : (((n : ℝ) * (Real.pi / (2 : ℝ) ^ n) : ℝ) : ℂ) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have hpos : (0 : ℝ) < (n : ℝ) * (Real.pi / (2 : ℝ) ^ n) :=
    mul_pos (Nat.cast_pos.2 hn) (div_pos Real.pi_pos (pow_pos (by norm_num) n))
  have hlt : (n : ℝ) * (Real.pi / (2 : ℝ) ^ n) < 2 * Real.pi := by
    have hlt1 : (n : ℝ) / (2 : ℝ) ^ n < 1 := (div_lt_one (pow_pos (by norm_num) n)).2 h2n
    have hmul : (n : ℝ) * (Real.pi / (2 : ℝ) ^ n) = ((n : ℝ) / (2 : ℝ) ^ n) * Real.pi := by ring
    rw [hmul]
    nlinarith [Real.pi_pos]
  rw [hreal] at hpos hlt
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hkpos : 0 < k := Int.cast_pos.1 hk0
  have hklt1 : k < 1 := Int.cast_lt.1 (by simpa using hk1)
  omega

/-! ### 5. Remaining properties of `[0, 1)` (`half-open-interval`) -/

/-- `t ↦ t^c` as an autohomeomorphism of `[0, 1)` for `c > 0`. -/
def halfOpenIntervalPow (c : ℝ) (hc : 0 < c) : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1 where
  toEquiv :=
    { toFun := fun t ↦ ⟨t.val ^ c, Real.rpow_nonneg t.property.1 c,
        Real.rpow_lt_one t.property.1 t.property.2 hc⟩
      invFun := fun t ↦ ⟨t.val ^ c⁻¹, Real.rpow_nonneg t.property.1 c⁻¹,
        Real.rpow_lt_one t.property.1 t.property.2 (inv_pos.2 hc)⟩
      left_inv := fun t ↦ Subtype.ext (Real.rpow_rpow_inv t.property.1 hc.ne')
      right_inv := fun t ↦ Subtype.ext (Real.rpow_inv_rpow t.property.1 hc.ne') }
  continuous_toFun :=
    (continuous_subtype_val.rpow_const fun _ ↦ Or.inr hc.le).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (inv_pos.2 hc).le).subtype_mk _

theorem halfOpenInterval_not_countableHomeo :
    ¬CountableHomeomorphismGroup (Set.Ico (0 : ℝ) 1) := by
  intro hcnt
  have := hcnt.out
  let φ : Set.Ioi (0 : ℝ) → (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) :=
    fun c ↦ halfOpenIntervalPow c.val c.property
  have hφ : Injective φ := fun a b hab ↦ Subtype.ext (by
    have hpt := congrArg (fun k : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1 ↦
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

theorem halfOpenInterval_not_torsion : ¬TorsionHomeomorphismGroup (Set.Ico (0 : ℝ) 1) := by
  intro htor
  let h := halfOpenIntervalPow 2 (by norm_num)
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, ((h : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)^[m]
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

theorem halfOpenInterval_not_abelian : ¬AbelianHomeomorphismGroup (Set.Ico (0 : ℝ) 1) := by
  intro hab
  let f := halfOpenIntervalPow 2 (by norm_num)
  let gfun : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then (3 / 2) * t else 3 / 4 + (1 / 2) * (t - 1 / 2)
  let hfun : ℝ → ℝ := fun t ↦ if t ≤ 3 / 4 then (2 / 3) * t else 1 / 2 + 2 * (t - 3 / 4)
  have hg_mem : ∀ t : Set.Ico (0 : ℝ) 1, gfun t.val ∈ Ico (0 : ℝ) 1 := fun t ↦ by
    by_cases ht : t.val ≤ 1 / 2 <;> simp only [gfun, ht, ↓reduceIte]
    · exact ⟨by linarith [t.property.1], by linarith⟩
    · exact ⟨by linarith, by linarith [t.property.2]⟩
  have hh_mem : ∀ t : Set.Ico (0 : ℝ) 1, hfun t.val ∈ Ico (0 : ℝ) 1 := fun t ↦ by
    by_cases ht : t.val ≤ 3 / 4 <;> simp only [hfun, ht, ↓reduceIte]
    · exact ⟨by linarith [t.property.1], by linarith⟩
    · exact ⟨by linarith, by linarith [t.property.2]⟩
  have hcg : Continuous gfun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht; rw [ht]; ring
  have hch : Continuous hfun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht; rw [ht]; ring
  let g : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1 :=
    { toEquiv :=
        { toFun := fun t ↦ ⟨gfun t.val, hg_mem t⟩
          invFun := fun t ↦ ⟨hfun t.val, hh_mem t⟩
          left_inv := fun t ↦ Subtype.ext (by
            by_cases ht : t.val ≤ 1 / 2
            · have h1 : (3 / 2 : ℝ) * t.val ≤ 3 / 4 := by linarith
              simp only [gfun, hfun, ht, h1, ↓reduceIte]; ring
            · have h1 : ¬(3 / 4 + (1 / 2) * (t.val - 1 / 2) ≤ 3 / 4) := by linarith
              simp only [gfun, hfun, ht, h1, ↓reduceIte]; ring)
          right_inv := fun t ↦ Subtype.ext (by
            by_cases ht : t.val ≤ 3 / 4
            · have h1 : (2 / 3 : ℝ) * t.val ≤ 1 / 2 := by linarith
              simp only [gfun, hfun, ht, h1, ↓reduceIte]; ring
            · have h1 : ¬(1 / 2 + 2 * (t.val - 3 / 4) ≤ 1 / 2) := by linarith
              simp only [gfun, hfun, ht, h1, ↓reduceIte]; ring) }
      continuous_toFun := (hcg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hch.comp continuous_subtype_val).subtype_mk _ }
  have hcomm := congrArg (fun k : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1 ↦
    (k ⟨1 / 2, by norm_num, by norm_num⟩).val) (AbelianHomeomorphismGroup.out f g)
  have h1 : ((f.trans g) ⟨1 / 2, by norm_num, by norm_num⟩).val = 3 / 8 := by
    change gfun ((1 / 2 : ℝ) ^ (2 : ℝ)) = 3 / 8
    have : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
    rw [this]; norm_num [gfun]
  have h2 : ((g.trans f) ⟨1 / 2, by norm_num, by norm_num⟩).val = 9 / 16 := by
    change (gfun (1 / 2)) ^ (2 : ℝ) = 9 / 16
    have : gfun (1 / 2) = 3 / 4 := by norm_num [gfun]
    rw [this]; norm_num
  rw [h1, h2] at hcomm
  norm_num at hcomm

/-- Every autohomeomorphism of `[0, 1)` is strictly increasing. -/
private lemma halfOpenInterval_strictMono (f : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1)
    {a b : Set.Ico (0 : ℝ) 1} (hab : a.val < b.val) : (f a).val < (f b).val := by
  have hne : (f a).val ≠ (f b).val := fun heq ↦
    hab.ne (congrArg Subtype.val (f.injective (Subtype.ext heq)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have h0 : f ⟨0, le_rfl, zero_lt_one⟩ = ⟨0, le_rfl, zero_lt_one⟩ :=
      halfOpenInterval_fixes_zero f
    have hfb0 : (0 : ℝ) < (f b).val := lt_of_le_of_ne (f b).property.1 fun heq ↦ by
      have : f b = f ⟨0, le_rfl, zero_lt_one⟩ := (Subtype.ext heq.symm).trans h0.symm
      have hb0 : b.val = 0 := congrArg Subtype.val (f.injective this)
      linarith [a.property.1]
    let g : ℝ → ℝ := fun t ↦ (f ⟨max 0 (min t a.val), le_max_left _ _,
      lt_of_le_of_lt (max_le a.property.1 (min_le_right _ _)) a.property.2⟩).val
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (f.continuous.comp
        ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _))
    have hg0 : g 0 = 0 := by
      have harg : (⟨max 0 (min 0 a.val), le_max_left _ _,
          lt_of_le_of_lt (max_le a.property.1 (min_le_right _ _)) a.property.2⟩ :
            Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
        Subtype.ext (show max 0 (min 0 a.val) = 0 by rw [min_eq_left a.property.1, max_self])
      change (f _).val = 0
      rw [harg, h0]
    have hga : g a.val = (f a).val := by
      have harg : (⟨max 0 (min a.val a.val), le_max_left _ _,
          lt_of_le_of_lt (max_le a.property.1 (min_le_right _ _)) a.property.2⟩ :
            Set.Ico (0 : ℝ) 1) = a :=
        Subtype.ext (show max 0 (min a.val a.val) = a.val by
          rw [min_self, max_eq_right a.property.1])
      change (f _).val = (f a).val
      rw [harg]
    obtain ⟨t, ht, hgt_eq⟩ := intermediate_value_Icc a.property.1 hg_cont.continuousOn
      (show (f b).val ∈ Icc (g 0) (g a.val) by rw [hg0, hga]; exact ⟨hfb0.le, hgt.le⟩)
    have harg : (⟨max 0 (min t a.val), le_max_left _ _,
        lt_of_le_of_lt (max_le a.property.1 (min_le_right _ _)) a.property.2⟩ : Set.Ico (0 : ℝ) 1) =
        b := f.injective (Subtype.ext hgt_eq)
    have ht_eq : t = b.val := by
      have := congrArg Subtype.val harg
      dsimp at this
      rwa [min_eq_left ht.2, max_eq_right ht.1] at this
    linarith [ht.2]

/-- `[0, 1)` has a compact-open topological homeomorphism group (locally compact + monotonicity). -/
theorem halfOpenInterval_compactOpenHomeoGroup : CompactOpenHomeoGroup (Set.Ico (0 : ℝ) 1) := by
  let : TopologicalSpace (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) :=
    compactOpenHomeoTopology (Set.Ico (0 : ℝ) 1)
  have : LocallyCompactSpace (Set.Ico (0 : ℝ) 1) :=
    IsLocallyClosed.locallyCompactSpace
      (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed)
  refine ⟨?_, ?_⟩
  · rw [continuous_induced_rng]
    have h1 : Continuous (fun p : (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) ×
          (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) ↦
        (p.1.asContinuousMap, p.2.asContinuousMap)) := by
      have hcoe : Continuous (Homeomorph.asContinuousMap :
          (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) → C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1)) :=
        continuous_induced_dom
      exact (hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd)
    have h2 : Continuous (fun q : C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1) ×
          C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1) ↦ q.2.comp q.1) :=
      ContinuousMap.continuous_comp'
    convert h2.comp h1 using 1
    funext ⟨f, g⟩; ext x; rfl
  · rw [continuous_induced_rng]
    change Continuous (fun h : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1 ↦ h.symm.asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    have hloc : ∀ y ∈ K, ∃ (p q : Set.Ico (0 : ℝ) 1) (a b : ℝ),
        p.val < q.val ∧ (∀ z : Set.Ico (0 : ℝ) 1, p.val ≤ z.val → z.val ≤ q.val → z ∈ U) ∧
        a < y.val ∧ y.val < b ∧
        ((p.val = 0 ∧ a < 0 ∧ b < (f₀ q).val) ∨ ((f₀ p).val < a ∧ b < (f₀ q).val)) := fun y hyK ↦ by
      set x := f₀.symm y
      have hxU : x ∈ U := hf₀ hyK
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
      have hfx : f₀ x = y := f₀.apply_symm_apply y
      by_cases hx0 : x.val = 0
      · have hqval : 0 < min (ε / 2) ((1 - x.val) / 2) :=
          lt_min (by linarith) (by linarith [x.property.2])
        let q : Set.Ico (0 : ℝ) 1 := ⟨min (ε / 2) ((1 - x.val) / 2), hqval.le,
          lt_of_le_of_lt (min_le_right _ _) (by linarith [x.property.1, x.property.2])⟩
        let p : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
        have hpx : p = x := Subtype.ext hx0.symm
        have hy0 : y.val = 0 := by
          have : y = f₀ p := hpx ▸ hfx.symm
          rw [this, halfOpenInterval_fixes_zero f₀]
        have hfq0 : 0 < (f₀ q).val := by
          have := halfOpenInterval_strictMono f₀ (a := p) (b := q) hqval
          rwa [halfOpenInterval_fixes_zero f₀] at this
        refine ⟨p, q, -1, (f₀ q).val / 2, hqval, fun z hzp hzq ↦ ?_, by linarith, by linarith,
          Or.inl ⟨rfl, by norm_num, by linarith⟩⟩
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx0, sub_zero,
          abs_of_nonneg z.property.1]
        exact lt_of_le_of_lt (hzq.trans (min_le_left _ _)) (by linarith)
      · have hxpos : 0 < x.val := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
        let δ := min (ε / 2) (min (x.val / 2) ((1 - x.val) / 2))
        have hδpos : 0 < δ :=
          lt_min (by linarith) (lt_min (by linarith) (by linarith [x.property.2]))
        let p : Set.Ico (0 : ℝ) 1 := ⟨x.val - δ,
          by have : δ ≤ x.val / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith,
          by linarith [x.property.2]⟩
        let q : Set.Ico (0 : ℝ) 1 := ⟨x.val + δ, by linarith,
          by have : δ ≤ (1 - x.val) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith⟩
        have h1 : (f₀ p).val < y.val := by
          rw [← hfx]; exact halfOpenInterval_strictMono f₀ (by dsimp [p]; linarith)
        have h2 : y.val < (f₀ q).val := by
          rw [← hfx]; exact halfOpenInterval_strictMono f₀ (by dsimp [q]; linarith)
        refine ⟨p, q, ((f₀ p).val + y.val) / 2, (y.val + (f₀ q).val) / 2, by dsimp [p, q]; linarith,
          fun z hzp hzq ↦ ?_, by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hδε : δ ≤ ε / 2 := min_le_left _ _
        exact ⟨by dsimp [p] at hzp; linarith, by dsimp [q] at hzq; linarith⟩
    choose pf qf af bf hlt hsub hya hyb hside using hloc
    have hcov : K ⊆ ⋃ y : K,
        {z : Set.Ico (0 : ℝ) 1 | af y.val y.property < z.val ∧ z.val < bf y.val y.property} :=
      fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hya y hy, hyb y hy⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover
      (fun y : K ↦
        {z : Set.Ico (0 : ℝ) 1 | af y.val y.property < z.val ∧ z.val < bf y.val y.property})
      (fun _ ↦ (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)) hcov
    let W : Set (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1) := ⋂ i ∈ s,
      if (pf i.val i.property).val = 0 ∧ af i.val i.property < 0 ∧
          bf i.val i.property < (f₀ (qf i.val i.property)).val then
        Homeomorph.asContinuousMap ⁻¹' {f : C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1) |
          MapsTo f {qf i.val i.property} {z | bf i.val i.property < z.val}}
      else
        (Homeomorph.asContinuousMap ⁻¹' {f : C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1) |
          MapsTo f {pf i.val i.property} {z | z.val < af i.val i.property}}) ∩
        (Homeomorph.asContinuousMap ⁻¹' {f : C(Set.Ico (0 : ℝ) 1, Set.Ico (0 : ℝ) 1) |
          MapsTo f {qf i.val i.property} {z | bf i.val i.property < z.val}})
    refine ⟨W, ?_, ?_, ?_⟩
    · intro f hfW y hyK
      have hycov := hs hyK
      simp only [mem_iUnion] at hycov
      obtain ⟨i, his, hyIoo⟩ := hycov
      have hfi := mem_iInter₂.1 hfW i his
      have hbounds : (f (pf i.val i.property)).val ≤ y.val ∧
          y.val ≤ (f (qf i.val i.property)).val := by
        by_cases hcond : (pf i.val i.property).val = 0 ∧ af i.val i.property < 0 ∧
            bf i.val i.property < (f₀ (qf i.val i.property)).val
        · simp only [hcond] at hfi
          have hp0 : pf i.val i.property = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext hcond.1
          rw [hp0, halfOpenInterval_fixes_zero f]
          exact ⟨y.property.1, (hyIoo.2.trans (hfi (mem_singleton _))).le⟩
        · simp only [hcond, ↓reduceIte] at hfi
          exact ⟨((hfi.1 (mem_singleton _)).trans hyIoo.1).le,
            (hyIoo.2.trans (hfi.2 (mem_singleton _))).le⟩
      have hfp_le : (pf i.val i.property).val ≤ (f.symm y).val := by
        by_contra hlt'
        have := halfOpenInterval_strictMono f (not_le.1 hlt')
        rw [f.apply_symm_apply] at this
        linarith [hbounds.1]
      have hfq_le : (f.symm y).val ≤ (qf i.val i.property).val := by
        by_contra hlt'
        have := halfOpenInterval_strictMono f (not_le.1 hlt')
        rw [f.apply_symm_apply] at this
        linarith [hbounds.2]
      exact hsub i.val i.property (f.symm y) hfp_le hfq_le
    · refine s.finite_toSet.isOpen_biInter fun i _ ↦ ?_
      split_ifs
      · exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton
            (isOpen_lt continuous_const continuous_subtype_val)).preimage continuous_induced_dom
      · exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton
            (isOpen_lt continuous_subtype_val continuous_const)).preimage
              continuous_induced_dom).inter
          ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton
            (isOpen_lt continuous_const continuous_subtype_val)).preimage continuous_induced_dom)
    · refine mem_iInter₂.2 fun i _ ↦ ?_
      rcases hside i.val i.property with h1 | h2
      · simp only [h1, and_self, ↓reduceIte]
        exact fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.2.2
      · by_cases h1 : (pf i.val i.property).val = 0 ∧ af i.val i.property < 0 ∧
            bf i.val i.property < (f₀ (qf i.val i.property)).val
        · simp only [h1]
          exact fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h1.2.2
        · simp only [h1, ↓reduceIte]
          exact ⟨fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h2.1,
            fun _ hx ↦ (mem_singleton_iff.1 hx) ▸ h2.2⟩

end TopologyByExample.HomeoGroups
