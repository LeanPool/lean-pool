/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Skeleton
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Antipodal frameworks, stress sectors and signed extension

The negation of a bar is `Sym2.map Neg.neg`. A framework `B` is antipodal (`IsAntipodal`) if it is
closed under bar negation and no bar is its own negative. The condition `V(B) ⊆ X` is
carried by consumers. The involution `J` of loads is `loadNeg`, `(J f)(x) = -f(-x)`; its `-1`
eigenspace is the space `evenLoads` of even loads. The stress sectors `S^±(B)` are the stresses
`ω` with `ω_{-e} = ±ω_e` (`posStressSpace`, `negStressSpace`); they are defined for every
framework, by the conditions on pairs `e, -e ∈ B`. For an antipodal framework the involution
`α`, `(α ω)_e = ω_{-e}`, is `IsAntipodal.weightNeg`, and `δ_B ∘ α = J ∘ δ_B`
(`IsAntipodal.equilibriumMap_weightNeg`), which splits `S(B) = S^+(B) ⊕ S^-(B)`.
The signed extension `ω ↦ ext(ω) - α ext(ω)` (`IsAntipodal.signedExt`) embeds the stresses of
`H ⊆ B` with `H ∩ -H = ∅` into `S^-(B)` (`IsAntipodal.exists_signedExt`).

Everything here is general linear algebra over an arbitrary real vector space.
-/

@[expose] public section

open Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Bar negation and the load involution -/

omit [Module ℝ E] in
/-- Bar negation is an involution. -/
theorem map_neg_map_neg (e : Sym2 E) : (e.map Neg.neg).map Neg.neg = e := by
  have h : (Neg.neg ∘ Neg.neg : E → E) = id := funext neg_neg
  rw [Sym2.map_map, h, Sym2.map_id, id]

omit [Module ℝ E] in
/-- Pushing a load forward along `x ↦ -x` evaluates it at `-x`. -/
theorem mapDomain_neg_apply {M : Type*} [AddCommMonoid M] (f : E →₀ M) (x : E) :
    f.mapDomain Neg.neg x = f (-x) := by
  conv_lhs => rw [← neg_neg x]
  exact Finsupp.mapDomain_apply_of_injective neg_injective f (-x)

/-- The involution `J` of loads: `(J f)(x) = -f(-x)`. -/
noncomputable def loadNeg : (E →₀ E) →ₗ[ℝ] (E →₀ E) :=
  -Finsupp.lmapDomain E ℝ (Neg.neg : E → E)

@[simp]
theorem loadNeg_apply (f : E →₀ E) (x : E) : loadNeg f x = -f (-x) := by
  rw [loadNeg, LinearMap.neg_apply, Finsupp.neg_apply, Finsupp.lmapDomain_apply,
    mapDomain_neg_apply]

/-- The even loads `L^ev(E)`: the loads with `f(-x) = f(x)`. -/
def evenLoads : Submodule ℝ (E →₀ E) where
  carrier := {f | ∀ x, f (-x) = f x}
  add_mem' {f g} hf hg x := by
    rw [Finsupp.add_apply, Finsupp.add_apply, hf x, hg x]
  zero_mem' _ := rfl
  smul_mem' c f hf x := by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hf x]

theorem mem_evenLoads_iff {f : E →₀ E} : f ∈ evenLoads ↔ ∀ x, f (-x) = f x :=
  Iff.rfl

/-- A load satisfies `J f = -f` exactly when it is even. -/
theorem loadNeg_eq_neg_iff {f : E →₀ E} : loadNeg f = -f ↔ f ∈ evenLoads := by
  rw [mem_evenLoads_iff, Finsupp.ext_iff]
  simp only [loadNeg_apply, Finsupp.neg_apply, neg_inj]

/-- The row of a negated bar: `ρ_{-e} = J ρ_e`. -/
theorem barRow_map_neg (e : Sym2 E) : barRow (e.map Neg.neg) = loadNeg (barRow e) := by
  induction e using Sym2.ind with
  | h x y =>
    classical
    ext z
    simp only [Sym2.map_mk, barRow_mk, loadNeg_apply, Finsupp.add_apply]
    rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [neg_eq_iff_eq_neg (a := x), neg_eq_iff_eq_neg (a := y)]
    split_ifs <;> abel

/-- The rowspace of the negated framework is the image of the rowspace under `J`. -/
theorem rowspace_image_map_neg (S : Set (Sym2 E)) :
    rowspace (Sym2.map Neg.neg '' S) = (rowspace S).map loadNeg := by
  rw [rowspace, rowspace, Submodule.map_span, Set.image_image, Set.image_image]
  simp only [barRow_map_neg]

/-! ### Antipodal frameworks and stress sectors -/

/-- A framework `B` is *antipodal* if `-B = B` and `-e ≠ e` for every
bar `e ∈ B`, where `-e = Sym2.map Neg.neg e`. The condition `V(B) ⊆ X` is not part of
this definition; consumers state it separately. -/
structure IsAntipodal (B : Set (Sym2 E)) : Prop where
  /-- The negative of a bar of `B` is a bar of `B`. -/
  map_neg_mem : ∀ e ∈ B, e.map Neg.neg ∈ B
  /-- No bar of `B` is its own negative. -/
  map_neg_ne : ∀ e ∈ B, e.map Neg.neg ≠ e

/-- The weights `ω ∈ ℝ^(B)` with `ω_{-e} = ω_e` whenever `e, -e ∈ B` (the `+1` eigenspace of
`α` for an antipodal framework). -/
def evenWeights (B : Set (Sym2 E)) : Submodule ℝ (B →₀ ℝ) where
  carrier := {ω | ∀ e (he : e ∈ B) (he' : e.map Neg.neg ∈ B), ω ⟨e.map Neg.neg, he'⟩ = ω ⟨e, he⟩}
  add_mem' {ω ω'} hω hω' e he he' := by
    rw [Finsupp.add_apply, Finsupp.add_apply, hω e he he', hω' e he he']
  zero_mem' _ _ _ := rfl
  smul_mem' c ω hω e he he' := by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hω e he he']

/-- The weights `ω ∈ ℝ^(B)` with `ω_{-e} = -ω_e` whenever `e, -e ∈ B` (the space `O` of the
proof of the sector-count lemma, the `-1` eigenspace of `α` for an antipodal framework). -/
def oddWeights (B : Set (Sym2 E)) : Submodule ℝ (B →₀ ℝ) where
  carrier := {ω | ∀ e (he : e ∈ B) (he' : e.map Neg.neg ∈ B), ω ⟨e.map Neg.neg, he'⟩ = -ω ⟨e, he⟩}
  add_mem' {ω ω'} hω hω' e he he' := by
    rw [Finsupp.add_apply, Finsupp.add_apply, hω e he he', hω' e he he', neg_add]
  zero_mem' _ _ _ := by simp
  smul_mem' c ω hω e he he' := by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hω e he he', smul_neg]

/-- The positive stress sector `S^+(B)`: stresses with
`ω_{-e} = ω_e`. -/
noncomputable def posStressSpace (B : Set (Sym2 E)) : Submodule ℝ (B →₀ ℝ) :=
  stressSpace B ⊓ evenWeights B

/-- The negative stress sector `S^-(B)`: stresses with
`ω_{-e} = -ω_e`. -/
noncomputable def negStressSpace (B : Set (Sym2 E)) : Submodule ℝ (B →₀ ℝ) :=
  stressSpace B ⊓ oddWeights B

theorem mem_posStressSpace_iff {B : Set (Sym2 E)} {ω : B →₀ ℝ} :
    ω ∈ posStressSpace B ↔ ω ∈ stressSpace B ∧
      ∀ e (he : e ∈ B) (he' : e.map Neg.neg ∈ B), ω ⟨e.map Neg.neg, he'⟩ = ω ⟨e, he⟩ :=
  Iff.rfl

theorem mem_negStressSpace_iff {B : Set (Sym2 E)} {ω : B →₀ ℝ} :
    ω ∈ negStressSpace B ↔ ω ∈ stressSpace B ∧
      ∀ e (he : e ∈ B) (he' : e.map Neg.neg ∈ B), ω ⟨e.map Neg.neg, he'⟩ = -ω ⟨e, he⟩ :=
  Iff.rfl

open Classical in
/-- Extension by zero from `H ⊆ B`, evaluated at an element of `B`. -/
theorem mapDomain_inclusion_apply {α : Type*} {B H : Set α} (hHB : H ⊆ B) (ω : H →₀ ℝ) (e : α)
    (he : e ∈ B) :
    ω.mapDomain (Set.inclusion hHB) ⟨e, he⟩ = if h : e ∈ H then ω ⟨e, h⟩ else 0 := by
  split_ifs with h
  · exact Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective hHB) ω ⟨e, h⟩
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨⟨e', h'⟩, heq⟩
    have h'' : e' = e := congrArg Subtype.val heq
    exact h (h'' ▸ h')

namespace IsAntipodal

variable {B : Set (Sym2 E)}

/-- Bar negation `e ↦ -e`, as a permutation of the bars of an antipodal framework. -/
def barNeg (hB : IsAntipodal B) : Equiv.Perm B where
  toFun e := ⟨(e : Sym2 E).map Neg.neg, hB.map_neg_mem _ e.2⟩
  invFun e := ⟨(e : Sym2 E).map Neg.neg, hB.map_neg_mem _ e.2⟩
  left_inv e := Subtype.ext (map_neg_map_neg e.1)
  right_inv e := Subtype.ext (map_neg_map_neg e.1)

omit [Module ℝ E] in
@[simp]
theorem coe_barNeg (hB : IsAntipodal B) (e : B) : (hB.barNeg e : Sym2 E) = (e : Sym2 E).map
    Neg.neg :=
  rfl

omit [Module ℝ E] in
@[simp]
theorem barNeg_barNeg (hB : IsAntipodal B) (e : B) : hB.barNeg (hB.barNeg e) = e :=
  Subtype.ext (map_neg_map_neg _)

/-- The involution `α` of `ℝ^(B)`: `(α ω)_e = ω_{-e}`. -/
noncomputable def weightNeg (hB : IsAntipodal B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.domLCongr hB.barNeg).toLinearMap

omit [Module ℝ E] in
@[simp]
theorem weightNeg_apply (hB : IsAntipodal B) (ω : B →₀ ℝ) (e : B) :
    hB.weightNeg ω e = ω (hB.barNeg e) :=
  rfl

omit [Module ℝ E] in
theorem mem_evenWeights_iff (hB : IsAntipodal B) {ω : B →₀ ℝ} :
    ω ∈ evenWeights B ↔ ∀ e, ω (hB.barNeg e) = ω e :=
  ⟨fun h e => h e.1 e.2 _, fun h e he _ => h ⟨e, he⟩⟩

omit [Module ℝ E] in
theorem mem_oddWeights_iff (hB : IsAntipodal B) {ω : B →₀ ℝ} :
    ω ∈ oddWeights B ↔ ∀ e, ω (hB.barNeg e) = -ω e :=
  ⟨fun h e => h e.1 e.2 _, fun h e he _ => h ⟨e, he⟩⟩

/-- `δ_B ∘ α = J ∘ δ_B`. -/
theorem equilibriumMap_weightNeg (hB : IsAntipodal B) (ω : B →₀ ℝ) :
    equilibriumMap B (hB.weightNeg ω) = loadNeg (equilibriumMap B ω) := by
  have h : equilibriumMap B ∘ₗ hB.weightNeg = loadNeg ∘ₗ equilibriumMap B := by
    refine Finsupp.lhom_ext fun e r => ?_
    simp only [LinearMap.comp_apply, weightNeg, LinearEquiv.coe_toLinearMap,
        Finsupp.domLCongr_single,
      equilibriumMap, Finsupp.linearCombination_single, coe_barNeg, barRow_map_neg, map_smul]
  exact LinearMap.congr_fun h ω

/-- `α` preserves stresses. -/
theorem weightNeg_mem_stressSpace (hB : IsAntipodal B) {ω : B →₀ ℝ} (hω : ω ∈ stressSpace B) :
    hB.weightNeg ω ∈ stressSpace B := by
  rw [stressSpace, LinearMap.mem_ker] at hω ⊢
  rw [equilibriumMap_weightNeg, hω, map_zero]

omit [Module ℝ E] in
/-- `ω - α ω` is odd for every weight `ω`. -/
theorem sub_weightNeg_mem_oddWeights (hB : IsAntipodal B) (ω : B →₀ ℝ) :
    ω - hB.weightNeg ω ∈ oddWeights B := by
  rw [hB.mem_oddWeights_iff]
  intro e
  simp

omit [Module ℝ E] in
/-- `ω + α ω` is even for every weight `ω`. -/
theorem add_weightNeg_mem_evenWeights (hB : IsAntipodal B) (ω : B →₀ ℝ) :
    ω + hB.weightNeg ω ∈ evenWeights B := by
  rw [hB.mem_evenWeights_iff]
  intro e
  simp [add_comm]

/-- The stress sectors span the stresses. -/
theorem posStressSpace_sup_negStressSpace (hB : IsAntipodal B) :
    posStressSpace B ⊔ negStressSpace B = stressSpace B := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun ω hω => ?_
  have hα := hB.weightNeg_mem_stressSpace hω
  have key : ω = (1 / 2 : ℝ) • (ω + hB.weightNeg ω) + (1 / 2 : ℝ) • (ω - hB.weightNeg ω) := by
    ext e
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  rw [key]
  exact Submodule.add_mem_sup
    ⟨Submodule.smul_mem _ _ (add_mem hω hα),
      Submodule.smul_mem _ _ (hB.add_weightNeg_mem_evenWeights ω)⟩
    ⟨Submodule.smul_mem _ _ (sub_mem hω hα),
      Submodule.smul_mem _ _ (hB.sub_weightNeg_mem_oddWeights ω)⟩

/-- The stress sectors meet in zero. -/
theorem disjoint_posStressSpace_negStressSpace (hB : IsAntipodal B) :
    Disjoint (posStressSpace B) (negStressSpace B) := by
  rw [Submodule.disjoint_def]
  intro ω h1 h2
  have h1' := hB.mem_evenWeights_iff.1 (Submodule.mem_inf.1 h1).2
  have h2' := hB.mem_oddWeights_iff.1 (Submodule.mem_inf.1 h2).2
  ext e
  have := (h1' e).symm.trans (h2' e)
  rw [Finsupp.coe_zero, Pi.zero_apply]
  linarith

/-! ### Signed extension -/

/-- The signed extension `ext_H(ω) = ext(ω) - α ext(ω)`, where `ext(ω)` is the
extension of `ω ∈ ℝ^(H)` by zero. -/
noncomputable def signedExt (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B) :
    (H →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  (LinearMap.id - hB.weightNeg) ∘ₗ Finsupp.lmapDomain ℝ ℝ (Set.inclusion hHB)

omit [Module ℝ E] in
open Classical in
/-- The explicit formula of the signed-extension lemma: `ext_H(ω)_e` is `ω_e` for `e ∈ H`,
`-ω_{-e}` for `-e ∈ H`, and `0` otherwise, when `H ∩ -H = ∅`. -/
theorem signedExt_apply (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B)
    (hH : ∀ e ∈ H, e.map Neg.neg ∉ H) (ω : H →₀ ℝ) (e : Sym2 E) (he : e ∈ B) :
    hB.signedExt hHB ω ⟨e, he⟩ =
      if h : e ∈ H then ω ⟨e, h⟩ else if h' : e.map Neg.neg ∈ H then -ω ⟨e.map Neg.neg, h'⟩
        else 0 := by
  have h1 : hB.signedExt hHB ω ⟨e, he⟩ = ω.mapDomain (Set.inclusion hHB) ⟨e, he⟩ -
      ω.mapDomain (Set.inclusion hHB) ⟨e.map Neg.neg, hB.map_neg_mem e he⟩ :=
    rfl
  rw [h1, mapDomain_inclusion_apply hHB ω e he,
    mapDomain_inclusion_apply hHB ω _ (hB.map_neg_mem e he)]
  by_cases h : e ∈ H
  · simp [h, hH e h]
  · by_cases h' : e.map Neg.neg ∈ H <;> simp [h, h']

omit [Module ℝ E] in
/-- The signed extension is injective. -/
theorem signedExt_injective (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B)
    (hH : ∀ e ∈ H, e.map Neg.neg ∉ H) : Function.Injective (hB.signedExt hHB) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  ext ⟨e, h⟩
  have := hB.signedExt_apply hHB hH ω e (hHB h)
  rw [hω] at this
  simpa [h] using this.symm

/-- The signed extension maps stresses of `H` to negative-sector stresses of `B`. -/
theorem signedExt_mem_negStressSpace (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B)
    {ω : H →₀ ℝ} (hω : ω ∈ stressSpace H) : hB.signedExt hHB ω ∈ negStressSpace B := by
  refine Submodule.mem_inf.2 ⟨?_, hB.sub_weightNeg_mem_oddWeights _⟩
  have h0 : equilibriumMap B (Finsupp.lmapDomain ℝ ℝ (Set.inclusion hHB) ω) = 0 := by
    rw [← LinearMap.comp_apply, equilibriumMap_comp_lmapDomain_inclusion]
    exact hω
  rw [stressSpace, LinearMap.mem_ker, signedExt, LinearMap.comp_apply, LinearMap.sub_apply,
    map_sub, LinearMap.id_apply, equilibriumMap_weightNeg, h0, map_zero, sub_zero]

open Classical in
/-- Signed extension: for `H ⊆ B` with `H ∩ -H = ∅`, an injective linear
map `S(H) → S^-(B)` restricting to the identity on `H`, given by the explicit formula. -/
theorem exists_signedExt (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B)
    (hH : ∀ e ∈ H, e.map Neg.neg ∉ H) :
    ∃ f : stressSpace H →ₗ[ℝ] negStressSpace B, Function.Injective f ∧
      ∀ (ω : stressSpace H) (e : Sym2 E) (he : e ∈ B), (f ω : ↑B →₀ ℝ) ⟨e, he⟩ =
        if h : e ∈ H then (ω : ↑H →₀ ℝ) ⟨e, h⟩
        else if h' : e.map Neg.neg ∈ H then -(ω : ↑H →₀ ℝ) ⟨e.map Neg.neg, h'⟩ else 0 := by
  classical
  refine ⟨(hB.signedExt hHB).restrict fun ω hω => hB.signedExt_mem_negStressSpace hHB hω,
    fun ω ω' h => Subtype.ext (hB.signedExt_injective hHB hH (congrArg Subtype.val h)),
    fun ω e he => ?_⟩
  rw [LinearMap.restrict_apply, Submodule.coe_mk, hB.signedExt_apply hHB hH]

end IsAntipodal

/-! ### Antipodal apex choices -/

/-- An apex choice on `P` is *antipodal* if `c_{-C} = -c_C`
for every 2-face `C` (face of rank `3`), where `-C` is the pointwise negative. -/
def ApexChoice.IsAntipodal {P : Set E} (a : ApexChoice P) : Prop :=
  ∀ C C' : Face P, C.rank = 3 → (C' : Set E) = -(C : Set E) → a.apex C' = -a.apex C

end KalaiD5
