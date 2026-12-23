/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The direct method in a reflexive space

A norm-lower-semicontinuous convex energy `J: K → WithTop ℝ`, finite somewhere and coercive on
a nonempty closed convex subset `K` of a real reflexive Banach space `E`, attains a finite minimum
on `K`.

The real sublevel sets `{x ∈ K | J x ≤ t}` are convex (from the convexity of the epigraph) and
norm-closed (from lower semicontinuity and the closedness of `K`), hence weakly closed by
`Convex.toWeakSpace_closure`. Extending `J` by `⊤` off `K` therefore gives a weakly lower
semicontinuous function on `WeakSpace ℝ E`. One finite sublevel set is bounded by coercivity, and
weakly compact by reflexivity and `NormedSpace.isCompact_closure_of_isBounded`; the extended
function attains its minimum there by `LowerSemicontinuousOn.exists_isMinOn`, and this is a
minimum over all of `K`.
-/

public section

namespace PLaplace

/-- The real sublevel sets of an energy with convex epigraph are convex. -/
theorem C1_convex_sublevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {J : K → WithTop ℝ}
    (hcJ : Convex ℝ {z : E × ℝ | ∃ h : z.1 ∈ K, J ⟨z.1, h⟩ ≤ (z.2 : WithTop ℝ)}) (t : ℝ) :
    Convex ℝ {x : E | ∃ h : x ∈ K, J ⟨x, h⟩ ≤ (t : WithTop ℝ)} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h, hJ⟩ := hcJ (show ((x, t) : E × ℝ) ∈ _ from hx)
    (show ((y, t) : E × ℝ) ∈ _ from hy) ha hb hab
  have h2 : (a • ((x, t) : E × ℝ) + b • (y, t)).2 = t := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  rw [h2] at hJ
  exact ⟨h, hJ⟩

/-- The real sublevel sets of a lower semicontinuous energy on a closed set are closed. -/
theorem C1_isClosed_sublevel {E : Type*} [NormedAddCommGroup E] {K : Set E} (hK : IsClosed K)
    {J : K → WithTop ℝ} (hlsc : LowerSemicontinuous J) (t : ℝ) :
    IsClosed {x : E | ∃ h : x ∈ K, J ⟨x, h⟩ ≤ (t : WithTop ℝ)} := by
  have hS : {x : E | ∃ h : x ∈ K, J ⟨x, h⟩ ≤ (t : WithTop ℝ)} =
      ((↑) : K → E) '' (J ⁻¹' Set.Iic (t : WithTop ℝ)) := by
    ext x
    constructor
    · rintro ⟨h, hJ⟩
      exact ⟨⟨x, h⟩, hJ, rfl⟩
    · rintro ⟨⟨y, hy⟩, hJ, rfl⟩
      exact ⟨hy, hJ⟩
  rw [hS]
  exact hK.isClosedMap_subtype_val _ (hlsc.isClosed_preimage _)

/-- A convex norm-closed set is weakly closed. -/
theorem C1_isClosed_weak_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hc : IsClosed S) :
    IsClosed ((toWeakSpace ℝ E).symm ⁻¹' S) := by
  rw [← LinearEquiv.image_eq_preimage_symm, ← hc.closure_eq, hS.toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- In a reflexive space the embedding of the weak space into the weak-star bidual is onto. -/
theorem C1_range_inclusionInDoubleDualWeak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E) = Set.univ := by
  refine Set.eq_univ_of_forall fun φ => ?_
  obtain ⟨x, hx⟩ := hE (StrongDual.toWeakDual.symm φ)
  exact ⟨toWeakSpace ℝ E x, DFunLike.ext _ _ fun f => congrArg (fun g => g f) hx⟩

/-- In a reflexive space a bounded convex norm-closed set is weakly compact. -/
theorem C1_isCompact_weak_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {S : Set E}
    (hS : Convex ℝ S) (hc : IsClosed S) (hb : Bornology.IsBounded S) :
    IsCompact ((toWeakSpace ℝ E).symm ⁻¹' S) := by
  have hT := (C1_isClosed_weak_preimage hS hc).closure_eq
  rw [← hT]
  refine NormedSpace.isCompact_closure_of_isBounded ℝ E _ ?_ ?_
  · rw [← LinearEquiv.image_eq_preimage_symm,
      Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
    exact hb
  · rw [C1_range_inclusionInDoubleDualWeak hE]
    exact Set.subset_univ _

/-- A norm-lower-semicontinuous convex energy, finite somewhere and coercive on a nonempty closed
convex subset of a real reflexive Banach space, attains a finite minimum there. -/
theorem exists_finite_min_of_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (K : Set E) (hne : K.Nonempty) (hK : IsClosed K) (hcK : Convex ℝ K)
    (J : K → WithTop ℝ)
    (hcJ : Convex ℝ {z : E × ℝ | ∃ h : z.1 ∈ K, J ⟨z.1, h⟩ ≤ (z.2 : WithTop ℝ)})
    (hlsc : LowerSemicontinuous J) (hfin : ∃ v : K, J v < ⊤)
    (hco : ∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ v : K, R ≤ ‖(v : E)‖ → (A : WithTop ℝ) < J v) :
    ∃ v : K, J v < ⊤ ∧ ∀ w : K, J v ≤ J w := by
  -- `K` is nonempty by `hfin`, and the convexity of `K` is not needed
  have _ : K.Nonempty ∧ Convex ℝ K := ⟨hne, hcK⟩
  classical
  obtain ⟨v₀, hv₀⟩ := hfin
  set A : ℝ := (J v₀).untop hv₀.ne
  have hJv₀ : J v₀ = (A : WithTop ℝ) := (WithTop.coe_untop _ _).symm
  obtain ⟨R, -, hR⟩ := hco A
  -- the energy extended by `⊤` off `K`, read on the weak space
  let g : E → WithTop ℝ := fun x => if h : x ∈ K then J ⟨x, h⟩ else ⊤
  let f : WeakSpace ℝ E → WithTop ℝ := fun w => g ((toWeakSpace ℝ E).symm w)
  have hgS : ∀ t : ℝ, g ⁻¹' Set.Iic (t : WithTop ℝ) =
      {x : E | ∃ h : x ∈ K, J ⟨x, h⟩ ≤ (t : WithTop ℝ)} := by
    intro t
    ext x
    by_cases hx : x ∈ K <;> simp [g, hx]
  have hf : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      change IsClosed ((toWeakSpace ℝ E).symm ⁻¹' (g ⁻¹' Set.Iic (t : WithTop ℝ)))
      rw [hgS t]
      exact C1_isClosed_weak_preimage (C1_convex_sublevel hcJ t) (C1_isClosed_sublevel hK hlsc t)
  have hfJ : ∀ (y : E) (hy : y ∈ K), f (toWeakSpace ℝ E y) = J ⟨y, hy⟩ := by
    intro y hy
    simp [f, g, hy]
  -- the finite sublevel set at height `A` is bounded and weakly compact
  set S : Set E := {x : E | ∃ h : x ∈ K, J ⟨x, h⟩ ≤ (A : WithTop ℝ)}
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_ball (x := (0 : E)) (r := R)).subset fun x hx => ?_
    obtain ⟨h, hJ⟩ := hx
    rw [mem_ball_zero_iff]
    by_contra hlt
    exact absurd hJ (not_le.mpr (hR ⟨x, h⟩ (not_lt.mp hlt)))
  have hT : IsCompact ((toWeakSpace ℝ E).symm ⁻¹' S) :=
    C1_isCompact_weak_preimage hE (C1_convex_sublevel hcJ A) (C1_isClosed_sublevel hK hlsc A) hSb
  have hTne : ((toWeakSpace ℝ E).symm ⁻¹' S).Nonempty :=
    ⟨toWeakSpace ℝ E v₀, by
      change (toWeakSpace ℝ E).symm (toWeakSpace ℝ E v₀) ∈ S
      rw [LinearEquiv.symm_apply_apply]
      exact ⟨v₀.property, hJv₀.le⟩⟩
  obtain ⟨a, ha, hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn hTne hT
  obtain ⟨haK, hJa⟩ := ha
  refine ⟨⟨_, haK⟩, lt_of_le_of_lt hJa (WithTop.coe_lt_top A), fun w => ?_⟩
  by_cases hw : J w ≤ (A : WithTop ℝ)
  · have hwT : toWeakSpace ℝ E w ∈ (toWeakSpace ℝ E).symm ⁻¹' S := by
      change (toWeakSpace ℝ E).symm (toWeakSpace ℝ E w) ∈ S
      rw [LinearEquiv.symm_apply_apply]
      exact ⟨w.property, hw⟩
    calc J ⟨_, haK⟩ = f a := by rw [← hfJ _ haK, LinearEquiv.apply_symm_apply]
      _ ≤ f (toWeakSpace ℝ E w) := (isMinOn_iff.mp hmin) _ hwT
      _ = J w := hfJ w w.property
  · exact hJa.trans (not_le.mp hw).le

end PLaplace

end
