/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomRepresentative

/-!
# Cutoff independence of the supported Thom class

Interpolates two admissible cutoffs on a common compact control and compares their support classes.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))
  (a : SupportBundleTriple X)

local notation "Even" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
local notation "Odd" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
local notation "Source" => fun x : X ↦
  (a.source.Fiber x ⊗[ℂ] Even x) × (a.target.Fiber x ⊗[ℂ] Odd x)
local notation "Target" => fun x : X ↦
  (a.target.Fiber x ⊗[ℂ] Even x) × (a.source.Fiber x ⊗[ℂ] Odd x)
local notation "PullSource" => (π Unit E) *ᵖ Source
local notation "PullTarget" => (π Unit E) *ᵖ Target

private theorem thomTensorSymbol_affine {A₀ : Type _} {A₁ : Type _} {V : Type _}
      [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (d₀ d₁ : A₀ →ₗ[ℂ] A₁) (d₀' d₁' : A₁ →ₗ[ℂ] A₀)
      (v : V) (r s : ℂ) (hrs : r + s = 1) :
      thomTensorSymbol (r • d₀ + s • d₁) (r • d₀' + s • d₁') v =
        r • thomTensorSymbol d₀ d₀' v + s • thomTensorSymbol d₁ d₁' v := by
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
    intro a b <;> apply Prod.ext <;>
    simp only [thomTensorSymbol, LinearMap.coe_comp, LinearMap.coe_inl,
        LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.coprod_apply, TensorProduct.map_tmul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, TensorProduct.add_tmul,
        LinearMap.neg_apply, map_zero, add_zero, zero_add, LinearMap.coe_add,
        LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, Prod.smul_mk,
        TensorProduct.smul_tmul', Prod.mk_add_mk, neg_add_rev, smul_neg]
  · rw [← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
  · rw [← neg_add, ← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
  · exact add_comm _ _

-- Build the cutoff interpolation with one common original compact control.
/-- A common compact zero control makes the representative independent of the cutoff. -/
theorem supportedThomProductClass_eq_of_cutoff
    (c₀ c₁ : { c : C(X, I) × Set X × Set X //
      IsOpen c.2.1 ∧ a.datum.control ⊆ c.2.1 ∧
      (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧ ∀ x ∉ c.2.2, c.1 x = 1 }) :
    supportedThomProductClass E hinner a c₀.val.1 c₀.val.2.1
      c₀.property.1 c₀.property.2.1 c₀.property.2.2.1
      c₀.val.2.2 c₀.property.2.2.2.1 c₀.property.2.2.2.2 =
    supportedThomProductClass E hinner a c₁.val.1 c₁.val.2.1
      c₁.property.1 c₁.property.2.1 c₁.property.2.2.1
      c₁.val.2.2 c₁.property.2.2.2.1 c₁.property.2.2.2.2 := by
  classical
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let : IsFiniteRank PullSource := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank PullTarget := isFiniteRank_pullback (E := Target) p
  let A₀ := supportedThomTriple E hinner a c₀.val.1 c₀.val.2.1
    c₀.property.1 c₀.property.2.1 c₀.property.2.2.1
    c₀.val.2.2 c₀.property.2.2.2.1 c₀.property.2.2.2.2
  let A₁ := supportedThomTriple E hinner a c₁.val.1 c₁.val.2.1
    c₁.property.1 c₁.property.2.1 c₁.property.2.2.1
    c₁.val.2.2 c₁.property.2.2.2.1 c₁.property.2.2.2.2
  change A₀.compactSupportClass = A₁.compactSupportClass
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  -- Convex interpolation retains a common zero neighborhood and compact zero control.
  let blend (t r s : I) : I :=
    ⟨(1 - (t : ℝ)) * r + (t : ℝ) * s, by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) r.property.1)
          (mul_nonneg t.property.1 s.property.1)
      · calc
          (1 - (t : ℝ)) * r + (t : ℝ) * s ≤
              (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left r.property.2
              (sub_nonneg.mpr t.property.2))
              (mul_le_mul_of_nonneg_left s.property.2 t.property.1)
          _ = 1 := by ring⟩
  let ρ (t : I) : C(X, I) :=
    ⟨fun x ↦ blend t (c₀.val.1 x) (c₁.val.1 x), by
      apply Continuous.subtype_mk
      exact (continuous_const.mul
        (continuous_subtype_val.comp c₀.val.1.continuous)).add
          (continuous_const.mul (continuous_subtype_val.comp c₁.val.1.continuous))⟩
  let L := c₀.val.2.2 ∪ c₁.val.2.2
  have hL : IsCompact L := c₀.property.2.2.2.1.union c₁.property.2.2.2.1
  have hzero (t : I) (x : X) (hx : x ∈ c₀.val.2.1 ∩ c₁.val.2.1) : ρ t x = 0 := by
    apply Subtype.ext
    simp only [ρ, ContinuousMap.coe_mk, blend, c₀.property.2.2.1 x hx.1,
      c₁.property.2.2.1 x hx.2, Set.Icc.coe_zero, mul_zero, add_zero]
  have hone (t : I) (x : X) (hx : x ∉ L) : ρ t x = 1 := by
    apply Subtype.ext
    have hx₀ : x ∉ c₀.val.2.2 := fun h ↦ hx (Or.inl h)
    have hx₁ : x ∉ c₁.val.2.2 := fun h ↦ hx (Or.inr h)
    simp only [ρ, ContinuousMap.coe_mk, blend, c₀.property.2.2.2.2 x hx₀,
      c₁.property.2.2.2.2 x hx₁, Set.Icc.coe_one, mul_one]
    ring
  let K : Set Z := {z | z.proj ∈ L ∧ z.snd = 0}
  have hK : IsCompact K := by
    convert hL.image (continuous_zero_section E) using 1
    ext z
    constructor
    · rintro ⟨hx, hv⟩
      refine ⟨z.proj, hx, ?_⟩
      rcases z with ⟨x, v⟩
      change v = 0 at hv
      cases hv
      rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
  have hleft : A₀.control ⊆ K := fun _ hz ↦ ⟨Or.inl hz.1, hz.2⟩
  have hright : A₁.control ⊆ K := fun _ hz ↦ ⟨Or.inr hz.1, hz.2⟩
  let e₀ := (A₀.enlarge K hK hleft).boundary
  let e₁ := (A₁.enlarge K hK hright).boundary
  -- On the fixed exterior the actual tensor symbols form the same affine combination.
  have mixed (t : I) (z : (Kᶜ : Set Z)) (w : Source z.val.proj) :
      thomTensorSymbol (a.datum.cutoffLinearMap (ρ t) z.val.proj)
          (a.datum.inverse.cutoffLinearMap (ρ t) z.val.proj) z.val.snd w =
        ((1 - (t : ℝ) : ℝ) : ℂ) • e₀.linearEquiv z w +
          ((t : ℝ) : ℂ) • e₁.linearEquiv z w := by
    have hleftMap : e₀.linearEquiv z w = thomTensorSymbol
        (a.datum.cutoffLinearMap c₀.val.1 z.val.proj)
        (a.datum.inverse.cutoffLinearMap c₀.val.1 z.val.proj) z.val.snd w :=
      A₀.enlarge_apply K hK hleft z w
    have hrightMap : e₁.linearEquiv z w = thomTensorSymbol
        (a.datum.cutoffLinearMap c₁.val.1 z.val.proj)
        (a.datum.inverse.cutoffLinearMap c₁.val.1 z.val.proj) z.val.snd w :=
      A₁.enlarge_apply K hK hright z w
    have ht : (((1 - (t : ℝ) : ℝ) : ℂ)) + ((t : ℝ) : ℂ) = 1 := by
      push_cast
      ring
    have hblend := cutoffLinearMap_blend a.source a.target a.datum
      c₀.val.1 c₁.val.1 (ρ t) t z.val.proj rfl
    have hblendInverse := cutoffLinearMap_blend a.target a.source a.datum.inverse
      c₀.val.1 c₁.val.1 (ρ t) t z.val.proj rfl
    have h := thomTensorSymbol_affine
      (a.datum.cutoffLinearMap c₀.val.1 z.val.proj)
      (a.datum.cutoffLinearMap c₁.val.1 z.val.proj)
      (a.datum.inverse.cutoffLinearMap c₀.val.1 z.val.proj)
      (a.datum.inverse.cutoffLinearMap c₁.val.1 z.val.proj)
      z.val.snd (((1 - (t : ℝ) : ℝ) : ℂ)) ((t : ℝ) : ℂ) ht
    exact (LinearMap.congr_fun (congrArg₂ (fun D D' ↦ thomTensorSymbol D D' z.val.snd)
      hblend hblendInverse) w).trans ((LinearMap.congr_fun h w).trans
        (congrArg₂ (fun u v ↦ ((1 - (t : ℝ) : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v)
          hleftMap.symm hrightMap.symm))
  clear_value A₀ A₁
  let : IsFiniteRank (Restrict PullSource Kᶜ) := isFiniteRank_restrict _
  let : IsFiniteRank (Restrict PullTarget Kᶜ) := isFiniteRank_restrict _
  refine ⟨K, hK, hleft, hright, IsoHomotopy.nonempty_of_convexCombination e₀ e₁ ?_⟩
  intro t z
  have hcontrol : a.datum.control ⊆ c₀.val.2.1 ∩ c₁.val.2.1 :=
    fun _ hx ↦ ⟨c₀.property.2.1 hx, c₁.property.2.1 hx⟩
  have hinv := a.datum.cutoffHom_inverse_comp (ρ t) (c₀.val.2.1 ∩ c₁.val.2.1)
    (c₀.property.1.inter c₁.property.1) hcontrol (hzero t) z.val.proj
  have hn : (ρ t z.val.proj : ℝ) ^ 2 + ‖z.val.snd‖ ^ 2 ≠ 0 := by
    by_cases hv : z.val.snd = 0
    · have hx : z.val.proj ∉ L := fun hx ↦ z.property ⟨hx, hv⟩
      rw [hone t z.val.proj hx, hv]
      norm_num
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  let e := thomTensorSymbolEquiv (a.datum.cutoffLinearMap (ρ t) z.val.proj)
    (a.datum.inverse.cutoffLinearMap (ρ t) z.val.proj)
    (ρ t z.val.proj : ℝ) z.val.snd hinv.1 hinv.2 hn
  have heq : ((1 - (t : ℝ) : ℝ) : ℂ) • (e₀.linearEquiv z).toLinearMap +
      ((t : ℝ) : ℂ) • (e₁.linearEquiv z).toLinearMap = e.toLinearMap :=
    LinearMap.ext fun w ↦ (mixed t z w).symm
  rw [heq]
  exact e.bijective

end AtiyahSinger.ComplexBundle
