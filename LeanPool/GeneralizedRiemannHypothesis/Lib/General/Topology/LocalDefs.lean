/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.GaussSum.LocalHomUnit
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Witt.FrameAction

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of topology (textbook or folklore).

Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
Lib.Weil.GaussSum.ShearInvariance).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Schwartz-Bruhat functions, products of local fields, tame and additive characters. -/

@[expose] public section

namespace GRH

variable {X} [TopologicalSpace X] {s : Set X} {φ Γ Y Z} {F : Type} [TopologicalSpace Γ]
  [TopologicalSpace Y]

/-- The space of locally constant, compactly supported complex functions on X that vanish
outside s. -/
def schwartzBruhat s := Submodule.ofLinearComb {f : X → ℂ | IsLocallyConstant f ∧
  HasCompactSupport f ∧ f.support ⊆ s} ⟨0, .zero, .zero, nofun⟩ fun _ ⟨f, p, _⟩ _ ⟨g, q, _⟩ a b ↦
  ⟨f.comp₂ g (a * · + b * ·), p.mul_left.add q.mul_left, by simp_all; grind⟩

lemma schwartzBruhat.comp [T2Space X] {t : Set Y} (h : φ ∈ schwartzBruhat s) {f} g (hs :
  s.MapsTo g t) (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop)
  (hi : g.LeftInverse f := by intro; aesop) : φ ∘ f ∈ schwartzBruhat t := ⟨h.1.comp_continuous hf,
  h.2.1.comp_isClosedEmbedding (hi.isClosedEmbedding hg hf), (fun y hy ↦ hi y ▸ hs (h.2.2 hy))⟩

lemma schwartzBruhat.isLocallyConstant_curry (h : φ ∈ schwartzBruhat s) (f : Γ → Y → X) (g : Γ → X →
  Y) (hi : ∀ γ y, g γ (f γ y) = y := by
  simp) (hf : Continuous ↿f := by fun_prop) (hg : Continuous ↿g := by fun_prop) : IsLocallyConstant
  fun γ y ↦ φ (f γ y) := (IsLocallyConstant.iff_exists_open _).2 fun k ↦ let : UniformSpace ℂ := ⊥
  (exists_nhds_square (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
  ((ContinuousMap.comp ⟨_, h.1.continuous⟩ (.mk fun ((a, b), x) ↦
  f a (g b x))).curry.continuous_toFun.tendsto (k,
  k)) _ h.2.1 _ .rfl)).imp (by simp [Set.subset_def]; grind [subset_tsupport φ, Function.support])

open MeasureTheory

lemma integral_mem_of_isLocallyConstant [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (μ :
  Measure Y) [IsFiniteMeasure μ] {f : Y → Z → ℂ} (l : IsLocallyConstant f) {P : Submodule ℂ _}
  (h : ∀ g, f g ∈ P) : (∫ g, f g · ∂μ) ∈ P := by
  convert P.sum_smul_mem (μ.real <| f ⁻¹' {·}) (t := l.range_finite.toFinset) (f := id) (by simpa)
  simp only [id_eq, Complex.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ← integral_indicator_const, (l _).measurableSet]
  rw [← integral_finsetSum] <;> simp [Set.indicator, Integrable.indicator, (l _).measurableSet]

/-- Axioms met by a finite product of non-archimedean local fields: a locally compact ring with
Haar measure, compact open subring O of volume one, and a topologically nilpotent invertible
ϖ in O. -/
class SemilocalField F extends CommRing F, TopologicalSpace F, MeasureSpace F, IsTopologicalRing F,
    PolishSpace F, LocallyCompactSpace F, BorelSpace F, volume.IsAddHaarMeasure where
  /-- The compact open subring of integral elements, of Haar volume one. -/
  O : Subring F
  /-- A topologically nilpotent element of O that is invertible in F. -/
  ϖ : Fˣ
  ϖ_mem : ↑ϖ ∈ O
  isCompact_O : @IsCompact F _ O
  volume_O : volume O = 1
  isOpen_O : _root_.IsOpen O.carrier
  unif_nilpotent : IsTopologicallyNilpotent ϖ.val
  valPair : IsValuationPair O

variable [V : SemilocalField F] (χ : MulChar F ℂ)

/-- x is a unit of the subring O. -/
@[simp] abbrev IsIntegralUnit (x : F) := x ∈ SemilocalField.O ∧ ∃ s ∈ SemilocalField.O, s * x = 1

/-- `χ⁻¹` on the units of `O`, zero elsewhere. -/
noncomputable def invOnUnits x := ite (IsIntegralUnit x) (χ x)⁻¹ 0

/-- A finite ring R, a surjection π: O → R with kernel ϖO, and a primitive character η
(`IsPrimitiveMulChar`) with η∘π equal to χ⁻¹ on units, 0 on non-units. -/
class TameLocalChar where
  /-- The finite ring obtained from O by reduction modulo ϖ. -/
  ResidueRing : Type*
  [commRing : CommRing ResidueRing]
  [finite : Finite ResidueRing]
  /-- Reduction of an integral element to its residue class. -/
  reduction : V.O →+* ResidueRing
  /-- The primitive character of the residue ring that induces the inverse character on O. -/
  resChar : MulChar ResidueRing ℂ
  reduction_spec : (⇑reduction).Surjective ∧ ∀ x, reduction x = 0 ↔
    SemilocalField.ϖ⁻¹.val * x.val ∈ SemilocalField.O
  resChar_spec : IsPrimitiveMulChar resChar ∧ ∀ x, invOnUnits χ x.val = resChar (reduction x)

attribute [instance_reducible, instance] TameLocalChar.commRing
attribute [instance] TameLocalChar.finite

lemma isIntegralUnit_iff_isUnit {u : V.O} : IsIntegralUnit u.val ↔
  IsUnit u := by simp [isUnit_iff_exists_inv', Subtype.ext_iff]

/-- The additive character ψ has conductor O: ψ is trivial on tO exactly when t lies in O. -/
def HasIntegralConductor (ψ : AddChar F ℂ) := Continuous ψ ∧ ∀ t,
  (∀ s ∈ SemilocalField.O, ψ (t * s) = 1) ↔ t ∈ SemilocalField.O

end GRH
