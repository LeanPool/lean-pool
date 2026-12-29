/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.HeckeCharacter.CharacterDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Unitary.CongruenceLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Splitting character and Weil data: imaginary element, self-dual idele, inert sign. Local
values of Hecke characters, evaluation of splitting character; ideals principal in integral
adeles. -/

@[expose] public section

namespace GRH

open Ideal NumberField Valued WithZero IsDedekindDomain.HeightOneSpectrum

variable (E) [Field E] [CMType E]

/-- A splitting character: a continuous unitary character υ of the ideles of E, trivial on E^×,
with υ(xBar) = υ(x)⁻¹, and equal to ∏ x_τ/|x_τ| when x_f is a unit of Ô. -/
class SplittingChar where
  /-- The splitting Hecke character of the ideles. -/
  υ : HeckeChar E
  υ_unit x : x.map (.snd ..) ∈ (Ô E).units → υ.val x = ∏ w, x.val.1 w / ‖x.val.1 w‖
  υ_star x : υ.val (star x) = (υ.val x)⁻¹

/-- Weil data on a stably unramified E: j = −jBar in E with Im τj > 0 and (1 − j⁻¹)/2 integral, a
finite idele α making Ô self-dual for ψ_f(jααBarzu), and a splitting character υ equal to −1 at
uniformisers of places w = wBar. -/
class WeilData extends StablyUnram E, SplittingChar E where
  /-- The purely imaginary scalar specifying the hermitian character. -/
  j : E
  star_j : star j = -j
  im_pos w : 0 < (Φ w j).im
  /-- The finite idele scaling the lattice to make it self-dual. -/
  α : (𝔸f E)ˣ
  self_dual w : v ((j * α.val * star ↑α) w) = .exp (multiplicity w.asIdeal (differentIdeal ℤ _))
  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)
  υ_inert w : star w = w → υ.atUnif w = -1

attribute [simp] WeilData.star_j

namespace WeilData

export SplittingChar (υ υ_unit υ_star)

variable [WeilData E]

/-- The idele whose component at each infinite place τ is (2π Im τj)^(-1/2) and whose finite
part is α. -/
@[simps! -isSimp val_fst val_snd] noncomputable def scaleIdele : (𝔸 E)ˣ := MulEquiv.prodUnits.symm
    (MulEquiv.piUnits.symm fun w ↦
      .mk0 ↑(√(2 * Real.pi * (Φ w j).im))⁻¹ (mod_cast by positivity [im_pos w]), α)

variable {E}

/-- The element c₀ = (1 − j⁻¹)/2 of E, j from the Weil data; it is an algebraic integer with c₀
+ cBar₀ = 1. -/
def traceOne : E := (1 - j⁻¹) / 2

@[grind .] lemma j_ne_zero : (j : E) ≠ 0 := by cases ‹_›; aesop

attribute [local simp] mem_span_singleton dvd_def locFullIdele

/-- For a nonzero ideal I of O_E, reduction mod I extends to ρ: Ô → O_E/I with kernel IÔ = tÔ,
for an integral finite idele t that is 1 off I and has order ord_w(I) at w; moreover Iy ⊂ Ô
iff ty ∈ Ô. -/
lemma _root_.GRH.exists_reduction_and_idele_generator {E : Type*} [Field E] [NumberField E]
    {I} (hI : I ≠ ⊥) : ∃ ρ : Ô E →+* _ ⧸
  I, (∀ a, ρ (algebraMap (𝓞 E) _ a) = a) ∧ (∀ {x}, ρ x = 0 ↔ x ∈ I.map (algebraMap ..)) ∧ ∃ t :
  _ˣ, (t.val ∈ Ô E ∧ (∀ w, ¬I ≤ ↑w → t.val w = 1) ∧ ∀ x, ρ x = 0 ↔ t⁻¹.val * x ∈ Ô E) ∧
  (∀ w, v (t.val w)
  = .exp (-multiplicity w.asIdeal I)) ∧ ∀ y, (∀ c ∈ I, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E := by
  obtain ⟨⟨t, _⟩, a, ha, h⟩ := exists_idele_eq_uniformizer_zpow (-multiplicity ·.asIdeal I)
    ((finite_factors hI).subset fun w hw ↦ by_contra fun h ↦
    hw (by simp [multiplicity_eq_zero_of_not_dvd h])), I.ne_bot_iff.1 hI
  have integral : (t : 𝔸f E) ∈ Ô E := by
    simp +contextual [*, mem_Ô, ← log_le_log]
  have k : under _ (span {(⟨t, integral⟩ : Ô E)}) = _ := .trans (ext (by simp [*, Subtype.ext_iff,
    exists_eq_mul_iff_v_le, maxPowDividing_eq_pow_multiplicity, valuation_of_algebraMap,
    ← intValuation_le_pow_iff_mem])) (iInf_maxPowDividing_eq hI)
  have := k ▸ map_under_Ô h (k.ge ha)
  use (RingEquiv.ofBijective _ (bijective_quot_Ô h k ha)).symm.toRingHom.comp (Ideal.Quotient.mk
    _), ?_, ?_, t, ?_, ?_, fun y ↦ by simpa [map_le_iff_le_comap] using! congr($this ≤
    (Subalgebra.toSubmodule ⟨_, (·.property)⟩).comap (.toSpanSingleton ..))
  all_goals simp +contextual [*, RingEquiv.symm_apply_eq, ← dvd_iff_le,
    multiplicity_eq_zero_of_not_dvd, mem_Ô, Quotient.eq_zero_iff_mem, ← t.inv_mul_eq_iff_eq_mul]

variable {E : Type*} [Field E] [CMType E] [SplittingChar E] (x : Eˣ) (w :
  FinPlace E)

lemma _root_.GRH.upsilon_toAdele : υ.val (x.map (toAdele (E := E)) : (𝔸 E)ˣ) = 1 := υ.property _ ⟨x,
    rfl⟩

lemma _root_.GRH.upsilon_eq_prod_mul_of_v_eq {x : (𝔸 E)ˣ} y
    (h : ∀ w, v (x.val.2 w) = v (y.val w)) : υ.val x =
  (∏ w, x.val.1 w / ‖x.val.1 w‖) * υ.val (finIdeleIncl y) := by
  simpa [mul_inv_eq_iff_eq_mul₀] using υ_unit (x * finIdeleIncl y⁻¹) (coe_idelesUnitOff_empty.le
              (by simpa [idelesUnitOff, Units.ext_iff, field]))

lemma _root_.GRH.upsilon_eq_atUnif_zpow {x : (𝔸 E)ˣ} (h : ∀ u ≠ w, v (x.val.2 u) = 1) :
    υ.val x = (∏ w, x.val.1 w / ‖x.val.1 w‖) * υ.atUnif w ^
    (-log (v (x.val.2 w))) := by
  simpa using! upsilon_eq_prod_mul_of_v_eq
    (locIdele w (_⁻¹ ^ (v (ideleAt w (x.map (.snd ..))).val).log))
    (by simp +contextual [← and_forall_ne w, h, -map_inv]; rfl)

lemma _root_.GRH.upsilon_atUnif_mul_star : υ.atUnif w * υ.atUnif (star w) = 1 :=
  have := upsilon_eq_atUnif_zpow (star w) (x := star (locFullIdele w (uniformizer w))); by simp_all
    [υ_star, star_singleAdele, HeckeChar.atUnif, HeckeChar.finPart, locIdele, field]

end WeilData

end GRH
