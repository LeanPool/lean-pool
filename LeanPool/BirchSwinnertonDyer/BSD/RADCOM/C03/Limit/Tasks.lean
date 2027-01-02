/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Subtasks for Limit.Theory. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet
universe u

/-- Every ultralimit with bundle laws satisfies the fraction laws. -/
def FractionTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    L.FractionLaws

/-- Every ultralimit with bundle and fraction laws satisfies the cut laws. -/
def CutTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws],
    L.CutLaws

/-- Every ultralimit with bundle, fraction and cut laws satisfies the arrow laws. -/
def ArrowTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws],
    L.ArrowLaws

/-- Every ultralimit with bundle, fraction, cut and arrow laws satisfies the place laws. -/
def PlaceTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws],
    L.PlaceLaws

/-- Every ultralimit target with bundle laws is form complete. -/
def FormTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    V.FormComplete

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
