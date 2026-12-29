/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Subtasks for Limit.Theory. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet
universe u

def FractionTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    L.FractionLaws

def CutTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws],
    L.CutLaws

def ArrowTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws],
    L.ArrowLaws

def PlaceTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws],
    L.PlaceLaws

def FormTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    V.FormComplete

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
