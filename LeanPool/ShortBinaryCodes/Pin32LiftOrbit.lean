/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Pin32LiftBase

/-! Equivalence of extensions is precisely the action of the automorphism
group on the dual of the cleared code.  No marked-position uniqueness is
assumed for either extension. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sharp32 Sharp32.Orbit32 Sep32
noncomputable section

theorem base_fixes (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) {p : P} (hp : Carries D D p) : p 0 = 0 :=
  zero_unique D hw hk (fun x => hz ⟨pull p x.val,(hp _).mp x.property⟩) hz

/-- Restriction of coordinate pullback to a linear endomorphism of the code. -/
def induced (D : Space 32) (p : P) (hp : Carries D D p) : D →ₗ[B] D where
  toFun x := ⟨pull p x.val,(hp _).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem induced_val (D : Space 32) (p : P) (hp : Carries D D p) (x : D) :
    (induced D p hp x).val = pull p x.val := rfl

/-- The two forms agree on words related by pullback. -/
def transports (D : Space 32) (p : P) (f g : D →ₗ[B] B) : Prop :=
  ∀ x y : D, pull p x.val = y.val → f x = g y

theorem transports_iff (D : Space 32) (p : P) (hp : Carries D D p) (f g : D →ₗ[B] B) :
    transports D p f g ↔ f = g.comp (induced D p hp) := by
  constructor
  · intro h
    exact LinearMap.ext fun x => h x (induced D p hp x) rfl
  · intro h x y e
    have t : induced D p hp x = y := Subtype.ext e
    rw [h,LinearMap.comp_apply,t]

theorem transports_symm {D : Space 32} {p : P} {f g : D →ₗ[B] B}
    (h : transports D p f g) : transports D p⁻¹ g f := by
  intro y x e
  change (pull p).symm y.val = x.val at e
  exact (h x y (by rw [← e,LinearEquiv.apply_symm_apply])).symm

open scoped Classical in
theorem attach_pull {D : Space 32} {p : P} {f g : D →ₗ[B] B}
    (fix : p 0 = 0) (t : transports D p f g) {x y : D} (e : pull p x.val = y.val) :
    pull p (attach D f x) = attach D g y := by
  funext j
  change attach D f x (p j) = attach D g y j
  by_cases h : j = 0
  · rw [h,fix,attach_zero,attach_zero,t x y e]
  · have h' : p j ≠ 0 := fun z => h (p.injective (z.trans fix.symm))
    rw [attach_other D f h',attach_other D g h]
    exact congrFun e j

open scoped Classical in
theorem pull_extended {D : Space 32} {p : P} {f g : D →ₗ[B] B}
    (fix : p 0 = 0) (hp : Carries D D p) (t : transports D p f g) :
    ∀ w ∈ extended D f, pull p w ∈ extended D g := by
  rintro _ ⟨x,rfl⟩
  exact ⟨induced D p hp x,(attach_pull fix t (induced_val D p hp x).symm).symm⟩

open scoped Classical in
theorem carries_extended (D : Space 32) (hz : ∀ x : D, x.val 0 = 0)
    (f g : D →ₗ[B] B) (p : P) (fix : p 0 = 0) :
    Carries (extended D f) (extended D g) p ↔ Carries D D p ∧ transports D p f g := by
  constructor
  · intro h
    have base : ∀ w, w ∈ (extended D f).map (clear 0) ↔
        pull p w ∈ (extended D g).map (clear 0) := clear_mem_iff fix h
    rw [extended_clear D hz,extended_clear D hz] at base
    refine ⟨base,?_⟩
    intro x y e
    have m : pull p (attach D f x) ∈ extended D g := (h _).mp (attach_mem D f x)
    obtain ⟨z,r,s⟩ := (mem_extended_iff D hz g _).mp m
    rw [clear_pull fix,clear_attach D hz,e] at r
    change attach D f x (p 0) = g z at s
    rw [fix,attach_zero] at s
    exact s.trans (congrArg g (Subtype.ext r.symm))
  · rintro ⟨hp,t⟩ w
    change w ∈ extended D f ↔ pull p w ∈ extended D g
    refine ⟨pull_extended fix hp t w,?_⟩
    intro hw
    have fix' : p⁻¹ 0 = 0 := by
      change p.symm 0 = 0
      exact (congrArg p.symm fix).symm.trans (p.symm_apply_apply _)
    have a := pull_extended fix' hp.symm (transports_symm t) _ hw
    change (pull p).symm (pull p w) ∈ extended D f at a
    rwa [LinearEquiv.symm_apply_apply] at a

/-- The parity marker lets us choose a permutation fixing zero even when an
arbitrary equivalence originally exchanged the two copies of a column. -/
theorem extended_iff (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f g : D →ₗ[B] B) :
    Equivalent (extended D f) (extended D g) ↔
      ∃ p : P, Carries D D p ∧ ∀ x y : D, pull p x.val = y.val → f x = g y := by
  constructor
  · intro e
    obtain ⟨p,fix,h⟩ := Pin32.align (extended_parity D hw hz f)
      (extended_parity D hw hz g) e
    exact ⟨p,(carries_extended D hz f g p fix).mp h⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨p,(carries_extended D hz f g p (base_fixes D hw hk hz hp)).mpr ⟨hp,t⟩⟩

theorem extended_iso_iff (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f g : D →ₗ[B] B) :
    Equivalent (extended D f) (extended D g) ↔
      ∃ p : isometries D, ∀ x y : D, pull p.val x.val = y.val → f x = g y := by
  rw [extended_iff D hw hk hz]
  exact ⟨fun ⟨p,h,t⟩ => ⟨⟨p,h⟩,t⟩,fun ⟨p,t⟩ => ⟨p.val,p.property,t⟩⟩

theorem extended_comp_iff (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f g : D →ₗ[B] B) :
    Equivalent (extended D f) (extended D g) ↔
      ∃ p : P, ∃ hp : Carries D D p, f = g.comp (induced D p hp) := by
  rw [extended_iff D hw hk hz]
  exact ⟨fun ⟨p,h,t⟩ => ⟨p,h,(transports_iff D p h f g).mp t⟩,
    fun ⟨p,h,t⟩ => ⟨p,h,(transports_iff D p h f g).mpr t⟩⟩

theorem extended_descends {D E : Space 32}
    (hd : Allowed D) (zd : ∀ x : D, x.val 0 = 0)
    (he : Allowed E) (ze : ∀ y : E, y.val 0 = 0)
    {f : D →ₗ[B] B} {g : E →ₗ[B] B}
    (eq : Equivalent (extended D f) (extended E g)) : aligned D E 0 0 := by
  have h := descend (extended_parity D hd zd f) (extended_parity E he ze g) eq
  rwa [extended_clear D zd,extended_clear E ze] at h

end
end LeanPool.ShortBinaryCodes.General.Pin32
