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

public import LeanPool.ShortBinaryCodes.Pin32LiftBits

/-! Coordinate action on the ten-bit columns. With the pullback convention
column(p j) = L(column j), the source mark a must equal L of the target b. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sharp32 Sharp32.Orbit32 Sep32
noncomputable section

open scoped Classical in
theorem linear_value (L : Point →ₗ[B] Point) (z : Point) (i : Fin 10) :
    L z i = ∑ k, z k * L (unitAt k) i := by
  calc
    L z i = L (∑ k, z k • unitAt k) i := by rw [expand]
    _ = _ := by simp [map_sum,Finset.sum_apply,smul_eq_mul]

open scoped Classical in
theorem pull_row (r : Rows) (p : P) (L : Point →ₗ[B] Point)
    (hL : ∀ j, column r (p j) = L (column r j)) (i : Fin 10) :
    pull p (row r 0 i) = ∑ k, L (unitAt k) i • row r 0 k := by
  funext j
  change row r 0 i (p j) = _
  rw [row_value,add_zero,hL,linear_value,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Pi.smul_apply,row_value,add_zero,smul_eq_mul,mul_comm]

open scoped Classical in
/-- Invertibility of L need not be proved a second time. -/
theorem linear_carries (r : Rows) (p : P) (L : Point →ₗ[B] Point)
    (hL : ∀ j, column r (p j) = L (column r j)) :
    Carries (shifted r 0) (shifted r 0) p := by
  let D := shifted r 0
  have le : D.map (pull p).toLinearMap ≤ D := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change pull p (row r 0 i) ∈ D
    rw [pull_row r p L hL]
    exact D.sum_mem (fun k _ => D.smul_mem _ (row_mem r 0 k))
  have e : Equivalent D (D.map (pull p).toLinearMap) := ⟨p,mem_map_pull p D⟩
  have eq := Submodule.eq_of_le_of_finrank_eq le e.finrank.symm
  have h := mem_map_pull p D
  rw [eq] at h
  exact h

open scoped Classical in
theorem induced_gen (r : Rows) (p : P) (hp : Carries (shifted r 0) (shifted r 0) p)
    (L : Point →ₗ[B] Point) (hL : ∀ j, column r (p j) = L (column r j)) (i : Fin 10) :
    induced (shifted r 0) p hp (gen r i) = ∑ k, L (unitAt k) i • gen r k := by
  apply Subtype.ext
  change pull p (row r 0 i) = (shifted r 0).subtype (∑ k, L (unitAt k) i • gen r k)
  rw [map_sum]
  simp only [map_smul]
  exact pull_row r p L hL i

open scoped Classical in
theorem bits_induced (r : Rows) (p : P) (hp : Carries (shifted r 0) (shifted r 0) p)
    (L : Point →ₗ[B] Point) (hL : ∀ j, column r (p j) = L (column r j))
    (g : (shifted r 0) →ₗ[B] B) :
    bits r (g.comp (induced (shifted r 0) p hp)) = L (bits r g) := by
  funext i
  change g (induced (shifted r 0) p hp (gen r i)) = _
  rw [induced_gen r p hp L hL,map_sum,linear_value]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem transports_linear (r : Rows) (p : P) (L : Point →ₗ[B] Point)
    (hL : ∀ j, column r (p j) = L (column r j)) (f g : (shifted r 0) →ₗ[B] B) :
    transports (shifted r 0) p f g ↔ bits r f = L (bits r g) := by
  have hp := linear_carries r p L hL
  rw [transports_iff _ _ hp,← bits_induced r p hp L hL g]
  exact (bits_injective r).eq_iff.symm

/-- Intrinsic linear action of any base isometry on the column space. -/
def columnAction (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (p : P) (hp : Carries (shifted r 0) (shifted r 0) p) : Point →ₗ[B] Point where
  toFun c := bits r ((form r hk c).comp (induced (shifted r 0) p hp))
  map_add' a b := by
    have e : form r hk (a+b) = form r hk a + form r hk b := by
      apply bits_injective r
      rw [bits_form]
      funext i
      change a i + b i = (form r hk a + form r hk b) (gen r i)
      rw [LinearMap.add_apply,form_gen,form_gen]
    rw [e]
    rfl
  map_smul' t a := by
    have e : form r hk (t • a) = t • form r hk a := by
      apply bits_injective r
      rw [bits_form]
      funext i
      change t • a i = (t • form r hk a) (gen r i)
      rw [LinearMap.smul_apply,form_gen]
    rw [e]
    rfl

theorem columnAction_spec (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (p : P) (hp : Carries (shifted r 0) (shifted r 0) p) (j : Fin 32) :
    column r (p j) = columnAction r hk p hp (column r j) := by
  have h : form r hk (column r j) = coordinate (shifted r 0) j := by
    rw [← bits_coordinate,form_bits]
  funext i
  change column r (p j) i = form r hk (column r j) (induced (shifted r 0) p hp (gen r i))
  rw [h]
  change column r (p j) i = row r 0 i (p j)
  rw [row_value,add_zero]

/-- The action on an added column can be tested without calculating the
linear functionals or their values on words. -/
theorem marked_carries (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0)
    (p : P) (L : Point →ₗ[B] Point) (hL : ∀ j, column r (p j) = L (column r j))
    (a b : Point) : Carries (marked r a) (marked r b) p ↔ a = L b := by
  have hp := linear_carries r p L hL
  rw [← extended_form r hk,← extended_form r hk,
    carries_extended _ hz _ _ p (base_fixes _ hw hk hz hp),and_iff_right hp,
    transports_linear r p L hL,bits_form,bits_form]

theorem marked_linear_iff (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (a b : Point) :
    Equivalent (marked r a) (marked r b) ↔
      ∃ p : P, ∃ L : Point →ₗ[B] Point, (∀ j, column r (p j) = L (column r j)) ∧ a = L b := by
  constructor
  · intro e
    rw [← extended_form r hk,← extended_form r hk,extended_iff _ hw hk hz] at e
    obtain ⟨p,hp,t⟩ := e
    have q := columnAction_spec r hk p hp
    refine ⟨p,_,q,?_⟩
    have z := (transports_linear r p _ q _ _).mp t
    simpa only [bits_form] using z
  · rintro ⟨p,L,hL,t⟩
    exact ⟨p,(marked_carries r hw hk hz p L hL a b).mpr t⟩

theorem marked_action_iff (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (a b : Point) :
    Equivalent (marked r a) (marked r b) ↔
      ∃ p : P, ∃ hp : Carries (shifted r 0) (shifted r 0) p,
        a = columnAction r hk p hp b := by
  constructor
  · intro e
    rw [← extended_form r hk,← extended_form r hk,extended_iff _ hw hk hz] at e
    obtain ⟨p,hp,t⟩ := e
    have z := (transports_linear r p _ (columnAction_spec r hk p hp) _ _).mp t
    exact ⟨p,hp,by simpa only [bits_form] using z⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨p,(marked_carries r hw hk hz p _ (columnAction_spec r hk p hp) a b).mpr t⟩

end
end LeanPool.ShortBinaryCodes.General.Pin32
