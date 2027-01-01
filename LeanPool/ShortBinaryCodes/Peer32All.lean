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

public import LeanPool.ShortBinaryCodes.Peer32Symmetries

/-! Intrinsic symmetry theorems for any component, with no chosen field chart. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

open Relation
variable {D E : Space 32} {f g : Equiv.Perm (Space 32)}

theorem iso_path (u : Iso f) (t : ReflTransGen Across D E) :
    ReflTransGen Across (f D) (f E) := by
  induction t with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ((u _ _).mp e)

/-- A graph symmetry whose support lies in the component of `D`. -/
def OnPart (D : Space 32) (g : Equiv.Perm (Space 32)) :=
  Iso g ∧ ∀ C, ¬ReflTransGen Across D C → g C = C

/-- Transport a permutation of codes along the given equivalence. -/
def conjugate (f : Equiv.Perm (Space 32)) : Equiv.Perm (Equiv.Perm (Space 32)) where
  toFun g := (f.symm.trans g).trans f
  invFun g := (f.trans g).trans f.symm
  left_inv g := Equiv.ext (fun _ => by simp)
  right_inv g := Equiv.ext (fun _ => by simp)

theorem on_conjugate (u : Iso f) (s : OnPart D g) :
    OnPart (f D) (conjugate f g) := by
  refine ⟨iso_seq (iso_seq (iso_inv u) s.1) u,fun C e => ?_⟩
  have a : ¬ReflTransGen Across D (f.symm C) :=
    fun w => e (by simpa using iso_path u w)
  change f (g (f.symm C)) = C
  rw [s.2 _ a,Equiv.apply_symm_apply]

open scoped Classical in
theorem symmetry_count (D : Space 32) (d : Optimal D) :
    Nat.card {f : Equiv.Perm (Space 32) // OnPart D f} = 19998720 := by
  obtain ⟨f,e,u⟩ := homogeneous D D3 d opt3
  have k (g) : OnPart D g ↔ Supported (conjugate f g) := by
    have b (q) : Supported q ↔ OnPart (f D) q := by
      rw [e]
      exact and_congr Iff.rfl (forall_congr' (fun C =>
        imp_congr (not_congr component_base.symm) Iff.rfl))
    rw [b]
    refine ⟨on_conjugate u,fun s => ?_⟩
    have v := on_conjugate (iso_inv u) s
    rw [Equiv.symm_apply_apply] at v
    change OnPart D ((conjugate f).symm (conjugate f g)) at v
    rwa [Equiv.symm_apply_apply] at v
  exact (Nat.card_congr (Equiv.subtypeEquiv (conjugate f) k)).trans all_symmetries

theorem coordinate_iff (D : Space 32) (d : Optimal D) (u : Iso f) :
    Equivalent D (f D) ↔
      ∃ p : P, ∀ C, ReflTransGen Across D C → f C = acted C p := by
  refine ⟨fun h => ?_,fun ⟨p,hp⟩ => by rw [hp D .refl]; exact same (act _ _)⟩
  obtain ⟨A,r,a,b⟩ : ∃ A, ReflTransGen Across A D ∧ Equivalent D3 A ∧
      Equivalent (f A) D3 := by
    rcases d.cases with k|k
    · exact ⟨D,.refl,k.symm,h.symm.trans k⟩
    · obtain ⟨A,w,_⟩ := alternative D d
      exact ⟨A,.single w.flip,(bridge_53 k w).symm,
        bridge_53 (h.symm.trans k) ((u _ _).mp w)⟩
  obtain ⟨p,v⟩ := a
  have x : Equivalent (((movement p).trans f) D3) D3 := by
    change Equivalent (f (acted D3 p)) D3
    rwa [fixed (show Carries D3 A p from v)]
  obtain ⟨q,t⟩ := coordinate_action (iso_seq (iso_move p) u) x
  refine ⟨p⁻¹*q,fun C e => ?_⟩
  have w := r.trans e
  rw [← fixed (show Carries D3 A p from v)] at w
  have z := reach_move w p⁻¹
  rw [← acted_mul,mul_inv_cancel,acted_id] at z
  have y := t _ (component_base.mp z)
  change f (acted (acted C p⁻¹) p) = _ at y
  rw [← acted_mul,inv_mul_cancel,acted_id] at y
  rwa [acted_mul]

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
