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

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-! Restricting prescribed generators while choosing a complementary dimension. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
noncomputable section

variable (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (S : Set V)

open scoped Classical in
private theorem take_subset (u : ℕ) (hu : u ≤ Module.finrank K (Submodule.span K S)) :
    ∃ Y : Set V, Y ⊆ S ∧ Module.finrank K (Submodule.span K Y) = u := by
  induction u with
  | zero => exact ⟨∅, Set.empty_subset _, by simp⟩
  | succ u ih =>
    obtain ⟨Y,hs,hr⟩ := ih (by omega)
    have miss : ∃ x ∈ S, x ∉ Submodule.span K Y := by
      by_contra! h
      have le : Submodule.span K S ≤ Submodule.span K Y := Submodule.span_le.mpr h
      have := Submodule.finrank_mono le
      omega
    obtain ⟨x,hx,ne⟩ := miss
    refine ⟨insert x Y, Set.insert_subset hx hs, ?_⟩
    rw [Submodule.span_insert,sup_comm,Submodule.finrank_sup_span_singleton ne,hr]

private theorem take_space (N : Submodule K V) (v : ℕ) (hv : v ≤ Module.finrank K N) :
    ∃ P : Submodule K V, P ≤ N ∧ Module.finrank K P = v := by
  have bound : Module.finrank K (Fin v → K) ≤ Module.finrank K N := by
    simpa only [Module.finrank_fin_fun] using hv
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp bound
  let g := N.subtype.comp f
  have inj : Function.Injective g := N.subtype_injective.comp hf
  refine ⟨g.range, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (f x).property
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]

open scoped Classical in
/-- If a selected subset spans rank r in an ambient subspace of
dimension k, any u ≤ r and v ≤ k − r occur as the rank and
codimension of the selections in a smaller subspace. -/
theorem restrict_rank (D : Submodule K V) (hs : S ⊆ D)
    (u v : ℕ) (hu : u ≤ Module.finrank K (Submodule.span K S))
    (hv : v + Module.finrank K (Submodule.span K S) ≤ Module.finrank K D) :
    ∃ E : Submodule K V, E ≤ D ∧ Module.finrank K E = u + v ∧
      Module.finrank K (Submodule.span K (S ∩ (E : Set V))) = u := by
  obtain ⟨Y,hy,ry⟩ := take_subset K S u hu
  let G := Submodule.span K Y
  let R := Submodule.span K S
  have gr : G ≤ R := Submodule.span_mono hy
  have rd : R ≤ D := Submodule.span_le.mpr hs
  obtain ⟨N,hn⟩ := Submodule.exists_isCompl R
  let T := N ⊓ D
  have rt : R ⊔ T = D := by
    unfold T
    rw [← sup_inf_assoc_of_le N rd,hn.sup_eq_top,top_inf_eq]
  have sep : Disjoint R T := hn.disjoint.mono_right inf_le_left
  have total := Submodule.finrank_sup_add_finrank_inf_eq R T
  rw [rt,sep.eq_bot,finrank_bot,add_zero] at total
  change v + Module.finrank K R ≤ _ at hv
  obtain ⟨P,hp,rp⟩ := take_space K T v (by omega)
  let E := G ⊔ P
  have pr : Disjoint P R := sep.symm.mono_left hp
  have ed : E ≤ D := sup_le (gr.trans rd) (hp.trans inf_le_right)
  refine ⟨E, ed, ?_, ?_⟩
  · have e := Submodule.finrank_sup_add_finrank_inf_eq G P
    rw [(pr.symm.mono_left gr).eq_bot,finrank_bot,add_zero,rp] at e
    exact e.trans (congrArg (· + v) ry)
  · have eq : Submodule.span K (S ∩ (E : Set V)) = G := by
      apply le_antisymm
      · have meet : E ⊓ R = G := by
          unfold E
          rw [sup_inf_assoc_of_le P gr,pr.eq_bot,sup_bot_eq]
        apply Submodule.span_le.mpr
        rintro x ⟨hx,ex⟩
        have hx' : x ∈ E ⊓ R := ⟨ex,Submodule.subset_span hx⟩
        rwa [meet] at hx'
      · apply Submodule.span_mono
        exact fun _ h => ⟨hy h,(show G ≤ E from le_sup_left) (Submodule.subset_span h)⟩
    rw [eq]
    exact ry

end
end LeanPool.ShortBinaryCodes.General.LowDual
