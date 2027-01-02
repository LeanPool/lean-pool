/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PointBound
public import LeanPool.Gichev.Extension.Isolated

/-!
# Finiteness of common zeros of coprime forms
-/

@[expose] public section

open MvPolynomial
noncomputable section
namespace Conic
variable {n : ℕ} {f g : Form}

theorem finite_coprime (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hg' : g ≠ 0) (hfg : IsRelPrime f g) : (zeroSet f g).Finite := by
  let S := zeroSet f g
  let A (i : Fin 3) := (fun z : Fin 3 → ℝ => z i ^ 2) '' S
  have ha (k : Fin 3) : (A k).Finite := by
    by_contra hinf
    let j := Set.Infinite.natEmbedding (A k) hinf
    have hex (p : Fin (n * n + n + 1)) : ∃ z ∈ S, z k ^ 2 = (j p.val).val := (j p.val).property
    choose z hz he using hex
    have hi : Function.Injective fun i => z i k ^ 2 := by
      intro i l eq
      change z i k ^2 = z l k ^2 at eq
      rw [he, he] at eq
      exact Fin.ext (j.injective (Subtype.ext eq))
    have hb := points_bound hf hg hg' hfg (show 2 * n ≤ (n * n + n) * 2 by omega)
      (z := z) (fun i => (hz i).2) (interpolate (fun i => (hz i).1) hi)
    omega
  have hs (r : ℝ) : (signs r).Finite := by
    rcases lt_trichotomy r 0 with h|rfl|h
    · have he : signs r = ∅ := by
        ext t; simp only [signs, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]; nlinarith
      rw [he]; exact Set.finite_empty
    · exact Set.finite_of_ncard_ne_zero (by rw [signs_zero]; decide)
    · exact Set.finite_of_ncard_ne_zero (by rw [signs_pos h]; decide)
  have hc := Set.Finite.pi' (fun i => (ha i).biUnion fun a _ => hs a)
  exact hc.subset (fun z hz i => Set.mem_iUnion.mpr ⟨z i ^ 2,
    Set.mem_iUnion.mpr ⟨show z i ^ 2 ∈ A i from ⟨z, hz, rfl⟩, rfl⟩⟩)

theorem split_intersection (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hf' : f ≠ 0) (hg' : g ≠ 0) :
    ∃ (l r : ℕ) (w u v : Form), l + r = n ∧ w.IsHomogeneous l ∧ u.IsHomogeneous r ∧
      v.IsHomogeneous r ∧ f = w * u ∧ g = w * v ∧ (zeroSet u v).Finite ∧
      zeroSet f g = {z | unit z ∧ eval z w = 0} ∪ zeroSet u v := by
  obtain ⟨l, r, w, u, v, eq, hw, hu, hv, _, nv, rel, ef, eg⟩ := common_factor hf hg hf' hg'
  refine ⟨l, r, w, u, v, eq, hw, hu, hv, ef, eg, finite_coprime hu hv nv rel, ?_⟩
  ext z
  simp only [zeroSet, Set.mem_union, Set.mem_ofPred_eq, ef, eg, map_mul, mul_eq_zero]
  tauto
end Conic
end
