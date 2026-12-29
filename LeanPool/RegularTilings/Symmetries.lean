/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.IsometriesIdeal
import Mathlib.Tactic.FinCases

/-!
# The symmetry group of the regular tiling `{p, q}`

Let `W` be the Coxeter group of the Schläfli symbol `{p, q}`, with `p, q ≠ 1`, an infinite order
being written `0`. An isometry of the sphere, the plane or the upper half-plane preserves the tiling
if it maps the union of the edges onto itself and the set of the vertices onto itself (`Preserves`).

## Main results

* `exists_cellular_tiling`: the tiling is a cell decomposition, in which every face has `p` edges
  and every vertex is on `q` edges, and `W` is the group of all the isometries which preserve it,
  except for the symbol `{2, ∞}`.
* `isometries_sph`, `isometries_plane`, `isometries_hyp`: the three cases.
* `isometriesEquiv`: the isomorphism of `W` with the group of the isometries of the tiling.
* `exists_isometry_not_act`: the exception. The tiling `{2, ∞}` is a family of parallel lines in the
  plane, without vertices, and a translation along these lines preserves it without being in `W`.

The vertices are part of the structure which is preserved: for `{p, 2}` the union of the edges is a
great circle or a line, which has more isometries than the tiling.

## References

* H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*, Springer
-/

@[expose] public section

namespace LeanPool.RegularTilings

open MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W)

private theorem isometries_eq_range {X : Type*} [MetricSpace X]
    {S : MirrorSystem (schlafliMatrix hp hq) X}
    (h : ∀ φ ∈ isometries cs S, ∃ g, φ = S.act cs g) : isometries cs S = (S.act cs).range := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨g, rfl⟩ := h φ hφ
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact act_mem_isometries cs S g

/-- **The spherical case.** The isometries of the sphere which preserve the tiling are those of the
Coxeter group. -/
theorem isometries_sph (h : coeff p ^ 2 + coeff q ^ 2 < 4) :
    isometries cs (sphMirrors hp hq h) = ((sphMirrors hp hq h).act cs).range := by
  refine isometries_eq_range cs fun φ hφ => exists_eq_act_of_vertex cs (sphMirrors_isTame hp hq h)
    (sph_hasCells cs h) (sph_isRigid hp hq h) (fun h0 => ?_) hφ
  rw [h0, coeff_zero] at h
  linarith [sq_nonneg (coeff p)]

/-- **The hyperbolic case.** The isometries of the upper half-plane which preserve the tiling are
those of the Coxeter group. -/
theorem isometries_hyp (h : 4 < coeff p ^ 2 + coeff q ^ 2) :
    isometries cs (hypMirrors hp hq h) = ((hypMirrors hp hq h).act cs).range := by
  refine isometries_eq_range cs fun φ hφ => ?_
  by_cases hq0 : q = 0
  · by_cases hp0 : p = 0
    · exact exists_eq_act_of_infinite cs hq0 hp0 h hφ
    · have hp3 : 3 ≤ p := by
        by_contra! hlt
        obtain rfl : p = 2 := by omega
        rw [hq0, coeff_zero, coeff_two] at h
        norm_num at h
      obtain ⟨c, m, hcm⟩ := hyp_isCentred (hp := hp) (hq := hq) hq0 hp0 hp3 h
      exact exists_eq_act_of_centred cs (hypMirrors_isTame hp hq h) (hyp_hasCells cs h) hcm hφ
  · exact exists_eq_act_of_vertex cs (hypMirrors_isTame hp hq h) (hyp_hasCells cs h)
      (hyp_isRigid hp hq h) hq0 hφ

/-- **The symbol `{2, ∞}` is an exception.** The tiling is a family of parallel lines in the plane,
which are its edges, and it has no vertex. A translation along these lines preserves the tiling, and
is not given by an element of the Coxeter group. -/
theorem exists_isometry_not_act (hp2 : p = 2) (hq0 : q = 0)
    (h : coeff p ^ 2 + coeff q ^ 2 = 4) :
    ∃ φ ∈ isometries cs (planeMirrors hp hq h), ∀ g, φ ≠ (planeMirrors hp hq h).act cs g := by
  have hS := planeMirrors_isTame hp hq h
  have hf0 : ∀ z, (planeMirrors hp hq h).f 0 z = z.im := fun z => Plane.eqn_zero _ _ z
  have hf1 : ∀ z, (planeMirrors hp hq h).f 1 z = 1 - z.re := fun z => by
    refine (Plane.eqn_one _ _ z).trans ?_
    rw [hp2, hq0, coeff_zero, coeff_two]
    ring
  have hf2 : ∀ z, (planeMirrors hp hq h).f 2 z = z.re := fun z => Plane.eqn_two _ _ z
  generalize planeMirrors hp hq h = S at *
  -- the line `re z = 0` is in the union of the edges
  have hline : ∀ z, S.f 2 z = 0 → z ∈ edgeSet cs S := by
    have key : ∀ z, S.f 2 z = 0 → 0 ≤ S.f 0 z → z ∈ edgeSet cs S := fun z h2 h0 =>
      (mem_edgeSet_iff cs fun k => by
        fin_cases k
        · exact h0
        · refine Eq.trans_ge (hf1 z) ?_
          rw [← hf2, h2]
          norm_num
        · exact h2.ge).2 h2
    intro z h2
    rcases le_total 0 (S.f 0 z) with h0 | h0
    · exact key z h2 h0
    · rw [← act_mem_edgeSet cs (g := cs.simple 0), S.act_simple]
      refine key _ ?_ ?_
      · rw [S.f_r, two_mul_cos hp hq, h2]
        simp
      · rw [S.f_r, (schlafliMatrix hp hq).diagonal, Nat.cast_one, div_one, Real.cos_pi]
        linarith
  -- the real part of `g z` depends only on the real part of `z`
  have hre : ∀ (g : W) (z w : ℂ), z.re = w.re → (S.act cs g z).re = (S.act cs g w).re := by
    intro g
    induction g using cs.simple_induction_left with
    | one => simp
    | mul_simple_left g i ih =>
      intro z w hzw
      have h1 := ih z w hzw
      have h3 : ∀ y, (S.r i y).re = y.re + 2 * Real.cos (Real.pi / schlafliMatrix hp hq i 2) *
          S.f i y := fun y => by rw [← hf2, S.f_r, hf2]
      rw [S.act_mul_apply, S.act_mul_apply, S.act_simple, h3, h3, h1]
      fin_cases i
      · simp [two_mul_cos hp hq]
      · simp [hf1, h1]
      · simp [hf2, h1]
  have hsub : ∀ z w : ℂ, z.re = w.re → z ∈ edgeSet cs S → w ∈ edgeSet cs S := by
    rintro _ w hzw ⟨g, y, -, h2, rfl⟩
    rw [← act_mem_edgeSet cs (g := g⁻¹)]
    refine hline _ ?_
    rw [hf2, ← hre g⁻¹ _ _ hzw, S.act_inv_apply, ← hf2]
    exact h2 2 rfl
  have hV : vertexSet cs S = ∅ := Set.not_nonempty_iff_eq_empty.1 fun hne =>
    (hS.vertexSet_nonempty_iff cs).1 hne hq0
  refine ⟨IsometryEquiv.addRight Complex.I, ⟨?_, by rw [hV, Set.image_empty]⟩, fun g hg => ?_⟩
  · refine Set.Subset.antisymm (Set.image_subset_iff.2 fun z hz => hsub _ _ (by simp) hz)
      fun z hz => ⟨z - Complex.I, hsub _ _ (by simp) hz, by simp⟩
  · have h0 : (0 : ℂ) ∈ S.chamber := fun k => by
      fin_cases k
      exacts [(hf0 0).ge, (hf1 0).symm ▸ by simp, (hf2 0).ge]
    have hI : Complex.I ∈ S.chamber := fun k => by
      fin_cases k
      exacts [(hf0 _).symm ▸ by simp, (hf1 _).symm ▸ by simp, (hf2 _).symm ▸ by simp]
    have h1 := S.eq_of_mem_chamber cs (w := g) h0 hI (by rw [← hg]; simp)
    exact Complex.I_ne_zero h1.symm

/-- **The Euclidean case.** The isometries of the plane which preserve the tiling are those of the
Coxeter group if and only if the symbol is not `{2, ∞}`. -/
theorem isometries_plane (h : coeff p ^ 2 + coeff q ^ 2 = 4) :
    isometries cs (planeMirrors hp hq h) = ((planeMirrors hp hq h).act cs).range ↔
      ¬(p = 2 ∧ q = 0) := by
  constructor
  · rintro H ⟨hp2, hq0⟩
    obtain ⟨φ, hφ, hne⟩ := exists_isometry_not_act cs hp2 hq0 h
    obtain ⟨g, hg⟩ := H.le hφ
    exact hne g hg.symm
  · refine fun hpq => isometries_eq_range cs fun φ hφ =>
      exists_eq_act_of_vertex cs (planeMirrors_isTame hp hq h) (plane_hasCells cs h)
        (plane_isRigid hp hq h) (fun h0 => hpq ⟨?_, h0⟩) hφ
    by_contra h2
    rw [h0, coeff_zero] at h
    have h3 : 1 ≤ coeff p := one_le_coeff (by
      rcases p with _ | _ | _ | p
      · exact Or.inl rfl
      · exact absurd rfl hp
      · exact absurd rfl h2
      · exact Or.inr (by omega))
    nlinarith

/-- **The regular tilings `{p, q}` and their symmetries**, for `p, q ≠ 1`, an infinite order being
written `0`. In each of the three cases the Coxeter group `W` acts with a triangle as a strict
fundamental domain, and the translates of a side of this triangle form a cell decomposition of the
space (`IsCellular`): the faces are homeomorphic to the plane and the edges to the line, every face
has `p` edges and every vertex is on `q` edges. The isometries of the space which preserve the
edges and the vertices are those of `W`, except for the symbol `{2, ∞}`, where there are more. -/
theorem exists_cellular_tiling :
    (IsSpherical p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) Sphere.S2,
      IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
        isometries cs S = (S.act cs).range) ∧
    (IsEuclidean p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) ℂ,
      IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
        (isometries cs S = (S.act cs).range ↔ ¬(p = 2 ∧ q = 0))) ∧
    (IsHyperbolic p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane,
      IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
        isometries cs S = (S.act cs).range) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := (isSpherical_iff_coeff hp hq).1 h
    exact ⟨_, (sphMirrors_isTame hp hq h').isChamberAction cs, sph_isCellular cs h',
      isometries_sph cs h'⟩
  · have h' := (isEuclidean_iff_coeff hp hq).1 h
    exact ⟨_, (planeMirrors_isTame hp hq h').isChamberAction cs, plane_isCellular cs h',
      isometries_plane cs h'⟩
  · have h' := (isHyperbolic_iff_coeff hp hq).1 h
    exact ⟨_, (hypMirrors_isTame hp hq h').isChamberAction cs, hyp_isCellular cs h',
      isometries_hyp cs h'⟩

/-- The isomorphism of the Coxeter group with the group of the isometries which preserve the tiling,
when the latter is the image of the former. -/
noncomputable def isometriesEquiv {X : Type*} [MetricSpace X]
    {S : MirrorSystem (schlafliMatrix hp hq) X} (hS : S.IsTame)
    (h : isometries cs S = (S.act cs).range) : W ≃* isometries cs S :=
  (MonoidHom.ofInjective (hS.injective cs)).trans (MulEquiv.subgroupCongr h.symm)

@[simp] theorem isometriesEquiv_apply {X : Type*} [MetricSpace X]
    {S : MirrorSystem (schlafliMatrix hp hq) X} (hS : S.IsTame)
    (h : isometries cs S = (S.act cs).range) (g : W) :
    (isometriesEquiv cs hS h g : X ≃ᵢ X) = S.act cs g := rfl

end LeanPool.RegularTilings
