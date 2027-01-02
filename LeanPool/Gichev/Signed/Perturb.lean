/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Signs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Perturb the functional before splitting the roots

We use simultaneous eigenvectors to separate the determinant classes,
extend their prescribed increments to a linear functional, and prove
persistence of positivity on a compact unit sphere.
-/

@[expose] public section

open Finset Module Filter Topology
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- The real affine plane used for centers and perturbation parameters. -/
abbrev Point := ℝ × ℝ

variable {P A V : Type} [Fintype P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [Fintype P] in
/-- A real linear projection separating any fixed finite set of points. -/
theorem separating_projection [Finite P] (p : P → Point) (hi : Function.Injective p) :
    ∃ t : ℝ, Function.Injective fun i => (p i).1 + t * (p i).2 := by
  let := Fintype.ofFinite P
  classical
  let bad (ij : P × P) := ((p ij.1).1 - (p ij.2).1) / ((p ij.2).2 - (p ij.1).2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (univ.image bad)
  refine ⟨t, fun i j he => ?_⟩
  dsimp at he
  by_cases hy : (p j).2 = (p i).2
  · rw [hy] at he
    exact hi (Prod.ext (add_right_cancel he) hy.symm)
  · exfalso
    apply ht
    apply mem_image.mpr
    refine ⟨(i, j), mem_univ _, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by rw [mul_sub]; linarith)

omit [Fintype P] in
omit [FiniteDimensional ℝ A] in
theorem independent_classes [Finite P] (p : P → Point) (hi : Function.Injective p)
    (X Y : A →ₗ[ℝ] A) (B : P → A) (hb : ∀ i, B i ≠ 0)
    (hx : ∀ i, X (B i) = (p i).1 • B i)
    (hy : ∀ i, Y (B i) = (p i).2 • B i) : LinearIndependent ℝ B := by
  obtain ⟨t, ht⟩ := separating_projection p hi
  apply Module.End.eigenvectors_linearIndependent' (X + t • Y) _ ht
  intro i
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [hx, hy, add_smul, mul_smul]), hb i⟩

omit [Fintype P] [FiniteDimensional ℝ A] in
theorem prescribe {B : P → A} (hi : LinearIndependent ℝ B) (v : P → ℝ) :
    ∃ D : A →ₗ[ℝ] ℝ, ∀ i, D (B i) = v i := by
  let b := Basis.span hi
  obtain ⟨D, hD⟩ := (b.constr ℝ v).exists_extend
  refine ⟨D, fun i => ?_⟩
  have he := DFunLike.congr_fun hD (b i)
  rw [Basis.constr_basis] at he
  simpa only [b, Basis.span_apply, LinearMap.comp_apply, Submodule.subtype_apply] using he

/-- Stability for a jointly continuous, homogeneous family of quadratic
functions. Only the original form is assumed positive. -/
theorem stable_positive {T : Type} [TopologicalSpace T] (t : T) (F : T → V → ℝ)
    (hc : Continuous (fun z : T × V => F z.1 z.2))
    (hs : ∀ a c x, F a (c • x) = c ^ 2 * F a x)
    (hp : ∀ x, x ≠ 0 → 0 < F t x) :
    ∀ᶠ a in 𝓝 t, ∀ x, x ≠ 0 → 0 < F a x := by
  have h : ({t} : Set T) ×ˢ Metric.sphere (0 : V) 1 ⊆
      {z : T × V | 0 < F z.1 z.2} := by
    rintro ⟨a, x⟩ ⟨ha, hx⟩
    change a = t at ha
    subst a
    apply hp
    intro he
    change x = 0 at he
    simp [he] at hx
  obtain ⟨U, W, hU, _, ht, hw, hprod⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const hc) h
  filter_upwards [hU.mem_nhds (ht (Set.mem_singleton t))] with a ha
  intro x hx
  have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : 0 < F a (‖x‖⁻¹ • x) := hprod (a := (a, ‖x‖⁻¹ • x)) ⟨ha, hw hm⟩
  rw [hs] at he
  exact pos_of_mul_pos_right he (sq_nonneg _)

/-- A unit correction with the assigned sign at a zero moment, and zero at other moments. -/
def increment (ω : ℝ) (d : ℤ) : ℝ :=
  if ω = 0 then (if d < 0 then 1 else -1) else 0

theorem sgn_perturbed (ω : ℝ) (d : ℤ) {t : ℝ} (ht : 0 < t) :
    sgn (ω + t * increment ω d) = assigned ω d := by
  by_cases hw : ω = 0
  · by_cases hd : d < 0 <;> simp [hw, increment, assigned, hd, sgn, ht, ht.not_gt]
  · simp [increment, assigned, hw]

omit [Fintype P] in
/-- First choose a positive perturbation, and only then a neighborhood
of the original constants in which the same functional works. -/
theorem perturb (B : P → A) (d : P → ℤ) (L : A →ₗ[ℝ] ℝ)
    (Q : Point → V → A) (hi : LinearIndependent ℝ B)
    (hc : Continuous (fun z : Point × V => Q z.1 z.2))
    (hs : ∀ u c a, Q u ((c : ℝ) • a) = c ^ 2 • Q u a)
    (hp : ∀ a, a ≠ 0 → 0 < L (Q 0 a)) :
    ∃ L' : A →ₗ[ℝ] ℝ, (∀ p, sgn (L' (B p)) = assigned (L (B p)) (d p)) ∧
      ∀ᶠ u in 𝓝 (0 : Point), ∀ a, a ≠ 0 → 0 < L' (Q u a) := by
  obtain ⟨D, hD⟩ := prescribe hi (fun p => increment (L (B p)) (d p))
  let F (z : ℝ × Point) (a : V) := L (Q z.2 a) + z.1 * D (Q z.2 a)
  have hc' : Continuous (fun z : (ℝ × Point) × V => F z.1 z.2) := by
    have hu : Continuous (fun z : (ℝ × Point) × V => Q z.1.2 z.2) :=
      hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (L.continuous_of_finiteDimensional.comp hu).add
      ((continuous_fst.comp continuous_fst).mul (D.continuous_of_finiteDimensional.comp hu))
  have hs' (z : ℝ × Point) (c : ℝ) (a : V) : F z (c • a) = c ^ 2 * F z a := by
    simp only [F, hs, map_smul, smul_eq_mul]
    ring
  have hp' : ∀ a, a ≠ 0 → 0 < F (0, 0) a := by simpa [F] using hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (stable_positive (0, 0) F hc' hs' hp')
  let t := ε / 2
  have ht : 0 < t := by unfold t; linarith
  refine ⟨L + t • D, ?_, ?_⟩
  · intro p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hD, smul_eq_mul]
    exact sgn_perturbed _ _ ht
  · apply Metric.eventually_nhds_iff.mpr
    refine ⟨ε, hε, fun u hu => hball (y := (t, u)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ⟨by unfold t; linarith, hu⟩

theorem sgn_locally {X : Type} [TopologicalSpace X] {f : X → ℝ} {a : X}
    (hc : Continuous f) (hn : f a ≠ 0) : ∀ᶠ x in 𝓝 a, sgn (f x) = sgn (f a) := by
  rcases hn.lt_or_gt with h | h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with x hx
    simp [sgn, hx, hx.not_gt, h, h.not_gt]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with x hx
    simp [sgn, hx, h]

omit [Fintype P] in
/-- One common radius works simultaneously for the finitely many old
zeros, and for all new real roots within that radius. -/
theorem stable_signs [Finite P] (p : P → Point) (B : Point → Point → A) (L' : A →ₗ[ℝ] ℝ)
    (hc : Continuous (fun z : Point × Point => B z.1 z.2))
    (hne : ∀ i, L' (B 0 (p i)) ≠ 0) :
    ∃ ε > 0, ∀ i u x, dist u 0 < ε → dist x (p i) < ε →
      sgn (L' (B u x)) = sgn (L' (B 0 (p i))) := by
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i u x, dist u 0 < ε → dist x (p i) < ε →
      sgn (L' (B u x)) = sgn (L' (B 0 (p i))) := by
    apply eventually_all.mpr
    intro i
    have hh := sgn_locally (a := (0, p i)) (L'.continuous_of_finiteDimensional.comp hc) (hne i)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hh
    filter_upwards [gt_mem_nhds hδ] with ε hε
    intro u x hu hx
    exact hball (y := (u, x)) (by rw [Prod.dist_eq]; exact max_lt (hu.trans hε) (hx.trans hε))
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and (eventually_nhdsWithin_of_eventually_nhds he)).exists

end ForgetDB.Harmonics.Signed
