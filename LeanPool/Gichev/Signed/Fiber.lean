/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Rank
public import LeanPool.Gichev.Signed.Perturb

/-!
# The signed lower bound from regular fibers

The data below separate the finite-dimensional part of the proof from
geometric questions about the existence of nearby simple fibers and the
local degree formula. In particular no sign, inertia or perturbed
positivity bound is a field of a regular fiber.
-/

@[expose] public section

open Finset Module Filter Topology
noncomputable section
namespace ForgetDB.Harmonics.Signed

variable {P A V : Type} [Fintype P] [DecidableEq P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A presentation of one nearby quotient by its simple real factors and
one complex factor per nonreal conjugate pair. The last field records
additivity of local degrees over the preimages in each disc. -/
structure RegularFiber (p : P → Point) (d : P → ℤ)
    (Q : Point → V → A) (B : Point → Point → A) (J : Point → ℝ) (ε : ℝ) where
  /-- The perturbation parameter, at distance less than `ε` from zero. -/
  u : Point
  close : dist u 0 < ε
  /-- The number of real factors in the regular fiber. -/
  nr : ℕ
  /-- The number of complex factors in the regular fiber, one per conjugate pair. -/
  nc : ℕ
  /-- The location in the affine plane of each simple real root. -/
  root : Fin nr → Point
  /-- The original center to which each nearby real root is assigned. -/
  parent : Fin nr → P
  near : ∀ i, dist (root i) (p (parent i)) < ε
  /-- The real linear identification of `A` with the product of real and complex factors. -/
  factors : A ≃ₗ[ℝ] Factors (Fin nr) (Fin nc)
  /-- The real linear evaluation of a test vector in each real factor before squaring. -/
  realValue : Fin nr → V →ₗ[ℝ] ℝ
  /-- The complex value of a test vector in each conjugate pair before squaring. -/
  complexValue : Fin nc → V →ₗ[ℝ] ℂ
  squares : ∀ a, factors (Q u a) =
    (fun i => (realValue i a) ^ 2, fun j => (complexValue j a) ^ 2)
  determinant : ∀ i, factors (B u (root i)) = (Pi.single i (J (root i)), 0)
  simple : ∀ i, J (root i) ≠ 0
  localDegree : ∀ j, d j = ∑ i ∈ univ.filter (fun i => parent i = j), sgn (J (root i))

/-- The algebraic signed estimate with explicit geometric hypotheses.
The increment to L and the regular fiber are selected inside the proof. -/
theorem signed_of_changing_fibers (n : ℕ) (p : P → Point) (d : P → ℤ)
    (L : A →ₗ[ℝ] ℝ) (Q : Point → V → A) (B : Point → Point → A)
    (hV : 2 * finrank ℝ V = n * (n + 1)) (hA : finrank ℝ A = n * n)
    (hc : Continuous (fun z : Point × V => Q z.1 z.2))
    (hs : ∀ u c a, Q u ((c : ℝ) • a) = c ^ 2 • Q u a)
    (hp : ∀ a, a ≠ 0 → 0 < L (Q 0 a))
    (hB : Continuous (fun z : Point × Point => B z.1 z.2))
    (hi : LinearIndependent ℝ (fun i => B 0 (p i)))
    (hf : ∀ ε > 0, ∃ J, Nonempty (RegularFiber p d Q B J ε)) :
    (n : ℤ) ≤ count (fun i => L (B 0 (p i))) d := by
  obtain ⟨L', hsign, hpos⟩ := perturb _ d L Q hi hc hs hp
  have hn (i : P) : L' (B 0 (p i)) ≠ 0 := by
    intro he
    have hh := hsign i
    rw [he] at hh
    exact assigned_ne _ _ (by simpa [sgn] using hh.symm)
  obtain ⟨δ, hδ, hstab⟩ := stable_signs p B L' hB hn
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hpos
  obtain ⟨J, ⟨D⟩⟩ := hf (min δ ρ) (lt_min hδ hρ)
  have he (i : Fin D.nr) : sgn (L' (B D.u (D.root i))) =
      assigned (L (B 0 (p (D.parent i)))) (d (D.parent i)) := by
    rw [hstab (D.parent i) D.u (D.root i) (lt_min_iff.mp D.close).1
      (lt_min_iff.mp (D.near i)).1, hsign]
  have hne (i : Fin D.nr) : L' (B D.u (D.root i)) ≠ 0 := by
    intro hz
    have hh := he i
    rw [hz] at hh
    exact assigned_ne _ _ (by simpa [sgn] using hh.symm)
  rw [← sum_by_cluster _ _ D.parent (fun i => J (D.root i))
    (fun i => L' (B D.u (D.root i))) D.simple he D.localDegree]
  exact inertia n D.factors D.realValue D.complexValue (Q D.u) (fun i => B D.u (D.root i))
    L' (fun i => J (D.root i)) hV hA D.squares D.determinant D.simple
    (hball (lt_min_iff.mp D.close).2) hne

theorem signed_of_regular_fibers (n : ℕ) (p : P → Point) (d : P → ℤ)
    (L : A →ₗ[ℝ] ℝ) (Q : Point → V → A) (B : Point → Point → A) (J : Point → ℝ)
    (hV : 2 * finrank ℝ V = n * (n + 1)) (hA : finrank ℝ A = n * n)
    (hc : Continuous (fun z : Point × V => Q z.1 z.2))
    (hs : ∀ u c a, Q u ((c : ℝ) • a) = c ^ 2 • Q u a)
    (hp : ∀ a, a ≠ 0 → 0 < L (Q 0 a))
    (hB : Continuous (fun z : Point × Point => B z.1 z.2))
    (hi : LinearIndependent ℝ (fun i => B 0 (p i)))
    (hf : ∀ ε > 0, Nonempty (RegularFiber p d Q B J ε)) :
    (n : ℤ) ≤ count (fun i => L (B 0 (p i))) d := by
  exact signed_of_changing_fibers n p d L Q B hV hA hc hs hp hB hi
    (fun ε hε => ⟨J, hf ε hε⟩)

end ForgetDB.Harmonics.Signed
