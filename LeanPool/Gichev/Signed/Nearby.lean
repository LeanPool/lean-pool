/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Simple

/-! # The lower bound from nearby simple zeros

Only the geometry of the perturbed zeros enters here. Their evaluation
factors, determinant evaluations and the full moving interpolation are
constructed in the proof. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Module Filter Topology

variable {P : Type} [Fintype P] [DecidableEq P]
    {n : ℕ} {f g F G : Form} {D : Chart P n f g}

/-- Arbitrarily small deformations admit simple roots whose real members cluster at the chart
centers and recover each local degree by summing Jacobian signs. -/
def Nearby (D : Chart P n f g) (F G : Form) : Prop :=
  ∀ ε > 0, ∃ t : ℝ, |t| < ε ∧
    ∃ (S : Simple n (deformation f F t) (deformation g G t)) (parent : Fin S.nr → P),
      (∀ i, dist (S.real i) (D.center (parent i)) < ε) ∧
      ∀ j, D.degree j = ∑ i ∈ univ.filter (fun i => parent i = j),
        sgn (jacobian (deformation f F t) (deformation g G t) (S.real i))

omit [Fintype P] in
theorem Simple.regular (R : Interpolation D) (u : Point) {ε : ℝ} (hu : dist u 0 < ε)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (S : Simple n F G)
    (hk : ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → R.reduce u p = 0 →
      p ∈ Ideal.span ({F, G} : Set Form))
    (hB : ∀ p, onChart F p = 0 → onChart G p = 0 →
      ∃ E : Rows n F G p, R.B u p = R.reduce u E.det)
    (parent : Fin S.nr → P) (hnear : ∀ i, dist (S.real i) (D.center (parent i)) < ε)
    (hd : ∀ j, D.degree j = ∑ i ∈ univ.filter (fun i => parent i = j),
      sgn (jacobian F G (S.real i))) :
    Nonempty (RegularFiber D.center D.degree R.square R.B (jacobian F G) ε) := by
  obtain ⟨e, he⟩ := S.equivalence hF hG _ hk
  let L := S.values.comp R.test
  let A (i : Fin S.nr) := (LinearMap.proj i).comp
    ((LinearMap.fst ℝ (Fin S.nr → ℝ) (Fin S.nc → ℂ)).comp L)
  let B (i : Fin S.nc) := (LinearMap.proj i).comp
    ((LinearMap.snd ℝ (Fin S.nr → ℝ) (Fin S.nc → ℂ)).comp L)
  refine ⟨⟨u, hu, S.nr, S.nc, S.real, parent, hnear, e, A, B, ?_, ?_,
    fun i => (S.at_real i).2.2, hd⟩⟩
  · intro a
    have hh : ((R.test a) ^ 2).IsHomogeneous (n - 1 + (n - 1)) := by
      rw [sq]; exact (R.test_degree _).mul (R.test_degree _)
    rw [Interpolation.square, he _ hh]
    exact S.values_square _
  · intro i
    obtain ⟨E, hE⟩ := hB _ (S.at_real i).1 (S.at_real i).2.1
    rw [hE, he _ E.homogeneous]
    exact S.values_det i _

theorem Nearby.lower (h : Nearby D F G) (hn : 0 < n) (hf : Harmonic n f)
    (hg : Harmonic n g) (hinf : NoRealInfinity f g)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) :
    (n : ℤ) ≤ count D.moment D.degree := by
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ (D.liftEquiv hf.1 hg.1 hinf)
  obtain ⟨R, hR⟩ := interpolation_exists D hn hf hg hF hG
  apply R.lower_changing hn hf hg hinf
  intro ε hε
  obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.mp hR
  obtain ⟨t, ht, S, parent, hnear, hd⟩ := h (min δ ε) (lt_min hδ hε)
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp ht
  obtain ⟨hk, hB⟩ := hr (y := t) (by rwa [Real.dist_eq, sub_zero])
  have hu : dist (t, (0 : ℝ)) 0 < ε := by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, norm_zero,
      max_eq_left (abs_nonneg _)]
    exact htε
  exact ⟨_, S.regular R _ hu (deformation_degree hf.1 hF t)
    (deformation_degree hg.1 hG t) (fun p hp => (hk p hp).mp) hB parent
      (fun i => (lt_min_iff.mp (hnear i)).2) hd⟩

end ForgetDB.Harmonics.Signed
