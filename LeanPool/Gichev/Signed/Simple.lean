/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Separator

/-! # Real factors from a simple complex fiber

The inputs are coordinates of n² distinct simple complex zeros arranged
in real points and conjugate pairs. Evaluation gives a linear equivalence
on any reduction whose kernel in degree 2n−2 lies in the ideal. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Module
open scoped ComplexConjugate

/-- Indices for real roots and for the two members of each complex conjugate pair. -/
abbrev RootIndex (r c : ℕ) := Fin r ⊕ Fin c × Bool

/-- The complex point indexed by a real root or a signed choice of a conjugate pair. -/
def rootAt {r c : ℕ} (x : Fin r → Point) (y : Fin c → CPoint) : RootIndex r c → CPoint :=
  Sum.elim (fun i => realPoint (x i)) (fun z => if z.2 then y z.1 else conjugate (y z.1))

/-- A list of `n²` distinct simple affine zeros split into real roots and conjugate pairs. -/
structure Simple (n : ℕ) (f g : Form) where
  /-- The number of real points in the list of simple zeros. -/
  nr : ℕ
  /-- The number of nonreal conjugate pairs in the list of simple zeros. -/
  nc : ℕ
  size : n * n = nr + 2 * nc
  /-- The indexed real roots in the affine chart. -/
  real : Fin nr → Point
  /-- One chosen complex root from each nonreal conjugate pair. -/
  pair : Fin nc → CPoint
  distinct : Function.Injective (rootAt real pair)
  simple : ∀ i, SimpleAt f g (rootAt real pair i)

namespace Simple

variable {n : ℕ} {f g : Form} (S : Simple n f g)

theorem at_real (i : Fin S.nr) :
    onChart f (S.real i) = 0 ∧ onChart g (S.real i) = 0 ∧ jacobian f g (S.real i) ≠ 0 := by
  have he : SimpleAt f g (realPoint (S.real i)) := S.simple (.inl i)
  simpa only [SimpleAt, atC_real, jacC_real, ne_eq, Complex.ofReal_eq_zero] using he

theorem at_pair (i : Fin S.nc) : SimpleAt f g (S.pair i) :=
  S.simple (.inr (i, true))

theorem real_injective : Function.Injective S.real := fun i j he =>
  Sum.inl.inj (S.distinct (a₁ := .inl i) (a₂ := .inl j) (congrArg realPoint he))

theorem pair_ne_real (i : Fin S.nc) (j : Fin S.nr) :
    S.pair i ≠ realPoint (S.real j) := by
  intro h
  have he := S.distinct (a₁ := .inr (i, true)) (a₂ := .inl j) h
  contradiction

/-- The product of value spaces at real roots and at one member of each conjugate pair. -/
abbrev Output := Factors (Fin S.nr) (Fin S.nc)

/-- Simultaneous evaluation at the real roots and the chosen complex representatives. -/
def values : Form →ₗ[ℝ] S.Output :=
  LinearMap.prod (LinearMap.pi fun i => (aeval (R := ℝ) (affine (S.real i))).toLinearMap)
    (LinearMap.pi fun j => (atC (S.pair j)).toLinearMap)

theorem values_apply (p : Form) :
    S.values p = (fun i => onChart p (S.real i), fun j => atC (S.pair j) p) := by
  apply Prod.ext
  · funext i
    change aeval (affine (S.real i)) p = _
    rw [aeval_eq_eval]
    rfl
  · rfl

theorem values_zero {p : Form} (hp : p ∈ Ideal.span ({f, g} : Set Form)) :
    S.values p = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
  rw [values_apply]
  apply Prod.ext
  · funext i
    have hz := S.at_real i
    simp only [onChart] at hz
    simp [onChart, hz.1, hz.2.1]
  · funext i
    simp [(S.at_pair i).1, (S.at_pair i).2.1]

theorem values_onto (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (v : S.Output) :
    ∃ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) ∧ S.values p = v := by
  let y : RootIndex S.nr S.nc → ℂ :=
    Sum.elim (fun i => (v.1 i : ℂ)) (fun z => if z.2 then v.2 z.1 else conj (v.2 z.1))
  obtain ⟨p, hp, he⟩ := complex_interpolate hf hg S.distinct S.simple y
  obtain ⟨a, ha, hh⟩ := real_part hp
  refine ⟨a, ha, ?_⟩
  rw [values_apply]
  apply Prod.ext
  · funext i
    have hz : conjugate (realPoint (S.real i)) = realPoint (S.real i) := by
      simp [realPoint, conjugate]
    apply Complex.ofReal_injective
    rw [← atC_real]
    exact hh _ _ (he (.inl i)) (by rw [hz, Complex.conj_ofReal]; exact he (.inl i))
  · funext i
    exact hh _ _ (he (.inr (i, true))) (he (.inr (i, false)))

theorem equivalence (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (r : Form →ₗ[ℝ] QuotientSpace n)
    (hr : ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → r p = 0 →
      p ∈ Ideal.span ({f, g} : Set Form)) :
    ∃ e : QuotientSpace n ≃ₗ[ℝ] S.Output, ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) →
      e (r p) = S.values p := by
  let i := (slice (n - 1 + (n - 1))).subtype
  obtain ⟨L, hL⟩ := factor_functional (r.comp i) (S.values.comp i)
    (fun p h => S.values_zero (hr _ p.property h))
  have hs : Function.Surjective L := by
    intro v
    obtain ⟨p, hp, he⟩ := S.values_onto hf hg v
    exact ⟨r p, (hL ⟨p, hp⟩).trans he⟩
  have hd : finrank ℝ (QuotientSpace n) = finrank ℝ S.Output := by
    rw [finrank_pi, Fintype.card_fin, finrank_prod, finrank_pi, finrank_pi_fintype]
    simpa [Complex.finrank_real_complex, Nat.mul_comm] using S.size
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs⟩, fun p hp => hL ⟨p, hp⟩⟩

theorem values_square (p : Form) :
    S.values (p ^ 2) = (fun i => (S.values p).1 i ^ 2, fun j => (S.values p).2 j ^ 2) := by
  simp only [values_apply, onChart, map_pow]

theorem values_det (i : Fin S.nr) (D : Rows n f g (S.real i)) :
    S.values D.det = (Pi.single i (jacobian f g (S.real i)), 0) := by
  rw [values_apply]
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j
      simp only [D.at_root, Pi.single_eq_same]
    · have he := D.at_other (S.real_injective.ne h) (S.at_real j).1 (S.at_real j).2.1
      simp only [he, Pi.single_eq_of_ne h]
  · funext j
    have hz := S.at_pair j
    have hx := congrArg (atC (S.pair j)) D.adjugate.1
    have hy := congrArg (atC (S.pair j)) D.adjugate.2
    simp only [map_mul, map_sub, hz.1, hz.2.1, mul_zero, sub_zero] at hx hy
    change atC (S.pair j) D.det = 0
    by_contra hn
    have h₁ := (mul_eq_zero.mp hx).resolve_right hn
    have h₂ := (mul_eq_zero.mp hy).resolve_right hn
    apply S.pair_ne_real j i
    exact Prod.ext (by simpa [atC, Division.pt, realPoint, sub_eq_zero] using h₁)
      (by simpa [atC, Division.pt, realPoint, sub_eq_zero] using h₂)

end Simple
end ForgetDB.Harmonics.Signed
