/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13PeriodConjugation
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Ring

/-! # Native Fin13 Basis Period

Support for the physical clock synchronization theorem. -/

open Complex Matrix Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace C179Analytic

/-- Subtract the already checked flipped period from its reference period
and orient the resulting native based loop. Its only nonzero log period is
the selected coordinate's 4πi. This is not a statement of log independence. -/
public theorem native_B1_fin13_basis_period
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) (i : Fin 13)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (hm : ∀ j l, v.re ≠ (((k j)⁻¹ • u).re + ((k l)⁻¹ • u).re) / 2)
    (hp : Function.Injective (fun j => (k j)⁻¹ • u))
    (s ℓ : Fin 13 → ℂ)
    (hs : ∀ j, s j ^ 2 = (b1NativeHeightCosh v.re ((k j)⁻¹ • u) (v.im : ℂ)) ^ 2 - 1)
    (hℓ : ∀ j, exp (ℓ j) = b1NativeHeightCosh v.re ((k j)⁻¹ • u) (v.im : ℂ) + s j) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let H (j : Fin 13) (z : ℂ) := b1NativeHeightCosh v.re (p j) z
    let R (j : Fin 13) (z : ℂ) := H j z ^ 2 - 1
    let t₀ : ℂ := (v.im : ℂ)
    ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧ ∃ W L : Fin 13 → C(I, ℂ),
      (∀ j, W j 0 = s j ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t := by
  intro p site center hi lo F H R t₀
  let Mon (d : Fin 13 → ℂ) : Prop :=
    ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧ ∃ W L : Fin 13 → C(I, ℂ),
      (∀ j, W j 0 = s j ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧ L j 1 - L j 0 = d j) ∧
      ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t
  let D : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let basis (j : Fin 13) : ℂ := if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0
  change Mon basis
  have hPair := native_B1_fin13_conjugate_one_period_coordinate Γ u v k i ha hm hp s ℓ hs hℓ
  change ∃ d : Fin 13 → ℂ, (∀ j, d j = D ∨ d j = -D) ∧
    Mon d ∧ Mon (fun j => if j = i then -d j else d j) at hPair
  obtain ⟨d, hd, hReference, hConjugate⟩ := hPair
  let f (j : Fin 13) := if j = i then -d j else d j
  have exp_period {a : Fin 13 → ℂ} (ha : Mon a) (j : Fin 13) : exp (a j) = 1 := by
    obtain ⟨P, _, W, L, hEnds, hVal⟩ := ha
    have h0 := (hVal j 0).2.2
    have h1 := (hVal j 1).2.2
    rw [P.source, (hEnds j).1] at h0
    rw [P.target, (hEnds j).2.1] at h1
    rw [← (hEnds j).2.2.2, exp_sub, h1, ← h0, div_self (exp_ne_zero _)]
  let Cset : Set (ℂ × ((Fin 13 → ℂ) × (Fin 13 → ℂ))) :=
    {a | a.1 ∉ F ∧ ∀ j, a.2.1 j ≠ 0 ∧ a.2.1 j ^ 2 = R j a.1 ∧ exp (a.2.2 j) = H j a.1 + a.2.1 j}
  have shifted {inc : Fin 13 → ℂ} (hinc : Mon inc) (offset : Fin 13 → ℂ)
      (hoff : ∀ j, exp (offset j) = 1) :
      JoinedIn Cset (t₀, s, fun j => ℓ j + offset j)
        (t₀, s, fun j => ℓ j + inc j + offset j) := by
    obtain ⟨P, hP, W, L, hEnds, hVal⟩ := hinc
    let g (t : I) := (P t, (fun j => W j t), fun j => L j t + offset j)
    have hg : Continuous g := P.continuous.prodMk
      ((continuous_pi (fun j => (W j).continuous)).prodMk
        (continuous_pi (fun j => (L j).continuous.add continuous_const)))
    refine ⟨⟨⟨g, hg⟩, ?_, ?_⟩, ?_⟩
    · exact Prod.ext P.source (Prod.ext (funext (fun j => (hEnds j).1))
        (funext (fun j => congrArg (fun y => y + offset j) (hEnds j).2.2.1)))
    · have hEnd (j : Fin 13) : L j 1 = ℓ j + inc j := by
        rw [add_comm, ← (hEnds j).2.2.1]
        exact sub_eq_iff_eq_add.mp (hEnds j).2.2.2
      exact Prod.ext P.target (Prod.ext (funext (fun j => (hEnds j).2.1))
        (funext (fun j => congrArg (fun y => y + offset j) (hEnd j))))
    · intro t
      refine ⟨hP t, fun j => ⟨(hVal j t).1, (hVal j t).2.1, ?_⟩⟩
      change exp (L j t + offset j) = H j (P t) + W j t
      rw [exp_add, hoff, mul_one]
      exact (hVal j t).2.2
  have minus {a b : Fin 13 → ℂ} (ha : Mon a) (hb : Mon b) : Mon (fun j => a j - b j) := by
    let off (j : Fin 13) := a j - b j
    have ha' : JoinedIn Cset (t₀, s, ℓ) (t₀, s, fun j => ℓ j + a j) := by
      simpa only [add_zero] using shifted ha (fun _ => 0) (fun _ => exp_zero)
    have hoff (j : Fin 13) : exp (off j) = 1 := by
      unfold off
      rw [exp_sub, exp_period ha, exp_period hb, div_one]
    have hBack := (shifted hb off hoff).symm
    have he : (fun j => ℓ j + b j + off j) = fun j => ℓ j + a j := by
      funext j; unfold off; ring
    rw [he] at hBack
    have hJoin := ha'.trans hBack
    let J := hJoin.somePath
    have hJ := hJoin.somePath_mem
    let P : Path t₀ t₀ := J.map continuous_fst
    let W (j : Fin 13) : C(I, ℂ) :=
      ⟨fun t => (J t).2.1 j, (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
        J.continuous))⟩
    let L (j : Fin 13) : C(I, ℂ) :=
      ⟨fun t => (J t).2.2 j, (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
        J.continuous))⟩
    refine ⟨P, fun t => (hJ t).1, W, L, ?_, fun j t => (hJ t).2 j⟩
    intro j
    have hW0 : W j 0 = s j := congrArg (fun q => q.2.1 j) J.source
    have hW1 : W j 1 = s j := congrArg (fun q => q.2.1 j) J.target
    have hL0 : L j 0 = ℓ j := congrArg (fun q => q.2.2 j) J.source
    have hL1 : L j 1 = ℓ j + (a j - b j) := congrArg (fun q => q.2.2 j) J.target
    refine ⟨hW0, hW1, hL0, ?_⟩
    rw [hL0, hL1]
    ring
  rcases hd i with hpos | hneg
  · have he : (fun j => d j - f j) = basis := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [f, basis, ite_true]
        rw [hpos]
        unfold D
        ring
      · simp [f, basis, hj]
    exact he ▸ minus hReference hConjugate
  · have he : (fun j => f j - d j) = basis := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [f, basis, ite_true]
        rw [hneg]
        unfold D
        ring
      · simp [f, basis, hj]
    exact he ▸ minus hConjugate hReference

end C179Analytic
