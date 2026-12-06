/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Rightmost-gap differentiation of observable words

The graded spaces allow each polynomial multiplication to lose integrability.
The hypotheses are a bounded transfer between successive grades, semigroup consistency,
and the single right generator derivative on the invariant polynomial core.
The observed scalar moment word is supplied on a small rectangle of nonnegative gaps.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace C173OperatorWords

/-- The right derivative uses only the germ at and to the right of the given time. -/
noncomputable def rightDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin f (Ici t) t

private theorem rightDeriv_eq_of_eqOn_Ici {f g : ℝ → ℝ} {t : ℝ}
    (h : EqOn f g (Ici t)) : rightDeriv f t = rightDeriv g t := by
  have h' : f =ᶠ[𝓝[Ici t] t] g := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h hu
  exact h'.derivWithin_eq_of_mem (self_mem_Ici (a := t))

/-- A finite right derivative can be computed from values on an arbitrarily small
half-open interval containing the evaluation point. -/
theorem rightDeriv_iterate_eqOn_Ico {f g : ℝ → ℝ} {δ : ℝ} (r : ℕ)
    (h : EqOn f g (Ico 0 δ)) :
    EqOn (rightDeriv^[r] f) (rightDeriv^[r] g) (Ico 0 δ) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro t ht
    rw [iterate_succ_apply', iterate_succ_apply']
    have hlt : Iio δ ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)
    have heq : (rightDeriv^[r] f) =ᶠ[𝓝[Ici t] t] (rightDeriv^[r] g) := by
      filter_upwards [self_mem_nhdsWithin, hlt] with u hu huδ
      exact ih ⟨ht.1.trans hu, huδ⟩
    exact heq.derivWithin_eq_of_mem (self_mem_Ici (a := t))

variable {Core : Type*} {E : ℕ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (embed : (i : ℕ) → Core → E i) (L : Core → Core)
    (P : (i : ℕ) → ℝ → E i →L[ℝ] E i)

variable
    (identity : ∀ i (v : E i), P i 0 v = v)
    (semigroup : ∀ i (t s : ℝ), 0 ≤ t → 0 ≤ s →
      ∀ v : E i, P i (t + s) v = P i t (P i s v))
    (generator : ∀ i p, HasDerivWithinAt
      (fun t : ℝ => P i t (embed i p)) (embed i (L p)) (Ici 0) 0)

include semigroup generator in
/-- The right derivative at zero on the core determines the right derivative after
any nonnegative time, even after applying a continuous scalar functional. -/
theorem hasRightDeriv_orbit (i : ℕ) (p : Core) (φ : E i →L[ℝ] ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => φ (P i s (embed i p)))
      (φ (P i t (embed i (L p)))) (Ici t) t := by
  have hshift : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Ici t) t :=
    ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
  have hcore : HasDerivWithinAt (fun s : ℝ => P i (s - t) (embed i p))
      (embed i (L p)) (Ici t) t := by
    simpa [Function.comp_def] using (generator i p).scomp_of_eq t hshift
      (fun _ hs => mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))) (by simp)
  have hmap : HasDerivWithinAt (fun s : ℝ => φ (P i t (P i (s - t) (embed i p))))
      (φ (P i t (embed i (L p)))) (Ici t) t := by
    simpa [Function.comp_def] using
      (((φ.comp (P i t)).hasFDerivAt).comp_hasFDerivWithinAt t
        hcore.hasFDerivWithinAt).hasDerivWithinAt
  apply hmap.congr_of_mem (fun s hs => ?_) self_mem_Ici
  rw [← semigroup i t (s - t) ht (sub_nonneg.mpr hs), add_comm t, sub_add_cancel]

include semigroup generator in
/-- Repeated right derivatives of a single gap insert repeated core generators. -/
theorem rightDeriv_iterate_orbit (i : ℕ) (r : ℕ) (p : Core) (φ : E i →L[ℝ] ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    (rightDeriv^[r] (fun s : ℝ => φ (P i s (embed i p)))) t =
      φ (P i t (embed i ((L^[r]) p))) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hEq : EqOn (rightDeriv^[r] (fun s : ℝ => φ (P i s (embed i p))))
        (fun s : ℝ => φ (P i s (embed i ((L^[r]) p)))) (Ici t) :=
      fun s hs => ih s (ht.trans hs)
    rw [rightDeriv_eq_of_eqOn_Ici hEq]
    exact (hasRightDeriv_orbit embed L P semigroup generator i ((L^[r]) p) φ t ht).derivWithin
      (uniqueDiffWithinAt_Ici t)

variable (multiply : (i : ℕ) → E (i + 1) →L[ℝ] E i)
    (multiplyCore : ℕ → Core → Core)

/-- The timed word, with gaps listed from left to right. Here the final core element
represents the rightmost observation power applied to the constant function one. -/
noncomputable def timedWord (i : ℕ) : List ℝ → Core → E i
  | [], p => embed i p
  | t :: ts, p => multiply i (P (i + 1) t (timedWord (i + 1) ts p))

/-- The resulting core word, with derivative orders listed from right to left. -/
def coreWord (i : ℕ) : List ℕ → Core → Core
  | [], p => p
  | r :: rs, p => coreWord i rs (multiplyCore (i + rs.length) ((L^[r]) p))

/-- Differentiate the rightmost remaining gap, set it to zero, and continue leftward. -/
noncomputable def rightWordDeriv : List ℕ → (List ℝ → ℝ) → List ℝ → ℝ
  | [], f, ts => f ts
  | r :: rs, f, ts => rightWordDeriv rs
      (fun us => (rightDeriv^[r] (fun t => f (us ++ [t]))) 0) ts

variable (mul_embed : ∀ i p, multiply i (embed (i + 1) p) = embed i (multiplyCore i p))

include identity semigroup generator mul_embed in
/-- Differentiate and remove one rightmost gap through any finite preceding timed word. -/
theorem rightDeriv_rightmost_gap (ts : List ℝ) (i r : ℕ) (p : Core) (φ : E i →L[ℝ] ℝ) :
    (rightDeriv^[r] (fun t => φ (timedWord embed P multiply i (ts ++ [t]) p))) 0 =
      φ (timedWord embed P multiply i ts (multiplyCore (i + ts.length) ((L^[r]) p))) := by
  induction ts generalizing i with
  | nil =>
    simpa [timedWord, identity, mul_embed] using
      rightDeriv_iterate_orbit embed L P semigroup generator
        (i + 1) r p (φ.comp (multiply i)) 0 le_rfl
  | cons t ts ih =>
    rw [show i + (t :: ts).length = i + 1 + ts.length by
      change i + (ts.length + 1) = i + 1 + ts.length
      rw [Nat.add_comm ts.length 1, Nat.add_assoc]]
    exact ih (i + 1) ((φ.comp (multiply i)).comp (P (i + 1) t))

include identity semigroup generator mul_embed in
/-- From the scalar moment function on a local rectangle, recover the observable core word
by the prescribed finite rightmost-gap differentiation. For a positive observation horizon
one can choose the rectangle so that the sum of all gaps is within the horizon. -/
theorem extract_coreWord {δ : ℝ} (hδ : 0 < δ) (rs : List ℕ) (i : ℕ) (p : Core)
    (φ : E i →L[ℝ] ℝ) (observed : List ℝ → ℝ)
    (hObs : ∀ ts : List ℝ, ts.length = rs.length → (∀ t ∈ ts, t ∈ Ico 0 δ) →
      observed ts = φ (timedWord embed P multiply i ts p)) :
    rightWordDeriv rs observed [] = φ (embed i (coreWord L multiplyCore i rs p)) := by
  induction rs generalizing p observed with
  | nil =>
    exact hObs [] rfl (by simp)
  | cons r rs ih =>
    rw [rightWordDeriv, coreWord]
    apply ih
    intro ts hlen hts
    have heq : EqOn (fun t => observed (ts ++ [t]))
        (fun t => φ (timedWord embed P multiply i (ts ++ [t]) p)) (Ico 0 δ) := by
      intro t ht
      apply hObs (ts ++ [t]) (by simp [hlen])
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hts u hu
      · simpa only [List.mem_singleton.mp hu] using ht
    rw [rightDeriv_iterate_eqOn_Ico r heq ⟨le_rfl, hδ⟩, ← hlen]
    exact rightDeriv_rightmost_gap embed L P identity semigroup generator multiply multiplyCore
      mul_embed ts i r p φ

end C173OperatorWords
