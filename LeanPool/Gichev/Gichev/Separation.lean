/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Cover

/-!
# Separating angular directions on a half circle
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

/-- Choose the positive or negative orientation of a signed parameter. -/
def side (b : Bool) (x : ℝ) : ℝ := if b then x else -x
/-- A unit direction at angle `t` or its antipode, according to the chosen side. -/
def arrow (b : Bool) (t : ℝ) : Point := (side b (cos t), side b (sin t))

theorem arrow_inj {a b : Bool} {t u : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) π) (hu : u ∈ Set.Ico (0 : ℝ) π)
    (he : arrow a t = arrow b u) : t = u ∧ a = b := by
  have hh : sin (t - u) = 0 := by
    rw [sin_sub]
    cases a <;> cases b <;>
      simp only [arrow, side, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, neg_inj] at he <;>
      (first | rw [he.1, he.2] | rw [← he.1, ← he.2]) <;> ring
  have heq := (sin_eq_zero_iff_of_lt_of_lt
    (by linarith [ht.1, hu.2] : -π < t - u) (by linarith [ht.2, hu.1])).mp hh
  have he' := sub_eq_zero.mp heq
  subst u
  refine ⟨rfl, ?_⟩
  have hz := sin_sq_add_cos_sq t
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [arrow, side, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
    have hc : cos t = 0 := by linarith [he.1]
    have hs : sin t = 0 := by linarith [he.2]
    simp [hc, hs] at hz

theorem ray_coords (z : Sphere) (s t : ℝ) :
    coords (axesRotation frames z (ray z s t).val) = polarPoint s t := by
  change coords (axesRotation frames z ((axesRotation frames z).symm
    (coords.symm (polarPoint s t)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, coords.apply_symm_apply]

theorem same_arrow {a b : Bool} {z : Sphere} {s t u : ℝ} (hs : sin s ≠ 0)
    (he : ray z (side a s) t = ray z (side b s) u) : arrow a t = arrow b u := by
  have hh := ray_coords z (side a s) t
  rw [he, ray_coords] at hh
  have h₀ := congrFun hh 0
  have h₁ := congrFun hh 1
  cases a <;> cases b <;> simp only [polarPoint, side, Bool.false_eq_true, ↓reduceIte,
    sin_neg, neg_mul, cos_neg, Fin.isValue, Matrix.cons_val_zero, neg_inj,
      mul_eq_mul_left_iff, hs, or_false, Matrix.cons_val_one, arrow, Prod.mk.injEq] at h₀ h₁ ⊢
  all_goals
    constructor <;> first | linarith | (apply mul_left_cancel₀ hs; linarith)

variable {z : Sphere}
/-- Follow one side of the nodal branch specified by a direction and a sign. -/
def halfArc (φ : Directions f z → ℝ → ℝ) (s : ℝ) (i : Directions f z × Bool) :=
  ray z (side i.2 s) (φ i.1 (side i.2 s))

theorem separation [Finite (Directions f z)] (φ : Directions f z → ℝ → ℝ)
    (hg : ∀ i, Graph (alongRay f z) i.val (φ i)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → Function.Injective (halfArc φ s) := by
  let V (i : Directions f z × Bool) (s : ℝ) := arrow i.2 (φ i.1 (side i.2 s))
  have hc (i) : ContinuousAt (V i) 0 := by
    rcases i with ⟨i, b⟩
    have h := (hg i).2.1.continuousAt
    have h' : ContinuousAt (fun s => φ i (-s)) 0 := by
      have hh : ContinuousAt (φ i) (- (0 : ℝ)) := by rwa [neg_zero]
      exact hh.comp (continuousAt_id.neg)
    cases b <;> simp only [arrow, side, Bool.false_eq_true, ↓reduceIte, V]
    · exact (continuous_cos.continuousAt.comp h').neg.prodMk
        (continuous_sin.continuousAt.comp h').neg
    · exact (continuous_cos.continuousAt.comp h).prodMk (continuous_sin.continuousAt.comp h)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, V i s = V j s → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    have hn : V i 0 - V j 0 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have hs (b : Bool) : side b 0 = 0 := by simp [side]
      unfold V at heq
      rw [hs, hs, (hg _).1, (hg _).1] at heq
      obtain ⟨h₁, h₂⟩ := arrow_inj i.1.property.1 j.1.property.1 heq
      exact hij (Prod.ext (Subtype.ext h₁) h₂)
    exact ((hc i |>.sub (hc j)).eventually_ne hn).mono
      fun _ hh h => False.elim (hh (sub_eq_zero.mpr h))
  filter_upwards [he, sin_ne] with s hs hsin hn i j hij
  exact hs i j (same_arrow (hsin hn) hij)

end ForgetDB.Harmonics.Signed.Gichev
