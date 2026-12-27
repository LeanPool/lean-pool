/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.ColourFull
public import LeanPool.LeeApex.Geometry.LeadEval
public import LeanPool.LeeApex.Geometry.CutTrace
public import LeanPool.LeeApex.Geometry.Bezout
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Three polynomial cuts with the same prescribed point on every cut. -/

@[expose] public section

noncomputable section
namespace Apex
open Thresholds Thresholds.Clean Thresholds.Colour Thresholds.Geo MvPolynomial

variable {K : Type} [Field K] {S T : ℕ}

private def center (b : Point K S 0) (a f : polyT K S 0 T) : polyT K S 0 T :=
  f - evaluation K (polyT K S 0 T) b f • a

variable (L : Type*) [Field L] [Algebra K L]

private def lifted (b : Point K S 0) (a : polyT K S 0 T) (_ : ℕ)
    (f : polyT K S 0 T) : Clean.Poly L S 0 :=
  map (algebraMap K L) (center b a f).val

private theorem lifted_degree (b : Point K S 0) (a : polyT K S 0 T) (i : ℕ)
    (f : polyT K S 0 T) : (lifted L b a i f).totalDegree ≤ T := by
  have hd := (mem_restrictTotalDegree _ _ _).mp (center b a f).property
  unfold lifted totalDegree
  rw [support_map_of_injective _ (algebraMap K L).injective]
  exact hd

private def pointFn (x : Point K S 0) : Fin S ⊕ Fin 0 → K := Sum.elim x.1 x.2

private theorem eval_full (x : Point K S 0) (f : polyT K S 0 T) :
    evaluation K (polyT K S 0 T) x f = eval (pointFn x) f.val :=
  polyEval_apply f.val x

variable [IsAlgClosed L]

private theorem rational_count (hT : 1 ≤ T) (b : Point K S 0) (a : polyT K S 0 T)
    (ha : ∀ y, evaluation K (polyT K S 0 T) y a = 1) (x : Fin S → ↥(polyT K S 0 T))
    (hf : (zeroLocus L (stage ⊥ (lifted L b a) x)).Finite) :
    {y | ∀ i, evaluation K (polyT K S 0 T) y (x i) =
      evaluation K (polyT K S 0 T) b (x i)}.ncard ≤ T ^ S := by
  rw [stage, sup_of_le_right bot_le] at hf
  have hb := Bezout.bezout_points (fun i : Fin S => lifted L b a i (x i)) (fun _ => T)
    (fun _ => hT) (fun i => lifted_degree L b a i (x i)) hf
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  let e := fun y : Point K S 0 => algebraMap K L ∘ pointFn y
  have he : Function.Injective e := by
    intro y z h
    have hc (i) : pointFn y i = pointFn z i := (algebraMap K L).injective (congrFun h i)
    exact Prod.ext (funext fun i => hc (.inl i)) (funext fun i => hc (.inr i))
  refine (Set.ncard_le_ncard_of_injOn e ?_ he.injOn hf).trans hb
  intro y hy
  rw [zeroLocus_span]
  rintro _ ⟨i, rfl⟩
  change aeval (e y) (lifted L b a i (x i)) = 0
  rw [aeval_eq_eval, lifted, eval_map, show e y = algebraMap K L ∘ pointFn y by rfl,
    ← eval₂_comp, ← eval_full, center, map_sub, map_smul, ha, smul_eq_mul, mul_one,
    hy i, sub_self, map_zero]

variable [Fintype K]

omit [IsAlgClosed L] in
/-- At a single cut, cover the centred event by one translate per field element. -/
private theorem centered_containment (b : Point K S 0) (a : polyT K S 0 T) (i : ℕ)
    {p : Ideal (Clean.Poly L S 0)} (h1 : indepOn p id 1) :
    prob {f | lifted L b a i f ∈ p} ≤ 1 / (Fintype.card K : ℝ) ^ T := by
  let : Finite (polyT K S 0 T) := Module.finite_of_finite K
  have hmem (c : Fin 1 → Fin S ⊕ Fin 0) (f : MvPolynomial (Fin 1) K)
      (h : f.totalDegree ≤ T) : rename (id ∘ c) f ∈ polyT K S 0 T :=
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_rename_le _ _).trans h)
  have hb := Geo.contains_bound (U := polyT K S 0 T) h1 hmem
  let E := {f : polyT K S 0 T | map (algebraMap K L) f.val ∈ p}
  let shift (c : K) := Equiv.subRight (c • a)
  refine (prob_many _ (fun c => (shift c) ⁻¹' E) ?_
    (fun c => (Geo.prob_equiv (shift c) E).trans_le hb)).trans ?_
  · intro f hf
    exact ⟨evaluation K (polyT K S 0 T) b f, hf⟩
  · have hq : 0 < (Fintype.card K : ℝ) := by positivity
    rw [Nat.card_eq_fintype_card, Nat.choose_one_right, Nat.add_comm 1 T,
      Real.rpow_neg hq.le, Real.rpow_natCast, pow_succ]
    exact le_of_eq (by field_simp)

private theorem centered_infinite (hT : 1 ≤ T) (b : Point K S 0) (a : polyT K S 0 T) :
    prob {x : Fin S → ↥(polyT K S 0 T) |
      ¬ (zeroLocus L (stage ⊥ (lifted L b a) x)).Finite} ≤
      (S : ℝ) * ((T : ℝ) ^ S * (1 / (Fintype.card K : ℝ) ^ T)) := by
  classical
  let : Finite (polyT K S 0 T) := Module.finite_of_finite K
  let : Fintype (polyT K S 0 T) := Fintype.ofFinite _
  refine Geo.finite_failure (A := fun _ => ↥(polyT K S 0 T)) (g := lifted L b a)
    (I := ⊥) (n := S) ?_ (by positivity) (by positivity) ?_ ?_
  · intro p _
    simpa using Geo.dim_le p
  · intro i hi y
    rw [stage, sup_of_le_right bot_le]
    have hb := Bezout.bezout_components (fun j : Fin i => lifted L b a j (y j))
      (fun _ => T) (fun _ => hT) (fun j => lifted_degree L b a j (y j))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    exact_mod_cast hb.trans (Nat.pow_le_pow_right hT hi.le)
  · intro i hi y p hp
    rw [stage, sup_of_le_right bot_le] at hp
    have hd := Geo.dimension_of_cuts (fun j : Fin i => lifted L b a j (y j)) hp
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_zero] at hd
    have hc : Geo.indepOn p id (Geo.dim p) := Geo.coords hp.1.1
    exact centered_containment L b a i
      (Geo.indepOn_shrink (show 1 ≤ Geo.dim p by omega) hc)

theorem centered_failure (K : Type) [Field K] [Fintype K] (b : Point K 3 0) :
    prob {f : Fin 3 → ↥(polyT K 3 0 15) | 3375 <
      {x | ∀ i, evaluation K (polyT K 3 0 15) x (f i) =
        evaluation K (polyT K 3 0 15) b (f i)}.ncard} ≤
      10125 / (Fintype.card K : ℝ) ^ 15 := by
  let : Finite (polyT K 3 0 15) := Module.finite_of_finite K
  obtain ⟨a, ha⟩ := full_one K 3 15
  refine (Geo.prob_mono ?_).trans
    ((centered_infinite (AlgebraicClosure K) (by decide) b a).trans_eq ?_)
  · exact fun x hx hf => hx.not_ge (rational_count (AlgebraicClosure K) (by decide) b a ha x hf)
  · push_cast
    ring

end Apex
end
