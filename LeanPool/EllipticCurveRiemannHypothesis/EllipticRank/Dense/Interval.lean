/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Cast

/-! # Endpoint and parity maps on finite index sets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth

variable {G : Scale} {n : ℕˢ}

/-- The inclusion of `HFin n` into `HFin (n+1)` preserving the value. -/
@[internal] def low (i : HFin n) : HFin (n+1) := ★(i.castSucc)
/-- The successor map from `HFin n` to `HFin (n+1)`. -/
@[internal] def high (i : HFin n) : HFin (n+1) := ★(i.succ)
/-- The element `0` of `HFin (n+1)`. -/
@[internal] def first (n : ℕˢ) : HFin (n+1) := ★(0)
/-- The largest element `n` of `HFin (n+1)`. -/
@[internal] def last (n : ℕˢ) : HFin (n+1) := ★(Fin.last n)

@[simp] lemma low_val (i : HFin n) : hval (low i) = hval i := by standardize; rfl
@[simp] lemma high_val (i : HFin n) : hval (high i) = hval i + 1 := by standardize; rfl

lemma sum_first [G.Small (HFin n)] [G.Small (HFin (n + 1))]
    (f : HFin (n + 1) → G.R) (lf : Legal f := by legal) :
    Scale.sum f = f (first n) + Scale.sum (fun i => f (high i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (high i)
  have eqn : hsum g = g (first n) + hsum a := by
    unfold a; standardize
    simp only [FMeasure.eval_count]
    convert! Fin.sum_univ_succ g
  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by legal) (fun i _ => ha i)
  rw [Scale.sum_res (by legal) h, Scale.sum_res (by legal) ha, eqn]
  rtrop only [ha',h (first n)]

lemma sum_last [G.Small (HFin n)] [G.Small (HFin (n + 1))]
    (f : HFin (n + 1) → G.R) (lf : Legal f := by legal) :
    Scale.sum f = f (last n) + Scale.sum (fun i => f (low i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (low i)
  have eqn : hsum g = g (last n) + hsum a := by
    unfold a; standardize
    simp only [FMeasure.eval_count]
    rw [add_comm (g _)]; convert! Fin.sum_univ_castSucc g
  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by legal) (fun i _ => ha i)
  rw [Scale.sum_res (by legal) h, Scale.sum_res (by legal) ha, eqn]
  rtrop only [ha',h (last n)]

/-- The image of `(i, 0)` in `HFin (n*2)` under `finProdFinEquiv`. -/
@[internal] def even (i : HFin n) : HFin (n*2) := ★(finProdFinEquiv (i,(0 : Fin 2)))
/-- The image of `(i, 1)` in `HFin (n*2)` under `finProdFinEquiv`. -/
@[internal] def odd (i : HFin n) : HFin (n*2) := ★(finProdFinEquiv (i,(1 : Fin 2)))

lemma even_val (i : HFin n) : hval (even i) = hval i * 2 := by standardize; simp [mul_comm]
lemma odd_val (i : HFin n) : hval (odd i) = hval i * 2 + 1 := by
    standardize; simp [add_comm,mul_comm]

lemma sum_two [G.Small (HFin n)] [G.Small (HFin (n * 2))]
    (f : HFin (n * 2) → G.R) (lf : Legal f := by legal) :
    Scale.sum f = Scale.sum (fun i => f (even i)) + Scale.sum (fun i => f (odd i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (even i)
  set b := fun i => g (odd i)
  have eqn : hsum g = hsum a + hsum b := by
    unfold a b
    standardize
    have e := (finProdFinEquiv (n:=2)).sum_comp g
    simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib] at e
    simp only [FMeasure.eval_count]
    convert! e.symm
  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by legal) (fun i _ => ha i)
  have hb : ∀ i, G.Mod (b i) := fun i => h _
  have hb' : G.Mod (hsum b) := heval_mod _ (by legal) (fun i _ => hb i)
  rw [Scale.sum_res (by legal) h, Scale.sum_res (by legal) ha, Scale.sum_res (by legal) hb, eqn]
  rtrop only [ha',hb']

/-- Uniform measure across shapes for a pair transition.
Row-side gains `i`, column-side gains `n-1-i`. -/
lemma urn [G.Small (HFin n)] [G.Small (HFin (n + 1))]
    (f : HFin (n + 1) → G.R) (fn : ∀ i, 0 ≤ f i)
    (g : HFin n → G.R) (u v : G.R) (un : 0 ≤ u)
    (step : ∀ i, u * (G.res (hval i) * f (high i) +
      (G.res n - 1 - G.res (hval i)) * f (low i)) ≤ v * g i)
    (lf : Legal f := by legal) (lg : Legal g := by legal) :
    u * ((G.res n - 2) * Scale.sum f) ≤ v * Scale.sum g := by
  have mn : G.Mod n := by simpa using G.small_mod (HFin n)
  have mh {m : ℕˢ} (hm : G.Mod m) (i : HFin m) : G.Mod (hval i) := by
    have h : (hval i : ℝˢ) < m := by standardize; exact_mod_cast i.isLt
    trop
  let x (i : HFin (n+1)) := G.res (hval i)
  have lx : Legal x := Scale.legal_res_of_mod (by legal) (mh (by push_cast; trop))
  let p i := (x i - 1) * f i
  let q i := (G.res n - 1 - x i) * f i
  have lp : Legal p := by unfold p; legal
  have lq : Legal q := by unfold q; legal
  have p₀ : p (first n) ≤ 0 := by
    unfold p x
    rw [show hval (first n) = 0 by standardize; rfl]
    simpa using fn (first n)
  have q₀ : q (last n) ≤ 0 := by
    unfold q x
    rw [show hval (last n) = n by standardize; rfl]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only) (fn _)
  have eqn : (G.res n - 2) * Scale.sum f = Scale.sum p + Scale.sum q := by
    rw [← Scale.sum_mul _ lf,←Scale.sum_add lp lq]
    congr 1
    funext i
    unfold p q
    ring
  rw [eqn, sum_first p, sum_last q]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_of_nonpos_left p₀)
    (add_le_of_nonpos_left q₀)) un).trans ?_
  rw [←Scale.sum_add,←Scale.sum_mul,←Scale.sum_mul _ lg]
  · refine Scale.sum_mono (by legal) (by legal) (fun i => ?_)
    have h : x (high i) - 1 = G.res (hval i) := by
      unfold x
      rw [high_val]
      push_cast
      rtrop only [mh mn i]
    unfold p q
    rw [h]
    unfold x
    rw [low_val]
    exact step i
  all_goals legal

end OAI.NumberTheory.RankCircuits.NSA.Dense
