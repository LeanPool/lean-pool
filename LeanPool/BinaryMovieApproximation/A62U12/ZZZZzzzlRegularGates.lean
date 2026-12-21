/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzkRegularRival

/-! Supports the binary-movie formalization, beginning with `entrance_survives`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
theorem entrance_survives (i : B) (t : ℝ) (ht : 0 ≤ t) :
    P.a i≤ageRow P t i*Real.exp (t*loss P i) := by
  let f:=fun t => ageRow P t i*Real.exp (t*loss P i)
  let d:=fun t => (∑ j,ageRow P t j*P.q j i)*Real.exp (t*loss P i)
  have hf (s : ℝ) : HasDerivAt f (d s) s := by
    convert (age_forward P s i).mul (((hasDerivAt_id s).mul_const
      (loss P i)).exp) using 1 <;> try rfl
    simp [d,id_eq];ring
  have m: MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt)
    (fun s hs => mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (age_nonneg P s
      (interior_subset hs) j) (P.q0 ..)) (Real.exp_pos _).le)
  simpa [f,age_initial] using m (show (0:ℝ)∈Ici 0 from show
    (0:ℝ)≤0 by rfl) (show t∈Ici 0 from ht) ht
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
/-- Palm passage after smoothing both the rival’s rates and its entrance selection weights. -/
def wetPass (s : ℝ) := palmPass (smoothRival C s) b (fun j i => wet s (g j i))
    (fun j i => wet_bounds s _ (hg j i))
theorem wet_entrance {s : ℝ} (hs : 0 < s) (o : X) (ho : b o = false) (i : Inside b) :
    0<(wetPass C b g hg s).a i := by
  have diff : o≠(i:X) := by intro h;have e:=i.property;rw [←h,ho] at e;contradiction
  have hrate:=smooth_rate_positive C hs diff
  let w:=fun j : X => (if b j then 0 else flux (smoothRival C s) j i)*wet s (g j i)
  change 0<∑ j,w j
  have pos : 0<w o:=by simpa [w,ho,flux] using mul_pos (mul_pos ((smoothRival C
      s).positive o) hrate) (wet_pos hs (hg o i).1)
  have nn (j : X) : 0≤w j := by
    unfold w;apply mul_nonneg _ (wet_bounds s _ (hg j i)).1
    split <;> first
      | exact le_rfl
      | exact mul_nonneg ((smoothRival C s).positive _).le
          ((smoothRival C s).nonneg ..)
  exact pos.trans_le (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ o))
theorem wet_live {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (o : X) (ho : b o = false) (i : Inside b) :
    0<ageRow (wetPass C b g hg s) t i := by
  have h:=(wet_entrance C b g hg hs o ho i).trans_le (entrance_survives (wetPass C b g hg s) i t ht)
  exact pos_of_mul_pos_left h (Real.exp_pos _).le
theorem wet_success {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (o : X) (ho : b o = false) (i : Inside b)
    (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1) :
    0<successDensity (wetPass C b g hg s) (fun i e => wet s (a i e)) t := by
  let P:=wetPass C b g hg s
  let f (j : Inside b) (e : X):=ageRow P t j*P.out j e*wet s (a j e)
  have nn (j : Inside b) (e : X) : 0≤f j e:=mul_nonneg (mul_nonneg (age_nonneg P _ ht _)
    (P.out0 ..)) (wet_bounds s _ (ha ..)).1
  have diff : (i:X)≠o := by intro h;have e:=i.property;rw [h,ho] at e;contradiction
  have out : P.out i o=(smoothRival C s).rate i o := by change (if b o then 0 else _)=_;simp [ho]
  have pos : 0<f i o:=by dsimp [f];rw [out];exact mul_pos (mul_pos (wet_live C b
      g hg hs ht o ho i) (smooth_rate_positive C hs diff)) (wet_pos hs (ha i o).1)
  exact (pos.trans_le (Finset.single_le_sum (fun j _ => nn i j) (Finset.mem_univ o))).trans_le
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun e _ => nn j e) (Finset.mem_univ i))
end A62U12.Ideal
