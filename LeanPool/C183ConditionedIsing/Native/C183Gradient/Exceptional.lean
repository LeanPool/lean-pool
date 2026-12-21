/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Influence
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Bernoulli

/-! Exceptional-disorder estimate for the actual inverse gradient under
a supplied local envelope on the pressure-difference density. Product
marginals may be nonidentical, including biased/striped marks. The
native short-gas localization supplying the envelope is separate. -/

@[expose] public section

noncomputable section
namespace C183Gradient
variable {L : ℕ} [NeZero L]

open Classical Finset unitInterval in
/-- A finite enumeration of the torus sites. -/
def gridIndex (L : ℕ) [NeZero L] : Site L ≃ Fin (Fintype.card (Site L)) :=
  Fintype.equivFin _

open Classical Finset unitInterval in
/-- A Boolean word reindexed as a mark at each torus site. -/
def gridWord (a : Fin (Fintype.card (Site L)) → Bool) : Site L→Bool :=
  a ∘ gridIndex L

open Classical Finset unitInterval in
/-- Site-dependent Bernoulli probabilities reindexed by the site enumeration. -/
def gridBias (p : Site L → I) : Fin (Fintype.card (Site L))→I :=
  p ∘ (gridIndex L).symm

open Classical Finset unitInterval in
/-- The expectation of a mark observable under the independent site biases. -/
def gridExpectation (p : Site L → I) (f : (Site L → Bool) → ℝ) : ℝ :=
  bitExpect _ (gridBias p) (fun a=>f (gridWord a))

open Classical Finset unitInterval in
/-- The probability of a grid event under the independent site biases. -/
def gridEvent (p : Site L → I) (P : (Site L → Bool) → Prop) : ℝ :=
  gridExpectation p (fun a=>if P a then 1 else 0)

open Classical Finset unitInterval in
theorem gridWord_update (a : Fin (Fintype.card (Site L)) → Bool)
    (i : Fin (Fintype.card (Site L))) (b : Bool) :
    gridWord (Function.update a i b)=Function.update (gridWord a) ((gridIndex L).symm i) b := by
  funext x
  by_cases h : x=(gridIndex L).symm i
  · subst x
    simp [gridWord,Function.comp_def]
  · have h' : gridIndex L x≠i := fun e=>h ((gridIndex L).eq_symm_apply.mpr e)
    simp [gridWord,Function.comp_def,Function.update_of_ne h,Function.update_of_ne h']

open Classical Finset unitInterval in
theorem grid_card : Fintype.card (Site L)=L^2 := by
  simp [Site,Fintype.card_prod,ZMod.card,pow_two]

open Classical Finset unitInterval in
theorem grid_binary_tail (p : Site L → I) (F : (Site L → Bool) → ℝ) (c : Site L → ℝ)
    {z M : ℝ} (z0 : 0 ≤ z) (M0 : 0 < M) (hM : (∑ i, c i ^ 2) ≤ M)
    (h : ∀ (i : Site L) (a : Site L → Bool),
      |F (Function.update a i true) - F (Function.update a i false)| ≤ c i) :
    gridEvent p (fun a=>z≤|F a-gridExpectation p F|)≤2*Real.exp (-2*z^2/M) := by
  have m : (∑ i : Fin (Fintype.card (Site L)),(c ((gridIndex L).symm i))^2)≤M := by
    rw [(gridIndex L).symm.sum_comp (fun j=>c j^2)]
    exact hM
  have zt (i : Fin (Fintype.card (Site L))) (a : Fin (Fintype.card (Site L))→Bool) :
      |F (gridWord (Function.update a i true))-F (gridWord (Function.update a i false))|≤
          c ((gridIndex L).symm i) := by
    rw [gridWord_update,gridWord_update]
    exact h _ _
  exact actual_binary_two_sided_tail _ (gridBias p) (fun a=>F (gridWord a))
    (fun i=>c ((gridIndex L).symm i)) z0 M0 m zt

open Classical Finset unitInterval in
theorem component_of_combined_sum {K T : Site L → ℝ} :
    (∑ i : Site L,(K i)^2)≤∑ i : Site L,((K i)^2+(T i)^2) :=
  sum_le_sum (fun _ _=>le_add_of_nonneg_right (sq_nonneg _))

open Classical Finset unitInterval in
theorem one_primitive_tail (p : Site L → I) (Q : (Site L → Bool) → Site L → ℝ)
    (w : Site L → ℝ) (w0 : ∀ y, 0 ≤ w y) (K : Site L → ℝ)
    (locality : ∀ (i : Site L) (a : Site L → Bool) y,
      |Q (Function.update a i true) y - Q (Function.update a i false) y| ≤ w (y - i))
    (E : (∑ x : Site L, (K x) ^ 2) ≤ 1 + Real.log (L : ℝ))
    (x : Site L) {z M : ℝ} (z0 : 0 ≤ z) (M0 : 0 < M)
    (Mge : (∑ y : Site L, w y) ^ 2 * (1 + Real.log (L : ℝ)) ≤ M) :
    let F (a : Site L→Bool) := ∑ y : Site L,K (x-y)*Q a y
    gridEvent p (fun a=>z≤|F a-gridExpectation p F|)≤2*Real.exp (-2*z^2/M) := by
  intro F
  apply grid_binary_tail p F (oscillationBound K w x) z0 M0 _ _
  · exact (influence_young_square K w w0 x).trans
      ((mul_le_mul_of_nonneg_left E (sq_nonneg _)).trans Mge)
  · intro i a
    exact primitive_coordinate_bound K w Q i x a (locality i a)

open Classical Finset unitInterval in
theorem mean_convolution_exact (p : Site L → I) (Q : (Site L → Bool) → Site L → ℝ)
    (K : Site L → ℝ) (x : Site L) :
    gridExpectation p (fun a=>∑ y : Site L,K (x-y)*Q a y)=
      ∑ y : Site L,K (x-y)*gridExpectation p (fun a=>Q a y) := by
  unfold gridExpectation
  simp only [bitExpect_actual_product,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro a _
  ring

open Classical Finset unitInterval in
theorem mean_convolution_zero (p : Site L → I) (Q : (Site L → Bool) → Site L → ℝ)
    (center : ∀ y, gridExpectation p (fun a => Q a y) = 0) (K : Site L → ℝ) (x : Site L) :
    gridExpectation p (fun a=>∑ y : Site L,K (x-y)*Q a y)=0 := by
  rw [mean_convolution_exact]
  simp [center]


open Classical Finset unitInterval in
theorem grid_union {J : Type*} [Fintype J] (p : Site L → I)
    (P : J → (Site L → Bool) → Prop) :
    gridEvent p (fun a=>∃ j,P j a)≤∑ j,gridEvent p (P j) := by
  classical
  have pre : gridEvent p (fun a=>∃ j,P j a)≤
      gridExpectation p (fun a=>∑ j,if P j a then 1 else 0) := by
    unfold gridEvent gridExpectation
    apply bitExpect_mono
    intro a
    by_cases h : ∃ j,P j (gridWord a)
    · obtain ⟨j,hj⟩ := h
      simp only [ite_eq_left (show ∃ j,P j (gridWord a) from ⟨j,hj⟩)]
      have e := single_le_sum (f:=fun j=>if P j (gridWord a) then (1:ℝ) else 0)
        (fun j _=> by split <;> positivity) (mem_univ j)
      simpa [hj] using e
    · simp only [ite_eq_right h]
      exact sum_nonneg (fun j _=>by split <;> positivity)
  apply pre.trans_eq
  unfold gridEvent gridExpectation
  simp only [bitExpect_actual_product,Finset.mul_sum]
  exact sum_comm

open Classical Finset unitInterval in
theorem original_exceptional_gradient_bound (p : Site L → I) (Q : (Site L → Bool) → Site L → ℝ)
    (w : Site L → ℝ) (w0 : ∀ y, 0 ≤ w y) (W0 : 0 < ∑ y : Site L, w y)
    (locality : ∀ (i : Site L) (a : Site L → Bool) y,
      |Q (Function.update a i true) y - Q (Function.update a i false) y| ≤ w (y - i)) :
    let D := 2*(∑ y : Site L,w y)*(1+Real.log (L:ℝ))
    let H (i : Bool × Site L) (a : Site L→Bool) :=
      if i.1 then pressurePrimitiveX (Q a) i.2 else pressurePrimitiveY (Q a) i.2
    gridEvent p (fun a=>∃ i : Bool×Site L,D≤|H i a-gridExpectation p (H i)|)≤
      4/(L:ℝ)^3 := by
  classical
  intro D H
  let W := ∑ y : Site L,w y
  let Ψ := 1+Real.log (L:ℝ)
  let M := W^2*Ψ
  have l : 1≤(L:ℝ) := by exact_mod_cast NeZero.one_le (n:=L)
  have l0 : 0<(L:ℝ) := zero_lt_one.trans_le l
  have lg : 0≤Real.log (L:ℝ) := Real.log_nonneg l
  have wpos : 0<W := W0
  have Ψpos : 0<Ψ := by dsimp [Ψ]; linarith
  have mpos : 0<M := by positivity
  have D0 : 0≤D := by
    change 0≤2*W*Ψ
    positivity
  have ksum := inverse_gradient_row_energy (L:=L)
  have kx : (∑ x : Site L,(realKX (L:=L) x)^2)≤1+Real.log (L:ℝ) :=
    (component_of_combined_sum (K:=realKX) (T:=realKY)).trans ksum
  have ky : (∑ x : Site L,(realKY (L:=L) x)^2)≤1+Real.log (L:ℝ) := by
    apply (component_of_combined_sum (K:=realKY) (T:=realKX)).trans
    simpa only [add_comm] using ksum
  have one (i : Bool×Site L) :
      gridEvent p (fun a=>D≤|H i a-gridExpectation p (H i)|)≤2*Real.exp (-2*D^2/M) := by
    obtain ⟨bb,x⟩ := i
    cases bb
    · exact one_primitive_tail p Q w w0 realKY locality ky x D0 mpos le_rfl
    · exact one_primitive_tail p Q w w0 realKX locality kx x D0 mpos le_rfl
  calc
    _ ≤ ∑ i : Bool×Site L,gridEvent p (fun a=>D≤|H i a-gridExpectation p (H i)|) := grid_union p _
    _ ≤ ∑ _i : Bool×Site L,2*Real.exp (-2*D^2/M) := sum_le_sum (fun i _=>one i)
    _ = 4*(L:ℝ)^2*Real.exp (-2*D^2/M) := by
      simp [Fintype.card_prod,nsmul_eq_mul]
      ring
    _ ≤ 4*(L:ℝ)^2*Real.exp (-5*Real.log (L:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      have ed : -2*D^2/M=-8*Ψ := by
        change -2*(2*W*Ψ)^2/(W^2*Ψ)=-8*Ψ
        field_simp [wpos.ne',Ψpos.ne']; ring
      rw [ed]
      dsimp [Ψ]
      linarith
    _ = _ := by
      rw [show -5*Real.log (L:ℝ)= -(5*Real.log (L:ℝ)) by ring,Real.exp_neg,
        show (5:ℝ)=(5:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log l0]
      field_simp

end C183Gradient
