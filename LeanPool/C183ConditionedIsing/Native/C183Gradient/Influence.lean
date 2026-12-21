/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.LogBound

/-! Use the native two-component inverse row to transfer a localized
raw coordinate envelope to the exact inverse-gradient influences.
This is the deterministic Young/Cauchy step of the original
exceptional-disorder argument, not an assertion that the Ising
pressure has already been proved to have the stated localization. -/

@[expose] public section

noncomputable section
namespace C183Gradient
variable {L : ℕ} [NeZero L]

open Classical Finset in
theorem translated_sum (f : Site L → ℝ) (a : Site L) :
    (∑ i : Site L,f (i-a))=∑ i : Site L,f i := by
  exact (Equiv.subRight a).sum_comp f

open Classical Finset in
theorem reverse_translated_sum (f : Site L → ℝ) (a : Site L) :
    (∑ i : Site L,f (a-i))=∑ i : Site L,f i := by
  exact (Equiv.subLeft a).sum_comp f

open Classical Finset in
/-- The convolution bound from absolute kernel values and a translated influence profile. -/
def oscillationBound (K w : Site L → ℝ) (x i : Site L) : ℝ :=
  ∑ y : Site L, |K (x-y)| * w (y-i)

open Classical Finset in
theorem oscillation_nonnegative (K w : Site L → ℝ) (w0 : ∀ y, 0 ≤ w y) (x i : Site L) :
    0≤oscillationBound K w x i := by
  exact sum_nonneg (fun y _=>mul_nonneg (abs_nonneg _) (w0 _))

open Classical Finset in
theorem primitive_coordinate_bound (K w : Site L → ℝ)
    (Q : (Site L → Bool) → Site L → ℝ) (i x : Site L) (a : Site L → Bool)
    (osc : ∀ y, |Q (Function.update a i true) y - Q (Function.update a i false) y| ≤ w (y - i)) :
    |(∑ y : Site L,K (x-y)*Q (Function.update a i true) y)-
      (∑ y : Site L,K (x-y)*Q (Function.update a i false) y)| ≤ oscillationBound K w x i := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (osc y) (abs_nonneg _)

open Classical Finset in
theorem influence_young_square (K w : Site L → ℝ) (w0 : ∀ y, 0 ≤ w y) (x : Site L) :
    (∑ i : Site L,(oscillationBound K w x i)^2)≤
      (∑ y : Site L,w y)^2*(∑ k : Site L,(K k)^2) := by
  let W := ∑ y : Site L,w y
  have point (i : Site L) : (oscillationBound K w x i)^2≤
      W*(∑ y : Site L,w (y-i)*(K (x-y))^2) := by
    unfold oscillationBound
    calc
      _ ≤ (∑ y : Site L,w (y-i))*(∑ y : Site L,w (y-i)*(K (x-y))^2) := by
        apply sum_sq_le_sum_mul_sum_of_sq_le_mul
        · intro y _
          exact w0 _
        · intro y _
          exact mul_nonneg (w0 _) (sq_nonneg _)
        · intro y _
          rw [mul_pow,sq_abs]
          exact le_of_eq (by ring)
      _ = _ := by rw [translated_sum w i]
  calc
    _ ≤ ∑ i : Site L, W*(∑ y : Site L,w (y-i)*(K (x-y))^2) := sum_le_sum (fun i _=>point i)
    _ = _ := by
      rw [←mul_sum,pow_two,mul_assoc]
      congr 1
      calc
        (∑ i : Site L,∑ y : Site L,w (y-i)*(K (x-y))^2) =
            ∑ y : Site L,(∑ i : Site L,w (y-i))*(K (x-y))^2 := by
          rw [Finset.sum_comm]
          simp_rw [←sum_mul]
        _ = ∑ y : Site L,W*(K (x-y))^2 := by simp_rw [reverse_translated_sum]; rfl
        _ = _ := by rw [←mul_sum,reverse_translated_sum (fun k=>(K k)^2) x]

open Classical Finset in
theorem inverse_gradient_all_influences (w : Site L → ℝ) (w0 : ∀ y, 0 ≤ w y) (x : Site L) :
    (∑ i : Site L,((oscillationBound (realKX (L:=L)) w x i)^2+
         (oscillationBound (realKY (L:=L)) w x i)^2))≤
      (∑ y : Site L,w y)^2*(1+Real.log (L:ℝ)) := by
  rw [sum_add_distrib]
  apply
    (add_le_add (influence_young_square realKX w w0 x) (influence_young_square realKY w w0 x)).trans
  rw [←mul_add,←sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (inverse_gradient_row_energy (L:=L)) (sq_nonneg _)

open Classical Finset in
/-- The real indicator of the true phase at a site. -/
def sideBit (s : Site L → Bool) (x : Site L) : ℝ := if s x then 1 else 0

open Classical Finset in
/-- The number of horizontal and vertical bonds crossing between the two phases. -/
def cutCount (s : Site L → Bool) : ℝ :=
  ∑ x : Site L,(|sideBit s x-sideBit s (x+east L)|+
    |sideBit s x-sideBit s (x+north L)|)

open Classical Finset in
omit [NeZero L] in
theorem cut_indicator_actual (s : Site L → Bool) (x u : Site L) :
    |sideBit s x-sideBit s (x+u)|=if s x=s (x+u) then 0 else 1 := by
  unfold sideBit
  cases h : s x <;> cases k : s (x+u) <;> simp

open Classical Finset in
theorem by_parts_single (H z : Site L → ℝ) (u : Site L) :
    (∑ x : Site L,z x*(H x-H (x-u)))=
      ∑ x : Site L,(z x-z (x+u))*H x := by
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  apply congrArg ((∑ x : Site L,z x*H x)-·)
  have e := translated_sum (fun x=>z (x+u)*H x) u
  simpa only [sub_add_cancel] using e

open Classical Finset in
theorem native_area_pressure_flux (Q : Site L → ℝ) (s : Site L → Bool)
    (D : ℝ) (hX : ∀ x, |pressurePrimitiveX Q x| ≤ D) (hY : ∀ x, |pressurePrimitiveY Q x| ≤ D) :
    |∑ x : Site L,sideBit s x*(Q x-(∑ y : Site L,Q y)/((L:ℝ)^2))|≤
      D*cutCount s := by
  simp_rw [←pressure_divergence_exact Q,mul_add,sum_add_distrib,by_parts_single]
  calc
    _ ≤ |∑ x : Site L,(sideBit s x-sideBit s (x+east L))*pressurePrimitiveX Q x|+
        |∑ x : Site L,(sideBit s x-sideBit s (x+north L))*pressurePrimitiveY Q x| := abs_add_le _ _
    _ ≤ (∑ x : Site L,|sideBit s x-sideBit s (x+east L)| * D)+
        (∑ x : Site L,|sideBit s x-sideBit s (x+north L)| * D) := by
      apply add_le_add <;> apply (abs_sum_le_sum_abs _ _).trans <;> apply sum_le_sum
      · intro x _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hX x) (abs_nonneg _)
      · intro x _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hY x) (abs_nonneg _)
    _ = _ := by rw [←sum_add_distrib,cutCount,mul_sum]; apply sum_congr rfl; intros; ring

open Classical Finset in
theorem geometric_range_bound {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (n : ℕ) :
    (∑ r ∈ range n,q^r)≤(1-q)⁻¹ := by
  have hq : 0<1-q := sub_pos.mpr q1
  induction n with
  | zero => simpa using (inv_nonneg.mpr hq.le)
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    calc
      _ ≤ (1-q)⁻¹*q+1 := add_le_add (mul_le_mul_of_nonneg_right ih q0) le_rfl
      _ = _ := by field_simp; ring

open Classical Finset in
theorem folded_geometric_bound {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    (∑ x : ZMod L,q^(gapIndex x))≤2/(1-q) := by
  have maps : ∀ x ∈ (univ:Finset (ZMod L)),gapIndex x∈range L :=
    fun x _=>mem_range.mpr (gap_lt x)
  have e : (∑ r ∈ range L,∑ x ∈ gapLevel (L:=L) r,q^(gapIndex x)) =
      ∑ x : ZMod L,q^(gapIndex x) := sum_fiberwise_of_maps_to maps _
  rw [←e]
  calc
    _ ≤ ∑ r ∈ range L,2*q^r := by
      apply sum_le_sum
      intro r _
      have v : (∑ x ∈ gapLevel (L:=L) r,q^(gapIndex x))=∑ _x ∈ gapLevel (L:=L) r,q^r :=
        sum_congr rfl (fun x hx=>by rw [(mem_filter.1 hx).2])
      rw [v,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap_level_card (L:=L) r) (pow_nonneg q0 _)
    _ = 2*(∑ r ∈ range L,q^r) := by rw [mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (geometric_range_bound q0 q1 L) (by norm_num)

open Classical Finset in
/-- An exponential envelope in the sum of the folded cyclic coordinate distances. -/
def torusEnvelope (A c : ℝ) (x : Site L) : ℝ :=
  A*Real.exp (-c*((gapIndex x.1:ℝ)+(gapIndex x.2:ℝ)))

open Classical Finset in
theorem torus_envelope_uniform_mass {A c : ℝ} (A0 : 0 ≤ A) (c0 : 0 < c) :
    (∑ x : Site L,torusEnvelope A c x)≤A*(2/(1-Real.exp (-c)))^2 := by
  let q := Real.exp (-c)
  have q0 : 0≤q := (Real.exp_pos _).le
  have q1 : q<1 := by
    dsimp [q]
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos c0)
  have eq (x : Site L) :
      torusEnvelope A c x=A*(q^gapIndex x.1*q^gapIndex x.2) := by
    unfold torusEnvelope q
    rw [mul_add,Real.exp_add,←Real.exp_natCast_mul,←Real.exp_natCast_mul]
    congr 2 <;> ring_nf
  simp_rw [eq]
  rw [←mul_sum,Fintype.sum_prod_type]
  simp_rw [←mul_sum,←sum_mul,←pow_two]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun _ _=>pow_nonneg q0 _))
      (folded_geometric_bound (L:=L) q0 q1) 2) A0

end C183Gradient
