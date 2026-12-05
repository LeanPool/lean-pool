/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Skeleton.Deletion
public import LeanPool.C183ConditionedIsing.Native.C183Skeleton.Dominance

/-! Genuine anisotropic cost on the actual connected torus components.
The disorder sees only the horizontal primal cuts; no compact fill is
required for components with perimeter at least the torus side. -/

@[expose] public section

namespace C183Aniso
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
/-- Number of vertical primal bonds in a finite bond set. -/
def verticalSize (E : Finset (Bond L)) : ℕ := (E.filter fun e => e.1=true).card

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
theorem cut_vertical_size (s : Mark L) : ((verticalSize (cutBonds s)):ℝ)=cutY s := by
  unfold verticalSize cutBonds cutY
  rw [filter_filter,←Finset.sum_boole,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [flux,Bool.false_eq_true,and_false,and_true,ite_false,ite_true,vertical,bits,bit_jump,
    sum_const_zero]
  rw [Fintype.sum_prod_type,add_zero]

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
theorem compact_wall_vertical_two (s : Mark L) (w : Wall s) (sh : (wallBonds s w).card < L) :
    2≤verticalSize (wallBonds s w) := by
  let u : Mark L := fun x y=>decode (pocket s w sh x y)
  have q : cutBonds u=wallBonds s w := short_pocket_true_cuts s w sh
  have per : ((wallBonds s w).card:ℝ)=totalCut u := by rw [←q]; exact actual_perimeter u
  have below : totalCut u<(L:ℝ) := by rw [←per]; exact_mod_cast sh
  have pos : 0<totalCut u := by rw [←per]; exact_mod_cast card_pos.mpr (wall_nonempty s w)
  have yp : 0<cutY u := by
    by_contra! fail
    have yz : cutY u=0 := le_antisymm fail (cutY_nonneg u)
    unfold totalCut at pos below
    have xp : 0<cutX u := by linarith
    linarith [horizontal_winding_wall yz xp, show 0≤(L:ℝ) by positivity]
  have y := vertical_positive_two yp
  rw [←cut_vertical_size, q] at y
  exact_mod_cast y

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
omit [NeZero L] in
theorem piece_anisotropic {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (a s : Mark L)
    (E : Finset (Bond L)) :
    pieceEnergy β J t a s E ≤
      -β*(2*(J-t)*(E.card:ℝ)+2*t*(verticalSize E:ℝ)) := by
  have each (e : Bond L) : bondRead a s e ≤ (if e.1=true then 0 else 2) := by
    cases hp : e.1
    · simp only [hp,Bool.false_eq_true,ite_false,bondRead]
      have h : |spin (a e.2.1 e.2.2)*(spin (s e.2.1 e.2.2)-spin (s (e.2.1+1) e.2.2))|≤2 := by
        simp only [abs_mul,spin_mag,one_mul,jump_difference]
        linarith [jump_le_one (s e.2.1 e.2.2) (s (e.2.1+1) e.2.2)]
      exact (le_abs_self _).trans h
    · simp [bondRead,hp]
  have total := sum_le_sum (s:=E) (fun e _=>each e)
  have sum_eq : (∑ e∈E, if e.1=true then (0:ℝ) else 2)=
      ((E.filter fun e => ¬e.1=true).card:ℝ)*2 := by
    rw [←nsmul_eq_mul,←sum_const,Finset.sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e.1=true <;> simp [h]
  rw [sum_eq] at total
  have cnt : ((E.filter fun e=> ¬e.1=true).card:ℝ)+(verticalSize E:ℝ)=(E.card:ℝ) := by
    unfold verticalSize
    have h := card_filter_add_card_filter_not (s:=E) (p:=fun e : Bond L=>e.1=true)
    exact_mod_cast (Nat.add_comm _ _).trans h
  unfold pieceEnergy
  rw [show ((E.filter fun e=> ¬e.1=true).card:ℝ)=(E.card:ℝ)-(verticalSize E:ℝ) by linarith] at total
  nlinarith only [mul_le_mul_of_nonneg_left total (mul_nonneg β0 t0)]

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
private theorem cut_piece_sum (s : Mark L) (f : Bond L → ℝ) :
    ∑ e∈cutBonds s,f e = ∑ E∈wallFamily s,∑ e∈E,f e := by
  rw [←family_union,Finset.sum_biUnion]
  · rfl
  · intro E hE F hF ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hE
    obtain ⟨v,_,rfl⟩ := mem_image.mp hF
    apply Finset.disjoint_left.mpr
    intro e eu ev
    obtain ⟨_,uu⟩ := (mem_wall s u e).mp eu
    obtain ⟨_,vv⟩ := (mem_wall s v e).mp ev
    exact ne (congrArg (wallBonds s) (uu.symm.trans vv))

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
theorem cold_weight_piece_product (β J t : ℝ) (a s : Mark L) :
    coldWeight β J t a s = ∏ E∈wallFamily s,Real.exp (pieceEnergy β J t a s E) := by
  rw [coldWeight,←Real.exp_sum]
  apply congrArg Real.exp
  unfold nativeExponent groundExponent pieceEnergy
  rw [exchange_periodic_cuts,←actual_perimeter,cut_field_exact,sum_add_distrib,←mul_sum,←mul_sum]
  have h : (∑ E∈wallFamily s,(E.card:ℝ))=((cutBonds s).card:ℝ) := by
    exact_mod_cast family_card_add s
  rw [h,←cut_piece_sum]
  ring

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
/-- Exponent left in the comparison gas after reserving a long-wall cost.
The activation energy of the minimum contour is 8J−4t. -/
def residualLog (β J t : ℝ) (p : ℕ) : ℝ :=
  -β*(6*J-2*t)-β*(J-t)/2*(p:ℝ)

open Classical Finset C183Cold C183Walls C183X C183Dipole C183Skeleton in
theorem native_wall_reserved_cost {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (gap : t < J)
    (L4 : 4 ≤ L) (wide : 4 * (J + t) ≤ (J - t) * (L : ℝ)) (a s : Mark L) (w : Wall s) :
    pieceEnergy β J t a s (wallBonds s w) ≤
      residualLog β J t (wallBonds s w).card-β*(J-t)*((wallBonds s w).card-4:ℝ) := by
  let E := wallBonds s w
  have p4 : (4:ℝ)≤(E.card:ℝ) := by exact_mod_cast wall_at_least_four L4 s w
  change pieceEnergy β J t a s E ≤ residualLog β J t E.card - β * (J - t) * ((E.card : ℝ) - 4)
  apply (piece_anisotropic β0 t0 a s E).trans
  unfold residualLog
  by_cases small : E.card<L
  · have vertical : (2:ℝ)≤(verticalSize E:ℝ) := by
      exact_mod_cast compact_wall_vertical_two s w small
    have u := mul_nonneg (sub_nonneg.mpr p4) (sub_nonneg.mpr gap.le)
    have v := mul_nonneg (sub_nonneg.mpr vertical) t0
    nlinarith only [mul_nonneg β0 u, mul_nonneg β0 v]
  · have pL : (L:ℝ)≤(E.card:ℝ) := by exact_mod_cast not_lt.mp small
    have h := wide.trans (mul_le_mul_of_nonneg_left pL (sub_nonneg.mpr gap.le))
    have v : 0≤(verticalSize E:ℝ) := by positivity
    nlinarith only [mul_nonneg β0 (sub_nonneg.mpr h), mul_nonneg β0 (mul_nonneg t0 v)]

end
end C183Aniso
