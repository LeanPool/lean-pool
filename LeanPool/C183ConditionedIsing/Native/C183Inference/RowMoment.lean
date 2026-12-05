/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Inference.RowLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Moments of the conditional current on a single row. -/

@[expose] public section
namespace C183Inference
open C183Dipole C183Gradient C183X Finset unitInterval MeasureTheory
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
omit [NeZero L] in
theorem one_ne_zero_zmod (hL : 3 ≤ L) : (1 : ZMod L)≠0 := by
  intro h
  have d := (ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h)
  exact (by omega : ¬L≤1) (Nat.le_of_dvd (by decide) d)

open scoped Classical in
omit [NeZero L] in
private theorem pm_ne (hL : 3 ≤ L) (x : ZMod L) : x-1≠x+1 := by
  intro h
  have t : (2 : ZMod L)=0 := by
    have e := congrArg (fun z : ZMod L => z-x+1) h
    ring_nf at e
    rw [← e]
  have d := (ZMod.natCast_eq_zero_iff 2 L).mp (by exact_mod_cast t)
  exact (by omega : ¬L≤2) (Nat.le_of_dvd (by decide) d)

open scoped Classical in
omit [NeZero L] in
private theorem left_ne (hL : 3 ≤ L) (x : ZMod L) : x-1≠x := by
  intro h
  exact one_ne_zero_zmod hL (by simpa [sub_eq_self] using h)

open scoped Classical in
omit [NeZero L] in
private theorem right_ne (hL : 3 ≤ L) (x : ZMod L) : x+1≠x := by
  intro h
  exact one_ne_zero_zmod hL (by simpa using h)

open scoped Classical in
private theorem two_spin (p : I) {i j : Site L} (h : i ≠ j) :
    E p (fun a : Word L => spin (a i)*spin (a j))=meanSign p^2 := by
  convert e_spinProd p ({i,j} : Finset (Site L)) using 1
  · simp [h]
  · simp [h]

open scoped Classical in
private def J (x y : ZMod L) (a : Word L) : ℝ :=
  sgn x y a*(sgn (x-1) y a-sgn (x+1) y a)

open scoped Classical in
private def H (x y : ZMod L) (a : Word L) : ℝ := J x (y-1) a+J x (y+1) a

open scoped Classical in
omit [NeZero L] in
private theorem J_pair (x y : ZMod L) (a : Word L) :
    J x y a=pairMark (Function.curry a) x y-pairMark (Function.curry a) (x+1) y := by
  unfold J pairMark sgn
  simp only [Function.curry,add_sub_cancel_right]
  ring

open scoped Classical in
private theorem J_sum (y : ZMod L) (a : Word L) : (∑ x,J x y a)=0 := by
  simp_rw [J_pair,sum_sub_distrib]
  rw [torus_shift_sum (fun x=>pairMark (Function.curry a) x y) 1,sub_self]

open scoped Classical in
private theorem H_sum (y : ZMod L) (a : Word L) : (∑ x,H x y a)=0 := by
  simp only [H,sum_add_distrib,J_sum,add_zero]

open scoped Classical in
private theorem H_row_exact (y : ZMod L) (a : Word L) :
    W y a=(∑ x,sgn x y a*H x y a)/8 := by
  let P (x : ZMod L) := pairMark (Function.curry a) x (y-1)+pairMark (Function.curry a) x (y+1)
  have sh := torus_shift_sum (fun x => sgn (x-1) y a*P x) 1
  simp only [add_sub_cancel_right] at sh
  unfold W rowCurrent grad
  change (∑ x,(sgn x y a-sgn (x-1) y a)*P x)/8=_
  congr 1
  simp_rw [H,J_pair]
  calc
    _ = (∑ x,sgn x y a*P x)-(∑ x,sgn x y a*P (x+1)) := by
      simp_rw [sub_mul,sum_sub_distrib,sh]
    _ = _ := by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      unfold P
      ring

open scoped Classical in
private theorem J_reads (x y : ZMod L) : Reads (rowSites y) (J x y) := by
  intro a b e
  unfold J sgn
  rw [e (x,y) (by simp),e (x-1,y) (by simp),e (x+1,y) (by simp)]

open scoped Classical in
private theorem distinct_row_sites {y v : ZMod L} (h : y ≠ v) : Disjoint
    (rowSites y) (rowSites v) := by
  rw [Finset.disjoint_left]
  intro i hy hv
  exact h ((mem_rowSites _ _).mp hy |>.symm.trans ((mem_rowSites _ _).mp hv))

open scoped Classical in
private theorem J_mean (hL : 3 ≤ L) (p : I) (x y : ZMod L) : E p (J x y)=0 := by
  unfold J
  simp_rw [mul_sub,e_sub,sgn]
  have e (u : ZMod L) (n : x≠u) :
      E p (fun a : Word L=>spin (a (x,y))*spin (a (u,y)))=meanSign p^2 :=
    two_spin p (fun v=>n (congrArg Prod.fst v))
  rw [e _ (left_ne hL x).symm,e _ (right_ne hL x).symm,sub_self]

open scoped Classical in
private theorem J_second (hL : 3 ≤ L) (p : I) (x y : ZMod L) :
    E p (fun a => (J x y a)^2)=2*(1-meanSign p^2) := by
  have eq (a : Word L) : (J x y a)^2=2-2*(sgn (x-1) y a*sgn (x+1) y a) := by
    unfold J
    rw [mul_pow,sgn_sq,one_mul]
    nlinarith only [sgn_sq (x-1) y a,sgn_sq (x+1) y a]
  simp_rw [eq,e_sub,e_const,e_const_mul,sgn,two_spin p (show ((x-1,y) : Site L) ≠ (x+1,y) from
    fun v=>pm_ne hL x (congrArg Prod.fst v))]
  ring

open scoped Classical in
private theorem H_second (hL : 3 ≤ L) (p : I) (x y : ZMod L) :
    E p (fun a => (H x y a)^2)=4*(1-meanSign p^2) := by
  have ee (a : Word L) : (H x y a)^2=(J x (y-1) a)^2+
      2*(J x (y-1) a*J x (y+1) a)+(J x (y+1) a)^2 := by unfold H;ring
  simp_rw [ee,e_add,e_const_mul,J_second hL]
  rw [e_independent_mul p (distinct_row_sites (pm_ne hL y)) (J_reads x _) (J_reads x _),
    J_mean hL,J_mean hL]
  ring

open scoped Classical in
private def neighboringRows (y : ZMod L) : Finset (Site L) :=
  rowSites (y-1) ∪ rowSites (y+1)

open scoped Classical in
private theorem off_row (hL : 3 ≤ L) (y : ZMod L) : Disjoint (rowSites y) (neighboringRows y) :=
  Finset.disjoint_union_right.mpr ⟨distinct_row_sites (left_ne hL y).symm,
    distinct_row_sites (right_ne hL y).symm⟩

open scoped Classical in
private theorem H_reads (x y : ZMod L) : Reads (neighboringRows y) (H x y) := by
  intro a b h
  exact congrArg₂ (·+·)
    (J_reads x (y-1) a b fun i hi => h i (Finset.mem_union_left _ hi))
    (J_reads x (y+1) a b fun i hi => h i (Finset.mem_union_right _ hi))

open scoped Classical in
private theorem spin_reads (x y : ZMod L) : Reads (rowSites y) (sgn x y) :=
  fun a b h => congrArg spin (h (x,y) (by simp))

open scoped Classical in
private theorem H_mean (hL : 3 ≤ L) (p : I) (x y : ZMod L) : E p (H x y)=0 := by
  unfold H
  rw [e_add,J_mean hL,J_mean hL,zero_add]

open scoped Classical in
theorem actual_row_center (hL : 3 ≤ L) (p : I) (y : ZMod L) : E p (W y)=0 := by
  change E p (fun a=>W y a)=0
  simp_rw [H_row_exact,div_eq_inv_mul,e_const_mul,e_sum]
  suffices e : (∑ x,E p (fun a=>sgn x y a*H x y a))=0 by rw [e,mul_zero]
  apply sum_eq_zero
  intro x _
  rw [e_independent_mul p (off_row hL y) (spin_reads x y) (H_reads x y),H_mean hL,mul_zero]

open scoped Classical in
private theorem weighted_pair_exchange (p : I) (y : ZMod L) (f : ℝ → ℝ)
    {x z u v : ZMod L} (xz : x ≠ z) (uv : u ≠ v) :
    E p (fun a => (sgn x y a*sgn z y a)*f (S y a)) =
    E p (fun a => (sgn u y a*sgn v y a)*f (S y a)) := by
  let i (b : Bool) := if b then x else z
  let j (b : Bool) := if b then u else v
  have ii : Function.Injective i := by intro a b h; cases a <;> cases b <;> simp_all [i]
  have jj : Function.Injective j := by intro a b h; cases a <;> cases b <;> simp_all [j]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair i j ii jj
  have ex : e x=u := he true
  have ez : e z=v := he false
  let r : Equiv.Perm (Site L) := e.prodCongr (Equiv.refl _)
  have sr (a : Word L) : S y (a ∘ r)=S y a := by
    simp only [S_sum]
    exact Equiv.sum_comp e (fun k=>sgn k y a)
  have eq (a : Word L) : (sgn x y (a ∘ r)*sgn z y (a ∘ r))*f (S y (a ∘ r)) =
      (sgn u y a*sgn v y a)*f (S y a) := by
    rw [sr]
    simp [sgn,r,ex,ez]
  have h := e_perm p r (fun a => (sgn x y a*sgn z y a)*f (S y a))
  simp_rw [eq] at h
  exact h.symm

open scoped Classical in
/-- Exact finite weighted second moment of the original one-eighth-scaled
domino row observable. The weight sees the literal spin sum of that row. -/
theorem actual_weighted_row_second (hL : 3 ≤ L) (p : I) (y : ZMod L) (f : ℝ → ℝ) :
    E p (fun a => (W y a)^2*f (S y a)) =
     ((1-meanSign p^2)/(16*((L:ℝ)-1))) *
      E p (fun a => ((L:ℝ)^2-(S y a)^2)*f (S y a)) := by
  let A := E p (fun a => f (S y a))
  let B := E p (fun a => (sgn 0 y a*sgn 1 y a)*f (S y a))
  let C (x z : ZMod L) := E p (fun a=>H x y a*H z y a)
  have px (x z : ZMod L) :
      E p (fun a => (sgn x y a*sgn z y a)*f (S y a)) = B+(if x=z then A-B else 0) := by
    by_cases h : x=z
    · subst z
      simp_rw [←pow_two,sgn_sq,one_mul]
      dsimp [A]
      ring
    · rw [ite_eq_right h,add_zero,weighted_pair_exchange p y f h (one_ne_zero_zmod hL).symm]
  have hx (x z : ZMod L) :
      E p (fun a => ((sgn x y a*sgn z y a)*f (S y a))*(H x y a*H z y a)) =
      (B+(if x=z then A-B else 0))*C x z := by
    rw [e_independent_mul p (off_row hL y),px]
    · intro a b h
      change sgn x y a*sgn z y a*f (S y a)=sgn x y b*sgn z y b*f (S y b)
      rw [spin_reads x y a b h,spin_reads z y a b h,rowScore_read y a b h]
    · intro a b h
      change H x y a*H z y a=H x y b*H z y b
      rw [H_reads x y a b h,H_reads z y a b h]
  have hz : (∑ x,∑ z,C x z)=0 := by
    unfold C
    simp_rw [←e_sum p univ (fun z a => H _ y a*H z y a),←mul_sum,H_sum,mul_zero,e_const]
    simp
  have d (x : ZMod L) : C x x=4*(1-meanSign p^2) := by
    unfold C
    simp_rw [←pow_two]
    exact H_second hL p x y
  have Hw :
      E p (fun a => (W y a)^2*f (S y a)) = (A-B)*(L:ℝ)*(1-meanSign p^2)/16 := by
    have point (a : Word L) : (W y a)^2*f (S y a) =
        (64:ℝ)⁻¹ * ∑ x,∑ z,((sgn x y a*sgn z y a)*f (S y a))*(H x y a*H z y a) := by
      rw [H_row_exact]
      have h : ((∑ x,sgn x y a*H x y a)/8)^2*f (S y a) =
          (64:ℝ)⁻¹*(((∑ x,sgn x y a*H x y a)*(∑ x,sgn x y a*H x y a))*f (S y a)) := by ring
      rw [h]
      congr 1
      simp_rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_mul]
      apply sum_congr rfl
      intro z _
      ring
    simp_rw [point,e_const_mul,e_sum,hx]
    simp_rw [add_mul,sum_add_distrib,←mul_sum]
    rw [hz,mul_zero,zero_add]
    have dd (x : ZMod L) :
        (∑ z,(if x=z then A-B else 0)*C x z)=(A-B)*C x x := by
      simp_rw [ite_mul,zero_mul]
      rw [sum_eq_single x]
      · simp
      · intro z _ zne
        simp [Ne.symm zne]
      · simp
    simp_rw [dd,d,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  have HS : E p (fun a => (S y a)^2*f (S y a)) =
      (L:ℝ)^2*B+(L:ℝ)*(A-B) := by
    have point (a : Word L) : (S y a)^2*f (S y a) =
        ∑ x,∑ z,(sgn x y a*sgn z y a)*f (S y a) := by
      rw [S_sum,pow_two,sum_mul,sum_mul]
      simp_rw [mul_sum,sum_mul]
    simp_rw [point,e_sum,px,sum_add_distrib]
    have dd (x : ZMod L) : (∑ z : ZMod L,if x=z then A-B else 0)=A-B := by
      simp_rw [eq_comm (a := x)]
      simp
    simp_rw [dd,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  simp_rw [sub_mul,e_sub,e_const_mul,HS,Hw]
  change (A-B)*(L:ℝ)*(1-meanSign p^2)/16 =
    _*((L:ℝ)^2*A-((L:ℝ)^2*B+(L:ℝ)*(A-B)))
  have l : (1:ℝ)<(L:ℝ) := by exact_mod_cast (show 1<L by omega)
  field_simp
  ring

open scoped Classical in
/-- The sites in row `y` and its two periodic neighbors. -/
def localRows (y : ZMod L) : Finset (Site L) := rowSites y ∪ (rowSites (y-1) ∪ rowSites (y+1))

open scoped Classical in
theorem localRows_spec (i : Site L) (y : ZMod L) :
    i ∈ localRows y ↔ i.2=y ∨ i.2=y-1 ∨ i.2=y+1 := by
  simp [localRows]

open scoped Classical in
private theorem rowSites_card (y : ZMod L) : (rowSites y).card=L := by
  let e : ZMod L ↪ Site L := ⟨fun x => (x,y),fun _ _ h => congrArg Prod.fst h⟩
  have h : rowSites y=univ.map e := by
    ext i
    rcases i with ⟨x,z⟩
    constructor
    · intro ha
      have ha' : z=y := (mem_rowSites _ _).mp ha
      apply mem_map.mpr
      exact ⟨x,mem_univ _,by cases ha';rfl⟩
    · intro ha
      obtain ⟨u,_,he⟩ := mem_map.mp ha
      exact (mem_rowSites _ _).mpr ((congrArg Prod.snd he).symm)
  rw [h,card_map,card_univ,ZMod.card]

open scoped Classical in
private theorem localRows_card (y : ZMod L) : (localRows y).card≤3*L := by
  unfold localRows
  calc
    _ ≤ (rowSites y).card+(rowSites (y-1) ∪ rowSites (y+1)).card := card_union_le _ _
    _ ≤ (rowSites y).card+((rowSites (y-1)).card+(rowSites (y+1)).card) :=
      Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by simp [rowSites_card]; omega

open scoped Classical in
theorem W_reads (y : ZMod L) : Reads (localRows y) (W y) := by
  intro a b h
  rw [H_row_exact,H_row_exact]
  congr 1
  apply sum_congr rfl
  intro x _
  have ha : ∀ i∈rowSites y,a i=b i := fun i hi=>h i (mem_union_left _ hi)
  have hn : ∀ i∈neighboringRows y,a i=b i := fun i hi=>h i (mem_union_right _ hi)
  rw [spin_reads x y a b ha,H_reads x y a b hn]

open scoped Classical in
omit [NeZero L] in
private theorem sgn_update_not (i : Site L) (a : Word L) (b : Bool)
    {x y : ZMod L} (h : (x, y) ≠ i) :
    sgn x y (Function.update a i b)=sgn x y a := by
  simp [sgn,Function.update_of_ne h]

open scoped Classical in
omit [NeZero L] in
private theorem pair_update_eq (i : Site L) (a : Word L) (b : Bool)
    {x y : ZMod L} (hx : (x, y) ≠ i) (hxm : (x - 1, y) ≠ i) :
    pairMark (Function.curry (Function.update a i b)) x y =
      pairMark (Function.curry a) x y := by
  simp [pairMark,Function.update_of_ne hx,Function.update_of_ne hxm]

open scoped Classical in
omit [NeZero L] in
private theorem pair_abs (a : Word L) (x y : ZMod L) :
    |pairMark (Function.curry a) x y|=1 := by simp [pairMark,abs_mul,spin_abs]

open scoped Classical in
omit [NeZero L] in
private theorem pair_diff_bound (a b : Word L) (x y : ZMod L) :
    |pairMark (Function.curry a) x y-pairMark (Function.curry b) x y|≤2 := by
  calc
    _ ≤ |pairMark (Function.curry a) x y|+|-(pairMark (Function.curry b) x y)| :=
      abs_add_le _ _
    _ = 2 := by simp [pair_abs]; norm_num

open scoped Classical in
omit [NeZero L] in
private theorem J_abs (x y : ZMod L) (a : Word L) : |J x y a|≤2 := by
  rw [J_pair]
  refine (abs_add_le _ _).trans_eq ?_
  norm_num [pair_abs]

open scoped Classical in
omit [NeZero L] in
private theorem H_abs (x y : ZMod L) (a : Word L) : |H x y a|≤4 := by
  change |J x (y-1) a+J x (y+1) a|≤4
  refine (abs_add_le _ _).trans ?_
  linarith [J_abs x (y-1) a,J_abs x (y+1) a]

open scoped Classical in
private theorem update_outside (y : ZMod L) (a : Word L) (i : Site L)
    (h : i ∉ localRows y) :
    W y (Function.update a i true)=W y (Function.update a i false) := by
  apply W_reads
  intro j hj
  have hh : j≠i:=fun e=>h (e ▸ hj)
  rw [Function.update_of_ne hh,Function.update_of_ne hh]

open scoped Classical in
private theorem same_row_osc (hL : 3 ≤ L) (y : ZMod L) (a : Word L) (u : ZMod L) :
    |W y (Function.update a (u,y) true)-W y (Function.update a (u,y) false)|≤1 := by
  let aT := Function.update a (u,y) true
  let aF := Function.update a (u,y) false
  have hh (x : ZMod L) : H x y aT=H x y aF := by
    apply H_reads
    intro i hi
    have ni : i≠(u,y) := by
      intro e
      subst i
      exact (Finset.disjoint_left.mp (off_row hL y)) (by simp) hi
    dsimp only [aT,aF]
    rw [Function.update_of_ne ni,Function.update_of_ne ni]
  have eq : W y aT-W y aF =
      ((sgn u y aT-sgn u y aF)*H u y aF)/8 := by
    rw [H_row_exact,H_row_exact,←sub_div,←sum_sub_distrib]
    congr 1
    trans (sgn u y aT*H u y aT-sgn u y aF*H u y aF)
    · apply sum_eq_single u
      swap
      · simp
      intro x _ hx
      have hxy : (x,y)≠(u,y) := fun e=>hx (congrArg Prod.fst e)
      change sgn x y aT*H x y aT-sgn x y aF*H x y aF=0
      rw [hh,show sgn x y aT=sgn x y a by exact sgn_update_not _ _ _ hxy,
        show sgn x y aF=sgn x y a by exact sgn_update_not _ _ _ hxy,sub_self]
    · rw [hh,sub_mul]
  change |W y aT-W y aF|≤1
  rw [eq,abs_div,abs_mul]
  have e : sgn u y aT-sgn u y aF=(2:ℝ) := by norm_num [aT,aF,sgn,spin]
  rw [e]
  norm_num
  linarith [H_abs u y aF]

open scoped Classical in
private theorem other_row_osc (hL : 3 ≤ L) (y : ZMod L) (a : Word L) (i : Site L)
    (iy : i.2 ≠ y) :
    |W y (Function.update a i true)-W y (Function.update a i false)|≤1 := by
  let aT := Function.update a i true
  let aF := Function.update a i false
  let G (x : ZMod L) := sgn x y a-sgn (x-1) y a
  let d (x v : ZMod L) :=
    pairMark (Function.curry aT) x v-pairMark (Function.curry aF) x v
  have dc (x v : ZMod L) (vne : v≠i.2 ∨ (x≠i.1 ∧ x≠i.1+1)) : d x v=0 := by
    have hx : (x,v)≠i := by
      intro e
      rcases vne with vne|h
      · exact vne (congrArg Prod.snd e)
      · exact h.1 (congrArg Prod.fst e)
    have hxm : (x-1,v)≠i := by
      intro e
      rcases vne with vne|h
      · exact vne (congrArg Prod.snd e)
      · exact h.2 (sub_eq_iff_eq_add.mp (congrArg Prod.fst e))
    unfold d aT aF
    rw [pair_update_eq i a true hx hxm,pair_update_eq i a false hx hxm,sub_self]
  have two (x : ZMod L) : |d x (y-1)+d x (y+1)|≤2 := by
    by_cases nv : y-1=i.2
    · have r : y+1≠i.2 := fun e=>pm_ne hL y (nv.trans e.symm)
      rw [dc x _ (.inl r),add_zero]
      exact pair_diff_bound _ _ _ _
    · rw [dc x _ (.inl nv),zero_add]
      exact pair_diff_bound _ _ _ _
  have g (x : ZMod L) : |G x|≤2 := by
    change |sgn x y a + -sgn (x-1) y a|≤2
    refine (abs_add_le _ _).trans_eq ?_
    norm_num [sgn_abs]
  have ex : W y aT-W y aF=(∑ x,G x*(d x (y-1)+d x (y+1)))/8 := by
    unfold W rowCurrent grad
    rw [←sub_div,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    change (sgn x y aT-sgn (x-1) y aT)*_-(sgn x y aF-sgn (x-1) y aF)*_ = _
    have n (j : ZMod L) : (j,y)≠i := fun e=>iy (congrArg Prod.snd e).symm
    simp_rw [show ∀ j,sgn j y aT=sgn j y a from fun j=>sgn_update_not _ _ _ (n j),
      show ∀ j,sgn j y aF=sgn j y a from fun j=>sgn_update_not _ _ _ (n j)]
    unfold G d
    ring
  have bound : |∑ x,G x*(d x (y-1)+d x (y+1))|≤8 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ x : ZMod L,if x∈({i.1,i.1+1} : Finset (ZMod L)) then (4:ℝ) else 0 := by
        apply sum_le_sum
        intro x _
        split_ifs with h
        · rw [abs_mul]
          exact (mul_le_mul (g x) (two x) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
        · have hp : x≠i.1 ∧ x≠i.1+1 := by simpa using h
          rw [dc x _ (.inr hp),dc x _ (.inr hp),zero_add,mul_zero,abs_zero]
      _ ≤ _ := by
        rw [←sum_filter]
        simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        have h : ({i.1,i.1+1} : Finset (ZMod L)).card≤2 :=
          (card_insert_le _ _).trans (by simp)
        have h' : (({i.1,i.1+1} : Finset (ZMod L)).card:ℝ)≤2 := by exact_mod_cast h
        linarith
  change |W y aT-W y aF|≤1
  rw [ex,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith

open scoped Classical in
private theorem W_osc (hL : 3 ≤ L) (y : ZMod L) (a : Word L) (i : Site L) :
    |W y (Function.update a i true)-W y (Function.update a i false)| ≤
      if i∈localRows y then 1 else 0 := by
  by_cases h : i∈localRows y
  · rw [ite_eq_left h]
    rcases i with ⟨u,v⟩
    by_cases e : v=y
    · subst v
      exact same_row_osc hL y a u
    · exact other_row_osc hL y a (u,v) e
  · rw [ite_eq_right h,update_outside y a i h,sub_self,abs_zero]

open scoped Classical in
private theorem W_laplace (hL : 3 ≤ L) (p : I) (y : ZMod L) (t : ℝ) :
    E p (fun a=>Real.exp (t*W y a))≤Real.exp (t^2*(3*(L:ℝ))/8) := by
  let e := gridIndex L
  let c (i : Site L) : ℝ := if i∈localRows y then 1 else 0
  let F (a : Fin (Fintype.card (Site L)) → Bool) := W y (gridWord a)
  have z : bitExpect _ (gridBias (fun _ : Site L => p)) F=0 := by
    change gridExpectation (fun _ => p) (W y)=0
    rw [actual_grid_expectation]
    exact actual_row_center hL p y
  have ho (i : Fin (Fintype.card (Site L))) (a : Fin (Fintype.card (Site L)) → Bool) :
      |F (Function.update a i true)-F (Function.update a i false)|≤c (e.symm i) := by
    dsimp only [F]
    rw [gridWord_update,gridWord_update]
    exact W_osc hL y (gridWord a) (e.symm i)
  have h := exact_product_laplace _ (gridBias (fun _ : Site L => p)) F (fun i=>c (e.symm i)) t ho
  have ex : (∑ i : Fin (Fintype.card (Site L)),c (e.symm i)^2) ≤ 3*(L:ℝ) := by
    rw [e.symm.sum_comp (fun i : Site L=>c i^2)]
    have q (i : Site L) : c i^2=if i∈localRows y then (1:ℝ) else 0 := by unfold c;split <;> norm_num
    simp_rw [q]
    rw [←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (localRows_card y)
  unfold E
  rw [←actual_grid_expectation]
  refine (show bitExpect _ (gridBias (fun _ : Site L => p))
    (fun a=>Real.exp (t*F a))≤_ from ?_)
  rw [z] at h
  simp only [sub_zero] at h
  exact h.trans (Real.exp_monotone (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ex (sq_nonneg _)) (by norm_num)))

open scoped Classical in
theorem actual_row_fourth_bound (hL : 3 ≤ L) (p : I) (y : ZMod L) :
    E p (fun a=>(W y a)^4) ≤ 48*Real.exp (3/8)*(L:ℝ)^2 := by
  have l0 : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  let s := Real.sqrt (L:ℝ)
  have s0 : 0<s := Real.sqrt_pos.2 l0
  have ss : s^2=(L:ℝ) := Real.sq_sqrt l0.le
  have expcap (u : ℝ) : Real.exp |u| ≤ Real.exp u+Real.exp (-u) := by
    cases le_total 0 u with
    | inl h => rw [abs_of_nonneg h]; linarith [Real.exp_pos (-u)]
    | inr h => rw [abs_of_nonpos h]; linarith [Real.exp_pos u]
  have point (a : Word L) : (W y a)^4 ≤ (24*(L:ℝ)^2) *
      (Real.exp (s⁻¹*W y a)+Real.exp (-s⁻¹*W y a)) := by
    let u := s⁻¹*W y a
    have be := (Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 4).trans (expcap u)
    have ab : |u|^4 = u^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]
    rw [ab] at be
    norm_num at be
    have poweq : u^4=(W y a)^4 / (L:ℝ)^2 := by
      unfold u
      rw [mul_pow,inv_pow,show s^4=(L:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,ss]]
      ring
    rw [poweq] at be
    have hc : (W y a)^4/((L:ℝ)^2*24) ≤ Real.exp u+Real.exp (-u) := by simpa [div_div] using be
    have h := (div_le_iff₀ (by positivity : 0<(L:ℝ)^2*24)).mp hc
    apply h.trans_eq
    dsimp only [u]
    rw [neg_mul]
    ring
  have hm : ∀ r : ℝ, r=s⁻¹ ∨ r=-s⁻¹ → r^2*(3*(L:ℝ))/8=3/8 := by
    intro r h
    rcases h with h|h <;> rw [h] <;> simp only [neg_sq,inv_pow,ss] <;>
      field_simp
  unfold E
  apply (integral_mono (finiteIntegrable p _) (finiteIntegrable p _) point).trans
  rw [show (∫ a, 24*(L:ℝ)^2 * (Real.exp (s⁻¹*W y a)+Real.exp (-s⁻¹*W y a))
      ∂iid p (Site L))=24*(L:ℝ)^2 *
      (E p (fun a=>Real.exp (s⁻¹*W y a))+E p (fun a=>Real.exp (-s⁻¹*W y a))) from by
        change E p (fun a=> _)=_
        rw [e_const_mul,e_add]]
  have a := W_laplace hL p y s⁻¹
  have b := W_laplace hL p y (-s⁻¹)
  rw [hm _ (.inl rfl)] at a
  rw [hm _ (.inr rfl)] at b
  have hh := mul_le_mul_of_nonneg_left (add_le_add a b) (show 0≤24*(L:ℝ)^2 by positivity)
  linarith only [hh]

end
end C183Inference
