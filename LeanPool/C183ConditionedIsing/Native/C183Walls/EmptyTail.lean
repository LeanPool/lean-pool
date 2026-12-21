/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Walls.Components
public import LeanPool.C183ConditionedIsing.Native.C183Cold.StrictTail

/-! Wrong-sign or tied actual short-only families are exponentially rare
relative to their own empty-wall partition, uniformly in the binary marks. -/

@[expose] public section

namespace C183Walls
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183X C183Dipole in
omit [NeZero L] in
theorem bit_jump (a b : Bool) : (if bval b-bval a≠0 then (1:ℝ) else 0)=jump a b := by
  cases a <;> cases b <;> simp [bval,jump]

open Classical Finset C183Cold C183X C183Dipole in
theorem actual_perimeter (s : Mark L) : ((cutBonds s).card:ℝ)=totalCut s := by
  unfold cutBonds
  rw [←Finset.sum_boole, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [flux, Bool.false_eq_true, ite_false, ite_true,horizontal,vertical,bits,bit_jump]
  unfold totalCut cutX cutY
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact add_comm _ _

open Classical Finset C183Cold C183X C183Dipole in
theorem nonzero_bit_eq_one {z : F₂} (h : z ≠ 0) : z=1 := by
  have q := (bval_decode z).symm
  cases d : decode z
  · rw [d] at q; exact False.elim (h (by simpa [bval] using q))
  · rw [d] at q; simpa [bval] using q

open Classical Finset C183Cold C183X C183Dipole in
/-- Encode a thermal word by its origin spin and its cut bonds. -/
def code (s : Mark L) : Bool × Finset (Bond L) := (s 0 0,cutBonds s)

open Classical Finset C183Cold C183X C183Dipole in
theorem code_injective : Function.Injective (code : Mark L→Bool×Finset (Bond L)) := by
  intro s u h
  have bc : s 0 0=u 0 0 := congrArg Prod.fst h
  have cuts : cutBonds s=cutBonds u := congrArg Prod.snd h
  have equal (e : Bond L) : flux s e=flux u e := by
    by_cases hs : flux s e=0
    · rw [hs,eq_comm]
      by_contra hu
      have c := (mem_cut u e).mpr hu
      rw [←cuts,mem_cut] at c
      exact c hs
    · have c := (mem_cut s e).mpr hs
      rw [cuts,mem_cut] at c
      rw [nonzero_bit_eq_one hs,nonzero_bit_eq_one c]
  have H : horizontal (bits s)=horizontal (bits u) := by
    funext x y; exact equal (false,(x,y))
  have V : vertical (bits s)=vertical (bits u) := by
    funext x y; exact equal (true,(x,y))
  funext x y
  apply bval_inj
  apply sub_eq_zero.mp
  rw [show bval (s x y)-bval (u x y)=bits s x y-bits u x y from rfl,gradient_constant _ _ H V]
  simp [bits,bc]

open Classical Finset C183Cold C183X C183Dipole in
theorem edge_product (a : ℝ) :
    (∑ E : Finset (Bond L),Real.exp (-a*(E.card:ℝ)))=(1+Real.exp (-a))^(2*(L*L)) := by
  have p := Fintype.prod_add (fun _ : Bond L=>Real.exp (-a)) (fun _=>1)
  simp only [Finset.prod_const, card_univ, Fintype.card_prod,Fintype.card_bool,ZMod.card,
    one_pow,mul_one,←Real.exp_natCast_mul] at p
  simpa only [add_comm (Real.exp (-a)) 1,mul_comm (-a)] using p.symm

open Classical Finset C183Cold C183X C183Dipole in
/-- Full weight of actual spin words costing at least P bond cuts, reserving
half the Peierls energy. The rest is summed over bond subsets, not 2^(L²)
unweighted words. This is a counting majorant, not a product Gibbs law. -/
theorem native_perimeter_tail {β J t P : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (jt : t ≤ J)
    (a : Mark L) :
    (∑ s : Mark L,if P≤((cutBonds s).card:ℝ) then coldWeight β J t a s else 0) ≤
        2*Real.exp (-(β*(J-t))*P+2*(L:ℝ)^2*Real.exp (-(β*(J-t)))) := by
  let k := β*(J-t)
  have k0 : 0≤k := mul_nonneg β0 (sub_nonneg.mpr jt)
  let f : Bool×Finset (Bond L) → ℝ := fun e=>Real.exp (-k*(e.2.card:ℝ))
  have encode :
      (∑ s : Mark L, f (code s))≤∑ e : Bool×Finset (Bond L),f e := by
    rw [←Finset.sum_image (fun _ _ _ _ h=>(code_injective h))]
    exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>(Real.exp_pos _).le)
  have count : (∑ e : Bool×Finset (Bond L),f e)=2*(1+Real.exp (-k))^(2*(L*L)) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ E : Finset (Bond L),Real.exp (-k*(E.card:ℝ)))+
       (∑ E : Finset (Bond L),Real.exp (-k*(E.card:ℝ)))=_
    rw [edge_product,←two_mul]
  have exp_count : (1+Real.exp (-k))^(2*(L*L))≤Real.exp (2*(L:ℝ)^2*Real.exp (-k)) := by
    have r := pow_le_pow_left₀ (by positivity : 0≤1+Real.exp (-k))
      (Real.add_one_le_exp (Real.exp (-k)) |>.trans' (by rw [add_comm])) (2*(L*L))
    rw [←Real.exp_natCast_mul] at r
    convert r using 2
    push_cast
    ring
  calc
    _ ≤ ∑ s : Mark L,Real.exp (-k*P)*f (code s) := by
      apply sum_le_sum
      intro s _
      split
      · rename_i h
        have e := (native_weight_bound (J:=J) β0 t0 a s).trans
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (cut_energy_below_by_total (J:=J) t0 s) (neg_nonpos.mpr β0)))
        rw [←actual_perimeter] at e
        apply e.trans
        change Real.exp (-β*(2*(J-t)*((cutBonds s).card:ℝ)))≤
          Real.exp (-k*P)*Real.exp (-k*((cutBonds s).card:ℝ))
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have q := mul_le_mul_of_nonneg_left h k0
        dsimp [k] at *
        nlinarith only [q]
      · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp (-k*P)*(2*(1+Real.exp (-k))^(2*(L*L))) := by
      rw [←mul_sum,←count]
      exact mul_le_mul_of_nonneg_left encode (Real.exp_pos _).le
    _ ≤ Real.exp (-k*P)*(2*Real.exp (2*(L:ℝ)^2*Real.exp (-k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_count (by norm_num))
        (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp (-k*P)*(2*Real.exp (2*(L:ℝ)^2*Real.exp (-k)))=
         2*(Real.exp (-k*P)*Real.exp (2*(L:ℝ)^2*Real.exp (-k))) from by ring,←Real.exp_add]

open Classical Finset C183Cold C183X C183Dipole in
/-- The word has only walls shorter than `R` and has the given reconstructed background. -/
def emptyOf {R : ℕ} (r : R ≤ L) (s : Mark L) (sign : Bool) : Prop :=
  ∃ short : shortOnly R s,background s r short=sign

open Classical Finset C183Cold C183X C183Dipole in
/-- The total cold mass with only short walls and the given reconstructed background. -/
def emptyMass (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) (sign : Bool) : ℝ :=
  ∑ s : Mark L,if emptyOf r s sign then coldWeight β J t a s else 0

open Classical Finset C183Cold C183X C183Dipole in
/-- Short-wall cold mass with the given background and no strict majority of that sign. -/
def wrongEmptyMass (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) (sign : Bool) : ℝ :=
  ∑ s : Mark L,if emptyOf r s sign ∧ spin sign*magnet s≤0 then coldWeight β J t a s else 0

open Classical Finset C183Cold C183X C183Dipole in
theorem constant_is_empty (sign : Bool) {R : ℕ} (r : R ≤ L) :
    emptyOf r (constantThermal L sign) sign := by
  let s := constantThermal L sign
  have all (e : Bond L) : flux s e=0 := by
    unfold s flux horizontal vertical bits constantThermal
    split <;> exact sub_self _
  have no (w : Wall s) : False :=
    Quotient.inductionOn w (fun e=>e.property (all e.val))
  let _ : IsEmpty (Wall s) := ⟨no⟩
  have h : shortOnly R s := fun w=>(no w).elim
  refine ⟨h,?_⟩
  apply bval_inj
  rw [background,bval_decode]
  have q : filled s r h=0 := by unfold filled; simp
  rw [q]
  simp [bits,constantThermal]

open Classical Finset C183Cold C183X C183Dipole in
theorem empty_has_ground {β J t : ℝ} (t0 : 0 ≤ t) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (sign : Bool) : 1≤emptyMass β J t a r sign := by
  have h : coldWeight β J t a (constantThermal L sign)=1 := by
    rw [coldWeight,constant_exponent t0,sub_self,Real.exp_zero]
  unfold emptyMass
  have q := single_le_sum (s:= (univ:Finset (Mark L)))
    (f:=fun s=>if emptyOf r s sign then coldWeight β J t a s else 0)
    (fun s _ => by
      split
      · exact (weight_positive β J t a s).le
      · exact le_rfl) (mem_univ (constantThermal L sign))
  rw [ite_eq_left (constant_is_empty sign r),h] at q
  exact q

open Classical Finset C183Cold C183X C183Dipole in
theorem wrong_empty_fraction {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (jt : t ≤ J)
    (a : Mark L) {R : ℕ} (r : R ≤ L) (R0 : 0 < R) (sign : Bool) :
    wrongEmptyMass β J t a r sign / emptyMass β J t a r sign ≤
      2*Real.exp (-(β*(J-t))*((L:ℝ)^2/(2*(R:ℝ)))+
        2*(L:ℝ)^2*Real.exp (-(β*(J-t)))) := by
  have d : 0<2*(R:ℝ) := by positivity
  have nn : 0≤wrongEmptyMass β J t a r sign := by
    unfold wrongEmptyMass
    apply sum_nonneg
    intro s _
    split
    · exact (weight_positive β J t a s).le
    · exact le_rfl
  calc
    _ ≤ wrongEmptyMass β J t a r sign := div_le_self nn (empty_has_ground t0 a r sign)
    _ ≤ ∑ s : Mark L,if (L:ℝ)^2/(2*(R:ℝ))≤
      ((cutBonds s).card:ℝ) then coldWeight β J t a s else 0 := by
      unfold wrongEmptyMass
      apply sum_le_sum
      intro s _
      split
      · rename_i wn
        obtain ⟨⟨short,e⟩,bad⟩ := wn
        have k := wrong_empty_perimeter s r short (e ▸ bad)
        have h : (L:ℝ)^2≤(2*(R:ℝ))*((cutBonds s).card:ℝ) := by
          rw [pow_two]
          exact_mod_cast k
        rw [ite_eq_left ((div_le_iff₀ d).mpr (by rw [mul_comm]; exact h))]
      · split
        · exact (weight_positive β J t a s).le
        · exact le_rfl
    _ ≤ _ := native_perimeter_tail β0 t0 jt a

open Classical Finset C183Cold C183X C183Dipole in
/-- Exponential suppression at the original short cutoff; the displayed
finite scalar condition is verified below for the original cold regime. -/
theorem wrong_empty_exponential {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (jt : t ≤ J)
    (a : Mark L) {R : ℕ} (r : R ≤ L) (R0 : 0 < R) (sign : Bool)
    (cold : 8 * (R : ℝ) * Real.exp (-(β * (J - t))) ≤ β * (J - t)) :
    wrongEmptyMass β J t a r sign / emptyMass β J t a r sign ≤
      2*Real.exp (-(β*(J-t))*(L:ℝ)^2/(4*(R:ℝ))) := by
  apply (wrong_empty_fraction β0 t0 jt a r R0 sign).trans
  gcongr
  have rp : 0<(R:ℝ) := by exact_mod_cast R0
  have h : 2*Real.exp (-(β*(J-t)))≤β*(J-t)/(4*(R:ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [cold])
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (L:ℝ))
  calc
    _ = -(β*(J-t))*(L:ℝ)^2/(4*(R:ℝ))+
      (L:ℝ)^2*(2*Real.exp (-(β*(J-t)))-β*(J-t)/(4*(R:ℝ))) := by ring
    _ ≤ _ := by linarith only [h']

open Classical Finset C183Cold C183X C183Dipole in
/-- The scalar cold threshold is derived with only the elementary quadratic
exponential lower bound. It does not restrict log L / β. -/
theorem square_cutoff_condition {β d : ℝ} (b : 1 ≤ β) (dp : 0 < d)
    (large : 32 / d ^ 3 ≤ β) :
    8*(⌈β^2⌉₊:ℝ)*Real.exp (-(β*d))≤β*d := by
  let z := β*d
  have zp : 0<z := mul_pos (by linarith) dp
  have c : (⌈β^2⌉₊:ℝ)≤2*β^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg β)
    have q := mul_nonneg (show 0≤β-1 by linarith) (show 0≤β+1 by linarith)
    linarith
  have small : (32:ℝ)≤β*d^3 := (div_le_iff₀ (pow_pos dp 3)).mp large
  have e : 8*(⌈β^2⌉₊:ℝ)≤z*Real.exp z := by
    calc
      _ ≤ 16*β^2 := by linarith only [c]
      _ ≤ z*(z^2/2) := by
        have E := mul_le_mul_of_nonneg_right small (sq_nonneg β)
        dsimp [z]
        linarith only [E]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.quadratic_le_exp_of_nonneg zp.le]) zp.le
  have q := mul_le_mul_of_nonneg_right e (Real.exp_pos (-z)).le
  rw [show z*Real.exp z*Real.exp (-z)=z from by
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]] at q
  exact q

open Classical Finset C183Cold C183X C183Dipole in
/-- Original DRE9's deterministic wrong-sign/tie bound for its literal
cutoff R = ceil(β²), relative to each actual homogeneous empty-wall gas. -/
theorem native_wrong_empty_square_cutoff {β J t : ℝ} (b : 1 ≤ β) (t0 : 0 ≤ t)
    (strict : t < J) (large : 32 / (J - t) ^ 3 ≤ β) (a : Mark L)
    (r : ⌈β ^ 2⌉₊ ≤ L) (sign : Bool) :
    wrongEmptyMass β J t a r sign / emptyMass β J t a r sign ≤
      2*Real.exp (-(β*(J-t))*(L:ℝ)^2/(4*(⌈β^2⌉₊:ℝ))) := by
  have R0 : 0<⌈β^2⌉₊ := Nat.ceil_pos.mpr (sq_pos_of_pos (by linarith))
  exact wrong_empty_exponential (by linarith) t0 strict.le a r R0 sign
    (square_cutoff_condition b (sub_pos.mpr strict) large)

open Classical Finset C183Cold C183X C183Dipole in
/-- On the original side-length window this part of the transfer is already
O(exp(-c β³)), without any exceptional disorder event. -/
theorem native_wrong_empty_original_regime {β J t : ℝ} (b : 1 ≤ β) (t0 : 0 ≤ t)
    (strict : t < J) (large : 32 / (J - t) ^ 3 ≤ β) (a : Mark L)
    (side : 4 * ⌈β ^ 2⌉₊ < L) (sign : Bool) :
    wrongEmptyMass β J t a (by omega : ⌈β^2⌉₊≤L) sign /
      emptyMass β J t a (by omega : ⌈β^2⌉₊≤L) sign ≤
      2*Real.exp (-(J-t)*β^3) := by
  have R0 : 0<⌈β^2⌉₊ := Nat.ceil_pos.mpr (sq_pos_of_pos (by linarith))
  have p : 0<(⌈β^2⌉₊:ℝ) := by exact_mod_cast R0
  have rr : β^2≤(⌈β^2⌉₊:ℝ) := Nat.le_ceil _
  have sh : 4*(⌈β^2⌉₊:ℝ)≤(L:ℝ) := by exact_mod_cast side.le
  have au : (⌈β^2⌉₊:ℝ)≤(L:ℝ)^2/(4*(⌈β^2⌉₊:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg ((L:ℝ)-2*(⌈β^2⌉₊:ℝ)),
      mul_nonneg (sub_nonneg.mpr sh) (show 0≤(⌈β^2⌉₊:ℝ) from p.le)]
  have q := mul_le_mul_of_nonpos_left (rr.trans au)
    (show -(β*(J-t))≤0 from neg_nonpos.mpr (mul_nonneg (by linarith) (sub_pos.mpr strict).le))
  apply (native_wrong_empty_square_cutoff b t0 strict large a (by omega) sign).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  calc
    _ = -(β*(J-t))*((L:ℝ)^2/(4*(⌈β^2⌉₊:ℝ))) := by ring
    _ ≤ -(β*(J-t))*β^2 := q
    _ = _ := by ring

end
end C183Walls
