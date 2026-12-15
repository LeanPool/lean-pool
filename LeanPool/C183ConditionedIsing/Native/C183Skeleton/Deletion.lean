/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Skeleton.Geometry

/-! Remove only the genuine short wall pockets. The retained field is
exactly the union of the long components as one coboundary, even when a
long component winds. The field energy is split on the original cuts. -/

@[expose] public section

namespace C183Skeleton
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The grid difference across the indicated oriented torus bond. -/
def gradient (g : Grid L) (e : Bond L) : F₂ :=
  if e.1 then vertical g e.2.1 e.2.2 else horizontal g e.2.1 e.2.2

open Classical Finset C183Cold C183Walls C183X C183Dipole in
omit [NeZero L] in
theorem gradient_sub (g h : Grid L) (e : Bond L) :
    gradient (g-h) e=gradient g e-gradient h e := by
  cases hp : e.1 <;> simp [gradient,hp,vertical,horizontal,Pi.sub_apply] <;> abel

open Classical Finset C183Cold C183Walls C183X C183Dipole in
omit [NeZero L] in
theorem gradient_sum {K : Type*} (A : Finset K) (g : K → Grid L) (e : Bond L) :
    gradient (∑ k∈A,g k) e=∑ k∈A,gradient (g k) e := by
  cases hp : e.1 <;> simp [gradient,hp,vertical,horizontal,Finset.sum_apply,Finset.sum_sub_distrib]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The cut bonds in domain-wall components of size at least `R`. -/
def longCuts (s : Mark L) (R : ℕ) : Finset (Bond L) :=
  univ.filter (fun e => ∃ he : flux s e≠0,R≤(wallBonds s (wallOf s ⟨e,he⟩)).card)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem long_subset_cuts (s : Mark L) (R : ℕ) : longCuts s R ⊆ cutBonds s := by
  intro e h
  obtain ⟨he,_⟩ := (mem_filter.mp h).2
  exact (mem_cut _ _).mpr he

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The sum of the pocket fillings of all wall components smaller than `R`. -/
def shortFilling (s : Mark L) {R : ℕ} (r : R ≤ L) : Grid L :=
  ∑ c : Wall s, if sh : (wallBonds s c).card<R then pocket s c (sh.trans_le r) else 0

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem short_fill_gradient (s : Mark L) {R : ℕ} (r : R ≤ L) (e : Bond L) :
    gradient (shortFilling s r) e=if e∈longCuts s R then 0 else flux s e := by
  have comp (c : Wall s) :
      gradient (if sh : (wallBonds s c).card<R then pocket s c (sh.trans_le r) else 0) e =
      if (wallBonds s c).card<R then C183Walls.restrict s c e else 0 := by
    by_cases hc : (wallBonds s c).card<R
    · have fp := pocket_spec s c (hc.trans_le r)
      rw [dite_eq_left hc,ite_eq_left hc]
      cases e with
      | mk z p =>
        cases z
        · simpa [gradient,wallH] using congrFun (congrFun fp.1 p.1) p.2
        · simpa [gradient,wallV] using congrFun (congrFun fp.2.1 p.1) p.2
    · rw [dite_eq_right hc,ite_eq_right hc]
      simp [gradient,vertical,horizontal]
  unfold shortFilling
  rw [gradient_sum]
  simp_rw [comp]
  by_cases h : flux s e=0
  · have no : e∉longCuts s R := fun t => (mem_filter.mp t).2.elim (fun q _ => q h)
    simp [h,no,C183Walls.restrict]
  · let w := wallOf s ⟨e,h⟩
    have atw : e∈wallBonds s w := (mem_wall _ _ _).mpr ⟨h,rfl⟩
    have atlong : e∈longCuts s R ↔ R≤(wallBonds s w).card := by
      simp [longCuts,w,h]
    rw [sum_eq_single w,C183Walls.restrict,ite_eq_left atw]
    · by_cases q : (wallBonds s w).card<R
      · simp [q, show e∉longCuts s R from fun he => (not_le_of_gt q) (atlong.mp he)]
      · simp [q,atlong.mpr (not_lt.mp q)]
    · intro c _ ne
      have no : e∉wallBonds s c := by
        intro hc
        obtain ⟨_,oc⟩ := (mem_wall _ _ _).mp hc
        exact ne oc.symm
      simp [C183Walls.restrict,no]
    · intro no; exact (no (mem_univ _)).elim

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The spin configuration obtained by removing the short pocket filling. -/
def longBackground (s : Mark L) {R : ℕ} (r : R ≤ L) : Mark L :=
  fun x y=>decode (bits s x y-shortFilling s r x y)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem long_background_bits (s : Mark L) {R : ℕ} (r : R ≤ L) :
    bits (longBackground s r)=bits s-shortFilling s r := by
  funext x y
  exact bval_decode _

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem long_background_recover (s : Mark L) {R : ℕ} (r : R ≤ L) :
    bits (longBackground s r)+shortFilling s r=bits s := by
  rw [long_background_bits,sub_add_cancel]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem long_background_cuts (s : Mark L) {R : ℕ} (r : R ≤ L) :
    cutBonds (longBackground s r)=longCuts s R := by
  ext e
  rw [mem_cut]
  change gradient (bits (longBackground s r)) e≠0 ↔ e∈longCuts s R
  rw [long_background_bits,gradient_sub,short_fill_gradient]
  change flux s e-(if e∈longCuts s R then 0 else flux s e)≠0 ↔ e∈longCuts s R
  by_cases h : e∈longCuts s R
  · simp only [h,ite_true,sub_zero,iff_true]
    exact (mem_cut _ _).mp (long_subset_cuts s R h)
  · simp [h]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem inverted_same_cuts (s : Mark L) : cutBonds (invert s)=cutBonds s := by
  ext e
  rw [mem_cut,mem_cut]
  cases h : e.1 <;> simp only [flux,h,Bool.false_eq_true,ite_true,ite_false,
    vertical,horizontal,bits,invert,rowAction]
  · cases s e.2.1 e.2.2 <;> cases s (e.2.1+1) e.2.2 <;> simp [bval,turn]
  · cases s e.2.1 e.2.2 <;> cases s e.2.1 (e.2.2+1) <;> simp [bval,turn]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem same_bonds_two_backgrounds {u v : Mark L} (h : cutBonds u = cutBonds v) :
    u=v ∨ u=invert v := by
  by_cases b : u 0 0=v 0 0
  · exact Or.inl (code_injective (Prod.ext b h))
  · have bi : u 0 0=invert v 0 0 := by
      simp only [invert,rowAction]
      cases hu : u 0 0 <;> cases hv : v 0 0 <;> simp_all [turn]
    have e : cutBonds u=cutBonds (invert v) := h.trans (inverted_same_cuts v).symm
    exact Or.inr (code_injective (Prod.ext bi e))

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The mark times the tail-minus-head spin difference on a horizontal bond. -/
def bondRead (a s : Mark L) (e : Bond L) : ℝ :=
  if e.1 then 0 else spin (a e.2.1 e.2.2)*
    (spin (s e.2.1 e.2.2)-spin (s (e.2.1+1) e.2.2))

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The exchange penalty and field contribution from the selected cut bonds in the Boltzmann
exponent. -/
def pieceEnergy (β J t : ℝ) (a s : Mark L) (B : Finset (Bond L)) : ℝ :=
  -2*β*J*(B.card:ℝ)+β*t*∑ e∈B,bondRead a s e

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem cut_field_exact (t : ℝ) (a s : Mark L) :
    interaction t a s = t*∑ e∈cutBonds s,bondRead a s e := by
  rw [field_periodic_summation,cutBonds,Finset.sum_filter]
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have hz (p : Point L) : (if flux s (true,p)≠0 then bondRead a s (true,p) else 0)=0 := by
    by_cases h : flux s (true,p)≠0 <;> simp [h,bondRead]
  simp only [hz,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change _ = if flux s (false,(x,y))≠0 then bondRead a s (false,(x,y)) else 0
  by_cases b : s (x+1) y=s x y
  · have z : flux s (false,(x,y))=0 := by simp [flux,horizontal,bits,b]
    simp [b,z]
  · have nz : flux s (false,(x,y))≠0 := by
      change bval (s (x+1) y)-bval (s x y)≠0
      exact fun e => b (bval_inj (sub_eq_zero.mp e))
    simp [nz,bondRead]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem cold_piece_division (β J t : ℝ) (a s : Mark L) (R : ℕ) :
    coldWeight β J t a s =
      Real.exp (pieceEnergy β J t a s (longCuts s R)) *
      Real.exp (pieceEnergy β J t a s (cutBonds s \ longCuts s R)) := by
  have sub := long_subset_cuts s R
  have parts := sum_sdiff (f:=bondRead a s) sub
  have cards := card_sdiff_add_card_eq_card sub
  have rc : (((cutBonds s \ longCuts s R).card:ℕ):ℝ)+(longCuts s R).card=(cutBonds s).card := by
    exact_mod_cast cards
  rw [coldWeight,←Real.exp_add]
  apply congrArg Real.exp
  unfold nativeExponent groundExponent pieceEnergy
  rw [exchange_periodic_cuts,←actual_perimeter,cut_field_exact]
  rw [←rc,←parts]
  ring

open Classical Finset C183Cold C183Walls C183X C183Dipole in
omit [NeZero L] in
theorem piece_energy_upper {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (a s : Mark L)
    (B : Finset (Bond L)) : pieceEnergy β J t a s B ≤ -2*β*(J-t)*(B.card:ℝ) := by
  have one (e : Bond L) : bondRead a s e≤2 := by
    unfold bondRead
    by_cases z : e.1
    · simp [z]
    · simp only [z]
      calc
        _ ≤ |spin (a e.2.1 e.2.2)*(spin (s e.2.1 e.2.2)-spin (s (e.2.1+1) e.2.2))| := le_abs_self _
        _ ≤ _ := by
          simp only [abs_mul,spin_mag,one_mul,jump_difference]; linarith
            [jump_le_one (s e.2.1 e.2.2) (s (e.2.1+1) e.2.2)]
  have h : ∑ e∈B,bondRead a s e ≤ (B.card:ℝ)*2 := by
    simpa using (sum_le_sum (s:=B) (g:=fun _=> (2:ℝ)) (fun e _=>one e))
  have q := mul_le_mul_of_nonneg_left h (mul_nonneg β0 t0)
  unfold pieceEnergy
  nlinarith only [q]

end
end C183Skeleton
