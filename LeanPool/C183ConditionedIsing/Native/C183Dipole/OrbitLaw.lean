/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Dipole

/-! Equal-weight product law and exact finite conditional law on an
actual unsigned dipole fiber. Adaptive and deterministic codes differ. -/

@[expose] public section

noncomputable section
namespace C183Dipole
variable {L : ℕ} [NeZero L]

open Classical Finset in
/-- The uniform average of a real function over a finite type. -/
def fairAvg {U : Type*} [Fintype U] (f : U → ℝ) :=
  (∑ u,f u)/(Fintype.card U:ℝ)

open Classical Finset in
/-- The uniform average of an observable over the specified absolute-field fiber. -/
def conditionalFair (t : ℝ) (a : Mark L) (f : Mark L → ℝ) :=
  fairAvg (fun b : {b : Mark L // absField t b=absField t a}=>f b.val)

open Classical Finset in
/-- The uniform average of the indicator of a finite-type event. -/
def fairEvent {U : Type*} [Fintype U] (A : Set U) : ℝ :=
  fairAvg (fun u=>if u∈A then 1 else 0)

open Classical Finset in
theorem avg_equiv {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) (f : V → ℝ) :
    fairAvg (fun u=>f (e u))=fairAvg f := by
  unfold fairAvg
  rw [e.sum_comp, Fintype.card_congr e]

open Classical Finset in
theorem orientation_count : Fintype.card (Code L)=2^L := by
  simp [Code,ZMod.card]

open Classical Finset in
theorem mark_count : Fintype.card (Mark L)=2^(L*L) := by
  simp [Mark,ZMod.card,pow_mul]

open Classical Finset in
theorem actual_fiber_count {t : ℝ} (t0 : 0 < t) (a : Mark L) :
    Fintype.card {b : Mark L // absField t b=absField t a}=2^L := by
  rw [←Fintype.card_congr (fiberEquiv t0 a),orientation_count]

open Classical Finset in
theorem fair_code_preserves (s : Code L) (f : Mark L → ℝ) :
    fairAvg (fun a=>f (rowAction s a))=fairAvg f :=
  avg_equiv ((rowAction_involution s).toPerm (rowAction s)) f

open Classical Finset in
theorem conditional_orientation {t : ℝ} (t0 : 0 < t) (a : Mark L) (f : Mark L → ℝ) :
    conditionalFair t a f=fairAvg (fun s : Code L=>f (rowAction s (canon a))) := by
  symm
  exact avg_equiv (fiberEquiv t0 a) (fun b=>f b.val)

open Classical Finset in
theorem average_one_site_pattern {U : Type*} [Fintype U] [DecidableEq U] (f : U → Bool → ℝ) :
    fairAvg (fun w : U→Bool=>∏ i,f i (w i))=
      ∏ i,(f i false+f i true)/2 := by
  unfold fairAvg
  rw [←Fintype.prod_sum f,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have h (i : U) : (∑ b : Bool,f i b)=f i false+f i true := by
    rw [Fintype.sum_bool]
    ring
  simp_rw [h]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]

open Classical Finset in
theorem conditional_cylinder_exact {t : ℝ} (t0 : 0 < t) (a : Mark L) (f : ZMod L → Bool → ℝ) :
    conditionalFair t a (fun b=>∏ y,f y (orientation b y))=
      ∏ y,(f y false+f y true)/2 := by
  rw [conditional_orientation t0]
  simp_rw [act_on_canonical]
  exact average_one_site_pattern f

open Classical Finset in
theorem conditional_exactly_one_code {t : ℝ} (t0 : 0 < t) (a : Mark L) (s : Code L) :
    conditionalFair t a (fun b=>if orientation b=s then 1 else 0)=((2:ℝ)^L)⁻¹ := by
  rw [conditional_orientation t0]
  simp_rw [act_on_canonical]
  simp [fairAvg,one_div]

open Classical Finset in
theorem fair_fiber_ratio {t : ℝ} (a : Mark L) (f : Mark L → ℝ) :
    conditionalFair t a f =
      fairAvg (fun b=>if absField t b=absField t a then f b else 0)/
      fairAvg (fun b=>if absField t b=absField t a then 1 else 0) := by
  let p (b : Mark L) := absField t b=absField t a
  have E (g : Mark L→ℝ) : (∑ b,if p b then g b else 0)=∑ b : {b : Mark L // p b},g b.val := by
    rw [←sum_filter,←Finset.sum_subtype_eq_sum_filter]
    congr 1
    ext b
    simp
  unfold conditionalFair fairAvg
  change (∑ b : {b : Mark L // p b},f b.val)/(Fintype.card {b : Mark L // p b}:ℝ)=
    ((∑ b,if p b then f b else 0)/(Fintype.card (Mark L):ℝ))/
      ((∑ b,if p b then (1:ℝ) else 0)/(Fintype.card (Mark L):ℝ))
  rw [E f,E (fun _=>1),sum_const,card_univ,nsmul_eq_mul,mul_one,mark_count,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div_div_cancel_right₀ (by positivity : (2:ℝ)^(L*L)≠0)]

open Classical Finset in
theorem selected_orientation_not_fair {t : ℝ} (t0 : 0 < t) (a : Mark L) (s : Code L) :
    conditionalFair t a (fun b=>if orientation b=s then 1 else 0)<1 := by
  rw [conditional_exactly_one_code t0]
  apply inv_lt_one_of_one_lt₀
  have h : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
  exact one_lt_pow₀ (by norm_num) h.ne'

end C183Dipole
