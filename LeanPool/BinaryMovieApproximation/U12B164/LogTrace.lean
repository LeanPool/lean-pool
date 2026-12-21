/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.BlockCharge
public import LeanPool.BinaryMovieApproximation.U12B161.HeldReverse

/-! Exact original stationary-flux log-likelihood ratio on a held
microscopic trace. The complete exit clock cancels in both orders. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal U12B161 Set
open A62U12.Path hiding flux
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Sum of stationary edge affinities along a timed state itinerary. -/
def pathAffinity : X→List (ℝ×X)→ℝ
  | _,[]=>0
  | i,(_,j)::ls=>affinityQ C i j+pathAffinity j ls

omit [DecidableEq X] in
theorem rate_tilt_exact (i j : X) :
    Real.exp (affinityQ C i j)*(reversedRival C).rate i j=C.rate i j := by
  by_cases pos : 0<C.rate i j
  · have rev := C.reciprocal _ _ pos
    change Real.exp (Real.log ((C.π i*C.rate i j)/(C.π j*C.rate j i)))*(C.π j*C.rate j i/C.π i)=_
    rw [Real.exp_log (div_pos (mul_pos (C.positive _) pos) (mul_pos (C.positive _) rev))]
    field_simp [(C.positive i).ne',(C.positive j).ne',rev.ne']
  · have z : C.rate i j=0 := le_antisymm (le_of_not_gt pos) (C.nonneg ..)
    have w : C.rate j i=0 := le_antisymm (le_of_not_gt (fun h=>pos
      (C.reciprocal _ _ h))) (C.nonneg ..)
    change Real.exp (affinityQ C i j)*(C.π j*C.rate j i/C.π i)=_
    simp [z,w]

omit [DecidableEq X] in
theorem trace_tilt_exact (x : X) (r : ℝ) (ls : List (ℝ × X)) :
    Real.exp (pathAffinity C x ls) * horizonD (reversedRival C) 0 r x ls =
      horizonD C 0 r x ls := by
  classical
  induction ls generalizing x with
  | nil => simp [pathAffinity, horizonD, reversed_escape_eq]
  | cons a ls ih =>
    rcases a with ⟨s, j⟩
    simp only [pathAffinity, Real.exp_add, horizonD, zero_mul, add_zero, perturbed, mul_one,
      reversed_escape_eq]
    rw [show ∀ a b h c t : ℝ, a * b * (h * c * t) = h * (a * c) * (b * t) by intros; ring,
      rate_tilt_exact]
    congr 1
    simpa only [horizonD] using ih j

omit [DecidableEq X] in
theorem endpoint_support (i : Inside d) : 0<entering C d i ↔ 0<totalExit C d i := by
  have in0 (j : X) : 0≤(if d j then 0 else flux C j i) := by
    split
    · rfl
    · exact mul_nonneg (C.positive _).le (C.nonneg ..)
  have out0 (j : X) : 0≤(if d j then 0 else C.rate i j) := by
    split
    · rfl
    · exact C.nonneg ..
  unfold entering totalExit
  rw [Finset.sum_pos_iff_of_nonneg (fun j _=>in0 j),Finset.sum_pos_iff_of_nonneg (fun j _=>out0 j)]
  constructor
  · rintro ⟨j,hj,pos⟩
    refine ⟨j,hj,?_⟩
    by_cases j0 : d j=true
    · simp [j0] at pos
    · simp only [ite_eq_right j0] at pos ⊢
      exact C.reciprocal _ _ (pos_of_mul_pos_right pos (C.positive j).le)
  · rintro ⟨j,hj,pos⟩
    refine ⟨j,hj,?_⟩
    by_cases j0 : d j=true
    · simp [j0] at pos
    · simp only [ite_eq_right j0] at pos ⊢
      exact mul_pos (C.positive _) (C.reciprocal _ _ pos)

/-- Ratio of stationary entrance flux to stationary exit flux at the specified inside state. -/
def endpointRatio (i : Inside d) : ℝ := entering C d i/(C.π i*totalExit C d i)

omit [DecidableEq X] in
/-- This is log(L/R) at every positive held trace. It uses the exact
literal order reversal, with the unselected stationary entrance and
exit marginals, and has precisely the original opposite endpoint signs. -/
theorem held_log_likelihood (i j : Inside d) (l r : ℝ) (ls : List (X × ℝ))
    (p : 0 < blockTraceDensity C d i j r (departures j l ls)) :
    Real.log (blockTraceDensity C d i j r (departures j l ls)/
      blockTraceDensity C d j i l (departures i r ls.reverse))=
      pathAffinity C i (departures j l ls)+
        (Real.log (endpointRatio C d i)-Real.log (endpointRatio C d j)) := by
  classical
  let R:=reversedRival C
  let route:=departures (j:X) l ls
  let F:=horizonD C 0 r i route
  let G:=horizonD R 0 r i route
  change 0<entering C d i*F*totalExit C d j at p
  have Fn : 0≤F := native_horizon_nonneg C r i route
  have jf := totalExit_nonneg C d j
  have fi := entering_nonneg C d i
  have ip : 0<entering C d i := pos_of_mul_pos_left
    (pos_of_mul_pos_left p jf) Fn
  have jp : 0<totalExit C d j := pos_of_mul_pos_right p (mul_nonneg fi Fn)
  have iE := (endpoint_support C d i).mp ip
  have jI := (endpoint_support C d j).mpr jp
  have expF : Real.exp (pathAffinity C i route)*G=F := trace_tilt_exact C i r route
  have Fp : 0<F := pos_of_mul_pos_right (pos_of_mul_pos_left p jf) fi
  have Gp : 0<G := pos_of_mul_pos_right (expF ▸ Fp) (Real.exp_pos _).le
  have e : totalExit R d j=entering C d j/C.π j := by
    apply (eq_div_iff (C.positive j).ne').mpr
    rw [mul_comm]
    exact reverse_exit_weight C d j
  have rp (i : Inside d) (hi : 0<entering C d i) (he : 0<totalExit C d i) :
      0<endpointRatio C d i := div_pos hi (mul_pos (C.positive _) he)
  rw [←held_block_reversal C d,blockTraceDensity,blockTraceDensity,
    reverse_entrance_weight C d]
  change Real.log ((entering C d i*F*totalExit C d j)/
    (C.π i*totalExit C d i*G*totalExit R d j))=_
  rw [e,←expF]
  rw [show (entering C d i*(Real.exp (pathAffinity C i route)*G)*totalExit C d j)/
      (C.π i*totalExit C d i*G*(entering C d j/C.π j))=
      Real.exp (pathAffinity C i route)*(endpointRatio C d i/endpointRatio C d j) by
    unfold endpointRatio
    field_simp [jI.ne',iE.ne',jp.ne',Gp.ne',(C.positive i).ne',(C.positive j).ne']]
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (rp i ip iE) (rp j jI jp)).ne',
    Real.log_exp,Real.log_div (rp i ip iE).ne' (rp j jI jp).ne']

end
end U12B164
