/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredHelper

/-! Point-dependent contact/product native attainment, with literal spectral
bounds and exact summed input budget. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.TailoredChord
open C003B.BlockGap C149.DRE44OnePlane C149.GeneralRateProfile
open C149.GeneralQubitScalar C149.TailoredWeights C149.TailoredNativeSum C149.TailoredHelper
open C149.RankSharpPlanes

/-- Package a plane witness as a tailored witness for `tau p q` with the same generators and
rates. -/
def fromPlane {p q c alpha beta x y : ℝ} {r : ℕ}
    (A : PlaneWitness p q c alpha beta x y r) :
    Witness (tau p q) c alpha beta x y :=
  ⟨A.C,A.E0,A.E1,A.g0,A.g1,A.feasible,A.input_eq,A.output_eq⟩

lemma sum_const_blocks (M L : ℕ) (hM : 0 < M) (hL : 0 < L) (theta x y : ℝ) :
    (∑ i : Fin M ⊕ Fin L,
      Sum.elim (fun _ => theta/(M:ℝ)*x) (fun _ => (1-theta)/(L:ℝ)*y) i)=
      theta*x+(1-theta)*y := by
  have hMr : (M:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hLr : (L:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hL)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hMr,hLr]

/-- At any genuine interior chord fraction the source's actual contact plane
and a tracial product plane combine into a finite faithful helper. Its
ordinary trace is one and its actual matrix spectral interval has ratio p/q. -/
theorem exists_chord_native (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) (theta : ℝ) (ht0 : 0 < theta) (ht1 : theta < 1) :
    ∃ M L : ℕ, 0<M ∧ 0<L ∧
      (helper P.p P.q theta M L).PosDef ∧
      trace (helper P.p P.q theta M L)=1 ∧
      (P.q*(theta/(M:ℝ))) • (1 : Matrix _ _ ℂ)≤helper P.p P.q theta M L ∧
      helper P.p P.q theta M L≤(P.p*(theta/(M:ℝ))) • (1 : Matrix _ _ ℂ) ∧
      Nonempty (Witness (helper P.p P.q theta M L) P.c P.alpha P.beta
        (theta*P.contactInput hqp hc hab+(1-theta)*P.beta)
        (theta*P.H (P.contactInput hqp hc hab)+(1-theta)*(P.a*P.beta))) := by
  obtain ⟨M,L,hM,hL,hlo,hhi⟩ := exists_multiplicities P.p P.q theta P.hq hqp ht0 ht1
  have hspec := helper_spectral P.p P.q theta M L P.hq hqp ht0 hM hlo hhi
  refine ⟨M,L,hM,hL,hspec.1,helper_trace P.p P.q theta M L P.hpq hM hL,
    hspec.2.1,hspec.2.2,?_⟩
  let z := P.contactAngle hqp hc hab
  have hzlo : 4*P.p*P.q≤z := le_trans P.zs_mem.1 (P.contactAngle_mem hqp hc hab).1.le
  have hzhi : z≤1 := (P.contactAngle_mem hqp hc hab).2.le
  obtain ⟨AP⟩ := exists_one_plane P.p P.q P.c P.alpha P.beta z
    P.hp P.hq hqp P.hpq P.hc P.hc1 P.ha P.hab hzlo hzhi
  have hout : P.H (P.contactInput hqp hc hab)=P.Y z := by
    rw [Params.contactInput,P.H_curved_at_capacity z
      ⟨(P.contactAngle_mem hqp hc hab).1.le,hzhi⟩,P.Y_eq]
  let A : Witness (tau P.p P.q) P.c P.alpha P.beta
      (P.contactInput hqp hc hab) (P.H (P.contactInput hqp hc hab)) := by
    rw [hout]
    exact fromPlane AP
  obtain ⟨BP⟩ := exists_zero_plane (1/2) (1/2) P.c P.alpha P.beta
    (by norm_num) (by norm_num) (by norm_num) P.hc P.hc1 P.ha.le P.beta_pos.le
  let B : Witness (tau (1/2) (1/2)) P.c P.alpha P.beta P.beta (P.a*P.beta) := fromPlane BP
  let x : Fin M ⊕ Fin L → ℝ := Sum.elim
    (fun _ => theta/(M:ℝ)*P.contactInput hqp hc hab)
    (fun _ => (1-theta)/(L:ℝ)*P.beta)
  let y : Fin M ⊕ Fin L → ℝ := Sum.elim
    (fun _ => theta/(M:ℝ)*P.H (P.contactInput hqp hc hab))
    (fun _ => (1-theta)/(L:ℝ)*(P.a*P.beta))
  have hw : ∀ i, Witness (localHelper P.p P.q theta M L i) P.c P.alpha P.beta (x i) (y i) := by
    intro i
    cases i with
    | inl j =>
      exact witnessSmul (tau P.p P.q) P.c P.alpha P.beta _ _ (theta/(M:ℝ)) P.hc P.hc1
        (by positivity) A
    | inr j =>
      exact witnessSmul (tau (1/2) (1/2)) P.c P.alpha P.beta _ _ ((1-theta)/(L:ℝ)) P.hc P.hc1
          (div_nonneg (by linarith) (by positivity)) B
  have hx := sum_const_blocks M L hM hL theta (P.contactInput hqp hc hab) P.beta
  have hy := sum_const_blocks M L hM hL theta (P.H (P.contactInput hqp hc hab)) (P.a*P.beta)
  have W := witnessSum (localHelper P.p P.q theta M L) P.c P.alpha P.beta x y P.hc P.hc1 hw
  rw [hx,hy] at W
  exact ⟨W⟩

end C149.TailoredChord
