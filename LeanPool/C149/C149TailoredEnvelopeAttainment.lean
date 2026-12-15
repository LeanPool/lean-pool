/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredChord
public import LeanPool.C149.C149TailoredFiniteTransport
public import LeanPool.C149.C149GeneralQubitProfileLower

/-! Every point of the literal envelope is a native value of some finite
faithful trace-one helper, whose spectrum is permitted to depend on the point.
The spectral certificate is explicit; no fixed-spectrum concavification is used. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.TailoredEnvelopeAttainment
open C003B.BlockGap C149.DRE44OnePlane C149.GeneralRateProfile
open C149.GeneralQubitScalar C149.TailoredWeights C149.TailoredNativeSum
open C149.TailoredHelper C149.TailoredChord C149.TailoredFiniteTransport
open C149.GeneralQubitProfileLower C149.GeneralProfileAttainment
open C149.DRE44.QubitFaithfulExactLower C149.RankSharpPlanes

/-- A finite faithful helper carrying an actual envelope native value.
The same spectral scale bounds both ends, so its condition number is ≤p/q. -/
def Attainment (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) (xi : ℝ) : Prop :=
  ∃ n : ℕ, 0<n ∧ ∃ tau : Matrix (Fin n) (Fin n) ℂ,
    tau.PosDef ∧ trace tau=1 ∧ ∃ scale : ℝ, 0<scale ∧
    (P.q*scale) • (1 : Matrix (Fin n) (Fin n) ℂ)≤tau ∧
    tau≤(P.p*scale) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    P.envelope hqp hc hab xi∈rateValues tau P.c P.alpha P.beta xi

lemma qubit_attainment (P : Params) (xi y : ℝ)
    (hy : y ∈ rateValues (tau P.p P.q) P.c P.alpha P.beta xi) :
    ∃ n : ℕ, 0<n ∧ ∃ tau' : Matrix (Fin n) (Fin n) ℂ,
      tau'.PosDef ∧ trace tau'=1 ∧ ∃ scale : ℝ, 0<scale ∧
      (P.q*scale) • (1 : Matrix (Fin n) (Fin n) ℂ)≤tau' ∧
      tau'≤(P.p*scale) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      y∈rateValues tau' P.c P.alpha P.beta xi := by
  have ht := tau_faithful P.p P.q P.hp P.hq P.hpq
  have hi := tau_interval P.p P.q P.hqp
  refine ⟨2,by norm_num,tau P.p P.q,ht.1,ht.2,1,by norm_num,?_,?_,hy⟩
  · simpa using hi.1
  · simpa using hi.2

/-- Every nonnegative point on the actual manuscript envelope has a finite
native realization. The chosen spectrum may vary with xi. -/
theorem exists_attainment (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) (xi : ℝ) (hxi : 0 ≤ xi) : Attainment P hqp hc hab xi := by
  by_cases hbefore : xi≤P.contactInput hqp hc hab
  · have he : profile (tau P.p P.q) P.c P.alpha P.beta xi=P.H xi :=
      profile_eq_literalH P.p P.q P.c P.alpha P.beta xi P.hp P.hq P.hqp P.hpq
        P.hc P.hc1 P.ha P.hab hxi
    have hy := profile_mem_rateValues (tau P.p P.q) P.c P.alpha P.beta xi
      (tau_faithful P.p P.q P.hp P.hq P.hpq).1.posSemidef P.hc P.hc1 P.ha.le P.hab hxi
    rw [he,←P.envelope_before hqp hc hab xi hbefore] at hy
    exact qubit_attainment P xi _ hy
  · by_cases hafter : P.beta≤xi
    · obtain ⟨B⟩ := exists_zero_plane P.p P.q P.c P.alpha P.beta
        P.hp P.hq P.hpq P.hc P.hc1 P.ha.le P.beta_pos.le
      have hy := rateValues_mono_budget (tau P.p P.q) P.c P.alpha P.beta P.beta xi hafter
        (witness_mem _ _ _ _ _ _ (fromPlane B))
      have he : P.envelope hqp hc hab xi=(1-P.c^2)*P.beta := P.envelope_after hqp hc hab xi hafter
      rw [←he] at hy
      exact qubit_attainment P xi _ hy
    · have hleft : P.contactInput hqp hc hab<xi := lt_of_not_ge hbefore
      have hright : xi<P.beta := lt_of_not_ge hafter
      let theta := (P.beta-xi)/(P.beta-P.contactInput hqp hc hab)
      have hgap : 0<P.beta-P.contactInput hqp hc hab := sub_pos.mpr (P.contactInput_lt_beta
        hqp hc hab)
      have ht0 : 0<theta := div_pos (sub_pos.mpr hright) hgap
      have ht1 : theta<1 := by
        dsimp [theta]
        apply (div_lt_one hgap).mpr
        linarith
      obtain ⟨M,L,hM,hL,htau,htrace,hlo,hhi,⟨A⟩⟩ := exists_chord_native P hqp hc hab theta ht0 ht1
      have hcost : theta*P.contactInput hqp hc hab+(1-theta)*P.beta=xi := by
        dsimp [theta]
        field_simp [ne_of_gt hgap]
        ring
      have heta : 1-theta=(xi-P.contactInput hqp hc hab)/(P.beta-P.contactInput hqp hc hab) := by
        dsimp [theta]
        field_simp [ne_of_gt hgap]
        ring
      have hout : theta*P.H (P.contactInput hqp hc hab)+(1-theta)*(P.a*P.beta)=
          P.envelope hqp hc hab xi := by
        rw [P.envelope_chord hqp hc hab xi ⟨hleft.le,hright.le⟩,heta]
      have hy := witness_mem _ _ _ _ _ _ A
      rw [hcost,hout] at hy
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      exact finite_package (helper P.p P.q theta M L) P.p P.q P.c P.alpha P.beta xi
        (P.envelope hqp hc hab xi) (theta/(M:ℝ)) htau htrace
        (div_pos ht0 (by exact_mod_cast hM)) hlo hhi P.hc P.hc1 hy

end C149.TailoredEnvelopeAttainment
