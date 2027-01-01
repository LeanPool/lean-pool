/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Necessity
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Packing bounded real log-characteristic functions by dilation

Given arbitrarily small separators for compact pieces of a forbidden set, one
bounded log family suffices. The key is to dilate the new block and undo that
dilation at the test frequencies. This erases every fixed background in the
limit. Compactness handles moving exponents, Baire handles countably many tests.
-/

noncomputable section
open Filter Set MeasureTheory Topology BoundedContinuousFunction

namespace Dugue

theorem IsCharacteristic.dilate {f : ℝ → ℂ} (h : IsCharacteristic f) (r : ℝ) :
    IsCharacteristic (fun u => f (r * u)) := by
  obtain ⟨μ, rfl⟩ := h
  refine ⟨μ.map (r * ·), ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  exact funext (charFun_map_mul r)

namespace Packing

variable {d : ℕ}
/-- Internal component of the Dugué power-domain formalization. -/
abbrev Param (d : ℕ) := Fin d → ℝ
/-- Internal component of the Dugué power-domain formalization. -/
abbrev Logs (d : ℕ) := Fin d → (ℝ →ᵇ ℝ)

/-- Internal component of the Dugué power-domain formalization. -/
def joint (A : Logs d) (q : Param d) (u : ℝ) : ℂ :=
  Complex.exp (∑ i, (q i : ℂ) * A i u)

theorem joint_limit {A : ℕ → Logs d} {q : ℕ → Param d} {u : ℕ → ℝ}
    {B : Logs d} {t : Param d} {v : ℝ} (ha : Tendsto A atTop (𝓝 B))
    (hq : Tendsto q atTop (𝓝 t)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => joint (A n) (q n) (u n)) atTop (𝓝 (joint B t v)) :=
  by
    unfold joint
    apply Tendsto.cexp
    apply tendsto_finsetSum
    intro i _
    have hi := (continuous_apply i).continuousAt.tendsto.comp ha
    have hv : Tendsto (fun n => A n i (u n)) atTop (𝓝 (B i v)) :=
      (continuous_eval.tendsto (B i, v)).comp (hi.prodMk_nhds hu)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hq)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hv)

theorem continuous_joint (A : Logs d) (q : Param d) : Continuous (joint A q) :=
  Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (A i).continuous))

/-- Internal component of the Dugué power-domain formalization. -/
def dil (B : Logs d) (r : ℝ) : Logs d :=
  fun i => (B i).compContinuous ⟨(r * ·), by fun_prop⟩

theorem norm_dil (B : Logs d) (r : ℝ) : ‖dil B r‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr fun i =>
    ((B i).norm_compContinuous_le _).trans (norm_le_pi_norm B i)

theorem joint_add_dil (A B : Logs d) (r : ℝ) (q : Param d) (u : ℝ) :
    joint (A + dil B r) q u = joint A q u * joint B q (r * u) := by
  change Complex.exp (∑ i, (q i : ℂ) * ((A i u + B i (r*u) : ℝ) : ℂ)) = _
  simp [joint, mul_add, Finset.sum_add_distrib, Complex.exp_add]

/-- Internal component of the Dugué power-domain formalization. -/
def allowed (S : Set (Param d)) : Set (Logs d) :=
  {A | (∀ i, A i 0 = 0) ∧ ∀ q ∈ S, IsCharacteristic (joint A q)}

theorem zero_allowed (S : Set (Param d)) : 0 ∈ allowed S := by
  refine ⟨fun _ => rfl, fun q _ => ?_⟩
  simpa [show joint (0 : Logs d) q = fun _ => 1 by funext; simp [joint]]
    using characteristic_one

theorem add_dil_allowed {S : Set (Param d)} {A B : Logs d} (hA : A ∈ allowed S)
    (hB : B ∈ allowed S) (r : ℝ) : A + dil B r ∈ allowed S := by
  refine ⟨fun i => ?_, fun q hq => ?_⟩
  · change A i 0 + B i (r*0) = 0
    simp [hA.1, hB.1]
  · rw [show joint (A + dil B r) q = _ from funext (joint_add_dil A B r q)]
    exact (hA.2 q hq).mul ((hB.2 q hq).dilate r)

/-- Internal component of the Dugué power-domain formalization. -/
def Excludes (A : Logs d) (K : Set (Param d)) : Prop :=
  ∀ q ∈ K, ¬ IsCharacteristic (joint A q)

/-- Internal component of the Dugué power-domain formalization. -/
def SmallBlock (S K : Set (Param d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A ∈ allowed S, ‖A‖ < ε ∧ Excludes A K

theorem closed_allowed (S : Set (Param d)) : IsClosed (allowed S) := by
  apply IsSeqClosed.isClosed
  intro A B hA h
  refine ⟨fun i => ?_, fun q hq =>
    characteristic_limit (fun n => (hA n).2 q hq) (continuous_joint B q)
    (fun u => joint_limit h tendsto_const_nhds tendsto_const_nhds)⟩
  have he : Continuous (fun C : Logs d => C i 0) :=
    continuous_eval.comp
      (show Continuous (fun C : Logs d => (C i, (0 : ℝ))) from
        (continuous_apply i).prodMk continuous_const)
  exact tendsto_nhds_unique ((he.tendsto B).comp h)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun n => ((hA n).1 i).symm))

theorem open_exclusion {K : Set (Param d)} (hk : IsCompact K) :
    IsOpen {A : Logs d | Excludes A K} := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro A B hA h
  simp only [mem_compl_iff, mem_ofPred_eq, Excludes] at hA ⊢
  push Not at hA ⊢
  choose q hq hpass using hA
  obtain ⟨t, ht, φ, hφ, hlim⟩ := hk.tendsto_subseq hq
  exact ⟨t, ht, characteristic_limit (fun n => hpass (φ n)) (continuous_joint B t)
    (fun u => joint_limit (h.comp hφ.tendsto_atTop) hlim tendsto_const_nhds)⟩

theorem dilate_away {A B : Logs d} {K : Set (Param d)}
    (ha : ∀ i, A i 0 = 0) (hk : IsCompact K) (hb : Excludes B K) :
    ∃ r : ℝ, Excludes (A + dil B r) K := by
  by_contra! hn
  have hx (n : ℕ) : ∃ q ∈ K, IsCharacteristic (joint (A + dil B (n+1)) q) := by
    simpa [Excludes] using hn (n+1)
  choose q hq hpass using hx
  obtain ⟨t, ht, φ, hφ, hlim⟩ := hk.tendsto_subseq hq
  apply hb t ht
  refine characteristic_limit
    (fun n => (hpass (φ n)).dilate (1 / ((φ n : ℝ) + 1))) (continuous_joint B t) ?_
  intro u
  have hz : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) * u) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul
      (tendsto_const_nhds (x := u))
  have H := (joint_limit (tendsto_const_nhds (x := A)) hlim hz).mul
    (joint_limit (tendsto_const_nhds (x := B)) hlim (tendsto_const_nhds (x := u)))
  rw [show joint A t 0 = 1 by simp [joint, ha], one_mul] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [joint_add_dil, ← mul_assoc, mul_one_div_cancel (by positivity : (φ n : ℝ) + 1 ≠ 0), one_mul]

theorem dense_exclusion {S K : Set (Param d)} (hk : IsCompact K) (hb : SmallBlock S K) :
    Dense {A : allowed S | Excludes A.val K} := by
  apply Metric.dense_iff.mpr
  intro A ε he
  obtain ⟨B, hB, hi, hx⟩ := hb ε he
  obtain ⟨r, hr⟩ := dilate_away A.property.1 hk hx
  refine ⟨⟨A.val + dil B r, add_dil_allowed A.property hB r⟩, ?_, hr⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_self_add_right]
  exact (norm_dil B r).trans_lt hi

theorem pack {S : Set (Param d)} {K : ℕ → Set (Param d)}
    (hk : ∀ n, IsCompact (K n)) (hb : ∀ n, SmallBlock S (K n))
    (hc : Sᶜ ⊆ ⋃ n, K n) (ε : ℝ) (he : 0 < ε) :
    ∃ A ∈ allowed S, ‖A‖ < ε ∧ Excludes A Sᶜ := by
  have : IsClosed (allowed S) := closed_allowed S
  have : CompleteSpace (allowed S) := IsClosed.completeSpace_coe
  have hd : Dense (⋂ n, {A : allowed S | Excludes A.val (K n)}) :=
    dense_iInter_of_isOpen
      (fun n => (open_exclusion (hk n)).preimage continuous_subtypeVal)
      (fun n => dense_exclusion (hk n) (hb n))
  obtain ⟨A, hA, hall⟩ := Metric.dense_iff.mp hd ⟨0, zero_allowed S⟩ ε he
  refine ⟨A.val, A.property, ?_, fun q hq => ?_⟩
  · change dist A.val (0 : Logs d) < ε at hA
    rwa [dist_zero_right] at hA
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hq)
    exact mem_iInter.mp hall n q hn

theorem to_laws {S : Set (Param d)} (hb : ∀ i : Fin d, Pi.single i 1 ∈ S)
    {A : Logs d} (ha : A ∈ allowed S) (hx : Excludes A Sᶜ) :
    ∃ F : LogFamily d, F.Positive ∧ F.signedDomain = S ∧
      ∀ i u, F.logCF i u = (A i u : ℂ) := by
  have h (i : Fin d) : IsCharacteristic (fun u => Complex.exp (A i u)) := by
    have hs := ha.2 _ (hb i)
    rw [show joint A (Pi.single i 1) = fun u => Complex.exp (A i u) from by
      funext u; simp [joint, Pi.single_apply, apply_ite Complex.ofReal, ite_mul]] at hs
    exact hs
  unfold IsCharacteristic at h
  choose μ hm using h
  let F : LogFamily d := {
    law := μ
    logCF := fun i u => A i u
    continuous_logCF := fun i => Complex.continuous_ofReal.comp (A i).continuous
    logCF_zero := fun i => by simp [ha.1]
    exp_logCF := fun i u => congrFun (hm i).symm u }
  refine ⟨F, fun i u => ⟨Real.exp (A i u), Real.exp_pos _, ?_⟩, ?_, fun _ _ => rfl⟩
  · rw [← F.exp_logCF, Complex.ofReal_exp]
  · ext q
    exact ⟨fun hq => by by_contra hn; exact hx q hn hq, ha.2 q⟩

end Packing
end Dugue
