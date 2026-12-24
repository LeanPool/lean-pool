/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.NativeSelectedWeak
public import LeanPool.BinaryMovieApproximation.U12B220.WeakRobust

/-! The original arbitrary-activity same-selector spectral price:
literal native measures through two successive weak limits, then the
raw entropy liminf and infimum over admissible families. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory A62U12.Path
open A62U12.Ideal hiding Film
open U12B105 U12B136 U12B143 U12B176 U12B182 U12B197 U12B203 U12B206 U12B209 U12B213 U12B216
open U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




section Family
variable {S : ℕ → Type*}
variable [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
variable [∀ n, MeasurableSingletonClass (S n)]
variable (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
variable (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ _j n, Measure (RegularPath (S n)))
variable [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
variable (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
variable (lq : ∀ j n, hiddenLaw (rivalSkeleton (retimedRival (C n) (mesh j) (mesh_pos j)))
  ((Q j n).map Subtype.val))
variable (V : Measure Film) [IsProbabilityMeasure V]
variable (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (opp (d n)) (mesh j)))
  (V.map (sample (mesh j))))
variable (st : lineStationary V) (fin : Integrable trueCount V)
variable (rp : 0 < ∫ f, trueCount f ∂V) {k : ℕ} (hk : 0 < k)
variable (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k))
variable {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
variable (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
variable (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)

include d seed P Q lp lq wc st proper left right in
theorem native_overlap_convergent_budget {s : ℝ} (cost : Tendsto (fun n => dissipation (C n)) atTop
    (𝓝 s)) :
    let rate := ∫ f,trueCount f ∂V
    ∃ W : FiniteMeasure ℝ≥0∞,properCompact W ∧
      pricedMixture (selectedTimeFinite V hk mG fin rp) W ((k:ℝ)*s/rate) := by
  dsimp only
  let rate := ∫ f,trueCount f ∂V
  let r (j : ℕ) := (V.map (sample (mesh j))).real ingress/mesh j
  let A := selectedTimeFinite V hk mG fin rp
  let q (j n : ℕ) := seenRate (P n) (opp (d n)) (mesh j)
  let F (j n : ℕ) := nativeSelected (retimedRival (C n) (mesh j) (mesh_pos j)) (Q j n) (lq j n)
    (d n) hk mG (q j n)
  have sn : 0≤s := ge_of_tendsto cost (Eventually.of_forall fun _=>U12B150.native_entropy_nonneg _)
  have rlim : Tendsto r atTop (𝓝 rate) := native_dyadic_intensity V st fin
  obtain ⟨M,mp,mz,first,
      second⟩:=actual_native_weak_two_stage C d seed P Q lp lq V wc st fin rp hk
      proper mG left right
  have stage (j : ℕ) : ∃ Z : FiniteMeasure ℝ≥0∞,pricedMixture (M j) Z ((k:ℝ)*s/r j) := by
    have r0 : 0≤r j := div_nonneg ENNReal.toReal_nonneg (mesh_pos j).le
    rcases r0.eq_or_lt with z|pos
    · have e := mz j z.symm
      rw [e,z.symm,div_zero]
      exact ⟨0,zero_priced_mixture⟩
    · have src (n : ℕ) : ∃ U : FiniteMeasure ℝ≥0∞,pricedMixture (F j n) U
          ((k:ℝ)*dissipation (C n)/q j n) :=
        actual_proxy_mixture_price (C n) (d n) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n) (seed
          n) hk mG
      choose Z Zok using src
      have b := (cost.const_mul (k:ℝ)).div (observable_rate_limit d P V wc j) pos.ne'
      obtain ⟨U,_,H⟩:=priced_mixture_limit (div_nonneg (mul_nonneg (Nat.cast_nonneg k) sn) r0)
        (first j pos) b Zok (mp j)
      exact ⟨U,H⟩
  choose Z Zok using stage
  have b := (tendsto_const_nhds (x:=(k:ℝ)*s)).div rlim rp.ne'
  exact priced_mixture_limit (div_nonneg (mul_nonneg (Nat.cast_nonneg k) sn) rp.le) second b Zok
    (selectedTime_measure_proper V hk mG fin rp)

include d seed P Q lp lq wc st proper left right in
theorem native_overlap_raw_liminf
    (finite : liminf (fun n => ENNReal.ofReal (dissipation (C n))) atTop < ∞) :
    let L := liminf (fun n=>ENNReal.ofReal (dissipation (C n))) atTop
    let rate := ∫ f,trueCount f ∂V
    ∃ W : FiniteMeasure ℝ≥0∞,properCompact W ∧
      pricedMixture (selectedTimeFinite V hk mG fin rp) W ((k:ℝ)*L.toReal/rate) := by
  let L := liminf (fun n=>ENNReal.ofReal (dissipation (C n))) atTop
  obtain ⟨sub,lim,cofinal⟩:=exists_seq_tendsto_liminf (f:=atTop)
    (u:=fun n : ℕ=>ENNReal.ofReal (dissipation (C n)))
  have J : Tendsto (fun n=>dissipation (C (sub n))) atTop (𝓝 L.toReal) := by
    have t := (ENNReal.tendsto_toReal finite.ne).comp lim
    apply t.congr
    intro n
    exact ENNReal.toReal_ofReal (U12B150.native_entropy_nonneg _)
  have w (j : ℕ) :
      WordConverges (fun n=>(P (sub n)).map (rivalGridWord (opp (d (sub n))) (mesh j)))
        (V.map (sample (mesh j))) := by
    intro A a
    exact ((wc j) A a).comp cofinal
  exact native_overlap_convergent_budget (fun n=>C (sub n)) (fun n=>d (sub n)) (fun n=>seed (sub n))
    (fun n=>P (sub n)) (fun j n=>Q j (sub n)) (fun n=>lp (sub n)) (fun j n=>lq j (sub n))
    V w st fin rp hk proper mG left right J

end Family

/-- Extract the exact robust infimum witness from the already
certified finite family liminfs. A second raw competitor diagonal is
unnecessary: the forward measured target is now held fixed. -/
theorem priced_mixture_infimum {I : Type*} (cost : I → ℝ≥0∞) (A : FiniteMeasure ℝ≥0∞)
    (proper : properCompact A) (k r : ℝ) (k0 : 0 ≤ k) (rp : 0 < r)
    (finite : (⨅ i, cost i) < ∞)
    (available : ∀ i, cost i < ∞ → ∃ W, pricedMixture A W (k * (cost i).toReal / r)) :
    ∃ W,properCompact W ∧ pricedMixture A W (k*(⨅ i,cost i).toReal/r) := by
  let V := ⨅ i,cost i
  let gap (n : ℕ) := 1/((n:ℝ)+1)
  have gp (n : ℕ) : 0<gap n := by dsimp [gap];positivity
  have g0 : Tendsto gap atTop (𝓝 0) := by
    have p := (tendsto_natCast_atTop_atTop (R:=ℝ))
    have q : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 p
    simpa only [gap,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp q
  have e (n : ℕ) : ∃ i,cost i<ENNReal.ofReal (V.toReal+gap n) := by
    have lt : V<ENNReal.ofReal (V.toReal+gap n) := by
      have E : ENNReal.ofReal V.toReal=V := ENNReal.ofReal_toReal finite.ne
      calc
        V=ENNReal.ofReal V.toReal := E.symm
        _<ENNReal.ofReal (V.toReal+gap n) :=
          (ENNReal.ofReal_lt_ofReal_iff
            (by positivity [gp n])).mpr (lt_add_of_pos_right V.toReal (gp n))
    by_contra! bad
    exact lt.not_ge (le_iInf bad)
  choose J Jp using e
  have pos (n : ℕ) : cost (J n)<∞ := (Jp n).trans ENNReal.ofReal_lt_top
  choose Z Zprice using fun n=>available (J n) (pos n)
  have c : Tendsto (fun n=>(cost (J n)).toReal) atTop (𝓝 V.toReal) := by
    have lo (n : ℕ) : V.toReal≤(cost (J n)).toReal :=
      ENNReal.toReal_mono (pos n).ne (iInf_le cost (J n))
    have hi (n : ℕ) : (cost (J n)).toReal≤V.toReal+gap n := by
      have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Jp n).le
      rwa [ENNReal.toReal_ofReal (by positivity [gp n])] at t
    have tend := (tendsto_const_nhds (x:=V.toReal)).add g0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [add_zero] using tend) (Eventually.of_forall lo)
          (Eventually.of_forall hi)
  exact priced_mixture_limit (div_nonneg
    (mul_nonneg k0 ENNReal.toReal_nonneg) rp.le) tendsto_const_nhds
    ((c.const_mul k).div_const r) Zprice proper

end
end U12B226
