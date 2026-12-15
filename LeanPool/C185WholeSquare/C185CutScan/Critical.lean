/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Overlap

/-! Transfer at the critical width through the exact complement of the
original shifted chart. The leading loss includes the true rate of the
shape, not an auxiliary collar envelope. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset C185Complete C185General C185Scan C185Interior C185Native
open scoped NNReal Topology
namespace C185CutScan

theorem total_start_exposure (K : ℕ) {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N : ℕ => ((N+1-K:ℕ):ℝ)^2*(s N)^4) atTop (𝓝 (B^2)) := by
  have hz : Tendsto (fun N => (s N)^2) atTop (𝓝 (0:ℝ)) := by simpa using hs.pow 2
  have lim := (hB.add (hz.const_mul (1-(K:ℝ)))).pow 2
  simp only [mul_zero,add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop K] with N hN
  rw [Nat.cast_sub (by omega : K≤N+1),Nat.cast_add,Nat.cast_one]
  ring

theorem chart_exposures (q K : ℕ) (hq : 21 ≤ q) (hK : K ≤ q) {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => ((chartBad N q K hq).card:ℝ)*(s N)^4) atTop (𝓝 (B^2*K/q)) ∧
    Tendsto (fun N => ((chartGood N q K hq).card:ℝ)*(s N)^4)
      atTop (𝓝 ((B^2/q)*((q:ℝ)-K))) := by
  have g := (critical_exposure q hq hs hB).mul_const ((q:ℝ)-K)
  have G : Tendsto (fun N => ((chartGood N q K hq).card:ℝ)*(s N)^4)
      atTop (𝓝 ((B^2/q)*((q:ℝ)-K))) := by
    apply g.congr
    intro N
    rw [card_chart_good,Nat.cast_mul,Nat.cast_sub hK]
    ring
  have q0 : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  have eq : B^2-(B^2/q)*((q:ℝ)-K)=B^2*K/q := by
    field_simp
    ring
  refine ⟨?_,G⟩
  rw [← eq]
  apply ((total_start_exposure K hs hB).sub G).congr
  intro N
  have e := card_chart_partition N q K hq
  have z : ((chartBad N q K hq).card:ℝ)+((chartGood N q K hq).card:ℝ) =
      ((N+1-K:ℕ):ℝ)^2 := by exact_mod_cast e
  rw [← z,add_mul,add_sub_cancel_right]

/-- For each genuinely informative shape the same B70 chart has the exact
asymptotic upper bound beta times the fraction of omitted starts. For
retained starts the true normalized mismatch contribution tends to zero. -/
theorem native_shape_overlap (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q)
    (v : Bool) (u : Labels P) {s : ℕ → ℝ} {B : ℝ}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop,
      mismatch (N:=N) (show 21≤q by omega) u.val.2 (P v).μ (s N) <
        (B^2*(winLen u.val.1.val:ℝ)/q)*(beta P v u:ℝ)+ε := by
  let w := u.val.2
  let hq' : 21≤q := by omega
  have hL := u.val.1.isLt
  have hK : winLen u.val.1.val≤q := by unfold winLen; omega
  have hm : 8≤q-1 := by omega
  let β : ℝ := beta P v u
  have z : lowBlank P (radiusWord w 8) := (Classical.not_not.mp u.property.2).1
  have zV : ∀ j<4,(eightPoly w (P v).μ (P v).slope).coeff j=0 :=
    fun j hj=>(low_transfer P M v _ j hj).symm.trans (z j hj)
  have h8 : Tendsto (normAt s (fun n => collaredMass w 8 8 (P v).μ (s n)) 4) atTop (𝓝 β) := by
    rw [show β=coeffAt P v (radiusWord w 8) 4 from beta_true_rate P M v u]
    exact (concrete_eight_rate w (P v).tail hs h0 zV).2
  have eq := pad_eight_rare_iff w (positive_endpoints u.val u.property.1) (P v).tail hm hm
  have zM := eq.1.mpr zV
  have hM : Tendsto (normAt s (fun n => collaredMass w (q-1) (q-1) (P v).μ (s n)) 4)
      atTop (𝓝 β) := by
    have rr := (leading_cell (pad (q-1) (q-1) w) (P v).tail 4 le_rfl zM).comp
      (positive_sequence_right hs h0)
    have bb : (eightPoly w (P v).μ (P v).slope).coeff 4=β :=
      (beta_true_rate P M v u).symm
    rwa [eq.2 zM,bb] at rr
  have ex := chart_exposures q (winLen u.val.1.val) hq' hK h0 hB
  have lim := (ex.1.mul h8).add (ex.2.mul (h8.sub hM))
  simp only [sub_self,mul_zero,add_zero] at lim
  let E (N : ℕ) : ℝ := ((chartBad N q (winLen u.val.1.val) hq').card:ℝ)*collaredMass w 8 8 (P
    v).μ (s N) +
    ((chartGood N q (winLen u.val.1.val) hq').card:ℝ)*
      (collaredMass w 8 8 (P v).μ (s N)-collaredMass w (q-1) (q-1) (P v).μ (s N))
  have L : Tendsto E atTop (𝓝 ((B^2*(winLen u.val.1.val:ℝ)/q)*β)) := by
    apply lim.congr
    intro N
    dsimp [E,normAt]
    rw [←sub_div]
    field_simp [(hs N).ne']
  intro ε he
  filter_upwards [L.eventually_lt_const (lt_add_of_pos_right _ he)] with N h
  exact (finite_chart_error hq' w (P v).μ (s N)).trans_lt h

end C185CutScan
