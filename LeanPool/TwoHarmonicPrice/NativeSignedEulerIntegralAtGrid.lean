/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerContinuousLimit
public import LeanPool.TwoHarmonicPrice.NativeEulerIntegralTransfer

/-! # Native signed integral equation at the nested physical grid dates -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

theorem nativeEulerLimitGrid_pos (j : ℕ) : 0 < nativeEulerLimitGrid j := by
  unfold nativeEulerLimitGrid
  positivity

theorem nativeEulerLimitGrid_tendsto : Tendsto nativeEulerLimitGrid atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  exact j.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 16) j)

private theorem prefix_dates_same {a b : ℝ} (ab : a ≤ b) {l k : ℕ} (kp : 0 < k)
    (kb : k ≤ nativeEulerLimitGrid l) (j u : ℕ) (ub : u ≤ k * nativeEulerLimitGrid j) :
    let left : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
    let r := nativeUniformWindowTime ab (nativeEulerLimitGrid l) k
    let hr : a ≤ (r : ℝ) := r.2.1
    nativeWindowTimeInclusion left r
        (nativeUniformWindowTime hr (k * nativeEulerLimitGrid j) u) =
      nativeUniformWindowTime ab (nativeEulerLimitGrid (j + l)) u := by
  dsimp only
  have ni (v : ℕ) : (nativeEulerLimitGrid v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nativeEulerLimitGrid_pos v).ne'
  have ki : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kp.ne'
  have np := Nat.mul_pos kp (nativeEulerLimitGrid_pos j)
  have mulGrid :
    nativeEulerLimitGrid (j + l) = nativeEulerLimitGrid l * nativeEulerLimitGrid j := by
    simp only [nativeEulerLimitGrid, pow_add, mul_comm]
  have ug : u ≤ nativeEulerLimitGrid (j + l) := by
    rw [mulGrid]
    exact ub.trans (Nat.mul_le_mul_right _ kb)
  apply Subtype.ext
  have hr : a ≤ (nativeUniformWindowTime ab (nativeEulerLimitGrid l) k : ℝ) :=
    (nativeUniformWindowTime ab (nativeEulerLimitGrid l) k).2.1
  change
    (nativeUniformWindowTime hr (k * nativeEulerLimitGrid j) u : ℝ) =
      (nativeUniformWindowTime ab (nativeEulerLimitGrid (j + l)) u : ℝ)
  rw [native_uniform_window_time_val hr np ub,
    native_uniform_window_time_val ab (nativeEulerLimitGrid_pos _) ug,
    native_uniform_window_time_val ab (nativeEulerLimitGrid_pos l) kb]
  unfold nativeUniformPhysicalDate
  rw [mulGrid, Nat.cast_mul, Nat.cast_mul]
  field_simp
  ring

private theorem euler_node_at_earlier_date {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (n k : ℕ) (hk : k ≤ n) (ω : Ω) :
    nativeSignedLiftEulerPath sign β v σ T W Y n (T k) ω =
      nativeSignedLiftEulerNode sign β v σ T W Y k ω := by
  rcases lt_or_eq_of_le hk with h | rfl
  · rw [congrFun
        (native_signed_lift_euler_path_on_cell sign β v σ T Tm W Y n k h (T k) le_rfl
          (Tm (Nat.le_succ k)))
        ω,
      native_signed_lift_segment_left]
  · exact native_signed_lift_euler_path_node sign β v σ T Tm W Y _ ω

/-- At each positive grid prefix, the original adapted signed limit
satisfies the signed integral equation with that prefix's actual
same-driver uniform-sum L² integral. -/
theorem native_periodic_signed_euler_integral_at_grid {Ω d m : Type*} [M : MeasurableSpace Ω]
    [Fintype d] [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
    (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness P F W)
    (Wcont : ∀ᵐ ω ∂P, ∀ j, Continuous (fun t => W t ω j)) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y) (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) (i : d) (l k : ℕ) (kp : 0 < k)
    (kb : k ≤ nativeEulerLimitGrid l) :
    let A (n : ℕ) (t : Icc a b) :=
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s => W (projIcc a b ab s)) Y n t
    let X := nativeEulerPathLimit A
    let left : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
    let r := nativeUniformWindowTime ab (nativeEulerLimitGrid l) k
    let hr : a ≤ (r : ℝ) := r.2.1
    let XR := nativeWindowRestriction X left r
    let WR := nativeWindowRestriction W left r
    ∃! u : Lp ℝ 2 P,
      Tendsto
          (fun n =>
            ∫ ω, (nativeUniformWindowSum hr XR (fun x => σ x i) WR (n + 1) ω - u ω) ^ 2 ∂P)
          atTop (𝓝 0) ∧
        ∀ᵐ ω ∂P,
          X r ω i - Y ω i =
            (∫ s in a..(r : ℝ), nativeLiftSignedDrift sign β v (X (projIcc a b ab s) ω) i) +
              Real.sqrt 2 * u ω := by
  classical
  let F' (s : ℝ) := F (projIcc a b ab s)
  let W' (s : ℝ) := W (projIcc a b ab s)
  let A (n : ℕ) (t : Icc a b) :=
    nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n) W' Y n t
  let X := nativeEulerPathLimit A
  obtain ⟨_, rfl, xm, _, xc, hu, _, _, _⟩ :=
    native_periodic_signed_euler_continuous_adapted_limit P ab F W wd Wcont sign β v σ Y Ym
      period pp βc vc sc βp vp sp
  have am (n : ℕ) (t : Icc a b) : @Measurable Ω (d → ℝ) (F t) _ (A n t) := by
    let T := nativeUniformPhysicalDate a b n
    have ya : @Measurable Ω (d → ℝ) (F' (T 0)) _ Y := by
      have fe : F' (T 0) = F ⟨a, left_mem_Icc.2 ab⟩ := by
        rw [show T 0 = a from native_uniform_physical_clock_start a b n]
        exact congrArg F (projIcc_left ab)
      exact fe.symm ▸ Ym
    have h :=
      native_signed_lift_euler_path_adapted sign β v σ T
        (native_uniform_physical_clock_mono ab n) W' Y F'
        (wd.pastMono.comp (monotone_projIcc ab)) ya (fun s j => wd.eval (projIcc a b ab s) j)
        (fun j => (βc j).continuous.measurable) (fun j => (vc j).continuous.measurable)
        (fun j j' => (sc j j').continuous.measurable) n
        (show T 0 ≤ (t : ℝ) by
          rw [show T 0 = a from native_uniform_physical_clock_start a b n]; exact t.2.1)
    have e : F' t = F t := by simp only [F', projIcc_val]
    exact e ▸ h
  let left : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let r := nativeUniformWindowTime ab (nativeEulerLimitGrid l) k
  let hr : a ≤ (r : ℝ) := r.2.1
  let inc := nativeWindowTimeInclusion left r
  let FR (s : Icc a (r : ℝ)) := F (inc s)
  let WR := nativeWindowRestriction W left r
  let XR := nativeWindowRestriction X left r
  let G (j : ℕ) := nativeEulerLimitGrid (j + l)
  let N (j : ℕ) := k * nativeEulerLimitGrid j
  let Z (j : ℕ) := nativeWindowRestriction (A (G j)) left r
  let drift := nativeLiftSignedDrift sign β v
  have Np (j : ℕ) : 0 < N j := Nat.mul_pos kp (nativeEulerLimitGrid_pos j)
  have Ni : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono _ nativeEulerLimitGrid_tendsto
    intro j
    exact Nat.le_mul_of_pos_left _ kp
  have hg (j : ℕ) : N j ≤ G j := by
    have eq : G j = nativeEulerLimitGrid l * nativeEulerLimitGrid j := by
      simp only [G, nativeEulerLimitGrid, pow_add, mul_comm]
    rw [eq]
    exact Nat.mul_le_mul_right _ kb
  have sub_end : inc ⟨(r : ℝ), right_mem_Icc.2 hr⟩ = r := by apply Subtype.ext; rfl
  have zu : ∀ᵐ ω ∂P, TendstoUniformly (fun n t => Z n t ω) (XR · ω) atTop := by
    filter_upwards [hu] with ω hω
    have h' := hω.comp inc
    intro U hn
    exact (tendsto_add_atTop_nat l).eventually (h' U hn)
  have dc (i' : d) : ContDiff ℝ 1 (fun x => drift x i') :=
    (βc i').add (contDiff_const.mul (vc i'))
  have dp (x : d → ℝ) (z : d → ℤ) : drift (x + nativeRectPeriod period z) = drift x := by
    funext i'
    simp only [drift, nativeLiftSignedDrift, βp, vp]
  obtain ⟨C, Lb, Ls, C0, _, sb, bl, sl⟩ :=
    native_periodic_lift_euler_coefficients period pp drift σ dc sc dp sp
  have bl' (x y : d → ℝ) : (drift x i - drift y i) ^ 2 ≤ Lb ^ 2 * ∑ j, (x j - y j) ^ 2 :=
    (single_le_sum (fun j _ => sq_nonneg (drift x j - drift y j)) (mem_univ i)).trans (bl x y)
  have sl' (x y : d → ℝ) : (∑ j, (σ x i j - σ y i j) ^ 2) ≤ Ls ^ 2 * ∑ j, (x j - y j) ^ 2 :=
    (single_le_sum (fun i' _ => sum_nonneg fun j _ => sq_nonneg (σ x i' j - σ y i' j))
          (mem_univ i)).trans
      (sl x y)
  have nodes (n : ℕ) (ω : Ω) :
    Z n ⟨(r : ℝ), right_mem_Icc.2 hr⟩ ω i - Y ω i =
      nativeUniformDriftSum hr (Z n) (fun x => drift x i) (N n) ω +
        Real.sqrt 2 * nativeUniformWindowSum hr (Z n) (fun x => σ x i) WR (N n) ω := by
    let T := nativeUniformPhysicalDate a b (G n)
    let S := nativeSignedLiftEulerNode sign β v σ T W' Y
    let t := nativeUniformWindowTime hr (N n)
    have seat (u : ℕ) (ub : u ≤ N n) : (inc (t u) : ℝ) = T u := by
      have h := congrArg Subtype.val (prefix_dates_same ab kp kb n u ub)
      exact
        h.trans
          (native_uniform_window_time_val ab (nativeEulerLimitGrid_pos _) (ub.trans (hg n)))
    have z_node (u : ℕ) (ub : u ≤ N n) : Z n (t u) ω = S u ω := by
      change nativeSignedLiftEulerPath sign β v σ T W' Y (G n) (inc (t u)) ω = S u ω
      rw [seat u ub]
      exact
        euler_node_at_earlier_date sign β v σ T (native_uniform_physical_clock_mono ab _) W' Y
          _ _ (ub.trans (hg n)) ω
    have w_node (u : ℕ) (ub : u ≤ N n) : WR (t u) = W' (T u) := by
      change W (inc (t u)) = W (projIcc a b ab (T u))
      rw [← seat u ub, projIcc_val]
    have te : t (N n) = ⟨(r : ℝ), right_mem_Icc.2 hr⟩ := by
      apply Subtype.ext
      exact
        (native_uniform_window_time_val hr (Np n) le_rfl).trans
          (native_uniform_physical_clock_end a (r : ℝ) (Np n))
    have hlag (u : ℕ) (ub : u + 1 ≤ N n) : T (u + 1) - T u = ((r : ℝ) - a) / (N n : ℝ) := by
      rw [← seat (u + 1) ub, ← seat u (Nat.le_of_succ_le ub)]
      change (t (u + 1) : ℝ) - (t u : ℝ) = _
      rw [native_uniform_window_time_val hr (Np n) ub,
        native_uniform_window_time_val hr (Np n) (Nat.le_of_succ_le ub),
        native_uniform_physical_lag]
    rw [← te, z_node _ le_rfl]
    have recurrence := native_signed_lift_euler_node_integral_form sign β v σ T W' Y (N n) ω i
    change S (N n) ω i = Y ω i + _ at recurrence
    rw [recurrence, add_sub_cancel_left]
    unfold nativeUniformDriftSum nativeUniformWindowSum
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u um
    have ub := mem_range.mp um
    have us := Nat.succ_le_of_lt ub
    change
      (T (u + 1) - T u) * drift (S u ω) i + _ =
        ((r : ℝ) - a) / (N n : ℝ) * drift (Z n (t u) ω) i +
          Real.sqrt 2 * ∑ j, σ (Z n (t u) ω) i j * (WR (t (u + 1)) ω j - WR (t u) ω j)
    rw [hlag u us, z_node u ub.le, w_node (u + 1) us, w_node u ub.le]
  obtain ⟨u, ⟨uL2, eq⟩, uniq⟩ :=
    nativeEuler_signed_integral_of_quadratures P hr FR WR (wd.restrict left r) XR Z Y
      (fun x => drift x i) (fun x => σ x i) i (fun s => xm (inc s))
      (fun j s => am (G j) (inc s))
      (xc.mono fun _ h => h.comp (native_window_time_inclusion_continuous left r)) zu
      (dc i).continuous (fun j => (sc i j).continuous) C Lb Ls C0 (fun x j => sb x i j) bl'
      sl' N Np Ni nodes
  have he (ω : Ω) :
    (∫ s in a..(r : ℝ), drift (XR (projIcc a (r : ℝ) hr s) ω) i) =
      ∫ s in a..(r : ℝ), drift (X (projIcc a b ab s) ω) i := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans r.2.2⟩
    have date_eq : inc (projIcc a (r : ℝ) hr s) = projIcc a b ab s := by
      rw [projIcc_of_mem hr hs, projIcc_of_mem ab hs']
      rfl
    change drift (X (inc (projIcc a (r : ℝ) hr s)) ω) i = drift (X (projIcc a b ab s) ω) i
    rw [date_eq]
  refine ⟨u, ⟨uL2, ?_⟩, fun w hw => uniq w ⟨hw.1, ?_⟩⟩
  · filter_upwards [eq] with ω hω
    change X (inc ⟨(r : ℝ), right_mem_Icc.2 hr⟩) ω i - Y ω i = _ at hω
    rw [sub_end, he ω] at hω
    exact hω
  · filter_upwards [hw.2] with ω hω
    change X (inc ⟨(r : ℝ), right_mem_Icc.2 hr⟩) ω i - Y ω i = _
    rw [sub_end, he ω]
    exact hω

end C201.AppendixB.Path
