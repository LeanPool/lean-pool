/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerOwnLeft
public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw

/-! # Same-driver L² stability on a shared physical refinement -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace C201.AppendixB.Path

private theorem common_grid_initial {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (tm : Monotone T)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (N : ℕ) (a : ℝ) (ha : a ≤ T 0) :
    nativeSignedLiftEulerPath sign β v σ T W Y N a = Y := by
  induction N with
  | zero => rfl
  | succ k ih =>
    funext ω
    simpa only [nativeSignedLiftEulerPath, ite_eq_left (ha.trans (tm (Nat.zero_le k)))] using
      congrFun ih ω

private theorem common_grid_recenter {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (tm : Monotone T)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (N j : ℕ) (jn : j < N) (s t : ℝ) (left : T j ≤ s)
    (st : s ≤ t) (right : t ≤ T (j + 1)) (ω : Ω) :
    nativeSignedLiftEulerPath sign β v σ T W Y N t ω =
      nativeSignedLiftEulerRecenter sign β v σ
        (nativeSignedLiftEulerPath sign β v σ T W Y N s ω)
        (nativeSignedLiftEulerNode sign β v σ T W Y j ω) (t - s)
        (fun l => W t ω l - W s ω l) := by
  rw [native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N j jn t (left.trans st)
      right,
    native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N j jn s left (st.trans right)]
  exact native_signed_euler_segment_recenter sign β v σ T W Y j s t ω

private theorem common_grid_old_left_triangle {d : Type*} [Fintype d] (u w x y : d → ℝ) :
    nativeLiftSquareDistance u w ≤
      3 *
        (nativeLiftSquareDistance x y + nativeLiftSquareDistance x u +
          nativeLiftSquareDistance y w) := by
  unfold nativeLiftSquareDistance
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg ((u i - x i) - (x i - y i)),
    sq_nonneg ((u i - x i) - (y i - w i)), sq_nonneg ((x i - y i) - (y i - w i))]

private theorem common_grid_exponential_step {D D' R c τ h : ℝ}
    (D0 : 0 ≤ D) (R0 : 0 ≤ R) (c0 : 0 ≤ c) (τ0 : 0 ≤ τ) (h0 : 0 ≤ h)
    (old : D ≤ R * τ * Real.exp (c * τ)) (step : D' ≤ (1 + c * h) * D + h * R) :
    D' ≤ R*(τ+h)*Real.exp (c*(τ+h)) := by
  have grow : 1+c*h ≤ Real.exp (c*h) := by
    simpa only [add_comm] using Real.add_one_le_exp (c*h)
  have with_step : Real.exp (c*(τ+h)) = Real.exp (c*τ)*Real.exp (c*h) := by
    rw [mul_add, Real.exp_add]
  have one : 1 ≤ Real.exp (c*(τ+h)) := Real.one_le_exp (by positivity)
  calc
    _ ≤ (1+c*h)*D+h*R := step
    _ ≤ Real.exp (c*h)*(R*τ*Real.exp (c*τ))+h*R :=
      add_le_add (mul_le_mul grow old D0 (Real.exp_nonneg _)) (le_refl _)
    _ = R*τ*Real.exp (c*(τ+h)) + R*h*1 := by rw [with_step]; ring
    _ ≤ R*τ*Real.exp (c*(τ+h)) + R*h*Real.exp (c*(τ+h)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left one (mul_nonneg R0 h0))
    _ = _ := by ring

/-- Mean-square stability of two actual signed Euler paths on their common
physical refinement. Both paths use the same driver and initial lift.
The bound uses only the two original mesh sizes and the elapsed horizon. -/
theorem native_signed_euler_common_grid_l2 {Ω d m : Type*} [M : MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
    (ab : a ≤ b) (F : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → m → ℝ) (Fm : Monotone F)
    (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j))
    (wd : NativeWindowDriverWitness (a := a) (b := b) P (fun t => F t) (fun t => W t))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (Ym : @Measurable Ω (d → ℝ) (F a) _ Y) (βm : ∀ i, Measurable (β · i))
    (vm : ∀ i, Measurable (v · i)) (sm : ∀ i j, Measurable (fun z => σ z i j))
    (Tx Ty r : ℕ → ℝ) (Txm : Monotone Tx) (Tym : Monotone Ty) (rm : Monotone r)
    (x0 : Tx 0 = a) (y0 : Ty 0 = a) (r0 : r 0 = a) (nx ny n : ℕ) (hend : r n ≤ b)
    (lx ly : ℕ → ℕ) (meshx meshy C Lb Ls : ℝ) (mx0 : 0 ≤ meshx) (my0 : 0 ≤ meshy) (C0 : 0 ≤ C)
    (px :
      ∀ k < n,
        lx k < nx ∧ Tx (lx k) ≤ r k ∧ r (k + 1) ≤ Tx (lx k + 1) ∧ r k - Tx (lx k) ≤ meshx)
    (py :
      ∀ k < n,
        ly k < ny ∧ Ty (ly k) ≤ r k ∧ r (k + 1) ≤ Ty (ly k + 1) ∧ r k - Ty (ly k) ≤ meshy)
    (bb : ∀ z i, ‖nativeLiftSignedDrift sign β v z i‖ ≤ C) (sb : ∀ z i j, ‖σ z i j‖ ≤ C)
    (bLip :
      ∀ p q,
        (∑ i, (nativeLiftSignedDrift sign β v p i - nativeLiftSignedDrift sign β v q i) ^ 2) ≤
          Lb ^ 2 * nativeLiftSquareDistance p q)
    (sLip :
      ∀ p q, (∑ i, ∑ j, (σ p i j - σ q i j) ^ 2) ≤ Ls ^ 2 * nativeLiftSquareDistance p q) :
    let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
    let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
    let H := b - a
    let K := (1 + H) * Lb ^ 2 + 2 * Ls ^ 2
    let S :=
      (Fintype.card d : ℝ) * C ^ 2 * H +
        2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2
    (∀ k ≤ n, Integrable (fun ω => nativeLiftSquareDistance (X (r k) ω) (U (r k) ω)) P) ∧
      (∫ ω, nativeLiftSquareDistance (X (r n) ω) (U (r n) ω) ∂P) ≤
        3 * K * S * (meshx + meshy) * (r n - a) * Real.exp ((1 + 3 * K) * (r n - a)) := by
  classical
  let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
  let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
  let H := b - a
  let K := (1 + H) * Lb ^ 2 + 2 * Ls ^ 2
  let S :=
    (Fintype.card d : ℝ) * C ^ 2 * H + 2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2
  let R := 3 * K * S * (meshx + meshy)
  let c := 1 + 3 * K
  let Q (k : ℕ) (ω : Ω) := nativeLiftSquareDistance (X (r k) ω) (U (r k) ω)
  let D (k : ℕ) := ∫ ω, Q k ω ∂P
  let τ (k : ℕ) := r k - a
  have H0 : 0 ≤ H := sub_nonneg.mpr ab
  have K0 : 0 ≤ K := by dsimp only [K]; positivity
  have S0 : 0 ≤ S := by dsimp only [S]; positivity
  have R0 : 0 ≤ R := by dsimp only [R]; positivity
  have c0 : 0 ≤ c := by dsimp only [c]; positivity
  have ra (k : ℕ) : a ≤ r k := r0 ▸ rm (Nat.zero_le k)
  have rb (k : ℕ) (hk : k ≤ n) : r k ≤ b := (rm hk).trans hend
  have τ0 (k : ℕ) : 0 ≤ τ k := sub_nonneg.mpr (ra k)
  have bm (i : d) : Measurable (fun z => nativeLiftSignedDrift sign β v z i) :=
    (βm i).add (measurable_const.mul (vm i))
  have node (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (j : ℕ) :
    @Measurable Ω (d → ℝ) (F (T j)) _ (nativeSignedLiftEulerNode sign β v σ T W Y j) :=
    native_signed_lift_euler_node_adapted sign β v σ T tm W Y F Fm (t0.symm ▸ Ym) Wm βm vm sm
      j
  have path (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (N k : ℕ) :
    @Measurable Ω (d → ℝ) (F (r k)) _ (nativeSignedLiftEulerPath sign β v σ T W Y N (r k)) :=
    native_signed_lift_euler_path_adapted sign β v σ T tm W Y F Fm (t0.symm ▸ Ym) Wm βm vm sm
      N (t0.symm ▸ ra k)
  have lag (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (N j k : ℕ) (kn : k ≤ n) (jn : j < N)
    (left : T j ≤ r k) (right : r k ≤ T (j + 1)) (mesh : ℝ) (hmesh : r k - T j ≤ mesh) :
    let V := nativeSignedLiftEulerPath sign β v σ T W Y N (r k)
    let J := nativeSignedLiftEulerNode sign β v σ T W Y j
    Integrable (fun ω => nativeLiftSquareDistance (V ω) (J ω)) P ∧
      (∫ ω, nativeLiftSquareDistance (V ω) (J ω) ∂P) ≤ S * mesh := by
    let J := nativeSignedLiftEulerNode sign β v σ T W Y j
    let s : Icc a b := ⟨T j, ⟨t0 ▸ tm (Nat.zero_le j), left.trans (rb k kn)⟩⟩
    let t : Icc a b := ⟨r k, ⟨ra k, rb k kn⟩⟩
    have st : s ≤ t := left
    have wm (i : m) : Measurable (fun ω => W (r k) ω i - W (T j) ω i) :=
      ((Wm (r k) i).mono (wd.pastLe t) le_rfl).sub ((Wm (T j) i).mono (wd.pastLe s) le_rfl)
    have ans :=
      native_signed_lift_euler_own_left_square P (F (T j)) (wd.pastLe s) sign β v σ T W Y j
        (r k) C C C0 C0 (node T tm t0 j) bm sm bb sb wm (wd.fresh s t st) (wd.axes s t st)
        (wd.oneInt s t st) (wd.mean s t st) (wd.twoInt s t st) (wd.second s t st)
    have h0 : 0 ≤ r k - T j := sub_nonneg.mpr left
    have hH : r k - T j ≤ H := sub_le_sub (rb k kn) s.property.1
    dsimp only at ans ⊢
    simp_rw [native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N j jn (r k) left
        right]
    refine ⟨ans.1, ?_⟩
    have Jm : Measurable J := (node T tm t0 j).mono (wd.pastLe s) le_rfl
    refine
      (native_euler_own_left_linear_bound P _ _ _ (r k - T j) H C h0 hH C0
            (fun i => (bm i).comp Jm) (fun i l => (sm i l).comp Jm) (fun ω i => bb (J ω) i)
            (fun ω i l => sb (J ω) i l) ans.2).trans
        ?_
    exact (mul_le_mul_of_nonneg_right hmesh S0).trans_eq (mul_comm _ _)
  have prefixEstimate (k : ℕ) (kn : k ≤ n) :
    Integrable (Q k) P ∧ D k ≤ R * τ k * Real.exp (c * τ k) := by
    induction k with
    |
      zero =>
      have X0 : X (r 0) = Y := by
        rw [r0]
        exact common_grid_initial sign β v σ Tx Txm W Y nx a x0.ge
      have U0 : U (r 0) = Y := by
        rw [r0]
        exact common_grid_initial sign β v σ Ty Tym W Y ny a y0.ge
      have q0 : Q 0 = fun _ => 0 := by
        funext ω
        change nativeLiftSquareDistance (X (r 0) ω) (U (r 0) ω) = 0
        rw [X0, U0]
        simp [nativeLiftSquareDistance]
      simp [D, q0, τ, r0]
    | succ k ih =>
      have kn' : k < n := kn
      obtain ⟨iq, old⟩ := ih kn'.le
      obtain ⟨jx, xl, xr, xg⟩ := px k kn'
      obtain ⟨jy, yl, yr, yg⟩ := py k kn'
      let s : Icc a b := ⟨r k, ⟨ra k, rb k kn'.le⟩⟩
      let t : Icc a b := ⟨r (k + 1), ⟨ra (k + 1), rb (k + 1) kn⟩⟩
      let h := r (k + 1) - r k
      let dW (j : m) (ω : Ω) := W (r (k + 1)) ω j - W (r k) ω j
      let A := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
      let B := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
      let L ω := nativeLiftSquareDistance (A ω) (B ω)
      let FX ω := nativeLiftSquareDistance (X (r k) ω) (A ω)
      let FY ω := nativeLiftSquareDistance (U (r k) ω) (B ω)
      have stepMono : r k ≤ r (k + 1) := rm (Nat.le_succ k)
      have st : s ≤ t := stepMono
      have hp : 0 ≤ h := sub_nonneg.mpr stepMono
      have hH : h ≤ H := sub_le_sub t.property.2 s.property.1
      have ax : @Measurable Ω (d → ℝ) (F (r k)) _ A := (node Tx Txm x0 _).mono (Fm xl) le_rfl
      have ay : @Measurable Ω (d → ℝ) (F (r k)) _ B := (node Ty Tym y0 _).mono (Fm yl) le_rfl
      have fx := lag Tx Txm x0 nx (lx k) k kn'.le jx xl (stepMono.trans xr) meshx xg
      have fy := lag Ty Tym y0 ny (ly k) k kn'.le jy yl (stepMono.trans yr) meshy yg
      have fxi : Integrable FX P := fx.1
      have fyi : Integrable FY P := fy.1
      have tri (ω : Ω) : L ω ≤ 3 * (Q k ω + FX ω + FY ω) :=
        common_grid_old_left_triangle (A ω) (B ω) (X (r k) ω) (U (r k) ω)
      have L0 (ω : Ω) : 0 ≤ L ω := sum_nonneg fun _ _ => sq_nonneg _
      have am : Measurable A := ax.mono (wd.pastLe s) le_rfl
      have bM : Measurable B := ay.mono (wd.pastLe s) le_rfl
      have Lm : Measurable L :=
        measurable_fun_sum _ fun i _ =>
          (((measurable_pi_apply i).comp am).sub ((measurable_pi_apply i).comp bM)).pow_const
            2
      have major : Integrable (fun ω => 3 * (Q k ω + FX ω + FY ω)) P :=
        ((iq.add fxi).add fyi).const_mul _
      have li : Integrable L P :=
        major.mono' Lm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (L0 ω)]
            exact tri ω)
      have lE : (∫ ω, L ω ∂P) ≤ 3 * (D k + S * meshx + S * meshy) := by
        have p := integral_mono li major tri
        have e1 : (∫ ω, Q k ω + FX ω + FY ω ∂P) = (∫ ω, Q k ω + FX ω ∂P) + (∫ ω, FY ω ∂P) :=
          integral_add (iq.add fxi) fyi
        have e2 : (∫ ω, Q k ω + FX ω ∂P) = D k + (∫ ω, FX ω ∂P) := integral_add iq fxi
        rw [integral_const_mul, e1, e2] at p
        exact
          p.trans
            (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (D k)) fx.2) fy.2)
              (by norm_num))
      have wm (j : m) : Measurable (dW j) :=
        ((Wm (r (k + 1)) j).mono (wd.pastLe t) le_rfl).sub
          ((Wm (r k) j).mono (wd.pastLe s) le_rfl)
      have update :=
        native_same_driver_signed_euler_recenter_stability P (F (r k)) (wd.pastLe s) sign β v
          σ (X (r k)) (U (r k)) A B dW h C Lb Ls hp C0 (path Tx Txm x0 nx k)
          (path Ty Tym y0 ny k) ax ay bm sm sb bLip sLip iq li wm (wd.fresh s t st)
          (wd.axes s t st) (wd.oneInt s t st) (wd.mean s t st) (wd.twoInt s t st)
          (wd.second s t st)
      have nextX (ω : Ω) :
        X (r (k + 1)) ω =
          nativeSignedLiftEulerRecenter sign β v σ (X (r k) ω) (A ω) h (fun j => dW j ω) :=
        common_grid_recenter sign β v σ Tx Txm W Y nx (lx k) jx (r k) (r (k + 1)) xl stepMono
          xr ω
      have nextU (ω : Ω) :
        U (r (k + 1)) ω =
          nativeSignedLiftEulerRecenter sign β v σ (U (r k) ω) (B ω) h (fun j => dW j ω) :=
        common_grid_recenter sign β v σ Ty Tym W Y ny (ly k) jy (r k) (r (k + 1)) yl stepMono
          yr ω
      let Kstep := (1 + h) * Lb ^ 2 + 2 * Ls ^ 2
      have refined :
        Integrable (Q (k + 1)) P ∧ D (k + 1) ≤ (1 + h) * D k + h * Kstep * (∫ ω, L ω ∂P) := by
        have e :
          Q (k + 1) = fun ω =>
            nativeLiftSquareDistance
              (nativeSignedLiftEulerRecenter sign β v σ (X (r k) ω) (A ω) h (fun j => dW j ω))
              (nativeSignedLiftEulerRecenter sign β v σ (U (r k) ω) (B ω) h
                (fun j => dW j ω)) := by
          funext ω
          change nativeLiftSquareDistance (X (r (k + 1)) ω) (U (r (k + 1)) ω) = _
          rw [nextX, nextU]
        change
          Integrable (Q (k + 1)) P ∧
            (∫ ω, Q (k + 1) ω ∂P) ≤ (1 + h) * D k + h * Kstep * (∫ ω, L ω ∂P)
        rw [e]
        exact update
      have kstep : Kstep ≤ K :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hH) (sq_nonneg Lb))
          (le_refl _)
      have stepEnergy : D (k + 1) ≤ (1 + c * h) * D k + h * R := by
        refine refined.2.trans ?_
        calc
          _ ≤ (1 + h) * D k + (h * K) * (3 * (D k + S * meshx + S * meshy)) :=
            add_le_add (le_refl _)
              (mul_le_mul (mul_le_mul_of_nonneg_left kstep hp) lE (integral_nonneg L0)
                (mul_nonneg hp K0))
          _ = _ := by dsimp only [c, R]; ring
      have D0 : 0 ≤ D k := integral_nonneg fun ω => sum_nonneg fun _ _ => sq_nonneg _
      have estimate := common_grid_exponential_step D0 R0 c0 (τ0 k) hp old stepEnergy
      have elapsed : τ k + h = τ (k + 1) := by dsimp only [τ, h]; ring
      rw [elapsed] at estimate
      exact ⟨refined.1, estimate⟩
  exact ⟨fun k kn => (prefixEstimate k kn).1, (prefixEstimate n le_rfl).2⟩

end C201.AppendixB.Path
