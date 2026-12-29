/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerCommonGrid
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerObservedWeakMax

/-! # The exact original Euler frozen-state energy on a common physical grid -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace C201.AppendixB.Path
private theorem physical_max_old_left_triangle {d : Type*} [Fintype d] (u w x y : d → ℝ) :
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

private theorem physical_max_measurable_dist {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    (x y : Ω → d → ℝ) (xm : Measurable x) (ym : Measurable y) :
    Measurable fun ω => nativeLiftSquareDistance (x ω) (y ω) := by
  unfold nativeLiftSquareDistance
  exact
    measurable_fun_sum _ fun i _ =>
      (((measurable_pi_apply i).comp xm).sub ((measurable_pi_apply i).comp ym)).pow_const 2

/-- The actual own-left states on two different meshes differ in expected
squared energy by O(mesh₁+mesh₂) uniformly in every deterministic common
refinement, rather than a bound growing with the number of dates. -/
theorem native_signed_euler_frozen_pair_energy {Ω d m : Type*} [M : MeasurableSpace Ω]
    [Fintype d] [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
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
          Lb ^ 2 * ∑ i, (p i - q i) ^ 2)
    (sLip : ∀ p q, (∑ i, ∑ j, (σ p i j - σ q i j) ^ 2) ≤ Ls ^ 2 * ∑ i, (p i - q i) ^ 2) :
    let A k := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
    let B k := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
    let H := b - a
    let K := (1 + H) * Lb ^ 2 + 2 * Ls ^ 2
    let S :=
      (Fintype.card d : ℝ) * C ^ 2 * H +
        2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2
    ∀ k < n,
      Integrable (fun ω => nativeLiftSquareDistance (A k ω) (B k ω)) P ∧
        (∫ ω, nativeLiftSquareDistance (A k ω) (B k ω) ∂P) ≤
          3 * S * (1 + 3 * K * H * Real.exp ((1 + 3 * K) * H)) * (meshx + meshy) := by
  classical
  let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
  let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
  let H := b - a
  let K := (1 + H) * Lb ^ 2 + 2 * Ls ^ 2
  let S :=
    (Fintype.card d : ℝ) * C ^ 2 * H + 2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2
  let R := 3 * K * S * (meshx + meshy)
  let Q (k : ℕ) (ω : Ω) := nativeLiftSquareDistance (X (r k) ω) (U (r k) ω)
  let D (k : ℕ) := ∫ ω, Q k ω ∂P
  have H0 : 0 ≤ H := sub_nonneg.mpr ab
  have K0 : 0 ≤ K := by dsimp only [K]; positivity
  have S0 : 0 ≤ S := by dsimp only [S]; positivity
  have R0 : 0 ≤ R := by dsimp only [R]; positivity
  have ra (k : ℕ) : a ≤ r k := r0 ▸ rm (Nat.zero_le k)
  have rb (k : ℕ) (hk : k ≤ n) : r k ≤ b := (rm hk).trans hend
  have bm (i : d) : Measurable (fun z => nativeLiftSignedDrift sign β v z i) :=
    (βm i).add (measurable_const.mul (vm i))
  have node (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (j : ℕ) :
    @Measurable Ω (d → ℝ) (F (T j)) _ (nativeSignedLiftEulerNode sign β v σ T W Y j) :=
    native_signed_lift_euler_node_adapted sign β v σ T tm W Y F Fm (t0.symm ▸ Ym) Wm βm vm sm
      j
  have lag (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (N j k : ℕ) (kn : k ≤ n) (jn : j < N)
    (leL : T j ≤ r k) (leR : r k ≤ T (j + 1)) (mesh : ℝ) (hmesh : r k - T j ≤ mesh) :
    let V := nativeSignedLiftEulerPath sign β v σ T W Y N (r k)
    let J := nativeSignedLiftEulerNode sign β v σ T W Y j
    Integrable (fun ω => nativeLiftSquareDistance (V ω) (J ω)) P ∧
      (∫ ω, nativeLiftSquareDistance (V ω) (J ω) ∂P) ≤ S * mesh := by
    let J := nativeSignedLiftEulerNode sign β v σ T W Y j
    let s : Icc a b := ⟨T j, ⟨t0 ▸ tm (Nat.zero_le j), leL.trans (rb k kn)⟩⟩
    let t : Icc a b := ⟨r k, ⟨ra k, rb k kn⟩⟩
    have st : s ≤ t := leL
    have wm (i : m) : Measurable fun ω => W (r k) ω i - W (T j) ω i :=
      ((Wm (r k) i).mono (wd.pastLe t) le_rfl).sub ((Wm (T j) i).mono (wd.pastLe s) le_rfl)
    have ans :=
      native_signed_lift_euler_own_left_square P (F (T j)) (wd.pastLe s) sign β v σ T W Y j
        (r k) C C C0 C0 (node T tm t0 j) bm sm bb sb wm (wd.fresh s t st) (wd.axes s t st)
        (wd.oneInt s t st) (wd.mean s t st) (wd.twoInt s t st) (wd.second s t st)
    have h0 : 0 ≤ r k - T j := sub_nonneg.mpr leL
    have hH : r k - T j ≤ H := sub_le_sub (rb k kn) s.property.1
    dsimp only at ans ⊢
    simp_rw [native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N j jn (r k) leL leR]
    refine ⟨ans.1, ?_⟩
    have Jm : Measurable J := (node T tm t0 j).mono (wd.pastLe s) le_rfl
    refine
      (native_euler_own_left_linear_bound P _ _ _ (r k - T j) H C h0 hH C0
            (fun i => (bm i).comp Jm) (fun i l => (sm i l).comp Jm) (fun ω i => bb (J ω) i)
            (fun ω i l => sb (J ω) i l) ans.2).trans
        ?_
    exact (mul_le_mul_of_nonneg_right hmesh S0).trans_eq (mul_comm _ _)
  dsimp only
  intro k kn
  have pref :=
    native_signed_euler_common_grid_l2 P ab F W Fm Wm wd sign β v σ Y Ym βm vm sm Tx Ty r Txm
      Tym rm x0 y0 r0 nx ny k (rb k kn.le) lx ly meshx meshy C Lb Ls mx0 my0 C0
      (fun l ll => px l (ll.trans kn)) (fun l ll => py l (ll.trans kn)) bb sb bLip sLip
  have Iq : Integrable (Q k) P := pref.1 k le_rfl
  have dk : D k ≤ R * H * Real.exp ((1 + 3 * K) * H) := by
    apply pref.2.trans
    have h0' := sub_nonneg.mpr (ra k)
    have h1' := sub_le_sub_right (rb k kn.le) a
    exact
      mul_le_mul (mul_le_mul_of_nonneg_left h1' R0)
        (Real.exp_monotone (mul_le_mul_of_nonneg_left h1' (by positivity)))
        (Real.exp_nonneg _) (mul_nonneg R0 H0)
  rcases px k kn with ⟨jx, xl, xr, xg⟩
  rcases py k kn with ⟨jy, yl, yr, yg⟩
  let A := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
  let B := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
  let x := X (r k)
  let y := U (r k)
  let FX (ω : Ω) := nativeLiftSquareDistance (x ω) (A ω)
  let FY (ω : Ω) := nativeLiftSquareDistance (y ω) (B ω)
  let L (ω : Ω) := nativeLiftSquareDistance (A ω) (B ω)
  let s : Icc a b := ⟨r k, ⟨ra k, rb k kn.le⟩⟩
  let t : Icc a b := ⟨r (k + 1), ⟨ra (k + 1), rb (k + 1) kn⟩⟩
  let h := r (k + 1) - r k
  have sr : r k ≤ r (k + 1) := rm (Nat.le_succ k)
  have st : s ≤ t := sr
  have hp : 0 ≤ h := sub_nonneg.mpr st
  have hH : h ≤ H := sub_le_sub t.property.2 s.property.1
  have ax : @Measurable Ω (d → ℝ) (F (r k)) _ A := (node Tx Txm x0 _).mono (Fm xl) le_rfl
  have ay : @Measurable Ω (d → ℝ) (F (r k)) _ B := (node Ty Tym y0 _).mono (Fm yl) le_rfl
  have fx := lag Tx Txm x0 nx (lx k) k kn.le jx xl (sr.trans xr) meshx xg
  have fy := lag Ty Tym y0 ny (ly k) k kn.le jy yl (sr.trans yr) meshy yg
  have fxi : Integrable FX P := fx.1
  have fyi : Integrable FY P := fy.1
  have tri (ω : Ω) : L ω ≤ 3 * (Q k ω + FX ω + FY ω) :=
    physical_max_old_left_triangle (A ω) (B ω) (x ω) (y ω)
  have L0 (ω : Ω) : 0 ≤ L ω := sum_nonneg fun _ _ => sq_nonneg _
  have Lm : Measurable L :=
    physical_max_measurable_dist A B (ax.mono (wd.pastLe s) le_rfl)
      (ay.mono (wd.pastLe s) le_rfl)
  have major : Integrable (fun ω => 3 * (Q k ω + FX ω + FY ω)) P :=
    ((Iq.add fxi).add fyi).const_mul _
  have Li : Integrable L P :=
    major.mono' Lm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (L0 ω)]
        exact tri ω)
  have lE : (∫ ω, L ω ∂P) ≤ 3 * (D k + S * meshx + S * meshy) := by
    have p := integral_mono Li major tri
    have e1 : (∫ ω, Q k ω + FX ω + FY ω ∂P) = (∫ ω, Q k ω + FX ω ∂P) + (∫ ω, FY ω ∂P) :=
      integral_add (Iq.add fxi) fyi
    have e2 : (∫ ω, Q k ω + FX ω ∂P) = D k + (∫ ω, FX ω ∂P) := integral_add Iq fxi
    rw [integral_const_mul, e1, e2] at p
    exact
      p.trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (D k)) fx.2) fy.2)
          (by norm_num))
  refine ⟨Li, lE.trans ?_⟩
  calc
    _ ≤ 3 * (R * H * Real.exp ((1 + 3 * K) * H) + S * meshx + S * meshy) := by
      linarith only [dk]
    _ = _ := by dsimp only [R]; ring
/-- Actual all-observation probability bound at one physical coordinate:
the right side decays with the original two meshes, uniformly in the
number and placement of intermediate observations. -/
theorem native_signed_euler_pair_observed_rate {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m]
    (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
    (F : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → m → ℝ)
    (Fm : Monotone F) (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j))
    (wd : NativeWindowDriverWitness (a := a) (b := b) P (fun t => F t) (fun t => W t))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F a) _ Y)
    (βm : ∀ i, Measurable (β · i)) (vm : ∀ i, Measurable (v · i))
    (sm : ∀ i j, Measurable (fun z => σ z i j))
    (Tx Ty : ℕ → ℝ) (r : ℕ → Icc a b) (Txm : Monotone Tx) (Tym : Monotone Ty)
    (rm : Monotone r) (x0 : Tx 0 = a) (y0 : Ty 0 = a) (r0 : (r 0 : ℝ) = a)
    (nx ny n : ℕ) (lx ly : ℕ → ℕ)
    (pxl : ∀ k, Tx (lx k) ≤ r k) (pyl : ∀ k, Ty (ly k) ≤ r k)
    (pxr : ∀ k < n, lx k < nx ∧ (r (k + 1) : ℝ) ≤ Tx (lx k + 1))
    (pyr : ∀ k < n, ly k < ny ∧ (r (k + 1) : ℝ) ≤ Ty (ly k + 1))
    (C : ℝ) (C0 : 0 ≤ C)
    (bb : ∀ z i, ‖β z i + sign.value * v z i‖ ≤ C)
    (sb : ∀ z i j, ‖σ z i j‖ ≤ C)
    (meshx meshy Lb Ls : ℝ) (mx : 0 ≤ meshx) (my : 0 ≤ meshy)
    (xg : ∀ k < n, (r k : ℝ) - Tx (lx k) ≤ meshx)
    (yg : ∀ k < n, (r k : ℝ) - Ty (ly k) ≤ meshy)
    (bLip : ∀ p q, (∑ i, (nativeLiftSignedDrift sign β v p i - nativeLiftSignedDrift sign β v q
      i) ^ 2) ≤ Lb ^ 2 * nativeLiftSquareDistance p q)
    (sLip : ∀ p q, (∑ i, ∑ j, (σ p i j - σ q i j) ^ 2) ≤ Ls ^ 2 * nativeLiftSquareDistance p q)
    (i : d) (e : ℝ) (ep : 0 < e) :
    let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
    let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
    let H := b-a
    let K := (1+H)*Lb^2+2*Ls^2
    let S := (Fintype.card d : ℝ)*C^2*H+2*(Fintype.card d : ℝ)*(Fintype.card m : ℝ)*C^2
    e * P.real {ω | ∃ k ≤ n, e ≤ (X (r k) ω i-U (r k) ω i)^2} ≤
      4*H*(H*Lb^2+2*Ls^2)*(3*S*(1+3*K*H*Real.exp ((1+3*K)*H)))*(meshx+meshy) := by
  classical
  classical
  let A k := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
  let B k := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
  let L k ω := nativeLiftSquareDistance (A k ω) (B k ω)
  let h k := (r (k+1):ℝ)-(r k:ℝ)
  let D k ω := nativeLiftSignedDrift sign β v (A k ω) i-nativeLiftSignedDrift sign β v (B k ω) i
  let V k ω := ∑ j, (Real.sqrt 2*(σ (A k ω) i j-σ (B k ω) i j))^2
  let H := b-a
  let K := (1+H)*Lb^2+2*Ls^2
  let S := (Fintype.card d : ℝ)*C^2*H+2*(Fintype.card d : ℝ)*(Fintype.card m : ℝ)*C^2
  let J := 3*S*(1+3*K*H*Real.exp ((1+3*K)*H))*(meshx+meshy)
  have ab : a ≤ b := (r 0).property.1.trans (r 0).property.2
  have hn0 : 0 ≤ H := sub_nonneg.mpr ab
  have j0 : 0 ≤ J := by dsimp only [J,S,K]; positivity
  have Lest := native_signed_euler_frozen_pair_energy P ab F W Fm Wm wd sign β v σ Y Ym
    βm vm sm Tx Ty (fun k => (r k:ℝ)) Txm Tym (fun k l kl => rm kl) x0 y0 r0 nx ny n
        (r n).property.2
    lx ly meshx meshy C Lb Ls mx my C0
    (fun k kn => ⟨(pxr k kn).1,pxl k,(pxr k kn).2,xg k kn⟩)
    (fun k kn => ⟨(pyr k kn).1,pyl k,(pyr k kn).2,yg k kn⟩) bb sb bLip sLip
  have Am (k : ℕ) : Measurable (A k) :=
    (native_signed_lift_euler_node_adapted sign β v σ Tx Txm W Y F Fm
      (x0.symm ▸ Ym) Wm βm vm sm (lx k)).mono ((Fm (pxl k)).trans (wd.pastLe (r k))) le_rfl
  have Bm (k : ℕ) : Measurable (B k) :=
    (native_signed_lift_euler_node_adapted sign β v σ Ty Tym W Y F Fm
      (y0.symm ▸ Ym) Wm βm vm sm (ly k)).mono ((Fm (pyl k)).trans (wd.pastLe (r k))) le_rfl
  have bm (q : d) : Measurable (fun z => nativeLiftSignedDrift sign β v z q) :=
    (βm q).add ((vm q).const_mul _)
  have Dm (k : ℕ) : Measurable (fun ω => (D k ω)^2) :=
    (((bm i).comp (Am k)).sub ((bm i).comp (Bm k))).pow_const _
  have Vm (k : ℕ) : Measurable (V k) := measurable_fun_sum _ fun j _ =>
    ((((sm i j).comp (Am k)).sub ((sm i j).comp (Bm k))).const_mul _).pow_const _
  have Dle (k : ℕ) (ω : Ω) : (D k ω)^2 ≤ Lb^2*L k ω :=
    (single_le_sum (f := fun j => (nativeLiftSignedDrift sign β v (A k ω) j-
      nativeLiftSignedDrift sign β v (B k ω) j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
        (bLip _ _)
  have Vle (k : ℕ) (ω : Ω) : V k ω ≤ (2*Ls^2)*L k ω := by
    have p := (single_le_sum (f := fun l => ∑ j, (σ (A k ω) l j-σ (B k ω) l j)^2)
      (fun l _ => sum_nonneg (fun j _ => sq_nonneg _)) (mem_univ i)).trans (sLip _ _)
    calc
      V k ω = 2*∑ j, (σ (A k ω) i j-σ (B k ω) i j)^2 := by
        simp only [V,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_sum]
      _ ≤ 2*(Ls^2*L k ω) := mul_le_mul_of_nonneg_left p (by norm_num)
      _ = _ := by ring
  have point (k : ℕ) (kn : k < n) (f : Ω → ℝ) (c : ℝ) (c0 : 0 ≤ c)
      (fm : Measurable f) (f0 : ∀ ω, 0 ≤ f ω) (bound : ∀ ω, f ω ≤ c*L k ω) :
      (∫ ω, f ω ∂P) ≤ c*J := by
    have Il : Integrable (L k) P := (Lest k kn).1
    have It : Integrable (fun ω => c*L k ω) P := Il.const_mul c
    have If : Integrable f P := It.mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (f0 ω)]; exact bound ω))
    exact (integral_mono If It bound).trans
      ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left (Lest k kn).2 c0))
  have hp (k : ℕ) : 0 ≤ h k := sub_nonneg.mpr (rm (Nat.le_succ k))
  have sumT (k : ℕ) : (∑ j ∈ range k, h j) = (r k:ℝ)-(r 0:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; dsimp only [h]; ring
  have tsum : (∑ k ∈ range n, h k) ≤ H := by rw [sumT,r0]; exact sub_le_sub_right (r n).property.2 _
  have total (p : ℕ → ℝ) (c : ℝ) (c0 : 0 ≤ c) (bp : ∀ k < n, p k ≤ c*J) :
      (∑ k ∈ range n, h k*p k) ≤ H*(c*J) := by
    calc
      _ ≤ ∑ k ∈ range n, h k*(c*J) := sum_le_sum (fun k hk =>
        mul_le_mul_of_nonneg_left (bp k (mem_range.mp hk)) (hp k))
      _ = (∑ k ∈ range n, h k)*(c*J) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right tsum (mul_nonneg c0 j0)
  have ds := total (fun k => ∫ ω, (D k ω)^2 ∂P) (Lb^2) (sq_nonneg _) (fun k kn =>
    point k kn _ _ (sq_nonneg _) (Dm k) (fun _ => sq_nonneg _) (Dle k))
  have vs := total (fun k => ∫ ω, V k ω ∂P) (2*Ls^2) (by positivity) (fun k kn =>
    point k kn _ _ (by positivity) (Vm k) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)) (Vle k))
  have ds0 : 0 ≤ ∑ k ∈ range n, h k*∫ ω, (D k ω)^2 ∂P := sum_nonneg
    (fun k _ => mul_nonneg (hp k) (integral_nonneg fun _ => sq_nonneg _))
  have dw := mul_le_mul tsum ds ds0 hn0
  have est := native_signed_euler_pair_observed_weak_max P F W Fm Wm wd sign β v σ Y Ym
    βm vm sm Tx Ty r Txm Tym rm x0 y0 r0 nx ny n lx ly pxl pyl pxr pyr C C0 bb sb i e ep
  apply est.trans
  change 4*((∑ k ∈ range n, h k)*(∑ k ∈ range n, h k*∫ ω, (D k ω)^2 ∂P)+
    ∑ k ∈ range n, h k*∫ ω, V k ω ∂P) ≤ _
  apply (mul_le_mul_of_nonneg_left (add_le_add dw vs) (by norm_num : (0:ℝ) ≤ 4)).trans
  dsimp only [J,H,K,S]
  ring_nf
  exact le_refl _

end C201.AppendixB.Path
