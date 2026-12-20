/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerUniformGrid
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerObservedRate

/-! # Nested dense physical observation clocks for the original signed Euler pair -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace C201.AppendixB.Path

private theorem signed_clock_mono (a b : ℝ) (ab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro k l kl
  unfold nativeUniformPhysicalDate
  exact
    add_le_add (le_refl _)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast kl) (sub_nonneg.mpr ab))
        (by positivity))

private theorem signed_clock_zero (a b : ℝ) (n : ℕ) : nativeUniformPhysicalDate a b n 0 = a :=
  by simp [nativeUniformPhysicalDate]

private theorem signed_clock_end (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    nativeUniformPhysicalDate a b n n = b := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold nativeUniformPhysicalDate
  rw [mul_div_cancel_right₀ _ nz]
  ring

/-- The m·2^l physical clocks form a nested family in the actual closed
interval. Their union is dense, including the zero length window. -/
theorem native_signed_physical_dyadic_clocks {a b : ℝ} (ab : a ≤ b) {m : ℕ} (mp : 0 < m) :
    let N (l : ℕ) := m * 2 ^ l
    let r (l : ℕ) (i : Fin (N l + 1)) := nativeUniformWindowTime ab (N l) i
    (∀ l i, ∃ j, r (l + 1) j = r l i) ∧
      DenseRange (fun p : (l : ℕ) × Fin (N l + 1) => r p.1 p.2) := by
  let N (l : ℕ) := m * 2 ^ l
  let r (l : ℕ) (i : Fin (N l + 1)) := nativeUniformWindowTime ab (N l) i
  have pos (l : ℕ) : 0 < N l := by dsimp only [N]; positivity
  have dbl (l : ℕ) : N (l + 1) = N l * 2 := by dsimp only [N]; rw [pow_succ, Nat.mul_assoc]
  dsimp only
  constructor
  · intro l i
    have ij : 2 * i.val ≤ N (l + 1) := by
      rw [dbl, Nat.mul_comm (N l) 2]
      exact Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ i.isLt)
    refine ⟨⟨2 * i.val, Nat.lt_succ_of_le ij⟩, ?_⟩
    apply Subtype.ext
    rw [native_uniform_window_time_val ab (pos (l + 1)) ij,
      native_uniform_window_time_val ab (pos l) (Nat.le_of_lt_succ i.isLt), dbl]
    exact native_uniform_embedded_date a b (pos l) (by decide : 0 < 2) _
  · apply Metric.denseRange_iff.mpr
    intro t ε εp
    obtain ⟨l, lg⟩ := exists_nat_gt ((b - a) / ε)
    have p : l ≤ N l := by
      have hh := Nat.mul_le_mul_right (2 ^ l) (show 1 ≤ m from mp)
      exact l.lt_two_pow_self.le.trans (by simpa only [one_mul] using hh)
    have gap : (b - a) / (N l : ℝ) < ε := by
      have lg' : (b - a) / ε < (N l : ℝ) := lg.trans_le (by exact_mod_cast p)
      apply (div_lt_iff₀ (by exact_mod_cast pos l)).mpr
      simpa only [mul_comm] using (div_lt_iff₀ εp).mp lg'
    let f := nativeUniformPhysicalDate a b (N l)
    have ends : (t : ℝ) ≤ f (N l) := by
      dsimp only [f]; rw [signed_clock_end a b (pos l)]
      exact t.2.2
    have ex : ∃ k, (t : ℝ) ≤ f k := ⟨N l, ends⟩
    let k := Nat.find ex
    have kb : k ≤ N l := Nat.find_min' ex ends
    have kt : (t : ℝ) ≤ f k := Nat.find_spec ex
    refine ⟨⟨l, ⟨k, Nat.lt_succ_of_le kb⟩⟩, ?_⟩
    change |(t : ℝ) - (nativeUniformWindowTime ab (N l) k : ℝ)| < ε
    rw [native_uniform_window_time_val ab (pos l) kb, abs_of_nonpos (sub_nonpos.mpr kt)]
    change -((t : ℝ) - f k) < ε
    by_cases h0 : k = 0
    · rw [h0]
      change -((t : ℝ) - nativeUniformPhysicalDate a b (N l) 0) < ε
      rw [signed_clock_zero]; linarith only [t.2.1, εp]
    · have prev : k - 1 < k := by omega
      have ft : f (k - 1) < t := lt_of_not_ge (Nat.find_min ex prev)
      have kl : k - 1 + 1 = k := by omega
      have g := native_uniform_physical_lag a b (N l) (k - 1)
      rw [kl] at g
      change f k - f (k - 1) = (b - a) / (N l : ℝ) at g
      linarith only [g, ft, gap]
private theorem signed_refinement_placement (a b : ℝ) (ab : a ≤ b) {n q k : ℕ} (hn : 0 < n)
    (hq : 0 < q) (hk : k < n * q) :
    k / q < n ∧
      nativeUniformPhysicalDate a b n (k / q) ≤ nativeUniformPhysicalDate a b (n * q) k ∧
        nativeUniformPhysicalDate a b (n * q) (k + 1) ≤
            nativeUniformPhysicalDate a b n (k / q + 1) ∧
          nativeUniformPhysicalDate a b (n * q) k - nativeUniformPhysicalDate a b n (k / q) ≤
            (b - a) / (n : ℝ) := by
  have lo : q * (k / q) ≤ k := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self k q
  have hi : k + 1 ≤ q * (k / q + 1) := by
    rw [Nat.mul_succ]
    exact Nat.lt_div_mul_add (a := k) hq |>.trans_eq (by rw [Nat.mul_comm (k / q) q])
  have left :
    nativeUniformPhysicalDate a b n (k / q) ≤ nativeUniformPhysicalDate a b (n * q) k := by
    rw [← native_uniform_embedded_date a b hn hq]
    exact signed_clock_mono a b ab _ lo
  refine ⟨(Nat.div_lt_iff_lt_mul hq).2 hk, left, ?_, ?_⟩
  · rw [← native_uniform_embedded_date a b hn hq]
    exact signed_clock_mono a b ab _ hi
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr left)] using
      native_uniform_left_date_gap a b ab hn hq k

/-- If the finite physical clocks are nested and their union is dense,
the exact first-exit estimate passes to every physical time. Only strict
crossings are used, so a maximum attained only at an unsampled point is
not silently identified with an attained discrete maximum. -/
private theorem signed_ae_continuous_crossing {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] (P : Measure Ω) [IsFiniteMeasure P] (count : ℕ → ℕ)
    (date : (n : ℕ) → Fin (count n + 1) → T) (nested : ∀ n i, ∃ j, date (n + 1) j = date n i)
    (dense : DenseRange (fun p : (n : ℕ) × Fin (count n + 1) => date p.1 p.2)) (A : T → Ω → ℝ)
    (cont : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) (e B : ℝ) (ep : 0 < e)
    (grid : ∀ n, e * P.real {ω | ∃ i, e ≤ A (date n i) ω} ≤ B) :
    e * P.real {ω | ∃ t, e < A t ω} ≤ B := by
  let H (n : ℕ) := {ω | ∃ i, e ≤ A (date n i) ω}
  have mono : Monotone H := by
    apply monotone_nat_of_le_succ
    intro n ω hω
    rcases hω with ⟨i, hi⟩
    obtain ⟨j, hj⟩ := nested n i
    exact ⟨j, hj ▸ hi⟩
  have cover : {ω | ∃ t, e < A t ω} ≤ᵐ[P] ⋃ n, H n := by
    filter_upwards [cont] with ω hc
    intro hω
    rcases hω with ⟨t, ht⟩
    have op : IsOpen {u | e < A u ω} := isOpen_lt continuous_const hc
    obtain ⟨⟨n, i⟩, hit⟩ := dense.exists_mem_open op ⟨t, ht⟩
    exact mem_iUnion.mpr ⟨n, i, le_of_lt hit⟩
  have bd (n : ℕ) : P (H n) ≤ ENNReal.ofReal (B / e) := by
    rw [← ofReal_measureReal (μ := P) (s := H n)]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ ep).mpr (by simpa only [mul_comm] using grid n)
  have mass :=
    (measure_mono_ae cover (μ := P)).trans
      ((mono.measure_iUnion (μ := P)).le.trans (iSup_le bd))
  have B0 : 0 ≤ B := (mul_nonneg ep.le measureReal_nonneg).trans (grid 0)
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  rw [ENNReal.toReal_ofReal (div_nonneg B0 ep.le)] at real
  exact (mul_comm _ _).trans_le ((le_div_iff₀ ep).mp real)

/-- On the actual original closed window and actual common driver, the
probability of a strict squared-coordinate crossing anywhere in *continuous
physical time* is bounded by C·(mesh₁+mesh₂)/e. Only a.s. continuity of
the given original driver is needed; there is no observation-grid premise. -/
theorem native_periodic_signed_euler_full_path_probability_rate {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (Wcont : ∀ᵐ ω ∂P, ∀ j, Continuous (fun t => W t ω j)) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y) (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    ∃ Cstar : ℝ,
      0 ≤ Cstar ∧
        ∀ (n q : ℕ),
          0 < n →
            0 < q →
              ∀ i : d,
                ∀ e : ℝ,
                  0 < e →
                    let X :=
                      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
                        (fun t => W (projIcc a b ab t)) Y n
                    let U :=
                      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b q)
                        (fun t => W (projIcc a b ab t)) Y q
                    e * P.real {ω | ∃ t : Icc a b, e < (X t ω i - U t ω i) ^ 2} ≤
                      Cstar * ((b - a) / (n : ℝ) + (b - a) / (q : ℝ)) := by
  classical
  let F' (r : ℝ) := F (projIcc a b ab r)
  let W' (r : ℝ) := W (projIcc a b ab r)
  have Fm : Monotone F' := wd.pastMono.comp (monotone_projIcc ab)
  have Wm (t : ℝ) (j : m) : @Measurable Ω ℝ (F' t) _ (fun ω => W' t ω j) :=
    wd.eval (projIcc a b ab t) j
  have eF : (fun t : Icc a b => F' t) = F := by
    funext t
    simp only [F', projIcc_val]
  have eW : (fun t : Icc a b => W' t) = W := by
    funext t
    simp only [W', projIcc_val]
  have w' : NativeWindowDriverWitness (a := a) (b := b) P (fun t => F' t) (fun t => W' t) := by
    rw [eF, eW]
    exact wd
  have y' : @Measurable Ω (d → ℝ) (F' a) _ Y := by
    have e : F' a = F ⟨a, left_mem_Icc.2 ab⟩ := congrArg F (projIcc_left ab)
    exact e.symm ▸ Ym
  let drift := nativeLiftSignedDrift sign β v
  have dc (i : d) : ContDiff ℝ 1 (fun x => drift x i) :=
    (βc i).add (contDiff_const.mul (vc i))
  have dp (x : d → ℝ) (z : d → ℤ) : drift (x + nativeRectPeriod period z) = drift x := by
    funext i
    simp only [drift, nativeLiftSignedDrift, βp, vp]
  obtain ⟨C, Lb, Ls, C0, bb, sb, bLip, sLip⟩ :=
    native_periodic_lift_euler_coefficients period pp drift σ dc sc dp sp
  let H := b - a
  let K := (1 + H) * Lb ^ 2 + 2 * Ls ^ 2
  let S :=
    (Fintype.card d : ℝ) * C ^ 2 * H + 2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2
  have H0 : 0 ≤ H := sub_nonneg.mpr ab
  have K0 : 0 ≤ K := by dsimp only [K]; positivity
  have S0 : 0 ≤ S := by dsimp only [S]; positivity
  let Mstar :=
    4 * H * (H * Lb ^ 2 + 2 * Ls ^ 2) * (3 * S * (1 + 3 * K * H * Real.exp ((1 + 3 * K) * H)))
  refine ⟨Mstar, by dsimp only [Mstar]; positivity, ?_⟩
  intro n q hn hq i e ep
  let Tx := nativeUniformPhysicalDate a b n
  let Ty := nativeUniformPhysicalDate a b q
  let X := nativeSignedLiftEulerPath sign β v σ Tx W' Y n
  let U := nativeSignedLiftEulerPath sign β v σ Ty W' Y q
  let Nx (l : ℕ) := n * q * 2 ^ l
  let r (l k : ℕ) := nativeUniformWindowTime ab (Nx l) k
  have np (l : ℕ) : 0 < Nx l := by dsimp only [Nx]; positivity
  have rr (l : ℕ) {k : ℕ} (kn : k ≤ Nx l) :
    (r l k : ℝ) = nativeUniformPhysicalDate a b (Nx l) k :=
    native_uniform_window_time_val ab (np l) kn
  have grids := native_signed_physical_dyadic_clocks ab (Nat.mul_pos hn hq)
  let G (t : Icc a b) (ω : Ω) := (X t ω i - U t ω i) ^ 2
  have ac : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [Wcont] with ω hw
    have hc (j : m) : Continuous (fun t => W' t ω j) := (hw j).comp continuous_projIcc
    have v1 :=
      native_signed_lift_euler_path_continuous sign β v σ Tx (signed_clock_mono a b ab n) W' Y
        ω hc n
    have v2 :=
      native_signed_lift_euler_path_continuous sign β v σ Ty (signed_clock_mono a b ab q) W' Y
        ω hc q
    exact
      ((((continuous_apply i).comp v1).comp continuous_subtype_val).sub
            (((continuous_apply i).comp v2).comp continuous_subtype_val)).pow
        2
  dsimp only
  apply signed_ae_continuous_crossing P Nx (fun l i => r l i) grids.1 grids.2 G ac e _ ep
  intro l
  have rm : Monotone (r l) := by
    intro j k jk
    apply (monotone_projIcc ab)
    exact signed_clock_mono a b ab _ (min_le_min_right _ jk)
  have r0 : (r l 0 : ℝ) = a := (rr l (Nat.zero_le _)).trans (signed_clock_zero _ _ _)
  let L k := if k < Nx l then k / (q * 2 ^ l) else 0
  let J k := if k < Nx l then k / (n * 2 ^ l) else 0
  have place (u z : ℕ) (up : 0 < u) (zp : 0 < z) (prod : Nx l = u * z) (k : ℕ)
    (kn : k < Nx l) :
    k / z < u ∧
      nativeUniformPhysicalDate a b u (k / z) ≤ r l k ∧
        (r l (k + 1) : ℝ) ≤ nativeUniformPhysicalDate a b u (k / z + 1) ∧
          (r l k : ℝ) - nativeUniformPhysicalDate a b u (k / z) ≤ H / (u : ℝ) := by
    rw [rr l kn.le, rr l kn, prod]
    exact signed_refinement_placement a b ab up zp (prod ▸ kn)
  have px (k : ℕ) (kn : k < Nx l) :=
    place n (q * 2 ^ l) hn (by positivity) (Nat.mul_assoc _ _ _) k kn
  have py (k : ℕ) (kn : k < Nx l) :=
    place q (n * 2 ^ l) hq (by positivity) (by dsimp only [Nx]; ac_rfl) k kn
  have xl (k : ℕ) : Tx (L k) ≤ r l k := by
    by_cases kk : k < Nx l
    · simpa only [L, ite_eq_left kk] using (px k kk).2.1
    · simpa only [Tx, L, ite_eq_right kk, signed_clock_zero] using (r l k).2.1
  have yl (k : ℕ) : Ty (J k) ≤ r l k := by
    by_cases kk : k < Nx l
    · simpa only [J, ite_eq_left kk] using (py k kk).2.1
    · simpa only [Ty, J, ite_eq_right kk, signed_clock_zero] using (r l k).2.1
  have bound :=
    native_signed_euler_pair_observed_rate P F' W' Fm Wm w' sign β v σ Y y'
      (fun j => (βc j).continuous.measurable) (fun j => (vc j).continuous.measurable)
      (fun j k => (sc j k).continuous.measurable) Tx Ty (r l) (signed_clock_mono a b ab n)
      (signed_clock_mono a b ab q) rm (signed_clock_zero _ _ _) (signed_clock_zero _ _ _) r0 n
      q (Nx l) L J xl yl
      (fun k kn => by
        simpa only [L, ite_eq_left kn] using And.intro (px k kn).1 (px k kn).2.2.1)
      (fun k kn => by
        simpa only [J, ite_eq_left kn] using And.intro (py k kn).1 (py k kn).2.2.1)
      C C0 bb sb (H / (n : ℝ)) (H / (q : ℝ)) Lb Ls (by positivity) (by positivity)
      (fun k kn => by simpa only [L, ite_eq_left kn] using (px k kn).2.2.2)
      (fun k kn => by simpa only [J, ite_eq_left kn] using (py k kn).2.2.2) bLip sLip i e ep
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) ?_) ep.le) bound
  intro ω hit
  obtain ⟨j, hj⟩ := hit
  exact ⟨j, Nat.le_of_lt_succ j.isLt, hj⟩

end C201.AppendixB.Path
