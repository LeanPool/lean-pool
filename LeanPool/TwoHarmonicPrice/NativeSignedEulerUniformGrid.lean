/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerCommonGrid
public import LeanPool.TwoHarmonicPrice.NativeUniformPhysicalRefinement
public import LeanPool.TwoHarmonicPrice.NativePeriodicLiftCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Original signed Euler mean-square estimate at all physical times
The actual uniform Euler paths are compared at their original read time
by a product refinement clipped at its first crossing of that time. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace C201.AppendixB.Path

private theorem native_uniform_euler_mono {a b : ℝ} (ab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro j k jk
  unfold nativeUniformPhysicalDate
  have one : (j : ℝ) ≤ k := by exact_mod_cast jk
  exact
    add_le_add (le_refl a)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left one (sub_nonneg.mpr ab))
        (by positivity))

private theorem native_uniform_euler_start (a b : ℝ) (n : ℕ) :
    nativeUniformPhysicalDate a b n 0 = a := by simp [nativeUniformPhysicalDate]

private theorem native_uniform_euler_end (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    nativeUniformPhysicalDate a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold nativeUniformPhysicalDate
  rw [mul_div_cancel_right₀ _ hn']
  ring

private theorem native_uniform_euler_placement (a b : ℝ) (ab : a ≤ b) {n q k : ℕ} (hn : 0 < n)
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
    exact native_uniform_euler_mono ab _ lo
  refine ⟨(Nat.div_lt_iff_lt_mul hq).2 hk, left, ?_, ?_⟩
  · rw [← native_uniform_embedded_date a b hn hq]
    exact native_uniform_euler_mono ab _ hi
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr left)] using
      native_uniform_left_date_gap a b ab hn hq k

/-- One per-model constant controls the original uniform signed Euler
paths' squared state difference, at every physical time on the same
horizon, by the sum of their true physical meshes. Smoothness and
periodicity are on the actual signed-lift coefficients and the chosen
smooth periodic factor of the actual mobility. -/
theorem native_periodic_signed_euler_uniform_grid_l2 {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m]
    (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → m → ℝ)
    (Fm : Monotone F) (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j))
    (wd : NativeWindowDriverWitness (a := a) (b := b) P (fun t => F t) (fun t => W t))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F a) _ Y)
    (period : d → ℝ) (pp : ∀ i, 0 < period i)
    (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
      ∀ (n q : ℕ), 0 < n → 0 < q → ∀ t ∈ Icc a b,
        let X := nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n) W Y n
        let U := nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b q) W Y q
        Integrable (fun ω => nativeLiftSquareDistance (X t ω) (U t ω)) P ∧
          (∫ ω, nativeLiftSquareDistance (X t ω) (U t ω) ∂P) ≤
            Cstar*((b-a)/(n:ℝ)+(b-a)/(q:ℝ)) := by
  classical
  let drift := nativeLiftSignedDrift sign β v
  have dc (i : d) : ContDiff ℝ 1 (fun x => drift x i) := (βc i).add (contDiff_const.mul (vc i))
  have dp (x : d → ℝ) (z : d → ℤ) : drift (x+nativeRectPeriod period z) = drift x := by
    funext i
    simp only [drift,nativeLiftSignedDrift,βp,vp]
  obtain ⟨C,Lb,Ls,C0,bb,sb,bLip,sLip⟩ :=
    native_periodic_lift_euler_coefficients period pp drift σ dc sc dp sp
  let H := b-a
  let K := (1+H)*Lb^2+2*Ls^2
  let S := (Fintype.card d : ℝ)*C^2*H+2*(Fintype.card d : ℝ)*(Fintype.card m : ℝ)*C^2
  have H0 : 0 ≤ H := sub_nonneg.mpr ab
  have K0 : 0 ≤ K := by dsimp only [K]; positivity
  have S0 : 0 ≤ S := by dsimp only [S]; positivity
  refine ⟨3*K*S*H*Real.exp ((1+3*K)*H),by positivity,?_⟩
  intro n q hn hq t ht
  let Tx := nativeUniformPhysicalDate a b n
  let Ty := nativeUniformPhysicalDate a b q
  let f := nativeUniformPhysicalDate a b (n*q)
  have cut_exists : ∃ k, t ≤ f k := ⟨n*q,by
    change t ≤ nativeUniformPhysicalDate a b (n*q) (n*q)
    rw [native_uniform_euler_end a b (Nat.mul_pos hn hq)]
    exact ht.2⟩
  let stop := Nat.find cut_exists
  have stops : stop ≤ n*q := Nat.find_min' cut_exists (by
    change t ≤ nativeUniformPhysicalDate a b (n*q) (n*q)
    rw [native_uniform_euler_end a b (Nat.mul_pos hn hq)]
    exact ht.2)
  let r (k : ℕ) := min (f k) t
  have rt : r stop = t := min_eq_right (Nat.find_spec cut_exists)
  have xplace (k : ℕ) (hk : k < stop) :
      k/q < n ∧ Tx (k/q) ≤ r k ∧ r (k+1) ≤ Tx (k/q+1) ∧ r k-Tx (k/q) ≤ H/(n:ℝ) := by
    obtain ⟨num,low,high,dist⟩ := native_uniform_euler_placement a b ab hn hq (hk.trans_le stops)
    have below : f k ≤ t := le_of_not_ge (Nat.find_min cut_exists hk)
    have ek : r k = f k := min_eq_left below
    exact ⟨num,by rw [ek]; exact low,
      (min_le_left _ _).trans high,by rw [ek]; exact dist⟩
  have yplace (k : ℕ) (hk : k < stop) :
      k/n < q ∧ Ty (k/n) ≤ r k ∧ r (k+1) ≤ Ty (k/n+1) ∧ r k-Ty (k/n) ≤ H/(q:ℝ) := by
    have j : k < q*n := by rw [Nat.mul_comm]; exact hk.trans_le stops
    have below : f k ≤ t := le_of_not_ge (Nat.find_min cut_exists hk)
    obtain ⟨num,low,high,dist⟩ := native_uniform_euler_placement a b ab hq hn j
    rw [Nat.mul_comm q n] at low high dist
    have ek : r k = f k := min_eq_left below
    exact ⟨num,by rw [ek]; exact low,
      (min_le_left _ _).trans high,by rw [ek]; exact dist⟩
  have r0 : r 0 = a := by dsimp only [r,f]; rw [native_uniform_euler_start,min_eq_left ht.1]
  have mx : 0 ≤ H/(n:ℝ) := by positivity
  have my : 0 ≤ H/(q:ℝ) := by positivity
  have result := native_signed_euler_common_grid_l2 P ab F W Fm Wm wd sign β v σ Y Ym
    (fun i => (βc i).continuous.measurable) (fun i => (vc i).continuous.measurable)
    (fun i j => (sc i j).continuous.measurable) Tx Ty r
    (native_uniform_euler_mono ab n) (native_uniform_euler_mono ab q)
    (fun i j ij => min_le_min (native_uniform_euler_mono ab (n*q) ij) (le_refl t))
    (native_uniform_euler_start a b n) (native_uniform_euler_start a b q) r0
    n q stop (rt.symm ▸ ht.2) (fun k => k/q) (fun k => k/n) (H/(n:ℝ)) (H/(q:ℝ))
    C Lb Ls mx my C0 xplace yplace bb sb bLip sLip
  dsimp only at result ⊢
  have ii := result.1 stop le_rfl
  rw [rt] at ii
  refine ⟨ii,?_⟩
  have ee := result.2
  rw [rt] at ee
  have e : (t-a)*Real.exp ((1+3*K)*(t-a)) ≤ H*Real.exp ((1+3*K)*H) :=
    mul_le_mul (sub_le_sub_right ht.2 a)
      (Real.exp_monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)))
      (Real.exp_nonneg _) H0
  refine ee.trans ?_
  calc
    _ = (3*K*S*(H/(n:ℝ)+H/(q:ℝ)))*((t-a)*Real.exp ((1+3*K)*(t-a))) := by ring
    _ ≤ (3*K*S*(H/(n:ℝ)+H/(q:ℝ)))*(H*Real.exp ((1+3*K)*H)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

/-- Same estimate using only the actual verified original closed-window
driver. The real-clock projection is literal identity on every read in
the physical window; no outside-window law or independent copy is needed. -/
theorem native_periodic_signed_euler_uniform_grid_l2_of_window {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y)
    (period : d → ℝ) (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    ∃ Cstar : ℝ,
      0 ≤ Cstar ∧
        ∀ (n q : ℕ),
          0 < n →
            0 < q →
              ∀ t ∈ Icc a b,
                let X :=
                  nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
                    (fun r => W (projIcc a b ab r)) Y n
                let U :=
                  nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b q)
                    (fun r => W (projIcc a b ab r)) Y q
                Integrable (fun ω => nativeLiftSquareDistance (X t ω) (U t ω)) P ∧
                  (∫ ω, nativeLiftSquareDistance (X t ω) (U t ω) ∂P) ≤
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
  exact
    native_periodic_signed_euler_uniform_grid_l2 P ab F' W' Fm Wm w' sign β v σ Y y' period pp
      βc vc sc βp vp sp

end C201.AppendixB.Path
