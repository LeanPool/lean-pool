/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT - licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveEquations

/-! LeanPool C19Core coarse - graining module. -/


@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site Block : Type}

/-- Exported C19Core declaration: abs_add_difference. -/
private theorem abs_add_difference (x y u v A B : ℝ)
    (h₁ : |x - u| ≤ A) (h₂ : |y - v| ≤ B) : |(x + y) - (u + v)| ≤ A + B := by
  rw [show x + y - (u + v) = (x - u) + (y - v) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Exported C19Core declaration: abs_mul_difference. -/
private theorem abs_mul_difference (a b x y A B U V : ℝ)
    (ha : |a| ≤ A) (hy : |y| ≤ B) (hu : |a - b| ≤ U) (hv : |x - y| ≤ V) :
    |a * x - b * y| ≤ A * V + B * U := by
  rw [show a * x - b * y = a*(x - y)+y*(a - b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hy hu (abs_nonneg _) ((abs_nonneg _).trans hy))

/-- Exported C19Core declaration: abs_pow_difference. -/
private theorem abs_pow_difference (x y M E : ℝ) (n : ℕ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (he : |x - y| ≤ E) :
    |x ^ n - y ^ n| ≤ E * n * M^(n - 1) := by
  refine (abs_pow_sub_pow_le (a := x) (b := y) (n := n)).trans ?_
  have hmax : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    (pow_le_pow_left₀ hmax (max_le hx hy) _) (pow_nonneg hmax _)
    (mul_nonneg ((abs_nonneg _).trans he) (Nat.cast_nonneg _))

/-- Exported C19Core declaration: forceLipschitz. -/
def forceLipschitz (M : ℝ) : ℝ :=
  96 + 6 * M ^ 2 + 3*((M ^ 2 + 361)^5 + 10 * M ^ 2*(M ^ 2 + 361)^4)/19 ^ 8

/-- Exported C19Core declaration: forceLipschitz_nonneg. -/
theorem forceLipschitz_nonneg (M : ℝ) : 0 ≤ forceLipschitz M := by
  unfold forceLipschitz
  positivity

/-- Exported C19Core declaration: spring_lipschitz. -/
theorem spring_lipschitz (g : C19Lattice Site) (c d : Site → ℝ) (E : ℝ)
    (he : ∀ i, |c i - d i| ≤ E) (i : Site) :
    |spring g c i - spring g d i| ≤ 96 * E := by
  rw [spring, spring, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb (n : C19Neighbor) :
      |(c (g.neighbor i n)-c i)-(d (g.neighbor i n)-d i)| ≤ 2 * E := by
    have h := abs_add_difference (c (g.neighbor i n)) (-c i) (d (g.neighbor i n)) (-d i)
      E E (he _) (by rw [show -c i - -d i = -(c i - d i) by ring, abs_neg]; exact he i)
    simpa [sub_eq_add_neg, two_mul] using h
  simp_rw [← mul_sub]
  calc
    _ ≤ 2 * ∑ n, |c19Weight n *
        ((c (g.neighbor i n)-c i)-(d (g.neighbor i n)-d i))| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * ∑ n : C19Neighbor, c19Weight n * (2 * E) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => ?_)) (by norm_num)
      rw [abs_mul, abs_of_pos (c19_weight_positive n)]
      exact mul_le_mul_of_nonneg_left (hb n) (c19_weight_positive n).le
    _ = _ := by rw [← Finset.sum_mul, weights_sum]; ring

/-- Exported C19Core declaration: collinear_force_lipschitz. -/
theorem collinear_force_lipschitz (g : C19Lattice Site) (q r : Amplitudes Site)
    (M E : ℝ)
    (_hM : 0 ≤ M) (hE : 0 ≤ E) (hq : Within q 0 M) (hr : Within r 0 M)
    (he : Within q r E) :
    Within (collinearForce g q) (collinearForce g r) (forceLipschitz M * E) := by
  intro i
  let p := (q i).1
  let c := (q i).2
  let s := (r i).1
  let d := (r i).2
  have hp : |p| ≤ M := by simpa using (hq i).1
  have hc : |c| ≤ M := by simpa using (hq i).2
  have hs : |s| ≤ M := by simpa using (hr i).1
  have hd : |d| ≤ M := by simpa using (hr i).2
  have hps : |p - s| ≤ E := by simpa using (he i).1
  have hcd : |c - d| ≤ E := by simpa using (he i).2
  have hp2 : |p ^ 2 - s ^ 2| ≤ 2 * M*E := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using abs_pow_difference p s M E 2 hp hs hps
  have hc2 : |c ^ 2 - d ^ 2| ≤ 2 * M*E := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using abs_pow_difference c d M E 2 hc hd hcd
  have hsq (x : ℝ) (hx : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs x]
    gcongr
  let A := M ^ 2 + 361
  have hw (x : ℝ) (hx : |x| ≤ M) : |x ^ 2 - 19 ^ 2| ≤ A := by
    rw [abs_le]
    constructor <;> dsimp [A] <;> nlinarith [hsq x hx, sq_nonneg x, sq_nonneg M]
  have hwc := hw c hc
  have hwd := hw d hd
  have hwDiff : |(c ^ 2 - 19 ^ 2)^5 - (d ^ 2 - 19 ^ 2)^5| ≤ (2 * M*E)*5 * A ^ 4 := by
    have hwdiff : |(c ^ 2 - 19 ^ 2) - (d ^ 2 - 19 ^ 2)| ≤ 2 * M*E := by
      simpa only [sub_sub_sub_cancel_right] using hc2
    exact_mod_cast abs_pow_difference (c ^ 2 - 19 ^ 2) (d ^ 2 - 19 ^ 2) A (2 * M*E) 5 hwc hwd hwdiff
  have hwpow : |(c ^ 2 - 19 ^ 2)^5| ≤ A ^ 5 := by
    rw [abs_pow]
    gcongr
  have hpDensity : |p ^ 2 + c ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hsq p hp, hsq c hc]
  have hpDensityDiff : |(p ^ 2 + c ^ 2)-(s ^ 2 + d ^ 2)| ≤ 4 * M*E := by
    convert abs_add_difference (p ^ 2) (c ^ 2) (s ^ 2) (d ^ 2) _ _ hp2 hc2 using 1
    ring
  have hpForce : |matterForce p c - matterForce s d| ≤ 6 * M ^ 2 * E := by
    have h := abs_mul_difference (p ^ 2 + c ^ 2) (s ^ 2 + d ^ 2) p s _ _ _ _ hpDensity hs
      hpDensityDiff hps
    unfold matterForce
    rw [show -(p ^ 2 + c ^ 2)*p - -(s ^ 2 + d ^ 2)*s = -((p ^ 2 + c ^ 2)*p - (s ^ 2 + d ^ 2)*s)
      by ring, abs_neg]
    convert h using 1
    ring
  have hcMatter : |p ^ 2 * c - s ^ 2 * d| ≤ M ^ 2 * E + M*(2 * M*E) :=
    abs_mul_difference (p ^ 2) (s ^ 2) c d _ _ _ _
      (by rw [abs_of_nonneg (sq_nonneg p)]; exact hsq p hp) hd hp2 hcd
  have hcWell :
      |(c ^ 2 - 19 ^ 2) ^ 5 * c - (d ^ 2 - 19 ^ 2) ^ 5 * d| ≤
        A ^ 5 * E + M * ((2 * M * E) * 5 * A ^ 4) :=
    abs_mul_difference _ _ c d _ _ _ _ hwpow hd hwDiff hcd
  have hwellScaled : |(3/19 ^ 8)*((c ^ 2 - 19 ^ 2)^5 * c-(d ^ 2 - 19 ^ 2)^5 * d)| ≤
      (3/19 ^ 8)*(A ^ 5 * E + M*((2 * M*E)*5 * A ^ 4)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)/19 ^ 8)]
    gcongr
  constructor
  · change |matterForce p c - matterForce s d| ≤ _
    refine hpForce.trans (mul_le_mul_of_nonneg_right ?_ hE)
    unfold forceLipschitz
    have : 0 ≤ 3*((M ^ 2 + 361)^5 + 10 * M ^ 2*(M ^ 2 + 361)^4)/19 ^ 8 := by positivity
    linarith
  · have hspring := spring_lipschitz g (fun j => (q j).2) (fun j => (r j).2) E
      (fun j => (he j).2) i
    change |substrateForce p c + _ - (substrateForce s d + _)| ≤ _
    have hsub : |substrateForce p c - substrateForce s d| ≤
        (M ^ 2 * E + M*(2 * M*E)) + (3/19 ^ 8)*(A ^ 5 * E + M*((2 * M*E)*5 * A ^ 4)) := by
      unfold substrateForce
      rw [show
        -(p ^ 2 + 3 * (c ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8) * c -
            -(s ^ 2 + 3 * (d ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8) * d =
          -((p ^ 2 * c - s ^ 2 * d) +
            (3 / 19 ^ 8) *
              ((c ^ 2 - 19 ^ 2) ^ 5 * c - (d ^ 2 - 19 ^ 2) ^ 5 * d)) by ring,
        abs_neg]
      exact (abs_add_le _ _).trans (add_le_add hcMatter hwellScaled)
    refine (abs_add_difference _ _ _ _ _ _ hsub hspring).trans ?_
    unfold forceLipschitz A
    have h : 0 ≤ 3 * M ^ 2 * E := by positivity
    calc
      _ = (96 + 3 * M ^ 2 + 3*((M ^ 2 + 361)^5 + 10 * M ^ 2*(M ^ 2 + 361)^4)/19 ^ 8)*E := by ring
      _ ≤ _ := by nlinarith only [h]

/-- Exported C19Core declaration: Phase. -/
structure Phase (Site : Type) where
  /-- Exported field position. -/
  position : Amplitudes Site
  /-- Exported field velocity. -/
  velocity : Amplitudes Site

/-- Exported C19Core declaration: Phase.Within. -/
def Phase.Within (q r : Phase Site) (E : ℝ) : Prop :=
  CoarseGraining.Within q.position r.position E ∧
    CoarseGraining.Within q.velocity r.velocity E

/-- Exported C19Core declaration: kickDrift. -/
def kickDrift (g : C19Lattice Site) (h : ℝ) (q : Phase Site) (source : Amplitudes Site) :
    Phase Site :=
  let v := fun i => q.velocity i + h • (collinearForce g q.position i + source i)
  ⟨fun i => q.position i + h • v i, v⟩

/-- Exported C19Core declaration: phaseFromLayers. -/
def phaseFromLayers (h : ℝ) (old now : Amplitudes Site) : Phase Site :=
  ⟨now, fun i => h⁻¹ • (now i - old i)⟩

/-- Exported C19Core declaration: centeredAcceleration. -/
def centeredAcceleration (h : ℝ) (old now next : Amplitudes Site) : Amplitudes Site :=
  fun i => (h ^ 2)⁻¹ • (next i - 2 • now i + old i)

/-- Exported C19Core declaration: referenceSource. -/
def referenceSource (g : C19Lattice Site) (h : ℝ) (old now next : Amplitudes Site) :
    Amplitudes Site :=
  fun i => centeredAcceleration h old now next i - collinearForce g now i

/-- Exported C19Core declaration: kickDrift_layers. -/
theorem kickDrift_layers (g : C19Lattice Site) (h : ℝ) (hh : h ≠ 0)
    (old now next : Amplitudes Site) :
    kickDrift g h (phaseFromLayers h old now) (referenceSource g h old now next) =
      phaseFromLayers h now next := by
  have hcancel : h * (h ^ 2)⁻¹ = h⁻¹ := by field_simp
  have hunit : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
  have hunit2 : h * (h * (h ^ 2)⁻¹) = 1 := by rw [hcancel, hunit]
  simp only [kickDrift, phaseFromLayers, referenceSource, add_sub_cancel]
  congr 1 <;> funext i <;> apply Prod.ext <;>
    simp [centeredAcceleration, smul_eq_mul] <;> field_simp <;> ring

/-- Exported C19Core declaration: kickDrift_native. -/
theorem kickDrift_native (g : C19Lattice Site) (h : ℝ) (hh : h ≠ 0)
    (old now : Amplitudes Site) :
    kickDrift g h (phaseFromLayers h old now) 0 =
      phaseFromLayers h now (collinearStep g h old now) := by
  have hz : referenceSource g h old now (collinearStep g h old now) = 0 := by
    funext i
    apply Prod.ext <;> simp [referenceSource, centeredAcceleration, collinearStep, smul_eq_mul] <;>
      field_simp <;> ring
  rw [← hz, kickDrift_layers g h hh]

/-- Exported C19Core declaration: kickDrift_bound. -/
private theorem kickDrift_bound (g : C19Lattice Site) (h M E R : ℝ)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hM : 0 ≤ M) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (q r : Phase Site) (source : Amplitudes Site)
    (hq : Within q.position 0 M) (hr : Within r.position 0 M)
    (he : q.Within r E) (hs : Within source 0 R) :
    (kickDrift g h q 0).Within (kickDrift g h r source)
      ((1 + h*(1 + 2 * forceLipschitz M))*E + 2 * h*R) := by
  let L := forceLipschitz M
  have hL : 0 ≤ L := forceLipschitz_nonneg M
  have hF := collinear_force_lipschitz g q.position r.position M E hM hE hq hr he.1
  have hup (x y a b : ℝ) (hx : |x - y| ≤ E) (ha : |a - b| ≤ L * E + R) :
      |(x + h * a)-(y + h * b)| ≤ E + h*(L * E + R) := by
    apply abs_add_difference _ _ _ _ _ _ hx
    rw [← mul_sub, abs_mul, abs_of_nonneg h₀]
    gcongr
  obtain ⟨Q,V⟩ := he
  have hsource (a b s : ℝ) (hab : |a - b| ≤ L * E) (hsrc : |s| ≤ R) :
      |a-(b + s)| ≤ L * E + R := by
    simpa using abs_add_difference a 0 b s (L * E) R hab (by simpa using hsrc)
  have hv : Within (kickDrift g h q 0).velocity (kickDrift g h r source).velocity
      (E + h*(L * E + R)) := by
    intro i
    have hs₁ : |(source i).1| ≤ R := by simpa using (hs i).1
    have hs₂ : |(source i).2| ≤ R := by simpa using (hs i).2
    constructor
    · simpa [kickDrift, smul_eq_mul, mul_add] using
        (hup _ _ _ _ (V i).1 (hsource _ _ _ (hF i).1 hs₁))
    · simpa [kickDrift, smul_eq_mul, mul_add] using
        (hup _ _ _ _ (V i).2 (hsource _ _ _ (hF i).2 hs₂))
  have hsmall : h * h*(L * E + R) ≤ h*(L * E + R) := by
    have hh : h * h ≤ h := by nlinarith
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hvb : E + h*(L * E + R) ≤ (1 + h*(1 + 2 * L))*E + 2 * h*R := by
    nlinarith only [mul_nonneg h₀ hE, mul_nonneg h₀ hR, mul_nonneg h₀ (mul_nonneg hL hE)]
  have hqb : E + h*(E + h*(L * E + R)) ≤ (1 + h*(1 + 2 * L))*E + 2 * h*R := by nlinarith
  refine ⟨?_, fun i => ⟨(hv i).1.trans hvb, (hv i).2.trans hvb⟩⟩
  intro i
  have hd (x y : ℝ) (hh : |x - y| ≤ E + h*(L * E + R)) :
      |h * x - h * y| ≤ h*(E + h*(L * E + R)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h₀]
    gcongr
  exact ⟨(abs_add_difference _ _ _ _ _ _ (Q i).1 (hd _ _ (hv i).1)).trans hqb,
    (abs_add_difference _ _ _ _ _ _ (Q i).2 (hd _ _ (hv i).2)).trans hqb⟩

/-- Exported C19Core declaration: errorEnvelope. -/
def errorEnvelope (h M E R : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((1 + 2 * forceLipschitz M)*(n * h)) * (E + 2*(n * h)*R)

/-- Exported C19Core declaration: centered_stability. -/
theorem centered_stability (g : C19Lattice Site) (h M E R : ℝ) (N : ℕ)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hM : 1 ≤ M) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (native ref : ℕ → Phase Site) (source : ℕ → Amplitudes Site)
    (hn : ∀ n, native (n + 1) = kickDrift g h (native n) 0)
    (hr : ∀ n, ref (n + 1) = kickDrift g h (ref n) (source n))
    (hi : (native 0).Within (ref 0) E)
    (href : ∀ n ≤ N, Within (ref n).position 0 (M - 1))
    (hsource : ∀ n < N, Within (source n) 0 R)
    (hslack : errorEnvelope h M E R N ≤ 1) :
    ∀ n ≤ N, (native n).Within (ref n) (errorEnvelope h M E R n) := by
  let C := 1 + 2 * forceLipschitz M
  have hC : 0 ≤ C := by dsimp [C]; linarith [forceLipschitz_nonneg M]
  have mono (n m : ℕ) (hnm : n ≤ m) :
      errorEnvelope h M E R n ≤ errorEnvelope h M E R m := by
    unfold errorEnvelope
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    gcongr
  intro n
  induction n with
  | zero => simpa [errorEnvelope] using hi
  | succ n ih =>
    intro hnN
    have hnN' : n ≤ N := by omega
    have hnN'' : n < N := by omega
    have hb := ih hnN'
    have hclose := (mono n N hnN').trans hslack
    have hnative : Within (native n).position 0 M := by
      intro i
      have widen (x y : ℝ) (hxy : |x - y| ≤ errorEnvelope h M E R n)
          (hy : |y - 0| ≤ M - 1) : |x - 0| ≤ M := by
        rw [show x - 0 = (x - y)+(y - 0) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      exact ⟨widen _ _ (hb.1 i).1 (href n hnN' i).1,
        widen _ _ (hb.1 i).2 (href n hnN' i).2⟩
    have hrefM : Within (ref n).position 0 M :=
      fun i => ⟨(href n hnN' i).1.trans (by linarith), (href n hnN' i).2.trans (by linarith)⟩
    have hEnv : 0 ≤ errorEnvelope h M E R n := by unfold errorEnvelope; positivity
    have hstep := kickDrift_bound g h M _ R h₀ h₁ (by linarith) hEnv hR
      (native n) (ref n) (source n) hnative hrefM hb (hsource n hnN'')
    rw [hn n, hr n]
    have hnext : (1 + h * C)*errorEnvelope h M E R n + 2 * h*R ≤
        errorEnvelope h M E R (n + 1) := by
      have hExp : 1 + h * C ≤ Real.exp (h * C) := by
        simpa [add_comm] using Real.add_one_le_exp (h * C)
      have hOne : 1 ≤ Real.exp (h * C + C*(n * h)) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      change _ ≤ Real.exp (C*((↑(n + 1):ℝ)*h)) * (E + 2*((↑(n + 1):ℝ)*h)*R)
      rw [Nat.cast_add, Nat.cast_one, show C*((n + 1:ℝ)*h) = h * C + C*(n * h) by ring]
      have hu := mul_le_mul_of_nonneg_right hExp hEnv
      have hv := mul_le_mul_of_nonneg_right hOne (show 0 ≤ 2 * h*R by positivity)
      change (1 + h * C)*errorEnvelope h M E R n ≤ _ at hu
      rw [one_mul] at hv
      calc
        _ ≤ Real.exp (h * C)*errorEnvelope h M E R n + Real.exp (h * C + C*(n * h))*(2 * h*R) :=
          add_le_add hu hv
        _ = _ := by
          unfold errorEnvelope
          change _ * (Real.exp (C*(n * h)) * _) + _ = _
          rw [Real.exp_add]
          ring
    exact ⟨fun i => ⟨(hstep.1 i).1.trans hnext, (hstep.1 i).2.trans hnext⟩,
      fun i => ⟨(hstep.2 i).1.trans hnext, (hstep.2 i).2.trans hnext⟩⟩

/-- Exported C19Core declaration: layerPhase. -/
def layerPhase (h : ℝ) (q : ℕ → Amplitudes Site) (n : ℕ) : Phase Site :=
  phaseFromLayers h (q n) (q (n + 1))

/-- Exported C19Core declaration: reference_layers_bound. -/
private theorem reference_layers_bound (g : C19Lattice Site) (h M R : ℝ) (N : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hM : 1 ≤ M) (hR : 0 ≤ R)
    (native ref : ℕ → Amplitudes Site)
    (hn : ∀ n, native (n + 2) = collinearStep g h (native n) (native (n + 1)))
    (hi₀ : native 0 = ref 0) (hi₁ : native 1 = ref 1)
    (href : ∀ n ≤ N, Within (ref (n + 1)) 0 (M - 1))
    (hs : ∀ n < N, Within (centeredAcceleration h (ref n) (ref (n + 1)) (ref (n + 2)))
      (collinearForce g (ref (n + 1))) R)
    (hslack : errorEnvelope h M 0 R N ≤ 1) :
    ∀ n ≤ N, (layerPhase h native n).Within (layerPhase h ref n)
      (errorEnvelope h M 0 R n) := by
  let source := fun n => referenceSource g h (ref n) (ref (n + 1)) (ref (n + 2))
  refine centered_stability g h M 0 R N hh.le hh₁ hM (by norm_num) hR
    (layerPhase h native) (layerPhase h ref) source ?_ ?_ ?_ href ?_ hslack
  · intro n
    simp only [layerPhase, kickDrift_native g h hh.ne', hn n, Nat.add_assoc]
  · intro n
    simp only [layerPhase, source, kickDrift_layers g h hh.ne', Nat.add_assoc]
  · have hstart : layerPhase h native 0 = layerPhase h ref 0 := by
      simp [layerPhase, hi₀, hi₁]
    rw [hstart]
    exact ⟨fun i => by simp, fun i => by simp⟩
  · intro n hnN i
    simpa [source, referenceSource] using hs n hnN i

/-- Two compatible position samples suffice. Both reference and native velocities are
the corresponding staggered secants. -/
theorem longWave_convergence (g : C19Lattice Site) (ε h M Mx Mt : ℝ) (N : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hM : 1 ≤ M) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (native ref : ℕ → Amplitudes Site) (H : ℕ → Site → Hessian)
    (hn : ∀ n, native (n + 2) = collinearStep g h (native n) (native (n + 1)))
    (hi₀ : native 0 = ref 0) (hi₁ : native 1 = ref 1)
    (href : ∀ n ≤ N, Within (ref (n + 1)) 0 (M - 1))
    (hx : ∀ n < N, SpatialTaylor g ε Mx (fun i => (ref (n + 1) i).2) (H n))
    (ht : ∀ n < N, TemporalTaylor h Mt (ref n) (ref (n + 1)) (ref (n + 2))
      (effectiveForce ε (ref (n + 1)) (H n)))
    (hslack : errorEnvelope h M 0 (Mt * h ^ 2 + 24 * Mx * ε ^ 4) N ≤ 1) :
    ∀ n ≤ N, (layerPhase h native n).Within (layerPhase h ref n)
      (errorEnvelope h M 0 (Mt * h ^ 2 + 24 * Mx*ε^4) n) := by
  refine reference_layers_bound g h M _ N hh hh₁ hM (by positivity) native ref
    hn hi₀ hi₁ href (fun n hnN => ?_) hslack
  exact coupled_consistency g ε h Mx Mt (ref n) (ref (n + 1)) (ref (n + 2)) (H n)
    (hx n hnN) (ht n hnN)

/-- At fixed native time the two local equations are the strict limiting pair. -/
theorem local_limit_convergence (g : C19Lattice Site) (ε h M Mx Mt D : ℝ) (N : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hM : 1 ≤ M) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt) (hD : 0 ≤ D)
    (native ref : ℕ → Amplitudes Site) (H : ℕ → Site → Hessian)
    (hn : ∀ n, native (n + 2) = collinearStep g h (native n) (native (n + 1)))
    (hi₀ : native 0 = ref 0) (hi₁ : native 1 = ref 1)
    (href : ∀ n ≤ N, Within (ref (n + 1)) 0 (M - 1))
    (htrace : ∀ n i, |trace (H n i)| ≤ D)
    (hx : ∀ n < N, SpatialTaylor g ε Mx (fun i => (ref (n + 1) i).2) (H n))
    (ht : ∀ n < N, TemporalTaylor h Mt (ref n) (ref (n + 1)) (ref (n + 2))
      (effectiveForce 0 (ref (n + 1)) (H n)))
    (hslack :
      errorEnvelope h M 0 (Mt * h ^ 2 + 24 * Mx * ε ^ 4 + 12 * D * ε ^ 2) N ≤ 1) :
    ∀ n ≤ N, (layerPhase h native n).Within (layerPhase h ref n)
      (errorEnvelope h M 0 (Mt * h ^ 2 + 24 * Mx*ε^4 + 12 * D*ε^2) n) := by
  refine reference_layers_bound g h M _ N hh hh₁ hM (by positivity) native ref
    hn hi₀ hi₁ href (fun n hnN => ?_) hslack
  exact local_consistency g ε h Mx Mt D (ref n) (ref (n + 1)) (ref (n + 2)) (H n)
    hD hx0 (htrace n) (hx n hnN) (ht n hnN)

/-- Bounds are uniform in the number of resolved sites, blocks, and time samples. -/
theorem errorEnvelope_longWave (h ε T M K : ℝ) (n : ℕ)
    (hh : 0 ≤ h) (hhε : h ≤ ε ^ 2) (hT : (n : ℝ) * h ≤ T) (_hK : 0 ≤ K)
    (Mx Mt : ℝ) (hx : 0 ≤ Mx) (ht : 0 ≤ Mt) (hcoeff : Mt + 24 * Mx ≤ K) :
    errorEnvelope h M 0 (Mt * h ^ 2 + 24 * Mx * ε ^ 4) n ≤
      (Real.exp ((1 + 2 * forceLipschitz M)*T) * (2 * T*K)) * ε^4 := by
  have htime : 0 ≤ (n : ℝ)*h := by positivity
  have hT0 := htime.trans hT
  have h2 : h ^ 2 ≤ ε^4 := by
    calc
      h ^ 2 ≤ (ε^2)^2 := pow_le_pow_left₀ hh hhε 2
      _ = _ := by ring
  have hr : Mt * h ^ 2 + 24 * Mx*ε^4 ≤ K*ε^4 := by
    calc
      _ ≤ Mt*ε^4 + 24 * Mx*ε^4 :=
        add_le_add_left (mul_le_mul_of_nonneg_left h2 ht) _
      _ = (Mt + 24 * Mx)*ε^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  unfold errorEnvelope
  rw [zero_add, show Real.exp ((1 + 2 * forceLipschitz M)*T) * (2 * T*K) * ε^4 =
    Real.exp ((1 + 2 * forceLipschitz M)*T) * (2 * T*(K*ε^4)) by ring]
  have hC := forceLipschitz_nonneg M
  gcongr

/-- Exported C19Core declaration: correction_resolved. -/
theorem correction_resolved (K ε E : ℝ) (hε : 0 < ε) (he : E ≤ K * ε ^ 4) :
    E / ε ^ 2 ≤ K * ε ^ 2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hε)).2
  convert he using 1
  ring

/-- Exported C19Core declaration: envelope_tendsTo_zero. -/
theorem envelope_tendsTo_zero (K : ℝ) (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun ε : ℝ => K*ε^n) (nhds 0) (nhds 0) := by
  have hp : ContinuousAt (fun ε : ℝ => K*ε^n) 0 :=
    continuousAt_const.mul (continuousAt_id.pow n)
  simpa only [id_eq, zero_pow (Nat.ne_of_gt hn), mul_zero] using hp.tendsto

/-- An explicit sufficient refinement condition for the stability bootstrap. -/
theorem longWave_eventual_slack (K : ℝ) :
    ∀ᶠ ε : ℝ in nhds 0, K*ε^4 ≤ 1 := by
  have h := (envelope_tendsTo_zero K 4 (by decide)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [h] with ε hε using le_of_lt hε

/-- Block averages of the exact reference samples preserve the uniform error bound. -/
theorem block_mean_error [Fintype Site] (blocks : Partition Site Block) (b : Block)
    (q r : Site → ℝ) (E : ℝ) (he : ∀ i, |q i - r i| ≤ E) :
    ‖blocks.mean (fun i => (q i : ℂ)) b - blocks.mean (fun i => (r i : ℂ)) b‖ ≤ E := by
  have hvol : 0 < (blocks.volume b : ℝ) := by exact_mod_cast blocks.volume_pos b
  rw [← mean_sub]
  simp only [Partition.mean, norm_div, Complex.norm_natCast, ← Complex.ofReal_sub]
  apply (div_le_iff₀ hvol).2
  calc
    _ ≤ ∑ i ∈ blocks.sites b, |q i - r i| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        norm_sum_le (blocks.sites b) (fun i => ((q i - r i : ℝ) : ℂ))
    _ ≤ ∑ _i ∈ blocks.sites b, E := Finset.sum_le_sum (fun i _ => he i)
    _ = E * (blocks.volume b : ℝ) := by simp [Partition.volume, mul_comm]

/-- Exported C19Core declaration: block_fields_error. -/
theorem block_fields_error [Fintype Site] (blocks : Partition Site Block)
    (q r : Amplitudes Site) (E : ℝ) (he : Within q r E) (b : Block) :
    ‖(blocks.fields (collinear q)).psi b 0 - (blocks.fields (collinear r)).psi b 0‖ ≤ E ∧
    ‖(blocks.fields (collinear q)).chi b 0 - (blocks.fields (collinear r)).chi b 0‖ ≤ E := by
  simp only [Partition.fields, collinear, c3ScaleReal, basis, ite_true]
  constructor
  · simpa only [mul_one] using block_mean_error blocks b _ _ E (fun i => (he i).1)
  · simpa only [mul_one] using block_mean_error blocks b _ _ E (fun i => (he i).2)

/-- Exported C19Core declaration: block_longWave_rate. -/
theorem block_longWave_rate [Fintype Site] (g : C19Lattice Site)
    (blocks : Partition Site Block) (ε h T M Mx Mt : ℝ) (N : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hhε : h ≤ ε ^ 2) (hT : (N : ℝ) * h ≤ T)
    (hM : 1 ≤ M) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (native ref : ℕ → Amplitudes Site) (H : ℕ → Site → Hessian)
    (hn : ∀ n, native (n + 2) = collinearStep g h (native n) (native (n + 1)))
    (hi₀ : native 0 = ref 0) (hi₁ : native 1 = ref 1)
    (href : ∀ n ≤ N, Within (ref (n + 1)) 0 (M - 1))
    (hx : ∀ n < N, SpatialTaylor g ε Mx (fun i => (ref (n + 1) i).2) (H n))
    (ht : ∀ n < N, TemporalTaylor h Mt (ref n) (ref (n + 1)) (ref (n + 2))
      (effectiveForce ε (ref (n + 1)) (H n)))
    (hslack :
      Real.exp ((1 + 2 * forceLipschitz M) * T) *
        (2 * T * (Mt + 24 * Mx)) * ε ^ 4 ≤ 1) :
    ∀ n ≤ N, ∀ b,
      let q := blocks.fields (collinear (native (n + 1)))
      let r := blocks.fields (collinear (ref (n + 1)))
      let bound := Real.exp ((1 + 2 * forceLipschitz M)*T) * (2 * T*(Mt + 24 * Mx)) * ε^4
      ‖q.psi b 0 - r.psi b 0‖ ≤ bound ∧ ‖q.chi b 0 - r.chi b 0‖ ≤ bound := by
  let K := Mt + 24 * Mx
  have rate (n : ℕ) (hnN : n ≤ N) := errorEnvelope_longWave h ε T M K n hh.le hhε
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hnN : (n : ℝ) ≤ N) hh.le).trans hT)
    (by dsimp [K]; positivity) Mx Mt hx0 ht0 le_rfl
  have he := longWave_convergence g ε h M Mx Mt N hh hh₁ hM hx0 ht0 native ref H
    hn hi₀ hi₁ href hx ht ((rate N le_rfl).trans hslack)
  intro n hnN b
  have hblock := block_fields_error blocks _ _ _ (he n hnN).1 b
  exact ⟨hblock.1.trans (rate n hnN), hblock.2.trans (rate n hnN)⟩

end
end C19Core.CoarseGraining
