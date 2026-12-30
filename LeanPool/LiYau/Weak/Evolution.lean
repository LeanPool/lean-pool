/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Tail
public import LeanPool.LiYau.TheoremBLarge

/-! # Evolution between positive times for weak solutions -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel


private lemma decay {t ρ δ C B : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hB : 0 < B) (hsmall : t * (1024 * δ * (Real.log C + 1)) ≤ ρ ^ 2) (D : ℝ) (n : ℕ) :
    2*(C^(n^2)*B)*Real.exp (D - (n*ρ/8)^2/(16*δ*t)) ≤
      2*B*Real.exp D * Real.exp (- (n:ℝ)^2) := by
  have hc : 0 < C := by linarith
  have h : (n:ℝ)^2 * (Real.log C+1) ≤ (n*ρ/8)^2/(16*δ*t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg (n:ℝ))]
  rw [← Real.exp_log hc,← Real.exp_natCast_mul,Nat.cast_pow]
  calc
    _ = 2*B*Real.exp ((n:ℝ)^2*Real.log C + (D - (n*ρ/8)^2/(16*δ*t))) := by
      rw [Real.exp_add]; ring
    _ ≤ 2*B*Real.exp (D + - (n:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add]; ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : LinkKernel X)
  {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
  {W : SolClass.WeakSolData G.S} {u : ℝ → X → ℝ} {T r0 C : ℝ}

section
variable
  (hu : SolClass.WeakSolData.Approx G.S T u) (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
  (hshift : ∀ s, 0 < s → s < T → SolClass.WeakSolData.Approx G.S (T - s) (fun τ => u (s + τ)))
  (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) (hr0 : 0 < r0)

include hA hΛ hδ hLY hu hp hshift hphi hC hr0

lemma short_evolution_of_approx {a b ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r0)
    (ha : 9 * ρ ^ 2 < a) (hb : b + 2 * ρ ^ 2 < T)
    {s t : ℝ} (hs : a ≤ s) (ht : 0 < t) (hst : s + t ≤ b)
    (hsmall : t * (1024 * δ * (Real.log C + 1)) ≤ ρ ^ 2) (o : X) :
    (∫⁻ y, ENNReal.ofReal (G.p t o y) * ENNReal.ofReal (u s y) ∂G.μ) =
      ENNReal.ofReal (u (s+t) o) := by
  have hs' : s ∈ Ioo 0 T := ⟨by nlinarith,by nlinarith⟩
  have hc : Continuous (u s) := hu.1.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨hs',mem_univ z⟩)
  obtain ⟨B,hB,hg⟩ := G.strip_growth_of_approx hu hp hphi hC hρ hr ha hb o
  let R := fun n : ℕ => ((n+1:ℕ):ℝ)*ρ/8
  have hr' (n) : 0 < R n := by unfold R; positivity
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hl : Tendsto R atTop atTop :=
    (hn.atTop_mul_const hρ).atTop_div_const (by norm_num)
  apply G.cutoff_limit hc (fun y => (hp s hs' y).le) ht o hr' hl
  let D := 5*A/δ * (Real.log (2*t)-Real.log t)+Λ*(2*t-t)/δ
  have exponent := tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hn)
  have hz := (Real.tendsto_exp_atBot.comp exponent).const_mul (2 * B * Real.exp D)
  rw [mul_zero] at hz
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  have far := hl.eventually (eventually_ge_atTop (2 * (Real.sqrt Λ * t + 2 * Real.sqrt (A * t))))
  filter_upwards [far] with n hn'
  rw [Real.dist_eq]
  have hc' : 0 < C := by linarith
  refine le_trans ?_ (decay ht hδ hC hB hsmall D (n+1))
  have hw : ContinuousOn (fun q : ℝ × X => u (s+q.1) q.2) (Icc 0 t ×ˢ univ) :=
    hu.1.comp (f := fun q : ℝ × X => (s+q.1,q.2)) (by fun_prop)
      (fun q hq => ⟨⟨by dsimp; linarith [hs'.1,hq.1.1],by dsimp; nlinarith [hq.1.2]⟩,mem_univ _⟩)
  have hh := G.trunc_error_of_approx hA hΛ hδ hLY (hshift s hs'.1 hs'.2) hphi hr0 ht (by nlinarith)
    o (hr' n) (show 0 < 2*(C^((n+1)^2)*B) by positivity) hn' hw (by
      intro τ hτ z hz'
      have hsτ : s+τ ∈ Icc a b := ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
      have positive := hp (s + τ) ⟨by nlinarith [hsτ.1], by nlinarith [hsτ.2]⟩ z
      rw [abs_of_pos positive, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      apply hg (n+1) (by omega) _ hsτ
      rwa [show ((n+1:ℕ):ℝ)*ρ/2 = 4*R n by unfold R; ring])
  simpa only [add_zero] using hh

/-- No boundedness or global integrability of the solution is required. -/
theorem weak_evolution_of_approx (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : a + d < T) (x : X) :
    u (a+d) x = ∫ y, G.p d x y * u a y ∂G.μ := by
  let ρ := min r0 (min (Real.sqrt a/4) (Real.sqrt (T-(a+d))/2))
  have hρ : 0 < ρ := by unfold ρ; have := sub_pos.mpr hb; positivity
  have ha' : 9*ρ ^ 2 < a := by
    have h : ρ ≤ Real.sqrt a/4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [Real.sq_sqrt ha.le]
  have hb' : a+d+2*ρ ^ 2 < T := by
    have h : ρ ≤ Real.sqrt (T-(a+d))/2 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hb.le)]
  let L := 1024*δ * (Real.log C+1)
  have hc (s : ℝ) (hs : a ≤ s) (hs' : s ≤ a+d) : Continuous (u s) :=
    hu.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,mem_univ z⟩)
  have step (n : ℕ) (s t : ℝ) (hs : a ≤ s) (ht : 0 < t) (hst : s+t ≤ a+d)
      (hn : t*L ≤ 2^n*ρ ^ 2) (o : X) :
      (∫⁻ y, ENNReal.ofReal (G.p t o y) * ENNReal.ofReal (u s y) ∂G.μ) =
        ENNReal.ofReal (u (s+t) o) := by
    induction n generalizing s t o with
    | zero =>
      rw [pow_zero,one_mul] at hn
      exact G.short_evolution_of_approx hA hΛ hδ hLY hu hp hshift hphi hC hr0 hρ
        (min_le_left _ _) ha' hb' hs ht hst hn o
    | succ n ih =>
      rw [pow_succ] at hn
      have hh : t/2*L ≤ 2^n*ρ ^ 2 := by linarith
      have ht' : 0 < t/2 := by positivity
      have he := G.toTKernel.lintegral_semigroup ht' ht'
        (ENNReal.measurable_ofReal.comp (hc s hs (by linarith)).measurable) o
      rw [show t/2+t/2=t by ring] at he
      simp only [Function.comp_apply] at he
      rw [← he]
      simp_rw [ih s (t/2) hs ht' (by linarith) hh]
      rw [ih (s+t/2) (t/2) (by linarith) ht' (by linarith) hh, show s+t/2+t/2=s+t by ring]
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (show 0 < ρ ^ 2 by positivity) |>.eventually (eventually_ge_atTop (d*L))).exists
  have h := step n a d le_rfl hd le_rfl hn x
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
    mul_nonneg (G.pos _ hd x y).le (hp a ⟨ha,by linarith⟩ y).le)
    ((G.p_cont hd x).mul (hc a le_rfl (by linarith))).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (G.pos _ hd x _).le]
  rw [h,ENNReal.toReal_ofReal (hp _ ⟨by linarith,hb⟩ x).le]

end

variable
  (hu : W.LocalVersion T u) (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
  (hshift : ∀ s, 0 < s → s < T → W.LocalVersion (T - s) (fun τ => u (s + τ)))
  (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) (hr0 : 0 < r0)

include hA hΛ hδ hLY hu hp hshift hphi hC hr0

lemma short_evolution {a b ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r0)
    (ha : 9 * ρ ^ 2 < a) (hb : b + 2 * ρ ^ 2 < T)
    {s t : ℝ} (hs : a ≤ s) (ht : 0 < t) (hst : s + t ≤ b)
    (hsmall : t * (1024 * δ * (Real.log C + 1)) ≤ ρ ^ 2) (o : X) :
    (∫⁻ y, ENNReal.ofReal (G.p t o y) * ENNReal.ofReal (u s y) ∂G.μ) =
      ENNReal.ofReal (u (s+t) o) := by
  exact G.short_evolution_of_approx hA hΛ hδ hLY hu.approx hp (fun s h h' =>
    (hshift s h h').approx) hphi hC hr0 hρ hr ha hb hs ht hst hsmall o

theorem weak_evolution (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : a + d < T) (x : X) :
    u (a+d) x = ∫ y, G.p d x y * u a y ∂G.μ := by
  exact G.weak_evolution_of_approx hA hΛ hδ hLY hu.approx hp (fun s h h' =>
    (hshift s h h').approx) hphi hC hr0 a d ha hd hb x

end LinkKernel

end LiYau
