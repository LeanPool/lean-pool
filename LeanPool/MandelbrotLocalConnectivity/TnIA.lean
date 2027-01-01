/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbT
public import LeanPool.MandelbrotLocalConnectivity.TnFC

/-!
# Which ray: the formula

Paper proof: `notes-review/TunRays-proof.md`, section I. The orientation is `Pb.Ctx.orient`
(`MLC/PbT.lean`).
* **`angle`**: let `ψ` conjugate `g = f_c^n` near the little filled set `K` to `f_{y₀}` (`ψ (Φ s)
  = X y₀ s`), let the ray `θ` of `f_c` land at `z ∈ K`, `2^(nm) θ ≡ θ`, and let `2^(ni) θ` be
  modulo `1` in `[t, t + ℓ/2^n]` (digit `a i = 0`)
  or in `[t' - ℓ/2^n, t']` (digit `a i = 1`). Then the ray of `f_{y₀}` of angle `(∑_{i<m} a_i
  2^(m-1-i)) / (2^m - 1)`, that is `0.a₀a₁a₂…` in base `2`, lands at `ψ z`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.TnI
open MLC.FinOrb MLC.LitRen MLC.Pb MLC.RayL
open MLC.StarRot hiding St
open MLC.Str (X St)
open MLC.Prim (fill)
open MLC.Btt (Yb Rb Phi)

variable {n : ℕ} {t t' ε : ℝ} {c y y' y₀ : ℂ} {K N : Set ℂ} {Φ b ψ : ℂ → ℂ}

/-- the number with the binary digits `a 0, …, a (m-1)` -/
def dig (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * dig a m + a m

lemma X_int (c w : ℂ) (n : ℤ) : X c (w + n * (2 * π * I)) = X c w := by
  rw [Str.X, exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← Str.X]

lemma X_iter (hc : c ∈ M) (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    (f c)^[n] (X c w) = X c (2 ^ n * w) := by
  induction n with
  | zero => simp
  | succ n
    ih =>
    rw [Function.iterate_succ_apply', ih,
      Str.X_dyn hc (by
        have hcast : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, re_ofReal_mul]
        positivity)]
    congr 1; ring

lemma X_cont (hc : c ∈ M) : ContinuousOn (X c) {w | 0 < w.re} := (Str.X_hol hc).continuousOn

namespace Ctx
variable (Q : Pb.Ctx c n y t t' y' K Φ b ε N) {k : ℂ → ℤ} {δ : ℝ}
include Q

/-- the points of the rays of angles in `[t, t']` are in `SBar` -/
lemma ray_S {θ u : ℝ} (hθ : θ ∈ Icc t t') (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec (Rb c) y t t') :=
  by
  have p1 := Q.A.C.lt; have p2 := Q.A.C.pos; have p3 := Q.A.C.lt_one
  have h1 : Continuous fun θ => Rb c θ u := (Q.arc_facts (a := 0) (b' := 0) hu).2.2
  have h2 : MapsTo (fun θ => Rb c θ u) (Ioo t t') (Sec (Rb c) y t t') := fun x hx =>
    Q.A.X.mem_sec Q.A.C.mem p1 (by linarith) hx hu
  exact map_mem_closure (x := θ) h1 (by rw [closure_Ioo p1.ne]; exact hθ) h2

/-- the lift of index `0` of a ray that lands on `K` -/
lemma lift0
    (k1 :
      ∀ s ∈ St ε,
        Φ s ∈ closure (Sec (Rb c) y t t') → ∀ m : ℤ, k (s + 2 * π * I * m) = k s + m)
    (k2 :
      ∀ T ⊆ St ε ∩ Φ ⁻¹' closure (Sec (Rb c) y t t'),
        IsPreconnected T → ∀ s ∈ T, ∀ s' ∈ T, k s = k s')
    {θ : ℝ} {z : ℂ} (hl : Ld (Rb c) θ z) (hz : z ∈ K)
    (hθ : ∀ u : ℝ, 0 < u → Rb c θ u ∈ closure (Sec (Rb c) y t t')) (hδ : 0 < δ) :
    ∃ (ζ : ℝ → ℂ) (τ₀ : ℝ),
      ContinuousOn ζ (Iic τ₀) ∧
        ∀ τ ≤ τ₀, ζ τ ∈ St δ ∧ ζ τ ∈ St ε ∧ Φ (ζ τ) = Rb c θ (Real.exp τ) ∧ k (ζ τ) = 0 :=
  by
  obtain ⟨u₁, hu₁, h1⟩ := Q.ray_near hl hz (lt_min hδ Q.Z.pos)
  set τ₀ := Real.log (u₁ / 2) with hτ₀
  have he : ∀ x : ℝ, 0 < Real.exp (min x τ₀) ∧ Real.exp (min x τ₀) < u₁ := fun x => ⟨Real.exp_pos
      _, by
    have h2 := Real.exp_le_exp.2 (min_le_right x τ₀);
      rw [hτ₀, Real.exp_log (by positivity)] at h2; rw [hτ₀]; linarith⟩
  have hH : Continuous fun x : ℝ => b (Rb c θ (Real.exp (min x τ₀))) :=
    Q.Z.bc.comp_continuous ((Q.A.X.cray θ).comp_continuous (by fun_prop) fun x => (he x).1)
      fun x => (h1 _ (he x).1 (he x).2).1
  obtain ⟨L, hL, hLe⟩ :=
    ArcOrder.exists_log1 hH fun x =>
      norm_pos_iff.1 (one_pos.trans (h1 _ (he x).1 (he x).2).2.1)
  have hSt : ∀ x : ℝ, L x ∈ St (min δ ε) := fun x =>
    by
    have h2 := h1 _ (he x).1 (he x).2
    have h3 : (L x).re = Real.log ‖b (Rb c θ (Real.exp (min x τ₀)))‖ := by
      rw [← hLe x, norm_exp, Real.log_exp]
    exact ⟨by rw [h3]; exact Real.log_pos h2.2.1, by rw [h3]; exact h2.2.2⟩
  have hSε : ∀ x, L x ∈ St ε := fun x => Pb.St_mono (min_le_right _ _) (hSt x)
  have hΦ : ∀ x, Φ (L x) = Rb c θ (Real.exp (min x τ₀)) := fun x =>
    Q.Z.Φb _ (h1 _ (he x).1 (he x).2).1 _ (hSε x) (hLe x)
  have hSc : ∀ x, Φ (L x) ∈ closure (Sec (Rb c) y t t') := fun x => by
    rw [hΦ]
    exact hθ _ (he x).1
  refine
    ⟨fun x => L x + 2 * π * I * ((-k (L 0) : ℤ) : ℂ), τ₀,
      (hL.add continuous_const).continuousOn, fun x hx =>
      ⟨Pb.st_int (Pb.St_mono (min_le_left _ _) (hSt x)) _, Pb.st_int (hSε x) _, by
        rw [Q.per (hSε x), hΦ x, min_eq_left hx], ?_⟩⟩
  rw [k1 _ (hSε x) (hSc x),
    k2 (range L) (by rintro _ ⟨x, rfl⟩; exact ⟨hSε x, hSc x⟩) (isPreconnected_range hL) _
      ⟨x, rfl⟩ _ ⟨0, rfl⟩]
  ring

/-- the orbit of a point of the strip over a ray -/
lemma orbit_index {m : ℕ} {θ : ℝ} (hδε : δ ≤ ε / 2)
    (h0 :
      ∀ s ∈ St δ,
        ∀ θ u,
          0 < u →
            Φ s = Rb c θ u →
              (θ ∈ Icc t (t + (t' - t) / 2 ^ n) → k (2 * s) = 2 * k s) ∧
                (θ ∈ Icc (t' - (t' - t) / 2 ^ n) t' → k (2 * s) = 2 * k s + 1))
    {a : ℕ → ℕ}
    (ha :
      ∀ i < m,
        (a i = 0 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc t (t + (t' - t) / 2 ^ n)) ∨
          (a i = 1 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc (t' - (t' - t) / 2 ^ n) t'))
    {s : ℂ} {u : ℝ} (hu : 0 < u) (hs : s ∈ St (δ / 2 ^ m)) (e : Φ s = Rb c θ u)
    (e0 : k s = 0) :
    ∀ i ≤ m,
      Φ (2 ^ i * s) = Rb c (2 ^ (n * i) * θ) (2 ^ (n * i) * u) ∧ k (2 ^ i * s) = dig a i :=
  fun i => by
  induction i with
  | zero => intro _; exact ⟨by simp [e], by rw [pow_zero, one_mul, e0]; simp [dig]⟩
  | succ i ih =>
    intro hi
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hr : (2 ^ i * s).re = 2 ^ i * s.re := by
      rw [show (2 : ℂ) ^ i = ((2 ^ i : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    have hsm : 2 ^ i * s ∈ St δ := by
      have h2 := hs.2; have h3 := hs.1
      rw [lt_div_iff₀ (by positivity)] at h2
      have h4 : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
      exact ⟨by rw [hr]; positivity, by rw [hr]; nlinarith⟩
    have hv : 0 < 2 ^ (n * i) * u := by positivity
    have e2 : (2 : ℂ) ^ (i + 1) * s = 2 * (2 ^ i * s) := by ring
    refine ⟨?_, ?_⟩
    · rw [e2, ← Q.Z.dyn _ (Pb.St_mono hδε hsm), i1, Q.A.X.step_iter n _ _ hv]
      congr 1 <;> ring
    · have hray : ∀ j : ℤ, Φ (2 ^ i * s) = Rb c (2 ^ (n * i) * θ + j) (2 ^ (n * i) * u) :=
        fun j => by rw [i1, Q.A.X.add _ _ hv]
      rw [e2]
      rcases ha i (by omega) with ⟨h2, j, hj⟩ | ⟨h2, j, hj⟩
      · rw [(h0 _ hsm _ _ hv (hray j)).1 hj, i2, dig, h2]; push_cast; ring
      · rw [(h0 _ hsm _ _ hv (hray j)).2 hj, i2, dig, h2]; push_cast; ring

/-- **The formula for the angle.** -/
theorem angle (hy₀ : y₀ ∈ M) (hψ : ∀ s ∈ St ε, ψ (Φ s) = X y₀ s) {z : ℂ} (hz : z ∈ K)
    (hψz : ContinuousAt ψ z) {θ : ℝ} (hl : Ld (Rb c) θ z) {m : ℕ} (hm : 0 < m) (hper : ∃ k : ℤ,
    2 ^ (n * m) * θ = θ + k)
    {a : ℕ → ℕ} (ha : ∀ i < m, (a i = 0 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc t (t + (t' - t)
        / 2 ^ n)) ∨ (a i = 1 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc (t' - (t' - t) / 2 ^ n) t')) :
    Ld (Rb y₀) (dig a m / (2 ^ m - 1)) (ψ z) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num Q.A
  have hn := Q.A.C.hn
  obtain ⟨k, δ, -, hδ, hδε, -, k1, k2, -, -, h0⟩ := Q.orient
  have hθS : ∀ u : ℝ, 0 < u → Rb c θ u ∈ closure (Sec (Rb c) y t t') := fun u hu => by
    have h2 : ∃ j : ℤ, θ + j ∈ Icc t t' := by
      rcases ha 0 hm with ⟨-, k, hk⟩ | ⟨-, k, hk⟩ <;> rw [mul_zero, pow_zero, one_mul] at hk
      · exact ⟨k, hk.1, by linarith [hk.2]⟩
      · exact ⟨k, by linarith [hk.1], hk.2⟩
    obtain ⟨k, hk⟩ := h2
    rw [← Q.A.X.add _ k hu]; exact ray_S Q hk hu
  obtain ⟨ζ, τ₀, hζ, hζ2⟩ := lift0 Q k1 k2 hl hz hθS (δ := δ / 2 ^ m) (by positivity)
  obtain ⟨p, hp⟩ := hper
  set T : ℝ := (n * m : ℕ) * Real.log 2 with hT
  have hT0 : 0 < T := mul_pos (by exact_mod_cast Nat.mul_pos hn hm) (Real.log_pos one_lt_two)
  have hTe : ∀ τ : ℝ, Real.exp (τ + T) = 2 ^ (n * m) * Real.exp τ := fun τ => by
    rw [Real.exp_add, hT, mul_comm ((n * m : ℕ) : ℝ), Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast, mul_comm]
  -- one period multiplies the lift by `2^m`, up to `2πi` times the number with the digits `a`
  have hstep : ∀ τ, τ + T ≤ τ₀ → 2 ^ m * ζ τ = ζ (τ + T) + (dig a m : ℤ) * (2 * π * I) :=
      fun τ hτ => by
    obtain ⟨b1, b2, b3, b4⟩ := hζ2 τ (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := hζ2 (τ + T) hτ
    obtain ⟨e1, e2⟩ := orbit_index Q hδε h0 ha (Real.exp_pos τ) b1 b3 b4 m le_rfl
    have e3 : Φ (2 ^ m * ζ τ) = Φ (ζ (τ + T)) := by rw [e1, d3, hp, Q.A.X.add _ _ (by positivity),
        hTe]
    have hSm : 2 ^ m * ζ τ ∈ St ε := by
      have hr : (2 ^ m * ζ τ).re = 2 ^ m * (ζ τ).re := by rw [show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ)
          by push_cast; rfl, re_ofReal_mul]
      have h2 := b1.2; have h3 := b1.1
      rw [lt_div_iff₀ (by positivity)] at h2
      exact ⟨by rw [hr]; positivity, by rw [hr]; linarith [Q.Z.pos]⟩
    obtain ⟨j, hj⟩ := Q.ovr d2 hSm e3.symm
    have d5 : Φ (ζ (τ + T)) ∈ closure (Sec (Rb c) y t t') := by rw [d3]; exact hθS _ (Real.exp_pos
        _)
    rw [hj, k1 _ d2 d5, d4, zero_add] at e2
    rw [hj, e2]; push_cast; ring
  -- the image arc
  have hΨ := Btt.boett hy₀
  have g1 : ContinuousOn (fun τ => X y₀ (ζ τ)) (Iic τ₀) := (X_cont hy₀).comp hζ fun τ hτ => (hζ2 τ
      hτ).1.1
  have g2 : ∀ τ ≤ τ₀, 0 < Gr y₀ (X y₀ (ζ τ)) :=
    fun τ hτ => by rw [Str.X_gr hy₀ (hζ2 τ hτ).1.1]; exact (hζ2 τ hτ).1.1
  have g3 : ∀ τ, τ + T ≤ τ₀ → (f y₀)^[m] (X y₀ (ζ τ)) = X y₀ (ζ (τ + T)) := fun τ hτ => by
    rw [X_iter hy₀ m (hζ2 τ (by linarith)).1.1, hstep τ hτ, X_int]
  obtain ⟨θ₁, w, α, hθ₁, -, hα, hw, hwα, hwT⟩ := TnF.arc_ray hΨ hm hT0 g1 g2 g3
  have hlim : Tendsto (fun τ => X y₀ (ζ τ)) atBot (𝓝 (ψ z)) := by
    have h2 : Tendsto (fun τ => ψ (Rb c θ (Real.exp τ))) atBot (𝓝 (ψ z)) := hψz.tendsto.comp
        (hl.comp Real.tendsto_exp_atBot_nhdsGT)
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot τ₀] with τ hτ
    rw [← (hζ2 τ hτ).2.2.1, hψ _ (hζ2 τ hτ).2.1]
  have hland : Ld (Rb y₀) θ₁ (ψ z) := TnF.arc_land hΨ hm hθ₁ hα hwα (TnF.arc_re hm hT0 hw hwT) hlim
  -- the angle
  have hE : ∀ τ ∈ Iic τ₀, exp (ζ τ) = exp (exp (w τ) + 2 * π * I * θ₁) := fun τ hτ => by
    have h2 := (hwα τ hτ).2
    have hre : 0 < (exp (w τ) + 2 * π * I * θ₁ : ℂ).re := by
      have h3 := abs_lt.1 ((hwα τ hτ).1.trans_lt hα)
      rw [add_re, exp_re, show (2 * π * I * θ₁ : ℂ).re = 0 by simp, add_zero]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h3)
    exact (hΨ.inj (Str.one_lt_exp hre) (Str.one_lt_exp (hζ2 τ hτ).1.1) h2).symm
  obtain ⟨j, hj⟩ := ArcOrder.log_unique isPreconnected_Iic ⟨τ₀, self_mem_Iic⟩ hζ (by fun_prop) hE
  have hj1 := hj (τ₀ - T) (by rw [mem_Iic]; linarith)
  have hj2 := hj (τ₀ - T + T) (by rw [mem_Iic]; linarith)
  have hs := hstep (τ₀ - T) (by linarith)
  have hw2 : exp (w (τ₀ - T + T)) = 2 ^ m * exp (w (τ₀ - T)) := by
    rw [hwT _ (by linarith), exp_add, ← ofReal_exp, Real.exp_natCast_mul, Real.exp_log two_pos];
        push_cast; ring
  rw [hj1, hj2, hw2] at hs
  push_cast at hs
  have hQ : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two hm.ne'
  have hfin : (dig a m / (2 ^ m - 1) : ℝ) = θ₁ + (j : ℝ) := by
    have h2 : ((2 : ℂ) ^ m - 1) * (θ₁ + j) = dig a m := by
      apply mul_right_cancel₀ two_pi_I_ne_zero
      linear_combination hs
    have h3 : ((2 : ℝ) ^ m - 1) * (θ₁ + j) = dig a m := by exact_mod_cast h2
    rw [div_eq_iff (sub_pos.2 hQ).ne']; linear_combination -h3
  rw [hfin]
  exact (MilS.itf.dyn hy₀).ld_add _ hland

end Ctx
end MLC.TnI
