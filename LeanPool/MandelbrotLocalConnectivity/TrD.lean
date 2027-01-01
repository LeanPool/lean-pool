/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrC
public import LeanPool.MandelbrotLocalConnectivity.FbrJ
public import LeanPool.MandelbrotLocalConnectivity.YzItf
public import LeanPool.MandelbrotLocalConnectivity.TnID

/-! # From `d` to `τ(d)`, IV: tuning of a preperiodic ray

Paper proof: `notes-review/Trans-proof.md`, Lemma 5.
* **`angle_pre`**: the formula for the angle (`TnI.Ctx.angle`) for a preperiodic ray: if the ray
  `S n A B a` of `f_c` lands at `z` in the little set, then the ray `S 1 0 1 a` of `f_{y₁}` lands
  at `ψ z`;
* **`tune_pre`**: if the dynamic ray `S 1 0 1 a` of `f_v` lands at `v`, strictly preperiodic to a
  repelling point, and `v` is the class of `c`, then the parameter ray `S n A B a` lands at `c`.
  -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Tr
open MLC.FinOrb MLC.LitRen MLC.RayL MLC.TnI MLC.MilS MLC.Fib
open MLC.StarRot hiding St
open MLC.Str (X St)
open MLC.Prim (fill)
open MLC.Btt (Yb Rb Phi)
open MLC.Tun (Po Co HRes)

variable {n A B M m : ℕ} {t t' ε : ℝ} {c y y' y₀ z : ℂ} {K N : Set ℂ} {Φ b ψ : ℂ → ℂ} {a : ℕ → ℕ}

lemma dg_dig (ha : ∀ i, a i = 0 ∨ a i = 1) (i : ℕ) :
    2 ^ i * S 1 0 1 a = dig a i + S 1 0 1 (sh a i) :=
  by
  have h := S_iter' (A := 0) (B := 1) one_pos a i
  rwa [one_mul, dig_eq a ha] at h

/-- **The formula for the angle, preperiodic case.** -/
theorem angle_pre (Q : Pb.Ctx c n y t t' y' K Φ b ε N) (E : Ends n A B t t') (ha : Pre a M m)
    (hy₀ : y₀ ∈ MLC.M) (hψ : ∀ s ∈ St ε, ψ (Φ s) = X y₀ s) (hz : z ∈ K) (hψz : ContinuousAt ψ z)
    (hl : Ld (Rb c) (S n A B a) z) : Ld (Rb y₀) (S 1 0 1 a) (ψ z) := by
  have hn := Q.A.C.hn
  have hm := ha.dg.pos
  set θ := S n A B a with hθ
  obtain ⟨k, δ, -, hδ, hδε, -, k1, k2, -, -, h0⟩ := Q.orient
  have hsub : ∀ {x : ℝ}, x ∈ Icc t (t + (t' - t) / 2 ^ n) ∨ x ∈ Icc (t' - (t' - t) / 2 ^ n)
      t' → x ∈ Icc t t' := fun {x} h => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num Q.A
    rcases h with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  have hdig : ∀ i, (a i = 0 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc t (t + (t' - t) / 2 ^ n))
      ∨ (a i = 1 ∧ ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Icc (t' - (t' - t) / 2 ^ n) t') := fun i => by
    obtain ⟨k, hk⟩ := S_iter (A := A) (B := B) hn a i
    obtain ⟨g1, g2⟩ := (ha.sh i).ioo E
    have e : sh a i 0 = a i := by simp [sh]
    rw [e] at g1 g2
    rcases ha.bit i with h | h
    · exact Or.inl ⟨h, k, by rw [hk]; exact Ioo_subset_Icc_self (g1 h)⟩
    · exact Or.inr ⟨h, k, by rw [hk]; exact Ioo_subset_Icc_self (g2 (by omega))⟩
  have hS : ∀ i, ∀ u : ℝ, 0 < u → Rb c (2 ^ (n * i) * θ) u ∈ closure (Sec (Rb c) y t t') :=
      fun i u hu => by
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 ^ (n * i) * θ + j ∈ Icc t t' := by
      rcases hdig i with ⟨-, k, hk⟩ | ⟨-, k, hk⟩
      · exact ⟨k, hsub (Or.inl hk)⟩
      · exact ⟨k, hsub (Or.inr hk)⟩
    rw [← Q.A.X.add _ j hu]; exact TnI.Ctx.ray_S Q hj hu
  obtain ⟨ζ, τ₀, hζ, hζ2⟩ := TnI.Ctx.lift0 Q k1 k2 hl hz (by simpa using hS 0) (δ :=
      δ / 2 ^ (M + m)) (by positivity)
  obtain ⟨p, hp⟩ : ∃ p : ℤ, 2 ^ (n * (M + m)) * θ = 2 ^ (n * M) * θ + p := by
    obtain ⟨p, hp⟩ := S_iter (A := A) (B := B) hn a (M + m)
    obtain ⟨q, hq⟩ := S_iter (A := A) (B := B) hn a M
    rw [← sh_sh, ha.dg.sh_M] at hp
    exact ⟨q - p, by push_cast; linarith⟩
  set T : ℝ := (n * m : ℕ) * Real.log 2 with hT
  have hT0 : 0 < T := mul_pos (by exact_mod_cast Nat.mul_pos hn hm) (Real.log_pos one_lt_two)
  have hTe : ∀ τ : ℝ, Real.exp (τ + T) = 2 ^ (n * m) * Real.exp τ := fun τ => by
    rw [Real.exp_add, hT, mul_comm ((n * m : ℕ) : ℝ), Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast, mul_comm]
  have hre : ∀ (i : ℕ) (s : ℂ), (2 ^ i * s).re = 2 ^ i * s.re := fun i s => by rw [show (2 : ℂ)
      ^ i = ((2 ^ i : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  have hSt : ∀ i ≤ M + m, ∀ τ ≤ τ₀, 2 ^ i * ζ τ ∈ St ε := fun i hi τ hτ => by
    have b1 := (hζ2 τ hτ).1
    have h2 := b1.2; have h3 := b1.1
    rw [lt_div_iff₀ (by positivity)] at h2
    have h4 : (2 : ℝ) ^ i ≤ 2 ^ (M + m) := pow_le_pow_right₀ one_le_two hi
    exact ⟨by rw [hre]; positivity, by rw [hre]; nlinarith [Q.Z.pos]⟩
  -- one period multiplies the lift by `2^m`, up to an integer given by the digits
  set D : ℤ := (dig a (M + m) : ℤ) - dig a M with hD
  have hstep : ∀ τ, τ + T ≤ τ₀ → 2 ^ m * (2 ^ M * ζ τ) = 2 ^ M * ζ (τ + T) + D * (2 * π * I) :=
      fun τ hτ => by
    have hτ' : τ ≤ τ₀ := by linarith
    obtain ⟨b1, b2, b3, b4⟩ := hζ2 τ hτ'
    obtain ⟨d1, d2, d3, d4⟩ := hζ2 (τ + T) hτ
    obtain ⟨e1, e2⟩ := TnI.Ctx.orbit_index Q hδε h0 (fun i _ => hdig i) (Real.exp_pos τ)
        b1 b3 b4 (M + m) le_rfl
    obtain ⟨c1, c2⟩ := TnI.Ctx.orbit_index Q hδε h0 (fun i _ => hdig i) (Real.exp_pos (τ + T))
        d1 d3 d4 M (by omega)
    have e3 : Φ (2 ^ (M + m) * ζ τ) = Φ (2 ^ M * ζ (τ + T)) := by
      rw [e1, c1, hp, Q.A.X.add _ _ (by positivity), hTe]; congr 1; ring
    obtain ⟨j, hj⟩ := Q.ovr (hSt M (by omega) _ hτ) (hSt (M + m) le_rfl _ hτ') e3.symm
    have d5 : Φ (2 ^ M * ζ (τ + T)) ∈ closure (Sec (Rb c) y t t') := by rw [c1]; exact hS M _ (by
        positivity)
    rw [hj, k1 _ (hSt M (by omega) _ hτ) d5, c2] at e2
    have e4 : j = D := by rw [hD]; linarith
    rw [show (2 : ℂ) ^ m * (2 ^ M * ζ τ) = 2 ^ (M + m) * ζ τ by rw [pow_add]; ring, hj, e4]; ring
  -- the image arc
  have hΨ := Btt.boett hy₀
  have hpos : ∀ τ ≤ τ₀, 0 < (2 ^ M * ζ τ).re := fun τ hτ => (hSt M (by omega) τ hτ).1
  have hζM : ContinuousOn (fun τ => 2 ^ M * ζ τ) (Iic τ₀) := continuousOn_const.mul hζ
  have g1 : ContinuousOn (fun τ => X y₀ (2 ^ M * ζ τ)) (Iic τ₀) := (X_cont hy₀).comp hζM fun τ hτ
      => hpos τ hτ
  have g2 : ∀ τ ≤ τ₀, 0 < Gr y₀ (X y₀ (2 ^ M * ζ τ)) :=
    fun τ hτ => by rw [Str.X_gr hy₀ (hpos τ hτ)]; exact hpos τ hτ
  have g3 : ∀ τ, τ + T ≤ τ₀ → (f y₀)^[m] (X y₀ (2 ^ M * ζ τ)) = X y₀ (2 ^ M * ζ (τ + T)) :=
      fun τ hτ => by
    rw [X_iter hy₀ m (hpos τ (by linarith)), hstep τ hτ, X_int]
  obtain ⟨θ₁, w, α, hθ₁, -, hα, hw, hwα, hwT⟩ := TnF.arc_ray hΨ hm hT0 g1 g2 g3
  have hEr : ∀ τ ∈ Iic τ₀, exp (2 ^ M * ζ τ) = exp (exp (w τ) + 2 * π * I * θ₁) := fun τ hτ => by
    have h2 := (hwα τ hτ).2
    have hre : 0 < (exp (w τ) + 2 * π * I * θ₁ : ℂ).re := by
      have h3 := abs_lt.1 ((hwα τ hτ).1.trans_lt hα)
      rw [add_re, exp_re, show (2 * π * I * θ₁ : ℂ).re = 0 by simp, add_zero]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h3)
    exact (hΨ.inj (Str.one_lt_exp hre) (Str.one_lt_exp (hpos τ hτ)) h2).symm
  obtain ⟨j, hj⟩ := ArcOrder.log_unique isPreconnected_Iic ⟨τ₀, self_mem_Iic⟩ hζM (by fun_prop) hEr
  -- the angle
  have hang : ((2 : ℝ) ^ m - 1) * (θ₁ + j) = D := by
    have hj1 := hj (τ₀ - T) (by rw [mem_Iic]; linarith)
    have hj2 := hj (τ₀ - T + T) (by rw [mem_Iic]; linarith)
    have hs := hstep (τ₀ - T) (by linarith)
    have hw2 : exp (w (τ₀ - T + T)) = 2 ^ m * exp (w (τ₀ - T)) := by
      rw [hwT _ (by linarith), exp_add, ← ofReal_exp, Real.exp_natCast_mul, Real.exp_log two_pos];
          push_cast; ring
    rw [hj1, hj2, hw2] at hs
    push_cast at hs
    have h2 : ((2 : ℂ) ^ m - 1) * (θ₁ + j) = D := by
      apply mul_right_cancel₀ two_pi_I_ne_zero
      linear_combination hs
    exact_mod_cast h2
  have hQ : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two hm.ne'
  have hs1 := dg_dig ha.bit M
  have hs2 := dg_dig ha.bit (M + m)
  rw [← sh_sh, ha.dg.sh_M, pow_add] at hs2
  have hfin : 2 ^ M * S 1 0 1 a = θ₁ + j := by
    refine mul_left_cancel₀ (sub_pos.2 hQ).ne' (hang ▸ ?_)
    rw [hD]; push_cast; linear_combination hs2 - hs1
  -- the arc is near the ray
  obtain ⟨x, hx⟩ := itf.rays.land y₀ hy₀ (S 1 0 1 a) M m hm ⟨D, by
    rw [hD]; push_cast; rw [pow_add]; linear_combination hs2 - hs1⟩
  have hx : Ld (Rb y₀) (S 1 0 1 a) x := hx
  have hlim : Tendsto (fun τ => X y₀ (ζ τ)) atBot (𝓝 (ψ z)) := by
    have h2 : Tendsto (fun τ => ψ (Rb c θ (Real.exp τ))) atBot (𝓝 (ψ z)) := hψz.tendsto.comp
        (hl.comp Real.tendsto_exp_atBot_nhdsGT)
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot τ₀] with τ hτ
    rw [← (hζ2 τ hτ).2.2.1, hψ _ (hζ2 τ hτ).2.1]
  have hre2 := TnF.arc_re hm hT0 hw hwT
  have hlim' : Tendsto (fun τ => X y₀ (ζ τ)) atBot (𝓝 x) := Metric.tendsto_nhds.2 fun ε' hε' => by
    have hx' : Ld (Crossing.rayG fun w => Yb w y₀) (S 1 0 1 a) x := hx.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu using itf.eq y₀ hy₀ _ u hu)
    obtain ⟨R, -, hR⟩ := ld_sector hΨ hx' hα hε'
    filter_upwards [eventually_le_atBot τ₀, hre2.eventually_le_atBot R] with τ h2 h3
    have h4 := hR (w τ - ((M * Real.log 2 : ℝ) : ℂ)) (by rw [sub_im, ofReal_im, sub_zero]; exact
        (hwα τ h2).1)
      (by rw [sub_re, ofReal_re]; have : 0 ≤ M * Real.log 2 := by positivity
          linarith)
    have e1 : exp (w τ - ((M * Real.log 2 : ℝ) : ℂ)) + 2 * π * I * (S 1 0 1 a : ℝ) = ζ τ := by
      have e2 : exp (((M * Real.log 2 : ℝ) : ℂ)) = 2 ^ M := by rw [←
          ofReal_exp, Real.exp_natCast_mul, Real.exp_log two_pos]; push_cast; rfl
      have e3 := hj τ h2
      push_cast at e3
      have e4 : (2 : ℂ) ^ M * (S 1 0 1 a : ℝ) = θ₁ + j := by exact_mod_cast hfin
      have h20 : (2 : ℂ) ^ M ≠ 0 := pow_ne_zero _ two_ne_zero
      apply mul_left_cancel₀ h20
      rw [exp_sub, e2, e3, mul_add, mul_div_cancel₀ _ h20]
      linear_combination (2 * π * I) * e4
    rw [psi, e1] at h4
    rw [dist_eq_norm]; exact h4
  rw [tendsto_nhds_unique hlim hlim']; exact hx

section
variable {U' U Nb : Set ℂ} {α e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ} {y₁ : MLC.M} {bb : ℂ → ℂ}

lemma land_S (hc : c ∈ MLC.M) (hn : 0 < n) {v : ℂ} (hl : Ld (Rb c) (S n A B a) v) (i : ℕ) :
    Ld (Rb c) (S n A B (sh a i)) ((f c)^[n * i] v) :=
  by
  obtain ⟨k, hk⟩ := S_iter (A := A) (B := B) hn a i
  rw [← hk]; exact (itf.dyn hc).ld_add _ ((itf.dyn hc).ld_iter hl _)

/-- **Tuning of a preperiodic ray.** -/
theorem tune_pre {r : ℂ} (P : Po n t t' r) (E : Ends n A B t t') (ha : Pre a M m)
    (hC : c ∈ Co n t t' r) (hr : c ≠ r) {v : MLC.M} (hv : HRes c n v) (hl : Ld (Rb v) (S 1 0 1 a) v)
    (hrep : deriv (f v)^[m] ((f v)^[M] v) ≠ 1) : Fib.PLands Phi (S n A B a) c := by
  have hc : c ∈ MLC.M := hC.1
  have hn := E.hn
  have hm := ha.dg.pos
  obtain ⟨y, y', K, Φ, bb, ε, Nb, α, U', U, e, ψ₀, N₀, H, Q⟩ := Pb.exists_act P hC hr hv
  have A₀ := Q.X.A
  obtain ⟨p, hp⟩ : ∃ p : ℤ, 2 ^ (n * M + n * m) * S n A B a = 2 ^ (n * M) * S n A B a + p := by
    obtain ⟨p, hp⟩ := S_iter (A := A) (B := B) hn a (M + m)
    obtain ⟨q, hq⟩ := S_iter (A := A) (B := B) hn a M
    rw [← sh_sh, ha.dg.sh_M, mul_add] at hp
    exact ⟨q - p, by push_cast; linarith⟩
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  obtain ⟨z, hz⟩ := itf.rays.land c hc _ (n * M) (n * m) hnm ⟨p, hp⟩
  have hz : Ld (Rb c) (S n A B a) z := hz
  -- the landing point is in the little set
  have hzK : z ∈ K := K_of Q (A₀.land_K hz) fun k => mem_closure_of_tendsto (land_S hc hn hz k) (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨g1, g2⟩ := (ha.sh k).ioo E
    by_cases h : sh a k 0 = 0
    · exact A₀.mem_sec' (g1 h) hu
    · exact Pb.up A₀ (g2 h) hu)
  have h1 := angle_pre Q.X E ha v.property (ψ := fun z => ψ₀ ((f c)^[n - 1] z)) Q.coord hzK
      (psi_cont Q
      hzK) hz
  have h2 : ψ₀ ((f c)^[n - 1] z) = v := tendsto_nhds_unique h1 hl
  obtain rfl : z = c := psi_inj Q hzK Q.val (h2.trans (psi_val Q hv).symm)
  -- the periodic point of the orbit repels
  have hzM := psi_conj Q hzK M
  have hper : ∃ k : ℤ, 2 ^ (n * m) * (2 ^ (n * M) * S n A B a) = 2 ^ (n * M) * S n A B a + k :=
      ⟨p, by rw [← hp, pow_add]; ring⟩
  obtain ⟨x, hx, hfx, hdx⟩ := DynR.lands itf.boe (DynR.def_conn itf.boe (Gr_eq_zero hc)
      (2 ^ (n * M) * S n A B a)) hnm hper
  obtain rfl : x = (f z)^[n * M] z := tendsto_nhds_unique (Yoc.lands_dyr hc |>.1 hx)
      ((itf.dyn hc).ld_iter hz (n * M))
  have hrp := hdx.resolve_right fun h => hrep (by
    have h3 := psi_mult Q hzM.1 hfx h hm
    rwa [← hzM.2, h2] at h3)
  refine Fbr.param_land itf.boe itf.ext itf.dh hnm ⟨p, hp⟩ (DynR.def_conn itf.boe (Gr_eq_zero hc)
      _) ((Yoc.lands_dyr hc).2 hz) hrp fun i _ h => ?_
  -- a periodic critical point does not land a ray
  have h3 : (f z)^[i + 1] z = z := by rw [Function.iterate_succ_apply', h]; simp [f]
  have h4 : ∀ q, (f z)^[(i + 1) * q] z = z := fun q => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed h3 q
  refine Tn.orb_ne hnm hfx hrp (i + (i + 1) * (n * M) - n * M) ?_
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith), Function.iterate_add_apply,
      h4, h]

end
end MLC.Tr
