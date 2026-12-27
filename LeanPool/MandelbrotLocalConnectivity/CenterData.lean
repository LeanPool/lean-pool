/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterBuild
public import LeanPool.MandelbrotLocalConnectivity.CenterAreaSum
public import LeanPool.MandelbrotLocalConnectivity.CenterRatio
public import LeanPool.MandelbrotLocalConnectivity.CuspHoro

/-!
# `Center.Data` and `Center.Basins` from the configuration at the center: [Jas26b, Section 6.1-6.3]

`exists_data`: a configuration at a center (`Config`) gives the based disks, inverse lifts, ends
and cusp heights that the files
`MLC/Center*.lean` work with. ACCEPTED inputs: uniformization (two forms) and Gauss-Bonnet. The
constant depends on `C` only. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb.Config
variable {C : ℝ} {K : Config C} {M : Models K} (F : Frame M)

lemma hol_Q (i : ℤ) (m : ℕ) : Hol ((f K.c)^[m] ∘ M.q i) :=
  (M.cov_q i).hol.post fun _ => ((differentiable_f K.c).iterate m) _

lemma Frame.J_zero (i : ℤ) (z : ℍ) : F.J i 0 z = z :=
  by
  refine
    congrFun
      (lift_unique (I := F.J i 0) (J := fun z => z) (Q := M.q i) (z₀ := M.a i)
        (M.cov_q i).hol ((M.cov_q i).dh_ne _) (F.hJ i 0) hol_coe (fun z => ?_)
        (fun z => rfl) ?_)
      z
  · have := F.Jq i 0 z; simpa using this
  · have := F.Ja i 0; simpa using this

lemma Frame.J_comp (i : ℤ) (a b : ℕ) (z : ℍ) :
    F.J (i - a) b (F.J i a z) = F.J i (a + b) z :=
  by
  have e : i - ((a + b : ℕ) : ℤ) = i - a - b := by push_cast; ring
  refine
    congrFun
      (lift_unique (I := F.J (i - a) b ∘ F.J i a) (J := F.J i (a + b)) (Q :=
        (f K.c)^[a + b] ∘ M.q (i - a - b)) (z₀ := M.a i) (hol_Q _ _) ((M.cov_q i).dh_ne _)
        ((F.hJ _ _).up_comp (F.hJ _ _)) (F.hJ _ _) (fun z => ?_) (fun z => ?_) ?_)
      z
  · rw [Function.comp_apply, Function.comp_apply, Function.iterate_add_apply, F.Jq, F.Jq]
  · have := F.Jq i (a + b) z; rwa [e] at this
  · rw [Function.comp_apply, F.Ja, F.Ja, F.Ja, e]

lemma Frame.I_ycay (i : ℤ) (m : ℕ) (z : ℍ) :
    F.I i m (ycay (M.a i) z) = ycay (M.a (i - m)) (F.J i m z) := by rw [I, dF_ycay, F.Ja]

lemma Frame.I_comp (i : ℤ) (a b : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    F.I (i - a) b (F.I i a z) = F.I i (a + b) z :=
  by
  obtain ⟨z, rfl⟩ := ycay_surj (M.a i) hz
  rw [F.I_ycay, F.I_ycay, F.I_ycay, F.J_comp]; congr 2; push_cast; ring

lemma Frame.deriv_I (i : ℤ) : deriv (F.I i K.nm) 0 = K.μ⁻¹ :=
  by
  have hq : M.q (i - K.nm) = M.q i := M.q_congr ⟨-1, by ring⟩
  have ha : F.J i K.nm (M.a i) = M.a i := by rw [F.Ja]; exact M.a_congr ⟨-1, by ring⟩
  rw [I, deriv_dF (F.hJ i K.nm), ha, div_self (ofReal_ne_zero.2 (M.a i).im_pos.ne'),
    mul_one]
  have h1 := (F.hJ i K.nm).hd (M.a i)
  have h2 := (M.cov_q i).hol.hd (M.a i)
  have h0 := (M.cov_q i).dh_ne (M.a i)
  have h3 := K.mult i
  rw [← M.q_a i] at h3
  have e1 : (up (F.J i K.nm) ∘ UpperHalfPlane.ofComplex) (M.a i : ℂ) = (M.a i : ℂ) := by
    simp [ha]
  have e2 : (M.q i ∘ UpperHalfPlane.ofComplex) (M.a i : ℂ) = M.q i (M.a i) := by simp
  have h4 :
    HasDerivAt
      ((M.q i ∘ UpperHalfPlane.ofComplex) ∘ (up (F.J i K.nm) ∘ UpperHalfPlane.ofComplex))
      (dh (M.q i) (M.a i) * dh (up (F.J i K.nm)) (M.a i)) (M.a i : ℂ) :=
    by
    refine HasDerivAt.comp _ ?_ h1
    rw [e1]; exact h2
  have h5 :
    HasDerivAt
      ((f K.c)^[K.nm] ∘
        ((M.q i ∘ UpperHalfPlane.ofComplex) ∘ (up (F.J i K.nm) ∘ UpperHalfPlane.ofComplex)))
      (K.μ * (dh (M.q i) (M.a i) * dh (up (F.J i K.nm)) (M.a i))) (M.a i : ℂ) :=
    by
    refine HasDerivAt.comp _ ?_ h4
    rw [Function.comp_apply, e1, e2]; exact h3
  have h6 :
    ((f K.c)^[K.nm] ∘
        ((M.q i ∘ UpperHalfPlane.ofComplex) ∘
          (up (F.J i K.nm) ∘ UpperHalfPlane.ofComplex))) =
      M.q i ∘ UpperHalfPlane.ofComplex :=
    by
    funext z
    have := F.Jq i K.nm (UpperHalfPlane.ofComplex z)
    rw [hq] at this
    simpa using this
  rw [h6] at h5
  have h7 := h5.unique h2
  refine eq_inv_of_mul_eq_one_right ?_
  refine mul_right_cancel₀ h0 ?_
  rw [one_mul]; linear_combination h7

/-- the point of the lifted arm of internal modulus `exp (-2 π s)` in the based disk -/
noncomputable def Frame.pt (i : ℤ) (s : ℝ) : ℂ := F.η i * ycay (ii (M.y i)) (M.L i (ii s))

/-- the return in the coordinate at the end -/
theorem Frame.return (i : ℤ) :
    ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball 0 1) ∧
        (∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (h t).im) ∧
          (∀ z : ℂ,
              0 < z.im →
                F.I i (K.k * K.nm) (Center.cay (F.η i) (M.y i) z) =
                  Center.cay (F.η i) (M.y i) (z / 2 + h (exp (π * Complex.I * z)))) ∧
            (∀ s : ℝ,
                0 < s →
                  M.τ i (exp (-(π * s : ℝ))) =
                    M.τ i (exp (-(2 * π * s : ℝ))) / 2 +
                      h
                        (exp
                          (π * Complex.I *
                            (Complex.I * s + M.τ i (exp (-(2 * π * s : ℝ))))))) ∧
              ∀ s : ℝ, 0 < s → F.I i (K.k * K.nm) (F.pt i s) = F.pt i (s / 2) :=
  by
  obtain ⟨Jh, h, h1, h2, h3, h4, h5⟩ := F.model i (K.k * K.nm)
  have hc : ((2 ^ K.cnt i (K.k * K.nm) : ℕ) : ℂ) = 2 := by rw [K.cnt_n]; norm_num
  have hη : F.η (i - ((K.k * K.nm : ℕ) : ℤ)) = F.η i := per F.η_per ⟨-1, by ring⟩
  have hy : M.y (i - ((K.k * K.nm : ℕ) : ℤ)) = M.y i := per M.y_per ⟨-1, by ring⟩
  have hL : M.L (i - ((K.k * K.nm : ℕ) : ℤ)) = M.L i := per M.L_per ⟨-1, by ring⟩
  rw [hη, hy] at h5
  rw [hL] at h4
  have hee : ∀ z : ℂ, ee (z / 2) = exp (π * Complex.I * z) := fun z => by
    rw [ee]; congr 1
    ring
  have hee' : ∀ s : ℝ, 0 < s → ee (ii s) = exp (-(2 * π * s : ℝ)) := fun s hs => by
    rw [ee_ii hs, ofReal_exp]; push_cast; rfl
  have hdv : ∀ s : ℝ, 0 < s → dv (2 ^ K.cnt i (K.k * K.nm)) (ii s) = ii (s / 2) :=
      fun s hs => UpperHalfPlane.ext (by
    rw [coe_dv (by positivity), hc, coe_ii hs, coe_ii (by positivity)]; push_cast;
        ring)
  refine ⟨h, h1, h2, fun z hz => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h6 := h5 ⟨z, hz⟩
    rw [← cay_eq (M.y_pos i), ← cay_eq (M.y_pos i), h3, hc] at h6
    rw [← hee]; exact h6
  · have h6 := congrArg UpperHalfPlane.coe (h4 (ii s))
    rw [h3, hc, hdv s hs, M.form, M.form, hee' s hs, hee' _ (by positivity : 0 < s / 2),
      coe_ii hs, coe_ii (by positivity), hee, show 2 * π * (s / 2) = π * s by ring] at h6
    push_cast at h6 ⊢
    linear_combination -h6
  · rw [pt, h5, h4, hdv s hs, pt]

lemma Frame.E_pt (i : ℤ) (s : ℝ) :
    Pick.E (F.pt i s) = Real.exp (dist (M.L i (ii s)) (ii (M.y i))) := by
  rw [pt, ← E_ycay, Pick.E, Pick.E, norm_mul, F.norm_η, one_mul]

lemma Frame.iter_pt (i : ℤ) (j : ℕ) {s : ℝ} (hs : 0 < s) :
    (F.I i (K.k * K.nm))^[j] (F.pt i s) = F.pt i (s / 2 ^ j) :=
  by
  obtain ⟨-, -, -, -, -, h⟩ := F.return i
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, h _ (by positivity), pow_succ, div_div]

lemma ndvd_shift {r : ℤ} (h0 : 0 < r) (h1 : r < K.k) (i : ℤ) :
    ¬((K.k * K.nm : ℕ) : ℤ) ∣ i + r * (K.ν' * K.nm) - i :=
  by
  intro h
  have hnm : (K.nm : ℤ) ≠ 0 := by have := K.nm_pos; omega
  have h2 : (K.k : ℤ) ∣ r * K.ν' :=
    by
    refine Int.dvd_of_mul_dvd_mul_right hnm ?_
    convert h using 1 <;> push_cast <;> ring
  have h3 : (K.k : ℤ) ∣ r :=
    by
    have h4 := dvd_sub (h2.mul_right K.ν) (K.inv.mul_right r)
    convert h4 using 1; ring
  have := Int.le_of_dvd h0 h3; omega

/-- **The based disks**, for given models and frame. -/
theorem data_of (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ (K : Config C) (M : Models K) (F : Frame M), ∃ (D : Center.Data C')
        (X : Center.Basins D),
      D.k = K.k ∧ D.nm = K.nm ∧ D.ν = K.ν ∧ D.ν' = K.ν' ∧ D.ζ = K.ζ ∧
      X.w = K.w ∧ X.B = K.B ∧ X.p = M.P ∧ D.I = F.I ∧ D.η = F.η ∧ D.y = M.y ∧ D.τ = M.τ ∧ D.x =
          fun i => F.pt i s₀ := by
  obtain ⟨H, hH, hdis⟩ := high_disjoint hU'
  obtain ⟨A, hA, harea⟩ := area_sum hGB
  refine ⟨max C (max (H ^ 2) A), le_max_left _ _, fun K M F => ?_⟩
  set C' := max C (max (H ^ 2) A)
  have hCC' : C ≤ C' := le_max_left _ _
  have hHC' : H ^ 2 ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hAC' : A ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have hk0 : (0 : ℝ) < K.k := by have := K.two_le; exact_mod_cast (by omega : 0 < K.k)
  have hsh : ∀ i r : ℤ, (K.nm : ℤ) ∣ i + r * (K.ν' * K.nm) - i := fun i r => ⟨r * K.ν', by ring⟩
  -- the cyclic order
  have hord := fun i => K.order i (M.P i) (fun r => F.η (i + r * (K.ν' * K.nm)))
      (by have := M.diskCov i; rwa [Y, S_eq] at this)
    (fun r => F.norm_η _) (fun r => F.armLift (hsh i r))
  choose t ht1 ht2 ht3 using hord
  choose h₁ hh1 hh2 hh3 hh4 hh5 using F.return
  have hs0 := s₀_pos
  -- the area
  have hsum : ∀ J : ℕ, ∑ i ∈ Finset.range (K.k * K.nm), ∑ j ∈ Finset.range J,
      dist (M.L (i : ℤ) (ii (s₀ / 2 ^ j))) (M.L (i : ℤ) (ii (s₀ / 2 ^ (j + 1)))) ^ 2 ≤ C' * (K.k *
          K.nm : ℕ) := fun J => by
    have h1 : ∀ i : ℕ, ∃ g : ℍ → ℍ, Hol (up g) ∧ (∀ z, M.q 0 (g z) = M.p i z) ∧ ∀ z w, dist (g z)
        (g w) = dist z w := fun i => by
      obtain ⟨b, hb⟩ := (M.cov_q 0).surj (M.p i (ii 1)) ((M.cusp i).toCov.maps _)
      obtain ⟨g, -, g1, -, g2, -, -, -, -, g3, -⟩ := (M.cusp i).toCov.exists_iso (M.cov_q 0) hb
      exact ⟨g, g1, g2, g3⟩
    choose g g1 g2 g3 using h1
    have h2 := harea K.S (K.k * K.nm) K.card_S K.two_le_n (M.q 0) (M.cov_q 0) (fun i => K.B i)
        (fun i => g i ∘ M.L i)
      (fun i => (g1 i).up_comp (M.hol i)) (fun i z => by rw [Function.comp_apply, g2, M.lift])
          (fun i => K.B_inj i)
      (fun i hi i' hi' hne => K.B_disj i i' fun h => hne (by
        have h3 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
        omega)) J
    simp only [Function.comp_apply, g3] at h2
    exact h2.trans (by gcongr)
  let D : Center.Data C' :=
    { k := K.k, nm := K.nm, ν := K.ν, ν' := K.ν', ζ := K.ζ, I := F.I, η := F.η, y := M.y
      e := fun i m => ((2 ^ K.cnt i m : ℕ) : ℝ)
      t := t
      x := fun i => F.pt i s₀
      ℓ := fun i j => dist (M.L i (ii (s₀ / 2 ^ j))) (M.L i (ii (s₀ / 2 ^ (j + 1))))
      two_le := K.two_le, nm_pos := K.nm_pos, prim := K.prim, inv := K.inv
      I_per := fun i => by funext m; simp only [Frame.I]; rw [F.J_per, M.a_congr (i := i) ⟨1,
          by ring⟩]
      η_per := F.η_per, y_per := M.y_per
      diff := fun i m u hu => (hd_dF (F.hJ i m) _ (mem_ball_zero_iff.1 hu)).differentiableWithinAt
      maps := fun i m z _ => dF_lt _ _ _
      zero := fun i m => dF_zero _ _
      I_zero := fun i z hz => by
        obtain ⟨z, rfl⟩ := ycay_surj (M.a i) hz
        rw [F.I_ycay, F.J_zero]; simp
      comp := fun i a b z hz => F.I_comp i a b hz
      der := fun i => by rw [F.deriv_I]; exact K.der.trans (by gcongr)
      der_k := fun i => by rw [F.deriv_I]; exact le_trans (by gcongr) K.der_k
      norm_η := F.norm_η, y_pos := M.y_pos
      radial := fun i m _ => by
        obtain ⟨Jh, h, h1, h2, h3, h4, h5⟩ := F.model i m
        exact radial_of_form (by positivity) (M.y_pos i) (M.y_pos _) (F.norm_η _) h1 h3 h5
      one_le_e := fun i m => by exact_mod_cast Nat.one_le_two_pow
      e_mul := fun i m hm => by
        rw [← Nat.cast_mul, ← pow_add, K.cnt_add i hm]; norm_num
      e_n := fun i => by rw [K.cnt_n]; norm_num
      t_eq := fun i r => ht3 i r
      t_mono := ht1
      t_per := ht2
      horo := fun i r hr0 hrk => by
        set j := i + r * (K.ν' * K.nm) with hj
        have hne : K.w i ≠ K.w j := (K.w_ne i j (ndvd_shift hr0 hrk i)).symm
        have h1 := horo_ineq (F.norm_η i) (F.norm_η j) (M.y_pos i) (M.y_pos j) hH fun u hu ⟨h2,
            h3⟩ => by
          have key : ∀ l, ∃ z : ℍ, F.η l * ycay (ii (M.y l)) z = u := fun l => by
            have h0 : F.η l ≠ 0 := by rw [← norm_ne_zero_iff, F.norm_η]; exact one_ne_zero
            obtain ⟨z, hz⟩ := ycay_surj (ii (M.y l)) (u := u / F.η l) (by rwa [norm_div, F.norm_η,
                div_one])
            exact ⟨z, by rw [hz]; field_simp⟩
          obtain ⟨z, hz⟩ := key i
          obtain ⟨z', hz'⟩ := key j
          rw [← hz, height_iff (F.norm_η i) (M.y_pos i)] at h2
          rw [← hz', height_iff (F.norm_η j) (M.y_pos j)] at h3
          refine hdis (K.S : Set ℂ) K.S.finite_toSet ⟨_, K.mem_S i, _, K.mem_S j, hne⟩
              _ (K.mem_S i) _ (K.mem_S j) hne _ _ (M.cusp i) (M.cusp j) z z' h2 h3 ?_
          rw [← F.P_end (i := i) (j := i) (by simp), hz, ← hz', F.P_end (hsh i r)]
        have h2 : 0 < M.y i * M.y j := mul_pos (M.y_pos i) (M.y_pos j)
        have h3 : H ^ 2 * ‖F.η i - F.η j‖ ^ 2 ≤ C' * ‖F.η i - F.η j‖ ^ 2 := by gcongr
        linarith
      norm_x := fun i => by simp only [Frame.pt]; rw [norm_mul,
        F.norm_η, one_mul]; exact norm_ycay_lt _ _
      step := fun i j => by
        rw [F.iter_pt i j hs0, F.iter_pt i (j + 1) hs0, F.E_pt, F.E_pt, ← Real.exp_add,
            Real.exp_le_exp]
        linarith [dist_triangle (M.L i (ii (s₀ / 2 ^ j))) (M.L i (ii (s₀ / 2 ^ (j + 1))))
            (ii (M.y i))]
      ℓ_nonneg := fun i j => dist_nonneg
      area := hsum
      h₁ := h₁, h₁_diff := hh1, h₁_im := hh2, I_cay := hh3
      τ := M.τ, τ_diff := M.diff, τ_im := M.im, τ_step := hh4
      x_eq := fun i => by
        have e1 : ee (ii s₀) = 1 / 2 := by
          rw [ee_ii hs0, show 2 * π * s₀ = Real.log 2 by unfold s₀; field_simp, Real.exp_neg,
              Real.exp_log (by norm_num)]; push_cast; norm_num
        have e2 : (M.L i (ii s₀) : ℂ) = Complex.I * (Real.log 2 / (2 * π) : ℝ) + M.τ i (1 / 2) := by
          rw [M.form, e1, coe_ii hs0]; rfl
        have h0 : (M.L i (ii s₀) : ℂ) + Complex.I * M.y i ≠ 0 := fun h => by
          have h1 := congrArg Complex.im h
          simp at h1
          have := (M.L i (ii s₀)).im_pos; have := M.y_pos i; linarith
        simp only [Frame.pt]
        rw [← e2, ycay_ii (M.y_pos i)]; field_simp }
  let X : Center.Basins D :=
    { w := K.w, p := M.P, B := K.B
      w_ne := K.w_ne
      p_diff := fun i => (M.diskCov i).diff
      p_ne := fun i j z hz h => K.w_nmem j (h ▸ (M.diskCov i).maps z hz)
      p_h := fun i => by
        have h1 : (K.nm : ℤ) ∣ i + K.ν' * K.nm - i := ⟨K.ν', by ring⟩
        change M.P (i + K.ν' * K.nm) = M.P i
        funext u; rw [Models.P, Models.P, M.q_congr h1, M.a_congr h1]
      B_diff := K.B_diff, B_inj := K.B_inj, B_zero := K.B_zero, B_ne := K.B_ne
      p_x := fun i => by
        have e1 : ee (ii s₀) = 1 / 2 := by
          rw [ee_ii hs0, show 2 * π * s₀ = Real.log 2 by unfold s₀; field_simp, Real.exp_neg,
              Real.exp_log (by norm_num)]; push_cast; norm_num
        change M.P i (F.η i * ycay (ii (M.y i)) (M.L i (ii s₀))) = _
        rw [F.P_end (by simp), M.lift, e1] }
  exact ⟨D, X, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma Frame.lift_P (i : ℤ) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (f K.c)^[m] (M.P (i - m) (F.I i m z)) = M.P i z :=
  by
  obtain ⟨z, rfl⟩ := ycay_surj (M.a i) hz
  rw [F.I_ycay, M.P_ycay, M.P_ycay, F.Jq]

/-- **The based disks exist.** -/
theorem exists_data (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' : ℝ,
      C ≤ C' ∧
        ∀ K : Config C,
          ∃ (D : Center.Data C') (X : Center.Basins D),
            D.k = K.k ∧
              D.nm = K.nm ∧
                D.ν = K.ν ∧
                  D.ν' = K.ν' ∧
                    D.ζ = K.ζ ∧
                      X.w = K.w ∧
                        X.B = K.B ∧
                          (∀ i, DiskCov K.Y (X.p i) (K.v i)) ∧
                            ∀ i m,
                              ∀ z : ℂ,
                                ‖z‖ < 1 → (f K.c)^[m] (X.p (i - m) (D.I i m z)) = X.p i z :=
  by
  obtain ⟨C', hC', h⟩ := data_of hU' hGB hC
  refine ⟨C', hC', fun K => ?_⟩
  obtain ⟨M⟩ := K.exists_models hU
  obtain ⟨F⟩ := exists_frame M
  obtain ⟨D, X, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h K M F
  refine
    ⟨D, X, h1, h2, h3, h4, h5, h6, h7, fun i => by rw [h8]; exact M.diskCov i,
      fun i m z hz => ?_⟩
  rw [h8, h9]; exact F.lift_P i m hz

end MLC.FinOrb.Config
