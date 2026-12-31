/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReQ
public import LeanPool.MandelbrotLocalConnectivity.PbFA
public import LeanPool.MandelbrotLocalConnectivity.PcD

/-! # The end of Part B, XVIII: `End`

* `sq_lift`: a homotopy lifts by `f_c'`;
* `lift_step`: the lift of a map of `exists_psi` by the polynomials is a map of the same kind, for
  one point less and for half of the potential;
* `end_holds`: **`End`**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)
open NoWanderingDomains

variable {c c' : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

lemma pt_succ (c : ℂ) (κ : ℕ) : pt c (κ + 1) = f c (pt c κ) := Function.iterate_succ_apply' _ _ _
lemma pt_one (c : ℂ) : pt c 1 = c := by simp [pt, f]

lemma n_ge (hQ : Q.Ok n l b δ₀) (j : ℕ) : j ≤ n (l * j) :=
  (Nat.le_mul_of_pos_left j hQ.l_pos).trans (hQ.mono.le_apply)

/-- the points of the critical orbit are different -/
lemma pt_inj (S : Side c n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
    {κ κ' : ℕ} (h1 : 1 ≤ κ) (h2 : 1 ≤ κ') (h : κ ≠ κ') : pt c κ ≠ pt c κ' := fun e =>
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have hJ := n_ge hQ (κ + κ' + 1)
  have a1 := S.orb (κ + κ' + 1) κ h1
  have a2 := S.orb (κ + κ' + 1) κ' h2
  rw [Nat.mod_eq_of_lt (by omega)] at a1 a2
  rw [← e] at a2
  have :=
    S.sib (κ + κ' + 1) κ (by omega) κ' (by omega) h _
      ((lam_le hr hΛ (a1.trans_lt (ir.trans hr))).trans hr)
  nlinarith

/-! ## 1. Lifts of homotopies -/

theorem sq_lift {P : Set ℂ} {γ γ' : ℝ → ℂ} (hP : P ⊆ { c' }ᶜ)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ' : ContinuousOn γ' (Icc 0 1)) (h0 : γ 0 = γ' 0)
    (h : Lnd P (f c' ∘ γ) (f c' ∘ γ')) (h1 : f c' (γ 1) ≠ c') : Lnd (f c' ⁻¹' P) γ γ' :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  have kn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ ({ c' }ᶜ : Set ℂ) :=
    fun s hs t ht => by
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, (k3 s hs).2]; exact h1
    · exact hP (k4 s hs t ⟨ht.1, h2⟩)
  have fe : ∀ z, f c' z = z ^ 2 + c' := fun z => rfl
  have z0 : γ 0 ≠ 0 := fun e => by
    have := kn 0 i0 0 i0
    rw [(k2 0 i0).1, Function.comp_apply, e, fe] at this
    exact this (by simp)
  have hK : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  obtain ⟨G, g1, -, g3, g4⟩ :=
    (cv_exp c').lift_on isOpen_compl_singleton hK (g := fun z => k (z.re, z.im))
      (k1.comp (by fun_prop) fun z hz => ⟨hz.1, hz.2⟩) (fun z hz => kn _ hz.1 _ hz.2) (y₀ :=
      0) (a := 2 * log (γ 0)) ⟨i0, i0⟩ (mem_univ _)
      (by
        simp only [zero_re, zero_im]
        rw [(k2 0 i0).1, Function.comp_apply, fe, two_mul, exp_add, exp_log z0]; ring)
  set L : ℂ → ℂ := fun z => exp (G z / 2) with hL
  have L1 : ContinuousOn L (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    continuous_exp.comp_continuousOn (g1.div_const 2)
  have L2 : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, L z ^ 2 + c' = k (z.re, z.im) :=
    fun z hz => by
      rw [← g3 z hz, hL]
      simp only
      rw [← exp_natCast_mul, add_comm]
      congr 2
      push_cast; ring
  have L3 : ∀ z, L z ≠ 0 := fun z => exp_ne_zero _
  have L4 : L 0 = γ 0 := by rw [hL]; simp only; rw [g4, mul_div_cancel_left₀ _ two_ne_zero,
      exp_log z0]
  set q : ℝ × ℝ → ℂ := fun x => L (x.1 + x.2 * I) with hq
  have qm :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, (s : ℂ) + t * I ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
    fun s hs t ht => by rw [mem_reProdIm]; simpa using ⟨hs, ht⟩
  have q1 : ContinuousOn q (Icc 0 1 ×ˢ Icc 0 1) :=
    L1.comp (by fun_prop) fun x hx => qm _ hx.1 _ hx.2
  have q2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, q (s, t) ^ 2 + c' = k (s, t) :=
    fun s hs t ht => by rw [hq]; simp only; rw [L2 _ (qm s hs t ht)]; simp
  have q3 : ∀ x, q x ≠ 0 := fun x => L3 _
  have q4 : q (0, 0) = γ 0 := by
    rw [hq]; simp only; rw [← L4]
    simp
      -- two square roots
  have two :
    ∀ {u v : ℝ → ℂ},
      ContinuousOn u (Icc 0 1) →
        ContinuousOn v (Icc 0 1) →
          (∀ t ∈ Icc (0 : ℝ) 1, u t ^ 2 = v t ^ 2) →
            (∀ t, u t ≠ 0) → u 0 = v 0 → ∀ t ∈ Icc (0 : ℝ) 1, u t = v t :=
    fun {u v} hu hv hs hn he t ht =>
    ((isPreconnected_Icc.eq_of_sq_eq hv hu (fun t ht => (hs t ht).symm) (fun {t} _ => hn t)
          i0 he.symm)
        ht).symm
  have a1 : ∀ t ∈ Icc (0 : ℝ) 1, q (0, t) = γ t := two (q1.comp (by fun_prop) fun t ht => ⟨i0,
      ht⟩) hγ (fun t ht => by
    have := q2 0 i0 t ht; rw [(k2 t ht).1, Function.comp_apply, fe] at this; exact
        add_right_cancel this)
      (fun _ => q3 _) q4
  have a2 : ∀ s ∈ Icc (0 : ℝ) 1, q (s, 0) = γ 0 :=
    two (v := fun _ => γ 0) (q1.comp (by fun_prop) fun t ht => ⟨ht, i0⟩) continuousOn_const
      (fun s hs => by
        have := q2 s hs 0 i0
        rw [(k3 s hs).1, Function.comp_apply, fe] at this; exact add_right_cancel this)
      (fun _ => q3 _) q4
  have a3 : ∀ s ∈ Icc (0 : ℝ) 1, q (s, 1) = γ 1 :=
    two (v := fun _ => γ 1) (q1.comp (by fun_prop) fun t ht => ⟨ht, i1⟩) continuousOn_const
      (fun s hs => by
        have hq := q2 s hs 1 i1
        rw [(k3 s hs).2, Function.comp_apply, fe] at hq
        exact add_right_cancel hq)
      (fun _ => q3 _) (a1 1 i1)
  have a4 : ∀ t ∈ Icc (0 : ℝ) 1, q (1, t) = γ' t :=
    two (q1.comp (by fun_prop) fun t ht => ⟨i1, ht⟩) hγ'
      (fun t ht => by
        have hq := q2 1 i1 t ht
        rw [(k2 t ht).2, Function.comp_apply, fe] at hq
        exact add_right_cancel hq)
      (fun _ => q3 _) ((a2 1 i1).trans h0)
  exact
    ⟨q, q1, fun t ht => ⟨a1 t ht, a4 t ht⟩, fun s hs => ⟨a2 s hs, a3 s hs⟩, fun s hs t ht =>
      by rw [mem_preimage, fe, q2 s hs t (Ico_subset_Icc_self ht)]; exact k4 s hs t ht⟩

/-! ## 2. Lifts of the maps -/

/-- a map for the first `m` points, for the potentials `≥ u₀` -/
structure Lm (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (K : ℝ) (j m : ℕ)
    (u₀ : ℝ) (D : ℂ ≃ₜ ℂ) : Prop where
  geo : IsQCGeometric D K
  far : ∀ θ u, u₀ ≤ u → D (Rb c θ u) = Rb c' θ u
  pts : ∀ κ ∈ Icc 1 m, D (pt c κ) = pt c' κ
  cls : ∀ κ ∈ Icc 1 m, Lnd (Pts c' m)ᶜ (D ∘ S.E j κ) (S'.E j κ)

lemma gr_zero (hc : c ∈ M) : Gr c 0 = 0 := StarRot.Gr_fill hc

theorem lift_step (hc : c ∈ M) (hc' : c' ∈ M) (S : Side c n l Q r Λ R C δ₀)
    (S' : Side c' n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
    {K u₀ : ℝ} (hu0 : 0 < u₀) (hu : u₀ ≤ δ₀) {j m : ℕ} (hm : m + 1 ≤ n (l * j + 1))
    {D : ℂ ≃ₜ ℂ} (P : Lm S S' K j (m + 1) u₀ D) :
    ∃ D' : ℂ ≃ₜ ℂ, D' 0 = 0 ∧ Lm S S' K j m (u₀ / 2) D' :=
  by
  have Dc : D c = c' := by have := P.pts 1 ⟨le_rfl, by omega⟩; rwa [pt_one, pt_one] at this
  obtain ⟨D₁, d1, d2, d3⟩ := Pb.qc_lift c P.geo
  rw [Dc] at d3
  have fe : ∀ c z : ℂ, f c z = z ^ 2 + c := fun _ _ => rfl
  have u2 : 0 < u₀ / 2 := by
    linarith
      -- the sign
  have sq :
    ∀ x ∈ (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)), D₁ (Rb c x.1 x.2) ^ 2 = Rb c' x.1 x.2 ^ 2 :=
    fun x hx => by
    have x2 : u₀ / 2 ≤ x.2 := hx.2
    have h1 := d3 (Rb c x.1 x.2)
    rw [Btt.Rb_step hc _ (u2.trans_le x2), P.far _ _ (by linarith), ←
      Btt.Rb_step hc' _ (u2.trans_le x2), fe, fe] at h1
    exact (add_right_cancel h1).symm
  have cn :
    ∀ {c : ℂ},
      c ∈ M → ContinuousOn (fun x : ℝ × ℝ => Rb c x.1 x.2) (univ ×ˢ Ici (u₀ / 2)) :=
    fun {c} hc =>
    Btt.Rb_cont.comp (f := fun x : ℝ × ℝ => (c, x.1, x.2)) (by fun_prop) fun x hx =>
      ⟨hc, mem_univ _, u2.trans_le hx.2⟩
  have nz : ∀ x ∈ (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)), Rb c' x.1 x.2 ≠ 0 := fun x hx e =>
    by
    have h1 := Btt.Rb_gr hc' x.1 (u2.trans_le hx.2)
    rw [e, gr_zero hc'] at h1
    exact absurd h1.symm (u2.trans_le hx.2).ne'
  have pc : IsPreconnected (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ici
  have b0 : ((0 : ℝ), u₀ / 2) ∈ (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, mem_Ici.2 le_rfl⟩
  obtain ⟨ε, e1, e2⟩ :
    ∃ ε : ℂ,
      ε ^ 2 = 1 ∧
        ∀ x ∈ (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)), ε * D₁ (Rb c x.1 x.2) = Rb c' x.1 x.2 :=
    by
    have key :
      ∀ ε : ℂ,
        ε ^ 2 = 1 →
          ε * D₁ (Rb c 0 (u₀ / 2)) = Rb c' 0 (u₀ / 2) →
            ∀ x ∈ (univ ×ˢ Ici (u₀ / 2) : Set (ℝ × ℝ)),
              ε * D₁ (Rb c x.1 x.2) = Rb c' x.1 x.2 :=
      fun ε h1 h2 =>
      pc.eq_of_sq_eq (f := fun x : ℝ × ℝ => ε * D₁ (Rb c x.1 x.2)) (g := fun x : ℝ × ℝ =>
        Rb c' x.1 x.2) (continuousOn_const.mul (D₁.continuous.comp_continuousOn (cn hc)))
        (cn hc')
        (fun x hx => by simp only [Pi.pow_apply, mul_pow, h1, one_mul]; exact sq x hx)
        (fun {x} hx => nz x hx) b0 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq _ b0) with h | h
    · exact ⟨1, by ring, key 1 (by ring) (by rw [one_mul]; exact h)⟩
    · exact ⟨-1, by ring, key (-1) (by ring) (by rw [h]; ring)⟩
  have e0 : ε ≠ 0 := fun h => by rw [h] at e1; norm_num at e1
  set D' : ℂ ≃ₜ ℂ := D₁.trans (Homeomorph.mulLeft₀ ε e0) with hD'
  have Dv : ∀ z, D' z = ε * D₁ z := fun _ => rfl
  have cj : ∀ z, D (f c z) = f c' (D' z) := fun z => by
    rw [d3, fe, fe, Dv, mul_pow, e1, one_mul]
  have fr : ∀ θ u, u₀ / 2 ≤ u → D' (Rb c θ u) = Rb c' θ u := fun θ u h =>
    e2 (θ, u) ⟨mem_univ _, h⟩
  have cl : ∀ κ ∈ Icc 1 m, Lnd (Pts c' m)ᶜ (D' ∘ S.E j κ) (S'.E j κ) := fun κ hκ =>
    by
    have k1 : κ ∈ Icc 1 (n (l * j + 1)) := ⟨hκ.1, by have := hκ.2; omega⟩
    have k2 : κ + 1 ∈ Icc 1 (m + 1) := ⟨by omega, by have := hκ.2; omega⟩
    obtain ⟨p1, p2, p3, -⟩ := S.E_pth j κ k1
    obtain ⟨p1', p2', p3', -⟩ := S'.E_pth j κ k1
    have s1 := S.E_step j κ hκ.1 (by have := hκ.2; omega)
    have s1' := S'.E_step j κ hκ.1 (by have := hκ.2; omega)
    have h1 : Lnd (Pts c' (m + 1))ᶜ (f c' ∘ (D' ∘ S.E j κ)) (f c' ∘ S'.E j κ) :=
      Lnd.congr (P.cls _ k2)
        (fun t ht => by simp only [Function.comp_apply]; rw [s1 t ht, cj]) fun t ht =>
        s1' t ht
    refine
      Lnd.mono
        (sq_lift (P := (Pts c' (m + 1))ᶜ)
          (compl_subset_compl.2 (singleton_subset_iff.2 ⟨1, ⟨le_rfl, by omega⟩, pt_one c'⟩))
          (D'.continuous.comp_continuousOn p1) p1' ?_ h1 ?_)
        fun z hz ⟨κ', q1, q2⟩ =>
        hz ⟨κ' + 1, ⟨by omega, by have := q1.2; omega⟩, by rw [pt_succ, q2]⟩
    · rw [Function.comp_apply, p2, p2']; exact fr _ _ (by have := hQ.st j κ k1; linarith)
    · rw [Function.comp_apply, p3, ← cj, ← pt_succ, P.pts _ k2]
      have :=
        pt_inj S' hQ hr hΛ (κ := κ + 1) (κ' := 1) (by omega) le_rfl (by have := hκ.1; omega)
      rwa [pt_one] at this
  refine ⟨D', by rw [Dv, d2, mul_zero], ⟨?_, fr, fun κ hκ => ?_, cl⟩⟩
  · have := isQCGeometric_affine_comp (d := 0) d1 e0
    convert this using 1
    funext z; simp [affineMap, Dv]
  · have k1 : κ ∈ Icc 1 (n (l * j + 1)) := ⟨hκ.1, by have := hκ.2; omega⟩
    have := (Lnd.ends (cl κ hκ)).2
    rw [Function.comp_apply, (S.E_pth j κ k1).2.2.1, (S'.E_pth j κ k1).2.2.1] at this
    exact this.symm

/-! ## 3. The limit -/

/-- the points of positive potential are on rays -/
lemma on_ray (hc : c ∈ M) {z : ℂ} (hz : Gr c z ≠ 0) : ∃ θ, z = Rb c θ (Gr c z) :=
  LitRen.ray_surj MilS.itf.boe MilS.itf.eq hc fun h => hz (StarRot.Gr_fill h)

theorem exists_conj (hc : c ∈ M) (hc' : c' ∈ M) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
    (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (hF : Cmp S S') :
    ∃ (K : ℝ) (E : ℂ ≃ₜ ℂ), IsQCGeometric E K ∧ ∀ θ u, 0 < u → E (Rb c θ u) = Rb c' θ u := by
  obtain ⟨K₀, h0⟩ := exists_psi hc hc' hQ hr hΛ S S' hF
  obtain ⟨K, hK⟩ := unif K₀
  have δ0 := hQ.δ_pos
  -- the maps are quasiconformal with one constant
  have h1 : ∀ j, ∃ D, Lm S S' K j (n (l * j + 1)) δ₀ D := fun j => by
    obtain ⟨Φ, a1, a2, a3, a4⟩ := h0 j
    refine ⟨Φ, hK Φ a1 ?_, a2, a3, a4⟩
    obtain ⟨F, hF⟩ := hF 0
    have o : IsOpen {z | δ₀ < Gr c z} := isOpen_lt continuous_const (Delay.Gr_continuous c)
    have m0 : Rb c 0 (δ₀ + 1) ∈ {z | δ₀ < Gr c z} :=
      by rw [mem_ofPred_eq, Btt.Rb_gr hc _ (by linarith)]; linarith
    obtain ⟨ρ, r1, r2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o.mem_nhds m0)
    refine ⟨Rb c 0 (δ₀ + 1), ρ, r1, wind_congr r1 (Rd.wind_of_geo hF.1 _ r1) fun z hz => ?_⟩
    have h2 : δ₀ < Gr c z := r2 hz
    obtain ⟨θ, h3⟩ := on_ray hc (by linarith : Gr c z ≠ 0)
    rw [h3, hF.2.1 _ _ h2.le, a2 _ _ h2.le]
  -- the lifts
  have h2 : ∀ j k, k < n (l * j + 1) → ∃ D : ℂ ≃ₜ ℂ, (0 < k → D 0 = 0) ∧ Lm S S' K j (n (l * j +
      1) - k) (δ₀ / 2 ^ k) D := fun j k => by
    induction k with
    | zero => intro _; obtain ⟨D, hD⟩ := h1 j; exact ⟨D, fun h => absurd h (lt_irrefl 0),
        by simpa using hD⟩
    | succ k ih =>
      intro hk
      obtain ⟨D, -, hD⟩ := ih (by omega)
      have e : n (l * j + 1) - k = (n (l * j + 1) - (k + 1)) + 1 := by omega
      rw [e] at hD
      obtain ⟨D', d1, d2⟩ := lift_step hc hc' S S' hQ hr hΛ (by positivity) (div_le_self δ0.le
          (one_le_pow₀ one_le_two)) (by omega) hD
      exact ⟨D', fun _ => d1, by rw [pow_succ, ← div_div]; exact d2⟩
  have h3 : ∀ j, j + 1 < n (l * j + 1) := fun j => by
    have a1 : ∀ m, m + 1 ≤ n m := fun m => by
      induction m with
      | zero => rw [hQ.zero]
      | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt (hQ.mono (Nat.lt_succ_self m)))
    have := a1 (l * j + 1)
    have := Nat.le_mul_of_pos_left j hQ.l_pos
    omega
  choose D d1 d2 using fun j => h2 j (j + 1) (h3 j)
  have hp : ∀ {c : ℂ}, c ∈ M → (0 : ℂ) ≠ Rb c 0 δ₀ := fun {c} hc e => by
    have := Btt.Rb_gr hc 0 δ0
    rw [← e, gr_zero hc] at this; linarith
  have le : ∀ j : ℕ, δ₀ / 2 ^ (j + 1) ≤ δ₀ := fun j => div_le_self δ0.le (one_le_pow₀ one_le_two)
  obtain ⟨φ, G, hφ, hG, hl⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ :=
      fun j => D j) (fun j => (d2 j).geo) (hp hc) (hp hc') (fun j => d1 j (Nat.succ_pos j))
      fun j => (d2 j).far _ _ (le j)
  refine ⟨K, hG.2.1.isHomeomorph.homeomorph G, hG, fun θ u hu => ?_⟩
  change G (Rb c θ u) = _
  refine tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.2 hl).tendsto_at (mem_univ (Rb c θ
      u))) (tendsto_const_nhds.congr' ?_)
  have t1 : Tendsto (fun j : ℕ => δ₀ / 2 ^ (φ j + 1)) atTop (𝓝 0) := by
    have t2 : Tendsto (fun j : ℕ => δ₀ * (1 / 2 : ℝ) ^ (φ j + 1)) atTop (𝓝 (δ₀ * 0)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)).const_mul δ₀
    rw [mul_zero] at t2
    refine t2.congr fun j => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  filter_upwards [t1.eventually (gt_mem_nhds hu)] with j hj using ((d2 (φ j)).far θ u hj.le).symm

/-- **`End`** -/
theorem end_holds : End := fun c c' n l b Q r Λ R C δ₀ hc hc' hinf hr hΛ hQ S S' hF =>
  by
  have cM : (c : ℂ) ∈ M := c.property
  have cM' : (c' : ℂ) ∈ M := c'.property
  obtain ⟨K, E, e1, e2⟩ := exists_conj cM cM' hQ hr hΛ S S' hF
  have int := Pc.no_interior_ren Ck.out.ren hc hinf
  have ds : Dense (Prim.fill (c : ℂ))ᶜ := interior_eq_empty_iff_dense_compl.1 int
  have pos : ∀ {c z : ℂ}, z ∉ Prim.fill c → 0 < Gr c z := fun {c z} h => LitRen.Gr_pos h
  have ry : ∀ {c : ℂ}, c ∈ M → ∀ {z : ℂ}, z ∉ Prim.fill c → ∃ θ u, 0 < u ∧ z = Rb c θ u :=
    fun {c} hc {z} h => by
    obtain ⟨θ, h1⟩ := on_ray hc (pos h).ne'
    exact ⟨θ, _, pos h, h1⟩
  have ry' : ∀ {c : ℂ}, c ∈ M → ∀ θ u, 0 < u → Rb c θ u ∉ Prim.fill c :=
    fun {c} hc θ u hu h => by
    have h1 := Btt.Rb_gr hc θ hu
    rw [StarRot.Gr_fill h] at h1; linarith
  have fc : ∀ c : ℂ, Continuous (f c) := fun c => by unfold f; fun_prop
  have cj : ∀ z, E (f c z) = f c' (E z) := fun z =>
    by
    refine
      congrFun
        (Continuous.ext_on ds (E.continuous.comp (fc c)) ((fc c').comp E.continuous)
          fun w hw => ?_)
        z
    obtain ⟨θ, u, hu, rfl⟩ := ry cM hw
    simp only [Function.comp_apply]
    rw [Btt.Rb_step cM _ hu, e2 _ _ (by linarith), e2 _ _ hu, Btt.Rb_step cM' _ hu]
  have him : E '' FJ c = FJ c' := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra h
      obtain ⟨θ, u, hu, h1⟩ := ry cM' h
      rw [← e2 _ _ hu] at h1
      exact ry' cM θ u hu (by rw [← E.injective h1]; exact hz)
    · intro hw
      refine ⟨E.symm w, ?_, E.apply_symm_apply w⟩
      by_contra h
      obtain ⟨θ, u, hu, h1⟩ := ry cM h
      have h2 : w = Rb c' θ u := by rw [← e2 _ _ hu, ← h1, E.apply_symm_apply]
      exact ry' cM' θ u hu (by rw [← h2]; exact hw)
  obtain ⟨r₀, k, _, hr₀, hk, k0, k1, k2⟩ :=
    TnE.disc (O := univ) cM cM' e1 isOpen_univ (subset_univ _) (fun z _ => cj z) him
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have h1r : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr₀
  rcases
    (hk.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) r₀).isPreconnected with
    ⟨w, hw⟩ | ho
  · exact Subtype.ext (by rw [← k0, ← k1, hw 0 h0r, hw 1 h1r])
  · have h2 : k '' ball 0 r₀ ⊆ interior M :=
      interior_maximal (by rintro _ ⟨t, ht, rfl⟩; exact (k2 t ht).1)
        (ho _ subset_rfl isOpen_ball)
    exact absurd (h2 ⟨0, h0r, k0⟩) hc.2

end MLC.Re
