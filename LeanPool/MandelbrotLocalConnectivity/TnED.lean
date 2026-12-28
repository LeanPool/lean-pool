/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEC

/-! # Continuity of the straightening, VI: limits of conjugacies

Paper proof: `notes-review/TunCont-proof.md`, Lemmas 3 and 5.4.
* `lim`: conjugacies with one dilatation bound for pairs that converge have a limit, which
  conjugates the limit pair to the limit polynomial;
* `noHit`: if the critical orbits of the pairs meet a fixed point near a repelling one, then the
  limit parameter is not in the interior of `M`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit MLC.FinOrb NoWanderingDomains

variable {q : ℕ → ℂ → ℂ} {p : ℂ → ℂ} {R ρ K K₀ : ℝ} {h : ℕ → ℂ ≃ₜ ℂ} {h₀ h' : ℂ ≃ₜ ℂ}
  {y : ℕ → ℂ} {x y' : ℂ}

/-- locally uniform convergence to a continuous map is joint convergence -/
lemma loc_iff {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : Continuous g) :
    TendstoLocallyUniformly F g atTop ↔
      ∀ z, Tendsto (fun u : ℕ × ℂ => F u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z)) :=
  by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun z => ?_
  have h1 : Tendsto (fun u : ℕ × ℂ => g u.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z)) :=
    (hg.tendsto z).comp tendsto_snd
  constructor
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h (Metric.dist_mem_uniformity (half_pos hε)),
      Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε)] with u h2 h3
    have h2 : dist (g u.2) (F u.1 u.2) < ε / 2 := h2
    linarith [dist_triangle_left (F u.1 u.2) (g z) (g u.2)]
  · intro h
    exact (h1.prodMk h).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

/-- the translation -/
lemma geo_trans {g : ℂ → ℂ} (hg : IsQCGeometric g K) (a : ℂ) :
    IsQCGeometric (fun z => g (z + a)) K :=
  by
  have := isQCGeometric_comp_affine hg one_ne_zero a
  convert this using 1
  funext z; rw [Function.comp, affineMap_apply, one_mul]

/-- a fixed point of the polynomial in the coordinate -/
lemma Cj.fix {h : ℂ ≃ₜ ℂ} {y b : ℂ} (P : Pair p R ρ) (C : Cj p ρ K h y) (hb : f y b = b)
    (hb0 : b ≠ 0) : ∃ w₀ ∈ Dk ρ, p w₀ = w₀ ^ 2 ∧ h (p w₀) = b ∧ w₀ ≠ 0 :=
  by
  have h1 : b ∈ h '' Kp p := by rw [C.img]; exact fj_fix hb
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨w₀, hw, rfl⟩ := P.kp_sub hx
  exact
    ⟨w₀, hw, h.injective (by rw [C.dyn w₀ hw, hb]), rfl, by rintro rfl; exact hb0 C.zero⟩

/-- a pair is not the squaring map -/
lemma Pair.not_sq (P : Pair p R ρ) {w₀ : ℂ} (hw : w₀ ∈ ball (0 : ℂ) R) :
    ¬∀ᶠ w in 𝓝 w₀, p w - w ^ 2 = 0 := fun h =>
  by
  have h1 :=
    ((P.diff.sub (by fun_prop : DifferentiableOn ℂ (fun w : ℂ => w ^ 2) _)).analyticOnNhd
          isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hw h
  have h2 : ∀ w ∈ ball (0 : ℂ) R, p w = w ^ 2 := fun w hw => sub_eq_zero.1 (h1 hw)
  have a1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact P.one_lt
  have a2 : (-1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_neg, norm_one]
    exact P.one_lt
  have := P.inj a1 a2 (by rw [h2 _ a1, h2 _ a2]; ring)
  norm_num at this
/-- convergence of the pairs, jointly -/
lemma Cv.joint (hv : Cv q p R) (P : Pair p R ρ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    Tendsto (fun u : ℕ × ℂ => q u.1 u.2) (atTop ×ˢ 𝓝 w) (𝓝 (p w)) :=
  by
  have h1 : Tendsto (fun u : ℕ × ℂ => p u.2) (atTop ×ˢ 𝓝 w) (𝓝 (p w)) :=
    (P.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp tendsto_snd
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hv (ε / 2) (half_pos hε)).prod_mk
      (isOpen_ball.mem_nhds hw),
    Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε)] with u h2 h3
  linarith [dist_triangle_left (q u.1 u.2) (p w) (p u.2), h2.1 u.2 h2.2]

lemma Cv.at (hv : Cv q p R) (P : Pair p R ρ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    Tendsto (fun n => q n w) atTop (𝓝 (p w)) :=
  (hv.joint P hw).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- the filled Julia set of a parameter in `M` is in the disk of radius `3` -/
lemma fj_bd {y z : ℂ} (hy : y ∈ M) (hz : z ∈ FJ y) : ‖z‖ ≤ 3 := by
  have h1 := MLC.Centers.norm_le_of_Gr' (c := y) (z := z) (by rw [FJ_eq] at hz; exact hz)
  linarith [Btt.M_bdd hy]

/-- **the image of the filled Julia set under a limit conjugacy** -/
lemma lim_img (hp : Pair p R ρ) (c0 : Cj p ρ K₀ h₀ x) (hz : h' (p 0) = 0)
    (hd : ∀ w ∈ Dk ρ, h' (w ^ 2) = f y' (h' (p w))) : h' '' Kp p = FJ y' :=
  by
  have hsub : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hp.one_lt.le
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have h1 : ∀ n, (f y')^[n] (h' (p (w 0))) = h' (p (w n)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← hd _ (hp.dkc (hw (n + 1)).1 (hw n).2), ←
          (hw n).2]
    refine ((isCompact_closedBall (0 : ℂ) ρ).image h'.continuous).isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨p (w n), mem_closedBall_zero_iff.2 (hp.bd _ (hsub (hw n).1)), (h1 n).symm⟩
  · have hKc := c0.compact
    refine
      hull' (RootActual.Kf_compact y') (hKc.image h'.continuous)
        (by rw [← h'.image_compl]; exact c0.full.image _ h'.continuous.continuousOn) ?_
    obtain ⟨b, hb, hb2⟩ := fixed_half x
    obtain ⟨w₀, hw, e1, -, e3⟩ :=
      c0.fix hp hb (by rintro rfl; rw [norm_zero] at hb2; linarith)
    have hw1 : w₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hp.dk hw)
    have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := hp.dkR hp.zero_dk
    rw [← (hKc.image h'.continuous).isClosed.closure_eq]
    refine
      front (b := h' (p w₀)) (by rw [← hd _ hw, ← e1])
        (fun e => e3 (hp.inj (hp.dkR hw) h0R (h'.injective (e.trans hz.symm))))
        (mem_image_of_mem _ (kp_fix hw1 e1)) fun z hzE => ?_
    obtain ⟨u, hu, e⟩ := hzE
    obtain ⟨w, hwc, rfl⟩ := id hu
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (p (w 0)) two_pos
    have m1 : v ∈ Dk ρ := hp.dkc (hwc 0).1 hv.symm
    have m2 : -v ∈ Dk ρ := hp.dkc (hwc 0).1 (by rw [neg_sq, hv])
    have k1 : p v ∈ Kp p := kp_back (mem_ball_zero_iff.2 (hp.dk m1)) (by rwa [hv])
    have k2 : p (-v) ∈ Kp p :=
      kp_back (mem_ball_zero_iff.2 (hp.dk m2)) (by rwa [neg_sq, hv])
    have q1 := hd v m1
    have q2 := hd (-v) m2
    rw [hv, e] at q1
    rw [neg_sq, hv, e] at q2
    simp only [f, add_left_inj] at q1 q2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q1 with h | h
    · exact ⟨_, k1, h.symm⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 q2 with h2 | h2
      · exact ⟨_, k2, h2.symm⟩
      · have h3 : h' (p v) = h' (p (-v)) := neg_injective (h.symm.trans h2)
        have h4 : v = -v := hp.inj (hp.dkR m1) (hp.dkR m2) (h'.injective h3)
        have h5 : v = 0 := self_eq_neg.1 h4
        rw [h5, hz, neg_zero] at h
        exact ⟨_, k1, by rw [h5, hz, h]⟩

/-- the normalizing factors are bounded below -/
lemma lim_lo {c : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hq : ∀ n, Pair (q n) R ρ)
    (hp : Pair p R ρ) (hc : ∀ n, Cj (q n) ρ K (h n) (y n)) (hG : Continuous G)
    (hl : TendstoLocallyUniformly F G atTop) (hFh : ∀ n z, h n z = c n * F n (z - q n 0)) :
    ∃ B > 0, ∀ᶠ n in atTop, 1 / 2 ≤ ‖c n‖ * B :=
  by
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := hp.dkR hp.zero_dk
  have hu :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
          (isCompact_closedBall (0 : ℂ) 2)).1
      (hl.tendstoLocallyUniformlyOn (s := closedBall 0 2))
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
  obtain ⟨b, hb, hb2⟩ := fixed_half (y n)
  have h1 : b ∈ h n '' Kp (q n) := by rw [(hc _).img]; exact fj_fix hb
  obtain ⟨z, hz, rfl⟩ := h1
  obtain ⟨w, hw, rfl⟩ := (hq _).kp_sub hz
  have e1 := (hq n).bd w ((hq n).dkR hw)
  have e2 := (hq n).bd 0 h0R
  have hm : q n w - q n 0 ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (by linarith [hp.lt_one])
  rw [hFh, norm_mul] at hb2
  refine hb2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have e3 := hn _ hm
  rw [dist_comm, dist_eq_norm] at e3
  have e4 := norm_sub_norm_le (F n (q n w - q n 0)) (G (q n w - q n 0))
  linarith [hB _ hm, le_abs_self B]

/-- the normalizing factors are bounded above -/
lemma lim_up {c : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hq : ∀ n, Pair (q n) R ρ)
    (hp : Pair p R ρ) (hv : Cv q p R) (hc : ∀ n, Cj (q n) ρ K (h n) (y n))
    (c0 : Cj p ρ K₀ h₀ x) (hyM : ∀ n, y n ∈ M) (hGh : IsHomeomorph G)
    (hl : TendstoLocallyUniformly F G atTop) (hF0 : ∀ n, F n 0 = 0)
    (hFh : ∀ n z, h n z = c n * F n (z - q n 0)) : ∃ m > 0, ∀ᶠ n in atTop, ‖c n‖ * m ≤ 3 :=
  by
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := hp.dkR hp.zero_dk
  have hj := (loc_iff hGh.continuous).1 hl
  obtain ⟨b, hb, hb2⟩ := fixed_half x
  obtain ⟨w₀, hw, e1, -, e3⟩ :=
    c0.fix hp hb (by rintro rfl; rw [norm_zero] at hb2; linarith)
  have hwR := hp.dkR hw
  have hne : G (p w₀ - p 0) ≠ 0 := fun e =>
    by
    have h1 : G 0 = 0 :=
      tendsto_nhds_unique (((hj 0).comp (tendsto_id.prodMk tendsto_const_nhds)))
        (by exact tendsto_const_nhds.congr fun n => (hF0 n).symm)
    exact e3 (hp.inj hwR h0R (sub_eq_zero.1 (hGh.injective (e.trans h1.symm))))
  have h2 :
    Tendsto (fun u : ℕ × ℂ => F u.1 (q u.1 u.2 - q u.1 0)) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (G (p w₀ - p 0))) :=
    (hj _).comp
      (tendsto_fst.prodMk ((hv.joint hp hwR).sub ((hv.at hp h0R).comp tendsto_fst)))
  have h3 := h2.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hne))
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h3
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff_ball.1 (hB.and (isOpen_Dk.mem_nhds hw))
  have h4 :=
    HC.hurwitz (l := atTop) (F := fun n w => q n w - w ^ 2) (g := fun w => p w - w ^ 2)
      (t₀ := w₀) (r := R - ‖w₀‖) (by linarith [mem_ball_zero_iff.1 hwR])
      (Eventually.of_forall fun n =>
        ((hq _).diff.sub (by fun_prop)).mono
          (ball_subset_ball' (by rw [dist_zero_right]; linarith)))
      (fun t ht =>
        by
        have htR : t ∈ ball (0 : ℂ) R :=
          ball_subset_ball' (by rw [dist_zero_right]; linarith) ht
        exact (hv.joint hp htR).sub (((continuous_pow 2).tendsto t).comp tendsto_snd))
      ((hp.diff.sub (by fun_prop)).mono
        (ball_subset_ball' (by rw [dist_zero_right]; linarith)))
      (sub_eq_zero.2 e1) (hp.not_sq hwR) hε
  refine ⟨‖G (p w₀ - p 0)‖ / 2, half_pos (norm_pos_iff.2 hne), ?_⟩
  filter_upwards [h4, hA] with n h5 h6
  obtain ⟨t, ht, e⟩ := h5
  have h7 := hAB h6 (hεB t ht).1
  have h8 : q n t ∈ Kp (q n) :=
    kp_fix (mem_ball_zero_iff.2 (hp.dk (hεB t ht).2)) (sub_eq_zero.1 e)
  have h9 := fj_bd (hyM n) (by rw [← (hc n).img]; exact mem_image_of_mem _ h8)
  rw [hFh, norm_mul] at h9
  exact (mul_le_mul_of_nonneg_left h7.le (norm_nonneg _)).trans h9

/-- **limits of conjugacies with one dilatation bound** -/
theorem lim (hq : ∀ n, Pair (q n) R ρ) (hp : Pair p R ρ) (hv : Cv q p R) (hc : ∀ n, Cj (q n)
    ρ K (h n) (y n)) (c0 : Cj p ρ K₀ h₀ x) (hyM : ∀ n, y n ∈ M) (hy : Tendsto y atTop (𝓝 y')) :
    ∃ (φ : ℕ → ℕ) (h' : ℂ ≃ₜ ℂ), StrictMono φ ∧ Cj p ρ K h' y' ∧ TendstoLocallyUniformly (fun k =>
        (h (φ k) : ℂ → ℂ)) h' atTop := by
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := hp.dkR hp.zero_dk
  -- the normalization
  set c : ℕ → ℂ := fun n => h n (1 + q n 0) with hcdef
  have hcn : ∀ n, c n ≠ 0 := fun n e => by
    have := (h n).injective (e.trans (hc n).zero.symm)
    exact one_ne_zero (add_eq_right.1 this)
  set F : ℕ → ℂ → ℂ := fun n z => (c n)⁻¹ * h n (z + q n 0) with hF
  have hFh : ∀ n z, h n z = c n * F n (z - q n 0) := fun n z => by simp only [hF]; rw
      [sub_add_cancel, mul_inv_cancel_left₀ (hcn n)]
  have hFq : ∀ n, IsQCGeometric (F n) K := fun n => by
    have := isQCGeometric_affine_comp (d := 0) (geo_trans (hc n).qc (q n 0)) (inv_ne_zero (hcn n))
    convert this using 1
    funext z; rw [Function.comp, affineMap_apply, add_zero]
  obtain ⟨φ, G, hφ, hG, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric hFq
      (zero_ne_one (α := ℂ)) (zero_ne_one (α := ℂ)) (fun n => by simp only [hF]; rw [zero_add,
      (hc n).zero, mul_zero]) (fun n => by simp only [hF]; exact inv_mul_cancel₀ (hcn n))
  have hGh := hG.2.1.isHomeomorph
  have hj := (loc_iff hGh.continuous).1 hlim
  have hvφ : Cv (fun n => q (φ n)) p R := fun u hu => hφ.tendsto_atTop.eventually (hv u hu)
  have hq0 : Tendsto (fun u : ℕ × ℂ => q (φ u.1) 0) (atTop ×ˢ 𝓝 (0 : ℂ)) (𝓝 (p 0)) :=
      (hvφ.at hp h0R).comp tendsto_fst
  have hF0 : ∀ n, F n 0 = 0 := fun n => by simp only [hF]; rw [zero_add, (hc n).zero, mul_zero]
  obtain ⟨B, hB, lo⟩ := lim_lo (q := fun n => q (φ n)) (h := fun n => h (φ n)) (y :=
      fun n => y (φ n)) (c := fun n => c (φ n)) (F := fun n => F (φ n)) (fun n => hq _)
      hp (fun n => hc _) hGh.continuous hlim fun n => hFh _
  obtain ⟨m, hm, up⟩ := lim_up (q := fun n => q (φ n)) (h := fun n => h (φ n)) (y :=
      fun n => y (φ n)) (c := fun n => c (φ n)) (F := fun n => F (φ n)) (fun n => hq _)
      hp hvφ (fun n => hc _) c0 (fun n => hyM _) hGh hlim (fun n => hF0 _) fun n => hFh _
  -- a convergent subsequence of the factors
  obtain ⟨c', -, τ, hτ, hct⟩ := tendsto_subseq_of_frequently_bounded (isBounded_closedBall (x :=
      (0 : ℂ)) (r := 3 / m)) (up.mono fun n hn => mem_closedBall_zero_iff.2 (by rwa [le_div_iff₀
      hm] : ‖(c ∘ φ) n‖ ≤ 3 / m)).frequently
  have hc' : c' ≠ 0 := by
    rintro rfl
    have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds (hct.norm.mul_const B)
        (hτ.tendsto_atTop.eventually lo)
    rw [norm_zero, zero_mul] at h1; linarith
  obtain ⟨h', hh'⟩ : ∃ h' : ℂ ≃ₜ ℂ, ∀ z, h' z = c' * G (z - p 0) := ⟨((Homeomorph.subRight (p
      0)).trans (hGh.homeomorph G)).trans (Homeomorph.mulLeft₀ c' hc'), fun z => rfl⟩
  have hj' : ∀ z, Tendsto (fun u : ℕ × ℂ => h (φ (τ u.1)) u.2) (atTop ×ˢ 𝓝 z) (𝓝 (h' z)) :=
      fun z => by
    have h1 : Tendsto (fun u : ℕ × ℂ => ((τ u.1, u.2 - q (φ (τ u.1)) 0) : ℕ × ℂ)) (atTop ×ˢ 𝓝 z)
        (atTop ×ˢ 𝓝 (z - p 0)) :=
      (hτ.tendsto_atTop.comp tendsto_fst).prodMk (tendsto_snd.sub (((hvφ.at hp h0R).comp
          hτ.tendsto_atTop).comp tendsto_fst))
    have h2 := (hct.comp (tendsto_fst (g := 𝓝 z))).mul ((hj (z - p 0)).comp h1)
    rw [← hh'] at h2
    refine h2.congr fun u => ?_
    simp only [Function.comp]; rw [← hFh]
  have hloc := (loc_iff h'.continuous (F := fun k => (h (φ (τ k)) : ℂ → ℂ))).2 hj'
  have hvτ : Cv (fun n => q (φ (τ n))) p R := fun u hu => hτ.tendsto_atTop.eventually (hvφ u hu)
  have hjs : ∀ {z : ℂ} {u : ℕ → ℂ}, Tendsto u atTop (𝓝 z) → Tendsto (fun n => h (φ (τ n)) (u n))
      atTop (𝓝 (h' z)) := fun hu => (hj' _).comp (tendsto_id.prodMk hu)
  have hz : h' (p 0) = 0 := tendsto_nhds_unique (hjs (hvτ.at hp h0R)) (tendsto_const_nhds.congr
      fun n => ((hc _).zero).symm)
  have hd : ∀ w ∈ Dk ρ, h' (w ^ 2) = f y' (h' (p w)) := fun w hw => by
    refine tendsto_nhds_unique (hjs tendsto_const_nhds) ((((hjs (hvτ.at hp (hp.dkR hw))).pow
        2).add ((hy.comp hφ.tendsto_atTop).comp hτ.tendsto_atTop)).congr fun n => ?_)
    exact ((hc (φ (τ n))).dyn w hw).symm
  refine ⟨fun n => φ (τ n), h', hφ.comp hτ, ⟨?_, hz, hd, lim_img hp c0 hz hd⟩, hloc⟩
  have := isQCGeometric_affine_comp (d := 0) (geo_trans hG (-p 0)) hc'
  convert this using 1
  funext z; rw [Function.comp, affineMap_apply, add_zero, hh', sub_eq_add_neg]

/-- **maps with a hit have limits outside the interior of `M`** -/
theorem noHit {w : ℕ → ℂ} {w₀ : ℂ} (hq : ∀ n, Pair (q n) R ρ) (hp : Pair p R ρ) (hc : ∀ n,
    Cj (q n) ρ K (h n) (y n)) (c0 : Cj p ρ K₀ h₀ x) (c' : Cj p ρ K h' y')
    (hl : TendstoLocallyUniformly (fun k => (h k : ℂ → ℂ)) h' atTop) (hy : Tendsto y atTop (𝓝
        y')) (hw₀ : w₀ ∈ Dk ρ) (e₀ : p w₀ = w₀ ^ 2) (hr : 1 < ‖2 * h₀ (p w₀)‖)
        (hw : Tendsto w atTop (𝓝 w₀))
    (e : ∀ n, q n (w n) = w n ^ 2) (hH : ∀ n, Hit (q n) (w n ^ 2)) : y' ∉ interior M := fun hi => by
  have hj := (loc_iff h'.continuous).1 hl
  -- the fixed point of the limit is repelling
  obtain ⟨t1, t2, t3⟩ := c0.pull c'
  have hfix : f x (h₀ (p w₀)) = h₀ (p w₀) := by rw [← c0.dyn _ hw₀, ← e₀]
  have hd2 : ∀ c z : ℂ, deriv (f c) z = 2 * z := fun c z => by unfold f; simp
  have h1 := rep_top (F := f x) (G := f y') (h := h₀.symm.trans h') isOpen_univ (mem_univ (h₀
      (p w₀))) (by unfold f; fun_prop) isOpen_univ (mem_univ _) (by unfold f; fun_prop)
      (h₀.symm.trans h').continuous.continuousOn (h₀.symm.trans h').injective.injOn hfix (by
      rw [hd2]; exact hr) (by
    filter_upwards [(c0.nb hp).1.mem_nhds (mem_image_of_mem h₀ (mem_image_of_mem p hw₀))]
        with z hz using t3 z hz)
  rw [hd2, Homeomorph.trans_apply, h₀.symm_apply_apply] at h1
  have h2 : Tendsto (fun n => h n (w n ^ 2)) atTop (𝓝 (h' (p w₀))) := by
    rw [e₀]; exact (hj _).comp (tendsto_id.prodMk (hw.pow 2))
  have h3 := ((h2.const_mul 2).norm).eventually_const_lt h1
  obtain ⟨n, n1, n2, n3⟩ := (h3.and ((hw.eventually (isOpen_Dk.mem_nhds hw₀)).and
      (hy.eventually (isOpen_interior.mem_nhds hi)))).exists
  obtain ⟨j, u, u1, u2, u3, u4⟩ := hH n
  have hu : ∀ i ≤ j, u i ∈ Dk ρ := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · exact (hq n).dkc (u1 (i + 1) (by omega)) (u3 i h)
    · have := congrArg norm u4
      rw [norm_pow, norm_pow] at this
      change ‖u i‖ ^ 2 < _; rw [this]; exact n2
  have h4 : ∀ i ≤ j, (f (y n))^[i + 1] 0 = h n (u i ^ 2) := fun i => by
    induction i with
    | zero => intro _; rw [(hc n).dyn _ (hu 0 (by omega)), u2, (hc n).zero]; rfl
    | succ i ih => intro hi; rw [Function.iterate_succ_apply', ih (by omega),
        (hc n).dyn _ (hu _ hi), u3 i (by omega)]
  refine mis (j := j + 1) ((h4 j le_rfl).trans (by rw [u4])) ?_ n1 n3
  rw [← e n, ← (hc n).dyn _ n2, e n]

end MLC.TnE
