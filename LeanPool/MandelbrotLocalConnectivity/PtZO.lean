/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZN
public import LeanPool.MandelbrotLocalConnectivity.DhG
public import LeanPool.MandelbrotLocalConnectivity.RdA
public import LeanPool.MandelbrotLocalConnectivity.RgA

/-! # The comparison map (`Re.Cmp`), II: strips

`notes-review/PartB-blueprint.md`, 8.3 and 8.4. The strip `i` of a level is `Sp c n t t' y y' i =
f^i(S')` (MLC/RgA.lean); it contains the point `i + 1` of the critical orbit.
* `strip_good`: a good ray, with its landing point, does not meet the strips `i < n`;
* `strip_map`: a homeomorphism that is the Böttcher conjugacy on the good rays and for potential
  `≥ δ₀` maps the strips to the strips;
* `strip_low`: two points of a strip with potential `< δ` are in a connected part of the strip
  with potential `< δ`: move the points above the level `e` down along their rays;
* `move_pt`, `move_pts`: points are moved in connected open sets by quasiconformal homeomorphisms
  that are the identity outside. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open NoWanderingDomains
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Rd (Qc)

/-! ## 1. Good rays and strips -/

variable {n : ℕ} {t t' : ℝ} {c c' y y' v v' : ℂ} {K K' : Set ℂ}

theorem strip_good (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n) {θ : ℝ} (hθ : Gd t t' θ) :
    (∀ u, 0 < u → Rb c θ u ∉ Sp c n t t' y y' i) ∧
      ∀ p, Ld (Rb c) θ p → p ∉ Sp c n t t' y y' i :=
  by
  have X := L.dyn
  have h1 : ∀ u, 0 < u → Rb c θ u ∉ Sp c n t t' y y' i :=
    by
    rintro u hu ⟨z, hz, e⟩
    have h2 := congrArg (f c)^[n - i] e
    rw [iter_add, Nat.sub_add_cancel hi.le, X.step_iter _ _ _ hu] at h2
    have h3 := L.maps hz
    rw [h2] at h3
    obtain ⟨m, hm⟩ :=
      X.angle_sec L.A.hJ L.A.C.mem L.A.C.lt (by linarith [L.A.C.pos, L.A.C.lt_one])
        L.A.C.land L.A.C.land' (by positivity) h3
    exact hθ (n - i) m (by omega) hm
  refine ⟨h1, fun p hp h => ?_⟩
  obtain ⟨u, h2, h3⟩ :=
    ((hp.eventually ((L.strip_open i).mem_nhds h)).and self_mem_nhdsWithin).exists
  exact h1 u h3 h2

/-- the four boundary rays are good -/
lemma strip_sub' (L : Lv c n t t' y y' K) (g1 : Gd t t' t) (g2 : Gd t t' t')
    (g3 : Gd t t' (t + (t' - t) / 2 ^ n)) (g4 : Gd t t' (t' - (t' - t) / 2 ^ n)) {i : ℕ}
    {T : Set ℂ} (hT : IsPreconnected T) (hne : (T ∩ Sp c n t t' y y' i).Nonempty)
    (h : ∀ z ∈ T, ∀ θ, Gd t t' θ → (∀ u, 0 < u → z ≠ Rb c θ u) ∧ ¬Ld (Rb c) θ z) :
    T ⊆ Sp c n t t' y y' i := by
  have X := L.dyn
  have key : ∀ {θ p}, Gd t t' θ → Ld (Rb c) θ p → Disjoint T (ry (Rb c) p θ) :=
    fun {θ p} hθ hp =>
    disjoint_left.2 fun z hz hz' =>
      by
      rcases hz' with rfl | ⟨u, hu, rfl⟩
      · exact (h _ hz θ hθ).2 hp
      · exact (h _ hz θ hθ).1 u hu rfl
  exact
    L.strip_sub hT hne (key (gd_up g1 i) (L.ld_u i))
      (key (gd_up g2 i) (X.ld_iter L.A.C.land' i)) (key (gd_up g3 i) (X.ld_iter L.A.l₃ i))
      (key (gd_up g4 i) (X.ld_iter L.A.l₄ i))

/-- a homeomorphism that respects rays respects landing points -/
lemma ld_map {F : ℂ ≃ₜ ℂ} {θ : ℝ} (h : ∀ u, 0 < u → F (Rb c θ u) = Rb c' θ u) {p : ℂ} :
    Ld (Rb c) θ p ↔ Ld (Rb c') θ (F p) :=
  by
  constructor
  · intro hp
    exact
      ((F.continuous.tendsto p).comp hp).congr'
        (by filter_upwards [self_mem_nhdsWithin] with u hu using h u hu)
  · intro hp
    have :=
      ((F.symm.continuous.tendsto (F p)).comp hp).congr' (f₂ := Rb c θ)
        (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          change F.symm (Rb c' θ u) = _
          rw [← h u hu, F.symm_apply_apply])
    rwa [F.symm_apply_apply] at this

/-- **The strips are mapped to the strips.** -/
theorem strip_map (L : Lv c n t t' y y' K) (L' : Lv c' n t t' v v' K') (g1 : Gd t t' t)
    (g2 : Gd t t' t') (g3 : Gd t t' (t + (t' - t) / 2 ^ n))
    (g4 : Gd t t' (t' - (t' - t) / 2 ^ n)) {F : ℂ ≃ₜ ℂ} {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hF : ∀ θ u, 0 < u → (δ₀ ≤ u ∨ Gd t t' θ) → F (Rb c θ u) = Rb c' θ u) {i : ℕ}
    (hi : i < n) : MapsTo F (Sp c n t t' y y' i) (Sp c' n t t' v v' i) :=
  by
  refine
    mapsTo_iff_image_subset.2
      (strip_sub' L' g1 g2 g3 g4 ((Lv.strip_conn i).image _ F.continuous.continuousOn) ?_
        ?_)
  · have h := L.δ_pos i
    have h1 :=
      L.near (i := i) (x := 2 ^ i * ((t' - t) / 2 ^ n) / 2) (by linarith) (by linarith) hδ
    have h2 :=
      L'.near (i := i) (x := 2 ^ i * ((t' - t) / 2 ^ n) / 2) (by linarith) (by linarith) hδ
    exact ⟨_, ⟨_, h1, rfl⟩, by rw [hF _ _ hδ (Or.inl le_rfl)]; exact h2⟩
  · rintro _ ⟨z, hz, rfl⟩ θ hθ
    have h := strip_good L hi hθ
    refine
      ⟨fun u hu e => h.1 u hu ?_, fun hp =>
        h.2 z ((ld_map fun u hu => hF θ u hu (Or.inr hθ)).2 hp) hz⟩
    rw [← hF θ u hu (Or.inr hθ)] at e
    rwa [← F.injective e]

/-- a ray that meets a strip is in it -/
lemma strip_ray (L : Lv c n t t' y y' K) (g1 : Gd t t' t) (g2 : Gd t t' t')
    (g3 : Gd t t' (t + (t' - t) / 2 ^ n)) (g4 : Gd t t' (t' - (t' - t) / 2 ^ n)) {i : ℕ}
    (hi : i < n) {θ u u' : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (h : Rb c θ u ∈ Sp c n t t' y y' i) : Rb c θ u' ∈ Sp c n t t' y y' i :=
  by
  have X := L.dyn
  refine
    strip_sub' L g1 g2 g3 g4 (T := Rb c θ '' Ioi 0) (isPreconnected_Ioi.image _ (X.cray θ))
      ⟨_, ⟨u, hu, rfl⟩, h⟩ ?_ ⟨u', hu', rfl⟩
  rintro _ ⟨s, hs, rfl⟩ x hx
  refine ⟨fun s' hs' e => ?_, fun hl => X.esc θ s hs (L.A.land_K hl)⟩
  obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ hs hs').1 e
  have := (strip_good L hi hx).1 u hu
  rw [hm, X.add _ _ hu] at this
  exact this h

/-! ## 2. Low parts of a strip -/

/-- the points above the level `e` move down along their rays -/
lemma exists_down {r : ℝ → ℝ → ℂ} {S : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r S P g)
    (hs : ∀ z ∉ S, ∃ θ u, 0 < u ∧ z = r θ u) {e : ℝ} (he : 0 < e) :
    ∃ R : ℂ → ℂ,
      Continuous R ∧ (∀ z, g z ≤ e → R z = z) ∧ ∀ θ u, 0 < u → R (r θ u) = r θ (min u e) :=
  by
  classical
  have h0 : ∀ z, ¬g z ≤ e → ∃ θ u, 0 < u ∧ z = r θ u := fun z hz =>
    hs z fun h => hz (by rw [X.gK z h]; exact he.le)
  let R : ℂ → ℂ := fun z => if h : g z ≤ e then z else r (h0 z h).choose e
  have R1 : ∀ z, g z ≤ e → R z = z := fun z hz => by simp only [R, hz, dite_true]
  have R2 : ∀ θ u, 0 < u → R (r θ u) = r θ (min u e) := fun θ u hu =>
    by
    by_cases h : g (r θ u) ≤ e
    · rw [R1 _ h]; rw [X.gr _ _ hu] at h; rw [min_eq_left h]
    · obtain ⟨u', hu', e'⟩ := (h0 _ h).choose_spec
      obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ hu hu').1 e'
      have h' := h; rw [X.gr _ _ hu, not_le] at h'
      simp only [R, h, dite_false]
      rw [hm, X.add _ _ he, min_eq_right h'.le]
  refine ⟨R, continuous_iff_continuousAt.2 fun z => ?_, R1, R2⟩
  rcases lt_or_ge (g z) e with h | h
  · refine continuousAt_id.congr ?_
    filter_upwards [(isOpen_lt X.gc continuous_const).mem_nhds h] with w hw using
      (R1 w (le_of_lt hw)).symm
  obtain ⟨θ, u, hu, rfl⟩ := hs z fun h1 => by rw [X.gK z h1] at h; linarith
  rw [ContinuousAt, R2 _ _ hu]
  intro O hO
  have hm : 0 < min u e := lt_min hu he
  have h1 : ContinuousAt (fun q : ℝ × ℝ => r q.1 q.2) (θ, min u e) :=
    X.cont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hm⟩)
  have h2 : ContinuousAt (fun q : ℝ × ℝ => r q.1 (min q.2 e)) (θ, u) :=
    by
    have h3 : ContinuousAt (fun q : ℝ × ℝ => (q.1, min q.2 e)) (θ, u) := by fun_prop
    exact
      ContinuousAt.comp (g := fun q : ℝ × ℝ => r q.1 q.2) (f := fun q : ℝ × ℝ =>
        (q.1, min q.2 e)) (x := (θ, u)) h1 h3
  obtain ⟨W, hW, hWo, hWm⟩ := _root_.mem_nhds_iff.1 (h2 hO)
  rw [mem_map]
  refine
    mem_of_superset
      ((X.opn (W ∩ univ ×ˢ Ioi 0) inter_subset_right
            (hWo.inter (isOpen_univ.prod isOpen_Ioi))).mem_nhds
        ⟨(θ, u), ⟨hWm, trivial, hu⟩, rfl⟩)
      ?_
  rintro _ ⟨⟨x, s⟩, ⟨hq, -, hs⟩, rfl⟩
  have h4 := hW hq
  change R (r x s) ∈ O
  rw [R2 _ _ hs]; exact h4

/-- **The low part of a strip is connected.** -/
theorem strip_low (L : Lv c n t t' y y' K) (g1 : Gd t t' t) (g2 : Gd t t' t')
    (g3 : Gd t t' (t + (t' - t) / 2 ^ n)) (g4 : Gd t t' (t' - (t' - t) / 2 ^ n)) {i : ℕ}
    (hi : i < n) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Sp c n t t' y y' i ∩ {z | Gr c z < δ}) :=
  by
  have X := L.dyn
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  set e := max (max (Gr c p) (Gr c q)) (δ / 2)
  have e0 : 0 < e := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have e1 : e < δ := max_lt (max_lt hp.2 hq.2) (by linarith)
  obtain ⟨R, R0, R1, R2⟩ := exists_down X L.A.sur e0
  refine
    ⟨R '' Sp c n t t' y y' i, ?_,
      ⟨p, hp.1, R1 p ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨q, hq.1, R1 q ((le_max_right _ _).trans (le_max_left _ _))⟩,
      (Lv.strip_conn i).image _ R0.continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases h : Gr c z ≤ e
  · rw [R1 z h]; exact ⟨hz, h.trans_lt e1⟩
  · obtain ⟨θ, u, hu, rfl⟩ := L.A.sur z fun h1 => h (by rw [X.gK z h1]; exact e0.le)
    rw [R2 _ _ hu]
    exact
      ⟨strip_ray L g1 g2 g3 g4 hi hu (lt_min hu e0) hz, by
        rw [mem_ofPred_eq, X.gr _ _ (lt_min hu e0)]; exact (min_le_right _ _).trans_lt e1⟩

/-! ## 3. Moving points -/

/-- a translation in a small disk, the identity outside of a larger one -/
lemma move_ball {x z : ℂ} {r : ℝ} (hz : z ∈ ball x r) :
    ∃ T : ℂ ≃ₜ ℂ, Qc T ∧ T x = z ∧ ∀ w ∉ ball x r, T w = w :=
  by
  rw [mem_ball, dist_eq_norm] at hz
  obtain ⟨S, b, hS, -, h1, h2⟩ :=
    Dh.shift (ρ₂ := 0) (ρ₃ := r) (τ := z - x) ((norm_nonneg _).trans_lt hz)
      (by simpa using hz)
  refine
    ⟨((Homeomorph.addRight (-x)).trans S).trans (Homeomorph.addRight x), ?_, ?_, fun w hw =>
      ?_⟩
  · have a1 : ∀ a : ℂ, Qc (Homeomorph.addRight a) := fun a =>
      by
      obtain ⟨k, hk⟩ := Rd.qc_refl
      exact ⟨k, TnE.geo_trans hk a⟩
    exact ((a1 _).trans ⟨_, Str.geometric hS⟩).trans (a1 _)
  · simp [h1 0 (by simp)]
  · rw [mem_ball, dist_eq_norm, not_lt] at hw
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight]
    rw [h2 _ (by rwa [← sub_eq_add_neg])]; ring

/-- **`MovePt`** -/
theorem move_pt {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {a b : ℂ} (ha : a ∈ U)
    (hb : b ∈ U) : ∃ T : ℂ ≃ₜ ℂ, Qc T ∧ T a = b ∧ ∀ z ∉ U, T z = z :=
  by
  refine
    hc.induction₂' (fun a b => ∃ T : ℂ ≃ₜ ℂ, Qc T ∧ T a = b ∧ ∀ z ∉ U, T z = z)
      (fun x hx => ?_) (fun x y z _ _ _ => ?_) ha hb
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hr)] with y hy
    obtain ⟨T, h0, h1, h2⟩ := move_ball hy
    exact
      ⟨⟨T, h0, h1, fun z hz => h2 z fun hz' => hz (hrU hz')⟩, T.symm, h0.symm, by
        rw [← h1, T.symm_apply_apply], fun z hz => by
        rw [T.symm_apply_eq, h2 z fun hz' => hz (hrU hz')]⟩
  · rintro ⟨T, h0, h1, h2⟩ ⟨T', h0', h1', h2'⟩
    exact
      ⟨T.trans T', h0.trans h0', by simp [h1, h1'], fun w hw => by simp [h2 w hw, h2' w hw]⟩

/-- finitely many points in disjoint sets -/
theorem move_pts {U : ℕ → Set ℂ} {a b : ℕ → ℂ} :
    ∀ N : ℕ,
      (∀ i < N, IsOpen (U i) ∧ IsPreconnected (U i) ∧ a i ∈ U i ∧ b i ∈ U i) →
        (∀ i < N, ∀ j < N, i ≠ j → Disjoint (U i) (U j)) →
          ∃ T : ℂ ≃ₜ ℂ,
            Qc T ∧ (∀ i < N, T (a i) = b i) ∧ ∀ z, (∀ i < N, z ∉ U i) → T z = z :=
  by
  intro N
  induction N with
  | zero => exact fun _ _ => ⟨Homeomorph.refl ℂ, Rd.qc_refl, by simp, fun _ _ => rfl⟩
  | succ N ih =>
    intro h hd
    obtain ⟨T, h1, h2, h3⟩ :=
      ih (fun i hi => h i (by omega)) fun i hi j hj => hd i (by omega) j (by omega)
    obtain ⟨k1, k2, k3, k4⟩ := h N (by omega)
    obtain ⟨S, s1, s2, s3⟩ := move_pt k1 k2 k3 k4
    refine ⟨T.trans S, h1.trans s1, fun i hi => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · rw [Homeomorph.trans_apply, h2 i hi',
          s3 _ (disjoint_left.1 (hd i hi N (by omega) (by omega)) (h i hi).2.2.2)]
      · rw [Homeomorph.trans_apply,
          h3 _ fun j hj => disjoint_left.1 (hd i hi j (by omega) (by omega)) k3, s2]
    · rw [Homeomorph.trans_apply, h3 z fun i hi => hz i (by omega), s3 z (hz N (by omega))]

end MLC.Pt
