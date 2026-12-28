/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullD

/-! # The quadratic-like map at the critical value sector

Fifth part of the proof of `LitRen.Mil00bS.pull`; see notes-review/Pull-proof.md, 3 to 7. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.StarRot

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℝ} {c y y₃ y₄ : ℂ} {n : ℕ} {t t' ρ s₀ η : ℝ}
  {W N : Set ℂ} {φ ψ : ℂ → ℂ} {R : ℝ}

/-- a compact connected set through two points of an open connected set -/
lemma arc {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {a b : ℂ} (ha : a ∈ O)
    (hb : b ∈ O) : ∃ T, IsCompact T ∧ IsPreconnected T ∧ T ⊆ O ∧ a ∈ T ∧ b ∈ T :=
  by
  have h := (hO.isConnected_iff_isPathConnected.1 ⟨⟨a, ha⟩, hc⟩).joinedIn a ha b hb
  refine ⟨range h.somePath, isCompact_range h.somePath.continuous,
    isPreconnected_range h.somePath.continuous, ?_, ⟨0, h.somePath.source⟩, ⟨1, h.somePath.target⟩⟩
  rintro _ ⟨s, rfl⟩
  exact h.somePath_mem s

/-- **The chain.** -/
theorem Dat.chain (A : Dat r K g c n y t t' y₃ y₄) (B : Par r g y t t' ρ s₀ η)
    (hRM : Ident.RiemannMapping) (hF : Fill (Dom r g y t t' ρ s₀ η) N y R)
    (hN : ∀ z, 1 ≤ g z → z ∈ N) {T : Set ℂ} (hTc : IsPreconnected T)
    (hTS : T ⊆ Sec r y t t') (hcT : c ∈ T) (hT1 : ∃ z ∈ T, 1 ≤ g z)
    (hC : ∀ k i, k + i = n → 0 < k → 0 < i → Cl r c y y₃ n t t' ρ s₀ η k i T) :
    ∃ W φ ψ, Lv r g c y n t t' ρ s₀ η 0 n W (Fil N y) φ ψ :=
  by
  have hlow : ∀ z ∈ Fil N y, g z < 1 := fun z hz => by
    by_contra! h
    exact Fill.not_N hz (hN z h)
  have hcU : c ∈ Fil N y :=
    hF.D_sub (Or.inl (Or.inl ⟨A.C.crit, by rw [A.X.gK _ A.cK]; exact one_pos⟩))
  obtain ⟨φ, hφ⟩ :=
    riem hRM hF.isOpenF (hF.simply hRM)
      (fun h => (hlow (r 0 1) (h ▸ mem_univ _)).ne (A.X.gr _ _ one_pos)) hcU
  have hyU : y ∈ Fil N y := hF.D_sub hF.mem
  have key : ∀ j < n, ∃ W ψ, Lv r g c y n t t' ρ s₀ η (n - 1 - j) (j + 1) W (Fil N y) φ ψ :=
    by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨ψ, h⟩ := Mod.first hφ
      refine ⟨_, ψ, by omega, one_pos, by simpa using h, hF.D_sub, hlow, hφ.zero, ?_⟩
      rw [mem_preimage, ← Function.iterate_succ_apply' (f c),
        show (n - 1 - 0).succ = n by omega, A.C.fix];
      exact hyU
    | succ j ih =>
      intro hj
      obtain ⟨W, ψ, L⟩ := ih (by omega)
      have hk : 0 < n - 1 - j := by omega
      have hcW : c ∉ W :=
        L.avoid A B hF rfl hTc hT1 (hC _ _ L.ki hk L.i0)
          (fun z hz hzW h => L.Q_off A B hk hzW h (hTS hz)) c hcT
      obtain ⟨W', ψ', h1, h2, -⟩ :=
        L.M.step hcW (x := (f c)^[n - 1 - (j + 1)] y)
          (by
            rw [← Function.iterate_succ_apply' (f c),
              show (n - 1 - (j + 1)).succ = n - 1 - j by omega];
            exact L.base)
      exact ⟨W', ψ', by omega, by omega, h1, hF.D_sub, hlow, hφ.zero, h2⟩
  have hn := A.C.hn
  obtain ⟨W, ψ, L⟩ := key (n - 1) (by omega)
  rw [show n - 1 - (n - 1) = 0 by omega, show n - 1 + 1 = n by omega] at L
  exact ⟨W, φ, ψ, L⟩

/-! ## The region `Sec'` -/

namespace Dat
variable (A : Dat r K g c n y t t' y₃ y₃)
include A

lemma ne : y₃ ≠ y := A.ne₃ (k := 0) (zero_add n) A.C.hn

lemma four_closed :
    IsClosed
      (ry r y t ∪ ry r y t' ∪
        (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n))) :=
  ((A.X.ry_closed A.C.land).union (A.X.ry_closed A.C.land')).union
    ((A.X.ry_closed A.l₃).union (A.X.ry_closed A.l₄))

/-- the four rays are over the pair -/
lemma four_map {z : ℂ}
    (h :
      z ∈
        ry r y t ∪ ry r y t' ∪
          (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n))) :
    (f c)^[n] z ∈ ry r y t ∪ ry r y t' :=
  by
  obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
  rcases h with (h | h) | h | h
  · have := A.X.map_ry n h; rw [A.C.fix, hm, A.X.ry_add] at this; exact Or.inl this
  · have := A.X.map_ry n h; rw [A.C.fix, hm', A.X.ry_add] at this; exact Or.inr this
  · have := A.X.map_ry n h
    rw [A.map₃,
      show (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m by
        rw [mul_add, hm, mul_div_cancel₀ _ (by positivity)]; ring,
      A.X.ry_add] at this;
    exact Or.inr this
  · have := A.X.map_ry n h
    rw [A.map₃,
      show (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m' by
        rw [mul_sub, hm', mul_div_cancel₀ _ (by positivity)]; ring,
      A.X.ry_add] at this;
    exact Or.inl this

omit A in
lemma not_pair {z : ℂ} (h : z ∈ Sec r y t t') : z ∉ ry r y t ∪ ry r y t' :=
  connectedComponentIn_subset _ _ h

lemma avoid' {θ u : ℝ} (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) :
    r θ u ∈
      (ry r y t ∪ ry r y t' ∪
          (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n)))ᶜ :=
  fun h => by
  -- the image is in the open sector
  obtain ⟨m, hm⟩ := A.C.per
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := A.four_map h
  rw [A.X.step_iter _ _ _ hu,
    show (2 : ℝ) ^ n * θ = t + 2 ^ n * (θ - t) + m by rw [mul_sub, hm]; ring,
    A.X.add _ _ (by positivity)] at h1
  have h2 : θ - t < (t' - t) / 2 ^ n := by linarith [hθ.2]
  rw [lt_div_iff₀ p] at h2
  exact
    A.X.avoid A.C.mem (by linarith [A.C.pos, A.C.lt_one])
      ⟨by linarith [mul_pos p (sub_pos.2 hθ.1)], by linarith⟩ (by positivity) h1

lemma mid_mem :
    r (t + (t' - t) / 2 ^ (n + 1)) 1 ∈
      (ry r y t ∪ ry r y t' ∪
          (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n)))ᶜ :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num A.C
  exact A.avoid' ⟨by linarith, by linarith⟩ one_pos

lemma mem_sec' {θ u : ℝ} (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) :
    r θ u ∈ Sec' r n y y₃ t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num A.C
  refine
    (A.X.box_conn t (t + (t' - t) / 2 ^ n)).subset_connectedComponentIn
      ⟨(t + (t' - t) / 2 ^ (n + 1), 1),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
      ?_ ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩; exact A.avoid' hq.1 hq.2

lemma sec'_sub : Sec' r n y y₃ t t' ⊆ Sec r y t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num A.C
  have p1 := A.C.pos; have p2 := A.C.lt; have p3 := A.C.lt_one
  refine
    comp_sub (A.X.avoid A.C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
      isPreconnected_connectedComponentIn (fun w hw h => ?_)
      (mem_connectedComponentIn A.mid_mem)
      (A.X.mem_sec A.C.mem A.C.lt (by linarith) ⟨by linarith, by linarith⟩ one_pos)
  exact (connectedComponentIn_subset _ _ hw : w ∈ (_ : Set ℂ)ᶜ) (Or.inl h)

lemma angle_sec' {θ u : ℝ} (hu : 0 < u) (h : r θ u ∈ Sec' r n y y₃ t t') :
    ∃ k : ℤ,
      θ + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨ θ + k ∈ Ioo (t' - (t' - t) / 2 ^ n) t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num A.C
  have p1 := A.C.pos; have p2 := A.C.lt; have p3 := A.C.lt_one
  obtain ⟨k, hk⟩ :=
    A.X.angle_sec A.hJ A.C.mem A.C.lt (by linarith) A.C.land A.C.land' hu (A.sec'_sub h)
  refine ⟨k, ?_⟩
  have h' : r (θ + k) u ∈ Sec' r n y y₃ t t' := by rwa [A.X.add _ _ hu]
  have hno := connectedComponentIn_subset _ _ h'
  have e1 : θ + k ≠ t + (t' - t) / 2 ^ n := fun e =>
    hno (Or.inr (Or.inl (Or.inr ⟨u, hu, by rw [e]⟩)))
  have e2 : θ + k ≠ t' - (t' - t) / 2 ^ n := fun e =>
    hno (Or.inr (Or.inr (Or.inr ⟨u, hu, by rw [e]⟩)))
  by_contra! h2
  have h3 : t + (t' - t) / 2 ^ n < θ + k :=
    lt_of_le_of_ne (by by_contra! h4; exact h2.1 ⟨hk.1, h4⟩) e1.symm
  have h4 : θ + k < t' - (t' - t) / 2 ^ n :=
    lt_of_le_of_ne (by by_contra! h4; exact h2.2 ⟨h4, hk.2⟩) e2
  have h5 : r (t + (t' - t) / 2 ^ (n + 1) + (1 : ℤ)) 1 ∈ Sec' r n y y₃ t t' := by
    rw [A.X.add _ _ one_pos]; exact mem_connectedComponentIn A.mid_mem
  push_cast at h5
  exact
    A.X.sep A.hJ A.l₃ A.l₄ (A.X.ray_ne (A.land_K A.l₃)) (by linarith) (by linarith) (α :=
      θ + k) (β := t + (t' - t) / 2 ^ (n + 1) + 1) ⟨h3, h4⟩ ⟨by linarith, by linarith⟩ hu
      one_pos isPreconnected_connectedComponentIn h' h5 fun w hw h6 =>
      (connectedComponentIn_subset _ _ hw : w ∈ (_ : Set ℂ)ᶜ) (Or.inr h6)

/-- the closure of a component -/
lemma clos {z : ℂ} (h : z ∈ closure (Sec r y t t')) :
    z ∈ Sec r y t t' ∨ z ∈ ry r y t ∪ ry r y t' :=
  by
  by_contra! h1
  have h2 := mem_connectedComponentIn (F := (ry r y t ∪ ry r y t')ᶜ) h1.2
  obtain ⟨v, hv, hv'⟩ :=
    mem_closure_iff.1 h _
      (((A.X.ry_closed A.C.land).union
            (A.X.ry_closed A.C.land')).isOpen_compl.connectedComponentIn
        (x := z))
      h2
  have p2 := A.C.lt
  exact
    h1.1
      (comp_sub
        (A.X.avoid A.C.mem (by linarith [A.C.pos, A.C.lt_one]) ⟨by linarith, by linarith⟩
          one_pos)
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv hv' h2)

lemma pair_K {z : ℂ} (h : z ∈ ry r y t ∪ ry r y t') (hz : z ∈ K) : z = y := by
  rcases h with h | h <;> exact A.X.mem_K_ry hz h

lemma y_clos : y ∈ closure (Sec' r n y y₃ t t') ∧ y₃ ∈ closure (Sec' r n y y₃ t t') :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num A.C
  have key :
    ∀ {θ : ℝ} {x : ℂ},
      Ld r θ x →
        θ ∈ closure (Ioo t (t + (t' - t) / 2 ^ n)) → x ∈ closure (Sec' r n y y₃ t t') :=
    fun {θ x} hl hθ =>
    by
    refine closure_minimal subset_rfl isClosed_closure (mem_closure_of_tendsto hl ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : ContinuousAt (fun x => r x s) θ :=
      (A.X.cont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hs⟩)).comp
        (f := fun x => (x, s)) (by fun_prop)
    exact
      closure_mono (image_subset_iff.2 fun x hx => A.mem_sec' hx hs)
        (mem_closure_image h1 hθ)
  rw [closure_Ioo (by linarith)] at key
  exact ⟨key A.C.land ⟨le_rfl, by linarith⟩, key A.l₃ ⟨by linarith, le_rfl⟩⟩

end Dat

/-! ## The level `0` -/

namespace Lv
variable (A : Dat r K g c n y t t' y₃ y₃) (B : Par r g y t t' ρ s₀ η)
  (L : Lv r g c y n t t' ρ s₀ η 0 n W (Fil N y) φ ψ)
include A B L

omit L in
lemma clos_dom {z : ℂ} (h : z ∈ closure (Sec r y t t')) (h1 : g z < 1) :
    z ∈ Dom r g y t t' ρ s₀ η := by
  have hl := A.ell.1
  rcases A.clos h with h | (h | ⟨s, hs, rfl⟩) | h | ⟨s, hs, rfl⟩
  · exact Or.inl (Or.inl ⟨h, h1⟩)
  · rw [h]; exact Or.inr (mem_ball_self B.ρ0)
  · rw [A.X.gr _ _ hs] at h1
    have := A.comb_dom B (q := (0, s)) ⟨hs, h1, Or.inl ⟨le_rfl, hl.le⟩⟩;
    rwa [add_zero] at this
  · rw [h]; exact Or.inr (mem_ball_self B.ρ0)
  · rw [A.X.gr _ _ hs] at h1
    have := A.comb_dom B (q := (t' - t, s)) ⟨hs, h1, Or.inl ⟨hl.le, le_rfl⟩⟩;
    rwa [add_sub_cancel] at this

/-- the points of `W` over the pair are on the four rays -/
lemma over_pair {z : ℂ} (hz : z ∈ W) (h : (f c)^[n] z ∈ ry r y t ∪ ry r y t') :
    z ∈
      ry r y t ∪ ry r y t' ∪
        (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n)) :=
  by
  have hl := A.ell.1
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h0 :
    (f c)^[n] z = y →
      z ∈
        ry r y t ∪ ry r y t' ∪
          (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n)) :=
    fun h => by
    rcases L.pre_y A B hz h with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inl h))
  have hg := L.low _ (L.M.maps hz)
  rcases h with (h | ⟨s, hs, h⟩) | h | ⟨s, hs, h⟩
  · exact h0 h
  · rw [← h, A.X.gr _ _ hs] at hg
    rcases
      L.pre_ray A B hz (q := (0, s)) ⟨hs, hg, Or.inl ⟨le_rfl, hl.le⟩⟩
        (by rw [add_zero, h]) with
      e | e
    · exact Or.inl (Or.inl (Or.inr ⟨s / 2 ^ n, div_pos hs p, by rw [e]; simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s / 2 ^ n, div_pos hs p, by rw [e]; simp⟩))
  · exact h0 h
  · rw [← h, A.X.gr _ _ hs] at hg
    rcases
      L.pre_ray A B hz (q := (t' - t, s)) ⟨hs, hg, Or.inl ⟨hl.le, le_rfl⟩⟩
        (by rw [add_sub_cancel, h]) with
      e | e
    · exact Or.inr (Or.inl (Or.inr ⟨s / 2 ^ n, div_pos hs p, by rw [e]; simp⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨s / 2 ^ n, div_pos hs p, by rw [e]; simp⟩))

/-- the part of `W` over the sector is in `Sec'` -/
lemma Q_sub {z : ℂ} (hz : z ∈ W) (h : (f c)^[n] z ∈ Sec r y t t') :
    z ∈ Sec' r n y y₃ t t' := by
  have hl := A.ell.1
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 :=
    L.Q_box A B (x := (t' - t) / 2) (s := 1 / 2) (by linarith) (by linarith) (by norm_num)
      (by norm_num)
  refine
    comp_sub A.mid_mem (L.Q_conn A) (fun w hw h2 => Dat.not_pair hw.2.1 (A.four_map h2)) h1
      (A.mem_sec' ⟨?_, ?_⟩ (by positivity)) ⟨hz, h, L.low _ (L.M.maps hz)⟩
  · rw [pow_zero, one_mul]; linarith [show 0 < (t' - t) / 2 / 2 ^ n by positivity]
  · rw [pow_zero, one_mul]; gcongr; linarith

/-- **`Sec'` below the potential `2^{-n}` is the part of `W` over the sector.** -/
lemma sec'_Q {z : ℂ} (hz : z ∈ Sec' r n y y₃ t t') (hg : g z < 1 / 2 ^ n) :
    z ∈ W ∧ (f c)^[n] z ∈ Sec r y t t' :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  set Q :=
    ry r y t ∪ ry r y t' ∪
      (ry r y₃ (t + (t' - t) / 2 ^ n) ∪ ry r y₃ (t' - (t' - t) / 2 ^ n)) with
    hQ
  have hy3 := A.land_K A.l₃
  have hzQ : z ∈ (Q ∪ {z | g z = 1 / 2 ^ n})ᶜ :=
    by
    rintro (h | h)
    · exact (connectedComponentIn_subset _ _ hz : z ∈ (_ : Set ℂ)ᶜ) h
    · exact hg.ne h
  set Z := connectedComponentIn (Q ∪ {z | g z = 1 / 2 ^ n})ᶜ z with hZ
  have hzZ : z ∈ Z := mem_connectedComponentIn hzQ
  have hZQ : Z ⊆ (Q ∪ {z | g z = 1 / 2 ^ n})ᶜ := connectedComponentIn_subset _ _
  have hZc : IsPreconnected Z := isPreconnected_connectedComponentIn
  have hZS : Z ⊆ Sec' r n y y₃ t t' :=
    comp_sub A.mid_mem hZc (fun w hw h => hZQ hw (Or.inl h)) hzZ hz
  have hZg : ∀ w ∈ Z, g w < 1 / 2 ^ n := fun w hw =>
    by
    by_contra! h
    obtain ⟨v, hv, hv'⟩ := hZc.intermediate_value hzZ hw A.X.gc.continuousOn ⟨hg.le, h⟩
    exact
      hZQ hv
        (Or.inr hv')
          -- a point of a ray
  obtain ⟨α, s, hs, h⟩ :=
    A.X.comp_ray A.sur (F := { y, y₃ }) (by simp)
      (by rintro w (rfl | rfl); exacts [A.C.mem, hy3])
      (A.four_closed.union (isClosed_eq A.X.gc continuous_const))
      (by
        have key :
          ∀ {x : ℂ} {θ : ℝ} {z : ℂ}, z ∈ ry r x θ → z = x ∨ ∃ θ t, 0 < t ∧ z = r θ t := by
          rintro x θ z (h | ⟨u, hu, rfl⟩); exacts [Or.inl h, Or.inr ⟨θ, u, hu, rfl⟩]
        rintro w (((h | h) | h | h) | h)
        · exact (key h).imp_left Or.inl
        · exact (key h).imp_left Or.inl
        · exact (key h).imp_left Or.inr
        · exact (key h).imp_left Or.inr
        · refine Or.inr (A.sur w fun hw => ?_)
          rw [mem_ofPred_eq, A.X.gK w hw] at h;
          exact (by positivity : (0 : ℝ) < 1 / 2 ^ n).ne h)
      hzQ
  have hs1 : 2 ^ n * s < 1 := by
    have := hZg _ h; rw [A.X.gr _ _ hs, lt_div_iff₀ p] at this; linarith
  have hαW : r α s ∈ W := by
    obtain ⟨j, hj⟩ := A.angle_sec' hs (hZS h)
    rw [← A.X.add α j hs]
    rcases hj with hj | hj
    · have h2 : α + j - t < (t' - t) / 2 ^ n := by linarith [hj.2]
      rw [lt_div_iff₀ p] at h2
      have :=
        L.comb1 A B (q := (2 ^ n * (α + j - t), 2 ^ n * s))
          ⟨mul_pos p hs, hs1,
            Or.inl ⟨(mul_pos p (sub_pos.2 hj.1)).le, by simp only; linarith⟩⟩
      simp only [mul_div_cancel_left₀ _ p.ne', pow_zero, one_mul] at this
      rwa [add_sub_cancel] at this
    · have h2 : t' - (α + j) < (t' - t) / 2 ^ n := by linarith [hj.1]
      rw [lt_div_iff₀ p] at h2
      have :=
        L.comb2 A B (q := (t' - t - 2 ^ n * (t' - (α + j)), 2 ^ n * s))
          ⟨mul_pos p hs, hs1,
            Or.inl
              ⟨by simp only; linarith, by simp only; linarith [mul_pos p (sub_pos.2 hj.2)]⟩⟩
      simp only [mul_div_cancel_left₀ _ p.ne', pow_zero, one_mul, sub_div] at this
      rwa [show
          t' - (t' / 2 ^ n - t / 2 ^ n) + (t' / 2 ^ n - t / 2 ^ n - (t' - (α + j))) = α + j
          by ring] at
        this
  have hnp : ∀ w ∈ Z, w ∈ W → (f c)^[n] w ∉ ry r y t ∪ ry r y t' := fun w hw hwW h2 =>
    hZQ hw (Or.inl (L.over_pair A B hwW h2))
  have hαS : (f c)^[n] (r α s) ∈ Sec r y t t' :=
    by
    obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
    obtain ⟨j, hj⟩ := A.angle_sec' hs (hZS h)
    have hs2 : 0 < 2 ^ n * s := mul_pos p hs
    have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
    rw [← A.X.add α j hs, A.X.step_iter _ _ _ hs]
    rcases hj with hj | hj
    · have h2 : α + j - t < (t' - t) / 2 ^ n := by linarith [hj.2]
      rw [lt_div_iff₀ p] at h2
      have hj' : (2 : ℝ) ^ n * (α + j) = t + 2 ^ n * (α + j - t) + m := by
        rw [mul_sub, hm]
        ring
      rw [hj', A.X.add _ _ hs2]
      exact
        A.X.mem_sec A.C.mem A.C.lt h1'
          ⟨by linarith [mul_pos p (sub_pos.2 hj.1)], by linarith⟩ hs2
    · have h2 : t' - (α + j) < (t' - t) / 2 ^ n := by linarith [hj.1]
      rw [lt_div_iff₀ p] at h2
      rw [show (2 : ℝ) ^ n * (α + j) = t' - 2 ^ n * (t' - (α + j)) + m' by
          rw [mul_sub, hm']; ring,
        A.X.add _ _ hs2]
      exact
        A.X.mem_sec A.C.mem A.C.lt h1'
          ⟨by linarith, by linarith [mul_pos p (sub_pos.2 hj.2)]⟩ hs2
  have hfin : Z ⊆ W ∩ (f c)^[n] ⁻¹' Sec r y t t' :=
    by
    refine
      hZc.subset_of_closure_inter_subset (L.M.isOpen.inter (A.secO.preimage (f_cont c n)))
        ⟨_, h, hαW, hαS⟩ ?_
    rintro w ⟨hw, hwZ⟩
    have h2 : (f c)^[n] w ∈ closure (Sec r y t t') :=
      map_mem_closure (f_cont c n) hw fun x hx => hx.2
    have h3 : g ((f c)^[n] w) < 1 := by
      have := hZg w hwZ
      rw [lt_div_iff₀ p] at this
      rw [A.g_iter]; linarith
    have h4 : w ∈ W :=
      L.M.closed (f_cont c n) (closure_mono inter_subset_left hw)
        (L.dom (clos_dom A B h2 h3))
    exact ⟨h4, (A.clos h2).resolve_right (hnp w hwZ h4)⟩
  exact hfin hzZ

/-- **`f^n` maps `Sec'` into the sector.** -/
theorem maps : MapsTo (f c)^[n] (Sec' r n y y₃ t t') (Sec r y t t') := fun z hz =>
  by
  by_cases hg : g z < 1 / 2 ^ n
  · exact (L.sec'_Q A B hz hg).2
  · have p : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨α, s, hs, rfl⟩ := A.sur z fun h => hg (by rw [A.X.gK z h]; positivity)
    obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
    obtain ⟨j, hj⟩ := A.angle_sec' hs hz
    have hs2 : 0 < 2 ^ n * s := mul_pos p hs
    have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
    rw [← A.X.add α j hs, A.X.step_iter _ _ _ hs]
    rcases hj with hj | hj
    · have h2 : α + j - t < (t' - t) / 2 ^ n := by linarith [hj.2]
      rw [lt_div_iff₀ p] at h2
      have hj' : (2 : ℝ) ^ n * (α + j) = t + 2 ^ n * (α + j - t) + m := by
        rw [mul_sub, hm]
        ring
      rw [hj', A.X.add _ _ hs2]
      exact
        A.X.mem_sec A.C.mem A.C.lt h1'
          ⟨by linarith [mul_pos p (sub_pos.2 hj.1)], by linarith⟩ hs2
    · have h2 : t' - (α + j) < (t' - t) / 2 ^ n := by linarith [hj.1]
      rw [lt_div_iff₀ p] at h2
      rw [show (2 : ℝ) ^ n * (α + j) = t' - 2 ^ n * (t' - (α + j)) + m' by
          rw [mul_sub, hm']; ring,
        A.X.add _ _ hs2]
      exact
        A.X.mem_sec A.C.mem A.C.lt h1'
          ⟨by linarith, by linarith [mul_pos p (sub_pos.2 hj.2)]⟩ hs2

lemma clos_W {z : ℂ} (hz : z ∈ closure (Sec' r n y y₃ t t')) (hK : z ∈ K) : z ∈ W :=
  by
  have h0 : g z < 1 / 2 ^ n := by rw [A.X.gK z hK]; positivity
  have h1 : z ∈ closure W :=
    mem_closure_iff_nhds.2 fun O hO =>
      by
      obtain ⟨w, ⟨h2, h3⟩, h4⟩ :=
        mem_closure_iff_nhds.1 hz _
          (inter_mem hO ((isOpen_lt A.X.gc continuous_const).mem_nhds h0))
      exact ⟨w, h2, (L.sec'_Q A B h4 h3).1⟩
  have h2 : (f c)^[n] z ∈ closure (Sec r y t t') :=
    map_mem_closure (f_cont c n) hz (L.maps A B)
  exact
    L.M.closed (f_cont c n) h1
      (L.dom (clos_dom A B h2 (by rw [A.X.gK _ (A.X.mem_iter hK n)]; exact one_pos)))

/-- **The small filled Julia set.** -/
theorem small {κ ρ₁ : ℝ} (hκ : 1 < κ) (hexp : ∀ z, ‖z - y‖ ≤ ρ₁ → κ * ‖z - y‖ ≤ ‖(f c)^[n] z - y‖)
    (hout : ∀ z ∈ W, z ∈ K → z ∉ closure (Sec r y t t') → ‖z - y‖ ≤ ρ₁) :
    Kf (f c)^[n] W = {z | z ∈ K ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' r n y y₃ t t')} := by
  have hKi : ∀ z ∈ K, ∀ j : ℕ, ((f c)^[n])^[j] z ∈ K :=
    fun z hz j => by rw [← Function.iterate_mul]; exact A.X.mem_iter hz _
  ext z; constructor
  · intro hz
    have hz : ∀ j : ℕ, ((f c)^[n])^[j] z ∈ W := hz
    have hzK : z ∈ K := by
      by_contra h
      have h1 : 0 < g z := lt_of_le_of_ne (A.g_nonneg z) fun e => h (A.mem_K e.symm)
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / g z) (one_lt_two (α := ℝ))
      have h2 := L.lowW A (hz j)
      rw [← Function.iterate_mul, A.g_iter] at h2
      rw [div_lt_iff₀ h1] at hj
      have h3 : (2 : ℝ) ^ j ≤ 2 ^ (n * j) := pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left
          _ A.C.hn)
      have h4 : 1 / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ one_le_two
      nlinarith
    refine ⟨hzK, ?_⟩
    have key : ∀ w ∈ K, (∀ j : ℕ, ((f c)^[n])^[j] w ∈ W) → w ∈ closure (Sec' r n y y₃ t t') :=
        fun w hwK hw => by
      by_contra hcon
      -- one step from outside `Sec'` leads outside the sector
      have st : ∀ v ∈ K, v ∈ W → v ∉ closure (Sec' r n y y₃ t t') → (f c)^[n] v ∉ closure (Sec r y
          t t') := fun v hvK hvW hv h => by
        rcases A.clos h with h | h
        · exact hv (subset_closure (L.Q_sub A B hvW h))
        · rcases L.pre_y A B hvW (A.pair_K h (A.X.mem_iter hvK n)) with e | e
          · exact hv (by rw [show v = y from e]; exact A.y_clos.1)
          · exact hv (by rw [show v = y₃ from e]; exact A.y_clos.2)
      have out : ∀ j : ℕ, ((f c)^[n])^[j + 1] w ∉ closure (Sec r y t t') := fun j => by
        induction j with
        | zero => exact st w hwK (hw 0) hcon
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact st _ (hKi w hwK _) (hw _) fun h => ih (closure_mono A.sec'_sub h)
      -- the distance to `y` grows
      have grow : ∀ j : ℕ, κ ^ j * ‖((f c)^[n])^[1] w - y‖ ≤ ‖((f c)^[n])^[j + 1] w - y‖ :=
          fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hexp _ (hout _ (hw (j + 1)) (hKi w hwK _) (out j))
          rw [← Function.iterate_succ_apply' (f c)^[n]] at h1
          rw [pow_succ']; nlinarith
      have h0 : 0 < ‖((f c)^[n])^[1] w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => out 0
          (by rw [zero_add, h]; exact closure_mono A.sec'_sub A.y_clos.1))
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (ρ₁ / ‖((f c)^[n])^[1] w - y‖) hκ
      rw [div_lt_iff₀ h0] at hj
      linarith [grow j, hout _ (hw (j + 1)) (hKi w hwK _) (out j)]
    exact fun j => key _ (hKi z hzK j) fun l => by rw [← Function.iterate_add_apply]; exact hz _
  · rintro ⟨hzK, hz⟩ j
    exact L.clos_W A B (hz j) (hKi z hzK j)

/-- **`W` is relatively compact in `U`.** -/
theorem comp (hF : Fill (Dom r g y t t' ρ s₀ η) N y R) {κ ρ₁ δ : ℝ} (hκ : 1 < κ)
    (hexp : ∀ z, ‖z - y‖ ≤ ρ₁ → κ * ‖z - y‖ ≤ ‖(f c)^[n] z - y‖) (hρ : ρ / κ ≤ ρ₁)
    (hδ : closedBall y₃ δ ⊆ {z | z ∈ Sec r y t t' ∧ g z < 1})
    (hiso :
      ∀ C, IsPreconnected C → y₃ ∈ C → MapsTo (f c)^[n] C (ball y ρ) → C ⊆ closedBall y₃ δ)
    (hst :
      ∀ x,
        |x| < η →
          ∀ s ∈ Icc (s₀ / 2 ^ n) s₀, r (t + x) s ∈ ball y ρ ∧ r (t' + x) s ∈ ball y ρ) :
    closure W ⊆ Fil N y :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨n3, n4⟩ := A.small A.C.hn
  have p2 : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ n from A.C.hn)
  have hη := B.η0
  have hl := A.ell.1
  have hη2 : η / 2 ^ n < η := div_lt_self hη (by linarith)
  have hηl : η / 2 ^ n < (t' - t) / 2 ^ n := div_lt_div_of_pos_right B.ηl p
  have h12 : 1 / (2 : ℝ) ^ n < 1 := (div_lt_one p).2 (by linarith)
  set St : ℝ → Set ℂ := fun θ =>
    (fun q : ℝ × ℝ => r (θ + q.1) q.2) ''
      (Icc (-(η / 2 ^ n)) (η / 2 ^ n) ×ˢ Icc (s₀ / 2 ^ n) (1 / 2 ^ n)) with
    hSt
  have hStc : ∀ θ, IsClosed (St θ) := fun θ =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (A.X.cont.comp (f := fun q : ℝ × ℝ => (θ + q.1, q.2)) (by fun_prop) fun q hq =>
          ⟨mem_univ _, mem_Ioi.2 ((div_pos B.s0 p).trans_le hq.2.1)⟩)).isClosed
  have hStd : St t ⊆ Dom r g y t t' ρ s₀ η ∧ St t' ⊆ Dom r g y t t' ρ s₀ η :=
    by
    constructor
    · rintro _ ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      by_cases h5 : s₀ < q.2
      · exact Or.inl (Or.inr ⟨q, ⟨⟨by linarith, by linarith⟩, h5, by linarith⟩, rfl⟩)
      · exact Or.inr (hst q.1 (abs_lt.2 ⟨by linarith, by linarith⟩) q.2 ⟨h3, not_lt.1 h5⟩).1
    · rintro _ ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      by_cases h5 : s₀ < q.2
      · exact
          Or.inl
            (Or.inr
              ⟨(t' - t + q.1, q.2),
                ⟨⟨by simp only; linarith, by simp only; linarith⟩, h5, by simp only; linarith⟩,
                by simp only; congr 1; ring⟩)
      · exact Or.inr (hst q.1 (abs_lt.2 ⟨by linarith, by linarith⟩) q.2 ⟨h3, not_lt.1 h5⟩).2
  have hWb : Bornology.IsBounded W :=
    by
    obtain ⟨R', hR'⟩ := A.bd
    refine (isBounded_ball (x := (0 : ℂ)) (r := R')).subset fun z hz => ?_
    rw [mem_ball_zero_iff]
    by_contra! h
    linarith [L.lowW A hz, hR' z h]
  refine
    hF.closure_sub L.M (f_cont c n) hWb (C' :=
      (closure (Sec r y t t') ∩ {z | g z ≤ 1 / 2 ^ n}) ∪ closedBall y (ρ / κ) ∪
          closedBall y₃ δ ∪
        (St t ∪ St t'))
      ((((isClosed_closure.inter (isClosed_le A.X.gc continuous_const)).union
                isClosed_closedBall).union
            isClosed_closedBall).union
        ((hStc t).union (hStc t')))
      ?_ fun z hz hzD => ?_
  · rintro z (((h | h) | h) | h | h)
    · exact clos_dom A B h.1 (lt_of_le_of_lt h.2 h12)
    · exact Or.inr (closedBall_subset_ball (div_lt_self B.ρ0 hκ) h)
    · exact Or.inl (Or.inl (hδ h))
    · exact hStd.1 h
    · exact hStd.2 h
  · have hzg := (L.lowW A hz).le
    rcases L.raw A B hz hzD with h | ⟨x, s, hx, hs, hs1, h⟩ |
      ⟨C, c1, c2, c3, c4, x, hx, hx'⟩
    · exact Or.inl (Or.inl (Or.inl ⟨subset_closure (A.sec'_sub (L.Q_sub A B hz h.1)), hzg⟩))
    · obtain ⟨x1, x2⟩ := abs_lt.1 hx
      have y1 : -(η / 2 ^ n) < x / 2 ^ n := by
        rw [← neg_div]
        exact div_lt_div_of_pos_right x1 p
      have y2 : x / 2 ^ n < η / 2 ^ n := div_lt_div_of_pos_right x2 p
      have hs0 : 0 < s / 2 ^ n := div_pos (B.s0.trans hs) p
      have hbox :
        (x / 2 ^ n, s / 2 ^ n) ∈
          Icc (-(η / 2 ^ n)) (η / 2 ^ n) ×ˢ Icc (s₀ / 2 ^ n) (1 / 2 ^ n) :=
        ⟨⟨y1.le, y2.le⟩, div_le_div_of_nonneg_right hs.le p.le,
          div_le_div_of_nonneg_right hs1.le p.le⟩
      simp only [pow_zero, one_mul] at h
      have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
      rcases h with h | h | h | h
      · exact Or.inr (Or.inl ⟨_, hbox, h.symm⟩)
      · exact
          Or.inl
            (Or.inl
              (Or.inl
                ⟨subset_closure
                    (by
                      rw [h]
                      exact A.X.mem_sec A.C.mem A.C.lt h1' ⟨by linarith, by linarith⟩ hs0),
                  hzg⟩))
      · exact
          Or.inl
            (Or.inl
              (Or.inl
                ⟨subset_closure
                    (by
                      rw [h]
                      exact A.X.mem_sec A.C.mem A.C.lt h1' ⟨by linarith, by linarith⟩ hs0),
                  hzg⟩))
      · exact Or.inr (Or.inr ⟨_, hbox, h.symm⟩)
    · rcases hx' with e | e
      · have e : x = y := e
        subst e
        exact
          Or.inl
            (Or.inl (Or.inr (ball_subset_closedBall (iso_exp hκ hexp B.ρ0 hρ c1 hx c3 c4))))
      · have e : x = y₃ := e
        subst e
        exact Or.inl (Or.inr (hiso C c1 hx c3 c4))

end Lv
end MLC.LitRen
