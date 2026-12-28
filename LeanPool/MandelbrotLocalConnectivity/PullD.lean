/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullC

/-! # One level of the chain

Fourth part of the proof of `LitRen.Mil00bS.pull`; see notes-review/Pull-proof.md, 3 and 4. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.StarRot

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℝ} {c y y₃ y₄ : ℂ} {n : ℕ} {t t' ρ s₀ η : ℝ}
  {k i : ℕ} {W U : Set ℂ} {φ ψ : ℂ → ℂ}

/-- the level `k` of the chain: `f^i : W → U`, `f^k(y) ∈ W` -/
structure Lv (r : ℝ → ℝ → ℂ) (g : ℂ → ℝ) (c y : ℂ) (n : ℕ) (t t' ρ s₀ η : ℝ) (k i : ℕ)
    (W U : Set ℂ) (φ ψ : ℂ → ℂ) : Prop where
  ki : k + i = n
  i0 : 0 < i
  M : Mod (f c)^[i] W U φ ψ
  dom : Dom r g y t t' ρ s₀ η ⊆ U
  low : ∀ z ∈ U, g z < 1
  zero : φ 0 = c
  base : (f c)^[k] y ∈ W

/--
the conditions under which a set `T` does not meet the preimage of the thickened part at the level
`k`
-/
structure Cl (r : ℝ → ℝ → ℂ) (c y y₃ : ℂ) (n : ℕ) (t t' ρ s₀ η : ℝ) (k i : ℕ) (T : Set ℂ) :
    Prop where
  ray :
    ∀ x,
      |x| < η →
        ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
          r (2 ^ k * t + x) s ∉ T ∧
            r (2 ^ k * t' - (t' - t) / 2 ^ i + x) s ∉ T ∧
              r (2 ^ k * t + (t' - t) / 2 ^ i + x) s ∉ T ∧ r (2 ^ k * t' + x) s ∉ T
  ball :
    ∀ x,
      x = (f c)^[k] y ∨ x = (f c)^[k] y₃ →
        ∀ C, IsPreconnected C → x ∈ C → MapsTo (f c)^[i] C (ball y ρ) → C ⊆ Tᶜ

lemma f_cont (c : ℂ) (i : ℕ) : Continuous (f c)^[i] := (Pseudo.f_iter_diff c i).continuous

namespace Lv
variable (A : Dat r K g c n y t t' y₃ y₄) (B : Par r g y t t' ρ s₀ η)
  (L : Lv r g c y n t t' ρ s₀ η k i W U φ ψ)
include A L

omit A in
lemma it (x : ℂ) : (f c)^[i] ((f c)^[k] x) = (f c)^[n] x := by
  rw [← Function.iterate_add_apply, add_comm, L.ki]

omit L in
lemma comb_map {β : ℝ} {m : ℤ} (hβ : 2 ^ i * β = t + m) {x s : ℝ} (hs : 0 < s) :
    (f c)^[i] (r (β + x / 2 ^ i) (s / 2 ^ i)) = r (t + x) s := by
  rw [A.X.step_iter _ _ _ (by positivity), mul_add, hβ, mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity), show t + (m : ℝ) + x = t + x + m by ring,
    A.X.add _ _ hs]

lemma ang1 : ∃ m : ℤ, (2 : ℝ) ^ i * (2 ^ k * t) = t + m := by
  obtain ⟨m, hm⟩ := A.C.per; exact ⟨m, by rw [← mul_assoc, Dat.two_pow L.ki, hm]⟩

lemma ang2 : ∃ m : ℤ, (2 : ℝ) ^ i * (2 ^ k * t' - (t' - t) / 2 ^ i) = t + m := by
  obtain ⟨m, hm⟩ := A.C.per';
  exact
    ⟨m, by
      rw [mul_sub, ← mul_assoc, Dat.two_pow L.ki, hm, mul_div_cancel₀ _ (by positivity)];
      ring⟩

include B

lemma combW {β x₀ : ℝ} {m : ℤ} (hβ : 2 ^ i * β = t + m) (h0 : 0 ≤ x₀) (h1 : x₀ ≤ t' - t)
    (hl : Ld r (β + x₀ / 2 ^ i) ((f c)^[k] y)) {q : ℝ × ℝ} (hq : q ∈ Comb (t' - t) s₀ η) :
    r (β + q.1 / 2 ^ i) (q.2 / 2 ^ i) ∈ W :=
  by
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have hE :
    IsPreconnected
      ((fun q : ℝ × ℝ => r (β + q.1 / 2 ^ i) (q.2 / 2 ^ i)) '' Comb (t' - t) s₀ η) :=
    (comb_conn A.ell.1 B.s0 B.s1 B.η0).image _
      (A.X.cont.comp (f := fun q : ℝ × ℝ => (β + q.1 / 2 ^ i, q.2 / 2 ^ i)) (by fun_prop)
        fun q hq => ⟨mem_univ _, div_pos hq.1 p⟩)
  refine L.M.conn (f_cont c i) hE ?_ ?_ ⟨q, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    simp only
    rw [comb_map A hβ hq.1]; exact L.dom (A.comb_dom B hq)
  · obtain ⟨s, h2, h3⟩ :=
      ((hl.eventually (L.M.isOpen.mem_nhds L.base)).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 ^ i by positivity))).exists
    refine ⟨_, ⟨(x₀, 2 ^ i * s), ⟨mul_pos p h3.1, ?_, Or.inl ⟨h0, h1⟩⟩, rfl⟩, ?_⟩
    · have := (lt_div_iff₀ p).1 h3.2; simp only; linarith
    · simp only; rw [mul_div_cancel_left₀ _ p.ne']; exact h2

lemma comb1 {q : ℝ × ℝ} (hq : q ∈ Comb (t' - t) s₀ η) :
    r (2 ^ k * t + q.1 / 2 ^ i) (q.2 / 2 ^ i) ∈ W :=
  by
  obtain ⟨m, hm⟩ := L.ang1 A
  exact
    L.combW A B hm le_rfl A.ell.1.le
      (by rw [zero_div, add_zero]; exact A.X.ld_iter A.C.land k) hq

lemma comb2 {q : ℝ × ℝ} (hq : q ∈ Comb (t' - t) s₀ η) :
    r (2 ^ k * t' - (t' - t) / 2 ^ i + q.1 / 2 ^ i) (q.2 / 2 ^ i) ∈ W :=
  by
  obtain ⟨m, hm⟩ := L.ang2 A
  exact
    L.combW A B hm A.ell.1.le le_rfl (by rw [sub_add_cancel]; exact A.X.ld_iter A.C.land' k)
      hq

omit A in
lemma memU : y ∈ U := L.dom (Or.inr (mem_ball_self B.ρ0))

omit A in
/-- landing points of rays in `W` over `y` -/
lemma mem_land {θ : ℝ} {x : ℂ} (hl : Ld r θ x) (hx : (f c)^[i] x = y)
    (h : ∀ s, 0 < s → s < 1 → r θ (s / 2 ^ i) ∈ W) : x ∈ W :=
  by
  have p : (0 : ℝ) < 2 ^ i := by positivity
  refine L.M.closed (f_cont c i) (mem_closure_of_tendsto hl ?_) (hx ▸ L.memU B)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 ^ i by positivity)] with s hs
  have := h (2 ^ i * s) (mul_pos p hs.1) (by have := (lt_div_iff₀ p).1 hs.2; linarith)
  rwa [mul_div_cancel_left₀ _ p.ne'] at this

lemma mem₃ : (f c)^[k] y₃ ∈ W :=
  L.mem_land B (A.ld₃ L.ki) (by rw [L.it, A.map₃]) fun s h0 h1 =>
    L.comb1 A B (q := (t' - t, s)) ⟨h0, h1, Or.inl ⟨A.ell.1.le, le_rfl⟩⟩

lemma mem₄ : (f c)^[k] y₄ ∈ W :=
  L.mem_land B (A.ld₄ L.ki) (by rw [L.it, A.map₄]) fun s h0 h1 => by
    have := L.comb2 A B (q := (0, s)) ⟨h0, h1, Or.inl ⟨le_rfl, A.ell.1.le⟩⟩
    simpa using this

lemma pre_y {x : ℂ} (hx : x ∈ W) (h : (f c)^[i] x = y) :
    x = (f c)^[k] y ∨ x = (f c)^[k] y₃ :=
  L.M.three L.base (L.mem₃ A B) hx (A.ne₃ L.ki L.i0).symm
    (by rw [L.it, L.it, A.C.fix, A.map₃]) (by rw [L.it, A.C.fix, h])

/-- **The two new rays land together.** -/
lemma eq₃₄ : (f c)^[k] y₄ = (f c)^[k] y₃ :=
  (L.pre_y A B (L.mem₄ A B) (by rw [L.it, A.map₄])).resolve_left (A.ne₄ L.ki L.i0)

/-- the points of `W` over the rays of the thickened sector -/
lemma pre_ray {z : ℂ} (hz : z ∈ W) {q : ℝ × ℝ} (hq : q ∈ Comb (t' - t) s₀ η)
    (h : (f c)^[i] z = r (t + q.1) q.2) :
    z = r (2 ^ k * t + q.1 / 2 ^ i) (q.2 / 2 ^ i) ∨
      z = r (2 ^ k * t' - (t' - t) / 2 ^ i + q.1 / 2 ^ i) (q.2 / 2 ^ i) :=
  by
  obtain ⟨m, hm⟩ := L.ang1 A; obtain ⟨m', hm'⟩ := L.ang2 A
  have hs : 0 < q.2 / 2 ^ i := div_pos hq.1 (by positivity)
  refine
    L.M.three (L.comb1 A B hq) (L.comb2 A B hq) hz (fun e => ?_)
      (by rw [comb_map A hm hq.1, comb_map A hm' hq.1]) (by rw [h, comb_map A hm hq.1])
  obtain ⟨-, j, hj⟩ := (A.X.inj _ _ _ _ hs hs).1 e
  exact A.ne_ang L.ki L.i0 j (by linarith)

/--
a point of `W` over the thickened sector: over the sector, or on the thin sectors, or in a small
set about `f^k(y)` or `f^k(y₃)`
-/
lemma raw {z : ℂ} (hz : z ∈ W) (h : (f c)^[i] z ∈ Dom r g y t t' ρ s₀ η) :
    ((f c)^[i] z ∈ Sec r y t t' ∧ g ((f c)^[i] z) < 1) ∨
      (∃ x s,
          |x| < η ∧
            s₀ < s ∧
              s < 1 ∧
                (z = r (2 ^ k * t + x / 2 ^ i) (s / 2 ^ i) ∨
                  z = r (2 ^ k * t' - (t' - t) / 2 ^ i + x / 2 ^ i) (s / 2 ^ i) ∨
                    z = r (2 ^ k * t + (t' - t) / 2 ^ i + x / 2 ^ i) (s / 2 ^ i) ∨
                      z = r (2 ^ k * t' + x / 2 ^ i) (s / 2 ^ i))) ∨
        ∃ C,
          IsPreconnected C ∧
            C ⊆ W ∧
              MapsTo (f c)^[i] C (ball y ρ) ∧
                z ∈ C ∧ ∃ x ∈ C, x = (f c)^[k] y ∨ x = (f c)^[k] y₃ :=
  by
  rcases h with (h | ⟨q, hq, h⟩) | h
  · exact Or.inl h
  · have hq' : q ∈ Comb (t' - t) s₀ η := ⟨B.s0.trans hq.2.1, hq.2.2, Or.inr ⟨hq.2.1, hq.1⟩⟩
    simp only at h
    have h1 := L.pre_ray A B hz hq' h.symm
    have hη := B.η0
    by_cases h2 : 0 < q.1
    · by_cases h3 : q.1 < t' - t
      · left; rw [← h]
        exact
          ⟨A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one])
              ⟨by linarith, by linarith⟩ hq'.1,
            by rw [A.X.gr _ _ hq'.1]; exact hq'.2.1⟩
      · refine
          Or.inr
            (Or.inl
              ⟨q.1 - (t' - t), q.2, by rw [abs_of_nonneg (by linarith)]; linarith [hq.1.2],
                hq.2.1, hq.2.2, ?_⟩)
        rw [show
            2 ^ k * t + (t' - t) / 2 ^ i + (q.1 - (t' - t)) / 2 ^ i =
              2 ^ k * t + q.1 / 2 ^ i
            by ring,
          show
            2 ^ k * t' + (q.1 - (t' - t)) / 2 ^ i =
              2 ^ k * t' - (t' - t) / 2 ^ i + q.1 / 2 ^ i
            by ring]
        exact Or.inr (Or.inr h1)
    · refine
        Or.inr
          (Or.inl
            ⟨q.1, q.2, by rw [abs_of_nonpos (by linarith)]; linarith [hq.1.1], hq.2.1,
              hq.2.2, ?_⟩)
      rcases h1 with h1 | h1; exacts [Or.inl h1, Or.inr (Or.inl h1)]
  · obtain ⟨C, c1, c2, c3, c4, x, hx, hx'⟩ :=
      L.M.onto isOpen_ball (convex_ball y ρ).isPreconnected (fun w hw => L.dom (Or.inr hw))
        hz h (mem_ball_self B.ρ0)
    exact Or.inr (Or.inr ⟨C, c1, c2, c3, c4, x, hx, L.pre_y A B (c2 hx) hx'⟩)

omit B in
lemma lowW {z : ℂ} (hz : z ∈ W) : g z < 1 / 2 ^ i := by
  have h1 := L.low _ (L.M.maps hz)
  rw [A.g_iter] at h1
  rw [lt_div_iff₀ (by positivity)]; linarith

omit B in
/-- the part of `W` over the sector is connected -/
lemma Q_conn : IsPreconnected (W ∩ (f c)^[i] ⁻¹' {z | z ∈ Sec r y t t' ∧ g z < 1}) :=
  L.M.pre_conn (A.secO.inter (isOpen_lt A.X.gc continuous_const)) A.sec_low
    (fun z hz => L.dom (Or.inl (Or.inl hz)))
    (by rw [L.zero]; exact ⟨A.C.crit, by rw [A.X.gK _ A.cK]; exact one_pos⟩)

/-- the box near `2^k t` is in it -/
lemma Q_box {x s : ℝ} (h0 : 0 < x) (h1 : x < t' - t) (h2 : 0 < s) (h3 : s < 1) :
    r (2 ^ k * t + x / 2 ^ i) (s / 2 ^ i) ∈
      W ∩ (f c)^[i] ⁻¹' {z | z ∈ Sec r y t t' ∧ g z < 1} :=
  by
  obtain ⟨m, hm⟩ := L.ang1 A
  refine ⟨L.comb1 A B (q := (x, s)) ⟨h2, h3, Or.inl ⟨h0.le, h1.le⟩⟩, ?_⟩
  rw [mem_preimage, comb_map A hm h2]
  exact
    ⟨A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one])
        ⟨by linarith, by linarith⟩ h2,
      by rw [A.X.gr _ _ h2]; exact h3⟩

/-- at the levels `0 < k` it does not meet the sector -/
lemma Q_off (hk : 0 < k) {z : ℂ} (hz : z ∈ W)
    (h : (f c)^[i] z ∈ Sec r y t t' ∧ g ((f c)^[i] z) < 1) : z ∉ Sec r y t t' := fun h1 =>
  by
  have hS : ∀ w, w ∈ ry r y t ∪ ry r y t' → (f c)^[i] w ∉ Sec r y t t' :=
    by
    rintro w (hw | hw)
    · exact
        disjoint_left.1 (A.X.orbit_ry A.hJ A.C i (A.X.ld_iter A.C.land i)) (A.X.map_ry i hw)
    · exact
        disjoint_left.1 (A.X.orbit_ry A.hJ A.C i (A.X.ld_iter A.C.land' i))
          (A.X.map_ry i hw)
  have h2 :=
    comp_sub
      (A.X.avoid A.C.mem (by linarith [A.C.pos, A.C.lt_one])
        ⟨by linarith [A.C.lt], by linarith [A.C.lt]⟩ one_pos)
      (L.Q_conn A) (fun w hw hw' => hS w hw' hw.2.1) ⟨hz, h⟩ h1
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have hl := A.ell.1
  exact
    A.off₃ L.ki hk L.i0 (x := (t' - t) / 2 / 2 ^ i) (s := 1 / 2 / 2 ^ i) (by positivity)
      (by gcongr; linarith) (by positivity)
      (h2
        (L.Q_box A B (x := (t' - t) / 2) (s := 1 / 2) (by linarith) (by linarith)
          (by norm_num) (by norm_num)))

/-- **A connected set that satisfies `Cl` and reaches the potential `1` does not meet `W`.**
-/
theorem avoid {N : Set ℂ} {R : ℝ} (hF : Fill (Dom r g y t t' ρ s₀ η) N y R)
    (hU : U = Fil N y) {T : Set ℂ} (hT : IsPreconnected T) (hT1 : ∃ z ∈ T, 1 ≤ g z)
    (hC : Cl r c y y₃ n t t' ρ s₀ η k i T)
    (hQ : ∀ z ∈ T, z ∈ W → ¬((f c)^[i] z ∈ Sec r y t t' ∧ g ((f c)^[i] z) < 1)) :
    ∀ z ∈ T, z ∉ W := by
  subst hU
  intro z hz hzW
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have h1 :=
    hF.stay L.M (f_cont c i) hT
      (fun w hw hwW hwD =>
        by
        rcases L.raw A B hwW hwD with h | ⟨x, s, hx, hs, hs1, h⟩ |
          ⟨C, c1, c2, c3, c4, x, hx, hx'⟩
        · exact hQ w hw hwW h
        · have h2 : |x / 2 ^ i| < η := by rw [abs_div, abs_of_pos p]; exact
          (div_le_self (abs_nonneg _) p1).trans_lt hx
          have h3 : s / 2 ^ i ∈ Icc (s₀ / 2 ^ n) 1 :=
            by
            refine ⟨?_, (div_le_self (by linarith [B.s0]) p1).trans hs1.le⟩
            have h4 : (2 : ℝ) ^ i ≤ 2 ^ n :=
              pow_le_pow_right₀ one_le_two (by have := L.ki; omega)
            exact (div_le_div_of_nonneg_left B.s0.le p h4).trans (by gcongr)
          obtain ⟨a1, a2, a3, a4⟩ := hC.ray _ h2 _ h3
          rcases h with rfl | rfl | rfl | rfl
          exacts [a1 hw, a2 hw, a3 hw, a4 hw]
        · exact hC.ball x hx' C c1 hx c3 c4 hw)
      hz hzW
  obtain ⟨w, hw, hw1⟩ := hT1
  have h2 := L.lowW A (h1 hw)
  have h3 : 1 / (2 : ℝ) ^ i ≤ 1 := by rw [div_le_one p]; exact p1
  linarith

end Lv

/-! ## The parameters -/

namespace Dat
variable (A : Dat r K g c n y t t' y₃ y₄)
include A

omit A in
/-- the condition `Cl` holds for small parameters -/
lemma cl_ball {T : Set ℂ} (hT : IsClosed T) (h1 : (f c)^[k] y ∉ T) (h3 : (f c)^[k] y₃ ∉ T) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ x,
        x = (f c)^[k] y ∨ x = (f c)^[k] y₃ →
          ∀ C, IsPreconnected C → x ∈ C → MapsTo (f c)^[i] C (ball y ρ) → C ⊆ Tᶜ :=
  by
  have hc := (Pseudo.f_iter_diff c i).continuous
  have hf := RayL.finite_pre c i (finite_singleton y)
  filter_upwards [iso hc hf (hT.isOpen_compl.mem_nhds h1),
    iso hc hf (hT.isOpen_compl.mem_nhds h3)] with ρ e1 e2 x hx
  rcases hx with rfl | rfl
  exacts [e1, e2]

lemma cl_ray (hs₀ : 0 < s₀) {T : Set ℂ} (hT : IsClosed T)
    (h :
      ∀ s,
        0 < s →
          r (2 ^ k * t) s ∉ T ∧
            r (2 ^ k * t' - (t' - t) / 2 ^ i) s ∉ T ∧
              r (2 ^ k * t + (t' - t) / 2 ^ i) s ∉ T ∧ r (2 ^ k * t') s ∉ T) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ x,
        |x| < η →
          ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
            r (2 ^ k * t + x) s ∉ T ∧
              r (2 ^ k * t' - (t' - t) / 2 ^ i + x) s ∉ T ∧
                r (2 ^ k * t + (t' - t) / 2 ^ i + x) s ∉ T ∧ r (2 ^ k * t' + x) s ∉ T :=
  by
  have p : 0 < s₀ / 2 ^ n := by positivity
  have hO := hT.isOpen_compl
  have q : ∀ s ∈ Icc (s₀ / 2 ^ n) 1, 0 < s := fun s hs => p.trans_le hs.1
  filter_upwards [tube A.X.toEx hO p fun s hs => (h s (q s hs)).1,
    tube A.X.toEx hO p fun s hs => (h s (q s hs)).2.1,
    tube A.X.toEx hO p fun s hs => (h s (q s hs)).2.2.1,
    tube A.X.toEx hO p fun s hs => (h s (q s hs)).2.2.2] with η e1 e2 e3 e4 x hx s hs
  exact ⟨e1 x hx s hs, e2 x hx s hs, e3 x hx s hs, e4 x hx s hs⟩

/-- a compact connected set in the sector is admissible at the levels `0 < k` -/
lemma sec_T (hki : k + i = n) (hk : 0 < k) (hi : 0 < i) {T : Set ℂ}
    (hT : T ⊆ Sec r y t t') :
    ((f c)^[k] y ∉ T ∧ (f c)^[k] y₃ ∉ T) ∧
      ∀ s,
        0 < s →
          r (2 ^ k * t) s ∉ T ∧
            r (2 ^ k * t' - (t' - t) / 2 ^ i) s ∉ T ∧
              r (2 ^ k * t + (t' - t) / 2 ^ i) s ∉ T ∧ r (2 ^ k * t') s ∉ T :=
  by
  have h1 := disjoint_left.1 (A.X.orbit_ry A.hJ A.C k (A.X.ld_iter A.C.land k))
  have h2 := disjoint_left.1 (A.X.orbit_ry A.hJ A.C k (A.X.ld_iter A.C.land' k))
  obtain ⟨h3, -⟩ := A.small hi
  refine
    ⟨⟨fun h => h1 (Or.inl rfl) (hT h), fun h =>
        A.off_land (A.ld₃ hki) (fun s hs => A.off₃ hki hk hi h3 le_rfl hs) (hT h)⟩,
      fun s hs =>
      ⟨fun h => h1 (Or.inr ⟨s, hs, rfl⟩) (hT h), fun h =>
        A.off₄ hki hk hi h3 le_rfl hs (hT h), fun h => A.off₃ hki hk hi h3 le_rfl hs (hT h),
        fun h => h2 (Or.inr ⟨s, hs, rfl⟩) (hT h)⟩⟩

end Dat
end MLC.LitRen
