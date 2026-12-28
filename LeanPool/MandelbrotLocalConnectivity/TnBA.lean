/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullF

/-! # The tuning data, package B, I: the quadratic-like map at a sector with weak expansion

Paper proof: `notes-review/TunPackages-proof.md`, B4. The proof of `LitRen.Dat.pull` uses that `y`
repels only for the disk about `y` in the thickened sector. It is enough that the points near `y`
**outside the sector** move away from `y`:
* `comp_weak`: `closure W ⊆ U`; `small_weak`: the small filled Julia set;
* **`pull_weak`**: `Dat.pull` with this weaker hypothesis. It holds at a parabolic point with one
  petal, if this petal is in the sector. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.StarRot MLC.LitRen

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℝ} {c y y₃ y₄ : ℂ} {n : ℕ} {t t' ρ s₀ η : ℝ}
  {W N : Set ℂ} {φ ψ : ℂ → ℂ} {R : ℝ}

/-- the points outside the sector, at the distance at most `ρ₁` from `y`, move away from `y`
-/
def Away (r : ℝ → ℝ → ℂ) (c y : ℂ) (n : ℕ) (t t' ρ₁ : ℝ) : Prop :=
  ∀ z, ‖z - y‖ ≤ ρ₁ → z ≠ y → z ∉ Sec r y t t' → ‖z - y‖ < ‖(f c)^[n] z - y‖

section
variable (A : Dat r K g c n y t t' y₃ y₃) (B : Par r g y t t' ρ s₀ η)
  (L : Lv r g c y n t t' ρ s₀ η 0 n W (Fil N y) φ ψ)
include A B L

/-- **The small filled Julia set.** -/
theorem small_weak {ρ₁ : ℝ} (hexp : Away r c y n t t' ρ₁) (hout : ∀ z ∈ W, z ∈ K → z ∉ closure
    (Sec r y t t') → ‖z - y‖ ≤ ρ₁) :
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
      -- the distance to `y` grows by a fixed amount
      set x : ℕ → ℂ := fun j => ((f c)^[n])^[j + 1] w with hx
      have hxs : ∀ j, x (j + 1) = (f c)^[n] (x j) := fun j => Function.iterate_succ_apply' _ _ _
      have hxy : ∀ j, x j ≠ y := fun j h => out j (by
        rw [show ((f c)^[n])^[j + 1] w = y from h]
        exact closure_mono A.sec'_sub A.y_clos.1)
      have hxS : ∀ j, x j ∉ Sec r y t t' := fun j h => out j (subset_closure h)
      have hxρ : ∀ j, ‖x j - y‖ ≤ ρ₁ := fun j => hout _ (hw (j + 1)) (hKi w hwK _) (out j)
      set E : Set ℂ := (closedBall y ρ₁ ∩ {z | ‖x 0 - y‖ ≤ ‖z - y‖}) ∩ (Sec r y t t')ᶜ with hE
      have hEc : IsCompact E := ((isCompact_closedBall y ρ₁).inter_right (isClosed_le
          continuous_const (by fun_prop))).inter_right A.secO.isClosed_compl
      have h0 : 0 < ‖x 0 - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hxy 0))
      obtain ⟨v, hv, hmin⟩ := hEc.exists_isMinOn ⟨x 0, ⟨mem_closedBall_iff_norm.2 (hxρ 0),
          le_refl ‖x 0 - y‖⟩, hxS 0⟩ (f := fun z => ‖(f c)^[n] z - y‖ - ‖z - y‖)
        ((((f_cont c n).sub continuous_const).norm.sub (continuous_id.sub
            continuous_const).norm).continuousOn)
      set d := ‖(f c)^[n] v - y‖ - ‖v - y‖ with hd
      have hd0 : 0 < d := sub_pos.2 (hexp v (mem_closedBall_iff_norm.1 hv.1.1)
          (fun h => by have := hv.1.2; rw [mem_ofPred_eq, h, sub_self,
          norm_zero] at this; linarith) hv.2)
      have grow : ∀ j : ℕ, ‖x 0 - y‖ + j * d ≤ ‖x j - y‖ := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 : ‖x 0 - y‖ ≤ ‖x j - y‖ := by
            have h3 : 0 ≤ (j : ℝ) * d := by positivity
            linarith
          have h2 : d ≤ ‖(f c)^[n] (x j) - y‖ - ‖x j - y‖ := isMinOn_iff.1 hmin (x j)
              ⟨⟨mem_closedBall_iff_norm.2 (hxρ j), h1⟩, hxS j⟩
          rw [hxs]; push_cast; linarith
      obtain ⟨j, hj⟩ := exists_nat_gt (ρ₁ / d)
      rw [div_lt_iff₀ hd0] at hj
      linarith [grow j, hxρ j]
    exact fun j => key _ (hKi z hzK j) fun l => by rw [← Function.iterate_add_apply]; exact hz _
  · rintro ⟨hzK, hz⟩ j
    exact L.clos_W A B (hz j) (hKi z hzK j)

/-- **`W` is relatively compact in `U`.** -/
theorem comp_weak (hF : Fill (Dom r g y t t' ρ s₀ η) N y R) {ρ₁ δ : ℝ}
    (hexp : Away r c y n t t' ρ₁)
    (hiso₀ :
      ∀ C, IsPreconnected C → y ∈ C → MapsTo (f c)^[n] C (ball y ρ) → C ⊆ closedBall y ρ₁)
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
  set E : Set ℂ := (closedBall y ρ₁ ∩ {z | ‖(f c)^[n] z - y‖ ≤ ρ}) ∩ (Sec r y t t')ᶜ with hE
  have hEc : IsClosed E :=
    (isClosed_closedBall.inter
          (isClosed_le ((f_cont c n).sub continuous_const).norm continuous_const)).inter
      A.secO.isClosed_compl
  refine
    hF.closure_sub L.M (f_cont c n) hWb (C' :=
      (closure (Sec r y t t') ∩ {z | g z ≤ 1 / 2 ^ n}) ∪ E ∪ closedBall y₃ δ ∪
        (St t ∪ St t'))
      ((((isClosed_closure.inter (isClosed_le A.X.gc continuous_const)).union hEc).union
            isClosed_closedBall).union
        ((hStc t).union (hStc t')))
      ?_ fun z hz hzD => ?_
  · rintro z (((h | h) | h) | h | h)
    · exact Lv.clos_dom A B h.1 (lt_of_le_of_lt h.2 h12)
    · refine Or.inr (mem_ball_iff_norm.2 ?_)
      by_cases e : z = y
      · rw [e, sub_self, norm_zero]; exact B.ρ0
      · exact (hexp z (mem_closedBall_iff_norm.1 h.1.1) e h.2).trans_le h.1.2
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
        by_cases hzS : z ∈ Sec r x t t'
        · exact Or.inl (Or.inl (Or.inl ⟨subset_closure hzS, hzg⟩))
        · exact
            Or.inl
              (Or.inl
                (Or.inr ⟨⟨hiso₀ C c1 hx c3 c4, (mem_ball_iff_norm.1 (c3 c4)).le⟩, hzS⟩))
      · have e : x = y₃ := e
        subst e
        exact Or.inl (Or.inr (hiso C c1 hx c3 c4))

end

/-- **`Dat.pull` with weak expansion.** The proof is that of `Dat.pull`; only the estimates near
`y` are different. -/
theorem pull_weak (A : Dat r K g c n y t t' y₃ y₄) (hRM : Ident.RiemannMapping) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hexp : Away r c y n t t' ρ₁) :
    y₄ = y₃ ∧ MapsTo (f c)^[n] (Sec' r n y y₃ t t') (Sec r y t t') ∧ ∃ (U' U : Set ℂ) (e : ℂ),
        QE (f c)^[n] U' U e ∧ (f c)^[n] e = c ∧ closure (Sec r y t t') ∩ K ⊆ U ∧
      Kf (f c)^[n] U' = {z | z ∈ K ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' r n y y₃ t
          t')} := by
  have hn := A.C.hn
  have hlt := A.C.lt
  have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
  -- the landing points in the sector
  have hs3 : ∀ s, 0 < s → r (t + (t' - t) / 2 ^ n) s ∈ Sec r y t t' ∧ r (t' - (t' - t)
      / 2 ^ n) s ∈ Sec r y t t' := fun s hs => by
    obtain ⟨a1, a2⟩ := A.small hn
    exact ⟨A.X.mem_sec A.C.mem hlt h1' ⟨by linarith, by linarith⟩ hs, A.X.mem_sec A.C.mem hlt
        h1' ⟨by linarith, by linarith⟩ hs⟩
  have hne3 : y₃ ≠ y := A.ne₃ (k := 0) (zero_add n) hn
  have h3S : y₃ ∈ Sec r y t t' := by
    by_contra hcon
    have h2 := mem_connectedComponentIn (F := (ry r y t ∪ ry r y t')ᶜ) (x := y₃)
        (by rintro (h | h) <;> exact hne3 (A.X.mem_K_ry (A.land_K A.l₃) h))
    have h4 := ((A.X.ry_closed A.C.land).union (A.X.ry_closed
        A.C.land')).isOpen_compl.connectedComponentIn (x := y₃)
    obtain ⟨s, h5, h6⟩ := ((A.l₃.eventually (h4.mem_nhds h2)).and self_mem_nhdsWithin).exists
    exact hcon (comp_sub (A.X.avoid A.C.mem h1' ⟨by linarith, by linarith⟩ one_pos)
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h5 (hs3 s h6).1 h2)
  have hSo : IsOpen {z | z ∈ Sec r y t t' ∧ g z < 1} := A.secO.inter (isOpen_lt A.X.gc
      continuous_const)
  obtain ⟨δ, hδ, hδS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hSo.mem_nhds ⟨h3S,
      by rw [A.X.gK _ (A.land_K A.l₃)]; exact one_pos⟩)
  -- the compact sets
  obtain ⟨T, T1, T2, T3, T4, T5⟩ := arc A.secO isPreconnected_connectedComponentIn A.C.crit
      (A.X.mem_sec A.C.mem hlt h1' (θ := (t + t') / 2) ⟨by linarith, by linarith⟩ one_pos)
  obtain ⟨𝒯, f1, f2, f3⟩ := A.outer hρ₁
  have l0 : ∀ S ∈ 𝒯, ((f c)^[0] y ∉ S ∧ (f c)^[0] y₃ ∉ S) ∧ ∀ s, 0 < s → r (2 ^ 0 * t)
      s ∉ S ∧ r (2 ^ 0 * t' - (t' - t) / 2 ^ n) s ∉ S ∧ r (2 ^ 0 * t + (t' - t) / 2 ^ n)
      s ∉ S ∧ r (2 ^ 0 * t') s ∉ S := fun S hS => by
    obtain ⟨-, -, -, d1, d2⟩ := f2 S hS
    rw [disjoint_right] at d1 d2
    simp only [pow_zero, one_mul]
    exact ⟨⟨d2 (Or.inl (Or.inl rfl)), d1 h3S⟩, fun s hs => ⟨d2 (Or.inl (Or.inr ⟨s, hs, rfl⟩)),
        d1 (hs3 s hs).2, d1 (hs3 s hs).1, d2 (Or.inr (Or.inr ⟨s, hs, rfl⟩))⟩⟩
  -- the radius
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ∈ Ioo 0 n, ∀ x, x = (f c)^[k] y ∨ x = (f c)^[k]
      y₃ → ∀ C, IsPreconnected C → x ∈ C → MapsTo (f c)^[n - k] C (ball y ρ) → C ⊆ Tᶜ :=
    (eventually_all_finite (finite_Ioo 0 n)).2 fun k hk => by
      obtain ⟨⟨a1, a2⟩, -⟩ := A.sec_T (k := k) (i := n - k) (by have := hk.2; omega)
          hk.1 (by have := hk.2; omega) T3
      exact Dat.cl_ball T1.isClosed a1 a2
  have e2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ S ∈ 𝒯, ∀ x, x = (f c)^[0] y ∨ x = (f c)^[0] y₃ → ∀ C,
      IsPreconnected C → x ∈ C → MapsTo (f c)^[n] C (ball y ρ) → C ⊆ Sᶜ :=
    (eventually_all_finite f1).2 fun S hS => Dat.cl_ball (f2 S hS).1 (l0 S hS).1.1 (l0 S hS).1.2
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ C, IsPreconnected C → y₃ ∈ C → MapsTo (f c)^[n]
      C (ball y ρ) → C ⊆ closedBall y₃ δ :=
    iso (f_cont c n) (RayL.finite_pre c n (finite_singleton y)) (closedBall_mem_nhds y₃ hδ)
  have e4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ C, IsPreconnected C → y ∈ C → MapsTo (f c)^[n]
      C (ball y ρ) → C ⊆ closedBall y ρ₁ :=
    iso (f_cont c n) (RayL.finite_pre c n (finite_singleton y)) (closedBall_mem_nhds y hρ₁)
  obtain ⟨ρ₂, hρ₂, hlow⟩ := Metric.isOpen_iff.1 (isOpen_lt A.X.gc (continuous_const (y :=
      (1 : ℝ)))) y (by rw [mem_ofPred_eq, A.X.gK _ A.C.mem]; exact one_pos)
  have e5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ρ₂ := Ioo_mem_nhdsGT hρ₂
  obtain ⟨ρ, ⟨hρ0, hρm⟩, g1, g2, g3, g4⟩ := (e5.and (e1.and (e2.and (e3.and e4)))).exists
  -- the potential
  have hb : ball y ρ ∈ 𝓝 y := ball_mem_nhds y hρ0
  obtain ⟨σ, hσ, q1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((A.C.land.eventually hb).and
      (A.C.land'.eventually hb))
  have hσ : 0 < σ := hσ
  set s₀ := min (σ / 2) (1 / 2) with hs₀
  have s0 : 0 < s₀ := lt_min (by linarith) (by norm_num)
  have s1 : s₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have s2 : s₀ < σ := (min_le_left _ _).trans_lt (by linarith)
  have hray : ∀ s, 0 < s → s ≤ s₀ → r t s ∈ ball y ρ ∧ r t' s ∈ ball y ρ := fun s h1 h2 => q1
      ⟨h1, h2.trans_lt s2⟩
  -- the width
  have p : 0 < s₀ / 2 ^ n := by positivity
  have w1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Ioo 0 n, ∀ x, |x| < η → ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
      r (2 ^ k * t + x) s ∉ T ∧ r (2 ^ k * t' - (t' - t) / 2 ^ (n - k) + x) s ∉ T ∧ r (2 ^ k *
      t + (t' - t) / 2 ^ (n - k) + x) s ∉ T ∧ r (2 ^ k * t' + x) s ∉ T :=
    (eventually_all_finite (finite_Ioo 0 n)).2 fun k hk =>
      A.cl_ray s0 T1.isClosed (A.sec_T (k := k) (i := n - k) (by have := hk.2; omega)
          hk.1 (by have := hk.2; omega) T3).2
  have w2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ S ∈ 𝒯, ∀ x, |x| < η → ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
      r (2 ^ 0 * t + x) s ∉ S ∧ r (2 ^ 0 * t' - (t' - t) / 2 ^ n + x) s ∉ S ∧ r (2 ^ 0 * t +
      (t' - t) / 2 ^ n + x) s ∉ S ∧ r (2 ^ 0 * t' + x) s ∉ S :=
    (eventually_all_finite f1).2 fun S hS => A.cl_ray s0 (f2 S hS).1 (l0 S hS).2
  have w3 := tube A.X.toEx isOpen_ball p (b := s₀) fun s hs => (hray s (p.trans_le hs.1) hs.2).1
  have w4 := tube A.X.toEx isOpen_ball p (b := s₀) fun s hs => (hray s (p.trans_le hs.1) hs.2).2
  have w5 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 (t' - t) := Ioo_mem_nhdsGT A.ell.1
  obtain ⟨η, v1, v2, v3, v4, v5⟩ := (w1.and (w2.and (w3.and (w4.and w5)))).exists
  have B : Par r g y t t' ρ s₀ η := ⟨hρ0, s0, s1, v5.1, v5.2, fun z hz => hlow
      (ball_subset_ball hρm.le hz), hray⟩
  -- the chain
  obtain ⟨N, R, hF, hN⟩ := A.dom_fill B
  obtain ⟨W, φ, ψ, L⟩ := A.chain B hRM hF hN T2 T3 T4 ⟨_, T5, (A.X.gr _ _ one_pos).ge⟩
      fun k i hki hk hi => by
    obtain rfl : i = n - k := by omega
    exact ⟨v1 k ⟨hk, by omega⟩, g1 k ⟨hk, by omega⟩⟩
  have h34 : y₄ = y₃ := L.eq₃₄ A B
  subst h34
  refine ⟨rfl, L.maps A B, W, Fil N y, ψ 0, ⟨⟨ψ, φ, L.M.src, ?_, L.M.eq⟩, ?_, ?_⟩, ?_, ?_,
      small_weak A B L hexp fun z hzW hzK hz => ?_⟩
  · have h1 := L.M.eq 0 (mem_ball_self one_pos)
    rw [zero_pow two_ne_zero] at h1; rw [h1]; exact L.M.tgt
  · have h1 := comp_weak A B L hF hexp g4 hδS g3 fun x hx s hs => ⟨v3 x hx s hs, v4 x hx s hs⟩
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure ((isBounded_ball (x :=
        (0 : ℂ)) (r := R)).subset fun z hz => mem_ball_zero_iff.2 (hF.bdd (h1 hz)))
  · exact comp_weak A B L hF hexp g4 hδS g3 fun x hx s hs => ⟨v3 x hx s hs, v4 x hx s hs⟩
  · have h1 := L.M.eq 0 (mem_ball_self one_pos)
    rw [zero_pow two_ne_zero, L.zero] at h1; exact h1
  · rintro z ⟨h1, h2⟩
    exact L.dom (Lv.clos_dom A B h1 (by rw [A.X.gK _ h2]; exact one_pos))
  · by_contra! hcon
    obtain ⟨S, hS, hzS⟩ := f3 z hzK hz fun h => by rw [mem_ball_iff_norm] at h; linarith
    obtain ⟨b1, b2, b3, b4, b5⟩ := f2 S hS
    exact L.avoid A B hF rfl b2 b3 ⟨v2 S hS, g2 S hS⟩ (fun w hw hwW h => disjoint_left.1 b4 hw
        (A.sec'_sub (L.Q_sub A B hwW h.1))) z hzS hzW

end MLC.Tn
