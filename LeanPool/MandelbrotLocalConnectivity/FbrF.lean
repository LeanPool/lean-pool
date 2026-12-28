/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrE
public import LeanPool.MandelbrotLocalConnectivity.PullF
public import LeanPool.MandelbrotLocalConnectivity.LitRenG
public import LeanPool.MandelbrotLocalConnectivity.FbrD

/-! # The special point

notes-review/Fibers-proof.md, Section 6. `N` is a connected set of parameters in the wake of a
level `t, t'` of period `n`, and the critical orbit is in the small filled Julia set of this level
for one parameter of `N`, but not for all. Then (`special`) for some `y ∈ N` there is a time `m`
with
`F^m(y) = y'`, `F^i(y) ∈ Sec'` for `i < m`, where `F = f_y^n` and `y'` is the second landing point
of the level.
`pull_ray`: a ray at `f^k(w)` can be pulled back to a ray at `w`. -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.WakeD MLC.MilS
open MLC.Crossing (rayG cut ExtMap)
open MLC.Pseudo (Lands graph)
open MLC.Prim (fill)
open MLC.Fib (PLands Portrait Copies copyM RFiber Sep IsRat piece four mid)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}
  {c r x y w z l y' α : ℂ} {n p q : ℕ} {s s' t t' θ : ℝ} {u v : List T.P}

/-! ### Rays at a preimage -/

lemma pull1 (I : Itf Φ Y R) (hx : x ∈ M) {b : ℝ} (h : Lands R x b (f x w)) :
    ∃ θ, (∃ m : ℤ, 2 * θ = b + m) ∧ Lands R x θ w :=
  by
  have X := I.dyn hx
  obtain ⟨z, h1, h2⟩ :=
    lands_pull I.boe (def_conn I.boe (Gr_eq_zero hx) (b / 2)) (l := 1) (x := f x w)
      (by rw [show (2 : ℝ) ^ 1 * (b / 2) = b by ring]; exact (lands_M I.boe I.eq hx).2 h)
  have h1 := (lands_M I.boe I.eq hx).1 h1
  rcases CoverFacts.f_eq_iff.1 (show f x z = f x w from h2) with rfl | rfl
  · exact ⟨b / 2, ⟨0, by push_cast; ring⟩, h1⟩
  · refine ⟨b / 2 + 1 / 2, ⟨1, by push_cast; ring⟩, ?_⟩
    have := X.ld_neg h1
    rwa [neg_neg] at this

/-- a ray at `f^k(w)` can be pulled back to a ray at `w` -/
lemma pull_ray (I : Itf Φ Y R) (hx : x ∈ M) (k : ℕ) :
    ∀ {w : ℂ} {b : ℝ},
      Lands R x b ((f x)^[k] w) → ∃ θ, (∃ m : ℤ, 2 ^ k * θ = b + m) ∧ Lands R x θ w :=
  by
  induction k with
  | zero => exact fun {w b} h => ⟨b, ⟨0, by simp⟩, h⟩
  | succ k ih =>
    intro w b h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨θ, ⟨m, hm⟩, h1⟩ := ih h
    obtain ⟨θ', ⟨m', hm'⟩, h2⟩ := pull1 I hx h1
    exact ⟨θ', ⟨m + 2 ^ k * m', by
          push_cast
          rw [pow_succ]
          linear_combination (2 : ℝ) ^ k * hm' + hm⟩,
        h2⟩

/-! ### The data of a level, without the assumption that `x` has no parabolic cycle -/

/-- `Hyps.data`, for a repelling point -/
theorem full_data (H : Hyps Φ Y R) (hx : x ∈ M) (C : Crit (R x) (fill x) (f x) n x z t t')
    (hrep : 1 < ‖deriv (f x)^[n] z‖) : ∃ y' α U' U e, Data R x n z t t' y' α U' U e :=
  by
  have X := H.dyn hx
  obtain ⟨y', hy', hne, hF, l1, l2, hm, U', U, e, hQ, he, hsub, hK⟩ :=
    H.port.pull x hx n z t t' C hrep
  obtain ⟨a, ha, b, hb, fa, fb, hall, hab, -⟩ := hQ.fix (Pseudo.f_iter_diff x n)
  have hz : z ∈ U' :=
    by
    have h1 := base_mem X C fun θ hθ u hu => X.mem_sec'' C hy' hθ hu
    have h2 : z ∈ HC.Kf (f x)^[n] U' := by rw [hK]; exact ⟨C.mem,
      fun k => by rw [Function.iterate_fixed C.fix]; exact h1⟩
    exact h2 0
  have hab' : a ≠ b := fun h =>
    by
    have h1 : z = a := by rcases hall z hz C.fix with h1 | h1; exacts [h1, h1.trans h.symm]
    rw [h1, hab h, norm_one] at hrep; exact lt_irrefl _ hrep
  have key :
    ∀ α, α ∈ U' → (f x)^[n] α = α → α ≠ z → Pull (R x) (fill x) (f x) n z y' α t t' :=
    fun α h1 h2 h3 =>
    by
    have h4 : α ∈ HC.Kf (f x)^[n] U' := QE.fix_mem h1 h2
    rw [hK] at h4
    exact ⟨hy', hne, hF, l1, l2, hm, h4.1, h2, h3, h4.2 0⟩
  rcases hall z hz C.fix with h | h
  · exact
      ⟨y', b, U', U, e, C, key b hb fb (fun h' => hab' (h.symm.trans h'.symm)), hQ, he,
        hsub, hK, hrep, hz, hb, fun w hw hw' => by rw [h]; exact hall w hw hw'⟩
  · exact
      ⟨y', a, U', U, e, C, key a ha fa (fun h' => hab' (h'.trans h)), hQ, he, hsub, hK,
        hrep, hz, ha, fun w hw hw' => by rw [h]; exact (hall w hw hw').symm⟩

/-- the data of `PullC` for a level -/
lemma dat_of (I : Itf Φ Y R) (hx : x ∈ M) (C : Crit (R x) (fill x) (f x) n x z t t')
    (Q : Pull (R x) (fill x) (f x) n z y' α t t') :
    Dat (R x) (fill x) (Gr x) x n z t t' y' y' :=
  by
  have X := I.dyn hx
  exact
    ⟨X, I.jan, orb_same I.jan I.rays I.boe I.eq I.land hx C, C, by
      have := X.PK 0 (zero_fill hx); simpa [f] using this, fun w hw =>
      by
      obtain ⟨θ, s, hs, e⟩ :=
        RayL.boe_sur
          (ArmTen.ext_boettcher (ParamFacts.ext_of_boe I.boe) (Gr_fill (zero_fill hx))) w
          (Gr_pos hw).ne'
      exact ⟨θ, s, hs, by rw [I.eq x hx _ _ hs]; exact e⟩, MFacts.fill_cpt x, Gr_far x,
      Q.land, Q.land'⟩

/-- the critical value is not on the cycle of the level -/
lemma orb_ne (C : Crit (R x) (fill x) (f x) n x z t t') (i : ℕ) : (f x)^[i] z ≠ x := fun h => by
  by_cases h1 : (f x)^[i] z = z
  · exact connectedComponentIn_subset _ _ C.crit (Or.inl (Or.inl (h.symm.trans h1)))
  · exact C.orb i h1 (by rw [h]; exact C.crit)

lemma f_zero (x : ℂ) : f x 0 = x := by simp [f]

/-- the orbit of the second landing point avoids `x` and `0` -/
lemma snd_ne (I : Itf Φ Y R) (hx : x ∈ M) (C : Crit (R x) (fill x) (f x) n x z t t')
    (Q : Pull (R x) (fill x) (f x) n z y' α t t') (i : ℕ) (hi : 0 < i) : (f x)^[i] y' ≠ x :=
  fun h => by
  have A := dat_of I hx C Q
  rcases lt_or_ge i n with h1 | h1
  · have hki : i + (n - i) = n := by omega
    have h2 := A.small (i := n - i) (by omega)
    exact
      A.off_land (A.ld₃ hki) (fun s hs => A.off₃ hki hi (by omega) h2.1 le_rfl hs)
        (by rw [h]; exact C.crit)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Function.iterate_add_apply, Q.map'] at h
    exact orb_ne C j h

/-- the four rays of a level land as needed for the motion of the graph -/
lemma landRep (I : Itf Φ Y R) (hx : x ∈ M) (C : Crit (R x) (fill x) (f x) n x z t t')
    (Q : Pull (R x) (fill x) (f x) n z y' α t t') (hrep : 1 < ‖deriv (f x)^[n] z‖) :
    LandRep R n n (four n t t') x ∧ ∀ θ ∈ four n t t', ∃ w, Lands R x θ w ∧ w ∈ fill x :=
  by
  have h1 :
    (∀ i, (f x)^[i] z ≠ 0) ∧
      (f x)^[n + n] z = (f x)^[n] z ∧ 1 < ‖deriv (f x)^[n] ((f x)^[n] z)‖ :=
    ⟨fun i h => orb_ne C (i + 1) (by rw [Function.iterate_succ_apply', h, f_zero]), by
      rw [Function.iterate_add_apply, C.fix, C.fix], by rw [C.fix]; exact hrep⟩
  have h2 :
    (∀ i, (f x)^[i] y' ≠ 0) ∧
      (f x)^[n + n] y' = (f x)^[n] y' ∧ 1 < ‖deriv (f x)^[n] ((f x)^[n] y')‖ :=
    ⟨fun i h =>
      snd_ne I hx C Q (i + 1) (by omega) (by rw [Function.iterate_succ_apply', h, f_zero]),
      by rw [Function.iterate_add_apply, Q.map', C.fix], by rw [Q.map']; exact hrep⟩
  constructor <;> intro θ hθ <;>
      simp only [four, Finset.mem_insert, Finset.mem_singleton] at hθ <;>
    rcases hθ with rfl | rfl | rfl | rfl
  exacts [⟨z, C.land, h1⟩, ⟨z, C.land', h1⟩, ⟨y', Q.land, h2⟩, ⟨y', Q.land', h2⟩,
    ⟨z, C.land, C.mem⟩, ⟨z, C.land', C.mem⟩, ⟨y', Q.land, Q.mem'⟩, ⟨y', Q.land', Q.mem'⟩]

/-- the four angles are preperiodic -/
lemma four_per (P : Pair n t t') :
    ∀ θ ∈ four n t t', ∃ m : ℤ, 2 ^ (n + n) * θ = 2 ^ n * θ + m :=
  by
  obtain ⟨m, hm⟩ := P.per; obtain ⟨m', hm'⟩ := P.per'
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e3 : (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m := by
    rw [mul_add, hm, mul_div_cancel₀ _ h2]; ring
  have e4 : (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m' := by
    rw [mul_sub, hm', mul_div_cancel₀ _ h2]; ring
  intro θ hθ
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl | rfl | rfl
  · exact ⟨2 ^ n * m, by rw [pow_add, mul_assoc, hm]; push_cast; linear_combination hm⟩
  · exact ⟨2 ^ n * m', by rw [pow_add, mul_assoc, hm']; push_cast; linear_combination hm'⟩
  · exact
      ⟨m' + 2 ^ n * m - m, by rw [pow_add, mul_assoc, e3, mul_add, hm']; push_cast; ring⟩
  · exact
      ⟨m + 2 ^ n * m' - m', by rw [pow_add, mul_assoc, e4, mul_add, hm]; push_cast; ring⟩

/-! ### The special point -/

lemma z_eq (x : ℂ) (n k : ℕ) : ((f x)^[n])^[k] x = Thurston.z x (k * n + 1) := by
  rw [← Function.iterate_mul, mul_comm n k]
  change _ = (f x)^[k * n + 1] 0
  rw [Function.iterate_add_apply, Function.iterate_one, f_zero]

/-- **The special point.** -/
theorem special (I : Itf Φ Y R) (H : Hyps Φ Y R) {N : Set ℂ} (hN : IsPreconnected N)
    (hNM : N ⊆ M) (P : Portrait Φ n t t' r) (hP : Pair n t t')
    (hcr : ∀ x ∈ N, ∃ z, Crit (R x) (fill x) (f x) n x z t t' ∧ 1 < ‖deriv (f x)^[n] z‖)
    (hc : c ∈ N)
    (hcop :
      ∀ k : ℕ, Thurston.z c (k * n + 1) ∈ closure (piece R (four n t t') (mid n t t') c))
    (hy :
      ∃ y ∈ N,
        ∃ k : ℕ,
          Thurston.z y (k * n + 1) ∉ closure (piece R (four n t t') (mid n t t') y)) :
    ∃ y ∈ N,
      ∃ z y' α U' U e,
        Data R y n z t t' y' α U' U e ∧
          ∃ m : ℕ,
            ((f y)^[n])^[m] y = y' ∧ ∀ i < m, ((f y)^[n])^[i] y ∈ Sec' (R y) n z y' t t' :=
  by
  classical
  have hD : ∀ x ∈ N, ∃ z y' α U' U e, Data R x n z t t' y' α U' U e := fun x hx =>
    by
    obtain ⟨z, C, h⟩ := hcr x hx
    exact ⟨z, full_data H (hNM hx) C h⟩
  have hex :
    ∃ k : ℕ,
      ∃ y ∈ N, Thurston.z y (k * n + 1) ∉ closure (piece R (four n t t') (mid n t t') y) :=
    by obtain ⟨y, h1, k, h2⟩ := hy; exact ⟨k, y, h1, h2⟩
  obtain ⟨y₀, hy₀, hk₀⟩ := Nat.find_spec hex
  set k₀ := Nat.find hex
  have hmin :
    ∀ k < k₀,
      ∀ y ∈ N, Thurston.z y (k * n + 1) ∈ closure (piece R (four n t t') (mid n t t') y) :=
    by
    intro k hk y hy
    by_contra h
    exact Nat.find_min hex hk ⟨y, hy, h⟩
  -- Some orbit meets the graph.
  obtain ⟨y, hyN, hg⟩ : ∃ y ∈ N, Thurston.z y (k₀ * n + 1) ∈ graph R (four n t t') y :=
    by
    by_contra! h
    refine
      hk₀
        (stay hN hNM I.rays hP.hn (four_per hP) (fun x hx => ?_) (fun x hx => ?_)
          (Fib.mid_ne P) h hc hy₀ (hcop k₀))
    · obtain ⟨z, y', α, U', U, e, D⟩ := hD x hx
      exact (landRep I (hNM hx) D.crit D.pull D.rep).1
    · obtain ⟨z, y', α, U', U, e, D⟩ := hD x hx
      exact (landRep I (hNM hx) D.crit D.pull D.rep).2
  have hyM := hNM hyN
  have X := I.dyn hyM
  obtain ⟨z, y', α, U', U, e, D⟩ := hD y hyN
  have hyF : y ∈ fill y := by have := X.PK 0 (zero_fill hyM); simpa [f] using this
  have hF : ∀ k, ((f y)^[n])^[k] y ∈ fill y := fun k => by
    rw [← Function.iterate_mul]
    exact X.mem_iter hyF _
  refine ⟨y, hyN, z, y', α, U', U, e, D, ?_⟩
  have hhit : ∃ k, ((f y)^[n])^[k] y = z ∨ ((f y)^[n])^[k] y = y' :=
    by
    refine ⟨k₀, ?_⟩
    rw [← z_eq] at hg
    have h1 := hF k₀
    rcases hg with ⟨θ, h⟩ | ⟨θ, hθ, ⟨t, h2, -, h⟩ | h⟩
    · rw [h] at h1; exact absurd h1 (X.esc _ _ one_pos)
    · rw [h] at h1; exact absurd h1 (X.esc _ _ h2)
    · simp only [four, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl
      exacts [Or.inl (tendsto_nhds_unique h D.crit.land),
        Or.inl (tendsto_nhds_unique h D.crit.land'),
        Or.inr (tendsto_nhds_unique h D.pull.land),
        Or.inr (tendsto_nhds_unique h D.pull.land')]
  have hle : Nat.find hhit ≤ k₀ :=
    by
    refine Nat.find_min' hhit ?_
    rw [← z_eq] at hg
    have h1 := hF k₀
    rcases hg with ⟨θ, h⟩ | ⟨θ, hθ, ⟨t, h2, -, h⟩ | h⟩
    · rw [h] at h1; exact absurd h1 (X.esc _ _ one_pos)
    · rw [h] at h1; exact absurd h1 (X.esc _ _ h2)
    · simp only [four, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl
      exacts [Or.inl (tendsto_nhds_unique h D.crit.land),
        Or.inl (tendsto_nhds_unique h D.crit.land'),
        Or.inr (tendsto_nhds_unique h D.pull.land),
        Or.inr (tendsto_nhds_unique h D.pull.land')]
  have hsp := Nat.find_spec hhit
  set m := Nat.find hhit
  have hin : ∀ i < m, ((f y)^[n])^[i] y ∈ Sec' (R y) n z y' t t' := fun i hi =>
    by
    have h1 := Nat.find_min hhit hi
    have h2 :=
      orbit_sec' H hyM D.crit D.pull.mem' D.pull.land D.pull.land' (hmin i (by omega) y hyN)
    exact (X.closure_K D.crit D.pull (hF i) h2).resolve_right h1
  refine ⟨m, hsp.resolve_left fun h => ?_, hin⟩
  have hS : ((f y)^[n])^[m] y ∈ StarRot.Sec (R y) z t t' :=
    by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; exact D.crit.crit
    · have := D.pull.maps (hin (m - 1) (by omega))
      rwa [← Function.iterate_succ_apply' ((f y)^[n]), Nat.succ_eq_add_one,
        Nat.sub_add_cancel h0] at this
  rw [h] at hS
  exact connectedComponentIn_subset _ _ hS (Or.inl (Or.inl rfl))

end MLC.Fbr
