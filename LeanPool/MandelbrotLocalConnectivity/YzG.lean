/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzF
public import LeanPool.MandelbrotLocalConnectivity.MilSJ

/-! # Pieces that touch the boundary of an earlier piece

Paper proof: `notes-review/Yoccoz-proof.md`, section 6.
* `Pz.arc_off`, `Pz.fin_pieces`: arcs of equipotentials; there are finitely many pieces of each
  depth;
* `Pz.touch`: a piece of depth `k ≥ 1` whose closure meets the graph of depth `0` is in the star
  `S_k` at `α`;
* `Pz.star_lift`: **if the whole critical orbit is in `S_1`, the critical value is in all stars**
  (from Janiszewski's theorem);
* `Pz.exists_ring`: **if `f_c` is not renormalizable, `closure (P_{n+1}(0)) ⊆ P_n(0)` for some
  `n`**. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {Θ : Finset ℝ} {c α : ℂ} {n k : ℕ} {D : Set ℂ}

namespace Pz
variable (Z : Pz Θ c α)
include Z
variable {x : ℂ}

/-- points of rays that do not land in `D` are off the skeleton -/
lemma ray_off {φ t : ℝ} (ht : 0 < t) (ht' : t < (1 / 2) ^ n)
    (h : ∀ u ∈ D, Ang Θ n φ → ¬Ld (Rb c) φ u) : Rb c φ t ∉ H Θ c D n :=
  by
  have X := Z.dyn
  rintro (h1 | ⟨ψ, u, hu, h1, h2, h3⟩)
  · rw [X.gr _ _ ht] at h1; linarith
  · rcases h3 with h3 | ⟨s, hs, h3⟩
    · rw [mem_singleton_iff] at h3
      exact X.esc φ t ht (h3 ▸ Z.ang_K h1 h2)
    · obtain ⟨-, m, hm⟩ := (X.inj ψ φ s t hs ht).1 h3
      exact h u hu (hm ▸ h1.add m) (hm ▸ X.ld_add m h2)

omit Z in
lemma cm_same {C : Set ℂ} (hC : IsPreconnected C) (h : ∀ w ∈ C, w ∉ H Θ c D n) {a b : ℂ}
    (ha : a ∈ C) (hb : b ∈ C) : Cm Θ c D n a = Cm Θ c D n b :=
  connectedComponentIn_eq (hC.subset_connectedComponentIn ha (fun w hw => h w hw) hb)

/-- an arc of an equipotential -/
lemma arc_off {a b t : ℝ} (ht : 0 < t) (ht' : t < (1 / 2) ^ n)
    (h : ∀ φ ∈ uIcc a b, ∀ u ∈ D, Ang Θ n φ → ¬Ld (Rb c) φ u) :
    Cm Θ c D n (Rb c a t) = Cm Θ c D n (Rb c b t) :=
  by
  refine
    cm_same (C := (fun φ => Rb c φ t) '' uIcc a b) (isPreconnected_uIcc.image _ ?_) ?_
      ⟨a, left_mem_uIcc, rfl⟩ ⟨b, right_mem_uIcc, rfl⟩
  · exact
      Z.dyn.cont.comp (f := fun φ : ℝ => (φ, t)) (by fun_prop) fun φ _ => ⟨mem_univ _, ht⟩
  · rintro _ ⟨φ, hφ, rfl⟩; exact Z.ray_off ht ht' (h φ hφ)

/-- a segment of a ray -/
lemma rad_off {φ s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht' : t < (1 / 2) ^ n)
    (h : ∀ u ∈ D, Ang Θ n φ → ¬Ld (Rb c) φ u) :
    Cm Θ c D n (Rb c φ s) = Cm Θ c D n (Rb c φ t) :=
  by
  refine
    cm_same (C := Rb c φ '' Icc s t)
      (isPreconnected_Icc.image _ ((Z.dyn.cray φ).mono fun u hu => hs.trans_le hu.1)) ?_
      ⟨s, ⟨le_rfl, hst⟩, rfl⟩ ⟨t, ⟨hst, le_rfl⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩; exact Z.ray_off (hs.trans_le hu.1) (hu.2.trans_lt ht') h

/-- a piece at a point of `K` contains a point of a ray -/
lemma piece_ray (hx : x ∈ fill c) (hxG : x ∉ G Θ n c) :
    ∃ φ t : ℝ, (0 ≤ φ ∧ φ < 1) ∧ 0 < t ∧ t < (1 / 2) ^ n ∧ Rb c φ t ∈ P Θ n c x :=
  by
  have X := Z.dyn
  obtain ⟨w, hw, hwK⟩ : ∃ w ∈ P Θ n c x, w ∉ fill c :=
    by
    by_contra! h
    refine
      no_finite Z.P_open (Z.P_bdd hx) ⟨x, P_mem hxG⟩ (A := (f c)^[n] ⁻¹' { α })
        (RayL.finite_pre c n (finite_singleton α)) fun w hw => ?_
    have h1 : w ∈ fill c :=
      closure_minimal h (fill_closed Z.hc) (frontier_subset_closure hw)
    refine (Z.G_K h1).1 (Z.P_clos (frontier_subset_closure hw) ?_)
    rw [Z.P_open.frontier_eq] at hw; exact hw.2
  obtain ⟨θ, hθ⟩ := Z.surj hwK
  refine ⟨θ + ((-⌊θ⌋ : ℤ) : ℝ), Gr c w, ⟨?_, ?_⟩, Gr_pos hwK, Z.P_gr hx hw, ?_⟩
  · have := Int.floor_le θ; push_cast; linarith
  · have := Int.lt_floor_add_one θ; push_cast; linarith
  · rw [X.add _ _ (Gr_pos hwK), ← hθ]; exact hw

/-- **there are finitely many pieces of each depth** -/
theorem fin_pieces (n : ℕ) :
    {Q : Set ℂ | ∃ x ∈ fill c, x ∉ G Θ n c ∧ Q = P Θ n c x}.Finite :=
  by
  set A := {φ : ℝ | (0 ≤ φ ∧ φ < 1) ∧ Ang Θ n φ} with hA
  have hAf : A.Finite := ang_finite Z.mem n
  have hex :
    ∀ Q ∈ {Q : Set ℂ | ∃ x ∈ fill c, x ∉ G Θ n c ∧ Q = P Θ n c x},
      ∃ φ t : ℝ,
        (0 ≤ φ ∧ φ < 1) ∧
          0 < t ∧
            t < (1 / 2) ^ n ∧ Rb c φ t ∉ H Θ c univ n ∧ Q = Cm Θ c univ n (Rb c φ t) :=
    by
    rintro _ ⟨x, hx, hxG, rfl⟩
    obtain ⟨φ, t, h1, h2, h3, h4⟩ := Z.piece_ray hx hxG
    rw [Z.P_eq hx] at h4 ⊢
    exact ⟨φ, t, h1, h2, h3, connectedComponentIn_subset _ _ h4, connectedComponentIn_eq h4⟩
  choose! φ t h1 h2 h3 h4 h5 using hex
  refine
    Finite.of_finite_image (f := fun Q => A ∩ Iio (φ Q)) (hAf.finite_subsets.subset ?_)
      fun Q hQ Q' hQ' e => ?_
  · rintro _ ⟨Q, -, rfl⟩; exact inter_subset_left
  · have key :
      ∀ Q Q',
        Q ∈ {Q : Set ℂ | ∃ x ∈ fill c, x ∉ G Θ n c ∧ Q = P Θ n c x} →
          Q' ∈ {Q : Set ℂ | ∃ x ∈ fill c, x ∉ G Θ n c ∧ Q = P Θ n c x} →
            A ∩ Iio (φ Q) = A ∩ Iio (φ Q') → φ Q ≤ φ Q' → Q = Q' :=
      fun Q Q' hQ hQ' e hle =>
      by
      have hr :
        ∀ Q ∈ {Q : Set ℂ | ∃ x ∈ fill c, x ∉ G Θ n c ∧ Q = P Θ n c x},
          ∀ u ∈ (univ : Set ℂ), Ang Θ n (φ Q) → ¬Ld (Rb c) (φ Q) u :=
        fun Q hQ u hu h6 h7 =>
        h4 Q hQ (Or.inr ⟨φ Q, u, hu, h6, h7, Or.inr ⟨t Q, h2 Q hQ, rfl⟩⟩)
      have hT : max (t Q) (t Q') < (1 / 2) ^ n := max_lt (h3 Q hQ) (h3 Q' hQ')
      rw [h5 Q hQ, h5 Q' hQ', Z.rad_off (h2 Q hQ) (le_max_left _ (t Q')) hT (hr Q hQ),
        Z.rad_off (h2 Q' hQ') (le_max_right (t Q) _) hT (hr Q' hQ')]
      refine Z.arc_off ((h2 Q hQ).trans_le (le_max_left _ _)) hT fun ψ hψ u hu h6 h7 => ?_
      rw [uIcc_of_le hle] at hψ
      rcases hψ.2.eq_or_lt with h8 | h8
      · exact hr Q' hQ' u hu (h8 ▸ h6) (h8 ▸ h7)
      · have h9 : ψ ∈ A ∩ Iio (φ Q') :=
          ⟨⟨⟨(h1 Q hQ).1.trans hψ.1, h8.trans (h1 Q' hQ').2⟩, h6⟩, h8⟩
        rw [← e] at h9
        exact absurd h9.2 (not_lt.2 hψ.1)
    rcases le_total (φ Q) (φ Q') with h | h
    · exact key Q Q' hQ hQ' e h
    · exact (key Q' Q hQ' hQ e.symm h).symm

/-- the rays at `α` over one angle -/
lemma half {a : ℝ} (ha : a ∈ Θ) {b : ℝ} (hb : Ld (Rb c) b α) {m : ℤ}
    (e : 2 * b = 2 * a + m) : ∃ l : ℤ, b = a + l :=
  by
  have X := Z.dyn
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · exact ⟨l, by push_cast at e; linarith⟩
  · exfalso
    have h3 : b = a + 1 / 2 + l := by push_cast at e; linarith
    rw [h3] at hb
    have h4 := Dyn.ld_unique (X.ld_add l (X.ld_neg (Z.land a ha))) hb
    exact Z.α0 (self_eq_neg.1 h4.symm)

/-- doubling is a permutation of the angles at `α` -/
lemma back {θ : ℝ} (hθ : θ ∈ Θ) : ∃ θ' ∈ Θ, ∃ m : ℤ, 2 * θ' = θ + m :=
  by
  choose! T hT m' hm' using Z.dbl
  have hinj : InjOn T Θ := fun a ha b hb e =>
    by
    obtain ⟨l, hl⟩ :=
      Z.half ha (Z.land b hb) (m := m' b - m' a)
        (by push_cast; linarith [hm' a ha, hm' b hb, congrArg (fun x : ℝ => x) e])
    have ha' := Z.mem a ha; have hb' := Z.mem b hb
    have : l = 0 := by
      have h5 : (-1 : ℝ) < l := by linarith
      have h6 : (l : ℝ) < 1 := by linarith
      have h7 : -1 < l := by exact_mod_cast h5
      have h8 : l < 1 := by exact_mod_cast h6
      omega
    rw [this] at hl; simpa using hl.symm
  obtain ⟨θ', hθ', e⟩ :=
    Finset.surjOn_of_injOn_of_card_le T (fun a ha => hT a ha) hinj le_rfl hθ
  exact ⟨θ', hθ', m' θ', by rw [← e]; exact hm' θ' hθ'⟩

lemma back_iter {θ : ℝ} (hθ : θ ∈ Θ) (j : ℕ) : ∃ θ' ∈ Θ, ∃ m : ℤ, 2 ^ j * θ' = θ + m := by
  induction j with
  | zero => exact ⟨θ, hθ, 0, by simp⟩
  | succ j ih =>
    obtain ⟨θ₁, h1, m, hm⟩ := ih
    obtain ⟨θ₂, h2, m', hm'⟩ := Z.back h1
    refine ⟨θ₂, h2, m + 2 ^ j * m', ?_⟩
    push_cast
    rw [pow_succ]
    linear_combination (2 : ℝ) ^ j * hm' + hm

/-- the rays of all depths at `α` are those of depth `0` -/
theorem ang_α {φ : ℝ} (h : Ang Θ n φ) (hl : Ld (Rb c) φ α) : Ang Θ 0 φ :=
  by
  have X := Z.dyn
  induction n generalizing φ with
  | zero => exact h
  | succ n ih =>
    obtain ⟨θ, hθ, m, hm⟩ := h
    have h1 : Ang Θ n (2 * φ) := ⟨θ, hθ, m, by rw [← hm]; ring⟩
    have h2 : Ld (Rb c) (2 * φ) α := by have := X.ld_step hl; rwa [Z.fix] at this
    obtain ⟨θ, hθ, m, hm⟩ := ih h1 h2
    obtain ⟨θ', hθ', m', h9⟩ := Z.back hθ
    obtain ⟨l, hl'⟩ :=
      Z.half hθ' hl (m := m - m') (by rw [pow_zero, one_mul] at hm; push_cast; linarith)
    exact ⟨θ', hθ', l, by rw [hl']; ring⟩

omit Z in
/-- a piece that meets the star is in the star -/
lemma meet_sk {v : ℂ} (h1 : v ∈ Sk Θ c α k) (h2 : v ∈ Cm Θ c univ k x) :
    Cm Θ c univ k x ⊆ Sk Θ c α k :=
  by
  change _ ⊆ connectedComponentIn (H Θ c { α }ᶜ k)ᶜ α
  rw [connectedComponentIn_eq (show v ∈ connectedComponentIn (H Θ c { α }ᶜ k)ᶜ α from h1),
    Cm, connectedComponentIn_eq (show v ∈ connectedComponentIn (H Θ c univ k)ᶜ x from h2)]
  refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_)
  rintro w (h | ⟨φ, u, -, h3, h4, h5⟩)
  · exact Or.inl h
  · exact Or.inr ⟨φ, u, mem_univ _, h3, h4, h5⟩

/-- **a piece whose closure meets the graph of depth `0` is in the star at `α`** -/
theorem touch (hk : 0 < k) (hx : x ∈ fill c) (hxG : x ∉ G Θ k c) {u : ℂ} (hu : u ∈ closure (P Θ k
    c x)) (hu0 : u ∈ G Θ 0 c) : x ∈ Sk Θ c α k := by
  have X := Z.dyn
  have hP := Z.P_eq (n := k) hx
  suffices h : ∃ v ∈ Sk Θ c α k, v ∈ P Θ k c x by
    obtain ⟨v, h1, h2⟩ := h
    exact meet_sk h1 (hP ▸ h2) (hP ▸ P_mem hxG)
  have hop : ∀ v ∈ Sk Θ c α k, v = u → ∃ v ∈ Sk Θ c α k, v ∈ P Θ k c x := fun v h1 e => by
    obtain ⟨v', h2, h3⟩ := mem_closure_iff.1 hu _ (Z.sk_open (k := k)) (e ▸ h1); exact ⟨v', h2, h3⟩
  have hgu : Gr c u ≤ (1 / 2) ^ k := closure_minimal (fun v hv => (Z.P_gr hx hv).le)
      (isClosed_le X.gc continuous_const) hu
  have hk1 : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  obtain ⟨θ, hθ, h1⟩ : ∃ θ ∈ Θ, u ∈ ry (Rb c) α θ := by
    rcases Z.G_iff.1 hu0 with h | ⟨-, h⟩
    · rw [pow_zero] at h; linarith
    · exact h
  rcases h1 with h1 | ⟨t, ht, rfl⟩
  · exact hop α Z.α_sk h1.symm
  have ht : 0 < t := ht
  rw [X.gr _ _ ht] at hgu
  rcases hgu.lt_or_eq with h2 | h2
  · exact hop _ (Z.seg_sk (Z.land θ hθ) ht h2 (Or.inr ⟨t, ⟨ht, le_rfl⟩, rfl⟩)) rfl
  -- the corner
  have hfin : ({φ : ℝ | Ang Θ k φ} ∩ Icc (θ - 1) (θ + 1)).Finite := by
    refine ((finite_Icc (-2 : ℤ) 2).biUnion fun m _ => (ang_finite Z.mem k).image fun φ => φ + (m
        : ℝ)).subset ?_
    rintro φ ⟨h3, h4, h5⟩
    have h6 := Int.floor_le φ; have h7 := Int.lt_floor_add_one φ
    have h8 := Z.mem θ hθ
    refine mem_iUnion₂.2 ⟨⌊φ⌋, ⟨?_, ?_⟩, φ + ((-⌊φ⌋ : ℤ) : ℝ), ⟨⟨by push_cast; linarith,
        by push_cast; linarith⟩, h3.add _⟩, by push_cast; ring⟩
    · have : (-2 : ℝ) < ⌊φ⌋ := by linarith
      have : (-2 : ℤ) < ⌊φ⌋ := by exact_mod_cast this
      omega
    · have : (⌊φ⌋ : ℝ) < 3 := by linarith
      have : ⌊φ⌋ < (3 : ℤ) := by exact_mod_cast this
      omega
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 ((hfin.subset sdiff_subset : (({φ : ℝ | Ang Θ k φ}
      ∩ Icc (θ - 1) (θ + 1)) \ {θ}).Finite).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  set O : Set (ℝ × ℝ) := ball θ (min δ 1) ×ˢ Ioi 0 with hO
  have h4 := X.opn O (prod_mono (subset_univ _) Subset.rfl) (isOpen_ball.prod isOpen_Ioi)
  obtain ⟨_, ⟨⟨ψ, s⟩, ⟨h5, h6⟩, rfl⟩, h7⟩ := mem_closure_iff.1 hu _ h4 ⟨(θ, t), ⟨mem_ball_self
      (lt_min hδ one_pos), ht⟩, rfl⟩
  have h6 : 0 < s := h6
  have h8 : s < (1 / 2) ^ k := by have := Z.P_gr hx h7; rwa [X.gr _ _ h6] at this
  refine ⟨_, ?_, h7⟩
  have h9 := Z.seg_sk (Z.land θ hθ) h6 h8 (Or.inr ⟨s, ⟨h6, le_rfl⟩, rfl⟩)
  have h10 : Cm Θ c {α}ᶜ k (Rb c ψ s) = Cm Θ c {α}ᶜ k (Rb c θ s) := by
    refine Z.arc_off h6 h8 fun φ hφ u hu h11 h12 => ?_
    have h13 : φ ∈ ball θ (min δ 1) := (convex_ball θ _).ordConnected.uIcc_subset h5
        (mem_ball_self (lt_min hδ one_pos)) hφ
    rw [Real.ball_eq_Ioo] at h13
    have h14 : φ = θ := by
      by_contra hne
      have hball : φ ∈ ball θ δ := by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [h13.1, min_le_left δ 1], by linarith [h13.2, min_le_left δ 1]⟩
      refine h3 hball ⟨⟨h11, ?_, ?_⟩, hne⟩
      · linarith [h13.1, min_le_right δ 1]
      · linarith [h13.2, min_le_right δ 1]
    exact hu (Dyn.ld_unique h12 (h14 ▸ Z.land θ hθ))
  have h15 : Rb c ψ s ∉ H Θ c {α}ᶜ k := fun h => by
    rw [hP] at h7
    refine connectedComponentIn_subset _ _ h7 ?_
    rcases h with h | ⟨φ, u, -, a1, a2, a3⟩
    · exact Or.inl h
    · exact Or.inr ⟨φ, u, mem_univ _, a1, a2, a3⟩
  have h16 : Sk Θ c α k = Cm Θ c {α}ᶜ k (Rb c θ s) := connectedComponentIn_eq h9
  rw [h16, ← h10]; exact mem_connectedComponentIn h15

/-- a degenerate ring sends the point into the star -/
theorem touch_iter (hk : 0 < k) (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) {N : ℕ}
    (h : ¬closure (P Θ (N + k) c x) ⊆ P Θ N c x) : (f c)^[N] x ∈ Sk Θ c α k :=
  by
  obtain ⟨u, h1, h2⟩ := not_subset.1 h
  have h3 : u ∈ G Θ (0 + N) c := by rw [Nat.zero_add]; exact Z.P_clos (closure_mono (Z.P_anti
      hx (Nat.le_add_right _ _)) h1) h2
  rw [Nat.add_comm] at h1
  exact
    Z.touch hk (Prim.fill_iter hx N) (Z.orb_off hx ho N k) (Z.clos_iter hx ho N k h1)
      (G_add.1 h3)

/-- one step: from the stars `S_1` and `f⁻¹(S_k)` to `S_{k+1}` -/
theorem star_step (hck : c ∈ Sk Θ c α k) {y : ℂ} (h1 : y ∈ Sk Θ c α 1)
    (h2 : f c y ∈ Sk Θ c α k) : y ∈ Sk Θ c α (k + 1) :=
  by
  have X := Z.dyn
  set B := f c ⁻¹' Sk Θ c α k with hB
  have hs : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hps : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
  have hBc : IsPreconnected B :=
    (sc_pre Z.sk_open Z.sk_sc (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ cm_bdd))
        hck).isPathConnected.isConnected.isPreconnected
  have hαB : α ∈ B := by rw [hB, mem_preimage, Z.fix]; exact Z.α_sk
  have hhigh : ∀ w, (1 / 2) ^ (k + 1) ≤ Gr c w → w ∈ Bᶜ := fun w hw h =>
    by
    have := cm_gr (show f c w ∈ Cm Θ c { α }ᶜ k α from h)
    rw [Gr_f] at this; rw [hps] at hw;
    linarith
      -- a ray of depth `1` that does not land at `α` lands at `-α`
  have hneg : ∀ {φ : ℝ} {u : ℂ}, Ld (Rb c) φ u → f c u = α → u ≠ α → Ld (Rb c) (2 * φ) α :=
    fun h e _ => e ▸ X.ld_step h
  have hsegB :
    ∀ {φ t : ℝ} {u : ℂ},
      Ld (Rb c) φ u → f c u = α → u ≠ α → 0 < t → t < (1 / 2) ^ (k + 1) → Rb c φ t ∈ B :=
    fun {φ t u} h e hne ht ht' =>
    by
    change f c (Rb c φ t) ∈ Sk Θ c α k
    rw [X.step _ _ ht]
    exact
      Z.seg_sk (hneg h e hne) (t := 2 * t) (by linarith) (by rw [hps] at ht'; linarith)
        (Or.inr ⟨2 * t, ⟨by linarith, le_rfl⟩, rfl⟩)
  have hh : (1 / 2 : ℝ) ^ 1 ≤ (1 / 2) ^ 1 := le_rfl
  have hs1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 := by rw [hps, pow_one]; linarith
  have hint : IsPreconnected (Bᶜ ∩ H Θ c { α }ᶜ 1) :=
    by
    have hU : {w | (1 / 2) ^ 1 ≤ Gr c w} ⊆ Bᶜ ∩ H Θ c { α }ᶜ 1 := fun w hw =>
      ⟨hhigh w (hs1.trans hw), Or.inl hw⟩
    have hr : ∀ φ, Rb c φ ((1 / 2) ^ 1) ∈ {w | (1 / 2) ^ 1 ≤ Gr c w} := fun φ =>
      (X.gr φ _ (by positivity)).ge
    refine isPreconnected_of_forall (Rb c 0 ((1 / 2) ^ 1)) fun w hw => ?_
    obtain ⟨hwB, h | ⟨φ, u, hu, a1, a2, a3⟩⟩ := hw
    · exact ⟨_, hU, hr 0, h, Z.up_conn (by positivity)⟩
    · have hfu : f c u = α := Z.ang_land a1 a2
      have h5 : w ∈ Rb c φ '' Ici ((1 / 2) ^ (k + 1)) :=
        by
        rcases a3 with a3 | ⟨t, ht, rfl⟩
        · rw [mem_singleton_iff] at a3
          exact absurd (show w ∈ B by rw [hB, mem_preimage, a3, hfu]; exact Z.α_sk) hwB
        · refine ⟨t, ?_, rfl⟩
          by_contra h6
          exact hwB (hsegB a2 hfu hu ht (not_le.1 h6))
      refine
        ⟨{w | (1 / 2) ^ 1 ≤ Gr c w} ∪ Rb c φ '' Ici ((1 / 2) ^ (k + 1)), union_subset hU ?_,
          Or.inl (hr 0), Or.inr h5,
          (Z.up_conn (by positivity)).union _ (hr φ) ⟨_, hs1, rfl⟩
            (isPreconnected_Ici.image _ ((X.cray φ).mono fun t ht => hs.trans_le ht))⟩
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 < t := hs.trans_le ht
      exact
        ⟨hhigh _ (by rw [X.gr _ _ ht0]; exact ht),
          Or.inr ⟨φ, u, hu, a1, a2, Or.inr ⟨t, ht0, rfl⟩⟩⟩
  have hBo : IsOpen B := Z.sk_open.preimage (f_cont c)
  have h3 : connectedComponentIn (Bᶜ ∪ H Θ c { α }ᶜ 1)ᶜ α ⊆ B := fun w hw => by
    by_contra h
    exact connectedComponentIn_subset _ _ hw (Or.inl h)
  have h4 : connectedComponentIn (Bᶜ ∪ H Θ c { α }ᶜ 1)ᶜ α ⊆ (H Θ c { α }ᶜ 1)ᶜ :=
    fun w hw h => connectedComponentIn_subset _ _ hw (Or.inr h)
  have hBb : Bornology.IsBounded (connectedComponentIn (Bᶜ ∪ H Θ c { α }ᶜ 1)ᶜ α) :=
    (bdd c).subset fun w hw => by
      by_contra h
      exact h4 hw (Or.inl (by have : 1 ≤ Gr c w := not_lt.1 h; rw [pow_one]; linarith))
  have h5 :=
    MilS.jan_closed hBo.isClosed_compl Z.H_closed hint hBc
      isPreconnected_connectedComponentIn disjoint_compl_right
      (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) hαB h2 Z.α_sk h1 hBb
  refine
    to_sk isPreconnected_connectedComponentIn (mem_connectedComponentIn ?_)
      (fun w hw h => ?_) h5
  · rintro (h | h)
    exacts [h hαB, Z.α_off h]
  · have hwB : w ∈ B := h3 hw
    rcases h with h | ⟨φ, u, hu, a1, a2, a3⟩
    · exact hhigh w h hwB
    · by_cases hfu : f c u = α
      · have a4 : Ang Θ 0 (2 * φ) :=
          by
          obtain ⟨θ, hθ, m, hm⟩ := a1
          exact Z.ang_α (n := k) ⟨θ, hθ, m, by rw [← hm]; ring⟩ (hneg a2 hfu hu)
        obtain ⟨θ, hθ, m, hm⟩ := a4
        exact h4 hw (Or.inr ⟨φ, u, hu, ⟨θ, hθ, m, by rw [← hm]; ring⟩, a2, a3⟩)
      · refine
          connectedComponentIn_subset _ _
            (show f c w ∈ connectedComponentIn (H Θ c { α }ᶜ k)ᶜ α from hwB)
            (Or.inr ⟨2 * φ, f c u, hfu, ?_, X.ld_step a2, ?_⟩)
        · obtain ⟨θ, hθ, m, hm⟩ := a1; exact ⟨θ, hθ, m, by rw [← hm]; ring⟩
        · rcases a3 with a3 | ⟨t, ht, rfl⟩
          · rw [mem_singleton_iff] at a3; exact Or.inl (by rw [a3]; rfl)
          · exact
              Or.inr
                ⟨2 * t, by have : 0 < t := ht; exact mem_Ioi.2 (by linarith),
                  (X.step _ _ ht).symm⟩

/-- **if the critical orbit stays in `S_1`, the critical value is in all stars** -/
theorem star_lift (h : ∀ m, (f c)^[m] 0 ∈ Sk Θ c α 1) (k : ℕ) : c ∈ Sk Θ c α k :=
  by
  have key : ∀ k m, (f c)^[m] 0 ∈ Sk Θ c α (k + 1) := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      exact fun m =>
        Z.star_step (by simpa [f] using ih 1) (h m)
          (by rw [← Function.iterate_succ_apply' (f c)]; exact ih _)
  exact Z.sk_anti (Nat.le_succ k) (by simpa [f] using key k 1)

/-- **a nondegenerate critical ring** -/
theorem exists_ring (hr : ∀ p, ¬Renorm c p) (ho : ∀ n, (f c)^[n] 0 ≠ α) :
    ∃ n, closure (P Θ (n + 1) c 0) ⊆ P Θ n c 0 :=
  by
  by_contra! h
  obtain ⟨p, hp⟩ :=
    Z.sat_ren (Z.star_lift fun m => Z.touch_iter one_pos Z.zero_fill ho (h m))
  exact hr p hp

end Pz
end MLC.Yoc
