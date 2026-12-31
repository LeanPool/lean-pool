/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbCA
public import LeanPool.MandelbrotLocalConnectivity.PbU

/-! # Tools for the pull-back argument (`Tun.PullBack`), XV: the two inverse branches

`SBar ∖ K` has no loop around the critical value `c ∈ K`, since `K` reaches the boundary of `S` at
`y`. So `w - c` has a square root `ρ` on `SBar ∖ K`, and `f_c^n : SBar' ∖ K → SBar ∖ K` has two
inverse branches:
* `Hv`: the branches `h i`, `i ∈ {0, 1}`, with values in the half of the ray `t` and in the half
  of the ray `t'`; the angle `θ` goes to `t + (θ - t)/2^n`, and to `t' - (t' - θ)/2^n`;
* `exists_hv`: they exist. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- the angle of the branch `i` -/
def ha (n : ℕ) (t t' : ℝ) (i : Bool) (θ : ℝ) : ℝ :=
  if i then t' - (t' - θ) / 2 ^ n else t + (θ - t) / 2 ^ n

/-- the two inverse branches of `f_c^n` on the closed sector outside `K` -/
structure Hv (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) (y' : ℂ) (K : Set ℂ) (h : Bool → ℂ → ℂ) : Prop where
  cont : ∀ i, ContinuousOn (h i) (closure (Sec (Rb c) y t t') \ K)
  mem : ∀ i, ∀ w ∈ closure (Sec (Rb c) y t t') \ K, h i w ∈ closure (Sec' (Rb c) n y y' t t') \ K
  inv : ∀ i, ∀ w ∈ closure (Sec (Rb c) y t t') \ K, (f c)^[n] (h i w) = w
  img : ∀ z ∈ closure (Sec' (Rb c) n y y' t t') \ K, (f c)^[n] z ∈ closure (Sec (Rb c) y t t') \ K
  dec : ∀ z ∈ closure (Sec' (Rb c) n y y' t t') \ K, ∃ i, z = h i ((f c)^[n] z)
  uniq : ∀ i j, ∀ w ∈ closure (Sec (Rb c) y t t') \ K, h i w = h j w → i = j
  ray : ∀ i, ∀ θ ∈ Icc t t', ∀ u, 0 < u → h i (Rb c θ u) = Rb c (ha n t t' i θ) (u / 2 ^ n)

/-- near a point the branch is fixed -/
lemma Hv.near {c : ℂ} {n : ℕ} {y : ℂ} {t t' : ℝ} {y' : ℂ} {K : Set ℂ} {h : Bool → ℂ → ℂ}
    (V : Hv c n y t t' y' K h) {z : ℂ} {i : Bool}
    (hz : z ∈ closure (Sec' (Rb c) n y y' t t') \ K) (hi : z = h i ((f c)^[n] z)) :
    ∀ᶠ w in 𝓝[closure (Sec' (Rb c) n y y' t t') \ K] z, w = h i ((f c)^[n] w) :=
  by
  have h1 : z ≠ h (!i) ((f c)^[n] z) := fun e =>
    by
    have := V.uniq i (!i) _ (V.img z hz) (hi.symm.trans e)
    cases i <;> simp at this
  have h2 :
    ContinuousWithinAt (fun w => h (!i) ((f c)^[n] w))
      (closure (Sec' (Rb c) n y y' t t') \ K) z :=
    (V.cont (!i) _ (V.img z hz)).comp (f_cont c n).continuousWithinAt V.img
  have h3 :
    ∀ᶠ w in 𝓝[closure (Sec' (Rb c) n y y' t t') \ K] z, w - h (!i) ((f c)^[n] w) ≠ 0 :=
    (continuousWithinAt_id.sub h2).eventually_ne (sub_ne_zero.2 h1)
  filter_upwards [h3, self_mem_nhdsWithin] with w hw hw'
  obtain ⟨j, hj⟩ := V.dec w hw'
  have h4 : j ≠ !i := fun e => hw (by rw [e] at hj; exact sub_eq_zero.2 hj)
  have : j = i := by
    cases i <;> cases j <;>
      first
      | rfl
      | exact absurd rfl h4
  rw [← this]; exact hj

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- low points of the sector outside `K` are joined there -/
lemma sk_low (hK : IsClosed K) (hKf : IsPreconnected Kᶜ) {p z : ℂ}
    (hpS : p ∈ Sec (Rb c) y t t') (hpK : p ∉ K) (hp1 : Gr c p < 1)
    (hz : z ∈ Sec (Rb c) y t t' \ K) (hz1 : Gr c z < 1) :
    ∃ T ⊆ Sec (Rb c) y t t' \ K, p ∈ T ∧ z ∈ T ∧ IsPreconnected T :=
  by
  have A := X.A
  have cP : IsClosed (ry (Rb c) y t ∪ ry (Rb c) y t') :=
    (A.X.ry_closed A.C.land).union (A.X.ry_closed A.C.land')
  have cE : IsClosed {z | 1 ≤ Gr c z} := isClosed_le continuous_const A.X.gc
  generalize hPE : ry (Rb c) y t ∪ ry (Rb c) y t' ∪ {z | 1 ≤ Gr c z} = Q
  have cQ : IsClosed Q := hPE ▸ cP.union cE
  have hQP : ∀ w ∉ Q, w ∉ ry (Rb c) y t ∪ ry (Rb c) y t' := fun w hw h =>
    hw (hPE ▸ Or.inl h)
  have hQE : ∀ w ∉ Q, Gr c w < 1 := fun w hw => not_le.1 fun h => hw (hPE ▸ Or.inr h)
  have hi : Q ∩ K = { y } :=
    by
    refine
      Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hPE ▸ Or.inl (Or.inl (Or.inl rfl)), X.hy⟩)
    rintro z ⟨h, hz⟩
    rw [← hPE] at h
    rcases h with h | h
    · exact A.pair_K h (X.fil hz)
    · have h : 1 ≤ Gr c z := h
      rw [A.X.gK z (X.fil hz)] at h; linarith
  have hCF : Disjoint {z | z ∈ Sec (Rb c) y t t' ∧ Gr c z < 1} Q :=
    disjoint_left.2 fun z hz h => by
      rw [← hPE] at h
      exact h.elim (Dat.not_pair hz.1) fun h => absurd hz.2 (not_lt.2 h)
  have hbd : Bornology.IsBounded (connectedComponentIn (Q ∪ K)ᶜ p) :=
    by
    obtain ⟨R, hR⟩ := A.bd
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => ?_⟩
    by_contra! h
    have h1 : z ∈ (Q ∪ K)ᶜ := connectedComponentIn_subset _ _ hz
    exact absurd (hQE z fun h => h1 (Or.inl h)) (not_lt.2 (hR z h.le))
  have key :=
    jan_closed cQ hK (by rw [hi]; exact isPreconnected_singleton) A.sec_low hKf hCF
      disjoint_compl_left ⟨hpS, hp1⟩ ⟨hz.1, hz1⟩ hpK hz.2 hbd
  have hpc : p ∈ (Q ∪ K)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, key⟩
  have hs : ∀ w ∈ connectedComponentIn (Q ∪ K)ᶜ p, w ∉ Q ∪ K := fun w hw =>
    connectedComponentIn_subset _ _ hw
  refine
    ⟨_, fun w hw => ⟨?_, fun h => hs w hw (Or.inr h)⟩, mem_connectedComponentIn hpc, key,
      isPreconnected_connectedComponentIn⟩
  have n2 := A.C.lt; have n1 := A.C.pos; have n3 := A.C.lt_one
  exact
    comp_sub
      (Dat.not_pair
        (A.X.mem_sec A.C.mem n2 (by linarith) ⟨by linarith, by linarith⟩ one_pos))
      isPreconnected_connectedComponentIn (fun w hw => hQP w fun h => hs w hw (Or.inl h))
      (mem_connectedComponentIn hpc) hpS hw

/-- the sector outside `K` is connected -/
theorem sk_conn (hK : IsClosed K) (hKf : IsPreconnected Kᶜ) :
    IsPreconnected (Sec (Rb c) y t t' \ K) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have A := X.A
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : ∀ θ, Gr c (Rb c θ (1 / 2)) < 1 := fun θ => by rw [A.X.gr _ _ hh]; norm_num
  have hpS : Rb c ((t + t') / 2) (1 / 2) ∈ Sec (Rb c) y t t' :=
    A.X.mem_sec A.C.mem n2 (by linarith) ⟨by linarith, by linarith⟩ hh
  have hpK : ∀ θ, Rb c θ (1 / 2) ∉ K := fun θ h => A.X.esc _ _ hh (X.fil h)
  refine isPreconnected_of_forall (Rb c ((t + t') / 2) (1 / 2)) fun z hz => ?_
  by_cases hz1 : Gr c z < 1
  · exact X.sk_low hK hKf hpS (hpK _) (hh1 _) hz hz1
  · have hzK : z ∉ fill c := fun h => hz1 (by rw [A.X.gK z h]; norm_num)
    obtain ⟨θ, u, hu, rfl⟩ := A.sur z hzK
    obtain ⟨k, hk⟩ := A.X.angle_sec A.hJ A.C.mem n2 (by linarith) A.C.land A.C.land' hu hz.1
    have hr : Rb c θ '' Ioi 0 ⊆ Sec (Rb c) y t t' \ K :=
      by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, fun h => A.X.esc _ _ hv (X.fil h)⟩
      rw [← A.X.add θ k hv]; exact A.X.mem_sec A.C.mem n2 (by linarith) hk hv
    obtain ⟨T, h1, h2, h3, h4⟩ :=
      X.sk_low hK hKf hpS (hpK _) (hh1 _) (hr ⟨_, hh, rfl⟩) (hh1 _)
    exact
      ⟨T ∪ Rb c θ '' Ioi 0, union_subset h1 hr, Or.inl h2, Or.inr ⟨u, hu, rfl⟩,
        IsPreconnected.union _ h3 ⟨_, hh, rfl⟩ h4 (isPreconnected_Ioi.image _ (A.X.cray θ))⟩

/-- a square root of `z - c` on the closed sector outside `K` -/
theorem exists_root (hK : IsClosed K) (hKf : IsPreconnected Kᶜ) (hcK : c ∈ K) :
    ∃ ρ : ℂ → ℂ,
      ContinuousOn ρ (closure (Sec (Rb c) y t t') \ K) ∧
        ∀ z ∈ closure (Sec (Rb c) y t t') \ K, ρ z ^ 2 = z - c :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have A := X.A
  have c1 := A.X.ry_closed A.C.land; have c2 := A.X.ry_closed A.C.land'
  have lg :
    ∀ {θ : ℝ},
      Ld (Rb c) θ y →
        ∃ L : ℂ → ℂ,
          ContinuousOn L (K ∪ ry (Rb c) y θ)ᶜ ∧
            ∀ z ∈ (K ∪ ry (Rb c) y θ)ᶜ, exp (L z) = z - c :=
    fun {θ} h =>
    log_off (hK.union (A.X.ry_closed h)) (X.conn.union y X.hy (Or.inl rfl) (A.X.ry_conn h))
      (fun h1 => ry_unb A _ _ (h1.subset subset_union_right)) (Or.inl hcK)
  obtain ⟨L, l1, l2⟩ :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (closure (Sec (Rb c) y t t') \ K) ∧
        ∀ z ∈ closure (Sec (Rb c) y t t') \ K, exp (L z) = z - c :=
    by
    refine
      glue2 (hK.union c1) (hK.union c2) (fun z hz h h' => hz.2 ?_) ?_ (lg A.C.land)
        (lg A.C.land')
    · rw [ry_meet A A.C.mem n2 (by linarith) (h.resolve_left hz.2) (h'.resolve_left hz.2)];
      exact X.hy
    · have e :
        (closure (Sec (Rb c) y t t') \ K) \ (K ∪ ry (Rb c) y t ∪ (K ∪ ry (Rb c) y t')) =
          Sec (Rb c) y t t' \ K :=
        by
        refine
          Subset.antisymm
            (fun z hz =>
              ⟨(A.clos hz.1.1).resolve_right fun h => hz.2 (h.imp Or.inr Or.inr), hz.1.2⟩)
            fun z hz => ⟨⟨subset_closure hz.1, hz.2⟩, ?_⟩
        rintro ((h | h) | h | h)
        exacts [hz.2 h, Dat.not_pair hz.1 (Or.inl h), hz.2 h, Dat.not_pair hz.1 (Or.inr h)]
      rw [e]; exact X.sk_conn hK hKf
  refine ⟨fun z => exp (L z / 2), (l1.div_const 2).cexp, fun z hz => ?_⟩
  rw [← exp_natCast_mul, ← l2 z hz]; congr 1; push_cast; ring

/-- **The two inverse branches exist.** -/
theorem exists_hv (hK : IsClosed K) (hKf : IsPreconnected Kᶜ) (hcK : c ∈ K) (hKd : ∀ z ∈ closure
    (Sec' (Rb c) n y y' t t'), (f c)^[n] z ∈ K ↔ z ∈ K) : ∃ h, Hv c n y t t' y' K h := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have A := X.A
  have hn := A.C.hn
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
  obtain ⟨σ, s1, s2, s3⟩ := X.exists_inv
  -- the angles
  have hin : ∀ (i : Bool), ∀ θ ∈ Icc t t', ∀ u, 0 < u → Rb c (ha n t t' i θ) u ∈ closure (Sec' (Rb
      c) n y y' t t') \ K := fun i θ hθ u hu => by
    refine ⟨?_, fun h => A.X.esc _ _ hu (X.fil h)⟩
    have h1 : (θ - t) / 2 ^ n ≤ (t' - t) / 2 ^ n := by gcongr; exact hθ.2
    have h2 : (t' - θ) / 2 ^ n ≤ (t' - t) / 2 ^ n := by gcongr; exact hθ.1
    have h3 : 0 ≤ (θ - t) / 2 ^ n := div_nonneg (by linarith [hθ.1]) p0.le
    have h4 : 0 ≤ (t' - θ) / 2 ^ n := div_nonneg (by linarith [hθ.2]) p0.le
    cases i
    · exact lclos A ⟨by simp only [ha, Bool.false_eq_true, ite_false]; linarith,
        by simp only [ha, Bool.false_eq_true, ite_false]; linarith⟩ hu
    · exact rclos A ⟨by simp only [ha, ite_true]; linarith, by simp only [ha, ite_true]; linarith⟩
        hu
  have hgr : ∀ (i : Bool), ∀ θ, ∀ u, 0 < u → (f c)^[n] (Rb c (ha n t t' i θ) (u / 2 ^ n)) =
      Rb c θ u := fun i θ u hu => by
    rw [A.X.step_iter _ _ _ (by positivity), mul_div_cancel₀ _ p0.ne']
    cases i
    · have hscale : 2 ^ n * ha n t t' false θ = θ + m := by
        simp only [ha, Bool.false_eq_true, ite_false]
        rw [mul_add, mul_div_cancel₀ _ p0.ne', hm]
        ring
      rw [hscale, A.X.add _ _ hu]
    · rw [show 2 ^ n * ha n t t' true θ = θ + m' by simp only [ha, ite_true]; rw
          [mul_sub, mul_div_cancel₀ _ p0.ne', hm']; ring, A.X.add _ _ hu]
  set B := closure (Sec (Rb c) y t t') \ K with hB
  have hbox : ∀ θ ∈ Icc t t', ∀ u, 0 < u → Rb c θ u ∈ B := fun θ hθ u hu => ⟨X.icc_clos hθ hu,
      fun h => A.X.esc _ _ hu (X.fil h)⟩
  -- the root, with the sign of the left half
  have root : ∃ ρ : ℂ → ℂ, ContinuousOn ρ B ∧ (∀ z ∈ B, ρ z ^ 2 = z - c) ∧ ∀ θ ∈ Icc t t', ∀ u,
      0 < u → (f c)^[n - 1] (Rb c (ha n t t' false θ) (u / 2 ^ n)) = ρ (Rb c θ u) ∧ (f c)^[n - 1]
      (Rb c (ha n t t' true θ) (u / 2 ^ n)) = -ρ (Rb c θ u) := by
    obtain ⟨ρ, r1, r2⟩ := X.exists_root hK hKf hcK
    have r0 : ∀ z ∈ B, ρ z ≠ 0 := fun z hz h => hz.2 (by
      have := r2 z hz
      rw [h] at this
      have : z = c := by linear_combination -this
      rw [this]; exact hcK)
    set T : Set (ℝ × ℝ) := Icc t t' ×ˢ Ioi 0 with hT
    have hTc : IsPreconnected T := isPreconnected_Icc.prod isPreconnected_Ioi
    have two : ∀ i, EqOn (fun q : ℝ × ℝ => (f c)^[n - 1] (Rb c (ha n t t' i q.1) (q.2 / 2 ^ n)))
        (fun q => ρ (Rb c q.1 q.2)) T ∨ EqOn (fun q : ℝ × ℝ => (f c)^[n - 1] (Rb c (ha n t t' i
        q.1) (q.2 / 2 ^ n))) (-fun q => ρ (Rb c q.1 q.2)) T := fun i => by
      refine hTc.eq_or_eq_neg_of_sq_eq ?_ ?_ (fun q hq => ?_) fun hq => r0 _ (hbox _ hq.1 _ hq.2)
      · refine (f_cont c (n - 1)).comp_continuousOn (A.X.cont.comp (f := fun q : ℝ × ℝ => (ha n t
          t' i q.1, q.2 / 2 ^ n)) ?_ fun q hq => ⟨mem_univ _, div_pos hq.2 p0⟩)
        refine Continuous.continuousOn ?_
        cases i <;> simp only [ha] <;> [simp only [Bool.false_eq_true, ite_false]; simp only
            [ite_true]] <;> fun_prop
      · exact r1.comp (A.X.cont.comp (f := fun q : ℝ × ℝ => (q.1, q.2)) (by fun_prop)
          fun q hq => ⟨mem_univ _, hq.2⟩) fun q hq => hbox _ hq.1 _ hq.2
      · simp only [Pi.pow_apply]
        rw [r2 _ (hbox _ hq.1 _ hq.2), ← hgr i q.1 q.2 hq.2, ← f_pred hn, f]; ring
    have diff : ∀ {ε : ℂ}, (∀ q ∈ T, (f c)^[n - 1] (Rb c (ha n t t' false q.1) (q.2 / 2 ^ n)) =
        ε * ρ (Rb c q.1 q.2)) → (∀ q ∈ T, (f c)^[n - 1] (Rb c (ha n t t' true q.1) (q.2 / 2 ^ n))
        = ε * ρ (Rb c q.1 q.2)) → False := fun {ε} e1 e2 => by
      have hq : (t, (1 : ℝ)) ∈ T := ⟨⟨le_rfl, n2.le⟩, mem_Ioi.2 one_pos⟩
      have h1 := X.clos_inj (hin false t ⟨le_rfl, n2.le⟩ (1 / 2 ^ n) (by positivity)).1 (hin true
          t ⟨le_rfl, n2.le⟩ (1 / 2 ^ n) (by positivity)).1 ((e1 _ hq).trans (e2 _ hq).symm)
      obtain ⟨-, k, hk⟩ := (A.X.inj _ _ _ _ (by positivity) (by positivity)).1 h1
      simp only [ha, Bool.false_eq_true, ite_false, ite_true, sub_self, zero_div, add_zero] at hk
      have := int_abs (k := k) (by linarith) (by linarith)
      rw [this, Int.cast_zero] at hk; linarith
    rcases two false with e1 | e1 <;> rcases two true with e2 | e2
    · exact (diff (ε := 1) (fun q hq => by rw [one_mul]; exact e1 hq)
        fun q hq => by rw [one_mul]; exact e2 hq).elim
    · exact ⟨ρ, r1, r2, fun θ hθ u hu => ⟨e1 (x := (θ, u)) ⟨hθ, hu⟩, e2 (x := (θ, u)) ⟨hθ, hu⟩⟩⟩
    · exact ⟨fun z => -ρ z, r1.neg, fun z hz => by rw [neg_sq, r2 z hz], fun θ hθ u hu => ⟨e1 (x
        := (θ, u)) ⟨hθ, hu⟩, by rw [neg_neg]; exact e2 (x := (θ, u)) ⟨hθ, hu⟩⟩⟩
    · exact (diff (ε := -1) (fun q hq => by rw [neg_one_mul]; exact e1 hq)
        fun q hq => by rw [neg_one_mul]; exact e2 hq).elim
  obtain ⟨ρ, r1, r2, r3⟩ := root
  have r0 : ∀ z ∈ B, ρ z ≠ 0 := fun z hz h => hz.2 (by
    have := r2 z hz
    rw [h] at this
    have : z = c := by linear_combination -this
    rw [this]; exact hcK)
  obtain ⟨R, hR⟩ : ∃ R : Bool → ℂ → ℂ, ∀ i z, R i z = if i then -ρ z else ρ z := ⟨_, fun _ _ => rfl⟩
  have R1 : ∀ i, ContinuousOn (R i) B := fun i => by
    cases i
    · exact r1.congr fun z _ => by rw [hR]; simp
    · exact r1.neg.congr fun z _ => by rw [hR]; simp
  have R2 : ∀ i, ∀ z ∈ B, f c (R i z) = z := fun i z hz => by
    have := r2 z hz
    cases i <;> rw [hR] <;> simp [f] <;> linear_combination this
  have hbase : ∀ i, ∀ w ∈ B, σ (R i w) ∈ closure (Sec' (Rb c) n y y' t t') ∧ (f c)^[n] (σ (R i w))
      = w := fun i w hw => by
    obtain ⟨h1, h2⟩ := s2 (R i w) (by rw [R2 i w hw]; exact hw.1)
    exact ⟨h1, by rw [← f_pred hn, h2, R2 i w hw]⟩
  have himg : ∀ z ∈ closure (Sec' (Rb c) n y y' t t') \ K, (f c)^[n] z ∈ B := fun z hz =>
      ⟨(X.clos_two hz.1).2, fun h => hz.2 ((hKd z hz.1).1 h)⟩
  refine ⟨fun i w => σ (R i w), fun i => s1.comp (R1 i)
    fun w hw => by rw [mem_preimage, R2 i w hw]; exact hw.1,
    fun i w hw => ⟨(hbase i w hw).1, fun h => hw.2 ?_⟩,
    fun i w hw => (hbase i w hw).2, himg, fun z hz => ?_,
    fun i j w hw h => ?_, fun i θ hθ u hu => ?_⟩
  · have := (hKd _ (hbase i w hw).1).2 h
    rwa [(hbase i w hw).2] at this
  · have h1 := r2 _ (himg z hz)
    rw [← f_pred hn] at h1
    have h2 : ρ (f c ((f c)^[n - 1] z)) ^ 2 = ((f c)^[n - 1] z) ^ 2 := by rw [h1, f]; ring
    rw [f_pred hn] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
    · exact ⟨false, by simp only [hR]; simp only [Bool.false_eq_true, ite_false]; rw [e, s3 z hz.1]⟩
    · exact ⟨true, by simp only [hR]; simp only [ite_true]; rw [e, neg_neg, s3 z hz.1]⟩
  · have h1 := congrArg (f c)^[n - 1] h
    rw [(s2 (R i w) (by rw [R2 i w hw]; exact hw.1)).2, (s2 (R j w) (by rw [R2 j w hw]; exact
        hw.1)).2, hR, hR] at h1
    have h0 := r0 w hw
    cases i <;> cases j
    · rfl
    · exfalso
      simp only [Bool.false_eq_true, ite_false, ite_true] at h1
      exact h0 (by linear_combination h1 / 2)
    · exfalso
      simp only [Bool.false_eq_true, ite_false, ite_true] at h1
      exact h0 (by linear_combination -h1 / 2)
    · rfl
  · obtain ⟨g1, g2⟩ := r3 θ hθ u hu
    have h3 := s3 _ (hin i θ hθ (u / 2 ^ n) (by positivity)).1
    rw [← h3]
    refine congrArg σ ?_
    cases i
    · rw [hR, g1]; simp
    · rw [hR, g2]; simp

end Ctx
end MLC.Pb
