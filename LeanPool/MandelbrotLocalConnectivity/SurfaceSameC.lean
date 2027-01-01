/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceSameB
public import LeanPool.MandelbrotLocalConnectivity.AlignActualA

/-! # The walk determines the time-`m` runs up to homotopy ([Jas26a, Section 3.3])

"Trivial segments can be pushed into their disks, so for any set of disks the class of `λ` in
`U_N` with those disks filled, split at the other disks and with trivial pieces omitted, is
determined by
the walk, the disks being simply connected."

`C` is the set of the disks that are NOT filled. For two kept leaves with the same walk, `run_hom`
gives the homotopy of the corresponding runs in `U_N \ Hole C`, `runs_eq` the equality of the
decompositions, and `same_runs` both at time `m`, together with the equality of the non-trivial
runs. No hypothesis besides `Pseudo.DiskChart` (ACCEPTED). -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open SegData (Pre)
open AlignActual (Hole Ct fin zend run runs rend nruns)
open AlignM (OHomV OTriv)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/-! ## 29. The holes -/

omit [NeZero p] in
/-- a connected part of `A_m` that meets `K_j` lies in `K_j` -/
lemma conn_K (R : Frame F x₀ K n) {m : ℕ} {s : Set ℂ} (hs : IsPreconnected s)
    (h1 : s ⊆ Tn F K m) {z : ℂ} {j : ZMod p} (hz : z ∈ s) (hj : z ∈ K j) : s ⊆ K j := by
  rw [← prim_comp R.dbl R.cyc R.nbds m hj]; exact hs.subset_connectedComponentIn hz h1

omit [NeZero p] in
lemma Tn_mono (R : Frame F x₀ K n) {m : ℕ} (hm : m ≤ n) : Tn F K m ⊆ Tn F K n := fun z hz => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hz : F^[m] z ∈ ⋃ i, K i)
  have h1 : F^[n - m] (F^[m] z) ∈ ⋃ i, K i := R.cyc.sub_Tn (n - m) j hj
  rw [← iterate_add_apply, Nat.sub_add_cancel hm] at h1; exact h1

omit [NeZero p] in
/--
**The holes in the disks of time `m` are the components of `A_m`** ([Jas26a, Lemma 3.4(b)]).
-/
theorem Hole_Ct (R : Frame F x₀ K n) {m : ℕ} (hm : m ≤ n) : Hole R (Ct R m) = Tn F K m :=
  by
  ext x; constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Y, ⟨y, hy, hym⟩, hxY⟩ := mem_iUnion₂.1 h2
    have h3 : IsConnected (Y.val.2 ∩ Tn F K n) := by
      rw [disk_comp Y hy]; exact (level R.dbl R.cyc R.nbds Y.val.1 n y (disk_over Y hy)).2
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hym : F^[m] y ∈ ⋃ i, K i)
    have h4 : F^[m] '' (Y.val.2 ∩ Tn F K n) ⊆ Tn F K (n - m) :=
      by
      rintro _ ⟨z, hz, rfl⟩
      change F^[n - m] (F^[m] z) ∈ ⋃ i, K i
      rw [← iterate_add_apply, Nat.sub_add_cancel hm]; exact hz.2
    have h5 :=
      conn_K R (h3.isPreconnected.image _ (R.dbl.cont.iterate m).continuousOn) h4
        ⟨y, ⟨hy, Tn_mono R hm hym⟩, rfl⟩ hj
    exact mem_iUnion.2 ⟨j, h5 ⟨x, ⟨hxY, h1⟩, rfl⟩⟩
  · intro h1
    have h2 := Tn_mono R hm h1
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 : F^[n] x ∈ ⋃ i, K i)
    have h3 := R.nbds.sub i hi
    have h4 : x ∈ (R.disk i x h3).val.2 := mem_connectedComponentIn (F := F^[n] ⁻¹' R.W i) h3
    exact ⟨h2, mem_iUnion₂.2 ⟨R.disk i x h3, ⟨x, h4, h1⟩, h4⟩⟩

omit [NeZero p] in
lemma prim_Ct (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (m : ℕ) (i : ZMod p) :
    R.prim hn i ∈ Ct R m :=
  by
  obtain ⟨z, hz⟩ := (R.cyc.conn i).nonempty
  exact ⟨z, R.prim_sub hn i hz, R.cyc.sub_Tn m i hz⟩

/-! ## 30. Runs as squares -/

lemma Sqr.corners {X : Set ℂ} {a b : ℝ} {γ δ σ τ : ℝ → ℂ} (h : Sqr X a b γ δ σ τ)
    (hab : a ≤ b) : σ 0 = γ a ∧ σ 1 = δ a ∧ τ 0 = γ b ∧ τ 1 = δ b :=
  by
  obtain ⟨H, -, -, h3, h4, h5, h6⟩ := h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact
    ⟨by rw [← h5 0 i0, h3 a ⟨le_rfl, hab⟩], by rw [← h5 1 i1, h4 a ⟨le_rfl, hab⟩], by
      rw [← h6 0 i0, h3 b ⟨hab, le_rfl⟩], by rw [← h6 1 i1, h4 b ⟨hab, le_rfl⟩]⟩

/-- the walks as lists -/
lemma walk_iff {α : Type*} {N N' : ℕ} {f g : ℕ → α}
    (h : (List.range N').map g = (List.range N).map f) : N' = N ∧ ∀ i < N, g i = f i :=
  by
  have h1 : N' = N := by simpa using congrArg List.length h
  subst h1
  exact ⟨rfl, fun i hi => List.map_inj_left.1 h i (List.mem_range.2 hi)⟩

namespace SegData
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ} (Z : SegData R hn E t₀ η t)

lemma Mot.slow {r : ℝ} {Y : R.Disk} {σ : ℝ → ℂ} (h : Z.Mot r Y σ) :
    Z.Mot r Y fun s => σ (Sqr.thr s) :=
  by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact
    ⟨fun s => z (Sqr.thr s), h1.comp Sqr.thr_cont.continuousOn fun s _ => Sqr.thr_mem s,
      fun s _ => h2 _ (Sqr.thr_mem s), fun s _ => h3 _ (Sqr.thr_mem s)⟩

variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
include T H

omit T in
lemma Mot.cont {Y : R.Disk} {σ : ℝ → ℂ} (h : Z.Mot (2 * t) Y σ) : ContinuousOn σ (Icc 0 1) := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact (((Z.cont Y).mono (S2_sub H _)).comp h1 h2).congr fun s hs => (h3 s hs).symm

omit T in
lemma Mot.mem {Y : R.Disk} {σ : ℝ → ℂ} (h : Z.Mot (2 * t) Y σ) :
    ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Od R P (2 * t) Y :=
  by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact fun s hs => h3 s hs ▸ Q_mem_Od H Z.toCovers (h2 s hs)

/-- two passages through the same filled disk bound a square with any motions of their ends
-/
lemma pass_sqr (hDC : Pseudo.DiskChart) {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hℓ' : ℓ' ∈ Z.L)
    {i i' : ℕ} (hi : i + 1 < Z.N ℓ) (hi' : i' + 1 < Z.N ℓ')
    (he : Z.src ℓ' (i' + 1) = Z.src ℓ (i + 1)) {X : Set ℂ}
    (hX : Od R P (2 * t) (Z.src ℓ (i + 1)) ⊆ X) (hX' : F^[n] ⁻¹' U \ Tn F K n ⊆ X)
    {σ τ : ℝ → ℂ} (hσ : Z.Mot (2 * t) (Z.src ℓ (i + 1)) σ)
    (hτ : Z.Mot (2 * t) (Z.src ℓ (i + 1)) τ) (e1 : σ 0 = lp D.qh (ℓ, Z.d ℓ i))
    (e2 : σ 1 = lp D.qh (ℓ', Z.d ℓ' i')) (e3 : τ 0 = lp D.qh (ℓ, Z.c ℓ (i + 1)))
    (e4 : τ 1 = lp D.qh (ℓ', Z.c ℓ' (i' + 1))) (L : ℝ) :
    Sqr X L (L + 1) (fun y => lp D.qh (ℓ, aff L (Z.d ℓ i) (Z.c ℓ (i + 1)) y))
      (fun y => lp D.qh (ℓ', aff L (Z.d ℓ' i') (Z.c ℓ' (i' + 1)) y))
      (fun s => σ (Sqr.thr s)) fun s => τ (Sqr.thr s) :=
  by
  have hL : L < L + 1 := by linarith
  have dc := Z.d_le_c ℓ hℓ i hi
  have dc' := Z.d_le_c ℓ' hℓ' i' hi'
  obtain ⟨γ₀, a1, a2, a3⟩ := Z.pass_push T H hℓ hi hX hX'
  obtain ⟨δ₀, b1, b2, b3⟩ := Z.pass_push T H hℓ' hi' (he ▸ hX) hX'
  rw [he] at b2
  have ca := a3.corners dc
  have cb := b3.corners dc'
  have p1 :=
    a3.pull (a := L) (b := L + 1)
      (aff_cont (L := L) (c := Z.d ℓ i) (d := Z.c ℓ (i + 1))).continuousOn
      (fun y hy => aff_mem dc hy) aff_left aff_right
  have p2 :=
    b3.pull (a := L) (b := L + 1)
      (aff_cont (L := L) (c := Z.d ℓ' i') (d := Z.c ℓ' (i' + 1))).continuousOn
      (fun y hy => aff_mem dc' hy) aff_left aff_right
  have p3 :=
    ((Od_cell T H hDC (Z.src ℓ (i + 1))).fills L (L + 1)
          (fun y => γ₀ (aff L (Z.d ℓ i) (Z.c ℓ (i + 1)) y))
          (fun y => δ₀ (aff L (Z.d ℓ' i') (Z.c ℓ' (i' + 1)) y)) σ τ hL
          (a1.comp aff_cont.continuousOn fun y hy => aff_mem dc hy)
          (b1.comp aff_cont.continuousOn fun y hy => aff_mem dc' hy) (Mot.cont Z H hσ)
          (Mot.cont Z H hτ) (fun y hy => a2 _ (aff_mem dc hy))
          (fun y hy => b2 _ (aff_mem dc' hy)) (Mot.mem Z H hσ) (Mot.mem Z H hτ)
          (by rw [aff_left, e1]; exact ca.2.1) (by rw [aff_left, e2]; exact cb.2.1)
          (by rw [aff_right, e3]; exact ca.2.2.2)
          (by rw [aff_right, e4]; exact cb.2.2.2)).mono
      hX
  refine
      Sqr.patch (p1.congr (eqOn_refl _ _) (eqOn_refl _ _) (fun _ _ => ?_) fun _ _ => ?_) p3
        ((p2.congr (eqOn_refl _ _) (eqOn_refl _ _) (fun _ _ => ?_) fun _ _ => ?_).symm
          hL.le)
        hL.le <;>
    simp

/-- a continuous path of heights from `c` to `d` over `[0, L]` -/
structure Hgt (L c d : ℝ) (θ : ℝ → ℝ) : Prop where
  cont : ContinuousOn θ (Icc 0 L)
  mem : ∀ y ∈ Icc 0 L, θ y ∈ Icc c d
  zero : θ 0 = c
  one : θ L = d

omit [NeZero p] T H in
lemma Hgt.step {L c d c' d' : ℝ} {θ : ℝ → ℝ} (h : Hgt L c d θ) (hL : 0 < L) (h1 : c ≤ d)
    (h2 : d ≤ c') (h3 : c' ≤ d') :
    Hgt (L + 1 + 1) c d' (Sqr.jn (L + 1) (Sqr.jn L θ (aff L d c')) (aff (L + 1) c' d')) :=
  by
  have e1 : θ L = aff L d c' L := by rw [h.one, aff_left]
  have e2 : Sqr.jn L θ (aff L d c') (L + 1) = aff (L + 1) c' d' (L + 1) := by
    rw [Sqr.jn_right e1 ⟨by linarith, le_rfl⟩, aff_right, aff_left]
  refine
    ⟨Sqr.jn_cont (Sqr.jn_cont h.cont aff_cont.continuousOn e1) aff_cont.continuousOn e2,
      Sqr.jn_mem (Sqr.jn_mem (fun y hy => ?_) fun y hy => ?_) fun y hy => ?_, ?_, ?_⟩
  · have := h.mem y hy; exact ⟨this.1, by linarith [this.2]⟩
  · have := aff_mem h2 hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := aff_mem h3 hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [Sqr.jn_left (a := 0) ⟨le_rfl, by linarith⟩, Sqr.jn_left (a := 0) ⟨le_rfl, hL.le⟩,
      h.zero]
  · rw [Sqr.jn_right e2 ⟨by linarith, le_rfl⟩, aff_right]

/--
**Runs with the same classes bound a square**, if the disks between their segments are filled.
-/
theorem run_sqr (hDC : Pseudo.DiskChart) {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hℓ' : ℓ' ∈ Z.L) {X : Set ℂ} (hX' : F^[n] ⁻¹' U \ Tn F K n ⊆ X) {i i' : ℕ} :
    ∀ (m : ℕ),
      i + m < Z.N ℓ →
        i' + m < Z.N ℓ' →
          (∀ r ≤ m, Z.cls ℓ' (i' + r) = Z.cls ℓ (i + r)) →
            (∀ r < m, Od R P (2 * t) (Z.src ℓ (i + r + 1)) ⊆ X) →
              ∀ {Y₂ : R.Disk},
                Z.tgt ℓ (i + m) = some Y₂ →
                  ∃ L > 0,
                    ∃ θ θ' σ τ,
                      Hgt L (Z.c ℓ i) (Z.d ℓ (i + m)) θ ∧
                        Hgt L (Z.c ℓ' i') (Z.d ℓ' (i' + m)) θ' ∧
                          Z.Mot (2 * t) (Z.src ℓ i) σ ∧
                            Z.Mot (2 * t) Y₂ τ ∧
                              Sqr X 0 L (fun y => lp D.qh (ℓ, θ y))
                                (fun y => lp D.qh (ℓ', θ' y)) σ τ :=
  by
  intro m
  induction m with
  | zero =>
    intro hi hi' he _ Y₂ hY₂
    obtain ⟨σ, τ, h1, h2, h3⟩ := Z.seg_sqr T H hℓ hℓ' hi hi' (he 0 le_rfl) hY₂ 0
    refine
      ⟨0 + 1, by norm_num, _, _, σ, τ,
        ⟨aff_cont.continuousOn, fun y hy => aff_mem (Z.c_lt_d ℓ hℓ _ hi).le hy, aff_left,
          aff_right⟩,
        ⟨aff_cont.continuousOn, fun y hy => aff_mem (Z.c_lt_d ℓ' hℓ' _ hi').le hy, aff_left,
          aff_right⟩,
        h1, h2, h3.mono hX'⟩
  | succ m ih =>
    intro hi hi' he hX Y₂ hY₂
    have hi1 : i + m + 1 < Z.N ℓ := hi
    have hi1' : i' + m + 1 < Z.N ℓ' := hi'
    obtain ⟨L, hL, θ, θ', σ, τ, a1, a2, a3, a4, a5⟩ :=
      ih (by omega) (by omega) (fun r hr => he r (by omega)) (fun r hr => hX r (by omega))
        (Z.tgt_src ℓ hℓ (i + m) hi1)
    obtain ⟨σ₂, τ₂, b1, b2, b3⟩ :=
      Z.seg_sqr T H hℓ hℓ' hi1 hi1' (he (m + 1) le_rfl) hY₂ (L + 1)
    have hs : Z.src ℓ' (i' + m + 1) = Z.src ℓ (i + m + 1) :=
      congrArg Prod.fst (he (m + 1) le_rfl)
    obtain ⟨-, -, c3, c4⟩ := a5.corners hL.le
    obtain ⟨d1, d2, -, -⟩ := b3.corners (by linarith)
    have q :=
      Z.pass_sqr T H hDC hℓ hℓ' hi1 hi1' hs (hX m (by omega)) hX' a4 b1 (by rw [c3, a1.one])
        (by rw [c4, a2.one]) (by rw [d1, aff_left]) (by rw [d2, aff_left]) L
    have mono :
      ∀ {ℓ : Fin D.m × ℝ} (_ : ℓ ∈ Z.L) {i : ℕ},
        i + m + 1 < Z.N ℓ → Z.c ℓ i ≤ Z.d ℓ (i + m) :=
      fun {ℓ} hℓ {i} hi =>
      by
      have h1 := Z.c_lt_d ℓ hℓ (i + m) (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact h1.le
      · exact ((Z.c_mono hℓ (show i < i + m by omega) (by omega)).2.trans h1).le
    have r1 := a1.step hL (mono hℓ hi1) (Z.d_le_c ℓ hℓ _ hi1) (Z.c_lt_d ℓ hℓ _ hi1).le
    have r2 :=
      a2.step hL (mono hℓ' hi1') (Z.d_le_c ℓ' hℓ' _ hi1') (Z.c_lt_d ℓ' hℓ' _ hi1').le
    refine ⟨L + 1 + 1, by linarith, _, _, _, _, r1, r2, Mot.slow Z a3, Mot.slow Z b2, ?_⟩
    have s1 :=
      a5.slow.snoc q hL.le (by linarith) (by rw [a1.one, aff_left])
        (by rw [a2.one, aff_left])
    have e1 :
      Sqr.jn L (fun y => lp D.qh (ℓ, θ y))
          (fun y => lp D.qh (ℓ, aff L (Z.d ℓ (i + m)) (Z.c ℓ (i + m + 1)) y)) (L + 1) =
        lp D.qh (ℓ, aff (L + 1) (Z.c ℓ (i + m + 1)) (Z.d ℓ (i + m + 1)) (L + 1)) :=
      by
      rw [Sqr.jn_right (c := L + 1) (by rw [a1.one, aff_left]) ⟨by linarith, le_rfl⟩,
        aff_right, aff_left]
    have e2 :
      Sqr.jn L (fun y => lp D.qh (ℓ', θ' y))
          (fun y => lp D.qh (ℓ', aff L (Z.d ℓ' (i' + m)) (Z.c ℓ' (i' + m + 1)) y)) (L + 1) =
        lp D.qh (ℓ', aff (L + 1) (Z.c ℓ' (i' + m + 1)) (Z.d ℓ' (i' + m + 1)) (L + 1)) :=
      by
      rw [Sqr.jn_right (c := L + 1) (by rw [a2.one, aff_left]) ⟨by linarith, le_rfl⟩,
        aff_right, aff_left]
    refine
      (s1.snoc (b3.mono hX').slow (by linarith) (by linarith) e1 e2).congr (fun y _ => ?_)
        (fun y _ => ?_) (eqOn_refl _ _) (eqOn_refl _ _)
    · unfold Sqr.jn; split_ifs <;> rfl
    · unfold Sqr.jn; split_ifs <;> rfl

/-! ## 31. The prolonged paths -/

/-- the path over the end of a segment in the annular cover of the final disk -/
lemma zend_spec {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {j : ℕ} (hj : j < Z.N ℓ) {Y : R.Disk}
    (hY : Z.tgt ℓ j = some Y) :
    fin Z ℓ j = Y ∧
      zend Z ℓ j ∈ S (2 * t) ∧
        (zend Z ℓ j).im = t ∧ Z.Q Y (zend Z ℓ j) = lp D.qh (ℓ, Z.d ℓ j) :=
  by
  classical
  have h1 : fin Z ℓ j = Y := by unfold fin; rw [hY]; rfl
  have h2 :
    ∃ z ∈ S (h (fin Z ℓ j).val.1), z.im = t ∧ Z.Q (fin Z ℓ j) z = lp D.qh (ℓ, Z.d ℓ j) :=
    by
    rw [h1]
    refine
      bdry T H Z.toCovers (γ := fun y => lp D.qh (ℓ, y))
        (leaf_diff (Z.L_sub hℓ) (Z.dI hℓ hj)).continuousAt (Z.tgt_mem ℓ hℓ j hj Y hY)
        (l := 𝓝[<] Z.d ℓ j) nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT (Z.c_lt_d ℓ hℓ j hj)] with y hy using
      Z.free ℓ hℓ j hj y hy
  have h3 : zend Z ℓ j = h2.choose := by unfold zend; exact dite_eq_left h2
  obtain ⟨-, h5, h6⟩ := h2.choose_spec
  rw [← h3] at h5 h6
  rw [h1] at h6
  exact ⟨h1, ⟨by rw [h5]; exact H.pos, by rw [h5]; linarith [H.pos]⟩, h5, h6⟩

omit T in
/-- the vertical path does not depend on the choice of the lift of its end point -/
lemma vert_shift {Y : R.Disk} {z z' : ℂ} (hz : z ∈ S (2 * t)) (hz' : z' ∈ S (2 * t))
    (he : Z.Q Y z = Z.Q Y z') {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    Z.Q Y (vert z' r) = Z.Q Y (vert z r) :=
  by
  have h2 := (two_t H).2.1
  obtain ⟨m, hm⟩ := Z.k_min Y z (S_mono h2 hz) z' (S_mono h2 hz') he
  have h3 : z' = z + ((Z.k Y * m : ℤ) : ℂ) := by rw [hm]; push_cast; rfl
  rw [h3, vert_add, Q_add Z.toCovers Y (S2_sub H _ (vert_mem hz h0 h1))]

omit T H in
omit [NeZero p] in
/-- a disk that is not in `C` lies in the surface with its hole filled -/
lemma Od_sub (H : Fine R hn U h P t₀ η t) {C : Set R.Disk} {Y : R.Disk}
    (hY : Y ∉ C) : Od R P (2 * t) Y ⊆ F^[n] ⁻¹' U \ Hole R C := fun z hz =>
  ⟨Od_U H Y hz, fun h1 =>
    by
    obtain ⟨Y', h2, h3⟩ := mem_iUnion₂.1 h1.2
    exact hY (disk_unique hz.1 h3 ▸ h2)⟩

lemma Q_Low {C : Set R.Disk} {Y : R.Disk} (hY : Y ∈ C) : Low (Z.Q Y) (2 * t) (Hole R C) :=
  fun _ hO hC => Q_low T H Z.toCovers hO fun _ hz => hC ⟨hz.2, mem_iUnion₂.2 ⟨Y, hY, hz.1⟩⟩

/-- **[Jas26a, 3.3] for one run**: runs of two kept leaves with the same classes, between disks of
`C` and through disks not in `C`, are homotopic as proper paths of `U_N` with the holes of `C`. -/
theorem run_hom' (hDC : Pseudo.DiskChart) {C : Set R.Disk} {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hℓ' : ℓ' ∈ Z.L) {i i' m : ℕ} (hi : i + m < Z.N ℓ) (hi' : i' + m < Z.N ℓ')
    (he : ∀ r ≤ m, Z.cls ℓ' (i' + r) = Z.cls ℓ (i + r)) (hC : ∀ r < m, Z.src ℓ (i + r + 1) ∉ C)
        (h0 : Z.src ℓ i ∈ C) {Y₂ : R.Disk} (hY₂ : Z.tgt ℓ (i + m) = some Y₂) (h1 : Y₂ ∈ C) :
    OHomV (F^[n] ⁻¹' U) (Hole R C) (run Z ℓ i (i + m)) (run Z ℓ' i' (i' + m)) := by
  have hX' : F^[n] ⁻¹' U \ Tn F K n ⊆ F^[n] ⁻¹' U \ Hole R C := fun z hz => ⟨hz.1,
      fun h => hz.2 h.1⟩
  have hi0 : i < Z.N ℓ := by omega
  have hi0' : i' < Z.N ℓ' := by omega
  have hY : Z.src ℓ' i' = Z.src ℓ i := congrArg Prod.fst (he 0 (Nat.zero_le _))
  have hY₂' : Z.tgt ℓ' (i' + m) = some Y₂ := by rw [← Z.sTgt_cls T H hℓ' hi', he m le_rfl,
      Z.sTgt_cls T H hℓ hi, hY₂]
  obtain ⟨L, hL, θ, θ', σ, τ, a1, a2, a3, a4, a5⟩ := Z.run_sqr T H hDC hℓ hℓ' hX' m hi hi' he (fun
      r hr => Od_sub H (hC r hr)) hY₂
  -- the affine parametrization
  have core : ∀ {ℓ : Fin D.m × ℝ} (_ : ℓ ∈ Z.L) {i : ℕ} (_ : i + m < Z.N ℓ) {θ : ℝ → ℝ},
      Hgt L (Z.c ℓ i) (Z.d ℓ (i + m)) θ → (∀ y ∈ Icc 0 L, lp D.qh (ℓ, θ y) ∈ F^[n]
      ⁻¹' U \ Hole R C) →
      Sqr (F^[n] ⁻¹' U \ Hole R C) (1 / 3) (2 / 3) (fun u => lp D.qh (ℓ, Z.c ℓ i + (3 * u - 1)
          * (Z.d ℓ (i + m) - Z.c ℓ i))) (fun u => lp D.qh (ℓ, θ ((3 * u - 1) * L)))
        (fun _ => lp D.qh (ℓ, Z.c ℓ i)) fun _ => lp D.qh (ℓ, Z.d ℓ (i + m)) := by
    intro ℓ hℓ i hi θ b1 b2
    have hab : Z.c ℓ i ≤ Z.d ℓ (i + m) := by
      have := b1.mem 0 ⟨le_rfl, hL.le⟩
      exact this.1.trans this.2
    have hsub : Icc (Z.c ℓ i) (Z.d ℓ (i + m)) ⊆ Icc (Z.a ℓ) (Z.b ℓ) := Icc_subset_Icc (Z.le_c ℓ hℓ
        i (by omega)) (Z.d_le ℓ hℓ _ hi)
    have hu : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), 3 * u - 1 ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith
        [hu.1], by linarith [hu.2]⟩
    have hu' : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), (3 * u - 1) * L ∈ Icc 0 L := fun u h => ⟨mul_nonneg
        (hu u h).1 hL.le, by nlinarith [(hu u h).2]⟩
    refine (Sqr.repar (f := fun y => lp D.qh (ℓ, y)) (c := Z.c ℓ i) (d := Z.d ℓ (i + m))
        ((Z.leaf_cont hℓ).mono hsub) (fun y hy => ?_) (α := fun u => Z.c ℓ i + (3 * u - 1)
        * (Z.d ℓ (i + m) - Z.c ℓ i))
      (β := fun u => θ ((3 * u - 1) * L)) (by fun_prop) (fun u h => ?_) (b1.cont.comp (by
          fun_prop) hu') (fun u h => b1.mem _ (hu' u h)) ?_ ?_).congr (eqOn_refl _ _)
          (eqOn_refl _ _) (fun _ _ => ?_) fun _ _ => ?_
    · obtain ⟨u, k1, k2⟩ := intermediate_value_Icc hL.le b1.cont (show y ∈ Icc (θ 0) (θ L)
        by rw [b1.zero, b1.one]; exact hy)
      rw [← k2]; exact b2 u k1
    · constructor <;> nlinarith [(hu u h).1, (hu u h).2]
    · rw [show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, zero_mul, zero_mul, b1.zero, add_zero]
    · rw [show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, one_mul, one_mul, b1.one]; ring
    · norm_num
    · norm_num
  have hz1 : ∀ y ∈ Icc 0 L, lp D.qh (ℓ, θ y) ∈ F^[n] ⁻¹' U \ Hole R C := fun y hy => by
    obtain ⟨G, -, g2, g3, -⟩ := a5; have e := g3 y hy; dsimp only at e; rw [← e]; exact g2 0
        ⟨le_rfl, zero_le_one⟩ y hy
  have hz2 : ∀ y ∈ Icc 0 L, lp D.qh (ℓ', θ' y) ∈ F^[n] ⁻¹' U \ Hole R C := fun y hy => by
    obtain ⟨G, -, g2, -, g3, -⟩ := a5; have e := g3 y hy; dsimp only at e; rw [← e]; exact g2 1
        ⟨zero_le_one, le_rfl⟩ y hy
  have k1 := core hℓ hi a1 hz1
  have k2 := core hℓ' hi' a2 hz2
  have k3 := a5.pull (a := 1 / 3) (b := 2 / 3) (α := fun u => (3 * u - 1) * L) (by fun_prop)
      (fun u h => ⟨mul_nonneg (by linarith [h.1]) hL.le, by nlinarith [h.2]⟩) (by norm_num)
      (by norm_num)
  have h13 : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have k4 := Sqr.patch (k1.congr (eqOn_refl _ _) (eqOn_refl _ _) (fun _ _ => by norm_num)
      fun _ _ => by norm_num) k3
    ((k2.congr (eqOn_refl _ _) (eqOn_refl _ _) (fun _ _ => by norm_num) fun _ _ => by
        norm_num).symm h13) h13
  obtain ⟨z, z1, z2, z3⟩ := Mot.slow Z a3
  obtain ⟨w, w1, w2, w3⟩ := Mot.slow Z a4
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c1, c2, c3, c4⟩ := a5.corners hL.le
  have m1 : ∀ Y, ∀ x ∈ S (2 * t), Z.Q Y x ∈ F^[n] ⁻¹' U \ Hole R C :=
    fun Y x hx => hX' (Q_free T Z.toCovers Y (S2_sub H _ hx))
  have key := (k4.congr (eqOn_refl _ _) (eqOn_refl _ _) (fun s hs => (z3 s hs).symm)
      fun s hs => (w3 s hs).symm).wrap ((Z.cont _).mono (S2_sub H _))
    ((Z.cont _).mono (S2_sub H _)) (m1 _) (m1 _)
    (Z.Q_Low T H h0) (Z.Q_Low T H h1) z1 w1 z2 w2
  -- the prolonged paths are the runs
  have fin' : ∀ {ℓ₁ : Fin D.m × ℝ} (_ : ℓ₁ ∈ Z.L) {i₁ : ℕ} (_ : i₁ + m < Z.N ℓ₁) (_ : Z.src ℓ₁ i₁
      = Z.src ℓ i) (_ : Z.tgt ℓ₁ (i₁ + m) = some Y₂) {z₁ w₁ : ℂ}, z₁ ∈ S (2 * t) → w₁ ∈ S (2 * t) →
      Z.Q (Z.src ℓ i) z₁ = lp D.qh (ℓ₁, Z.c ℓ₁ i₁) → Z.Q Y₂ w₁ = lp D.qh (ℓ₁, Z.d ℓ₁ (i₁ + m))
          → ∀ u ∈ Ioo (0 : ℝ) 1,
      wrap (Z.Q (Z.src ℓ i)) (Z.Q Y₂) z₁ w₁ (fun u => lp D.qh (ℓ₁, Z.c ℓ₁ i₁ + (3 * u - 1)
          * (Z.d ℓ₁ (i₁ + m) - Z.c ℓ₁ i₁))) u = run Z ℓ₁ i₁ (i₁ + m) u := by
    intro ℓ₁ hℓ₁ i₁ hi₁ e1 e2 z₁ w₁ hz₁ hw₁ e3 e4 u hu
    have hi₁0 : i₁ < Z.N ℓ₁ := by omega
    obtain ⟨f1, f2, f3, f4⟩ := Z.zend_spec T H hℓ₁ hi₁ e2
    have l1 := Z.lift_start ℓ₁ hℓ₁ i₁ hi₁0
    have l2 := (Z.lift_on ℓ₁ hℓ₁ i₁ hi₁0).eq _ ((Z.J_sub ℓ₁ hℓ₁ i₁ hi₁0).1 ⟨le_rfl,
        Z.c_lt_d ℓ₁ hℓ₁ i₁ hi₁0⟩)
    unfold wrap run
    rw [f1, e1]
    rw [e1] at l2
    split_ifs with g1 g2
    · have := Z.vert_shift H hz₁ (z' := Z.lift ℓ₁ i₁ (Z.c ℓ₁ i₁)) ⟨by rw [l1]; exact H.pos,
        by rw [l1]; linarith [H.pos]⟩ (e3.trans l2.symm) (r := 3 * u) (by linarith [hu.1])
        (by linarith)
      rw [← this]; unfold vert; rw [l1]
    · rfl
    · have := Z.vert_shift H hw₁ f2 (e4.trans f4.symm) (r := 3 * (1 - u)) (by linarith [hu.2])
        (by linarith)
      rw [← this]; unfold vert; rw [f3]
  refine key.congr (fin' hℓ hi rfl hY₂ (z2 0 i0) (w2 0 i0) ?_ ?_) (fin' hℓ' hi' hY hY₂' (z2 1 i1)
      (w2 1 i1) ?_ ?_)
  · rw [z3 0 i0]; change σ (Sqr.thr 0) = _; rw [Sqr.thr_zero, c1, a1.zero]
  · rw [w3 0 i0]; change τ (Sqr.thr 0) = _; rw [Sqr.thr_zero, c3, a1.one]
  · rw [z3 1 i1]; change σ (Sqr.thr 1) = _; rw [Sqr.thr_one, c2, a2.zero]
  · rw [w3 1 i1]; change τ (Sqr.thr 1) = _; rw [Sqr.thr_one, c4, a2.one]

/-! ## 32. The decomposition into runs -/

omit T H in
lemma rend_ex (C : Set R.Disk) {ℓ : Fin D.m × ℝ} {i : ℕ} (hi : i < Z.N ℓ) :
    ∃ j, i ≤ j ∧ (j + 1 = Z.N ℓ ∨ Z.src ℓ (j + 1) ∈ C) :=
  ⟨Z.N ℓ - 1, by omega, .inl (by omega)⟩

omit T H in
lemma rend_spec (C : Set R.Disk) {ℓ : Fin D.m × ℝ} {i : ℕ} (hi : i < Z.N ℓ) :
    i ≤ rend Z C ℓ i ∧
      rend Z C ℓ i < Z.N ℓ ∧
        (rend Z C ℓ i + 1 = Z.N ℓ ∨ Z.src ℓ (rend Z C ℓ i + 1) ∈ C) ∧
          ∀ j, i ≤ j → j < rend Z C ℓ i → Z.src ℓ (j + 1) ∉ C :=
  by
  classical
  have hx := Z.rend_ex C hi
  have e : rend Z C ℓ i = Nat.find hx := by unfold rend; exact dite_eq_left hx
  have h1 := Nat.find_spec hx
  have h2 : Nat.find hx ≤ Z.N ℓ - 1 := Nat.find_min' hx ⟨by omega, .inl (by omega)⟩
  rw [e]
  exact ⟨h1.1, by omega, h1.2, fun j h3 h4 h5 => Nat.find_min hx h4 ⟨h3, .inr h5⟩⟩

omit T H in
lemma rend_eq (C : Set R.Disk) {ℓ ℓ' : Fin D.m × ℝ} (hN : Z.N ℓ' = Z.N ℓ)
    (hs : ∀ i < Z.N ℓ, Z.src ℓ' i = Z.src ℓ i) {i : ℕ} (hi : i < Z.N ℓ) :
    rend Z C ℓ' i = rend Z C ℓ i :=
  by
  obtain ⟨a1, a2, a3, a4⟩ := Z.rend_spec C hi
  obtain ⟨b1, b2, b3, b4⟩ := Z.rend_spec C (ℓ := ℓ') (i := i) (by omega)
  rcases lt_trichotomy (rend Z C ℓ' i) (rend Z C ℓ i) with h1 | h1 | h1
  · rcases b3 with h2 | h2
    · omega
    · rw [hs _ (by omega)] at h2; exact absurd h2 (a4 _ b1 h1)
  · exact h1
  · rcases a3 with h2 | h2
    · omega
    · rw [← hs _ (by omega)] at h2; exact absurd h2 (b4 _ a1 h1)

omit T H in
/-- **The decomposition into runs depends on the walk only.** -/
theorem runs_eq (C : Set R.Disk) {ℓ ℓ' : Fin D.m × ℝ} (hN : Z.N ℓ' = Z.N ℓ)
    (hs : ∀ i < Z.N ℓ, Z.src ℓ' i = Z.src ℓ i) : runs Z C ℓ' = runs Z C ℓ :=
  by
  classical
  unfold runs
  rw [hN]
  have h1 :
    (List.range (Z.N ℓ)).filter (fun i => Z.src ℓ' i ∈ C) =
      (List.range (Z.N ℓ)).filter fun i => Z.src ℓ i ∈ C :=
    List.filter_congr fun i hi => by rw [hs i (List.mem_range.1 hi)]
  rw [h1]
  exact
    List.map_congr_left fun i hi => by
      rw [Z.rend_eq C hN hs (List.mem_range.1 (List.mem_filter.1 hi).1)]

omit T H in
lemma mem_runs {C : Set R.Disk} {ℓ : Fin D.m × ℝ} {r : ℕ × ℕ} :
    r ∈ runs Z C ℓ ↔ r.1 < Z.N ℓ ∧ Z.src ℓ r.1 ∈ C ∧ r.2 = rend Z C ℓ r.1 :=
  by
  classical
  unfold runs
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_filter.1 hi
    exact ⟨List.mem_range.1 this.1, by simpa using this.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact
      ⟨r.1, List.mem_filter.2 ⟨List.mem_range.2 h1, by simpa using h2⟩,
        Prod.ext rfl h3.symm⟩

/--
**The walk determines the classes of the runs**, for every set `C` of disks that are not filled.
The last disk of the run must exist and lie in `C`; for a run that is not the last one this is
automatic
(`run_end`). -/
theorem run_hom (hDC : Pseudo.DiskChart) {C : Set R.Disk} {ℓ ℓ' : Fin D.m × ℝ}
    (hℓ : ℓ ∈ Z.L) (hℓ' : ℓ' ∈ Z.L) (hN : Z.N ℓ' = Z.N ℓ)
    (hs : ∀ i < Z.N ℓ, Z.cls ℓ' i = Z.cls ℓ i) {r : ℕ × ℕ} (hr : r ∈ runs Z C ℓ)
    {Y : R.Disk} (hY : Z.tgt ℓ r.2 = some Y) (hYC : Y ∈ C) :
    OHomV (F^[n] ⁻¹' U) (Hole R C) (run Z ℓ' r.1 r.2) (run Z ℓ r.1 r.2) :=
  by
  obtain ⟨h1, h2, h3⟩ := Z.mem_runs.1 hr
  obtain ⟨a1, a2, -, a4⟩ := Z.rend_spec C h1
  rw [← h3] at a1 a2 a4
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le a1
  have :=
    Z.run_hom' T H hDC (C := C) hℓ hℓ' (i := r.1) (i' := r.1) (m := m) (by omega) (by omega)
      (fun j hj => hs _ (by omega)) (fun j hj => a4 _ (by omega) (by omega)) h2 (hm ▸ hY)
      hYC
  rw [← hm] at this
  exact this.symm

omit T H in
lemma run_end {C : Set R.Disk} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hlast : ∃ Y ∈ C, Z.tgt ℓ (Z.N ℓ - 1) = some Y) {r : ℕ × ℕ} (hr : r ∈ runs Z C ℓ) :
    ∃ Y ∈ C, Z.tgt ℓ r.2 = some Y :=
  by
  obtain ⟨h1, h2, h3⟩ := Z.mem_runs.1 hr
  obtain ⟨a1, a2, a3, -⟩ := Z.rend_spec C h1
  rw [← h3] at a1 a2 a3
  by_cases h4 : r.2 + 1 = Z.N ℓ
  · rw [show r.2 = Z.N ℓ - 1 by omega]; exact hlast
  · exact ⟨_, a3.resolve_left h4, Z.tgt_src ℓ hℓ _ (by omega)⟩

/--
**[Jas26a, 3.3], at time `m ≤ n`: the walk determines the classes of the time-`m` segments.** Let
`ℓ`, `ℓ'` be kept leaves with the same walk, `ℓ` not escaping. Then they have the same runs at
time
`m`; corresponding runs are homotopic as proper paths of `U_N \ A_m`; and the same runs are
non-trivial.
-/
theorem same_runs (hDC : Pseudo.DiskChart) {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hℓ' : ℓ' ∈ Z.L)
    (hw : (List.range (Z.N ℓ')).map (Z.cls ℓ') = (List.range (Z.N ℓ)).map (Z.cls ℓ))
    (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {m : ℕ} (hm : m ≤ n) :
    runs Z (Ct R m) ℓ' = runs Z (Ct R m) ℓ ∧
      (∀ r ∈ runs Z (Ct R m) ℓ,
          OHomV (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ' r.1 r.2) (run Z ℓ r.1 r.2)) ∧
        nruns Z m ℓ' = nruns Z m ℓ :=
  by
  classical
  obtain ⟨hN, hs⟩ := walk_iff hw
  have h1 := Z.runs_eq (Ct R m) hN fun i hi => congrArg Prod.fst (hs i hi)
  have hlast : ∃ Y ∈ Ct R m, Z.tgt ℓ (Z.N ℓ - 1) = some Y :=
    by
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hor
    obtain ⟨j, rfl⟩ := Z.tgt_last hℓ hY
    exact ⟨_, prim_Ct R hn m j, hY⟩
  have h2 :
    ∀ r ∈ runs Z (Ct R m) ℓ,
      OHomV (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ' r.1 r.2) (run Z ℓ r.1 r.2) :=
    fun r hr => by
    obtain ⟨Y, h3, h4⟩ := Z.run_end hℓ hlast hr
    have := Z.run_hom T H hDC hℓ hℓ' hN hs hr h4 h3
    rwa [Hole_Ct R hm] at this
  refine ⟨h1, h2, ?_⟩
  unfold nruns
  rw [h1]
  refine List.filter_congr fun r hr => ?_
  have h3 := h2 r hr
  have h4 :
    OTriv (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ' r.1 r.2) ↔
      OTriv (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ r.1 r.2) :=
    ⟨fun h O hO hK => by obtain ⟨δ, k1, k2⟩ := h O hO hK; exact ⟨δ, h3.symm.trans k1, k2⟩,
      fun h O hO hK => by obtain ⟨δ, k1, k2⟩ := h O hO hK; exact ⟨δ, h3.trans k1, k2⟩⟩
  simp only [h4]

/-- The runs of a leaf that does not escape are proper paths of `U_N \ A_m`. -/
theorem run_path (hDC : Pseudo.DiskChart) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {m : ℕ} (hm : m ≤ n) {r : ℕ × ℕ}
    (hr : r ∈ runs Z (Ct R m) ℓ) :
    AlignM.OPath (Tn F K m) (run Z ℓ r.1 r.2) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, run Z ℓ r.1 r.2 u ∈ F^[n] ⁻¹' U :=
  by
  have h1 := (Z.same_runs T H hDC hℓ hℓ rfl hor hm).2.1 r hr
  exact ⟨h1.ohom.left, fun u hu => h1.memL hu⟩

open AlignActual (rep nrun tlen tseg) in
/--
**The field `same` of `AmpFinal.Align`** for actual maps, with `tlen`, `tseg` of
`MLC/AlignActualA.lean`. `X`, `Ln`: the marking at time `m` and the landing of paths, both proved
in `MLC/AlignModel.lean`
(`AlignM.Mk.idn`, `AlignM.lands`). -/
theorem same_tseg (hDC : Pseudo.DiskChart) (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) {a : ℂ} (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p)
    {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hℓ' : ℓ' ∈ Z.L)
    (hw : (List.range (Z.N ℓ')).map (Z.cls ℓ') = (List.range (Z.N ℓ)).map (Z.cls ℓ))
    (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {m : ℕ} (hm : m ≤ n) {hh : ℂ → ℂ} {kk : ℕ → ℂ → ℂ}
    (X : AlignM.Ident hh (kk m) (AlignM.DT a p m) (Tn F K m) (F^[n] ⁻¹' U))
    (Ln : AlignM.Lands (AlignM.DT a p m)) :
    tlen Z m ℓ' = tlen Z m ℓ ∧
      ∀ j < tlen Z m ℓ,
        AmpFinal.Hom ((AlignM.sys hS hBJ a p φ Mo).Fl m) (tseg Z a kk m ℓ' j)
          (tseg Z a kk m ℓ j) :=
  by
  classical
  obtain ⟨-, h2, h3⟩ := Z.same_runs T H hDC hℓ hℓ' hw hor hm
  refine ⟨congrArg List.length h3, fun j hj => ?_⟩
  have e : nrun Z m ℓ' j = nrun Z m ℓ j := by unfold nrun; rw [h3]
  have hr : nrun Z m ℓ j ∈ runs Z (Ct R m) ℓ :=
    by
    have h4 : nrun Z m ℓ j = (nruns Z m ℓ)[j]'hj := List.getD_eq_getElem _ _ hj
    rw [h4]; exact (List.mem_filter.1 (List.getElem_mem hj)).1
  have h5 := h2 _ hr
  have rs :
    ∀ {γ : ℝ → ℂ},
      AlignM.OPath (Tn F K m) γ →
        (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) →
          AlignM.Rd (kk m) (AlignM.DT a p m) γ (rep (kk m) (AlignM.DT a p m) γ) :=
    fun {γ} h6 h7 =>
    by
    have h8 : ∃ x, AlignM.Rd (kk m) (AlignM.DT a p m) γ x := AlignM.Rd.exists_ X Ln h6 h7
    have h9 : rep (kk m) (AlignM.DT a p m) γ = h8.choose := by
      unfold rep
      exact dite_eq_left h8
    rw [h9]; exact h8.choose_spec
  unfold tseg
  rw [e]
  exact
    AlignM.hom_inc hS hBJ φ Mo
      (AlignM.Rd.same X Ln h5 (rs h5.ohom.left fun u hu => h5.memL hu)
        (rs h5.ohom.right fun u hu => h5.memR hu))

end SegData
end MLC.Surf
