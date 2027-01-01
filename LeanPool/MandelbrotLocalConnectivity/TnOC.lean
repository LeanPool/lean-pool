/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOB
public import LeanPool.MandelbrotLocalConnectivity.NoSizeB

/-! # The tuning data, package O, III: the small filled Julia sets

Paper proof: `notes-review/TunPackages-proof.md`, O3 and O4.
* `Sys.cardSat`, `Sys.ne_quarter`, `Sys.ne_card`, `Sys.attached_iff`;
* `KK T w y`: the small filled Julia set of the word `w`; `Sys.hdat`: hybrid data at every point
  of a word that is not a satellite root;
* **`Sys.small : SmallP T (KK T)`**, `Sys.touch`, `Sys.tuning`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill comp_snoc wordPeriod_snoc)
open MLC.PrimCopy (CardSat OffRootP SmallP TuningClassP)
open MLC.Pseudo (Lands)
open MLC.Annul (wordPeriod_pos)
open MLC.Btt (Phi Rb Yb)

variable {n m p q : ℕ} {t t' s s' : ℝ} {r u c β : ℂ} {U V N : Set ℂ} {ψ : ℂ → ℂ}

/-! ## 1. The dichotomy for hybrid data, and data at the root of a primitive copy -/

lemma hdat_bet {y : M} (hp0 : 0 < p) (A : Lev.Dat Rb c p y U V N ψ β)
    (h : Function.minimalPeriod (f c) β < p) : Bet c p U β :=
  by
  obtain ⟨d, h1, h2, h3⟩ := (per_lt hp0 A.fix).1 h
  exact
    ⟨A.mem, A.fix,
      conn_pull (K_compact hyps.riem hp0 A.ql) (A.cont.mono A.sub) (A.inj.mono A.sub)
        (by rw [A.img]; exact hyps.mcm.beta y y.property _ A.land) A.mem,
      fun i k hik hk => A.rule i (hik.trans hk) k hk hik.ne, 0, d, h1, h2,
      not_disjoint_iff.2 ⟨β, ⟨β, A.mem, rfl⟩, ⟨β, A.mem, h3⟩⟩⟩

lemma hdat_dis {y : ℂ} (hp0 : 0 < p) (A : Lev.Dat Rb c p y U V N ψ β)
    (h : ¬Function.minimalPeriod (f c) β < p) : Dis c p U := fun i k hik hk =>
  disjoint_left.2 fun z h1 h2 =>
    h
      ((per_lt hp0 A.fix).2
        ⟨k - i, by omega, by omega,
          by
          obtain ⟨e1, e2⟩ := A.rule i (hik.trans hk) k hk hik.ne z ⟨h1, h2⟩
          have h5 : (f c)^[p - i] ((f c)^[k] β) = (f c)^[p - i] ((f c)^[i] β) := by
            rw [← e2, e1]
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show p - i + k = k - i + p by omega, show p - i + i = p by omega,
            Function.iterate_add_apply, A.fix] at h5
          exact h5⟩)

/-- two of the little sets meet in repelling points of `f_c^n` -/
lemma hdat_meet {y : M} (hp0 : 0 < p) (A : Lev.Dat Rb c p y U V N ψ β) {i j : ℕ}
    (hi : i < p) (hj : j < p) (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ (f c)^[i] '' Kf (f c)^[p] U ∩ (f c)^[j] '' Kf (f c)^[p] U) :
    (f c)^[p] z = z ∧ 1 < ‖deriv (f c)^[p] z‖ :=
  by
  have h : Function.minimalPeriod (f c) β < p :=
    by
    by_contra h
    have D := hdat_dis hp0 A h
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact disjoint_left.1 (D i j h1 hj) hz.1 hz.2
    · exact disjoint_left.1 (D j i h1 hi) hz.2 hz.1
  have B := hdat_bet hp0 A h
  have h1 := (small_per hyps.mcm hp0 A.ql A.conn (Or.inr ⟨β, B⟩) A.mem A.fix h.ne).1
  rw [(A.rule i hi j hj hij z hz).1]
  exact ⟨by rw [comm_iter, A.fix], by rw [mult_shift hp0 A.fix]; exact h1⟩

/-- hybrid data for a restriction of disjoint type -/
lemma hdat_of_dis {y : M} (hn : 0 < n) (h : HRes c n y) (hQ : QL (f c)^[n] U V)
    (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U) (hK : IsConnected (Kf (f c)^[n] U)) (D : Dis c n U) :
    ∃ N ψ β, HDat c n y U V N ψ β ∧ ¬Function.minimalPeriod (f c) β < n :=
  by
  obtain ⟨U₂, V₂, hQ₂, k0, kK, kH⟩ := h
  rw [← McL.mcM71 n c U V U₂ V₂ hn hQ hQ₂ h0 hK k0] at kH
  obtain ⟨N, ψ, H, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := kH
  have himg : ψ '' Kf (f c)^[n] U = fill (y : ℂ) := a8
  have hT := topQL hQ
  obtain ⟨w, w1, w2, -⟩ := itf.ray_zero y.property
  have hwK : w ∈ fill (y : ℂ) :=
    by
    refine (Bornology.isBounded_singleton (x := w)).subset ?_
    rintro _ ⟨k, rfl⟩; exact Function.iterate_fixed w1 k
  rw [← himg] at hwK
  obtain ⟨β, hβ, rfl⟩ := hwK
  have hf : (f c)^[n] β = β :=
    a4 (a2 (Kf_maps hβ)) (a2 hβ) (by rw [a7 _ (a2 hβ) (a2 (Kf_maps hβ)), w1])
  refine
    ⟨N, ψ, β,
      ⟨⟨hT, h0, hK, a1, a2, a3, a4, a7, himg, hβ, hf, w2, fun i hi j hj hij z hz => ?_⟩,
        ⟨H, a1, a3, a4, a5⟩, (ae_restrict_iff' a1.measurableSet).1 a6,
        (ae_restrict_iff' (K_compact hyps.riem hn hT).isClosed.measurableSet).1 a9⟩,
      fun h => ?_⟩
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (disjoint_left.1 (D i j h1 hj) hz.1 hz.2).elim
    · exact (disjoint_left.1 (D j i h1 hi) hz.2 hz.1).elim
  · obtain ⟨d, h1, h2, h3⟩ := (per_lt hn hf).1 h
    exact disjoint_left.1 (D 0 d h1 h2) ⟨β, hβ, rfl⟩ ⟨β, hβ, h3⟩

/-- hybrid data at every point of a copy that is not a satellite root -/
theorem hdat_all (P : Po n t t' r) {τ : M → M} (T : Tuned n t t' r τ) {y : M}
    (hy : (y : ℂ) ≠ 1 / 4 ∨ ¬SameOrb t t') :
    ∃ U V N ψ β,
      HDat (τ y : M) n y U V N ψ β ∧
        (SameOrb t t' ↔ Function.minimalPeriod (f (τ y : M)) β < n) :=
  by
  have hn := npos P
  have h1 : HRes (τ y : M) n y :=
    T.cls y (hy.imp_left fun h e => h (congrArg Subtype.val e))
  have hm : ((τ y : M) : ℂ) ∈ Co n t t' r := by rw [← T.img]; exact ⟨_, ⟨y, rfl⟩, rfl⟩
  by_cases hr : ((τ y : M) : ℂ) = r
  · have e : y = q4 := T.inj (Subtype.ext (hr.trans T.root.symm))
    have hs := hy.resolve_left fun h => h (congrArg Subtype.val e)
    obtain ⟨U, V, a1, a2, a3⟩ := resRoot n t t' r P hs
    rw [← hr] at a1 a2 a3
    obtain ⟨N, ψ, β, D, h2⟩ := hdat_of_dis hn h1 a1 a2.1 a2.2.1 a3
    exact ⟨U, V, N, ψ, β, D, iff_of_false hs h2⟩
  · exact exists_hdat P hm hr h1

/-- the filled Julia set of the composed data -/
lemma hdat_img {x y : M} {U' V' N₂ : Set ℂ} {φ : ℂ → ℂ} {β' : ℂ} (hn : 0 < n) (hq : 2 ≤ q)
    (A : HDat c n x U V N ψ β) (B : HDat x q y U' V' N₂ φ β') :
    Kn c (n * q) ⊆ Kf (f c)^[n] U ∧ ψ '' Kn c (n * q) = Kf (f x)^[q] U' :=
  by
  obtain ⟨W, W', N₃, γ, D, h1, h2, h3, h4, h5⟩ := dat_comp hn hq x.property y.property A.dat B.dat
  have hp : 0 < n * q := Nat.mul_pos hn (by omega)
  have e : Kn c (n * q) = Kf (f c)^[n * q] W :=
    kn_of hp (ql_of_top hyps.riem hp D.ql) D.zero D.conn
  rw [e]
  refine ⟨h3, Subset.antisymm h4.image_subset fun w hw => ?_⟩
  have h6 : φ w ∈ (φ ∘ ψ) '' Kf (f c)^[n * q] W :=
    by rw [D.img, ← B.dat.img]; exact mem_image_of_mem _ hw
  obtain ⟨z, hz, hz'⟩ := h6
  exact ⟨z, hz, B.dat.inj (B.dat.sub (h4 hz)) (B.dat.sub hw) hz'⟩

/-! ## 2. The filled Julia set -/

lemma fill_eq (c : ℂ) : fill c = {z | FinOrb.Gr c z = 0} := RootActual.Kf_eq c

lemma fill_compact (hc : c ∈ M) : IsCompact (fill c) := by
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_ball.subset (fill_ball hc))
  rw [fill_eq]; exact isClosed_eq (Delay.Gr_continuous c) continuous_const

lemma fill_connected (hc : c ∈ M) : IsConnected (fill c) := by
  refine ⟨⟨0, zero_fill hc⟩, ?_⟩
  rw [fill_eq]; exact McL.K_conn (Gr_eq_zero hc)

lemma fill_image (c : ℂ) : f c '' fill c = fill c := by
  have h1 : ∀ z, f c z ∈ fill c ↔ z ∈ fill c := fun z => by
    rw [fill_eq, mem_ofPred_eq, mem_ofPred_eq]
    have := Gr_iter c z 1
    rw [Function.iterate_one] at this
    rw [this]; simp
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact (h1 w).2 hw
  · intro hz
    obtain ⟨w, hw⟩ := IsSquare.exists_sq (z - c) (IsAlgClosed.isSquare _)
    have e : f c w = z := by change w ^ 2 + c = z; rw [← hw]; ring
    exact ⟨w, (h1 w).1 (by rw [e]; exact hz), e⟩

/-! ## 3. The set `𝒦` -/

/-- the small filled Julia set of the word `w` -/
def KK (T : TuningData) : List T.P → M → Set ℂ
  | [], y => FJ y
  | i :: w, y => Kn (T.comp (i :: w) y : M) (T.wordPeriod (i :: w))

lemma kk_snoc (T : TuningData) (w : List T.P) (i : T.P) (y : M) :
    KK T (w ++ [i]) y = Kn (T.comp (w ++ [i]) y : M) (T.wordPeriod (w ++ [i])) := by
  cases w <;> rfl

namespace Sys
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a')
include S

lemma ne_card (i : T.P) (x : M) : ((T.τ i x : M) : ℂ) ∉ Card := (co_card (S.po i) (S.mem i x)).1
lemma ne_quarter (i : T.P) (x : M) : ((T.τ i x : M) : ℂ) ≠ 1 / 4 := (co_card (S.po i) (S.mem i x)).2

/-- **the components attached to the main cardioid** -/
theorem cardSat : CardSat T := fun s hs => by
  cases s with
  | nil => exact absurd rfl hs
  | cons j s =>
    constructor
    · intro h
      by_cases h1 : s = []
      · subst h1
        exact ⟨j, (S.sat j).2 (by_contra fun h2 => prim_root (S.po j) h2 h), rfl⟩
      · exfalso
        have h2 := PrimCopy.comp_ne_quarter S.ne_quarter h1 ⟨1 / 4, quarter_mem_M⟩
        have h3 := ne_root h2 (i := j)
        rw [PrimCopy.card_eq] at h
        have h4 : T.root (j :: s) ∈ Chart.cardioid '' closedBall 0 1 :=
          by
          refine
            closure_minimal (image_mono ball_subset_closedBall)
              ((isCompact_closedBall _ _).image ?_).isClosed h
          unfold Chart.cardioid; fun_prop
        obtain ⟨μ, hμ, e⟩ := h4
        have h5 := cardioid_cycle μ
        rw [e] at h5
        have h6 :=
          Fbr.ren_repels (renorm_off (S.po j) (S.mem j _) h3) one_pos (T.two_le_period j)
            h5.fix
        have h7 := h5.mult
        change deriv (f (T.τ j _ : M))^[1] _ = _ at h7
        rw [h7] at h6
        exact absurd h6 (not_lt.2 (mem_closedBall_zero_iff.1 hμ))
    · rintro ⟨k, hk, e⟩
      obtain rfl := NoSize.head_eq e
      have h1 : s = [] := by
        cases s with
        | nil => rfl
        | cons l s =>
          exfalso
          have h1 := PrimCopy.center_mem (j :: l :: s)
          rw [e] at h1
          obtain ⟨_, ⟨x, hx, rfl⟩, e'⟩ := h1
          have h2 : x = T.comp (l :: s) ⟨0, zero_mem_M⟩ :=
            T.inj j (Subtype.val_injective e')
          have hx : (x : ℂ) ∈ Card := hx
          rw [h2] at hx
          exact S.ne_card l _ hx
      subst h1
      obtain ⟨l, hl, e⟩ := sat_root (S.po j) (S.max j) ((S.sat j).1 hk)
      rw [e]
      refine PrimCopy.cardioid_closure ?_
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
      exact (hl.norm'_eq_one (by have := T.two_le_period j; omega)).le

lemma attached_iff (w : List T.P) (i : T.P) : Prim.Attached T (w ++ [i]) ↔ T.satellite i :=
  ⟨fun h => by_contra fun h1 => NoSize.not_attached S.cardSat S.ne_quarter S.ne_card w h1 h,
    NoSize.attached S.cardSat S.ne_card w⟩

/-- hybrid data at the points of a word -/
theorem hdat (hT : Tun.DHT) (w : List T.P) (i : T.P) {y : M}
    (hy : (y : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i) :
    ∃ U V N ψ β,
      HDat (T.comp (w ++ [i]) y : M) (T.wordPeriod (w ++ [i])) y U V N ψ β ∧
        KK T (w ++ [i]) y = Kf (f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] U ∧
          (T.satellite i ↔
            Function.minimalPeriod (f (T.comp (w ++ [i]) y : M)) β <
              T.wordPeriod (w ++ [i])) :=
  by
  obtain ⟨s, s', P, h, h1⟩ := S.word hT w i
  obtain ⟨U, V, N, ψ, β, D, h2⟩ := hdat_all P h (hy.imp_right fun h3 h4 => h3 (h1.1 h4))
  have hp := npos P
  refine ⟨U, V, N, ψ, β, D, ?_, h1.symm.trans h2⟩
  rw [kk_snoc]
  exact kn_of hp (ql_of_top hyps.riem hp D.dat.ql) D.dat.zero D.dat.conn

lemma off {v : List T.P} {y : M} (h : OffRootP T v y) :
    v = [] ∨ ∃ w i, v = w ++ [i] ∧ ((y : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i) :=
  by
  rcases List.eq_nil_or_concat v with h1 | ⟨w, i, rfl⟩
  · exact Or.inl h1
  · refine Or.inr ⟨w, i, by simp, ?_⟩
    rcases h with h | h | h
    · simp at h
    · exact Or.inl h
    · exact
        Or.inr fun h2 => h (by rw [List.concat_eq_append]; exact (S.attached_iff w i).2 h2)

/-- the next level -/
lemma next (hT : Tun.DHT) {w : List T.P} {i : T.P} {y : M}
    (hy : (y : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i) {U V N : Set ℂ} {ψ : ℂ → ℂ} {β : ℂ}
    (hw : 0 < T.wordPeriod w)
    (A : HDat (T.comp w (T.τ i y) : M) (T.wordPeriod w) (T.τ i y : M) U V N ψ β) :
    KK T (w ++ [i]) y ⊆ Kf (f (T.comp w (T.τ i y) : M))^[T.wordPeriod w] U ∧
      ψ '' KK T (w ++ [i]) y = KK T [i] y :=
  by
  obtain ⟨U', V', N', φ, β', B, h1, -⟩ := S.hdat hT [] i hy
  have e : T.wordPeriod ([] ++ [i]) = T.period i := by simp [TuningData.wordPeriod]
  rw [e] at B h1
  have h2 := hdat_img hw (T.two_le_period i) A (y := y) B
  rw [kk_snoc, comp_snoc, wordPeriod_snoc]
  exact ⟨h2.1, h2.2.trans h1.symm⟩

theorem small (hT : Tun.DHT) : SmallP T (KK T)
    where
  compact v y
    h := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · exact fill_compact y.property
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      rw [e]; exact K_compact hyps.riem (wordPeriod_pos _) D.dat.ql
  conn v y
    h := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · exact fill_connected y.property
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      rw [e]; exact D.dat.conn
  full v y
    h := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · exact RootActual.Kf_full y
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      have hg := Pseudo.f_iter_diff (T.comp (w ++ [i]) y : M) (T.wordPeriod (w ++ [i]))
      have hQ : QE _ _ _ _ := ql_of_top hyps.riem (wordPeriod_pos _) D.dat.ql
      rw [e];
      exact
        Sides.full_iff (McL.QE.compact hQ hg.continuous)
          (McL.QE.full hQ hg.continuous (HC.isOpenMap_iter _ _))
  zero_mem v y
    h := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · exact zero_fill y.property
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      rw [e]; exact D.dat.zero
  cyc v y
    h := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · exact fill_image y
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      rw [e]
      refine Subset.antisymm (image_subset_iff.2 fun z hz => Kf_maps hz) fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := K_surj hyps.riem (wordPeriod_pos _) D.dat.ql hz
      exact ⟨x, hx, rfl⟩
  meet v y h j hj k hk hjk z
    hz := by
    rcases S.off h with rfl | ⟨w, i, rfl, h1⟩
    · simp [TuningData.wordPeriod] at hj hk; omega
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w i h1
      rw [e] at hz
      exact hdat_meet (wordPeriod_pos _) D.dat hj hk hjk hz
  nested w i y
    h :=
    by
    have h1 : (y : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i :=
      h.elim (fun h => by simp at h)
        (Or.imp_right fun h2 h3 => h2 ((S.attached_iff w i).2 h3))
    rcases List.eq_nil_or_concat w with rfl | ⟨w, j, rfl⟩
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT [] i h1
      rw [e]; exact K_fill (wordPeriod_pos _) D.dat.ql
    · rw [List.concat_eq_append]
      obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w j (Or.inl (S.ne_quarter i y))
      rw [e]; exact (S.next hT h1 (wordPeriod_pos _) D).1
  conj w y
    h := by
    rcases S.off h with rfl | ⟨w, j, rfl, h1⟩
    · refine ⟨id, injOn_id _, fun u _ => rfl, ?_⟩
      rintro i x rfl -
      rw [image_id]; rfl
    · obtain ⟨U, V, N, ψ, β, D, e, -⟩ := S.hdat hT w j h1
      rw [e]
      refine
        ⟨ψ, D.dat.inj.mono D.dat.sub, fun u hu =>
          D.dat.conj u (D.dat.sub hu) (D.dat.sub (Kf_maps hu)), ?_⟩
      rintro i x rfl h2
      have h3 : (x : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i :=
        h2.elim (fun h => by simp at h)
          (Or.imp_right fun h2 h3 => h2 ((S.attached_iff [] i).2 h3))
      exact (S.next hT h3 (wordPeriod_pos _) D).2
  prime i hi y j hj k hk
    hjk := by
    have h1 : ¬T.satellite i := fun h => hi ((S.attached_iff [] i).2 h)
    obtain ⟨U, V, N, ψ, β, D, e, h2⟩ := S.hdat hT [] i (y := y) (Or.inr h1)
    have e' : T.wordPeriod ([] ++ [i]) = T.period i := by simp [TuningData.wordPeriod]
    rw [e'] at D e h2
    have h3 := hdat_dis (by have := T.two_le_period i; omega) D.dat fun h => h1 (h2.2 h)
    rw [List.nil_append] at e
    rw [e]
    rcases lt_or_gt_of_ne hjk with h | h
    · exact h3 j k h hk
    · exact (h3 k j h hj).symm

/-- satellite letters are of touching type -/
theorem touch (hT : Tun.DHT) : Primitive.SatTouch T (KK T) := fun i hi x hx => by
  obtain ⟨U, V, N, ψ, β, D, e, h2⟩ := S.hdat hT [] i (y := x) (Or.inl hx)
  have e' : T.wordPeriod ([] ++ [i]) = T.period i := by simp [TuningData.wordPeriod]
  rw [e'] at D e h2
  obtain ⟨j, k, h3, h4, h5⟩ := (hdat_bet (by have := T.two_le_period i; omega) D.dat (h2.1 hi)).some
  rw [List.nil_append] at e
  rw [e]
  exact ⟨j, h3.trans h4, k, h4, h3.ne, h5⟩

/-- the classes of the restrictions at the points of a primitive copy -/
theorem tuning (hT : Tun.DHT) : TuningClassP T (KK T) := fun w i hi y => by
  have h1 : ¬ T.satellite i := fun h => hi ((S.attached_iff w i).2 h)
  obtain ⟨U, V, N, ψ, β, D, e, h2⟩ := S.hdat hT w i (y := y) (Or.inr h1)
  have hp := wordPeriod_pos (w ++ [i])
  obtain ⟨U₁, V₁, b1, b2⟩ := D.hres hp
  exact ⟨U₁, V₁, b1, b2, by rw [kk_snoc]; exact (kn_of hp b1 b2.1 b2.2.1).symm⟩

end Sys

end MLC.Tn
