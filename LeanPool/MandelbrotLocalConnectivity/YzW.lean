/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzV
public import LeanPool.MandelbrotLocalConnectivity.YzK
public import TauCeti.Topology.Continuum
public import LeanPool.MandelbrotLocalConnectivity.YzL

/-! # Exhaustion (`exh`)

Paper proof: `notes-review/Yoccoz-proof.md`, section 9. `K = ⋂ closure Q_m` is a continuum in `M`,
in `W ∪ {r}`.
* `Tg`: the graph of depth `k` without `α` and the low parts of the rays at `α`; `Base.near_al`:
  it stays away from `α(c)`, locally uniformly in `c`; `Pz.tg_star`: the component of `α` in its
  complement is in the star;
* `Base.off_K`: `K ∩ W` does not meet the graphs `𝒢_m` (else the critical orbit of `d` would end
  at `α`);
* `Base.K_rep`: `K ∩ W ⊆ Mrep` (transport of a periodic critical nest, and of a finite critical
  orbit, to `d`);
* `exh : Exh`: with `RootOff`, `r ∉ K`, so `K` is a compact part of all `Q_n`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {c d u : ℂ} {k m n : ℕ}

lemma fiber_inf {S : Set ℂ} (hS : S.Finite) {x : ℕ → ℂ} (h : ∀ s, x s ∈ S) :
    ∃ y ∈ S, {s | x s = y}.Infinite := by
  by_contra! h'
  have h1 : (⋃ y ∈ S, {s | x s = y}).Finite := hS.biUnion fun y hy => h' y hy
  exact infinite_univ (h1.subset fun s _ => mem_biUnion (h s) (show x s = x s from rfl))

/-- the graph without the rays near `α` -/
def Tg (Θ : Finset ℝ) (α : ℂ → ℂ) (k : ℕ) (c : ℂ) : Set ℂ :=
  {w | w ∈ G Θ k c ∧ w ≠ α c ∧ ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → t < (1 / 2) ^ k → w ≠ dyr Yb c θ t}

/-- **the component of `α` is in the star** -/
lemma Pz.tg_star (Z : Pz Θ d (α d)) :
    connectedComponentIn (Tg Θ α k d)ᶜ (α d) ⊆ Sk Θ d (α d) k :=
  by
  have X := Z.dyn
  have hαT : α d ∈ (Tg Θ α k d)ᶜ := fun h => h.2.1 rfl
  have hdr : ∀ {θ t : ℝ}, 0 < t → dyr Yb d θ t = Rb d θ t := fun ht => dyr_eq Z.hc _ ht
  have hpos : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hlow : ∀ w ∈ connectedComponentIn (Tg Θ α k d)ᶜ (α d), Gr d w < (1 / 2) ^ k :=
    fun w hw => by
    by_contra! h
    obtain ⟨x, hx, e⟩ :=
      isPreconnected_connectedComponentIn.intermediate_value (mem_connectedComponentIn hαT)
        hw X.gc.continuousOn ⟨by rw [Gr_fill Z.αK]; exact hpos.le, h⟩
    refine
      connectedComponentIn_subset _ _ hx
        ⟨Z.G_iff.2 (Or.inl e), fun h1 => ?_, fun θ _ t ht ht' h1 => ?_⟩
    · rw [h1, Gr_fill Z.αK] at e; exact hpos.ne e
    · rw [h1, hdr ht, X.gr _ _ ht] at e; exact ht'.ne e
  refine
    to_sk isPreconnected_connectedComponentIn (mem_connectedComponentIn hαT) fun w hw h =>
      ?_
  have hl := hlow w hw
  rcases h with h | ⟨φ, y, hy, h1, h2, h3⟩
  · exact absurd h (not_le.2 hl)
  have hy : y ≠ α d := hy
  refine
    connectedComponentIn_subset _ _ hw
      ⟨Z.H_sub (Or.inr ⟨φ, y, mem_univ _, h1, h2, h3⟩) hl, fun e => ?_,
        fun θ hθ t ht ht' e => ?_⟩
  · rcases h3 with h3 | ⟨s, hs, h3⟩
    · exact hy (h3.symm.trans e)
    · exact X.esc φ s hs (by rw [show Rb d φ s = α d from h3.trans e]; exact Z.αK)
  · rw [hdr ht] at e
    rcases h3 with h3 | ⟨s, hs, h3⟩
    · exact X.esc θ t ht (by rw [← e, show w = y from h3]; exact Z.ang_K h1 h2)
    · obtain ⟨-, m, hm⟩ := (X.inj φ θ s t hs ht).1 (h3.trans e)
      have h4 := Z.land θ hθ
      rw [hm] at h4
      exact hy (Dyn.ld_unique (X.ld_add m h2) h4)

namespace Base
variable (B : Base Θ W α)
include B

lemma al_cont : ContinuousOn α W := B.hol.continuousOn

/-- the rays at `α` land uniformly -/
lemma land_unif (hu : u ∈ W) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ᶠ c in 𝓝 u, ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → t < δ → dyr Yb c θ t ∈ ball (α u) ρ :=
  by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 B.opn u hu
  obtain ⟨ψ, N, X⟩ :=
    exists_ext (s := 0) B hrW isOpen_ball
      ((convex_ball u r).isSimplyConnected ⟨u, mem_ball_self hr⟩)
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_ball)) (mem_ball_self hr)
      (by simp)
  have h1 : ContinuousAt (fun p : ℂ × ℂ => N.H (ψ p.1) p.2) (u, α u) :=
    ContinuousAt.comp (g := fun p : ℂ × ℂ => N.H p.1 p.2) (f := fun p : ℂ × ℂ =>
      (ψ p.1, p.2))
      (N.cont.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨X.ball X.mem, mem_univ _⟩))
      ((ContinuousAt.comp (g := ψ) (f := Prod.fst)
            (X.diff.continuousOn.continuousAt (ball_mem_nhds u hr)) continuousAt_fst).prodMk
        continuousAt_snd)
  have h2 :=
    h1.eventually_mem
      (isOpen_ball.mem_nhds
        (by simp only [X.id_at]; exact mem_ball_self hρ : N.H (ψ u) (α u) ∈ ball (α u) ρ))
  rw [nhds_prod_eq] at h2
  obtain ⟨p, hp, q, hq, h3⟩ := eventually_prod_iff.1 h2
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ θ ∈ Θ, q (dyr Yb u θ t) :=
    (Finset.eventually_all Θ).2 fun θ hθ => (B.land u hu θ hθ).2.eventually hq
  obtain ⟨δ, hδ, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp, ball_mem_nhds u hr] with c hc hcr θ hθ t ht ht'
  have := h3 hc (h5 ⟨ht, ht'⟩ θ hθ)
  rwa [show N.H (ψ (c, dyr Yb u θ t).1) (c, dyr Yb u θ t).2 = dyr Yb c θ t from
      X.mot.ray c hcr θ hθ t ht] at
    this

/-- **near `α(c)` the graph consists of the rays at `α(c)`**, uniformly -/
theorem near_al (hd : d ∈ W) (hdM : d ∈ M) (hu : u ∈ W) (k : ℕ) : ∃ ρ > 0, ∀ᶠ c in 𝓝 u,
    ∀ w ∈ ball (α c) ρ, w ∉ Tg Θ α k c := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  -- `f_c^k` is injective near `α(u)`
  obtain ⟨a1, a2⟩ := B.fix u hu
  have hdk : 0 < ‖deriv (f u)^[k] (α u)‖ := by
    rw [(HasDerivAt.iterate _ ((FinOrb.differentiable_f u) (α u)).hasDerivAt a1 k).deriv,
        norm_pow]; exact pow_pos (one_pos.trans a2) k
  obtain ⟨m', hm0, hm'⟩ := exists_between hdk
  obtain ⟨ρ₁, hρ₁, hlow⟩ := lower (F := fun p : ℂ × ℂ => (f p.1)^[k] p.2) (iter_an k (u, α u))
      (iter_hd k u (α u)) hm'
  obtain ⟨δ, hδ, hland⟩ := B.land_unif hu hρ₁
  -- low levels near `α(u)`
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (u, α u), Gr p.1 p.2 < min δ ((1 / 2) ^ k) :=
    Gr_joint.continuousAt.eventually_lt continuousAt_const (by
      simp only [B.gr_al hu]; exact lt_min hδ (by positivity))
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hα := B.al_cont.continuousAt (B.opn.mem_nhds hu)
  set ρ := min ρ₁ ρ₂ / 2 with hρd
  have hρ : 0 < ρ := by positivity
  have e1 : ρ + ρ ≤ ρ₁ := by rw [hρd, add_halves]; exact min_le_left _ _
  have e2 : ρ + ρ ≤ ρ₂ := by rw [hρd, add_halves]; exact min_le_right _ _
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hland, B.opn.mem_nhds hu, hα.eventually_mem (ball_mem_nhds _ hρ),
      ball_mem_nhds u hρ₁, ball_mem_nhds u hρ₂] with c b1 hc b2 b3 b4 w hw hT
  have b2 : α c ∈ ball (α u) ρ := b2
  have hwu : dist w (α u) < ρ + ρ := (dist_triangle _ (α c) _).trans_lt (add_lt_add hw b2)
  have hw1 : w ∈ ball (α u) ρ₁ := hwu.trans_le e1
  have hα1 : α c ∈ ball (α u) ρ₁ := ball_subset_ball (by linarith) b2
  have hinj : ∀ w' ∈ ball (α u) ρ₁, (f c)^[k] w = (f c)^[k] w' → w = w' := fun w' hw' e => by
    have := hlow c b3 w hw1 w' hw'
    rw [e, sub_self, norm_zero] at this
    have h5 : ‖w - w'‖ ≤ 0 := by by_contra! h; nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
  have hgr : Gr c w < min δ ((1 / 2) ^ k) := h2 (c, w) (by
    rw [← ball_prod_same]; exact ⟨b4, hwu.trans_le e2⟩)
  have hgr1 := hgr.trans_le (min_le_left _ _)
  have hgr2 := hgr.trans_le (min_le_right _ _)
  obtain ⟨hG, hne, hray⟩ := hT
  have hlev : Gr c ((f c)^[k] w) = 2 ^ k * Gr c w := Gr_iter_eq c w k
  rcases (hG : (f c)^[k] w ∈ G0 Θ c) with h | ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩
  · have h : Gr c ((f c)^[k] w) = 1 := h
    rw [hlev] at h
    have := mul_lt_mul_of_pos_left hgr2 h2k
    rw [h, ← mul_pow] at this; norm_num at this
  · obtain ⟨θ', hθ', j, hj⟩ := (B.pz hd hdM).back_iter hθ k
    have ht0 := ht.1
    have h3 : Gr c w = t / 2 ^ k := by
      rw [h, dyr_gr hYb (B.land c hc θ hθ).1 le_rfl ht0] at hlev
      field_simp; linarith
    have ht1 : 0 < t / 2 ^ k := by positivity
    refine hray θ' hθ' (t / 2 ^ k) ht1 (h3 ▸ hgr2) (hinj _ (b1 θ' hθ' _ ht1 (h3 ▸ hgr1)) ?_)
    rw [h, dyr_iter (B.land c hc θ' hθ').1 le_rfl ht1 k, hj, mul_div_cancel₀ _ h2k.ne',
        dyr_add (B.land c hc θ hθ).1 le_rfl ht0]
  · refine hne (hinj _ hα1 ?_)
    rw [h.unique (B.land c hc θ hθ).2]
    exact (Function.iterate_fixed (B.fix c hc).1 k).symm

/-- the motion respects `Tg` -/
lemma tg_iff {U : Set ℂ} {s : ℕ} {ψ : ℂ → ℂ} {N : Transport.Motion} (X : Ext Θ α U d s ψ N)
    (hUW : U ⊆ W) (hk : k ≤ s) (hc : c ∈ U) (z : ℂ) :
    N.H (ψ c) z ∈ Tg Θ α k c ↔ z ∈ Tg Θ α k d :=
  by
  have hi := (N.H (ψ c)).injective
  have h1 : N.H (ψ c) (α d) = α c := X.mot.al c hc
  have h2 : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → N.H (ψ c) (dyr Yb d θ t) = dyr Yb c θ t :=
    fun θ hθ t ht => X.mot.ray c hc θ hθ t ht
  refine
    and_congr (X.G_iff B hUW hc hk)
      (and_congr (not_congr ?_)
        (forall₂_congr fun θ hθ => forall₃_congr fun t ht _ => not_congr ?_))
  · rw [← h1]; exact hi.eq_iff
  · rw [← h2 θ hθ t ht]; exact hi.eq_iff

variable (hd : d ∈ W) (hm : d ∈ Mrep)

/-- a point of the closure of `Q_n` in `W` that is not on its own graph is in `Q_n` -/
lemma Q_clos (h : u ∈ closure (Q Θ W n d)) (hu : u ∈ W) (h' : u ∉ G Θ n u) :
    u ∈ Q Θ W n d :=
  by
  have huO : u ∈ {c | c ∈ W ∧ c ∉ G Θ n c} := ⟨hu, h'⟩
  obtain ⟨w, hw1, hw2⟩ :=
    mem_closure_iff.1 h _ ((B.open_off n).connectedComponentIn (x := u))
      (mem_connectedComponentIn huO)
  change u ∈ connectedComponentIn _ d
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1];
  exact mem_connectedComponentIn huO

include hd hm

lemma iter_off {i j : ℕ} (hc : c ∈ Q Θ W n d) (h : j + i ≤ n) : (f c)^[i] c ∉ G Θ j c :=
  fun h1 => by rw [← Pz.G_add] at h1; exact B.Q_not hd hm hc h (G_sub_E h1)

/-- **no point of `K ∩ W` is on its own graph** -/
theorem off_K (hr : ∀ p, ¬ Renorm d p) (hu : u ∈ W) (hK : ∀ m, u ∈ closure (Q Θ W m d))
    (huM : u ∈ M) (m : ℕ) : u ∉ G Θ m u := fun h => by
  have Z := B.pz hd hm.1
  obtain ⟨h1, -⟩ := own_mis B huM hu h
  -- the point `f_d^m(d)` is in all stars
  have key : ∀ k, (f d)^[m] d ∈ Sk Θ d (α d) k := fun k => by
    obtain ⟨ψ, N, X⟩ := B.Q_ext hd hm (m + k)
    obtain ⟨ρ, hρ, h2⟩ := B.near_al hd hm.1 hu k
    have h3 : ContinuousAt (fun c => dist ((f c)^[m] c) (α c)) u := ((iter_cont' m
        continuous_id).continuousAt).dist (B.al_cont.continuousAt (B.opn.mem_nhds hu))
    have h4 : ∀ᶠ c in 𝓝 u, dist ((f c)^[m] c) (α c) < ρ := h3.eventually_lt continuousAt_const (by
        simp only [h1, dist_self]; exact hρ)
    obtain ⟨c, hc, h5, h6⟩ := ((mem_closure_iff_frequently.1 (hK (m + k))).and_eventually (h2.and
        h4)).exists
    have hαT : ∀ c, α c ∉ Tg Θ α k c := fun c h => h.2.1 rfl
    have h7 : (f c)^[m] c ∈ connectedComponentIn (Tg Θ α k c)ᶜ (α c) :=
      (convex_ball (α c) ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ)
          (fun w hw => h5 w hw) (mem_ball.2 h6)
    exact Z.tg_star (X.trans (A := Tg Θ α k) (p := fun c => (f c)^[m] c) (q := α)
        (fun _ hc _ => B.tg_iff X (Q_W _) (by omega) hc _) Subset.rfl X.conn (iter_cont' m
        continuous_id).continuousOn (B.al_cont.mono (Q_W _))
      (fun c hc h => B.iter_off hd hm hc (by omega) h.1) (fun c _ => hαT c) hc X.mem h7)
  obtain ⟨k, hk⟩ := Z.exists_off hr
  have h2 : (f d)^[m] d = α d := by
    by_contra hne
    obtain ⟨M', hM'⟩ := Z.star_shrinks hk (isOpen_compl_singleton.mem_nhds (Ne.symm hne)
        : ({(f d)^[m] d}ᶜ : Set ℂ) ∈ 𝓝 (α d))
    exact hM' M' le_rfl (subset_closure (key M')) rfl
  rw [Pz.w_succ] at h2
  exact B.orb_ne hd hm _ h2

/-- **the points of `K ∩ W` are in `Mrep`** -/
theorem K_rep (hr : ∀ p, ¬Renorm d p) (hu : u ∈ W) (hK : ∀ m, u ∈ closure (Q Θ W m d))
    (huM : u ∈ M) : u ∈ Mrep :=
  by
  have hoff := B.off_K hd hm hr hu hK huM
  have huQ : ∀ m, u ∈ Q Θ W m d := fun m => B.Q_clos (hK m) hu (hoff m)
  have h0off : ∀ {n j : ℕ} {c : ℂ}, c ∈ Q Θ W n d → j ≤ n → (0 : ℂ) ∉ G Θ j c :=
    fun {n j c} hc hj h =>
    by
    have h1 := B.E_f (Q_sub hc).1 (G_sub_E h)
    rw [show f c 0 = c by simp [f]] at h1
    exact B.Q_not hd hm hc hj h1
  have hzoff :
    ∀ {n i j : ℕ} {c : ℂ}, c ∈ Q Θ W n d → j + i ≤ n → (f c)^[i + 1] 0 ∉ G Θ j c :=
    fun hc h => by rw [← Pz.w_succ]; exact B.iter_off hd hm hc h
  refine ⟨huM, fun p hp x hx => ?_, fun hfin => ?_⟩
  · by_contra hle
    have h1 := (B.pz hu huM).nonrep hp hx (not_lt.1 hle)
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨p', hp'⟩ :=
      perRen B hd hm (p + 1) hp fun s =>
        by
        obtain ⟨ψ, N, X⟩ := B.Q_ext hd hm (s + p)
        exact
          X.trans_P (p := fun c => (f c)^[p + 1] 0) (q := fun _ => 0) B (Q_W _) (by omega)
            Subset.rfl X.conn (iter_cont' _ continuous_const).continuousOn
            continuousOn_const (fun c hc => hzoff hc le_rfl)
            (fun c hc => h0off hc (by omega)) (huQ _) X.mem (h1 s)
    exact hr p' hp'
  · -- a finite critical orbit
    obtain ⟨i, -, j, -, hij, e⟩ :=
      infinite_univ.exists_ne_map_eq_of_mapsTo (f := MLC.Thurston.z u)
        (fun i _ => mem_range_self i) hfin
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have e1 : (f u)^[j + 1] 0 = (f u)^[i + 1] 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'];
      exact congrArg (f u) e.symm
    have h2 : ∀ s, (f d)^[j + 1] 0 ∈ P Θ s d ((f d)^[i + 1] 0) := fun s =>
      by
      obtain ⟨ψ, N, X⟩ := B.Q_ext hd hm (s + j)
      refine
        X.trans_P (p := fun c => (f c)^[j + 1] 0) (q := fun c => (f c)^[i + 1] 0) B (Q_W _)
          (by omega) Subset.rfl X.conn (iter_cont' _ continuous_const).continuousOn
          (iter_cont' _ continuous_const).continuousOn (fun c hc => hzoff hc le_rfl)
          (fun c hc => hzoff hc (by omega)) (huQ _) X.mem ?_
      show (f u)^[j + 1] 0 ∈ _
      rw [e1];
      exact
        Pz.P_mem
          (hzoff (huQ (s + i)) le_rfl)
            -- the nest of `f_d^i(d)` is a point
    have Z := B.pz hd hm.1
    have hdK : d ∈ fill d := by
      by_contra h
      have h1 := Gr_pos h
      rw [gr_self, Gr_eq_zero hm.1] at h1; simp at h1
    have ho : ∀ n, (f d)^[n] d ≠ α d := fun n => by rw [Pz.w_succ]; exact B.orb_ne hd hm _
    simp only [← Pz.w_succ] at h2
    choose x hx hxy using fun s =>
      (show (f d)^[j] d ∈ (f d)^[i] '' P Θ (s + i) d d by rw [Z.img_iter hdK ho i s]; exact h2 s)
    obtain ⟨y, hy, hinf⟩ := fiber_inf (iter_fin d ((f d)^[j] d) i) hxy
    have hyd : y ∈ ⋂ n, P Θ n d d :=
      mem_iInter.2 fun n => by
        obtain ⟨s, hs, hns⟩ := hinf.exists_gt n
        have hs : x s = y := hs
        exact hs ▸ Z.P_anti hdK (by omega) (hx s)
    have hyd := shrink B hd hm hr hyd
    have e3 : (f d)^[j] d = (f d)^[i] d := by rw [← hy, mem_singleton_iff.1 hyd]
    refine hm.2.2 (finite_of_per (j := i + 1) (k := j - i) (by omega) ?_)
    change (f d)^[j - i] ((f d)^[i + 1] 0) = (f d)^[i + 1] 0
    rw [← Pz.w_succ, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, e3]

end Base

/-- **Exhaustion** -/
theorem exh : Exh := fun {Θ W α d} B hd hm hr ⟨r, hr1, hr2⟩ =>
  by
  have hcpt : ∀ m, IsCompact (closure (Q Θ W m d)) := fun m =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (B.bdd.subset (Base.Q_W _)).closure
  have hanti : Antitone fun m => closure (Q Θ W m d) := fun m n h =>
    closure_mono (B.Q_anti hd hm h)
  have hdir : Directed (· ⊇ ·) fun m => closure (Q Θ W m d) := hanti.directed_ge
  set K := ⋂ m, closure (Q Θ W m d) with hKd
  have hKc : IsCompact K :=
    (hcpt 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
      (iInter_subset _ 0)
  have hKp : IsPreconnected K :=
    TauCeti.isPreconnected_iInter_of_directed hdir (fun m => hcpt m) fun m =>
      isPreconnected_connectedComponentIn.closure
  have hdK : d ∈ K := mem_iInter.2 fun m => subset_closure (B.Q_mem hd hm m)
  have hKM : K ⊆ M := fun c hc =>
    mem_M_iff.2
      (by
        have h1 : ∀ m : ℕ, Gr c c ≤ (1 / 2) ^ m := fun m =>
          closure_minimal (fun c hc => (B.Q_low hd hm hc).le)
            (isClosed_le gr_cont continuous_const) (mem_iInter.1 hc m)
        exact
          le_antisymm
            (ge_of_tendsto'
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) h1)
            (Gr_nonneg c c))
  have hKW : K ⊆ W ∪ { r } := fun c hc =>
    hr1 c (hKM hc) (closure_mono (Base.Q_W 0) (mem_iInter.1 hc 0))
  have hrep : K ∩ W ⊆ Mrep := fun c hc =>
    B.K_rep hd hm hr hc.2 (mem_iInter.1 hc.1) (hKM hc.1)
  have hrK := hr2 K hKM hKc hKp hKW hrep ⟨d, hdK, hd⟩
  have hKW' : K ⊆ W := fun c hc => (hKW hc).resolve_right fun h => hrK (h ▸ hc)
  have hKQ : ∀ n, K ⊆ Q Θ W n d := fun n =>
    hKp.subset_connectedComponentIn hdK fun c hc =>
      ⟨hKW' hc, off B (hrep ⟨hc, hKW' hc⟩) (hKW' hc) n⟩
  refine
    ⟨fun n =>
      exists_subset_nhds_of_isCompact hdir hcpt ((B.Q_open n).mem_nhdsSet.2 (hKQ n)),
      fun c hc => ?_⟩
  exact
    hrep
      ⟨mem_iInter.2 fun m => subset_closure (mem_iInter.1 hc m),
        Base.Q_W 0 (mem_iInter.1 hc 0)⟩

end MLC.Yoc
