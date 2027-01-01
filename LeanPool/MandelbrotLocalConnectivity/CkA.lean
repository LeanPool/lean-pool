/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyTop

/-! # The hypothesis of `mlc_of_dudko_lyubich` and the definitions of Dudko and Lyubich

[DL] = Dudko, Lyubich, *MLC at Feigenbaum points*, arXiv 2309.02107v3. This file is a CHECK of a
statement; no other file uses it.
[DL, §2.2, §2.2.3]: `f` is DH renormalizable if `f^p : X → Y` is a quadratic-like restriction (a
double branched covering of Jordan disks, `X ⋐ Y`) with connected filled Julia set `K₀ ∋ 0`, and
the sets `f^i(K₀)`, `i < p`,
"are either pairwise disjoint or else touch at their `β`-fixed points". [DL, §2.2.5]: `p_n` is the
smallest renormalization period after `p_{n-1}`; type `b`: `p_n / p_{n-1} ≤ b`.

* `DHRen`: this definition, with round disks in Riemann maps for the Jordan disks and a REPELLING
  fixed point `β` that does not separate `K₀` (the other fixed point `α` is "either non-repelling
  or a cut-point", [DL, §2.2]);
* `dhRen_of`, `dhRen_iff`: for infinitely many periods, `Renorm c p` and `DHRen c p` are the same;
* `Feig c b`: "Feigenbaum of type `b`" with the periods of `f_c`; `IterFeig c b`: with the periods
  of the successive renormalizations, `f_{y (n+1)}` hybrid equivalent to the first renormalization
  of `f_{y n}`;
* **`feig_iff`**: `FeigType (renPeriods c) b ↔ Feig c b`; **`iterFeig_of`**: `FeigType (renPeriods
  c) b → IterFeig c b`;
* **`mlc_of_thmB`, `mlc_of_thmB_iter`**: MLC from Theorem B in these two forms;
* `mem_iff_copy`, `dvd_of_le`: the periods are the periods of the small copies around `c`, and
  each divides the next. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Ck
open MLC.HC MLC.Lit MLC.LitRen
open MLC.Tun (Po Co HRes q4 Tuned)
open MLC.Tn (Sys)

/-! ## 1. The definitions of [DL] -/

/--
`g : X → Y` is a quadratic-like map between Jordan disks with critical point `0`: `X`, `Y` are the
images of round disks `|t| < r`, `|t| < r²`, `r < 1`, under maps `ψ`, `φ` that are univalent in
the unit disk, and `g` is `t ↦ t²` in these coordinates.
-/
def JQL (g : ℂ → ℂ) (X Y : Set ℂ) : Prop :=
  ∃ (ψ φ : ℂ → ℂ) (r : ℝ),
    0 < r ∧
      r < 1 ∧
        DifferentiableOn ℂ ψ (ball 0 1) ∧
          InjOn ψ (ball 0 1) ∧
            DifferentiableOn ℂ φ (ball 0 1) ∧
              InjOn φ (ball 0 1) ∧
                ψ 0 = 0 ∧
                  (∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)) ∧
                    X = ψ '' ball 0 r ∧
                      Y = φ '' ball 0 (r ^ 2) ∧ IsCompact (closure X) ∧ closure X ⊆ Y

/-- `f_c` is DH renormalizable with period `p` [DL, §2.2.3] -/
def DHRen (c : ℂ) (p : ℕ) : Prop :=
  1 < p ∧
    ∃ X Y β,
      JQL (f c)^[p] X Y ∧
        (0 : ℂ) ∈ Kf (f c)^[p] X ∧
          IsConnected (Kf (f c)^[p] X) ∧
            β ∈ Kf (f c)^[p] X ∧
              (f c)^[p] β = β ∧
                1 < ‖deriv (f c)^[p] β‖ ∧
                  IsConnected (Kf (f c)^[p] X \ { β }) ∧ (Dis c p X ∨ Bet c p X β)

/--
`f_c` is Feigenbaum of type `b` [DL, §2.2.5]: `p (n+1)` is the smallest renormalization period
after `p n`, and the relative periods are at most `b`
-/
def Feig (c : ℂ) (b : ℕ) : Prop :=
  ∃ p : ℕ → ℕ,
    p 0 = 1 ∧ ∀ n, IsLeast {m | DHRen c m ∧ p n < m} (p (n + 1)) ∧ p (n + 1) ≤ b * p n

/-! ## 2. Jordan disks -/

lemma JQL.ql {g : ℂ → ℂ} {X Y : Set ℂ} (h : JQL g X Y) : QL g X Y :=
  by
  obtain ⟨ψ, φ, r, h0, h1, a1, a2, a3, a4, a5, a6, rfl, rfl, a7, a8⟩ := h
  have sc :
    ∀ {s : ℝ},
      0 < s →
        s ≤ 1 →
          MapsTo (fun t : ℂ => (s : ℂ) * t) (ball 0 1) (ball 0 1) ∧
            (fun t : ℂ => (s : ℂ) * t) '' ball 0 1 = ball 0 s :=
    fun {s} hs hs1 =>
    by
    have e : (fun t : ℂ => (s : ℂ) * t) '' ball 0 1 = ball 0 s :=
      by
      have := smul_unitBall (𝕜 := ℂ) (E := ℂ) (c := (s : ℂ)) (by exact_mod_cast hs.ne')
      simpa [← image_smul, abs_of_pos hs] using this
    exact ⟨fun t ht => ball_subset_ball hs1 (e ▸ mem_image_of_mem _ ht), e⟩
  have un :
    ∀ {χ : ℂ → ℂ} {s : ℝ},
      0 < s →
        s ≤ 1 →
          DifferentiableOn ℂ χ (ball 0 1) →
            InjOn χ (ball 0 1) → Unif (fun t => χ ((s : ℂ) * t)) (χ '' ball 0 s) (χ 0) :=
    fun {χ s} hs hs1 b1 b2 =>
    by
    refine
      ⟨b1.comp (by fun_prop) (sc hs hs1).1, fun x hx y hy e => ?_, by
        rw [← (sc hs hs1).2, image_image], by simp⟩
    exact
      mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0)
        (b2 ((sc hs hs1).1 hx) ((sc hs hs1).1 hy) e)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have e0 : g 0 = φ 0 := by have := a6 0 (mem_ball_self one_pos); simpa [a5] using this
  refine
    ⟨⟨_, _, a5 ▸ un h0 h1.le a1 a2, e0 ▸ un (by positivity) hr2 a3 a4, fun t ht => ?_⟩, a7,
      a8⟩
  show g (ψ ((r : ℂ) * t)) = φ (((r ^ 2 : ℝ) : ℂ) * t ^ 2)
  rw [a6 _ ((sc h0 h1.le).1 ht)]; push_cast; ring_nf

/-- a quadratic-like map can be restricted to Jordan disks, with the same filled Julia set -/
lemma exists_jql {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) : ∃ X Y, JQL g X Y ∧ Kf g X = Kf g U := by
  have hUo := h.isOpen
  have hz := h.zero_mem
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  -- `closure U` is in the image of a smaller disk
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ closure U ⊆ φ '' ball 0 s := by
    have hc : ContinuousOn (fun z => ‖χ z‖) (closure U) := (hχ.continuousOn.mono h5).norm
    obtain ⟨z₀, hz₀, hmax⟩ := h4.exists_isMaxOn ⟨0, subset_closure hz⟩ hc
    have h6 : ‖χ z₀‖ < 1 := mem_ball_zero_iff.1 (hm (h5 hz₀))
    refine ⟨(‖χ z₀‖ + 1) / 2, by positivity, by linarith, fun z hz' => ⟨χ z,
        mem_ball_zero_iff.2 ?_, hr z (h5 hz')⟩⟩
    have : ‖χ z‖ ≤ ‖χ z₀‖ := hmax hz'
    linarith
  have r0 : 0 < √s := Real.sqrt_pos.2 hs0
  have r1 : √s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hs1
  have r2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hsub : ψ '' ball 0 √s ⊆ U := by rw [← h1.image]; exact image_mono (ball_subset_ball r1.le)
  have hcl : closure (ψ '' ball 0 √s) ⊆ closure U := closure_mono hsub
  refine ⟨ψ '' ball 0 √s, φ '' ball 0 (√s ^ 2), ⟨ψ, φ, √s, r0, r1, h1.diff, h1.inj, h2.diff,
      h2.inj, h1.zero, h3, rfl, rfl, h4.of_isClosed_subset isClosed_closure hcl,
      by rw [r2]; exact hcl.trans hs⟩, ?_⟩
  refine Subset.antisymm (fun z hz n => hsub (hz n)) fun z hz n => ?_
  -- the next point is in `U`, so in the smaller disk
  obtain ⟨t, ht, e⟩ : g^[n] z ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hz n
  have h7 : g (g^[n] z) ∈ φ '' ball 0 s := by have := hz (n + 1); rw
      [Function.iterate_succ_apply'] at this; exact hs (subset_closure this)
  obtain ⟨u, hu, e'⟩ := h7
  rw [← e, h3 t ht] at e'
  have h8 := h2.inj (ball_subset_ball hs1.le hu) (sq_mem_ball ht) e'
  refine ⟨t, mem_ball_zero_iff.2 ?_, e⟩
  rw [h8, mem_ball_zero_iff, norm_pow] at hu
  exact Real.lt_sqrt_of_sq_lt hu

/-! ## 3. `Renorm` and `DHRen` -/

/-- a renormalization in the sense of [DL] is one in the sense of `Renorm` -/
theorem DHRen.renorm {c : ℂ} {p : ℕ} (h : DHRen c p) : Renorm c p :=
  by
  obtain ⟨hp, X, Y, β, hQ, h0, hK, b1, b2, -, b3, hD⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := topQL hQ.ql
  refine
    ⟨hp, X, Y, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hK, b1, b2, b3,
      fun i k hik hk z hz => ?_⟩
  rcases hD with hD | hD
  · exact (disjoint_left.1 (hD i k hik hk) hz.1 hz.2).elim
  · exact hD.meet i k hik hk z hz

/-- `f_c^n` has a fixed point with multiplier `1` at a root -/
lemma not_root {n : ℕ} {t t' : ℝ} {r c : ℂ} (P : Po n t t' r) (h : Fib.AllRep c) : c ≠ r := by
  rintro rfl
  obtain ⟨-, -, y, -, -, -, -, -, C, hd⟩ := Tn.root_data P
  have := h n (Tn.npos P) y C.fix
  rw [hd] at this; simp at this

/-- a point of a small copy that is not its root is renormalizable in the sense of [DL] -/
theorem dhRen_of_copy {n : ℕ} {t t' : ℝ} {r c : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r)
    (hr : c ≠ r) : DHRen c n :=
  by
  obtain ⟨U, V, β, hQ, h0, hK, b1, b2, b4, b3, hD, hB⟩ := Tn.resOff n t t' r P c hc hr
  obtain ⟨X, Y, hJ, e⟩ := exists_jql hQ
  refine ⟨P.two_le, X, Y, β, hJ, by rwa [e], by rwa [e], by rwa [e], b2, b4, by rwa [e], ?_⟩
  by_cases hs : SameOrb t t'
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hB hs
    exact .inr ⟨by rwa [e], c2, by rwa [e], by rwa [e], by rwa [e]⟩
  · refine .inl fun i k hik hk => ?_
    rw [e]; exact hD hs i k hik hk

/-- the accepted facts and the sizes for the constructed tuning data; all proved -/
theorem out : Bd.Out₀ (Tn.TT Tn.dht) :=
  have hG := Lg.graphs Ly.mating Ly.uniqLine
  Bd.out₁_of Tn.dht (Ly.lyu417B_graphs hG) fun F => Ly.transverseB hG F.renorm F.fin F.period

/--
**a renormalization in the sense of `Renorm` is one in the sense of [DL]**, if all cycles of `f_c`
repel
-/
theorem dhRen_of {c : ℂ} {p : ℕ} (hc : Fib.AllRep c) (h : Renorm c p) : DHRen c p :=
  by
  obtain ⟨u, y, h1, h2, h3⟩ := ren_copy out.ren h
  obtain ⟨w, i, rfl⟩ : ∃ w i, u = w ++ [i] := ⟨_, _, (List.dropLast_append_getLast h1).symm⟩
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  rw [h2] at P T
  exact dhRen_of_copy P (by rw [← T.img, ← h3]; exact ⟨_, ⟨y, rfl⟩, rfl⟩) (not_root P hc)

theorem dhRen_iff {c : ℂ} (hc : (renPeriods c).Infinite) (p : ℕ) : DHRen c p ↔ Renorm c p :=
  ⟨DHRen.renorm, dhRen_of (Fbr.mcM81 hc).1⟩

/-- the periods are the periods of the small copies around `c` -/
theorem mem_iff_copy {c : ℂ} (hc : (renPeriods c).Infinite) (p : ℕ) :
    p ∈ renPeriods c ↔ ∃ t t' r, Po p t t' r ∧ c ∈ Co p t t' r :=
  by
  refine
    ⟨fun h => ?_, fun ⟨t, t', r, P, h⟩ =>
      (dhRen_of_copy P h (not_root P (Fbr.mcM81 hc).1)).renorm⟩
  obtain ⟨u, y, h1, h2, h3⟩ := ren_copy out.ren h
  obtain ⟨w, i, rfl⟩ : ∃ w i, u = w ++ [i] := ⟨_, _, (List.dropLast_append_getLast h1).symm⟩
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  rw [h2] at P T
  exact ⟨s, s', _, P, by rw [← T.img, ← h3]; exact ⟨_, ⟨y, rfl⟩, rfl⟩⟩

/-! ## 4. Bounded type -/

/-- **more periods do no harm**: if a part of the periods is of type `b`, so are all -/
lemma feigType_mono {R R' : Set ℕ} {b : ℕ} (h : R ⊆ R') (h1 : ∀ m ∈ R', 1 ≤ m)
    (hR : TuningData.FeigType R b) : TuningData.FeigType R' b := by
  classical
  intro m hm
  have hm1 : 1 ≤ m := by rcases hm with rfl | hm; exacts [le_rfl, h1 m hm]
  obtain ⟨k, ⟨hk, hkm⟩, hmax⟩ :
    ∃ k, (k ∈ insert 1 R ∧ k ≤ m) ∧ ∀ j, j ∈ insert 1 R ∧ j ≤ m → j ≤ k :=
    by
    have h2 : ∃ j, j ∈ insert 1 R ∧ j ≤ m := ⟨1, mem_insert _ _, hm1⟩
    exact
      ⟨_,
        Nat.findGreatest_spec (P := fun j => j ∈ insert 1 R ∧ j ≤ m) hm1
          ⟨mem_insert _ _, hm1⟩,
        fun j hj => Nat.le_findGreatest hj.2 hj⟩
  obtain ⟨m', k1, k2, k3⟩ := hR k hk
  exact
    ⟨m', h k1, not_le.1 fun h3 => absurd (hmax m' ⟨mem_insert_of_mem _ k1, h3⟩) (by omega),
      k3.trans (Nat.mul_le_mul_left _ hkm)⟩

lemma infinite_of {R : Set ℕ} {b : ℕ} (h : TuningData.FeigType R b) : R.Infinite :=
  by
  refine infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  have key : ∀ n, ∃ m ∈ insert 1 R, n ≤ m := fun n => by
    induction n with
    | zero => exact ⟨1, mem_insert _ _, by omega⟩
    | succ n ih =>
      obtain ⟨m, hm, h1⟩ := ih
      obtain ⟨m', h2, h3, -⟩ := h m hm
      exact ⟨m', mem_insert_of_mem _ h2, by omega⟩
  obtain ⟨m, hm, h1⟩ := key (B + 2)
  rcases hm with rfl | hm
  · omega
  · have := hB hm; omega

/-- `FeigType` in terms of the sequence `1 = p 0 < p 1 < …` of all elements -/
lemma feigType_iff {R : Set ℕ} {b : ℕ} (h1 : ∀ m ∈ R, 1 < m) :
    TuningData.FeigType R b ↔
      ∃ p : ℕ → ℕ,
        p 0 = 1 ∧ ∀ n, IsLeast {m | m ∈ R ∧ p n < m} (p (n + 1)) ∧ p (n + 1) ≤ b * p n :=
  by
  classical
  constructor
  · intro h
    have key :
      ∀ m : ↥(insert 1 R),
        ∃ m' : ↥(insert 1 R), IsLeast {k | k ∈ R ∧ (m : ℕ) < k} m' ∧ (m' : ℕ) ≤ b * m :=
      fun ⟨m, hm⟩ => by
      obtain ⟨m', h2, h3, h4⟩ := h m hm
      have hex : ∃ k, k ∈ R ∧ m < k := ⟨m', h2, h3⟩
      exact
        ⟨⟨Nat.find hex, mem_insert_of_mem _ (Nat.find_spec hex).1⟩,
          ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩,
          (Nat.find_min' hex ⟨h2, h3⟩).trans h4⟩
    choose F hF using key
    refine ⟨fun n => (F^[n] ⟨1, mem_insert _ _⟩ : ↥(insert 1 R)), rfl, fun n => ?_⟩
    simp only [Function.iterate_succ_apply']
    exact hF _
  · rintro ⟨p, h0, hp⟩
    have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => (hp n).1.1.2
    have all : ∀ m ∈ insert 1 R, ∃ n, p n = m := fun m hm =>
      by
      by_contra hne
      push Not at hne
      have hm1 : 1 ≤ m := by rcases hm with rfl | hm; exacts [le_rfl, (h1 m hm).le]
      have hlt : ∀ n, p n < m := fun n => by
        induction n with
        | zero => exact lt_of_le_of_ne (by omega) (hne 0)
        | succ n
          ih =>
          have hmR : m ∈ R := by rcases hm with rfl | hm; exacts [absurd h0 (hne 0), hm]
          exact lt_of_le_of_ne ((hp n).1.2 ⟨hmR, ih⟩) (hne _)
      exact absurd (hlt m) (not_lt.2 (hmono.id_le m))
    intro m hm
    obtain ⟨n, rfl⟩ := all m hm
    exact ⟨p (n + 1), (hp n).1.1.1, (hp n).1.1.2, (hp n).2⟩

/--
**`FeigType (renPeriods c) b` says that `f_c` is Feigenbaum of type `b` in the sense of [DL,
§2.2.5].**
-/
theorem feig_iff (c : ℂ) (b : ℕ) : TuningData.FeigType (renPeriods c) b ↔ Feig c b :=
  by
  have e : Feig c b ↔ TuningData.FeigType {m | DHRen c m} b :=
    (feigType_iff (R := {m | DHRen c m}) fun m (hm : DHRen c m) => hm.1).symm
  rw [e]
  refine
    ⟨fun h => ?_,
      feigType_mono (fun m hm => DHRen.renorm hm) fun m (hm : Renorm c m) => hm.1.le⟩
  exact
    feigType_mono (fun m hm => (dhRen_iff (infinite_of h) m).2 hm)
      (fun m (hm : DHRen c m) => hm.1.le) h

/-! ## 5. One renormalization after the other -/

/-- the periods of all renormalizations are the products of the periods of the letters -/
theorem periods_eq {c : M} {l : ℕ → (Tn.TT Tn.dht).P} (hl : (Tn.TT Tn.dht).Itin c l) :
    renPeriods c = range fun n => (Tn.TT Tn.dht).lvlPeriod l (n + 1) :=
  by
  have hinf := Bd.renPeriods_infinite₀ out hl
  refine
    Subset.antisymm (fun p hp => ?_)
      (by rintro _ ⟨n, rfl⟩; exact out.level_mem c l hl (n + 1) (by omega))
  obtain ⟨t, t', r, P, h⟩ := (mem_iff_copy hinf p).1 hp
  obtain ⟨k, h1, -⟩ := Wr.level_of (Tn.sys Tn.dht) Tn.dht out.ren hl P h
  exact ⟨k, h1.symm⟩

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 6. MLC from Theorem B in the form of [DL] -/

/--
**MLC from [DL, Theorem B]**: "The Mandelbrot set is locally connected at any Feigenbaum parameter."
-/
theorem mlc_of_thmB (hB : ∀ (c : M) b, Feig c b → LCAt c) : LocallyConnectedSpace M :=
  mlc_of_dudko_lyubich fun c b h => hB c b ((feig_iff c b).1 h)

end MLC.Ck
