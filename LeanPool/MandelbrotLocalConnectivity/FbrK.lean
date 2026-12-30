/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrC
public import LeanPool.MandelbrotLocalConnectivity.FbrJ
public import LeanPool.MandelbrotLocalConnectivity.FbrF
public import LeanPool.MandelbrotLocalConnectivity.FbrI

/-! # A parameter that is alone in infinitely many copies is alone in its fiber

notes-review/Fibers-proof.md, Sections 6 to 8, the end of the proof.
* `exists_angle`: the ray `a` at the special point `y`;
* `same_tt`: for a parameter on the parameter ray `a`, `a ∈ (t, t')`, `2^i t`, `2^i t'` are on one
  side of the diameter;
* `pair_at`: **the ray pairs `s, s'` near `a`**: they land at one parabolic parameter `ρ`, and `y`
  is in the wake;
* `itin_fiber`: **if `c` is the only parameter with the itinerary `l`, then `RFiber Phi c ⊆
  {c}`.** -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.WakeD MLC.MilS
open MLC.Crossing (rayG cut ExtMap)
open MLC.Btt (Phi Yb Rb)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands Portrait Copies copyM RFiber Sep IsRat piece four mid)

variable {T : TuningData} {c r x y y' w z α e ρ : ℂ} {n m : ℕ} {a g s s' t t' : ℝ} {U U' : Set ℂ}

/-! ## 1. The ray at the special point -/

lemma self_fill (hy : y ∈ M) : y ∈ fill y := by
  have := (itf.dyn hy).PK 0 (zero_fill hy); simpa [f] using this

lemma exists_angle (hy : y ∈ M) (A : Pt n t t') (D : Data Rb y n z t t' y' α U' U e) :
    ∀ (m : ℕ) (w : ℂ),
      w ∈ fill y →
        ((f y)^[n])^[m] w = y' →
          (∀ i < m, ((f y)^[n])^[i] w ∈ Sec' (Rb y) n z y' t t') →
            ∃ q : List Bool,
              q.length = m ∧ Lands Rb y (wd n t t' q (t + (t' - t) / 2 ^ n)) w :=
  by
  have X := itf.dyn hy
  obtain ⟨κ, hκ, -⟩ := A.ints
  intro m
  induction m with
  | zero => exact fun w _ h _ => ⟨[], rfl, by rw [show w = y' from h]; exact D.pull.land⟩
  | succ m ih =>
    intro w hw h hs
    rw [Function.iterate_succ_apply] at h
    obtain ⟨q, hq, hl⟩ := ih ((f y)^[n] w) (X.mem_iter hw n) h fun i hi => by
      have := hs (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this
    obtain ⟨θ, ⟨μ, hμ⟩, h1⟩ := pull_ray itf hy n hl
    set v := wd n t t' q (t + (t' - t) / 2 ^ n) with hv
    have hvI : v ∈ Ioo t t' := A.ar.wd_ioo q A.ar.ends.1
    have hN : (0 : ℝ) < 2 ^ n := by
      positivity
        -- a translate of `θ` is one of the two inverse images of `v`
    have key :
      ∀ (b : Bool) (k : ℤ),
        |θ + k - br n t t' b v| < (t' - t) / 2 ^ n → θ + k = br n t t' b v :=
      fun b k h2 =>
      by
      have h3 : 2 ^ n * (θ + k - br n t t' b v) = ((μ + 2 ^ n * k - κ b : ℤ) : ℝ) := by
        push_cast; rw [mul_sub, mul_add, hμ, hκ]; ring
      have h4 : |((μ + 2 ^ n * k - κ b : ℤ) : ℝ)| < 1 :=
        by
        rw [← h3, abs_mul, abs_of_pos hN]
        have := (lt_div_iff₀ hN).1 h2
        linarith [A.P.pos, A.P.lt_one]
      have h5 : μ + 2 ^ n * k - κ b = 0 :=
        by
        have h6 : |μ + 2 ^ n * k - κ b| < 1 := by exact_mod_cast h4
        exact Int.abs_lt_one_iff.1 h6
      rw [h5, Int.cast_zero] at h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hN.ne')
    have fin :
      ∀ (b : Bool) (k : ℤ),
        θ + k = br n t t' b v →
          ∃ q : List Bool,
            q.length = m + 1 ∧ Lands Rb y (wd n t t' q (t + (t' - t) / 2 ^ n)) w :=
      fun b k h2 =>
      ⟨b :: q, by rw [List.length_cons, hq], by rw [wd_cons, ← hv, ← h2]; exact X.ld_add k h1⟩
    obtain ⟨k, h2 | h2⟩ := X.ray_sec' itf.jan D.crit D.pull hw (hs 0 (Nat.succ_pos m)) h1
    · have h3 := Ar.ff' (n := n) hvI
      exact
        fin false k
          (key false k (abs_lt.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩))
    · have h3 := Ar.tt' (n := n) hvI
      exact
        fin true k
          (key true k (abs_lt.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩))

/-! ## 2. The pairs near the angle `a` -/

lemma gr_per (hn : 0 < n) (h : (f x)^[n] z = z) : Gr x z = 0 := by
  have h1 := Gr_iter x z n
  rw [h] at h1
  have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h3 := Gr_nonneg x z
  by_contra h4
  have h5 : 0 < Gr x z := lt_of_le_of_ne h3 (Ne.symm h4)
  nlinarith

lemma same_tt (P : Pair n t t') (ha : a ∈ Ioo t t') (hg : 0 < g)
    (h : rayG Phi a g ∈ To Yb n t t') (i : ℕ) : SameSide a (2 ^ i * t) (2 ^ i * t') :=
  by
  have I := itf
  obtain ⟨d, d', w, l, l', -⟩ := h
  have g0 : Gr (rayG Phi a g) 0 = g / 2 := param_gr I.ext a hg
  have hw : Gr (rayG Phi a g) ((f (rayG Phi a g))^[i] w) = 0 := by
    rw [Gr_iter, gr_per P.hn (lands_fix d P.per l), mul_zero]
  have e1 : ∀ m : ℤ, 2 * (2 ^ i * t) ≠ a + m := fun m h1 =>
    P.no (i + 1) (-m)
      (by rw [pow_succ', mul_assoc, h1]; push_cast; rwa [add_neg_cancel_right])
  have e2 : ∀ m : ℤ, 2 * (2 ^ i * t') ≠ a + m := fun m h1 =>
    P.no' (i + 1) (-m)
      (by rw [pow_succ', mul_assoc, h1]; push_cast; rwa [add_neg_cancel_right])
  have ss :=
    fun {b b' : ℝ} (hb : Def Yb (rayG Phi a g) b 0) (hb' : Def Yb (rayG Phi a g) b' 0) =>
    same_side I.boe I.jan (τ := a) (g := g) (by rw [g0]; ring) (by rw [g0]; linarith)
      (param_top I.dh a hg) hb hb' hw
  have D : Def Yb (rayG Phi a g) (2 ^ i * t) 0 := by simpa using d.iter i
  have D' : Def Yb (rayG Phi a g) (2 ^ i * t') 0 := by simpa using d'.iter i
  obtain ⟨k, h1 | h1⟩ := WakeD.side e1 <;> obtain ⟨k', h2 | h2⟩ := WakeD.side e2
  · exact
      ⟨0, ⟨k, by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩,
        ⟨k', by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩⟩
  · exact (ss D D' (lands_iter d l i) (lands_iter d' l' i) h1 h2).elim
  · exact (ss D' D (lands_iter d' l' i) (lands_iter d l i) h2 h1).elim
  · exact
      ⟨1, ⟨k, by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩,
        ⟨k', by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩⟩

lemma SameSide.ne {θ θ' : ℝ} (h : SameSide a θ θ') (m : ℤ) : 2 * θ ≠ a + m := fun h1 => by
  obtain ⟨μ, ⟨k, h2, h3⟩, -⟩ := h
  have a1 : ((μ : ℤ) : ℝ) < ((m + 2 * k : ℤ) : ℝ) := by push_cast; linarith
  have a2 : ((m + 2 * k : ℤ) : ℝ) < ((μ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have a1 := Int.cast_lt.1 a1; have a2 := Int.cast_lt.1 a2
  omega

/-- a parameter on the ray `a` is in `To` for the pair `s, s'` -/
lemma mem_To (P : Pair n s s') (hg : 0 < g)
    (h : ∀ i : ℕ, SameSide a (2 ^ i * s) (2 ^ i * s')) : rayG Phi a g ∈ To Yb n s s' :=
  by
  have I := itf
  have g0 : Gr (rayG Phi a g) 0 = g / 2 := param_gr I.ext a hg
  have d : Def Yb (rayG Phi a g) s 0 :=
    (param_def I.ext I.boe I.dh hg).2 fun k m => by
      rw [pow_succ', mul_assoc]
      exact (h k).ne m
  have d' : Def Yb (rayG Phi a g) s' 0 :=
    (param_def I.ext I.boe I.dh hg).2 fun k m => by
      rw [pow_succ', mul_assoc]
      exact (h k).symm.ne m
  have h0 : Gr (rayG Phi a g) 0 ≠ 0 := by rw [g0]; linarith
  obtain ⟨u, l1, l2, l3⟩ := lands_rep I.boe h0 d P.hn P.per
  obtain ⟨u', l1', l2', -⟩ := lands_rep I.boe h0 d' P.hn P.per'
  obtain rfl :=
    one_land I.boe (by rw [g0]; linarith) (by rw [g0]; ring) (param_top I.dh a hg) P.hn d d'
      h l1 l1' l2 l2' l3
  exact ⟨d, d', u, l1, l1', l3⟩

/-- the angle of a parameter ray that meets the wake -/
lemma wake_ang (hρ : ρ ∈ M) (h0 : 0 < s) (hs : s < s') (h1 : s' < 1) (l : PLands Phi s ρ)
    (l' : PLands Phi s' ρ) {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) (hg : 0 < g)
    (h : rayG Phi θ g ∈ WP Phi s s' ρ) : θ ∈ Ioo s s' :=
  by
  have hc := connectedComponentIn_subset _ _ h
  have out := outside_of itf.jan itf.ext hρ hs (by linarith) l l'
  by_contra hn
  rcases lt_trichotomy θ s with h2 | h2 | h2
  · refine out (θ + 1) ⟨by linarith, by linarith⟩ g hg ?_
    have := Fib.rayG_add (Φ := Phi) θ 1
    rw [Int.cast_one] at this
    rwa [this]
  · exact hc (Or.inl (Or.inl ⟨g, hg, by rw [h2]⟩))
  · rcases lt_trichotomy θ s' with h3 | h3 | h3
    · exact hn ⟨h2, h3⟩
    · exact hc (Or.inl (Or.inr ⟨g, hg, by rw [h3]⟩))
    · exact out θ ⟨h3, by linarith⟩ g hg h

lemma not_cut (hy : y ∈ M) (h : y ≠ ρ) : y ∉ cut Phi s s' ρ := by
  rintro ((⟨g, hg, e⟩ | ⟨g, hg, e⟩) | e)
  · exact Crossing.rayG_notMem itf.ext s hg (e ▸ hy)
  · exact Crossing.rayG_notMem itf.ext s' hg (e ▸ hy)
  · exact h e

/-- **The ray pairs near `a`.** -/
theorem pair_at (hy : y ∈ M) (A : Pt n t t') (D : Data Rb y n z t t' y' α U' U e)
    (hm : ((f y)^[n])^[m] y = y') (hs : ∀ i < m, ((f y)^[n])^[i] y ∈ Sec' (Rb y) n z y' t t')
    (hW : WP Phi t t' r ⊆ To Yb n t t') (hr : r ∈ M) :
    ∃ a ∈ Ioo t t', Lands Rb y a y ∧ (∃ μ : ℤ, 2 ^ (n * (m + 1)) * a = t' + μ) ∧ ∀ η > 0,
        ∃ (p : ℕ) (s s' : ℝ) (ρ w : ℂ), Pair p s s' ∧ s < a ∧ a < s' ∧ a - η < s ∧ ρ ∈ M ∧ PLands
        Phi s ρ ∧ PLands Phi s' ρ ∧
      (f ρ)^[p] w = w ∧ deriv (f ρ)^[p] w = 1 ∧ y ∈ WP Phi s s' ρ := by
  have I := itf
  have X := I.dyn hy
  have hn := A.P.hn
  obtain ⟨q, hq, hla⟩ := exists_angle hy A D m y (self_fill hy) hm hs
  have ha : wd n t t' q (t + (t' - t) / 2 ^ n) ∈ Ioo t t' := A.ar.wd_ioo q A.ar.ends.1
  have hB : (2 : ℝ) ^ n ≠ 0 := by positivity
  -- the angle is preperiodic
  have hpre : ∃ μ : ℤ, 2 ^ (n * (m + 1)) * wd n t t' q (t + (t' - t) / 2 ^ n) = t' + μ := by
    obtain ⟨k, hk⟩ := A.wd_pow q (t + (t' - t) / 2 ^ n)
    obtain ⟨k', hk'⟩ := A.P.per
    refine ⟨2 ^ n * k + k', ?_⟩
    rw [hq] at hk
    rw [mul_add, mul_one, pow_add, mul_comm ((2 : ℝ) ^ (n * m)), mul_assoc, hk, mul_add, mul_add,
        hk', mul_div_cancel₀ _ hB]; push_cast; ring
  refine ⟨_, ha, hla, hpre, fun η hη => ?_⟩
  set a := wd n t t' q (t + (t' - t) / 2 ^ n) with hadef
  -- the critical orbit ends at `z`
  have hz : (f y)^[n * (m + 1)] y = z := by rw [Function.iterate_mul,
      Function.iterate_succ_apply', hm, D.pull.map']
  have hzo : ∀ i, (f y)^[i] y ≠ 0 := fun i h => by
    have h1 : (f y)^[i + 1] y = y := by rw [Function.iterate_succ_apply', h, f_zero]
    have h2 : (f y)^[(i + 1) * (n * (m + 1))] y = y :=
      by rw [Function.iterate_mul]; exact Function.iterate_fixed h1 _
    have h3 : (i + 1) * (n * (m + 1)) = (i * (n * (m + 1))) + n * (m + 1) := by ring
    rw [h3, Function.iterate_add_apply, hz] at h2
    exact orb_ne D.crit _ h2
  -- Lemma M
  have h0y : Gr y 0 = 0 := Gr_eq_zero hy
  have hland : PLands Phi a y := by
    obtain ⟨μ, hμ⟩ := hpre; obtain ⟨k', hk'⟩ := A.P.per'
    refine param_land I.boe I.ext I.dh hn (l := n * (m + 1)) ⟨k' + 2 ^ n * μ - μ, ?_⟩
        (def_conn I.boe h0y a) ((lands_M I.boe I.eq hy).2 hla) (by rw [hz]; exact D.rep)
        fun i _ => hzo i
    rw [pow_add, mul_comm ((2 : ℝ) ^ (n * (m + 1))), mul_assoc, hμ, mul_add, hk']; push_cast; ring
  -- Lemma 7
  have hTT : ∀ i : ℕ, SameSide a (2 ^ i * t) (2 ^ i * t') := same_tt A.P ha one_pos (hW (ray_WP
      I.ext hr A.P.lt (by linarith [A.P.pos, A.P.lt_one]) ha one_pos))
  obtain ⟨N, s, s', hN, hf, hf', ⟨s1, s2, s3, s4⟩, hη', O⟩ := lemma7 A.ar q hη
  have hp : 0 < n * (m + 1 + N) := Nat.mul_pos hn (by omega)
  have per : ∀ (b b' : Bool) (x : ℝ), wd n t t' (q ++ b :: List.replicate N b') x = x → ∃ μ : ℤ,
      2 ^ (n * (m + 1 + N)) * x = x + μ := fun b b' x hx => by
    obtain ⟨μ, h1⟩ := A.wd_pow (q ++ b :: List.replicate N b') x
    rw [hx, List.length_append, List.length_cons, List.length_replicate, hq, show m + (N + 1) =
        m + 1 + N by omega] at h1
    exact ⟨μ, h1⟩
  have P' := A.pair ha hTT O s2 s3 hp (per _ _ s hf) (per _ _ s' hf')
  have hS := A.sides ha hTT O
  obtain ⟨ρ, hρ, l1, l2, ⟨w, w1, w2, w3⟩, -⟩ := core I.boe I.ext I.dh I.jan P' (mem_To P' one_pos
      hS)
  refine ⟨_, s, s', ρ, w, P', s2, s3, by linarith, hρ, l1, l2, w2, w3, ?_⟩
  -- `y` is not `ρ`
  have hne : y ≠ ρ := fun h => by
    subst h
    obtain ⟨p, q, l, C, hq0, hl⟩ := cyc_of_one hp w2 w3
    refine no_hit Tn.hyps hy C hq0 hl hp P'.per (j := 0) ((lands_M I.boe I.eq hy).1 w1) w3 (z :=
        z) ?_ ?_ (n * (m + 1) + 1) ?_
    · rw [Function.iterate_mul]; exact Function.iterate_fixed D.crit.fix _
    · rw [RootP.mult_pow D.crit.fix, norm_pow]; exact one_lt_pow₀ D.rep (by omega)
    · rw [Function.iterate_add_apply, Function.iterate_one, f_zero]; exact hz
  -- `y` is in the closure of the wake
  have hV : ∀ g : ℝ, 0 < g → rayG Phi a g ∈ WP Phi s s' ρ := fun g hg => ray_WP I.ext hρ P'.lt (by
      linarith [P'.pos, P'.lt_one]) ⟨s2, s3⟩ hg
  have h1 : y ∈ closure (WP Phi s s' ρ) := mem_closure_of_tendsto hland (by
      filter_upwards [self_mem_nhdsWithin] with g hg using hV g hg)
  have h2 : IsPreconnected (insert y (WP Phi s s' ρ)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset h1
      subset_closure)
  have h3 := h2.subset_connectedComponentIn (mem_insert_of_mem _ (hV 1 one_pos)) (insert_subset
      (not_cut hy hne) (connectedComponentIn_subset _ _)) (mem_insert _ _)
  rwa [WP, connectedComponentIn_eq (hV 1 one_pos)]

/-! ## 3. The theorem -/

lemma pre_succ (l : ℕ → T.P) (n : ℕ) : T.pre l (n + 1) = T.pre l n ++ [l n] := by
  simp [TuningData.pre, List.range_succ]

theorem itin_fiber (X : Cx T) (c : M) (l : ℕ → T.P) (h : T.Itin c l) (huniq : ∀ c',
    T.Itin c' l → c' = c) : RFiber Phi c ⊆ {(c : ℂ)} := by
  have I := itf
  have hM : IsConnected M := Btt.conn_M
  by_contra hcon
  obtain ⟨y₀, hy₀, hne₀⟩ := not_subset.1 hcon
  -- the levels
  let w : ℕ → List T.P := fun k => T.pre l (k + 1)
  have hlen : ∀ k, (w k).length = k + 1 := fun k => T.pre_length l (k + 1)
  have hw0 : ∀ k, w k ≠ [] := fun k e => by have := hlen k; rw [e] at this; simp at this
  have hcw : ∀ k, c ∈ T.copy (w k) := fun k => h (k + 1)
  have hpre : ∀ {k k'}, k < k' → w k <+: w k' ∧ w k ≠ w k' := fun {k k'} hk => by
    refine ⟨?_, fun e => by have := congrArg List.length e; rw [hlen, hlen] at this; omega⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ k' + 1 by omega)
    change T.pre l (k + 1) <+: T.pre l (k' + 1)
    rw [hd, T.pre_add l (k + 1) d]; exact List.prefix_append _ _
  choose t t' L using fun k => X.lv (hw0 k)
  have hnm : ∀ {k k'}, k < k' → T.wordPeriod (w k) < T.wordPeriod (w k') := by
    refine fun {k k'} hk => strictMono_nat_of_lt_succ (f := fun k => T.wordPeriod (w k))
        (fun k => ?_) hk
    change T.wordPeriod (T.pre l (k + 1)) < T.wordPeriod (T.pre l (k + 1 + 1))
    rw [pre_succ l (k + 1), Prim.wordPeriod_snoc]
    have h1 := T.two_le_period (l (k + 1)); have h2 := T.one_le_wordPeriod (T.pre l (k + 1))
    nlinarith
  have hnk : ∀ k, k ≤ T.wordPeriod (w k) := (strictMono_nat_of_lt_succ (f := fun k => T.wordPeriod
      (w k)) fun k => hnm (Nat.lt_succ_self k)).id_le
  have hnest := fun {k k'} (hk : k < k') => X.nest (L k) (L k') (hpre hk).1 (hpre hk).2
  -- `c` has no parabolic cycle
  have hpar : ∀ (p q : ℕ) (v μ : ℂ), IsCycle (c : ℂ) p v μ → 0 < q → ¬ IsPrimitiveRoot μ q :=
      fun p q v μ C hq hl => X.no_par (fun N => ⟨w N, by rw [hlen]; omega, hcw N⟩) C hq hl
  have hcW : ∀ k, (c : ℂ) ∈ WP Phi (t k) (t' k) (T.root (w k)) := fun k => ((L k).mem (hcw
      k)).resolve_left fun e => by
    obtain ⟨p, q, v, μ, C, hq, hl, -⟩ := X.W.par_of_word (w k)
    rw [← e] at C; exact hpar p q v μ C hq hl
  have hNW : ∀ k, RFiber Phi c ⊆ WP Phi (t k) (t' k) (T.root (w k)) := fun k => X.fiber_wake (L k)
      (L (k + 1)) (hpre (Nat.lt_succ_self k)).1 (hpre (Nat.lt_succ_self k)).2 (hcW k) (hcW (k + 1))
  have hNM : RFiber Phi c ⊆ M := fun _ h => h.1
  have hcN : (c : ℂ) ∈ RFiber Phi c := ⟨c.property, fun ⟨_, _, _, _, _, _, _, _, h1, _, h2⟩
      => h2 (mem_connectedComponentIn h1)⟩
  -- a level that does not contain `y₀`
  have miss : ∀ x : M, x ≠ c → ∃ k, x ∉ T.copy (w k) := fun x hx => by
    by_contra! h1
    refine hx (huniq x fun n => ?_)
    rcases n with _ | n
    · exact ⟨x, rfl⟩
    · exact h1 n
  obtain ⟨j, hj⟩ := miss ⟨y₀, hy₀.1⟩ fun e => hne₀ (congrArg Subtype.val e)
  have hcC : ∀ k (i : ℕ), Thurston.z (c : ℂ) (i * T.wordPeriod (w k) + 1) ∈ closure (piece Rb
      (four (T.wordPeriod (w k)) (t k) (t' k)) (mid (T.wordPeriod (w k)) (t k) (t' k)) c) :=
      fun k => by
    have h1 : (c : ℂ) ∈ copyM Phi Rb (T.wordPeriod (w k)) (t k) (t' k) (T.root (w k)) :=
        by rw [← (L k).cop]; exact ⟨c, hcw k, rfl⟩
    refine (h1.2.resolve_left fun e => ?_).2.2
    have := connectedComponentIn_subset _ _ (hcW k)
    exact this (Or.inr e)
  -- the special point
  obtain ⟨y, hyN, z, y', α, U', U, e, D, m, hm, hsec⟩ := special I Tn.hyps (Fib.rfiber_conn I.ext
      hM c.property) hNM (L j).P (L j).pair (fun x hx => Tn.sector (L j).P (hNM hx) (hNW j hx))
      hcN (hcC j) ⟨y₀, hy₀, by
    by_contra! h1
    have h2 := (L j).not_zero (hNW j hy₀)
    have h3 : y₀ ∈ copyM Phi Rb (T.wordPeriod (w j)) (t j) (t' j) (T.root (w j)) := ⟨hy₀.1,
        Or.inr ⟨h2.1, h2.2, h1⟩⟩
    rw [← (L j).cop] at h3
    obtain ⟨x, hx, ex⟩ := h3
    exact hj (by rwa [show (⟨y₀, hy₀.1⟩ : M) = x from Subtype.ext ex.symm])⟩
  have hy := hNM hyN
  have A : Pt (T.wordPeriod (w j)) (t j) (t' j) := ⟨(L j).P.two_le, (L j).pair, (L j).P.exact,
      (perAng' I hy D.crit).2⟩
  obtain ⟨a, ha, hla, ⟨μ, hμ⟩, hpairs⟩ := pair_at hy A D hm hsec (L j).sub (L j).P.root_mem
  have a0 : 0 < a := A.P.pos.trans ha.1
  have a1 : a < 1 := ha.2.trans A.P.lt_one
  -- `a` is in the sector of each level
  have hta : ∀ k, t k < a := fun k => by
    obtain ⟨v, C, -⟩ := Tn.sector (L k).P hy (hNW k hyN)
    obtain ⟨i, hi⟩ := (I.dyn hy).ray_sec I.jan C (self_fill hy) C.crit hla
    have b1 : (-1 : ℝ) < i := by linarith [hi.1, (L k).P.pos]
    have b2 : (i : ℝ) < 1 := by linarith [hi.2, (L k).P.lt_one]
    have b1 : -1 < i := by exact_mod_cast b1
    have b2 : i < 1 := by exact_mod_cast b2
    obtain rfl : i = 0 := by omega
    rw [Int.cast_zero, add_zero] at hi; exact hi.1
  -- the angles `t k` tend to `a`
  have hlim : ∀ η > 0, ∃ k, a - η < t k := fun η hη => by
    obtain ⟨p, s, s', ρ, v, P, s1, s2, s3, hρ, l1, l2, v1, v2, hyV⟩ := hpairs η hη
    obtain ⟨p', q', μ', C, hq', hl'⟩ := cyc_of_one P.hn v1 v2
    have hcρ : (c : ℂ) ≠ ρ := fun e => hpar p' q' v μ' (by rw [e]; exact C) hq' hl'
    have hyρ : y ≠ ρ := fun e => connectedComponentIn_subset _ _ hyV (Or.inr e)
    have hcV : (c : ℂ) ∈ WP Phi s s' ρ := by
      by_contra h1
      refine hyN.2 ⟨s, s', ρ, ⟨0, p, P.hn, by simpa using P.per⟩, ⟨0, p, P.hn, by simpa using
          P.per'⟩, hρ, l1, l2, not_cut c.property hcρ, not_cut hy hyρ, fun h2 => h1 ?_⟩
      have h3 : connectedComponentIn (cut Phi s s' ρ)ᶜ y = WP Phi s s' ρ :=
          (connectedComponentIn_eq hyV).symm
      rw [← h3, ← connectedComponentIn_eq h2]; exact mem_connectedComponentIn
          (not_cut c.property hcρ)
    obtain ⟨k, hk⟩ := miss ⟨ρ, hρ⟩ fun e => hcρ (congrArg Subtype.val e).symm
    have h1 : Subtype.val '' T.copy (w k) ⊆ WP Phi s s' ρ := by
      rw [WP, connectedComponentIn_eq hcV]
      refine (T.isPreconnected_copy hM.isPreconnected (w k)).subset_connectedComponentIn ⟨c,
          hcw k, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact not_cut x.property fun e => hk (by rwa [show (⟨ρ, hρ⟩ : M) = x from Subtype.ext e.symm])
    have h2 : T.root (w k) ∈ WP Phi s s' ρ := h1 ⟨_, root_mem_copy (w k), rfl⟩
    have h3 : IsOpen (WP Phi s s' ρ) := (Crossing.isClosed_cut I.ext l1
        l2).isOpen_compl.connectedComponentIn
    obtain ⟨g, h4, hg⟩ := (((L k).P.lands.eventually (h3.mem_nhds h2)).and
        self_mem_nhdsWithin).exists
    have h5 := wake_ang hρ P.pos P.lt P.lt_one l1 l2 (L k).P.pos (by linarith [(L k).P.lt,
        (L k).P.lt_one]) hg h4
    exact ⟨k, s3.trans h5.1⟩
  -- the contradiction
  obtain ⟨i, hij, hi⟩ : ∃ i, j < i ∧ T.wordPeriod (w j) * (m + 1) ≤ T.wordPeriod (w i) :=
      ⟨max (j + 1) (T.wordPeriod (w j) * (m + 1)), by omega, (le_max_right _ _).trans (hnk _)⟩
  obtain ⟨-, u1, u2, -⟩ := hnest hij
  set n := T.wordPeriod (w i) with hn
  have hB : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ > 0, δ ≤ t' j - t' i := ⟨_, sub_pos.2 u2, le_rfl⟩
  obtain ⟨k, hk⟩ := hlim (min (δ / 2 ^ n) (a - t i)) (lt_min (div_pos hδ0 hB) (sub_pos.2 (hta i)))
  have hik : i < k := by
    by_contra! h1
    have h2 : t k ≤ t i := by
      rcases h1.eq_or_lt with e | h1
      · rw [e]
      · exact (hnest h1).2.1.le
    linarith [min_le_right (δ / 2 ^ n) (a - t i)]
  obtain ⟨-, o1, o2, -⟩ := hnest hik
  obtain ⟨v, C, -⟩ := Tn.sector (L i).P c.property (hcW i)
  obtain ⟨v', C', -⟩ := Tn.sector (L k).P c.property (hcW k)
  obtain ⟨κ, hκ⟩ := deep I Tn.hyps c.property (simple_of hpar C.hn) C C' (hcC i) (hnm hik)
      o1 o2 1 (Or.inl rfl)
  rw [mul_one, ← hn] at hκ
  obtain ⟨e1, e2⟩ := (⟨(L i).P.two_le, (L i).P.lt⟩ : Ar n (t i) (t' i)).eps
  have hκ' : 2 ^ n * t k + κ ∈ Ioo (t i) (t' i) := hκ.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
      fun h => ⟨by linarith [h.1], h.2⟩
  have b1 : 2 ^ n * (a - t k) < δ := by
    have h1 : a - t k < δ / 2 ^ n := by linarith [min_le_left (δ / 2 ^ n) (a - t i)]
    rw [mul_comm]; exact (lt_div_iff₀ hB).1 h1
  have b2 : 0 < 2 ^ n * (a - t k) := mul_pos hB (sub_pos.2 (hta k))
  -- `2^n a` is on the orbit of `t' j`
  have b3 : 2 ^ n * a = 2 ^ (n - T.wordPeriod (w j) * (m + 1)) * t' j + 2 ^ (n - T.wordPeriod (w
      j) * (m + 1)) * μ := by
    rw [← mul_add, ← hμ, ← mul_assoc, ← pow_add]; congr 2; omega
  refine A.P.no' (n - T.wordPeriod (w j) * (m + 1)) (2 ^ (n - T.wordPeriod (w j) * (m + 1))
      * μ + κ) ?_
  push_cast
  rw [← add_assoc, ← b3]
  have b4 : 2 ^ n * a = 2 ^ n * t k + 2 ^ n * (a - t k) := by ring
  rw [b4]
  exact ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩

end MLC.Fbr
