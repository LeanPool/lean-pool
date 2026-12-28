/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSH
public import LeanPool.MandelbrotLocalConnectivity.RenRedC

/-!
# Exactly two rational parameter rays land at a satellite root: the field `only` for rational angles

* `exists_root`: the map from the centers of period `| N` to the roots, injective by `root_unique`;
* `Itf.pairs`: **the count**. There are `2^(N-1)` centers (Gleason), so at least `2^(N-1) - 1`
  roots `≠ 1/4` with a parabolic cycle of ray period `| N`; at each land at least two of the `2^N
  - 2` parameter rays with angles in `(0, 1)` fixed by `2^N`. So exactly two land at each, and
  none at `1/4`;
* `Itf.no_cross`: pairs of parameter rays do not cross;
* `Itf.no_pre`: **no parameter ray with a strictly preperiodic angle lands at such a root**, by
  parity: between `x` and `t'` the periodic angles of period `| k` come in pairs, so their number
  is even for every `k`; but for `k = l` and `k = l + P` the numbers differ by an odd number;
* `Itf.mil_only`: [Mil00b, Remark 9.4], for the angles `x` that are periodic or preperiodic under
  doubling.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
open MLC.Crossing (rayG)
open MLC.Pseudo (Lands)
open MLC.Fib (PLands)
open MLC.Quad (MultChart)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c z y r e : ℂ} {N p q a : ℕ} {t t' x : ℝ}

/-- a parameter with a fixed point of `f^N` of multiplier `1` -/
def Rt (N : ℕ) : Set ℂ := {r | ∃ w, (f r)^[N] w = w ∧ deriv (f r)^[N] w = 1}

/-- the component with the center `e` has a root -/
lemma exists_root (hRM : Ident.RiemannMapping) (hN : 0 < N) (he : (f e)^[N] 0 = 0) :
    ∃ r ∈ Rt N,
      ∃ (d : ℕ) (_ : NeZero d) (ψ : ℂ → ℂ),
        MultChart d ψ ∧ ψ 0 = e ∧ MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ :=
  by
  have h1 : Function.IsPeriodicPt (f e) N 0 := he
  set d := Function.minimalPeriod (f e) 0 with hd
  have hd0 : 0 < d := h1.minimalPeriod_pos hN
  have : NeZero d := ⟨hd0.ne'⟩
  have C : IsCycle e d 0 0 := ⟨hd0, rfl, by
    rw [(iter_deriv _ _ _).deriv]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hd0) (by simp)⟩
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle C
  obtain ⟨ψ, h2, h3⟩ := Qch.charts d e B (by rw [hB]; simp)
  rw [hB] at h3
  obtain ⟨r, -, hr⟩ :=
    (Metric.isCompact_of_isClosed_isBounded MLC.isClosed_M
          ((isBounded_iff_forall_norm_le).2
            ⟨2, fun x hx => Btt.M_bdd hx⟩)).exists_mapClusterPt
      (f := 𝓝[ball (0 : ℂ) 1] 1) (u := ψ)
      (by
        refine tendsto_principal.2 (eventually_of_mem self_mem_nhdsWithin fun l hl => ?_)
        obtain ⟨ζ, hζ⟩ := multChart_cycle h2 hl
        exact mem_M_of_attr hRM hζ (mem_ball_zero_iff.1 hl))
  refine ⟨r, ?_, d, this, ψ, h2, h3, hr⟩
  obtain ⟨y, -, -, -, -, -, -, h4, h5⟩ := cluster_cyc hRM h2 hr
  obtain ⟨j, hj⟩ := h1.minimalPeriod_dvd
  exact
    ⟨y, by rw [hj, Function.iterate_mul]; exact Function.iterate_fixed h4 j, by
      rw [hj, RootP.mult_pow h4, h5, one_pow]⟩

/-- the parabolic cycle has one period and one multiplier -/
lemma par_data {p' q' : ℕ} {y' l l' : ℂ} (hF : RootMap.Flower) (C : IsCycle r p y l)
    (hq : 0 < q) (hl : IsPrimitiveRoot l q) (C' : IsCycle r p' y' l') (hq' : 0 < q')
    (hl' : IsPrimitiveRoot l' q') : p = p' ∧ q = q' :=
  by
  obtain ⟨i, hi⟩ :=
    RootMap.oneCycle hF r y l p q C hq hl y' p' C'.pos C'.fix
      (by rw [C'.mult, hl'.norm'_eq_one hq'.ne'])
  have D := SatRoot.isCycle_shift C i
  rw [← hi] at D
  have h1 : p = p' := D.per.symm.trans C'.per
  subst h1
  have h2 : l = l' := D.mult.symm.trans C'.mult
  subst h2
  exact ⟨rfl, hl.unique hl'⟩

/-- there are at least `2^k` roots -/
lemma roots_card (hRM : Ident.RiemannMapping) (hF : RootMap.Flower)
    (hU : Cusp.Uniformization) (hS : Near.Schottky) (k : ℕ) : 2 ^ k ≤ (Rt (k + 1)).ncard :=
  by
  obtain ⟨h1, h2⟩ := LitRen.centers_ncard k
  rw [← h2]
  choose! ρ hρ using fun e (he : e ∈ {c : ℂ | (f c)^[k + 1] 0 = 0}) =>
    exists_root hRM (Nat.succ_pos k) he
  refine
    ncard_le_ncard_of_injOn ρ (fun e he => (hρ e he).1) (fun e he e' he' h => ?_)
      (par_finite (Nat.succ_pos k))
  obtain ⟨-, d, hd, ψ, h3, h4, h5⟩ := hρ e he
  obtain ⟨-, d', hd', ψ', h3', h4', h5'⟩ := hρ e' he'
  rw [← h] at h5'
  obtain ⟨p, q, y, l, C, hq, hl, e1⟩ := root_period hRM h3 h5
  obtain ⟨p', q', y', l', C', hq', hl', e1'⟩ := root_period hRM h3' h5'
  obtain ⟨e2, e3⟩ := par_data hF C hq hl C' hq' hl'
  have e4 : d = d' := by rw [e1, e1', e2, e3]
  subst e4
  rw [← h4, ← h4']
  exact root_unique hRM hF hU hS h3 h3' h5 h5' (mem_ball_self one_pos)

/-- at least two rays at each root `≠ 1/4` -/
lemma Itf.two_rays (I : Itf Φ Y R) (hN : 0 < N) (hr : r ∈ Rt N) (h4 : r ≠ 1 / 4) :
    ∃ t ∈ Fx N, ∃ t' ∈ Fx N, t ≠ t' ∧ PLands Φ t r ∧ PLands Φ t' r :=
  by
  obtain ⟨w, h1, h2⟩ := hr
  obtain ⟨p, q, l, C, hq, hl⟩ := cyc_of_one hN h1 h2
  obtain ⟨j, hj⟩ : p ∣ N := by rw [← C.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h1
  have h3 := h2
  rw [hj, RootP.mult_pow C.fix, C.mult] at h3
  obtain ⟨m, hm⟩ := hl.dvd_of_pow_eq_one _ h3
  have e : N = p * q * m := by rw [hj, hm, mul_assoc]
  have hpq : 2 ≤ p * q := by
    by_contra h
    have hp := C.pos
    have h5 : p * q = 1 := by have := Nat.mul_pos hp hq; omega
    obtain rfl : p = 1 := Nat.dvd_one.1 ⟨q, h5.symm⟩
    obtain rfl : q = 1 := by omega
    have h6 : l = 1 := by have := hl.pow_eq_one; rwa [pow_one] at this
    have h7 : f r w = w := C.fix
    have h8 := C.mult
    rw [fix_deriv h7, pow_one, h6] at h8
    apply h4
    rw [fix_card h7, h8, Chart.cardioid]; norm_num
  obtain ⟨t, t', A⟩ := I.arc C hl hq hpq
  have P := I.portrait C hl hq A
  have a1 := P.pos; have a2 := P.lt; have a3 := P.lt_one
  exact
    ⟨t, ⟨a1, by linarith, e ▸ fix_mul P.per m⟩, t', ⟨by linarith, a3, e ▸ fix_mul P.per' m⟩,
      a2.ne, P.lands, P.lands'⟩

/-- **The count.** -/
theorem Itf.pairs (I : Itf Φ Y R) (hU : Cusp.Uniformization) (hS : Near.Schottky)
    (hN : 0 < N) :
    ∀ θ ∈ Fx N,
      ∃ r ∈ M,
        r ≠ 1 / 4 ∧
          PLands Φ θ r ∧
            ∃ θ' ∈ Fx N,
              θ' ≠ θ ∧ PLands Φ θ' r ∧ ∀ u ∈ Fx N, PLands Φ u r → u = θ ∨ u = θ' :=
  by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨f1, f2⟩ := Fx_card (n := k + 1) hN
  have g1 : (Rt (k + 1)).Finite := par_finite hN
  have g2 := roots_card I.riem I.flower hU hS k
  choose! L hL using fun θ (hθ : θ ∈ Fx (k + 1)) => param_lands I.ext I.boe I.dh hN hθ.2.2
  have hLR : ∀ θ ∈ Fx (k + 1), L θ ∈ Rt (k + 1) := fun θ hθ => by
    obtain ⟨-, -, w, -, h1, h2⟩ := hL θ hθ; exact ⟨w, h1, h2⟩
  have huq : ∀ θ ∈ Fx (k + 1), ∀ r, PLands Φ θ r → L θ = r := fun θ hθ r h =>
    tendsto_nhds_unique (hL θ hθ).2.1 h
  set A : Finset ℝ := f1.toFinset with hA
  set S : Finset ℂ := g1.toFinset.erase (1 / 4) with hSd
  have mA : ∀ θ, θ ∈ A ↔ θ ∈ Fx (k + 1) := fun θ => f1.mem_toFinset
  have mS : ∀ r, r ∈ S ↔ r ≠ 1 / 4 ∧ r ∈ Rt (k + 1) := fun r => by
    rw [hSd, Finset.mem_erase, g1.mem_toFinset]
  have cA : A.card ≤ 2 * (2 ^ k - 1) :=
    by
    rw [hA, ← ncard_eq_toFinset_card _ f1]
    refine f2.trans ?_
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega
  have cS : 2 ^ k - 1 ≤ S.card :=
    by
    rw [ncard_eq_toFinset_card _ g1] at g2
    have : g1.toFinset.card - 1 ≤ S.card := by rw [hSd]; exact Finset.pred_card_le_card_erase
    omega
  have fib : ∀ r ∈ S, 2 ≤ (A.filter fun θ => L θ = r).card := fun r hr =>
    by
    obtain ⟨h4, h5⟩ := (mS r).1 hr
    obtain ⟨t, ht, t', ht', hne, l1, l2⟩ := I.two_rays hN h5 h4
    exact
      Finset.one_lt_card.2
        ⟨t, Finset.mem_filter.2 ⟨(mA t).2 ht, huq t ht r l1⟩, t',
          Finset.mem_filter.2 ⟨(mA t').2 ht', huq t' ht' r l2⟩, hne⟩
  have hsum :
    ∑ r ∈ S, (A.filter fun θ => L θ = r).card = (A.filter fun θ => L θ ∈ S).card :=
    by
    rw [Finset.card_eq_sum_card_fiberwise (f := L) (s := A.filter fun θ => L θ ∈ S) (t := S)
        fun θ hθ => (Finset.mem_filter.1 hθ).2]
    refine Finset.sum_congr rfl fun r hr => congrArg Finset.card ?_
    ext θ; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h1 : S.card * 2 ≤ ∑ r ∈ S, (A.filter fun θ => L θ = r).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fib
  have h2 : (A.filter fun θ => L θ ∈ S).card ≤ A.card := Finset.card_filter_le _ _
  have hall : A.filter (fun θ => L θ ∈ S) = A :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have htwo : ∀ r ∈ S, (A.filter fun θ => L θ = r).card = 2 :=
    by
    have h3 : ∑ r ∈ S, 2 = ∑ r ∈ S, (A.filter fun θ => L θ = r).card := by
      rw [Finset.sum_const, smul_eq_mul]; omega
    exact fun r hr => ((Finset.sum_eq_sum_iff_of_le fib).1 h3 r hr).symm
  intro θ hθ
  have h3 : L θ ∈ S := by
    have h4 := (mA θ).2 hθ
    rw [← hall] at h4; exact (Finset.mem_filter.1 h4).2
  have h5 := hL θ hθ
  refine ⟨L θ, h5.1, ((mS _).1 h3).1, h5.2.1, ?_⟩
  have hθf : θ ∈ A.filter fun u => L u = L θ := Finset.mem_filter.2 ⟨(mA θ).2 hθ, rfl⟩
  obtain ⟨u, v, huv, h6⟩ := Finset.card_eq_two.1 (htwo _ h3)
  have key :
    ∀ θ',
      θ' ≠ θ →
        (A.filter fun u => L u = L θ) = { θ, θ' } →
          ∃ θ' ∈ Fx (k + 1),
            θ' ≠ θ ∧
              PLands Φ θ' (L θ) ∧ ∀ u ∈ Fx (k + 1), PLands Φ u (L θ) → u = θ ∨ u = θ' :=
    fun θ' hne h =>
    by
    have h7 : θ' ∈ A.filter fun u => L u = L θ := by rw [h]; simp
    obtain ⟨h8, h9⟩ := Finset.mem_filter.1 h7
    refine ⟨θ', (mA _).1 h8, hne, h9 ▸ (hL θ' ((mA _).1 h8)).2.1, fun u hu hl => ?_⟩
    have h10 : u ∈ A.filter fun u => L u = L θ :=
      Finset.mem_filter.2 ⟨(mA u).2 hu, huq u hu _ hl⟩
    rw [h] at h10; simpa using h10
  rw [h6] at hθf
  rcases Finset.mem_insert.1 hθf with h | h
  · subst h; exact key v huv.symm h6
  · rw [Finset.mem_singleton] at h; subst h; exact key u huv (by rw [h6, Finset.pair_comm])

/-- **Pairs of parameter rays do not cross.** -/
lemma Itf.no_cross (I : Itf Φ Y R) {a b u v : ℝ} (hc : c ∈ M) (hr : r ∈ M) (hne : r ≠ c)
    (h0 : 0 < a) (h1 : a < b) (h2 : b < 1) (la : PLands Φ a c) (lb : PLands Φ b c)
    (hu : u ∈ Ioo a b) (h3 : 0 < v) (h4 : v < 1)
    (lu : PLands Φ u r) (lv : PLands Φ v r) : v ∈ Ioo a b := by
  have X := WakeD.param_ex I.ext
  have hesc : ∀ {w}, w ∈ M → ∀ θ s, 0 < s → rayG Φ θ s ≠ w :=
    fun hw θ s hs h => X.esc θ s hs (h ▸ hw)
  have hva : v ≠ a := fun h => hne (tendsto_nhds_unique (h ▸ lv) la)
  have hvb : v ≠ b := fun h => hne (tendsto_nhds_unique (h ▸ lv) lb)
  by_contra hv
  -- the two rays with their landing point avoid the rays at `c`
  have av : ∀ {θ θ' : ℝ}, 0 < θ → θ < 1 → 0 < θ' → θ' < 1 → θ ≠ θ' →
      ry (rayG Φ) r θ ⊆ (ry (rayG Φ) c θ')ᶜ := fun {θ θ'} p1 p2 p3 p4 hn w hw hw' => by
    rcases hw with rfl | ⟨s, hs, rfl⟩
    · rcases hw' with h | ⟨s, hs, h⟩
      · exact hne h
      · exact hesc hr θ' s hs h
    · rcases hw' with h | ⟨s', hs', h⟩
      · exact hesc hc θ s hs h
      · obtain ⟨-, n, hn'⟩ := (X.inj θ' θ s' s hs' hs).1 h
        have q1 : (-1 : ℝ) < n := by linarith
        have q2 : (n : ℝ) < 1 := by linarith
        have q3 : (-1 : ℤ) < n := by exact_mod_cast q1
        have q4 : n < (1 : ℤ) := by exact_mod_cast q2
        have q5 : n = 0 := by omega
        rw [q5, Int.cast_zero, add_zero] at hn'; exact hn hn'
  have hC : IsPreconnected (ry (rayG Φ) r u ∪ ry (rayG Φ) r v) :=
    IsPreconnected.union r (Or.inl rfl) (Or.inl rfl) (X.ry_conn lu) (X.ry_conn lv)
  have hd : ry (rayG Φ) r u ∪ ry (rayG Φ) r v ⊆ (ry (rayG Φ) c a ∪ ry (rayG Φ) c b)ᶜ := by
    rw [compl_union]
    have u0 := hu.1; have u1 := hu.2
    exact union_subset
      (subset_inter (av (by linarith) (by linarith) h0 (by linarith) u0.ne')
        (av (by linarith) (by linarith) (by linarith) h2 u1.ne))
      (subset_inter (av h3 h4 h0 (by linarith) hva) (av h3 h4 (by linarith) h2 hvb))
  have h5 : ∃ v', v' ∈ Ioo b (a + 1) ∧ rayG Φ v' 1 = rayG Φ v 1 := by
    rcases lt_or_gt_of_ne hva with h | h
    · refine ⟨v + (1 : ℤ), ⟨by push_cast; linarith, by push_cast; linarith⟩, X.add v 1 one_pos⟩
    · refine ⟨v, ⟨lt_of_le_of_ne (not_lt.1 fun h' => hv ⟨h, h'⟩) (Ne.symm hvb), by linarith⟩, rfl⟩
  obtain ⟨v', h6, h7⟩ := h5
  exact X.sep I.jan la lb (hesc hc) h1 (by linarith) hu h6 one_pos one_pos hC
    (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
    (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, h7.symm⟩)) hd

/-- the periodic angles between two rays at `c` come in pairs -/
lemma Itf.even_between (I : Itf Φ Y R) (hU : Cusp.Uniformization) (hS : Near.Schottky)
    (hc : c ∈ M) (hN : 0 < N) {a b : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : b < 1)
    (la : PLands Φ a c) (lb : PLands Φ b c)
    (hno : ∀ u ∈ Fx N, u ∈ Ioo a b → ¬PLands Φ u c) : Even (Fx N ∩ Ioo a b).ncard := by
  classical
  have hfin : (Fx N ∩ Ioo a b).Finite := (Fx_card hN).1.inter_of_left _
  have P := I.pairs hU hS hN
  choose! ρ h3 h4 h5 σ h6 h7 h8 h9 using P
  have hm : ∀ u ∈ Fx N ∩ Ioo a b, σ u ∈ Fx N ∩ Ioo a b := fun u hu =>
    ⟨h6 u hu.1,
      I.no_cross hc (h3 u hu.1) (fun e => hno u hu.1 hu.2 (e ▸ h5 u hu.1)) h0 h1 h2 la lb
        hu.2 (h6 u hu.1).1 (h6 u hu.1).2.1 (h5 u hu.1) (h8 u hu.1)⟩
  have hinv : ∀ u ∈ Fx N, σ (σ u) = u := fun u hu =>
    by
    have e : ρ (σ u) = ρ u := tendsto_nhds_unique (h5 _ (h6 u hu)) (h8 u hu)
    rcases h9 (σ u) (h6 u hu) u hu (e ▸ h5 u hu) with h | h
    · exact absurd h.symm (h7 u hu)
    · exact h.symm
  rw [ncard_eq_toFinset_card _ hfin]
  have h10 : ∑ u ∈ hfin.toFinset, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun u _ => σ u) (fun u _ => by decide)
      (fun u hu _ => h7 u (hfin.mem_toFinset.1 hu).1)
      (fun u hu => hfin.mem_toFinset.2 (hm u (hfin.mem_toFinset.1 hu)))
      (fun u hu => hinv u (hfin.mem_toFinset.1 hu).1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h10
  exact (ZMod.natCast_eq_zero_iff_even).1 h10

/-- the number of these angles -/
lemma count_between (hN : 0 < N) {a b : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : b < 1) :
    ((Fx N ∩ Ioo a b).ncard : ℤ) = ⌈(2 ^ N - 1) * b⌉ - 1 - ⌊(2 ^ N - 1) * a⌋ := by
  classical
  have h3 : (0 : ℝ) < 2 ^ N - 1 := by have := one_lt_pow₀ (one_lt_two (α := ℝ)) hN.ne'; linarith
  have e :
    Fx N ∩ Ioo a b =
      (fun j : ℤ => (j : ℝ) / (2 ^ N - 1)) ''
        (Finset.Ioo ⌊(2 ^ N - 1) * a⌋ ⌈(2 ^ N - 1) * b⌉ : Finset ℤ) :=
    by
    ext u
    simp only [mem_inter_iff, mem_image, Finset.coe_Ioo, mem_Ioo]
    constructor
    · rintro ⟨⟨-, -, m, hm⟩, h4, h5⟩
      have h6 : (m : ℝ) = (2 ^ N - 1) * u := by linarith
      refine ⟨m, ⟨Int.floor_lt.2 ?_, Int.lt_ceil.2 ?_⟩, by rw [h6]; field_simp⟩
      · rw [h6]; exact mul_lt_mul_of_pos_left h4 h3
      · rw [h6]; exact mul_lt_mul_of_pos_left h5 h3
    · rintro ⟨m, ⟨h4, h5⟩, rfl⟩
      have h6 := Int.floor_lt.1 h4; have h7 := Int.lt_ceil.1 h5
      have h8 : a < m / (2 ^ N - 1) := by rw [lt_div_iff₀ h3]; linarith
      have h9 : m / (2 ^ N - 1) < b := by rw [div_lt_iff₀ h3]; linarith
      exact ⟨⟨by linarith, by linarith, m, by field_simp; ring⟩, h8, h9⟩
  have hle : ⌊(2 ^ N - 1) * a⌋ < ⌈(2 ^ N - 1) * b⌉ :=
    Int.floor_lt.2 ((mul_lt_mul_of_pos_left h1 h3).trans_le (Int.le_ceil _))
  rw [e,
    ncard_image_of_injective _ fun i j h => by
      have := (div_left_inj₀ h3.ne').1 h
      exact_mod_cast this,
    ncard_coe_finset, Int.card_Ioo]
  omega

/-- **Parity**: the interval from a preperiodic angle to a periodic one, or conversely -/
lemma parity {l P : ℕ} (hl : 0 < l) (hP : 0 < P) {a b : ℝ} (h0 : 0 < a) (h1 : a < b)
    (h2 : b < 1) {i j : ℤ} (hi : 2 ^ l * (2 ^ P - 1) * a = i)
    (hj : 2 ^ l * (2 ^ P - 1) * b = j) (hodd : Odd (j - i)) :
    ¬(Even (Fx l ∩ Ioo a b).ncard ∧ Even (Fx (l + P) ∩ Ioo a b).ncard) :=
  by
  rintro ⟨e1, e2⟩
  have c1 := count_between hl h0 h1 h2
  have c2 := count_between (N := l + P) (by omega) h0 h1 h2
  have q1 : ((2 : ℝ) ^ (l + P) - 1) * a = (2 ^ l - 1) * a + i := by rw [← hi, pow_add]; ring
  have q2 : ((2 : ℝ) ^ (l + P) - 1) * b = (2 ^ l - 1) * b + j := by rw [← hj, pow_add]; ring
  rw [q1, q2, Int.ceil_add_intCast, Int.floor_add_intCast] at c2
  obtain ⟨m1, m2⟩ := e1; obtain ⟨m3, m4⟩ := e2; obtain ⟨m5, m6⟩ := hodd
  omega

/-- the integer `2^l (2^P - 1) x` is odd if `l` is the preperiod -/
lemma odd_pre {l P : ℕ} (hl : 0 < l) {i : ℤ} (hi : 2 ^ l * (2 ^ P - 1) * x = i)
    (hmin : ∀ m : ℤ, 2 ^ (l - 1) * (2 ^ P - 1) * x ≠ m) : Odd i :=
  by
  rw [← Int.not_even_iff_odd]
  rintro ⟨m, hm⟩
  refine hmin m ?_
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [hm, pow_succ] at hi; push_cast at hi
  simp only [Nat.add_sub_cancel]; linarith

/-- **[Mil00b, Remark 9.4]** for rational angles, at every parabolic parameter `≠ 1/4` -/
theorem Itf.only_rat (I : Itf Φ Y R) (hU : Cusp.Uniformization) (hS : Near.Schottky) {l : ℂ}
    (D : IsCycle c p z l) (hl : IsPrimitiveRoot l q) (hq : 0 < q) (A : CharArc R c z t t')
    (hx : ∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) (h : PLands Φ x c)
        : ∃ m : ℤ, x = t + m ∨ x = t' + m := by
  have X := WakeD.param_ex I.ext
  have P := I.portrait D hl hq A
  have a1 := P.pos; have a2 := P.lt; have a3 := P.lt_one
  have hc := P.root_mem
  have hn : 0 < p * q := Nat.mul_pos D.pos hq
  have mt : t ∈ Fx (p * q) := ⟨a1, by linarith, P.per⟩
  have mt' : t' ∈ Fx (p * q) := ⟨by linarith, a3, P.per'⟩
  have up : ∀ {u : ℝ} (j : ℕ), u ∈ Fx (p * q) → u ∈ Fx (p * q * j) := fun j hu => ⟨hu.1, hu.2.1,
      fix_mul hu.2.2 j⟩
  -- the periodic angles at `c`
  have per : ∀ N, 0 < N → ∀ u ∈ Fx N, PLands Φ u c → u = t ∨ u = t' := fun N hN u hu hul => by
    have hN' : 0 < p * q * N := Nat.mul_pos hn hN
    obtain ⟨r, -, -, h1, θ', -, h2, h3, h4⟩ := I.pairs hU hS hN' t (up N mt)
    have hr : r = c := tendsto_nhds_unique h1 P.lands
    subst hr
    have h5 := h4 u ⟨hu.1, hu.2.1, by rw [mul_comm (p * q) N]; exact fix_mul hu.2.2 _⟩ hul
    have h6 := h4 t' (up N mt') P.lands'
    rcases h6 with h6 | h6
    · exact absurd h6 a2.ne'
    · rwa [← h6] at h5
  -- reduction to `[0, 1)`
  suffices H : ∀ x : ℝ, 0 ≤ x → x < 1 → (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x =
      2 ^ l * x + m) → PLands Φ x c → x = t ∨ x = t' by
    have h1 : PLands Φ (Int.fract x) c := by
      have := X.ld_add (-⌊x⌋) h
      rwa [show x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x by rw [Int.fract]; push_cast; ring] at this
    have h2 := H (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x) (by
      obtain ⟨l, n, h3, m, h4⟩ := hx
      refine ⟨l, n, h3, m - 2 ^ (l + n) * ⌊x⌋ + 2 ^ l * ⌊x⌋, ?_⟩
      rw [Int.fract]; push_cast; linear_combination h4) h1
    exact ⟨⌊x⌋, h2.imp (fun h => by rw [← h]; exact (Int.fract_add_floor x).symm)
        fun h => by rw [← h]; exact (Int.fract_add_floor x).symm⟩
  clear hx h
  intro x x0 x1 hx h
  obtain ⟨l₀, n, hn0, m, hm⟩ := hx
  -- the common period `P'` and the preperiod `l`
  set P' := p * q * n with hP'
  have hP0 : 0 < P' := Nat.mul_pos hn hn0
  have hex : ∃ l : ℕ, ∃ m : ℤ, 2 ^ l * (2 ^ P' - 1) * x = m := by
    obtain ⟨m', hm'⟩ := fix_mul (θ := 2 ^ l₀ * x) (a := n) ⟨m,
        by rw [← mul_assoc, ← pow_add, add_comm n]; exact hm⟩ (p * q)
    exact ⟨l₀, m', by rw [hP', mul_comm (p * q)]; linarith⟩
  classical
  obtain ⟨l, hl0, hlmin⟩ : ∃ l : ℕ, (∃ m : ℤ, 2 ^ l * (2 ^ P' - 1) * x = m) ∧ ∀ k < l, ¬ ∃ m : ℤ,
      2 ^ k * (2 ^ P' - 1) * x = m := ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min
      hex hk⟩
  obtain ⟨i, hi⟩ := hl0
  have int_of : ∀ {u : ℝ}, u ∈ Fx (p * q) → ∃ j : ℤ, (2 ^ P' - 1) * u = j := fun hu => by
    obtain ⟨j, hj⟩ := (up n hu).2.2; exact ⟨j, by linarith⟩
  rcases Nat.eq_zero_or_pos l with rfl | hlp
  · -- `x` is periodic
    rw [pow_zero, one_mul] at hi
    rcases x0.eq_or_lt with h0 | h0
    · -- the ray `0`: not at `c`, as the two rays `t`, `t'` are not fixed
      exfalso
      obtain ⟨r, hr, h1, w, h2, h3, h4⟩ := param_lands I.ext I.boe I.dh one_pos (θ := 0) ⟨0,
          by simp⟩
      have hr' : r = c := tendsto_nhds_unique h1 (show PLands Φ 0 c from by rw [h0]; exact h)
      subst hr'
      obtain ⟨j, C, hd⟩ := I.crit D hl hq A
      obtain ⟨p1, q1, l1, C1, hq1, hl1⟩ := cyc_of_one one_pos h3 h4
      obtain ⟨e1, e2⟩ := par_data I.flower D hq hl C1 hq1 hl1
      have hp1 : p1 = 1 := by
        have : p1 ∣ 1 := by rw [← C1.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h3
        exact Nat.dvd_one.1 this
      have hq' : q1 = 1 := by
        subst hp1
        have h5 := C1.mult; rw [h4] at h5
        rw [← h5] at hl1; exact (IsPrimitiveRoot.one).unique hl1 |>.symm
      have := P.two_le
      rw [e1, e2, hp1, hq'] at this; omega
    · exact per P' hP0 x ⟨h0, x1, i, by linarith⟩ h
  · -- `x` is preperiodic
    exfalso
    have hodd : Odd i := odd_pre hlp hi fun m hm => hlmin (l - 1) (by omega) ⟨m, hm⟩
    have hx0 : 0 < x := x0.lt_of_ne fun e => by
      rw [← e, mul_zero] at hi
      have : i = 0 := by exact_mod_cast hi.symm
      rw [this] at hodd; exact absurd hodd (by decide)
    have hev : ∀ {u : ℝ}, u ∈ Fx (p * q) → ∃ j : ℤ, 2 ^ l * (2 ^ P' - 1) * u = j ∧ Even j :=
        fun hu => by
      obtain ⟨j, hj⟩ := int_of hu
      refine ⟨2 ^ l * j, by push_cast; rw [← hj]; ring, (Int.even_pow.2 ⟨by decide,
          hlp.ne'⟩).mul_right j⟩
    have hxne : ∀ {u : ℝ}, u ∈ Fx (p * q) → x ≠ u := fun hu e => by
      obtain ⟨j, h1, h2⟩ := hev hu
      rw [← e, hi] at h1
      have : i = j := by exact_mod_cast h1
      rw [this] at hodd; exact (Int.not_even_iff_odd.2 hodd) h2
    have fin : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 → PLands Φ a c → PLands Φ b c → t ∉ Ioo a b → t'
        ∉ Ioo a b → ∀ N, 0 < N → Even (Fx N ∩ Ioo a b).ncard := fun h0 h1 h2 la lb n1 n2 N hN =>
      I.even_between hU hS hc hN h0 h1 h2 la lb fun u hu hu' hul => by
        rcases per N hN u hu hul with rfl | rfl
        exacts [n1 hu', n2 hu']
    obtain ⟨j, hj, hje⟩ := hev mt; obtain ⟨j', hj', hje'⟩ := hev mt'
    rcases lt_or_gt_of_ne (hxne mt) with h1 | h1
    · have F := fin hx0 h1 (by linarith) h P.lands (fun h => lt_irrefl _ h.2) (fun h => by
        linarith [h.2])
      exact parity hlp hP0 hx0 h1 (by linarith) hi hj (hje.sub_odd hodd) ⟨F l hlp, F _ (by omega)⟩
    · rcases lt_or_gt_of_ne (hxne mt') with h2 | h2
      · have F := fin hx0 h2 a3 h P.lands' (fun h => by linarith [h.1]) (fun h => lt_irrefl _ h.2)
        exact parity hlp hP0 hx0 h2 a3 hi hj' (hje'.sub_odd hodd) ⟨F l hlp, F _ (by omega)⟩
      · have F := fin (by linarith) h2 x1 P.lands' h (fun h => by linarith [h.1])
          (fun h => lt_irrefl _ h.1)
        exact parity hlp hP0 (by linarith) h2 x1 hj' hi (hodd.sub_even hje') ⟨F l hlp,
            F _ (by omega)⟩

/-- **The field `only`, for the angles that are periodic or preperiodic under doubling** -/
theorem Itf.mil_only (I : Itf Φ Y R) (hU : Cusp.Uniformization) (hS : Near.Schottky)
    (S : SatPar c p q z a) (A : CharArc R c z t t') (x : ℝ)
    (hx : ∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) (h : PLands Φ x c) :
    ∃ m : ℤ, x = t + m ∨ x = t' + m :=
  I.only_rat hU hS S.cyc (satPar_prim S) (by have := S.two_le; omega) A hx h

end MLC.MilS
