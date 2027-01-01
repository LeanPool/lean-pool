/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFI
public import LeanPool.MandelbrotLocalConnectivity.LevA

/-! # Down a copy: `Mrep` is kept by the straightening

For a single tuning `Tun.Tuned n t t' r τ`; a composition of tunings is again `Tuned`
(`Tun.Comp`), so the hypothesis `hdown` of `trans_of` follows for all words.
* `mult_per`: `TnF.mult_same` for periodic points: the multipliers of a cycle under a hybrid
  conjugacy are equal if one of them has modulus `≤ 1`;
* `hdown`: **`τ y ∈ Mrep` implies `y ∈ Mrep`**. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Yoc
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.Tn MLC.CoverFacts MLC.FinOrb MLC.TnF
open MLC.Tun (Po Co HRes q4 Tuned)

variable {x y : ℂ} {g h : ℂ → ℂ}

/-- an iterate of a hybrid conjugacy -/
lemma hyb_iter {N K : Set ℂ} (hKN : K ⊆ N) (hK : MapsTo g K K)
    (h7 : ∀ z ∈ N, g z ∈ N → h (g z) = f y (h z)) (hx : x ∈ K) (k : ℕ) :
    h (g^[k] x) = (f y)^[k] (h x) :=
  by
  have hm : ∀ j, g^[j] x ∈ K := fun j => hK.iterate j hx
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      h7 _ (hKN (hm k)) (by rw [← Function.iterate_succ_apply' g]; exact hKN (hm (k + 1))),
      ih, ← Function.iterate_succ_apply' (f y)]

/-- **the multiplier of a cycle is preserved, if one of the two is of modulus `≤ 1`** -/
theorem mult_per {U : Set ℂ} (hg : Differentiable ℂ g) (hU : IsOpen U)
    (hh : HybVia h g (Kf g U) y) (hxK : x ∈ Kf g U) {k : ℕ} (hk : 0 < k) (hx : g^[k] x = x)
    (hle : ‖deriv g^[k] x‖ ≤ 1 ∨ ‖deriv (f y)^[k] (h x)‖ ≤ 1) :
    deriv (f y)^[k] (h x) = deriv g^[k] x :=
  by
  have hol := Gehr.hybHol h g _ y hh
  obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hh
  have hKm : MapsTo g (Kf g U) (Kf g U) := fun _ hz => Kf_maps hz
  have hgk : Differentiable ℂ g^[k] := hg.iterate k
  have hfk : Differentiable ℂ (f y)^[k] := (differentiable_f y).iterate k
  have hx' : (f y)^[k] (h x) = h x := by
    rw [← hyb_iter h2 hKm h7 hxK k, hx]
      -- the points near `x` that stay in `N` for `k` steps
  set N' : Set ℂ := ⋂ j ∈ Iic k, g^[j] ⁻¹' N with hN'
  have hN'o : IsOpen N' :=
    (finite_Iic k).isOpen_biInter fun j _ => h1.preimage (hg.continuous.iterate j)
  have hN'm : ∀ {z}, z ∈ N' → ∀ j ≤ k, g^[j] z ∈ N := fun hz j hj => mem_iInter₂.1 hz j hj
  have hN'N : N' ⊆ N := fun z hz => hN'm hz 0 (Nat.zero_le _)
  have hxN' : x ∈ N' := mem_iInter₂.2 fun j _ => h2 (hKm.iterate j hxK)
  have hconj : ∀ z ∈ N', h (g^[k] z) = (f y)^[k] (h z) := fun z hz =>
    by
    have : ∀ j ≤ k, h (g^[j] z) = (f y)^[j] (h z) := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply',
          h7 _ (hN'm hz j (by omega))
            (by rw [← Function.iterate_succ_apply' g]; exact hN'm hz _ hj),
          ih (by omega), ← Function.iterate_succ_apply' (f y)]
    exact this k le_rfl
  have hint : x ∈ interior (Kf g U) → deriv (f y)^[k] (h x) = deriv g^[k] x := fun hi =>
    by
    have hi' : InjOn h (interior (Kf g U)) := h4.mono (interior_subset.trans h2)
    refine
      (mult_conf (φ := h) (G₁ := g^[k]) (G₂ := (f y)^[k])
          (hol.differentiableAt (isOpen_interior.mem_nhds hi))
          (Koebe.deriv_ne_zero_of_injOn isOpen_interior hol hi' hi) (hgk x).hasDerivAt hx
          (hfk _).hasDerivAt ?_).symm
    filter_upwards [hN'o.mem_nhds hxN'] with z hz using hconj z hz
  by_cases a1 : ‖deriv g^[k] x‖ < 1
  · have hW : (⋂ j ∈ Iio k, g^[j] ⁻¹' U) ∈ 𝓝 x :=
      ((finite_Iio k).isOpen_biInter fun j _ =>
            hU.preimage (hg.continuous.iterate j)).mem_nhds
        (mem_iInter₂.2 fun j _ => hxK j)
    obtain ⟨δ, hδ, d1, d2⟩ := attr_ball (hgk x).hasDerivAt hx a1 hW
    refine hint (mem_interior.2 ⟨_, fun z hz j => ?_, isOpen_ball, mem_ball_self hδ⟩)
    have h9 := mem_iInter₂.1 (d1 (d2 z hz (j / k))) (j % k) (Nat.mod_lt j hk)
    rw [mem_preimage, ← Function.iterate_mul, ← Function.iterate_add_apply,
      Nat.mod_add_div] at h9
    exact h9
  by_cases a2 : ‖deriv (f y)^[k] (h x)‖ < 1
  · obtain ⟨δ, hδ, -, d2⟩ := attr_ball (hfk _).hasDerivAt hx' a2 univ_mem
    refine hint (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [h1.mem_nhds (h2 hxK),
      (h3.continuousAt (h1.mem_nhds (h2 hxK))).preimage_mem_nhds (ball_mem_nhds _ hδ)] with
      z hz hz'
    have h9 : h z ∈ h '' Kf g U := by
      rw [h8]
      have hbd : Bornology.IsBounded (⋃ i ∈ Iio k, (f y)^[i] '' closedBall (h x) δ) :=
        (Bornology.isBounded_biUnion (finite_Iio k)).2 fun i _ =>
          ((isCompact_closedBall _ _).image
              ((differentiable_f y).continuous.iterate i)).isBounded
      refine
        hbd.subset
          (range_subset_iff.2 fun j =>
            mem_iUnion₂.2
              ⟨j % k, Nat.mod_lt j hk, _, ball_subset_closedBall (d2 _ hz' (j / k)), ?_⟩)
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
    obtain ⟨w, hw, e⟩ := h9
    rwa [← h4 (h2 hw) hz e]
  · refine
      mult_eq (N := N') (H := H)
        ⟨hN'o, h3.mono hN'N, h4.mono hN'N, fun z hz => h5 z (hN'N hz)⟩ ?_ hgk hfk hxN' hx
        (fun z hz _ => hconj z hz) (norm_pos_iff.1 (by linarith [not_lt.1 a1])) ?_
    · rw [ae_restrict_iff' h1.measurableSet] at h6
      filter_upwards [h6] with z hz hz' using hz (hN'N hz')
    · exact
        hle.imp (fun h => le_antisymm h (not_lt.1 a1)) fun h => le_antisymm h (not_lt.1 a2)

/-- if `f_b^n` has a restriction of class `y` and `b ∈ Mrep`, then `y ∈ Mrep`: a nonrepelling
cycle or a finite critical orbit of `f_y` would come from one of `f_b` -/
theorem mrep_of_res {b : ℂ} {n : ℕ} (hn : 0 < n) {y : M} (hb : b ∈ Mrep) (hr : HRes b n y)
    : (y : ℂ) ∈ Mrep := by
  obtain ⟨U, V, hQ, h0K, -, hyb⟩ := hr
  obtain ⟨ψ, hψ⟩ := hyb_iff.1 hyb
  have hgd := Pseudo.f_iter_diff b n
  have hKm : MapsTo (f b)^[n] (Kf (f b)^[n] U) (Kf (f b)^[n] U) := fun _ hz => Kf_maps hz
  obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hψ
  refine ⟨y.property, fun k hk w hw => ?_, ?_⟩
  · by_contra hcon
    have hwK : w ∈ ψ '' Kf (f b)^[n] U := by
      rw [h8]
      refine ((finite_Iio k).image fun i => (f y)^[i] w).isBounded.subset (range_subset_iff.2 fun
          j => ⟨j % k, Nat.mod_lt j hk, ?_⟩)
      exact (show Function.IsPeriodicPt (f y) k w from hw).iterate_mod_apply j
    obtain ⟨ζ, hζ, rfl⟩ := hwK
    have hper : ((f b)^[n])^[k] ζ = ζ := h4 (h2 (hKm.iterate k hζ)) (h2 hζ) (by rw [hyb_iter h2
        hKm h7 hζ, hw])
    have h10 := mult_per hgd hQ.isOpen hψ hζ hk hper (Or.inr (not_lt.1 hcon))
    rw [h10, ← Function.iterate_mul] at hcon
    exact hcon (hb.2.1 (n * k) (Nat.mul_pos hn hk) ζ (by rw [Function.iterate_mul]; exact hper))
  · -- the critical orbit
    have h0N : (0 : ℂ) ∈ N := h2 h0K
    have hz : ψ 0 = 0 := by
      have hN' : N ∩ (f b)^[n] ⁻¹' N ∈ 𝓝 (0 : ℂ) := (h1.inter (h1.preimage
          hgd.continuous)).mem_nhds ⟨h0N, h2 (hKm h0K)⟩
      exact Lev.crit_zero (g := (f b)^[n]) hN' (h3.continuousAt (h1.mem_nhds h0N))
          (h4.mono inter_subset_left) (fun z => Pseudo.f_iter_even b z hn) fun z hz => h7 z hz.1
          hz.2
    by_contra hfin
    rw [not_infinite] at hfin
    -- two equal points of the critical orbit of `f_y`
    obtain ⟨i, -, j, -, hij, e⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo (fun i _ =>
        mem_range_self i) hfin
    have e' : (f y)^[i] 0 = (f y)^[j] 0 := e
    have h10 : ∀ i, ψ (((f b)^[n])^[i] 0) = (f y)^[i] 0 := fun i => by rw [hyb_iter h2 hKm h7 h0K,
        hz]
    rw [← h10, ← h10] at e'
    have h11 := h4 (h2 (hKm.iterate i h0K)) (h2 (hKm.iterate j h0K)) e'
    rw [← Function.iterate_mul, ← Function.iterate_mul] at h11
    have key : ∀ i j : ℕ, i < j → (f b)^[n * i] 0 = (f b)^[n * j] 0 → False := fun i j hlt e => by
      have h12 : n * i < n * j := Nat.mul_lt_mul_of_pos_left hlt hn
      refine hb.2.2 (finite_of_per (j := n * i) (k := n * j - n * i) (by omega) ?_)
      change (f b)^[n * j - n * i] ((f b)^[n * i] 0) = (f b)^[n * i] 0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h12.le]; exact e.symm
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h h11
    · exact key j i h h11.symm

/-- the root of a copy is parabolic -/
lemma root_not {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Po n t t' r) : r ∉ Mrep := fun h =>
  by
  obtain ⟨p, q, y, l, hy, -, hq, e, -, hd⟩ := root_data P
  have h1 : (f r)^[n] y = y :=
    by
    rw [← e, Function.iterate_mul]
    have : (f r)^[p] y = y := by
      have := Function.iterate_minimalPeriod (f := f r) (x := y); rwa [hy.per] at this
    exact Function.iterate_fixed this q
  have h2 := h.2.1 n (by rw [← e]; exact Nat.mul_pos hy.pos hq) y h1
  rw [hd, norm_one] at h2; exact lt_irrefl _ h2

/-- **down a copy** -/
theorem hdown {n : ℕ} {t t' : ℝ} {r : ℂ} {τ : M → M} (P : Po n t t' r)
    (T : Tuned n t t' r τ) (y : M) (h : ((τ y : M) : ℂ) ∈ Mrep) : (y : ℂ) ∈ Mrep :=
  by
  have hn : 0 < n := by
    obtain ⟨p, q, y, l, hy, -, hq, e, -, -⟩ := root_data P
    rw [← e]
    exact Nat.mul_pos hy.pos hq
  by_cases hy : y = q4
  · exact absurd (by rw [hy, T.root] at h; exact h) (root_not P)
  · exact mrep_of_res hn h (T.cls y (Or.inl hy))

end MLC.Yoc
