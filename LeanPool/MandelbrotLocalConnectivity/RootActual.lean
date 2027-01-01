/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.TwoCoords
public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.Sibling19
public import LeanPool.MandelbrotLocalConnectivity.SatRays

/-!
# The objects at the root of an actual satellite component

Source: `papers/jas26b.pdf`, Lemma 10.2(b), Lemma 15.1, Sections 16 and 18.1. The file gives the
hypotheses `Two.RootHyp` of Section 18, and `Chains.Root`, `Chains.Julia` of
Section 21, for the satellite components of a chain (`Delay.Chain`), with constants chosen before
the component.

* `Kf_compact`, `Kf_full`: the filled Julia set is compact and has a connected complement (proved
  here, by the maximum principle).
* `root_cycle`: at the root the vertices are a cycle of period `n₋` with the multiplier `ξ`, from
  `AMap.lemma_5_3`.
* `basins_of`: the `n = n₋ k` immediate basins at a parabolic cycle; the count of petals of Lemma
  15.1 is `SatRoot.LeauFatou.nondeg`.
* `rt`, `cm`: the notation of Section 18 for `Visits.Sat`; the shift `h` is reduced modulo `n`.
* `rootHyp_of`, `rootHyp`: `Two.RootHyp`. `passage` is `Visits.passageHyp`.
* `root_julia`, `root_actual`: `Chains.Root` and `Chains.Julia` for `k` large.

Hypotheses.
* ACCEPTED: `Near.Schottky`; `Vertex.BasinFact`; `AMap.ParabolicFact`; `RootMap.Flower`
  (Leau-Fatou flower theorem with Fatou coordinates, [Mil90, Section 7]);
  `Two.RiemannMapping`; `Centers.Ext` (the inverse Böttcher map in both variables; `RootFacts` is
  stated with it).
* NEW: `Centers.RootFacts`, of which only the first half of Lemma 10.2(b), the parabolic model `v
  - 1/v`, is used. The structures `Visits.Sat` and `SatAll.SatComp` carry the
  labels of their fields.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.RootActual
open MLC.Delay MLC.FinOrb MLC.Centers MLC.RootMap

/-! ## 1. The filled Julia set -/

lemma mem_Kf {c z : ℂ} : z ∈ Two.Kf c ↔ Gr c z = 0 :=
  by
  constructor
  · intro h
    obtain ⟨B, hB⟩ :=
      Bornology.IsBounded.exists_norm_le
        (show Bornology.IsBounded (range fun m : ℕ => (f c)^[m] z) from h)
    have hj : ∀ j : ℕ, Gr c z ≤ (Real.log (max 1 B) + Real.log (1 + ‖c‖)) / 2 ^ j :=
      fun j => by
      have h2 := Gr_le c ((f c)^[j] z)
      have h3 : FinOrb.Lp ((f c)^[j] z) ≤ Real.log (max 1 B) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le_max le_rfl (hB _ (mem_range_self j)))
      rw [Gr_iter] at h2
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 :
      Tendsto (fun j : ℕ => (Real.log (max 1 B) + Real.log (1 + ‖c‖)) / 2 ^ j) atTop
        (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact le_antisymm (ge_of_tendsto' h2 hj) (Gr_nonneg _ _)
  · intro h
    change Bornology.IsBounded (range fun m : ℕ => (f c)^[m] z)
    refine isBounded_iff_forall_norm_le.2 ⟨1 + ‖c‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact norm_le_of_Gr' (by rw [Gr_iter, h, mul_zero])

lemma Kf_eq (c : ℂ) : Two.Kf c = {z | Gr c z = 0} := Set.ext fun _ => mem_Kf
lemma int_Kf (c : ℂ) : interior (Two.Kf c) = intK c := by rw [Kf_eq]; rfl

/-- the filled Julia set is compact -/
theorem Kf_compact (c : ℂ) : IsCompact (Two.Kf c) :=
  by
  rw [Kf_eq]
  refine
    (isCompact_closedBall (0 : ℂ) (1 + ‖c‖)).of_isClosed_subset
      (isClosed_eq (Gr_continuous c) continuous_const) fun z hz => ?_
  rw [mem_closedBall_zero_iff]; exact norm_le_of_Gr' hz

/-- the complement of the filled Julia set is connected (maximum principle) -/
theorem Kf_full (c : ℂ) : IsPreconnected (Two.Kf c)ᶜ :=
  by
  have hK := Kf_compact c
  have h1 := Pseudo.conn_ext (R := 1 + ‖c‖) (by positivity)
  have hsub : (closedBall (0 : ℂ) (1 + ‖c‖))ᶜ ⊆ (Two.Kf c)ᶜ :=
    compl_subset_compl.2 fun z hz => by
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_Gr' (mem_Kf.1 hz)
  obtain ⟨u, hu⟩ := h1.nonempty
  have h2 :
    ∀ x ∈ (Two.Kf c)ᶜ,
      connectedComponentIn (Two.Kf c)ᶜ x = connectedComponentIn (Two.Kf c)ᶜ u :=
    by
    intro x hx
    by_contra hne
    have hb : Bornology.IsBounded (connectedComponentIn (Two.Kf c)ᶜ x) :=
      by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + ‖c‖)).subset fun y hy => ?_
      by_contra hy'
      have h3 := h1.isPreconnected.subset_connectedComponentIn hu hsub hy'
      exact hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq h3).symm)
    refine hx (mem_Kf.2 (mem_Kf.1 ?_))
    change Bornology.IsBounded (range fun m : ℕ => (f c)^[m] x)
    refine isBounded_iff_forall_norm_le.2 ⟨1 + ‖c‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le hb
        ((differentiable_f c).iterate j).diffContOnCl (fun w hw => ?_)
        (subset_closure (mem_connectedComponentIn hx))
    exact
      norm_le_of_Gr'
        (by rw [Gr_iter, mem_Kf.1 (MLC.frontier_comp_subset hK.isClosed x hw), mul_zero])
  have h3 : (Two.Kf c)ᶜ = connectedComponentIn (Two.Kf c)ᶜ u :=
    Subset.antisymm (fun x hx => by rw [← h2 x hx]; exact mem_connectedComponentIn hx)
      (connectedComponentIn_subset _ _)
  rw [h3]; exact isPreconnected_connectedComponentIn

/-! ## 2. The immediate basins of a parabolic cycle -/

variable {c α ξ v : ℂ} {nm k : ℕ}

/--
one attraction vector: a component of the interior of the filled Julia set that `f^n` maps into
itself, with a critical point of `f^n`, on which the orbits
converge to `α` from the direction `v` -/
lemma one_basin {a : ℂ} (hk : 0 < k) (hn : 0 < nm * k) (Fl : Flow c α a (nm * k) k)
    (hd : HasDerivAt (f c)^[nm * k] 1 α) (hfix : (f c)^[nm * k] α = α)
    (hv : k * a * v ^ k = -1) :
    ∃ y ∈ intK c,
      deriv (f c)^[nm * k] y = 0 ∧
        MapsTo (f c)^[nm * k] (connectedComponentIn (intK c) y)
            (connectedComponentIn (intK c) y) ∧
          ∀ z ∈ connectedComponentIn (intK c) y, Dir c α (nm * k) k v z :=
  by
  obtain ⟨χ, R, hχd, hχg, hχA, -, κ, hκB, hκ⟩ := Fl.petal v hv
  set n := nm * k with hn'
  set A := {z | Dir c α n k v z} with hA
  have hAK : A ⊆ intK c :=
    interior_maximal (fun z hz => Gr_of_lim hn hfix (Dir.lim hz hk)) (Fl.opn v hv)
  have hR1 : R < (((R + 1 : ℝ) : ℂ)).re := by rw [ofReal_re]; linarith
  set B := connectedComponentIn A (χ ((R + 1 : ℝ) : ℂ)) with hB
  have hBA : B ⊆ A := connectedComponentIn_subset _ _
  have hχB : ∀ w : ℂ, R < w.re → χ w ∈ B := fun w hw =>
    by
    have h1 : IsPreconnected (χ '' {w | R < w.re}) :=
      (convex_halfSpace_re_gt R).isPreconnected.image _ hχd.continuousOn
    exact
      h1.subset_connectedComponentIn (mem_image_of_mem _ hR1)
        (MapsTo.image_subset (t := A) fun w hw => hχA w hw) (mem_image_of_mem _ hw)
  have hc : ∀ i, Continuous (f c)^[i] := fun i =>
    ((differentiable_f c).iterate i).continuous
  have hBpc : IsPreconnected B := isPreconnected_connectedComponentIn
  have hκK : κ ∈ intK c :=
    hAK
      (hBA hκB)
        -- `B` is invariant
  have hgκ : (f c)^[n] κ ∈ B :=
    by
    have h1 : IsPreconnected ((f c)^[n] '' B) := hBpc.image _ (hc n).continuousOn
    have h2 : (f c)^[n] '' B ⊆ intK c :=
      image_subset_iff.2 fun z hz => iter_intK (hAK (hBA hz)) n
    have h3 : χ (((R + 1 : ℝ) : ℂ) + 1) ∈ (f c)^[n] '' B := ⟨_, hχB _ hR1, hχg _ hR1⟩
    have hR2 : R < (((R + 1 : ℝ) : ℂ) + 1).re := by rw [add_re, ofReal_re, one_re]; linarith
    have h4 := dir_const Fl hk hd hfix h1 h2 h3 hv (hχA _ hR2)
    have h5 : connectedComponentIn A (χ (((R + 1 : ℝ) : ℂ) + 1)) = B :=
      (connectedComponentIn_eq (hχB _ hR2)).symm
    rw [← h5];
    exact h1.subset_connectedComponentIn h3 (fun z hz => h4 z hz) (mem_image_of_mem _ hκB)
  set D := connectedComponentIn (intK c) κ with hD
  have hDK : D ⊆ intK c := connectedComponentIn_subset _ _
  have hBD : B ⊆ D := hBpc.subset_connectedComponentIn hκB (hBA.trans hAK)
  have hDpc : IsPreconnected D := isPreconnected_connectedComponentIn
  refine
    ⟨κ, hκK, hκ, ?_,
      dir_const Fl hk hd hfix hDpc hDK (mem_connectedComponentIn hκK) hv (hBA hκB)⟩
  have h1 : IsPreconnected ((f c)^[n] '' D) := hDpc.image _ (hc n).continuousOn
  have h2 : (f c)^[n] '' D ⊆ intK c := image_subset_iff.2 fun z hz => iter_intK (hDK hz) n
  have h4 : connectedComponentIn (intK c) ((f c)^[n] κ) = D :=
    (connectedComponentIn_eq (hBD hgκ)).symm
  exact fun z hz =>
    h4.subset
      (h1.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hκK)) h2
        (mem_image_of_mem _ hz))

/-- **The count of petals and the immediate basins** at a parabolic cycle of period `n₋` whose
multiplier is a primitive `k`-th root of unity: there are `n = n₋ k`
of them ([Jas26b, Lemma 15.1 and Section 18.1]). -/
theorem basins_of (hF : Flower) (hα : IsCycle c nm α ξ) (hk : 0 < k) (hξ : IsPrimitiveRoot ξ k)
    {R : Two.Root} (hc : R.c = c) (hn : R.n = nm * k)
    (hh : nm ∣ R.h) : Two.Basins R := by
  obtain ⟨k', n, h, c'⟩ := R
  simp only at hc hn hh
  subst hc hn
  have hnm := hα.pos
  have hn0 : 0 < nm * k := Nat.mul_pos hnm hk
  have hfix0 : (f c')^[nm] α = α := hα.fix
  -- every point of the cycle
  have key : ∀ i : ℕ, ∃ y : ℕ → ℂ, ∃ v : ℂ, v ≠ 0 ∧ ∀ j, y j ∈ intK c' ∧ deriv (f c')^[nm * k]
      (y j) = 0 ∧
      MapsTo (f c')^[nm * k] (connectedComponentIn (intK c') (y j)) (connectedComponentIn (intK
          c') (y j)) ∧
      ∀ z ∈ connectedComponentIn (intK c') (y j), Dir c' ((f c')^[i] α) (nm * k) k (v * ξ ^ j)
          z := fun i => by
    have hfix : (f c')^[nm] ((f c')^[i] α) = (f c')^[i] α := hα.fix_of_mem (hα.mem i)
    have hdm : HasDerivAt (f c')^[nm] ξ ((f c')^[i] α) := hα.hasDerivAt (hξ.ne_zero hk.ne')
        (hα.mem i)
    have hper : minimalPeriod (f c') ((f c')^[i] α) = nm := by
      rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 (by
          rw [hα.per]; exact hnm)), hα.per]
    have hd : HasDerivAt (f c')^[nm * k] 1 ((f c')^[i] α) := by
      rw [Function.iterate_mul]; have := HasDerivAt.iterate _ hdm hfix k; rwa [hξ.pow_eq_one]
          at this
    have hfixn : (f c')^[nm * k] ((f c')^[i] α) = (f c')^[i] α :=
        by rw [Function.iterate_mul]; exact Function.iterate_fixed hfix k
    obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg hnm hk hper hξ hdm
    have Fl := hF c' _ (nm * k) k a hn0 hk ha hO
    obtain ⟨v, hv0, hv⟩ := SatRoot.exists_attr hk ha
    have h1 := fun j : ℕ => one_basin (v := v * ξ ^ j) hk hn0 Fl hd hfixn
      (by rw [mul_pow, ← pow_mul, mul_comm j k, pow_mul, hξ.pow_eq_one, one_pow, mul_one, hv])
    choose y h2 using h1
    exact ⟨y, v, hv0, h2⟩
  choose y v hv0 H using key
  set e := (finProdFinEquiv (m := nm) (n := k)).symm with he
  refine ⟨fun t => connectedComponentIn (interior (Two.Kf c')) (y (e t).1 (e t).2),
      fun t => (f c')^[(e t).1] α, fun t t' htt => ?_, fun t => ?_⟩
  · simp only [int_Kf] at htt
    apply e.injective
    obtain ⟨h1, -, -, h2⟩ := H (e t).1 (e t).2
    obtain ⟨h1', -, -, h2'⟩ := H (e t').1 (e t').2
    have h3 := h2 _ (mem_connectedComponentIn h1)
    have h4 := h2' _ (htt ▸ mem_connectedComponentIn h1)
    have h5 : (f c')^[(e t).1] α = (f c')^[(e t').1] α := tendsto_nhds_unique (h3.lim hk)
        (h4.lim hk)
    have h6 : (e t).1 = (e t').1 := Fin.ext (by
      refine Function.iterate_injOn_Iio_minimalPeriod (f := f c') (x := α) ?_ ?_ h5
      · rw [hα.per]; exact (e t).1.isLt
      · rw [hα.per]; exact (e t').1.isLt)
    rw [← h6] at h4
    have h7 := mul_left_cancel₀ (hv0 _) (tendsto_nhds_unique h3 h4)
    exact Prod.ext h6 (Fin.ext (hξ.pow_inj (e t).2.isLt (e t').2.isLt h7))
  · obtain ⟨h1, h2, h3, h4⟩ := H (e t).1 (e t).2
    simp only [int_Kf, Two.Root.F]
    refine ⟨⟨_, h1, rfl⟩, h3, ⟨_, mem_connectedComponentIn h1, h2⟩, ?_, ?_⟩
    · have h5 := vitali (c := c') (α := (f c')^[(e t).1] α) (n := nm * k) (isOpen_intK
        c').connectedComponentIn isPreconnected_connectedComponentIn (connectedComponentIn_subset
        _ _)
        (mem_connectedComponentIn h1) (S := connectedComponentIn (intK c') (y (e t).1 (e t).2))
        (Eventually.frequently (mem_nhdsWithin_of_mem_nhds ((isOpen_intK
            c').connectedComponentIn.mem_nhds (mem_connectedComponentIn h1))))
        fun x hx => (h4 x hx).lim hk
      have e1 : (fun m : ℕ => ((f c')^[nm * k])^[m]) = fun m => (f c')^[nm * k * m] :=
          funext fun m => (Function.iterate_mul _ _ _).symm
      rw [e1]; exact h5
    · obtain ⟨s, rfl⟩ := hh
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
          Function.iterate_mul, Function.iterate_fixed hfix0]

/-! ## 3. The parabolic cycle at the root of a satellite component -/

/--
at the root `r_H = ψ_H(1)` the vertices are a cycle of period `n₋` with the multiplier `ξ`, a
primitive `k`-th root of unity
-/
theorem root_cycle (hS : Near.Schottky) (hB : Vertex.BasinFact) (hP : AMap.ParabolicFact)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (S : SatAll.SatComp κ εF) : ∃ α, IsCycle (S.ψ 1) S.nm α S.ξ :=
  by
  obtain ⟨cV, C, h1, -, -, H⟩ := AMap.lemma_5_3 hS hB hP hκ hεF hFκ
  obtain ⟨G, Z, ⟨hG, -, -, -, h2, -, hZ, -⟩, -⟩ := H _ _ _ _ _ _ S.core
  have h3 : (1 : ℂ) ∈ ball (0 : ℂ) (1 + cV) := by rw [mem_ball_zero_iff, norm_one]; linarith
  refine ⟨G 1, S.core.nm_pos, hG.per 1 h3, ?_⟩
  have := h2 1 h3
  rwa [hZ, zero_div, exp_zero, mul_one] at this

/-- the last step of a chain -/
lemma chain_last {κ C₁ : ℝ} {p : ℕ} {ψ : ℂ → ℂ} {n : ℕ} (h : Chain κ C₁ p ψ n) (hn : n ≠ 1) :
    ∃ ψp nm k, n = k * nm ∧ Chain κ C₁ p ψp nm ∧ Delay.Sat κ C₁ ψp ψ nm k ∧ k ≤ p := by
  cases h with
  | cardioid => exact absurd rfl hn
  | sat h S hk => exact ⟨_, _, _, rfl, h, S, hk⟩

/-- the parabolic model of [Jas26b, Lemma 10.2(b)] in the form of Section 18 -/
lemma model_18 {c : ℂ} {Φ₀ : ℂ → ℂ} {R : Two.Root} (hc : R.c = c) (M : RootModel c R.n Φ₀) :
    ∃ Φ, Two.Conf Φ (R.D 0) ∧ Φ I = 0 ∧ ∀ ζ ∈ Two.Hp, R.F (Φ ζ) = Φ (ζ - 1 / ζ) :=
  by
  subst hc
  refine
    ⟨Φ₀,
      ⟨M.hp.diff, M.hp.inj.mono fun z (hz : 0 < z.im) => show 0 ≤ z.im from le_of_lt hz,
        ?_⟩,
      M.base, fun ζ hζ => M.conj ζ hζ⟩
  rw [Two.Root.D, int_Kf]; exact M.hp.img

/-! ## 4. The objects of Section 18 for the actual components -/

section
variable {C Λ : ℝ}

/-- a component of `Visits.Sat` at its root `c = ψ(1)`; `h` is reduced modulo `n` -/
noncomputable def rt (Z : Visits.Sat C Λ) : Two.Root := ⟨Z.k, Z.n, Visits.nx Z 0, Z.ψ 1⟩

/-- the component seen from the phase `m`; for `m < n` it is `Visits.comp ⟨Z, m⟩` -/
noncomputable def cm (Z : Visits.Sat C Λ) (m : ℕ) : Passage.Comp where
  k := Z.k
  F := fun v => (f (Z.ψ (exp v)))^[Z.n]
  z0 := fun v => (f (Z.ψ (exp v)))^[m] 0
  zh := fun v => (f (Z.ψ (exp v)))^[Visits.nx Z m] 0
  w0 := fun s => Z.w (m : ℕ) (Visits.br s)
  wh := fun s => Z.w ((m : ℕ) + Z.h) (Visits.br s)
  w2h := fun s => Z.w ((m : ℕ) + Z.h + Z.h) (Visits.br s)

/-- `h` is a multiple of `n₋` -/
lemma nm_dvd (Z : Visits.Sat C Λ) {nm : ℕ} (hn : Z.n = Z.k * nm) : nm ∣ Visits.nx Z 0 := by
  have h1 : (Z.n : ℤ) ∣ (Z.k * Z.h : ℕ) := by exact_mod_cast Z.kh
  have h2 : Z.k * nm ∣ Z.k * Z.h := by rw [← hn]; exact Int.natCast_dvd_natCast.1 h1
  have h3 : nm ∣ Z.h := Nat.dvd_of_mul_dvd_mul_left (by have := Z.two_le; omega) h2
  rw [Visits.nx, zero_add, Nat.dvd_mod_iff (hn ▸ dvd_mul_left _ _)]; exact h3

/--
**The hypotheses of Section 18 for the satellite components at their roots**, from the two facts
on each root
-/
theorem rootHyp_of (hC : 0 < C) (hS : Near.Schottky) {ι : Type*} (Z : ι → Visits.Sat C Λ)
    (hb : ∀ i, Two.Basins (rt (Z i))) (hm : ∀ i, ∃ Φ₀, RootModel ((Z i).ψ 1) (Z i).n Φ₀) :
    Two.RootHyp (fun i => rt (Z i)) (fun i m => cm (Z i) m) (Visits.rad Λ)
    where
  h_pos := fun i => Nat.pos_of_ne_zero (Visits.nx_ne (Z i))
  h_lt := fun i => Visits.nx_lt (Z i) 0
  passage :=
    Sib19.pull (Visits.passageHyp hC hS) fun p : { p : ι × ℕ // p.2 < (Z p.1).n } =>
      ⟨Z p.val.1, ⟨p.val.2, p.property⟩⟩
  k_eq := fun _ _ => rfl
  F_root := fun i m => by simp only [cm, rt, Two.Root.F, exp_zero]
  z0_root := fun i m => by simp only [cm, rt, Two.Root.z, exp_zero]
  zh_root := fun i m => by
    simp only [cm, rt, Two.Root.z, exp_zero, Visits.nx, zero_add, Nat.add_mod_mod]
  w_link := fun i s => by
    have h1 := (Visits.nx_lt (Z i) 0).le
    obtain ⟨t, ht⟩ := Visits.nx_dvd (Z i) 0
    simp only [cm, rt]
    have e : ((((Z i).n - Visits.nx (Z i) 0 : ℕ) : ℕ) : ℤ) = (Z i).n - Visits.nx (Z i) 0 :=
      by push_cast [h1]; ring
    rw [e]
    refine
      ⟨congrFun (Near.Cyc.w_congr (Z := (Z i).toCyc) ⟨1 + t, ?_⟩) _,
        congrFun (Near.Cyc.w_congr (Z := (Z i).toCyc) ⟨1 + t, ?_⟩) _⟩
    · push_cast at ht ⊢; linear_combination ht
    · push_cast at ht ⊢; linear_combination ht
  basins := hb
  lemma_10_2b := fun i => by obtain ⟨Φ₀, h⟩ := hm i; exact model_18 rfl h

end

/-- **`Two.RootHyp` for the actual satellite components.** -/
theorem rootHyp (hS : Near.Schottky) (hB : Vertex.BasinFact) (hP : AMap.ParabolicFact)
    (hF : Flower) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    {C₁ : ℝ} (hRF : RootFacts κ C₁) {Y : ℂ → ℂ → ℂ} (hY : Ext Y) {Cδ Λ : ℝ} (hC : 0 < Cδ)
    {ι : Type*} (Z : ι → Visits.Sat Cδ Λ) (S : ι → SatAll.SatComp κ εF)
    (hZ : ∀ i, (Z i).ψ = (S i).ψ ∧ (Z i).n = (S i).k * (S i).nm ∧ (Z i).k = (S i).k)
    (hch : ∀ i, ∃ p, Chain κ C₁ p (S i).ψ ((S i).k * (S i).nm)) :
    Two.RootHyp (fun i => rt (Z i)) (fun i m => cm (Z i) m) (Visits.rad Λ) :=
  by
  refine rootHyp_of hC hS Z (fun i => ?_) fun i => ?_
  · obtain ⟨h1, h2, h3⟩ := hZ i
    obtain ⟨α, hα⟩ := root_cycle hS hB hP hκ hεF hFκ (S i)
    exact
      basins_of hF hα (by have := (S i).core.two_le; omega) (S i).core.prim (congrFun h1 1)
        (h2.trans (mul_comm _ _)) (nm_dvd _ (by rw [h2, h3]))
  · obtain ⟨h1, h2, h3⟩ := hZ i
    obtain ⟨p, hp⟩ := hch i
    have h4 := (S i).core.two_le
    have h5 := (S i).core.nm_pos
    obtain ⟨ψp, nm, k, e, c1, c2, c3⟩ := chain_last hp (by nlinarith)
    obtain ⟨-, Φ₀, h6⟩ := hRF Y hY p ψp _ nm k c1 c2 c3
    exact ⟨Φ₀, by rw [h1, h2, e]; exact h6⟩

/--
**`Chains.Root` and `Chains.Julia` for the actual satellite components with a large last
denominator** `k`. All constants are chosen before the component.
-/
theorem root_julia (hRM : Two.RiemannMapping) {ι : Type*} {R : ι → Two.Root}
    {S : ι → ℕ → Passage.Comp} {r : ℝ} (H : Two.RootHyp R S r) :
    ∃ (aΩ CΩ Y : ℝ) (k₀ : ℕ),
      ∀ i,
        k₀ ≤ (R i).k →
          Chains.Root (f (R i).c) (R i).n (S i 0).psi (S i 0).phi ((R i).D 0)
              (fun a r => Two.Om ((R i).D 0) (S i 0) a.toNat r) Two.cOm aΩ CΩ Y ∧
            Chains.Julia (f (R i).c) (R i).n (S i 0).psi ((R i).D 0) :=
  by
  obtain ⟨aΩ, CΩ, Y, k₁, h1⟩ := Two.chains_root H hRM
  obtain ⟨k₂, h2⟩ := Two.chains_julia H
  exact
    ⟨aΩ, CΩ, Y, max k₁ k₂, fun i hi =>
      ⟨h1 i ((le_max_left _ _).trans hi),
        h2 i ((le_max_right _ _).trans hi) (Kf_compact _) (Kf_full _)⟩⟩

/--
**The objects of Section 18 at the root of every satellite component of a chain.** The constants
depend on `κ`, `εF`, `C₁`, `Cδ`, `Λ` only; the component `S`, its
data `Z` of Sections 15 and 16 (they exist by `RecordWire.exists_full`), the bound `p` for the
denominators, `k` and `n` come after them.
-/
theorem root_actual (hS : Near.Schottky) (hB : Vertex.BasinFact) (hP : AMap.ParabolicFact)
    (hF : Flower) (hRM : Two.RiemannMapping) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) {C₁ : ℝ} (hRF : RootFacts κ C₁) {Y : ℂ → ℂ → ℂ}
    (hY : Ext Y) {Cδ : ℝ} (hC : 0 < Cδ) (Λ : ℝ) :
    ∃ (aΩ CΩ Y₀ : ℝ) (k₀ : ℕ),
      ∀ (Z : Visits.Sat Cδ Λ) (S : SatAll.SatComp κ εF) (p : ℕ),
        Z.ψ = S.ψ →
          Z.n = S.k * S.nm →
            Z.k = S.k →
              Chain κ C₁ p S.ψ (S.k * S.nm) →
                k₀ ≤ S.k →
                  Chains.Root (f (S.ψ 1)) (S.k * S.nm) (cm Z 0).psi (cm Z 0).phi
                      ((rt Z).D 0) (fun a r => Two.Om ((rt Z).D 0) (cm Z 0) a.toNat r)
                      Two.cOm aΩ CΩ Y₀ ∧
                    Chains.Julia (f (S.ψ 1)) (S.k * S.nm) (cm Z 0).psi ((rt Z).D 0) :=
  by
  let ι :=
    { q : Visits.Sat Cδ Λ × SatAll.SatComp κ εF //
      (q.1.ψ = q.2.ψ ∧ q.1.n = q.2.k * q.2.nm ∧ q.1.k = q.2.k) ∧
        ∃ p, Chain κ C₁ p q.2.ψ (q.2.k * q.2.nm) }
  obtain ⟨aΩ, CΩ, Y₀, k₀, h⟩ :=
    root_julia hRM
      (rootHyp hS hB hP hF hκ hεF hFκ hRF hY hC (fun q : ι => q.val.1) (fun q => q.val.2)
        (fun q => q.property.1) fun q => q.property.2)
  refine ⟨aΩ, CΩ, Y₀, k₀, fun Z S p h1 h2 h3 h4 hk => ?_⟩
  have := h ⟨(Z, S), ⟨h1, h2, h3⟩, p, h4⟩ (by simpa only [rt, h3] using hk)
  simp only [rt] at this ⊢
  rwa [← h2, ← h1]

end MLC.RootActual
