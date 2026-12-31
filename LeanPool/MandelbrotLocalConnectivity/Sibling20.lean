/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootCont
public import LeanPool.MandelbrotLocalConnectivity.Sibling19
public import LeanPool.MandelbrotLocalConnectivity.TwoCoords

/-!
# Section 20 of [Jas26b]: the critical points of `F^l`, and Lemmas 20.5, 20.6 for actual components

* `follow`, `sheets`: the solutions of `f_{c(w)}^m(y) = t(w)` form a finite set that moves
  continuously when all of them are
  simple, and a continuous choice is holomorphic (the monodromy argument of the proof of Lemma
  20.1(a),(b)).
* `motion_root`: Lemma 20.1(b),(c) for one root of `f^{(l-j)n} = 0`: it moves holomorphically over
  a disk on which
  `z_0, ..., z_{2ln}` are distinct, and its position in the chart at `l` moves by `O(l |v - v₀|)`.
  Schottky's theorem
  (ACCEPTED, `Near.Schottky`) replaces the Schwarz-Pick lemma in `ℂ ∖ {0, 1}`; Słodkowski's
  extension is not needed here.
* `center_crit`, `hcrit_of`: the hypothesis `hcrit` of `SibP.lemma_20_5` (the paragraph "Critical
  points" of the proof of
  Lemma 20.5). Difference from the paper: the critical points are taken at the center `c_q` of the
  sibling, where
  `F^{l-j}(u_{q-l+j}) = u_q = 0` (Proposition 16.9(a) and Lemma 16.6), instead of at the root of
  `H` from the zero `τ_*` of
  `Ψ` (Lemmas 18.4, 18.5). Lemma 18.5 itself is proved from the same centers (`TwoCoords.Centers`).
* `lemma_20_5_act`, `lemma_20_6_act`: Lemmas 20.5 (in the form of `Chains.Ray.lem205`) and 20.6
  for the records
  `Sib19.Sb.toRec` of actual components, without the hypotheses `h194` and `hcrit` of
  `MLC/SiblingPassage.lean`.

Hypotheses: `Near.Schottky`, `Moving.Slodkowski`, `Cusp.Uniformization` (ACCEPTED, textbook);
`Near.Cyc.Entry`
(Proposition 17.7, proved for the actual components in `MLC/RecordWire.lean`); `InjDisks` as in
`Near.Cyc.prop_17_7`;
`hcen` (the center of the sibling: `2πi/v_q = q + τ_q` with `|τ_q| ≤ B` for a constant `B` chosen
before the component, and
`f^{qn}(0) = 0` there). `hcen` is Lemma 2.4 (`Chart.lemma_2_4`, proved, for a satellite `Attached`
at `e(1/q)`) at the
center `η = 0` of the sibling; its construction from `RecordWire.Param.all` is not done here.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20

/-! ## Following a simple solution of `f_c^m(y) = t` -/

lemma near_root {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree ≠ 0) (z : ℂ) :
    ∃ a, p.IsRoot a ∧ ‖z - a‖ ^ p.natDegree ≤ ‖p.eval z‖ :=
  by
  have hs : p.Splits := IsAlgClosed.splits p
  have hc : p.roots.card = p.natDegree := hs.natDegree_eq_card_roots.symm
  have he : p.eval z = (p.roots.map fun a => z - a).prod :=
    by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hp]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
  have hn : (‖p.eval z‖) = (p.roots.map fun a => ‖z - a‖).prod :=
    by
    rw [he]
    simp
  by_contra! hcon
  have hne : p.roots ≠ 0 := fun h =>
    hd
      (by rw [← hc, h]; rfl)
        -- the root with the least distance
  obtain ⟨a, ha, hmin⟩ :=
    p.roots.toFinset.exists_min_image (fun a => ‖z - a‖)
      (by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        exact ⟨a, Multiset.mem_toFinset.2 ha⟩)
  have h1 := hcon a (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha))
  have h2 : ‖z - a‖ ^ p.natDegree ≤ (p.roots.map fun a => ‖z - a‖).prod :=
    by
    rw [← hc, ← Multiset.card_map (fun a => ‖z - a‖) p.roots]
    have : ∀ s : Multiset ℝ, (∀ x ∈ s, ‖z - a‖ ≤ x) → ‖z - a‖ ^ s.card ≤ s.prod :=
      by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons b s ih =>
        intro h
        rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
        exact
          mul_le_mul (h b (Multiset.mem_cons_self _ _))
            (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (by positivity)
            ((norm_nonneg _).trans (h b (Multiset.mem_cons_self _ _)))
    refine this _ fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    exact hmin b (Multiset.mem_toFinset.2 hb)
  rw [hn] at h1; linarith

/-- the solutions `y` of `f_{c(w)}^m(y) = t(w)` -/
def Sol {Pm : Type*} (c t : Pm → ℂ) (m : ℕ) (w : Pm) : Set ℂ :=
  {y | (f (c w))^[m] y = t w}

lemma itP_monic (c : ℂ) {m : ℕ} : (Two.itP c m).Monic := by
  induction m with
  | zero => simp [Two.itP]
  | succ m ih =>
    rw [Two.itP_succ]
    refine (ih.pow 2).add_of_left (Polynomial.degree_C_le.trans_lt ?_)
    rw [Polynomial.degree_eq_natDegree (ih.pow 2).ne_zero, Polynomial.natDegree_pow,
      Two.itP_natDegree]
    exact_mod_cast (by positivity : 0 < 2 * 2 ^ m)

/-- the polynomial `f_c^m - t` -/
noncomputable def Q (c t : ℂ) (m : ℕ) : Polynomial ℂ := Two.itP c m - Polynomial.C t

lemma Q_eval (c t : ℂ) (m : ℕ) (y : ℂ) : (Q c t m).eval y = (f c)^[m] y - t := by
  simp [Q, Two.itP_eval]

lemma Q_deg (c t : ℂ) (m : ℕ) : (Q c t m).natDegree = 2 ^ m := by
  rw [Q, Polynomial.natDegree_sub_C, Two.itP_natDegree]

lemma Q_monic (c t : ℂ) (m : ℕ) : (Q c t m).Monic := by
  refine (itP_monic c).sub_of_left (Polynomial.degree_C_le.trans_lt ?_)
  rw [Polynomial.degree_eq_natDegree (itP_monic c).ne_zero, Two.itP_natDegree]
  exact_mod_cast (by positivity : 0 < 2 ^ m)

lemma Q_root {c t : ℂ} {m : ℕ} {y : ℂ} : y ∈ (Q c t m).roots ↔ (f c)^[m] y = t := by
  rw [Polynomial.mem_roots (Q_monic c t m).ne_zero, Polynomial.IsRoot, Q_eval, sub_eq_zero]

lemma Q_card {c t : ℂ} {m : ℕ} (h : ∀ y, (f c)^[m] y = t → deriv (f c)^[m] y ≠ 0) :
    (Q c t m).roots.toFinset.card = 2 ^ m :=
  by
  have h0 := (Q_monic c t m).ne_zero
  have hnd : (Q c t m).roots.Nodup :=
    by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra! hlt
    rw [Polynomial.count_roots] at hlt
    obtain ⟨h2, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot h0).1 hlt
    refine h a (Q_root.1 ((Polynomial.mem_roots h0).2 h2)) ?_
    have h3 : (fun y => (Q c t m).eval y) = fun y => (f c)^[m] y - t :=
      funext fun y => Q_eval c t m y
    have h4 := (Q c t m).hasDerivAt a
    rw [h3] at h4
    have h5 := (h4.add_const t).deriv
    simp only [sub_add_cancel] at h5
    rw [show deriv (f c)^[m] a = deriv (fun y => (f c)^[m] y) a from rfl, h5]; exact h1
  rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Q_deg]

lemma cont_it {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c : Pm → ℂ}
    (hc : ContinuousOn c D) (m : ℕ) (y : ℂ) : ContinuousOn (fun w => (f (c w))^[m] y) D :=
  (FinOrb.contDiff_iter m).continuous.comp_continuousOn (f := fun w => (c w, y))
    (hc.prodMk continuousOn_const)

lemma near_sol {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c t : Pm → ℂ}
    (hD : IsOpen D) (hc : ContinuousOn c D) (ht : ContinuousOn t D) (m : ℕ) {x : Pm}
    (hx : x ∈ D) {a : ℂ} (ha : a ∈ Sol c t m x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 x, ∃ y ∈ Sol c t m w, ‖y - a‖ < ε :=
  by
  have h1 : ContinuousAt (fun w => (f (c w))^[m] a - t w) x :=
    ((cont_it hc m a).sub ht).continuousAt (hD.mem_nhds hx)
  have h2 : (f (c x))^[m] a - t x = 0 := sub_eq_zero.2 ha
  have h3 : ∀ᶠ w in 𝓝 x, ‖(f (c w))^[m] a - t w‖ < ε ^ 2 ^ m :=
    by
    refine h1.norm.eventually_lt continuousAt_const ?_
    rw [h2, norm_zero]; positivity
  filter_upwards [h3] with w hw
  obtain ⟨y, hy, hy2⟩ := near_root (Q_monic (c w) (t w) m) (by rw [Q_deg]; positivity) a
  rw [Q_deg, Q_eval] at hy2
  refine ⟨y, by rw [Polynomial.IsRoot, Q_eval, sub_eq_zero] at hy; exact hy, ?_⟩
  rw [norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ _ hε.le (hy2.trans_lt hw)

/--
The solutions form a finite set that depends continuously on the parameter, if all of them are
simple.
-/
theorem sheets {Pm : Type*} [TopologicalSpace Pm] {D : Set Pm} {c t : Pm → ℂ}
    (hD : IsOpen D) (hc : ContinuousOn c D) (ht : ContinuousOn t D) (m : ℕ)
    (hs : ∀ w ∈ D, ∀ y, (f (c w))^[m] y = t w → deriv (f (c w))^[m] y ≠ 0) :
    RootCont.Sheets D (2 ^ m) (Sol c t m) := by
  classical
  intro x hx
  have hcard := Q_card (hs x hx)
  set e := (Q (c x) (t x) m).roots.toFinset.equivFinOfCardEq hcard
  set a : Fin (2 ^ m) → ℂ := fun i => (e.symm i : ℂ) with ha
  have hainj : Injective a := Subtype.val_injective.comp e.symm.injective
  have hamem : ∀ i, a i ∈ Sol c t m x := fun i =>
    Q_root.1 (Multiset.mem_toFinset.1 (e.symm i).property)
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ i j, i ≠ j → 2 * ε ≤ ‖a i - a j‖ :=
    by
    have h1 :
      ∀ p : Fin (2 ^ m) × Fin (2 ^ m), ∃ ε > 0, p.1 ≠ p.2 → 2 * ε ≤ ‖a p.1 - a p.2‖ :=
      fun p => by
      by_cases h : p.1 = p.2
      · exact ⟨1, one_pos, fun h' => absurd h h'⟩
      · exact
          ⟨‖a p.1 - a p.2‖ / 2, half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hainj.ne h))),
            fun _ => by linarith⟩
    choose ε h2 h3 using h1
    have hne : (Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ m))).Nonempty :=
      ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩), Finset.mem_univ _⟩
    refine
      ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff _).2 fun p _ => h2 p, fun i j hij => ?_⟩
    have := Finset.inf'_le ε (Finset.mem_univ (i, j))
    linarith [h3 (i, j) hij]
  have h1 : ∀ᶠ w in 𝓝 x, ∀ i, ∃ y ∈ Sol c t m w, ‖y - a i‖ < ε :=
    eventually_all.2 fun i => near_sol hD hc ht m hx (hamem i) hε
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (h1.and (hD.mem_nhds hx))
  set u : Fin (2 ^ m) → Pm → ℂ := fun i w =>
    if h : ∃ y ∈ Sol c t m w, ‖y - a i‖ < ε then h.choose else 0 with hu
  have hu1 : ∀ w ∈ U, ∀ i, u i w ∈ Sol c t m w ∧ ‖u i w - a i‖ < ε := fun w hw i =>
    by
    have h := (hU hw).1 i
    simp only [hu, h, dite_true]; exact h.choose_spec
  have hsame : ∀ i j (y : ℂ), ‖y - a i‖ < ε → ‖y - a j‖ < ε → i = j := fun i j y h2 h3 =>
    by
    by_contra hij
    have h4 := hsep i j hij
    have h5 := norm_sub_le (y - a j) (y - a i)
    rw [show y - a j - (y - a i) = a i - a j by ring] at h5; linarith
  have hinj : ∀ w ∈ U, ∀ i j, u i w = u j w → i = j := fun w hw i j hij =>
    hsame i j (u i w) (hu1 w hw i).2 (by rw [hij]; exact (hu1 w hw j).2)
  have hrange : ∀ w ∈ U, Sol c t m w = range fun i => u i w := fun w hw =>
    by
    have h2 : Finset.univ.image (fun i => u i w) ⊆ (Q (c w) (t w) m).roots.toFinset :=
      by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Multiset.mem_toFinset.2 (Q_root.2 (hu1 w hw i).1)
    have h3 : (Finset.univ.image fun i => u i w).card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ fun i j h => hinj w hw i j h, Finset.card_univ,
        Fintype.card_fin]
    have h4 := Finset.eq_of_subset_of_card_le h2 (by rw [h3, Q_card (hs w (hU hw).2)])
    ext y
    constructor
    · intro hy
      have : y ∈ (Q (c w) (t w) m).roots.toFinset := Multiset.mem_toFinset.2 (Q_root.2 hy)
      rw [← h4] at this
      obtain ⟨i, -, h⟩ := Finset.mem_image.1 this
      exact ⟨i, h⟩
    · rintro ⟨i, rfl⟩; exact (hu1 w hw i).1
  refine
    ⟨U, u, hUo, hxU, fun w hw => (hU hw).2, fun i w hw =>
      ContinuousAt.continuousWithinAt ?_, hrange, hinj⟩
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have h2 := hu1 w hw i
  filter_upwards [near_sol hD hc ht m (hU hw).2 h2.1 (ε := min δ (ε - ‖u i w - a i‖))
      (lt_min hδ (by linarith)),
    hUo.mem_nhds hw] with w' h3 hw'
  obtain ⟨y, hy, hy2⟩ := h3
  rw [hrange w' hw'] at hy
  obtain ⟨j, rfl⟩ := hy
  dsimp only at hy2
  have h4 : ‖u j w' - a i‖ < ε :=
    by
    have h5 := norm_add_le (u j w' - u i w) (u i w - a i)
    rw [sub_add_sub_cancel] at h5
    linarith [hy2.trans_le (min_le_right _ _)]
  have h5 := hsame i j _ h4 (hu1 w' hw' j).2
  rw [dist_eq_norm, h5]
  rw [h5] at hy2
  exact hy2.trans_le (min_le_left _ _)

/-- a continuous solution is holomorphic, if it is simple -/
lemma sol_diff {D : Set ℂ} {c t y : ℂ → ℂ} (hD : IsOpen D) (hc : DifferentiableOn ℂ c D)
    (ht : DifferentiableOn ℂ t D) {m : ℕ} (hy : ContinuousOn y D)
    (hsol : ∀ w ∈ D, y w ∈ Sol c t m w) (hs : ∀ w ∈ D, deriv (f (c w))^[m] (y w) ≠ 0) :
    DifferentiableOn ℂ y D := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  have hDx := hD.mem_nhds hx
  set G : ℂ × ℂ → ℂ := fun p => (f (c p.1))^[m] p.2 - t p.1 with hG
  have hca : AnalyticAt ℂ c x := hc.analyticAt hDx
  have hta : AnalyticAt ℂ t x := ht.analyticAt hDx
  have hGa : AnalyticAt ℂ G (x, y x) :=
    by
    have a1 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1) (x, y x) :=
      AnalyticAt.comp (g := c) (f := fun p : ℂ × ℂ => p.1) hca analyticAt_fst
    have a2 : AnalyticAt ℂ (fun p : ℂ × ℂ => t p.1) (x, y x) :=
      AnalyticAt.comp (g := t) (f := fun p : ℂ × ℂ => p.1) hta analyticAt_fst
    exact
      (AnalyticAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[m] u.2) (f := fun p : ℂ × ℂ =>
            (c p.1, p.2)) (FinOrb.contDiff_iter m).contDiffAt.analyticAt
            (a1.prod analyticAt_snd)).sub
        a2
  have hst := hGa.hasStrictFDerivAt
  set L := fderiv ℂ G (x, y x)
  have hb : L (0, 1) = deriv (f (c x))^[m] (y x) :=
    by
    have h1 := hst.hasFDerivAt.comp (y x) (hasFDerivAt_prodMk_right x (y x))
    have h2 := h1.hasDerivAt
    have h3 : HasDerivAt (fun z => (f (c x))^[m] z - t x) (L (0, 1)) (y x) :=
      h2.congr_deriv (by simp)
    have h4 := (h3.add_const (t x)).deriv
    simp only [sub_add_cancel] at h4
    rw [← h4]
  set b := L (0, 1)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (hb ▸ hs x hx)
  have hyx := hy.continuousAt hDx
  have hlo := hst.isLittleO.bound (half_pos hb0)
  have key :
    ∀ (p : ℂ) (z z' : ℂ),
      ‖G (p, z) - G (p, z') - L ((p, z) - (p, z'))‖ ≤
          ‖b‖ / 2 * ‖((p, z) : ℂ × ℂ) - (p, z')‖ →
        ‖b‖ / 2 * ‖z - z'‖ ≤ ‖G (p, z) - G (p, z')‖ :=
    by
    intro p z z' h
    have e1 : ((p, z) : ℂ × ℂ) - (p, z') = (z - z') • ((0, 1) : ℂ × ℂ) := by simp
    have e2 : L ((p, z) - (p, z')) = (z - z') * b := by rw [e1, map_smul, smul_eq_mul]
    have e3 : ‖((p, z) : ℂ × ℂ) - (p, z')‖ = ‖z - z'‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]; simp
    rw [e2, e3] at h
    have h5 := norm_sub_norm_le ((z - z') * b) (G (p, z) - G (p, z'))
    rw [norm_sub_rev] at h
    rw [norm_mul] at h5
    nlinarith
  refine
    Passage.implicit (m := ‖b‖ / 2) (G := G) (half_pos hb0) hGa.differentiableAt ?_ ?_ ?_
  · filter_upwards [hDx] with w hw
    have h1 : (f (c w))^[m] (y w) = t w := hsol w hw
    have h2 : (f (c x))^[m] (y x) = t x := hsol x hx
    simp only [hG, h1, h2, sub_self]
  · have h1 :
      Tendsto (fun w => (((w, y w), (w, y x)) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 x)
        (𝓝 ((x, y x), (x, y x))) :=
      (tendsto_id.prodMk_nhds hyx).prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [h1.eventually hlo] with w hw using key _ _ _ hw
  · have h1 :
      Tendsto (fun z => (((x, z), (x, y x)) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 (y x))
        (𝓝 ((x, y x), (x, y x))) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually hlo] with z hz using key _ _ _ hz

/--
**The continuation of a simple solution** (monodromy theorem, proof of Lemma 20.1(a),(b)).
-/
theorem follow {D : Set ℂ} {c t : ℂ → ℂ} (hD : IsOpen D) (hDc : Convex ℝ D)
    (hc : DifferentiableOn ℂ c D) (ht : DifferentiableOn ℂ t D) {m : ℕ}
    (hs : ∀ w ∈ D, ∀ y, (f (c w))^[m] y = t w → deriv (f (c w))^[m] y ≠ 0) {v₁ y₁ : ℂ}
    (hv : v₁ ∈ D) (hy : (f (c v₁))^[m] y₁ = t v₁) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y D ∧ y v₁ = y₁ ∧ ∀ w ∈ D, (f (c w))^[m] (y w) = t w :=
  by
  obtain ⟨y, h1, h2, h3⟩ :=
    RootCont.exists_section hD hDc (sheets hD hc.continuousOn ht.continuousOn m hs) hv hy
  exact ⟨y, sol_diff hD hc ht h1 h3 fun w hw => hs w hw _ (h3 w hw), h2, h3⟩

end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20
open MLC.SibP (Rec Fam Lg Tq pos posU posU_one by_ultra seq_posJ StepInt ulim)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (ll JJ)

lemma posU_small {σ : ℝ} (h0 : 999 / 1000 ≤ σ) (h1 : σ ≤ 1) : ‖posU σ 0‖ ≤ 1 / 1000 :=
  by
  have hσ : 0 < σ := by linarith
  have e : posU σ 0 = -(1 / (2 * π * I) * (Real.log σ : ℂ)) := by
    simp only [posU, mul_zero, add_sub_cancel_right]
  rw [e, norm_neg, norm_mul, norm_div, norm_one, Passage.norm_tpi, Complex.norm_real,
    Real.norm_eq_abs]
  have h2 : Real.log σ ≤ 0 := Real.log_nonpos hσ.le h1
  have h3 : 1 - σ⁻¹ ≤ Real.log σ := Real.one_sub_inv_le_log_of_pos hσ
  have h4 : σ⁻¹ ≤ 1000 / 999 := by rw [inv_le_comm₀ hσ (by norm_num)]; linarith
  rw [abs_of_nonpos h2]
  have hπ := Real.pi_gt_three
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma lv_small (hL : Lg S L) {x : ι → ℂ} (hx : ∀ᶠ i in L, ((S i).q : ℝ) * ‖x i‖ ≤ 8 * π) :
    Tendsto (fun i => (ll (S i).q : ℂ) * x i) L (𝓝 0) :=
  by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun i => 8 * π * ((S i).q : ℝ) ^ (-(9 / 10 : ℝ))) L (𝓝 0) :=
    by
    have :=
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp hL.qr).const_mul
        (8 * π)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h1
  filter_upwards [hx, hL.qr.eventually_gt_atTop 0] with i a1 a2
  have e : ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q = ((S i).q : ℝ) ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_sub_one a2.ne']; norm_num
  rw [norm_mul, Complex.norm_natCast]
  have h2 := SibP.ll_le (S i).q
  calc
    (ll (S i).q : ℝ) * ‖x i‖ ≤ ((S i).q : ℝ) ^ (1 / 10 : ℝ) * ‖x i‖ := by gcongr
    _ = ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q * ((S i).q * ‖x i‖) := by field_simp
    _ ≤ ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q * (8 * π) := by gcongr
    _ = _ := by rw [e]; ring

/-- The origins `u_y`, `(1 - 1/1000) l ≤ y ≤ l`, in the chart at the turn `l`, by (16.3). -/
lemma chart_l (H : Fam S r) (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ (v : ℂ) (y : ℕ),
        ((S i).q : ℝ) * ‖v‖ ≤ 8 * π →
          (999 / 1000 : ℝ) * ll (S i).q ≤ y →
            y ≤ ll (S i).q →
              ‖pos (S i).comp (ll (S i).q) v ((S i).comp.u y v)‖ ≤ 1 / 500 ∧
                ‖(S i).comp.e y v / (S i).comp.e (ll (S i).q) v - 1‖ ≤ 1 / 1000 :=
  by
  have key :
    ∀ᶠ i in L,
      ∀ x : ℂ × ℕ,
        (((S i).q : ℝ) * ‖x.1‖ ≤ 8 * π ∧
            (999 / 1000 : ℝ) * ll (S i).q ≤ x.2 ∧ x.2 ≤ ll (S i).q) →
          ‖pos (S i).comp (ll (S i).q) x.1 ((S i).comp.u x.2 x.1)‖ ≤ 1 / 500 ∧
            ‖(S i).comp.e x.2 x.1 / (S i).comp.e (ll (S i).q) x.1 - 1‖ ≤ 1 / 1000 :=
    by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    obtain ⟨σ, hσ, hlim⟩ :=
      (isCompact_Icc (a := (999 / 1000 : ℝ)) (b := 1)).ultrafilter_le_nhds
        (U.map fun i => ((x i).2 : ℝ) / ll (S i).q)
        (by
          rw [le_principal_iff]
          change ∀ᶠ i in (U : Filter ι), ((x i).2 : ℝ) / ll (S i).q ∈ Icc (999 / 1000 : ℝ) 1
          filter_upwards [hx, hL'.l_top.eventually_gt_atTop 0] with i h1 h2
          have h3 : (0 : ℝ) < ll (S i).q := by exact_mod_cast h2
          exact ⟨by rw [le_div_iff₀ h3]; exact h1.2.1, by
            rw [div_le_one h3]
            exact_mod_cast h1.2.2⟩)
    have hlv := lv_small hL' (hx.mono fun i h => h.1)
    obtain ⟨c1, c2⟩ :=
      seq_posJ H hL' (j := fun i => (x i).2) (J := fun i => ll (S i).q) (by linarith [hσ.1])
        hσ.2 hL'.l_top hlim hlv
    have hp := posU_small hσ.1 hσ.2
    filter_upwards [Metric.tendsto_nhds.1 c1 (1 / 1000) (by norm_num),
      Metric.tendsto_nhds.1 c2 (1 / 1000) (by norm_num)] with i a1 a2
    rw [dist_eq_norm] at a1 a2
    have :=
      norm_le_norm_add_norm_sub'
        (pos (S i).comp (ll (S i).q) (x i).1 ((S i).comp.u (x i).2 (x i).1)) (posU σ 0)
    exact ⟨by linarith, a1.le⟩
  filter_upwards [key] with i a1 v y b1 b2 b3 using a1 (v, y) ⟨b1, b2, b3⟩

lemma A_self {c : Comp} {j : ℕ} {v : ℂ} : c.A j v (c.ch j v 0) = 0 := by
  simp [Comp.A, Comp.ch, Passage.segInt]
/-- **The critical points at the center.** At the center `c_q = ψ_H(e^{v_q})` of the sibling,
`2πi/v_q = q + τ_q`,
`u_q = 0`, the points `u_{q-l+j}` with `F^{l-j}(u_{q-l+j}) = u_q = 0` lie within `1/100` of `-1/2`
in the chart at `l` and
have `b_l = τ_q - j + O(1)`, for `1 ≤ j ≤ l/1000` (Proposition 16.9(a) with `j = l` and the
outgoing turn `l - j`, and
Lemma 16.6 between the turns `l - j` and `l`). -/
lemma center_crit (H : Fam S r) (hL : Lg S L) {B : ℝ} {vq τq : ι → ℂ} (hT : ∀ i, Tq (S i).q (vq i)
    (τq i))
    (hτ : ∀ i, ‖τq i‖ ≤ B) : ∀ᶠ i in L, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ ll (S i).q / 1000 →
      pos (S i).comp (ll (S i).q) (vq i) ((S i).comp.u ((S i).q - ll (S i).q + j) (vq i))
          ∈ ball (-1 / 2 : ℂ) (1 / 100) ∧
      ‖(S i).comp.b (ll (S i).q) (vq i) ((S i).comp.u ((S i).q - ll (S i).q + j) (vq i))
          - (τq i - j)‖ ≤ 1 := by
  obtain ⟨c₂, C9, l₀, k₀, hc0, hc1, hC9, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  obtain ⟨k₂, J₂, hJ₂, hE⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  have hC0 := Passage.C0_pos
  have hcw := Passage.cw_pos
  have hl := hL.l_top
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hl
  filter_upwards [hL.k_top H |>.eventually_ge_atTop (max k₀ (max k₁ k₂)), chart_l H hL,
    hlr.eventually_ge_atTop (2 * l₀ + 2 * j₁ + 2 * J₂ + 128 * C0 + 2 * B / c₂ + 4 * C9 + 2048 * C6
        * C0 ^ 2 + 4),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min (min c₂ (1 / 2))
        (cw / (4 * π)) by positivity),
    hL.qr.eventually_ge_atTop (max (2 * B) (16 * π / cw)), hL.qr.eventually_gt_atTop 0]
        with i a0 a1 a2 a3 a4 a5 j hj1 hj2
  simp only [max_le_iff] at a0
  rw [Real.rpow_one] at a3
  have a4' := le_max_left (2 * B) (16 * π / cw)
  have a4'' := le_max_right (2 * B) (16 * π / cw)
  set l := ll (S i).q with hldef
  set q := (S i).q with hqdef
  set v := vq i
  set τ := τq i
  have hlq : (l : ℝ) ≤ q ^ (1 / 10 : ℝ) := SibP.ll_le q
  have hq0 : (0 : ℝ) < q := by exact_mod_cast a5
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hτ i)
  have hpos : 0 ≤ 2 * (l₀ : ℝ) + 2 * j₁ + 2 * J₂ + 128 * C0 + 2 * B / c₂ + 4 * C9 + 2048 * C6 * C0
      ^ 2 := by positivity
  have p1 : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have p4 : 0 ≤ 2 * B / c₂ := by positivity
  have p5 : 0 ≤ 2048 * C6 * C0 ^ 2 := by positivity
  have hl0 : (4 : ℝ) ≤ l := by linarith
  have hjl : (j : ℝ) ≤ l := by linarith
  have hjl' : j ≤ l := by exact_mod_cast hjl
  set J := l - j with hJdef
  have hJr : (J : ℝ) = l - j := by rw [hJdef, Nat.cast_sub hjl']
  have hJl : (l : ℝ) / 2 ≤ J := by rw [hJr]; linarith
  -- the parameter
  have hτq : ‖τ‖ ≤ q / 2 := by have := hτ i; linarith
  obtain ⟨-, -, hqv, -⟩ := (hT i).bound hτq (by exact_mod_cast a5)
  have hlv : (l : ℝ) * ‖v‖ ≤ cw := by
    have h2 : (l : ℝ) * ‖v‖ ≤ q * ‖v‖ * (l / q) := by field_simp; rfl
    have h3 : (l : ℝ) / q ≤ cw / (4 * π) := by
      rw [div_le_iff₀ hq0]
      have := min_le_right (min c₂ (1 / 2)) (cw / (4 * π))
      nlinarith
    calc (l : ℝ) * ‖v‖ ≤ q * ‖v‖ * (l / q) := h2
      _ ≤ 4 * π * (cw / (4 * π)) := by gcongr
      _ = cw := by field_simp
  have hEst : ∀ k : ℕ, J₂ ≤ k → k ≤ l → Est (S i).comp k v (1 / 400) := fun k hk hkl => by
    refine (hE i a0.2.2 k hk v ?_).2
    have hk' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    rw [norm_mul, Complex.norm_natCast]; nlinarith [norm_nonneg v]
  have hJ₂J : J₂ ≤ J := by
    have : (J₂ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJ₂l : J₂ ≤ l := hJ₂J.trans (Nat.sub_le _ _)
  have hEl := hEst l hJ₂l le_rfl
  have hEJ := hEst J hJ₂J (Nat.sub_le _ _)
  -- Proposition 16.9(a)
  have hqv' : (2 * π * I) / v = q + τ := hT i
  have hl₀J : l₀ ≤ J := by
    have : (l₀ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hcq : (l : ℝ) ≤ c₂ * q := by
    have := (min_le_left (min c₂ (1 / 2)) (cw / (4 * π))).trans (min_le_left c₂ (1 / 2))
    nlinarith
  have hBl : B ≤ c₂ * (l / 2) := by
    have : 2 * B / c₂ ≤ l := by linarith only [a2, p1, p2, p3, p5, hC9.le, hC0.le]
    rw [div_le_iff₀ hc0] at this
    linarith only [this]
  have hτB := hτ i
  have hτJ : ‖τ - 0‖ ≤ c₂ * J := by
    rw [sub_zero]
    calc ‖τ‖ ≤ c₂ * (l / 2) := hτB.trans hBl
      _ ≤ c₂ * J := mul_le_mul_of_nonneg_left hJl hc0.le
  have hτl : ‖τ‖ ≤ c₂ * l := by
    calc ‖τ‖ ≤ c₂ * (l / 2) := hτB.trans hBl
      _ ≤ c₂ * l := mul_le_mul_of_nonneg_left (by linarith only [hl0]) hc0.le
  obtain ⟨x₀, ⟨⟨hx₀, hxA⟩, ⟨y₀, hy₀, hxy⟩, hb⟩, -⟩ := (h169 i a0.1 q l J hl₀J (Nat.sub_le _ _)
      hcq v τ hqv' hτl).1 0
    (by rw [norm_zero]; positivity) hτJ
  have hb := hb
  -- `x₀ = 0`
  have hx0 : x₀ = 0 := by
    have hj₁l : j₁ ≤ l := by
      have : (j₁ : ℝ) ≤ l := by linarith only [a2, p1, p3, p4, p5, hC9.le, hC0.le]
      exact_mod_cast this
    obtain ⟨⟨hinj, -⟩, -⟩ := h7 i a0.2.1 l hj₁l v (by rw [norm_mul, Complex.norm_natCast]; linarith
      [hcw])
    refine hinj (ball_subset_ball (by norm_num) hx₀) (mem_ball_self (by norm_num)) ?_
    change (S i).comp.A l v ((S i).comp.ch l v x₀) = (S i).comp.A l v ((S i).comp.ch l v 0)
    rw [hxA, A_self]
  subst hx0
  have hq2l : l + l ≤ q := by
    have h1 : c₂ * q ≤ 1 / 100 / 4 * q := mul_le_mul_of_nonneg_right hc1 hq0.le
    have : (l : ℝ) + l ≤ q := by linarith only [hcq, h1, hq0]
    exact_mod_cast this
  set P := (S i).comp.u (q - l + j) v with hPdef
  have hPeq : P = (S i).comp.ch J v y₀ := by
    rw [← hxy, Passage.Est.ch_zero, hPdef, Comp.u, Comp.u, ← Function.iterate_add_apply]
    congr 1; omega
  rw [hxy, ← hPeq] at hb
  have hJl' : (999 / 1000 : ℝ) * l ≤ J := by rw [hJr]; linarith only [hj2]
  have hq8 : (q : ℝ) * ‖v‖ ≤ 8 * π := by linarith only [hqv, Real.pi_pos]
  obtain ⟨d1, d2⟩ := a1 v J hq8 hJl' (Nat.sub_le _ _)
  have hposJ : pos (S i).comp J v P = y₀ := by rw [hPeq]; exact SibP.pos_ch hEJ.he y₀
  have hposl : pos (S i).comp l v P = pos (S i).comp l v ((S i).comp.u J v) + (S i).comp.e J v /
      (S i).comp.e l v * y₀ := by
    rw [SibP.pos_change (J := l) hEJ.he P, hposJ]; rfl
  have hy₀' : ‖y₀ + 1 / 2‖ < 1 / 200 := by
    rw [mem_ball, dist_eq_norm] at hy₀; convert hy₀ using 2; ring
  have hy₀n : ‖y₀‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' y₀ (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have e2 : ‖y₀ - (-1 / 2)‖ = ‖y₀ + 1 / 2‖ := by ring_nf
    linarith
  have hPpos : pos (S i).comp l v P ∈ ball (-1 / 2 : ℂ) (1 / 100) := by
    rw [mem_ball, dist_eq_norm, hposl]
    have e : pos (S i).comp l v ((S i).comp.u J v) + (S i).comp.e J v / (S i).comp.e l v * y₀ -
        (-1 / 2)
        = pos (S i).comp l v ((S i).comp.u J v) + ((S i).comp.e J v / (S i).comp.e l v - 1)
            * y₀ + (y₀ + 1 / 2) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_
    rw [norm_mul]
    have := mul_le_mul d2 hy₀n (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨hPpos, ?_⟩
  -- the step integrals from `u_J` to `u_l`
  have hNn : ∀ z : ℂ, ‖pos (S i).comp l v z‖ ≤ 1 / 500 → z ∈ (S i).comp.ch l v '' Nn := fun z hz =>
    ⟨pos (S i).comp l v z, Passage.ball_zero_sub (by rw [mem_ball_zero_iff]; linarith),
        SibP.ch_pos hEl.he z⟩
  have hPN : P ∈ (S i).comp.ch l v '' Nn :=
    ⟨pos (S i).comp l v P, Passage.ball_half_sub (ball_subset_ball (by norm_num) hPpos),
        SibP.ch_pos hEl.he P⟩
  have h64 : 64 * C0 ≤ (J : ℝ) := by
    linarith only [a2, hJl, p1, p2, p3, p4, p5, hC9.le]
  have hJ0 : (0 : ℝ) < J := by linarith only [hl0, hJl]
  have hu : ∀ k, J ≤ k → k ≤ l → (S i).comp.u k v ∈ (S i).comp.ch l v '' Nn := fun k hk hkl => by
    have hk' : (J : ℝ) ≤ k := by exact_mod_cast hk
    exact hNn _ (a1 v k hq8 (hJl'.trans hk') hkl).1
  have hss := SibP.step_sum (C := C6) (δ' := 1 / 400) h6 hC6 (Nat.sub_le l j) hEl
    (fun k hk hkl => hEst k (hJ₂J.trans hk) hkl.le) h64 hJ0 hu hPN
  have ecast : ((l : ℕ) : ℂ) - ((J : ℕ) : ℂ) = (j : ℂ) := by rw [hJdef, Nat.cast_sub hjl']; ring
  have ecast' : ((l : ℕ) : ℝ) - ((J : ℕ) : ℝ) = (j : ℝ) := by rw [hJr]; ring
  rw [ecast, ecast'] at hss
  have e : (S i).comp.b l v P - (τ - j) = ((S i).comp.b J v P - (τ - 0)) + ((S i).comp.A J v P -
      (S i).comp.A l v P - j) := by
    simp only [Comp.b]; rw [show ((J : ℕ) : ℂ) = (l : ℂ) - j by rw [hJdef, Nat.cast_sub hjl']]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hb2 : C9 / J ≤ 1 / 2 := by
    rw [div_le_iff₀ hJ0]
    linarith only [a2, hJl, p1, p2, p3, p4, p5, hC0.le]
  have hs2 : (j : ℝ) * (64 * C6 * C0 ^ 2 / (J : ℝ) ^ 2) ≤ 1 / 2 := by
    have hX : 0 ≤ 64 * C6 * C0 ^ 2 := by positivity
    have h1 : (j : ℝ) * (64 * C6 * C0 ^ 2 / (J : ℝ) ^ 2) ≤ l / 1000 * (64 * C6 * C0 ^ 2 / (l / 2)
        ^ 2) := by
      gcongr
    have h2 : (l : ℝ) / 1000 * (64 * C6 * C0 ^ 2 / (l / 2) ^ 2) = 256 * C6 * C0 ^ 2 / (1000 * l)
        := by
      field_simp; ring
    rw [h2] at h1
    have h3 : 256 * C6 * C0 ^ 2 / (1000 * l) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [a2, p1, p2, p3, p4, p5, hC0.le, hC9.le]
    exact h1.trans h3
  linarith only [hb, hss, hb2, hs2]
end
end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20
open MLC.SibP (Rec Fam Lg Tq pos posU by_ultra StepInt)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (ll JJ)
open MLC.Near (Schottky)

/-- a point of the backward orbit of `0` is a critical point of later iterates -/
lemma deriv_zero_of {c κ : ℂ} {a N : ℕ} (ha : (f c)^[a] κ = 0) (haN : a < N) :
    deriv (f c)^[N] κ = 0 :=
  by
  obtain ⟨b, rfl⟩ : ∃ b, N = b + (a + 1) := ⟨N - (a + 1), by omega⟩
  have h1 : HasDerivAt (f c)^[a + 1] 0 κ :=
    by
    rw [Function.iterate_succ']
    have := (SibP.f_deriv c ((f c)^[a] κ)).comp κ (((SibP.f_diff c).iterate a) κ).hasDerivAt
    rw [ha] at this; simpa using this
  have h2 := (((SibP.f_diff c).iterate b) ((f c)^[a + 1] κ)).hasDerivAt.comp κ h1
  rw [Function.iterate_add]; simpa using h2.deriv

lemma iter_diffOn {D : Set ℂ} {c y : ℂ → ℂ} (hc : DifferentiableOn ℂ c D)
    (hy : DifferentiableOn ℂ y D) (N : ℕ) :
    DifferentiableOn ℂ (fun w => (f (c w))^[N] (y w)) D :=
  ((FinOrb.contDiff_iter N).differentiable (by simp)).comp_differentiableOn (hc.prodMk hy)

/-- **Lemma 20.1(b),(c) for one root**: a root `P` of `f^m = 0`, `m = (l - j) n`, `1 ≤ j ≤ l`, at
the parameter `v₀`, moves
holomorphically over the disk `D(v₀, ρ)` on which the points `z_0, ..., z_{2ln}` are distinct; its
position in the chart at
`l`, which omits `0 = z_{ln}` and `1 = z_{ln+h}`, moves by at most `4 S |v - v₀| / ρ` for `|v -
v₀| < ρ/2`, where `S` is
the constant of Schottky's theorem for `|g(0)| ≤ 1`. The paper uses the Schwarz-Pick lemma in `ℂ ∖
{0,1}` instead. -/
lemma motion_root (R : Rec) {l j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) {v₀ : ℂ} {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠
        1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc)
    (hc : DifferentiableOn ℂ R.c (ball v₀ ρ)) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball v₀ ρ, ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z w a = R.z w b → a = b)
    {P : ℂ} (hP : (f (R.c v₀))^[(l - j) * R.n] P = 0) (hP1 : ‖pos R.comp l v₀ P‖ ≤ 1) {v : ℂ}
        (hv : ‖v - v₀‖ < ρ / 2) :
    ∃ κ : ℂ, (f (R.c v))^[(l - j) * R.n] κ = 0 ∧ R.comp.e l v ≠ 0 ∧
      ‖pos R.comp l v κ - pos R.comp l v₀ P‖ ≤ 4 * Sc / ρ * ‖v - v₀‖ := by
  set m := (l - j) * R.n with hm
  set D := ball v₀ ρ
  have hn := hh.2
  have hD : IsOpen D := isOpen_ball
  have hv₀ : v₀ ∈ D := mem_ball_self hρ
  -- the roots are simple
  have hz0 : ∀ w ∈ D, ∀ a, 1 ≤ a → a ≤ 2 * l * R.n → R.z w a ≠ 0 := fun w hw a ha1 ha2 h0 => by
    have := hinj w hw a ha2 0 (Nat.zero_le _) (by rw [h0]; rfl)
    omega
  have hmn : m + R.n ≤ l * R.n := by
    have h1 : (l - j + 1) * R.n ≤ l * R.n := Nat.mul_le_mul_right _ (by omega)
    rw [hm]; linarith [add_one_mul (l - j) R.n]
  have hml : m + l * R.n ≤ 2 * l * R.n := by
    rw [hm]; have : (l - j) * R.n ≤ l * R.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _); nlinarith
  have hs : ∀ w ∈ D, ∀ y, (f (R.c w))^[m] y = (fun _ => (0 : ℂ)) w → deriv (f (R.c w))^[m]
      y ≠ 0 := by
    intro w hw y hy hd
    obtain ⟨a, ha, h1⟩ := SibP.crit_pt hd
    refine hz0 w hw (m - a) (by omega) (by omega) ?_
    calc R.z w (m - a) = (f (R.c w))^[m - a] ((f (R.c w))^[a] y) := by rw [h1]; rfl
      _ = (f (R.c w))^[m] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
      _ = 0 := hy
  obtain ⟨κ, hκd, hκ0, hκ⟩ := follow hD (convex_ball _ _) hc (differentiableOn_const 0) hs hv₀ hP
  -- the chart
  have hu : DifferentiableOn ℂ (fun w => R.comp.u l w) D := by
    have := iter_diffOn hc (differentiableOn_const 0) (R.n * l)
    refine this.congr fun w _ => ?_
    rw [Rec.comp_u]; rfl
  have he : DifferentiableOn ℂ (fun w => R.comp.e l w) D := by
    have h1 := iter_diffOn hc (differentiableOn_const 0) (R.n * l + R.h)
    refine (h1.sub (iter_diffOn hc (differentiableOn_const 0) (R.n * l))).congr fun w _ => ?_
    simp only [Comp.e, Rec.comp_u, Rec.comp_uh]; rfl
  have hne : ∀ w ∈ D, R.comp.e l w ≠ 0 := fun w hw h0 => by
    have h1 : R.z w (R.n * l + R.h) = R.z w (R.n * l) := by
      rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at h0; exact h0
    have := hinj w hw _ (by nlinarith) _ (by nlinarith) h1
    omega
  -- the map of the unit disk
  set g : ℂ → ℂ := fun z => pos R.comp l (v₀ + ρ * z) (κ (v₀ + ρ * z)) with hg
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, v₀ + ρ * z ∈ D := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    rw [mem_ball_zero_iff] at hz; nlinarith
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => v₀ + ρ * z) (ball 0 1) := by fun_prop
    refine (((hκd.comp h1 hmap).sub (hu.comp h1 hmap)).div (he.comp h1 hmap) fun z hz => hne _
        (hmap z hz)).congr fun z _ => ?_
    rfl
  have homit : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1 := by
    intro z hz
    set w := v₀ + ρ * z
    have hw := hmap z hz
    have hk := hκ w hw
    have hew := hne w hw
    constructor
    · intro h0
      simp only [hg, pos] at h0
      rcases div_eq_zero_iff.1 h0 with h0 | h0
      swap; · exact hew h0
      rw [sub_eq_zero] at h0
      rw [h0, Rec.comp_u, Rec.z, ← Function.iterate_add_apply] at hk
      exact hz0 w hw (m + R.n * l) (by nlinarith) (by nlinarith) hk
    · intro h1
      simp only [hg, pos] at h1
      rw [div_eq_one_iff_eq hew, Comp.e, sub_left_inj, Rec.comp_uh] at h1
      rw [h1, Rec.z, ← Function.iterate_add_apply] at hk
      have e2 : R.n * l = l * R.n := mul_comm _ _
      exact hz0 w hw (m + (R.n * l + R.h)) (by omega) (by rw [e2]; linarith) hk
  have hg0 : g 0 = pos R.comp l v₀ P := by simp [hg, hκ0]
  have hbd : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖g z‖ ≤ Sc := fun z hz =>
    hSc g hgd homit (by rw [hg0]; exact hP1) z (by rw [mem_ball_zero_iff] at hz; linarith)
  set z₁ := (v - v₀) / ρ with hz₁
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hz₁n : ‖z₁‖ = ‖v - v₀‖ / ρ := by rw [hz₁, norm_div, Complex.norm_real, Real.norm_of_nonneg
      hρ.le]
  have hz₁b : z₁ ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hz₁n, div_lt_iff₀ hρ]; linarith
  have hw₁ : v₀ + ρ * z₁ = v := by rw [hz₁]; field_simp; ring
  have h1 := Near.osc (hgd.mono (ball_subset_ball (by norm_num))) hbd hz₁b
  rw [hg0, sub_zero] at h1
  have hgz : g z₁ = pos R.comp l v (κ v) := by simp only [hg, hw₁]
  refine ⟨κ v, hκ v (by rw [← hw₁]; exact hmap z₁ (ball_subset_ball (by norm_num) hz₁b)),
    hne v (by rw [← hw₁]; exact hmap z₁ (ball_subset_ball (by norm_num) hz₁b)), ?_⟩
  rw [← hgz]
  refine h1.trans (le_of_eq ?_)
  rw [hz₁n]; ring

end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20
open MLC.SibP (Rec Fam Lg Tq On pos posU by_ultra StepInt)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (ll JJ)
open MLC.Near (Schottky)

lemma v_close {q : ℕ} {v w τ σ : ℂ} (h1 : Tq q v τ) (h2 : Tq q w σ) (hq : 0 < q)
    (hτ : ‖τ‖ ≤ q / 2) (hσ : ‖σ‖ ≤ q / 2) : ‖v - w‖ ≤ 8 * π * (‖τ‖ + ‖σ‖) / (q : ℝ) ^ 2 :=
  by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : ∀ τ : ℂ, ‖τ‖ ≤ q / 2 → (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ := fun τ hτ =>
    by
    have := norm_sub_le ((q : ℂ) + τ) τ
    rw [add_sub_cancel_right, Complex.norm_natCast] at this; linarith
  have h1' := hn τ hτ
  have h2' := hn σ hσ
  have hne : ∀ τ : ℂ, (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ → (q : ℂ) + τ ≠ 0 := fun τ h h0 => by
    rw [h0, norm_zero] at h; linarith
  obtain ⟨hv0, -⟩ := h1.bound hτ hq
  obtain ⟨hw0, -⟩ := h2.bound hσ hq
  have ev : ∀ {v τ : ℂ}, Tq q v τ → v ≠ 0 → v = 2 * π * I / (q + τ) := fun {v τ} h h0 =>
    by
    have : (q : ℂ) + τ = 2 * π * I / v := h.symm
    rw [this]; field_simp
  have e : v - w = 2 * π * I * (σ - τ) / (((q : ℂ) + τ) * ((q : ℂ) + σ)) := by
    rw [ev h1 hv0, ev h2 hw0]; field_simp [hne τ h1', hne σ h2']; ring
  rw [e, norm_div, norm_mul (2 * π * I : ℂ), Passage.norm_tpi, norm_mul ((q : ℂ) + τ)]
  have h3 : ‖σ - τ‖ ≤ ‖τ‖ + ‖σ‖ := by have := norm_sub_le σ τ; linarith
  have h4 : (q : ℝ) / 2 * (q / 2) ≤ ‖(q : ℂ) + τ‖ * ‖(q : ℂ) + σ‖ :=
    mul_le_mul h1' h2' (by positivity) (by positivity)
  have hπ := Real.pi_pos
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h5 : 0 ≤ ‖τ‖ + ‖σ‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π * (q : ℝ) ^ 2),
    mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * π * (‖τ‖ + ‖σ‖))]
/-- One critical point near `ζ` (proof of Lemma 20.5, "Critical points"), at one record: the
critical point `P` of `F^l` at the center
`v₀` is moved to `v` by `motion_root`, and its outgoing coordinate changes by `O(l² |v - v₀|)`
(Lemma 16.7(b),(d)). -/
lemma crit_one (R : Rec) {l j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) (hl : 1 ≤ l) {v₀ v τ₀ : ℂ}
    {B Sc Cd : ℝ}
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠
        1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc) (hSc0 : 0 ≤ Sc) (hCd : 0 ≤ Cd)
    (hc : DifferentiableOn ℂ R.c (ball v₀ (1 / (100 * l)))) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball v₀ (1 / (100 * l)), ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z w a =
        R.z w b → a = b)
    {P : ℂ} (hP : (f (R.c v₀))^[(l - j) * R.n] P = 0) (hP1 : pos R.comp l v₀ P ∈ ball (-1 / 2 : ℂ)
        (1 / 100))
    (hb0 : ‖R.comp.b l v₀ P - (τ₀ - j)‖ ≤ 1) (hτ₀ : ‖τ₀‖ ≤ B) (he₀ : R.comp.e l v₀ ≠ 0)
    (hlip : ∀ x ∈ ball (-1 / 2 : ℂ) (1 / 50), ∀ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
      ‖R.comp.bx l v x - R.comp.bx l v y‖ ≤ 3 * π * l * ‖x - y‖)
    (hder : ∀ w ∈ closedBall (0 : ℂ) (cw / l), DifferentiableAt ℂ (fun w => R.comp.bx l w (pos
        R.comp l v₀ P)) w ∧
      ‖deriv (fun w => R.comp.bx l w (pos R.comp l v₀ P)) w‖ ≤ Cd * l ^ 2)
    (hv₀ : v₀ ∈ closedBall (0 : ℂ) (cw / l)) (hv : v ∈ closedBall (0 : ℂ) (cw / l))
    (hsmall : (l : ℝ) ^ 2 * ‖v - v₀‖ * (1200 * π * Sc + Cd + 400 * Sc + 1) ≤ 1 / 400) :
    ∃ κ : ℂ, deriv (R.F v)^[l] κ = 0 ∧ pos R.comp l v κ ∈ ball (-1 / 2 : ℂ) (1 / 50)
        ∧ ‖R.comp.b l v κ + j‖ ≤ B + 2 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hπ := Real.pi_pos
  have hd0 := norm_nonneg (v - v₀)
  set E := (l : ℝ) ^ 2 * ‖v - v₀‖ with hE
  have hE0 : 0 ≤ E := by positivity
  have hlE : (l : ℝ) * ‖v - v₀‖ ≤ E := by
    rw [hE]; exact mul_le_mul_of_nonneg_right (by nlinarith) hd0
  have hK : 1 ≤ 1200 * π * Sc + Cd + 400 * Sc + 1 := by
    have : 0 ≤ 1200 * π * Sc := by positivity
    linarith
  have hE1 : E ≤ 1 / 400 := le_trans (le_mul_of_one_le_right hE0 hK) hsmall
  have hρ : (0 : ℝ) < 1 / (100 * l) := by positivity
  have hclose : ‖v - v₀‖ < 1 / (100 * l) / 2 := by
    rw [show (1 : ℝ) / (100 * l) / 2 = 1 / (200 * l) by ring, lt_div_iff₀ (by positivity)]
    have : ‖v - v₀‖ * (200 * l) = 200 * (l * ‖v - v₀‖) := by ring
    rw [this]; linarith
  have hP1' : ‖pos R.comp l v₀ P‖ ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hP1
    have := norm_le_norm_add_norm_sub' (pos R.comp l v₀ P) (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  obtain ⟨κ, hκ0, he, hd⟩ := motion_root R hj hjl hρ hSc hc hh hinj hP hP1' hclose
  set x₁ := pos R.comp l v κ
  set x₀ := pos R.comp l v₀ P
  have e4 : 4 * Sc / (1 / (100 * (l : ℝ))) * ‖v - v₀‖ = 400 * Sc * (l * ‖v - v₀‖) :=
      by field_simp; ring
  rw [e4] at hd
  have hd' : ‖x₁ - x₀‖ ≤ 400 * Sc * E := hd.trans (mul_le_mul_of_nonneg_left hlE (by positivity))
  have hd2 : ‖x₁ - x₀‖ ≤ 1 / 200 := by
    have h1 : 400 * Sc * E ≤ E * (1200 * π * Sc + Cd + 400 * Sc + 1) := by
      have : 0 ≤ E * (1200 * π * Sc + Cd + 1) := by positivity
      nlinarith
    linarith
  have hx₀ : x₀ ∈ ball (-1 / 2 : ℂ) (1 / 50) := ball_subset_ball (by norm_num) hP1
  have hx₁ : x₁ ∈ ball (-1 / 2 : ℂ) (1 / 50) := by
    have hP1n := Metric.mem_ball.1 hP1
    rw [dist_eq_norm] at hP1n
    rw [mem_ball, dist_eq_norm]
    have e' : x₁ - (-1 / 2) = (x₁ - x₀) - (-1 / 2 - x₀) := by ring
    rw [e']
    have := norm_sub_le (x₁ - x₀) (-1 / 2 - x₀)
    have e : ‖-1 / 2 - x₀‖ = ‖x₀ - -1 / 2‖ := norm_sub_rev _ _
    linarith
  refine ⟨κ, ?_, hx₁, ?_⟩
  · rw [Rec.F, ← Function.iterate_mul]
    refine deriv_zero_of hκ0 ?_
    have : (l - j) * R.n < R.n * l := by
      rw [mul_comm R.n]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact this
  -- the coordinate
  have eb : R.comp.b l v κ = R.comp.bx l v x₁ := by rw [Comp.bx, SibP.ch_pos he]
  have eb₀ : R.comp.b l v₀ P = R.comp.bx l v₀ x₀ := by rw [Comp.bx, SibP.ch_pos he₀]
  have h1 := hlip x₁ hx₁ x₀ hx₀
  have h2 := (convex_closedBall (0 : ℂ) (cw / l)).norm_image_sub_le_of_norm_deriv_le
    (f := fun w => R.comp.bx l w x₀) (C := Cd * l ^ 2) (fun w hw => (hder w hw).1)
        (fun w hw => (hder w hw).2) hv₀ hv
  rw [eb]
  have e : R.comp.bx l v x₁ + j = (R.comp.bx l v x₁ - R.comp.bx l v x₀) + (R.comp.bx l v x₀ -
      R.comp.bx l v₀ x₀) +
      (R.comp.b l v₀ P - (τ₀ - j)) + τ₀ := by rw [eb₀]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _
      _).trans
    (add_le_add h1 h2)) hb0)) hτ₀) |>.trans ?_
  have h3 : 3 * π * l * ‖x₁ - x₀‖ ≤ 1200 * π * Sc * E := by
    have : 3 * π * l * ‖x₁ - x₀‖ ≤ 3 * π * l * (400 * Sc * (l * ‖v - v₀‖)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    exact this.trans (le_of_eq (by rw [hE]; ring))
  have h4 : Cd * l ^ 2 * ‖v - v₀‖ = Cd * E := by rw [hE]; ring
  have h5 : 0 ≤ E * (400 * Sc + 1) := by positivity
  have h6 : E * (1200 * π * Sc + Cd + 400 * Sc + 1) = 1200 * π * Sc * E + Cd * E + E * (400 * Sc +
      1) := by ring
  linarith

end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20
open MLC.SibP (Rec Fam Lg Tq On pos posU by_ultra StepInt)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (ll JJ)
open MLC.Near (Schottky)

lemma u_back (R : Rec) {q l j : ℕ} (hjl : j ≤ l) (hlq : l ≤ q) (v : ℂ) :
    (f (R.c v))^[(l - j) * R.n] (R.comp.u (q - l + j) v) = R.comp.u q v := by
  rw [Rec.comp_u, Rec.comp_u, Rec.z, Rec.z, ← Function.iterate_add_apply]
  congr 1
  rw [mul_comm (l - j), ← mul_add]; congr 1; omega

lemma e_ne_of_inj (R : Rec) {l : ℕ} (hl : 1 ≤ l) {v : ℂ} (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z v a = R.z v b → a = b) :
    R.comp.e l v ≠ 0 := fun h0 =>
  by
  have h1 : R.z v (R.n * l + R.h) = R.z v (R.n * l) := by
    rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at h0; exact h0
  have h2 : R.n ≤ l * R.n := Nat.le_mul_of_pos_left _ hl
  have h3 : R.n * l = l * R.n := mul_comm _ _
  have := hinj _ (by rw [h3]; linarith [hh.2]) _ (by rw [h3]; linarith) h1
  omega

private lemma critical_motion_disk_scale {l : ℕ} {v w : ℂ}
    (hl : (1 : ℝ) ≤ l) (hv : (l : ℝ) * ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ ‖v‖ + 1 / (100 * l)) : (2 * l : ℝ) * ‖w‖ ≤ π := by
  have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ (2 * l : ℝ) by positivity)
  rw [mul_add, show (2 * l : ℝ) * ‖v‖ = 2 * ((l : ℝ) * ‖v‖) by ring,
    show (2 * l : ℝ) * (1 / (100 * l)) = 1 / 50 by field_simp; norm_num] at h
  linarith only [h, hv, Real.pi_gt_three]

private lemma critical_motion_parameter_bound {q l : ℕ} {K : ℝ} {v w τ σ : ℂ}
    (hq0 : (0 : ℝ) < q) (hlq : (l : ℝ) ≤ q ^ (1 / 10 : ℝ)) (hKpos : 0 < K)
    (a6 : (q : ℝ) ^ (9 / 20 : ℝ) ≤ 1 / (400 * K) / (16 * π) * (q : ℝ) ^ (2 : ℝ))
    (h1 : ‖τ‖ + ‖σ‖ ≤ 2 * q ^ (1 / 4 : ℝ))
    (hvv : ‖v - w‖ ≤ 8 * π * (‖τ‖ + ‖σ‖) / (q : ℝ) ^ 2) :
    (l : ℝ) ^ 2 * ‖v - w‖ * K ≤ 1 / 400 := by
  have h2 : (l : ℝ) ^ 2 ≤ q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) := by
    rw [sq]; exact mul_le_mul hlq hlq (by linarith) (by positivity)
  have h3 : (q : ℝ) ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * q ^ (1 / 4 : ℝ) = q ^ (9 / 20 : ℝ) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; norm_num
  have h4 : (l : ℝ) ^ 2 * ‖v - w‖ ≤ 16 * π * q ^ (9 / 20 : ℝ) / q ^ 2 := by
    calc (l : ℝ) ^ 2 * ‖v - w‖ ≤ q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * (8 * π * (2 * q ^ (1 /
        4 : ℝ)) / q ^ 2) := by
          refine mul_le_mul h2 (hvv.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = 16 * π * (q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * q ^ (1 / 4 : ℝ)) / q ^ 2 := by ring
      _ = _ := by rw [h3]
  have h5 : 16 * π * q ^ (9 / 20 : ℝ) / q ^ 2 ≤ 1 / (400 * K) := by
    rw [div_le_iff₀ (by positivity)]
    have : (q : ℝ) ^ (2 : ℝ) = q ^ 2 := by norm_cast
    rw [this] at a6
    calc 16 * π * q ^ (9 / 20 : ℝ) ≤ 16 * π * (1 / (400 * K) / (16 * π) * q ^ 2) := by gcongr
      _ = _ := by field_simp
  calc (l : ℝ) ^ 2 * ‖v - w‖ * K ≤ 1 / (400 * K) * K := by gcongr; exact h4.trans h5
    _ = 1 / 400 := by field_simp

/-- **The critical points of `F^l` in the outgoing chart at `l`** (the paragraph "Critical points"
of the proof of Lemma 20.5,
`SibP`'s hypothesis `hcrit`). The paper takes them at the root of `H` from the zero `τ_*` of `Ψ`
(Lemmas 18.4, 18.5) and moves
them by Lemma 20.1(b),(c); here they are taken at the center `c_q` of the sibling, where
`F^l(u_{q-l}) = u_q = 0`
(Proposition 16.9(a), `center_crit`), and moved by `motion_root` (Lemma 20.1(b),(c) for one root,
with Schottky's theorem).
The center is the input `hcen`: Lemma 2.4 for the sibling (`T(0) = q + τ_q`, `|τ_q| ≤ C₂₄`) and
`f^{qn}(0) = 0` at the
center; Lemma 18.5 needs the same input (`TwoCoords.Centers`). -/
theorem hcrit_of {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L)
    (hS : Schottky)
    (hc : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r)) (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n)
    (hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (S i).q v τ ∧ ‖τ‖ ≤ B ∧ (S i).comp.u (S i).q v = 0) :
    ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ → ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧ ‖(S i).comp.b (ll (S i).q)
            v κ + j‖ ≤ Cκ := by
  obtain ⟨B, hB⟩ := hcen
  choose vq τq hT hτ hu using hB
  obtain ⟨Sc₀, hSc₀⟩ := hS 1
  set Sc := max Sc₀ 0 with hScdef
  have hSc0 : 0 ≤ Sc := le_max_right _ _
  have hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1,
      g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc := fun g a b c z hz => (hSc₀ g a b c z hz).trans
          (le_max_left _ _)
  obtain ⟨k₄, J₄, C₄, h164⟩ := H.h164 π Real.pi_pos (by linarith [Real.pi_pos])
  obtain ⟨Cd, hCd, k₅, j₅, h7d⟩ := Passage.lemma_16_7d H.pass
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  have hr := H.pass.r_pos
  have hcw := Passage.cw_pos
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set K := 1200 * π * Sc + Cd + 400 * Sc + 1 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ 1200 * π * Sc := by positivity
                         linarith
  refine ⟨1 / 1000, by norm_num, B + 2, ?_⟩
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.l_top
  filter_upwards [center_crit H hL hT hτ, SibP.On.basic H hL, (hL.k_top H).eventually_ge_atTop
      (max k₄ (max k₅ k₁)),
    hlr.eventually_ge_atTop ((J₄ + j₅ + j₁ + 1 : ℕ) + 1 / r),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min cw 1 / (4 * π) by positivity),
    hL.rpow_small (show (9 / 20 : ℝ) < 2 by norm_num) (show 0 < 1 / (400 * K) / (16 * π)
        by positivity),
    (hL.rpow_top (a := 1 / 4) (by norm_num)).eventually_ge_atTop B,
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.qr.eventually_ge_atTop (8 * π / r + 1)] with i a1 a2 a3 a4 a5 a6 a7 a8 a9
  intro ρ v τ hOn j hj1 hj2
  simp only [max_le_iff] at a3
  rw [Real.rpow_one] at a5 a8
  set l := ll (S i).q with hldef
  set q := (S i).q with hqdef
  have hq0 : (0 : ℝ) < q := by
    have hscale : 0 ≤ 8 * π / r := by positivity
    linarith only [a9, hscale]
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hlq : (l : ℝ) ≤ q ^ (1 / 10 : ℝ) := SibP.ll_le q
  have hcut : (J₄ : ℝ) + j₅ + j₁ + 1 + 1 / r ≤ l := by
    simpa only [Nat.cast_add, Nat.cast_one] using a4
  have hr' : 0 ≤ 1 / r := by positivity
  have hJ₄ : (0 : ℝ) ≤ J₄ := Nat.cast_nonneg _
  have hj₅₀ : (0 : ℝ) ≤ j₅ := Nat.cast_nonneg _
  have hj₁₀ : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ l := by linarith only [hcut, hr', hJ₄, hj₅₀, hj₁₀]
  have hl1' : 1 ≤ l := by exact_mod_cast hl1
  have hjl : j ≤ l := by
    have : (j : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hlqn : l ≤ q := by
    have : (l : ℝ) ≤ q := by
      have := min_le_right cw 1
      have : min cw 1 / (4 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    exact_mod_cast this
  obtain ⟨hρ0, hτρ, hτq4, hv0, hqv, hvr, -⟩ := a2 _ ρ v τ (by norm_num) hOn
  obtain ⟨hP1, hb0⟩ := a1 j hj1 (by linarith)
  have hτq : ‖τq i‖ ≤ q / 2 := by linarith [hτ i]
  obtain ⟨-, -, hqvq, -⟩ := (hT i).bound hτq hq0'
  -- the scales
  have hlv : ∀ w : ℂ, (q : ℝ) * ‖w‖ ≤ 4 * π → (l : ℝ) * ‖w‖ ≤ min cw 1 := fun w hw => by
    have h1 : (l : ℝ) ≤ min cw 1 / (4 * π) * q := hlq.trans a5
    have h2 : (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * (q * ‖w‖) := by
      calc (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * q * ‖w‖ := by gcongr
        _ = _ := by ring
    calc (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * (4 * π) := h2.trans (by gcongr)
      _ = min cw 1 := by field_simp
  have hlvq := hlv _ hqvq
  have hlvv := hlv _ hqv
  have hmin1 := min_le_left cw 1
  have hmin2 := min_le_right cw 1
  have hball : ∀ w : ℂ, (l : ℝ) * ‖w‖ ≤ cw → w ∈ closedBall (0 : ℂ) (cw / l) := fun w hw => by
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)]; linarith
  -- the disk of the motion
  have hvqr : ‖vq i‖ ≤ r / 2 := by
    have h1 : 8 * π / r ≤ q := by linarith
    rw [div_le_iff₀ hr] at h1
    nlinarith
  have hD : ∀ w ∈ ball (vq i) (1 / (100 * l)), ‖w‖ ≤ ‖vq i‖ + 1 / (100 * l) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_le_norm_add_norm_sub' w (vq i)
    linarith
  have hlr' : 1 / (100 * (l : ℝ)) ≤ r / 2 := by
    have h1 : 1 / r ≤ l := by
      have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hr] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcD : DifferentiableOn ℂ (S i).c (ball (vq i) (1 / (100 * l))) :=
    (hc i).mono fun w hw => by
      rw [mem_ball_zero_iff]
      have := hD w hw
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_le_norm_add_norm_sub' w (vq i)
      linarith
  have hinj : ∀ w ∈ ball (vq i) (1 / (100 * l)), ∀ a ≤ 2 * l * (S i).n, ∀ b ≤ 2 * l * (S i).n,
      (S i).z w a = (S i).z w b → a = b := by
    intro w hw
    have hJ : J₄ ≤ 2 * l := by
      have hbound : (J₄ : ℝ) ≤ l := by linarith only [hcut, hr', hj₅₀, hj₁₀]
      have : J₄ ≤ l := by exact_mod_cast hbound
      omega
    refine (h164 i a3.1 (2 * l) hJ w ?_).1
    have hscl := critical_motion_disk_scale hl1 (hlvq.trans hmin2) (hD w hw)
    rw [norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hscl]
  have he₀ := e_ne_of_inj (S i) hl1' (hh i) (hinj (vq i) (mem_ball_self (by positivity)))
  have hP := u_back (S i) hjl hlqn (vq i)
  rw [hu i] at hP
  -- Lemma 16.7(b),(d)
  have hj₁ : j₁ ≤ l := by
    have hbound : (j₁ : ℝ) ≤ l := by linarith only [hcut, hr', hJ₄, hj₅₀]
    exact_mod_cast hbound
  have hj₅ : j₅ ≤ l := by
    have hbound : (j₅ : ℝ) ≤ l := by linarith only [hcut, hr', hJ₄, hj₁₀]
    exact_mod_cast hbound
  have hlip := (h7 i a3.2.2 l hj₁ v (by rw [norm_mul, Complex.norm_natCast]; linarith)).1.2.2.2
  have hx₀N : pos (S i).comp l (vq i) ((S i).comp.u (q - l + j) (vq i)) ∈ Nn :=
    Passage.ball_half_sub (ball_subset_ball (by norm_num) hP1)
  have hder : ∀ w ∈ closedBall (0 : ℂ) (cw / l),
      DifferentiableAt ℂ (fun w => (S i).comp.bx l w (pos (S i).comp l (vq i) ((S i).comp.u (q - l
          + j) (vq i)))) w ∧
      ‖deriv (fun w => (S i).comp.bx l w (pos (S i).comp l (vq i) ((S i).comp.u (q - l + j)
          (vq i)))) w‖ ≤ Cd * l ^ 2 := by
    intro w hw
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)] at hw
    have hlw : ‖(l : ℂ) * w‖ ≤ cw := by rw [norm_mul, Complex.norm_natCast]; linarith
    have := ((h7d i a3.2.1 l hj₅ w hlw).1 (pos (S i).comp l (vq i) ((S i).comp.u (q - l + j)
        (vq i))) hx₀N)
    exact ⟨this.2.2.1, this.2.2.2⟩
  -- the distance of the parameters
  have hτv : ‖τ‖ ≤ q / 2 := by linarith only [hτq4, a8]
  have hvv := v_close hOn.T (hT i) hq0' hτv hτq
  have hτsum : ‖τ‖ + ‖τq i‖ ≤ 2 * q ^ (1 / 4 : ℝ) := by linarith only [hτq4, a7, hτ i]
  have hsmall := critical_motion_parameter_bound hq0 hlq (zero_lt_one.trans_le hK1) a6 hτsum hvv
  have key := crit_one (S i) hj1 hjl hl1' hSc hSc0 hCd.le hcD (hh i) hinj hP hP1 hb0 (hτ i) he₀
    (fun x hx y hy => (hlip x hx y hy).2) hder (hball _ (hlvq.trans hmin1))
    (hball _ (hlvv.trans hmin1)) hsmall
  exact key

end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20
open MLC.SibP (Rec Fam Lg Tq On pos posU ls l1)
open MLC.Passage (Comp cw)
open MLC.Chains (ll JJ)
open MLC.Near (Schottky)
open MLC.ParamRays (Full)
open MLC.Near.Cyc (Disks InjDisks Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad nx)
open MLC.Sib19 (Sb)

variable {C Λ Cc : ℝ}

lemma toRec_c_diff {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc) :
    DifferentiableOn ℂ W.toRec.c (ball 0 (rad Λ)) :=
  by
  intro v hv
  have h1 :=
    Visits.iter_an_comp X.Y 1 (b := fun _ => (0 : ℂ)) (v := v) (by simpa using hv)
      analyticAt_const
  have e : (fun v => (f (X.Y.ψ (exp v)))^[1] ((fun _ => (0 : ℂ)) v)) = W.toRec.c := by
    funext w; simp [Sb.toRec, f]
  rw [e] at h1
  exact h1.differentiableAt.differentiableWithinAt

lemma toRec_hh {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc) :
    0 < W.toRec.h ∧ W.toRec.h < W.toRec.n :=
  ⟨Nat.pos_of_ne_zero (Visits.nx_ne X.Y), Visits.nx_lt X.Y 0⟩

section
variable {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {ι : Type*} {L : Filter ι}
  {X : ι → Full C Λ} (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i)) Cc)

/--
The hypothesis `hcrit` of `SibP.lemma_20_5`, `lemma_20_5_ray`, `lemma_20_6` for the records of
actual components.
`hcen`: the center of the sibling (Lemma 2.4 and `f^{qn}(0) = 0` there); see `hcrit_of`. -/
theorem hcrit_act (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒)
    (hL : Lg (fun i => (W i).toRec) L)
    (hcen :
      ∃ B : ℝ,
        ∀ i,
          ∃ v τ : ℂ,
            Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ c' > 0,
      ∃ Cκ : ℝ,
        ∀ᶠ i in L,
          ∀ (ρ : ℝ) (v τ : ℂ),
            On (W i).toRec (1 / 1000) ρ v τ →
              ∀ j : ℕ,
                1 ≤ j →
                  (j : ℝ) ≤ c' * ll (W i).toRec.q →
                    ∃ κ : ℂ,
                      deriv ((W i).toRec.F v)^[ll (W i).toRec.q] κ = 0 ∧
                        pos (W i).toRec.comp (ll (W i).toRec.q) v κ ∈
                            ball (-1 / 2 : ℂ) (1 / 50) ∧
                          ‖(W i).toRec.comp.b (ll (W i).toRec.q) v κ + j‖ ≤ Cκ :=
  hcrit_of (Sib19.fam hC hS hE hX W) hL hS (fun i => toRec_c_diff (W i))
    (fun i => toRec_hh (W i)) hcen

/--
**[Jas26b, Lemma 20.5]** in the form of the field `Chains.Ray.lem205`, for the records of actual
components, without the
hypotheses `h194` (Lemma 19.4, `Sib19.lemma_19_4`) and `hcrit` (`hcrit_act`). -/
theorem lemma_20_5_act (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒)
    (hL : Lg (fun i => (W i).toRec) L)
    (hcen :
      ∃ B : ℝ,
        ∀ i,
          ∃ v τ : ℂ,
            Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ η > 0,
      η ≤ cw / 10 ∧
        η ≤ 1 / 1000 ∧
          ∀ κ > 0,
            ∀ᶠ i in L,
              ∀ ρ : ℝ,
                ((W i).toRec.q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ →
                  ρ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
                    ∀ d : ℝ,
                      ((W i).toRec.q : ℝ) - 4 ≤ d →
                        d ≤ 2 * (W i).toRec.q - ρ →
                          ∀ v τ : ℂ,
                            (W i).toRec.OnRay v d →
                              Tq (W i).toRec.q v τ →
                                ‖τ‖ ≤ η * ρ →
                                  ‖(W i).toRec.comp.b (ll (W i).toRec.q) v
                                        ((W i).toRec.z v
                                          ((W i).toRec.n *
                                            ((W i).toRec.q - ll (W i).toRec.q)))‖ ≤
                                    κ * ll (W i).toRec.q :=
  SibP.lemma_20_5_ray (Sib19.fam hC hS hE hX W) hL
    (Sib19.lemma_19_4 hC hS hSl hU hCc hI hE hX W hL) (hcrit_act hX W hC hS hE hL hcen)

/--
**[Jas26b, Lemma 20.6]** for the records of actual components, without the hypotheses `h194` and
`hcrit`.
-/
theorem lemma_20_6_act (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒)
    (hL : Lg (fun i => (W i).toRec) L)
    (hcen :
      ∃ B : ℝ,
        ∀ i,
          ∃ v τ : ℂ,
            Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ η > 0,
      η ≤ 1 / 1000 ∧
        ∃ C > 0,
          ∀ κ > 0,
            ∀ᶠ i in L,
              ∀ (m : ℕ) (ρ' ρ s₁ : ℝ) (v τ : ℝ → ℂ),
                1 ≤ m →
                  ((W i).toRec.q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' →
                    ρ' ≤ ρ →
                      ρ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
                        s₁ ≤ (W i).toRec.q - ρ →
                          ContinuousOn v (Icc (-ρ') s₁) →
                            (∀ t ∈ Icc (-ρ') s₁,
                                (W i).toRec.OnRay (v t) ((m + 1) * (W i).toRec.q + t) ∧
                                  Tq (W i).toRec.q (v t) (τ t) ∧ ‖τ t‖ ≤ η * ρ) →
                              ∀ t ∈ Icc (-ρ') s₁,
                                ‖pos (W i).toRec.comp (JJ (W i).toRec.q) (v t)
                                        ((W i).toRec.z (v t)
                                          ((W i).toRec.n *
                                            (m * (W i).toRec.q + JJ (W i).toRec.q)))‖ <
                                    1 / 50 ∧
                                  (t ≤ -4 →
                                      ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
                                                ((W i).toRec.z (v t)
                                                  ((W i).toRec.n *
                                                    (m * (W i).toRec.q +
                                                      JJ (W i).toRec.q))) -
                                              τ t -
                                            ⌈-t⌉₊‖ ≤
                                        C * ls (W i).toRec.q + 2) ∧
                                    (-4 ≤ t →
                                        ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
                                                ((W i).toRec.z (v t)
                                                  ((W i).toRec.n *
                                                    (m * (W i).toRec.q +
                                                      JJ (W i).toRec.q))) -
                                              τ t‖ ≤
                                          κ * ll (W i).toRec.q) ∧
                                      ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
                                                ((W i).toRec.z (v t)
                                                  ((W i).toRec.n *
                                                    (m * (W i).toRec.q +
                                                      JJ (W i).toRec.q))) -
                                              τ t‖ ≤
                                          2 * ρ' ∧
                                        |((W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
                                                  ((W i).toRec.z (v t)
                                                    ((W i).toRec.n *
                                                      (m * (W i).toRec.q +
                                                        JJ (W i).toRec.q))) -
                                                τ t).im| ≤
                                          ll (W i).toRec.q :=
  SibP.lemma_20_6 (Sib19.fam hC hS hE hX W) hL
    (Sib19.lemma_19_4 hC hS hSl hU hCc hI hE hX W hL) (hcrit_act hX W hC hS hE hL hcen)

end

end MLC.Sib20

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib20

end MLC.Sib20
