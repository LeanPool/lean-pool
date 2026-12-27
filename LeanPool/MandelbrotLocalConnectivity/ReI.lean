/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReH
public import LeanPool.MandelbrotLocalConnectivity.SdH

/-! # The end of Part B, IX: one constant for all pieces

* `Pce`: what a piece needs: the outer coordinate `χ₀` (large outside), the coordinates `χ i` of
  the holes, the paths `τ m` to the marks;
* `Pce.cts`, `Pce.pie`: the hypotheses of `pcEx2`, and after an affine map those of `pieceQc3`;
* `pce_map`: **the map between two pieces, with one constant**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Re
open MLC.PBw MLC.Cusp MLC.Rd MLC.Gehr
open MLC.ArmLoop (dd)

/-! ## 1. A disk without finitely many full continua -/

theorem conn_sdiffs {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {k : ℕ}
    {S : Fin k → Set ℂ}
    (h1 :
      ∀ i,
        IsCompact (S i) ∧
          IsConnected (S i) ∧ IsPreconnected (S i)ᶜ ∧ (S i).Nontrivial ∧ S i ⊆ O)
    (h2 : ∀ i j, i ≠ j → Disjoint (S i) (S j)) : IsPreconnected (O \ ⋃ i, S i) := by
  classical
  have key : ∀ s : Finset (Fin k), IsPreconnected (O \ ⋃ i ∈ s, S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | insert j s hj ih =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1 j
      obtain ⟨φ, Θ, X⟩ := extRiemann Sd.riemannMapping _ a1 a2 a3 a4
      have h3 :=
        CoverFacts.conn_sdiff X a1.isClosed
          (hO.sdiff (isClosed_biUnion_finset fun i _ => (h1 i).1.isClosed)) ih fun x hx =>
          ⟨a5 hx, fun h => by
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (h2 j i (by rintro rfl; exact hj hi)) hx hxi⟩
      convert h3 using 1
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff_left]
  simpa using key Finset.univ

/-- the disk of a coordinate -/
lemma cball_facts (χ : ℂ ≃ₜ ℂ) {s : ℝ} (hs : 0 < s) :
    IsCompact {z | ‖χ z‖ ≤ s} ∧
      IsConnected {z | ‖χ z‖ ≤ s} ∧
        IsPreconnected {z | ‖χ z‖ ≤ s}ᶜ ∧ {z | ‖χ z‖ ≤ s}.Nontrivial :=
  by
  have e : {z | ‖χ z‖ ≤ s} = χ.symm '' closedBall 0 s := by rw [χ.image_symm]; ext; simp
  have e' : {z | ‖χ z‖ ≤ s}ᶜ = χ.symm '' (closedBall 0 s)ᶜ := by
    rw [e, image_compl_eq χ.symm.bijective]
  rw [e', e]
  refine
    ⟨(isCompact_closedBall _ _).image χ.symm.continuous,
      (isConnected_closedBall hs.le).image _ χ.symm.continuous.continuousOn,
      (Sides.compl_closedBall 0 s).isPreconnected.image _ χ.symm.continuous.continuousOn,
      ?_⟩
  refine
    (nontrivial_of_mem_mem_ne (x := (0 : ℂ)) (y := (s : ℂ)) (by simp [hs.le])
          (by simp [abs_of_pos hs]) ?_).image
      χ.symm.injective
  exact_mod_cast hs.ne

/-- the inverse of a holomorphic homeomorphism -/
lemma hol_symm {χ : ℂ ≃ₜ ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : DifferentiableOn ℂ χ (χ ⁻¹' U)) : DifferentiableOn ℂ χ.symm U := fun w hw =>
  by
  have hV := hU.preimage χ.continuous
  have hz : χ.symm w ∈ χ ⁻¹' U := by simpa using hw
  have h1 := (h.differentiableAt (hV.mem_nhds hz)).hasDerivAt
  exact
    (HasDerivAt.of_local_left_inverse χ.symm.continuous.continuousAt h1
        (Koebe.deriv_ne_zero_of_injOn hV h χ.injective.injOn hz)
        (Eventually.of_forall fun y =>
          χ.apply_symm_apply y)).differentiableAt.differentiableWithinAt

/-! ## 2. Pieces -/

variable {k N : ℕ}

/--
**A piece.** `hm m` = the hole of the mark `m`. `C` = bound for the paths, `R` = normalization.
-/
structure Pce (hm : Fin N → Fin k) (r R C : ℝ) (O : Set ℂ) (a : Fin k → ℂ) (χ₀ : ℂ ≃ₜ ℂ)
    (χ : Fin k → ℂ ≃ₜ ℂ) (τ : Fin N → ℝ → ℂ) : Prop where
  qc₀ : QcH χ₀
  qc : ∀ i, QcH (χ i)
  zero : ∀ i, χ i (a i) = 0
  hol₀ : DifferentiableOn ℂ χ₀ {z | 1 / r < ‖χ₀ z‖ ∧ ‖χ₀ z‖ < r}
  hol : ∀ i, DifferentiableOn ℂ (χ i) {z | 1 / r < ‖χ i z‖ ∧ ‖χ i z‖ < r}
  disj : ∀ i j, i ≠ j → ∀ z, ‖χ i z‖ < r → r ≤ ‖χ j z‖
  disj₀ : ∀ i z, ‖χ i z‖ < r → ‖χ₀ z‖ ≤ 1 / r
  region : O = {z | ‖χ₀ z‖ < r ∧ ∀ i, 1 / r < ‖χ i z‖}
  size :
    ∃ (x : ℂ) (d : ℝ),
      0 < d ∧
        (∀ z, ‖χ₀ z‖ < r → ‖z - x‖ < R * d) ∧
          d / R ≤ diam {z | ‖χ₀ z‖ = 1} ∧ ∀ i, d / R ≤ diam {z | ‖χ i z‖ = 1}
  pth : ∀ m, Pth O (χ₀.symm 1) ((χ (hm m)).symm 1) (τ m)
  bdd : Bdd O (χ₀.symm 1) C univ τ

/-- the collars -/
def coll (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Fin (k + 1) → ℂ → ℂ :=
  Fin.cases (fun w => χ₀.symm (1 / w)) fun i => (χ i).symm

namespace Pce
variable {hm : Fin N → Fin k} {r R C : ℝ} {O : Set ℂ} {a : Fin k → ℂ} {χ₀ : ℂ ≃ₜ ℂ}
  {χ : Fin k → ℂ ≃ₜ ℂ} {τ : Fin N → ℝ → ℂ}

lemma cts (h : Pce hm r R C O a χ₀ χ τ) : Cts r O (coll χ₀ χ) a χ₀ χ :=
  ⟨h.qc₀, h.qc, h.zero, fun _ _ _ => rfl, fun _ _ _ _ => rfl, h.disj, h.disj₀, h.region⟩

lemma hd (h : Pce hm r R C O a χ₀ χ τ) (hr : 1 < r) :
    ∀ i, DifferentiableOn ℂ (coll χ₀ χ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r} :=
  by
  have r0 : 0 < r := by linarith
  have ho : IsOpen {w : ℂ | 1 / r < ‖w‖ ∧ ‖w‖ < r} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  refine Fin.cases ?_ fun i => hol_symm ho (h.hol i)
  refine
    (hol_symm ho h.hol₀).comp
      ((differentiableOn_const _).div differentiableOn_id fun w hw h0 => ?_) fun w hw => ?_
  · have h1 : 1 / r < ‖w‖ := hw.1
    rw [show w = 0 from h0, norm_zero] at h1
    exact absurd h1 (not_lt.2 (by positivity))
  · have h1 : 0 < ‖w‖ := (one_div_pos.2 r0).trans hw.1
    simp only [mem_ofPred_eq, norm_div, norm_one]
    refine ⟨one_div_lt_one_div_of_lt h1 hw.2, ?_⟩
    rw [div_lt_iff₀ h1]
    have := (div_lt_iff₀ r0).1 hw.1
    linarith

lemma conn (h : Pce hm r R C O a χ₀ χ τ) (hr : 1 < r) : IsPreconnected O :=
  by
  have r0 : 0 < r := by linarith
  have ir : 0 < 1 / r := by positivity
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  have e : O = {z | ‖χ₀ z‖ < r} \ ⋃ i, {z | ‖χ i z‖ ≤ 1 / r} := by
    rw [h.region]; ext z; simp [not_le]
  have e₀ : {z | ‖χ₀ z‖ < r} = χ₀.symm '' ball 0 r := by rw [χ₀.image_symm]; ext; simp
  rw [e]
  refine
    conn_sdiffs (isOpen_lt χ₀.continuous.norm continuous_const) ?_ (fun i => ?_)
      fun i j hij => disjoint_left.2 fun z hz hz' => ?_
  · rw [e₀];
    exact (convex_ball (0 : ℂ) r).isPreconnected.image _ χ₀.symm.continuous.continuousOn
  · obtain ⟨a1, a2, a3, a4⟩ := cball_facts (χ i) ir
    exact
      ⟨a1, a2, a3, a4, fun z hz =>
        (h.disj₀ i z (lt_of_le_of_lt hz (i1.trans hr))).trans_lt (i1.trans hr)⟩
  · have h1 := h.disj i j hij z (lt_of_le_of_lt hz (i1.trans hr))
    have h2 : ‖χ j z‖ ≤ 1 / r := hz'
    linarith

lemma coll_sphere (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) :
    coll χ₀ χ 0 '' sphere 0 1 = {z | ‖χ₀ z‖ = 1} ∧
      ∀ i : Fin k, coll χ₀ χ i.succ '' sphere 0 1 = {z | ‖χ i z‖ = 1} :=
  by
  constructor
  · ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      simp [coll, hw]
    · intro hz
      have hz : ‖χ₀ z‖ = 1 := hz
      exact ⟨1 / χ₀ z, by simp [hz], by simp [coll]⟩
  · intro i
    have : {z | ‖χ i z‖ = 1} = (χ i).symm '' sphere 0 1 := by rw [(χ i).image_symm]; ext; simp
    rw [this]; rfl

/-- the affine map that normalizes -/
def af (x : ℂ) (d : ℝ) (z : ℂ) : ℂ := -(x / d) + (1 / d : ℂ) * z
/-- its inverse -/
def ag (x : ℂ) (d : ℝ) (z : ℂ) : ℂ := x + (d : ℂ) * z

lemma ag_af {x : ℂ} {d : ℝ} (hd : 0 < d) (z : ℂ) : ag x d (af x d z) = z := by
  have : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  unfold ag af; field_simp; ring
lemma af_ag {x : ℂ} {d : ℝ} (hd : 0 < d) (z : ℂ) : af x d (ag x d z) = z := by
  have : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  unfold ag af; field_simp; ring
lemma af_norm {x : ℂ} {d : ℝ} (hd : 0 < d) (z : ℂ) : ‖af x d z‖ = ‖z - x‖ / d := by
  have : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have e : af x d z = (z - x) / d := by unfold af; field_simp; ring
  rw [e, norm_div, norm_real, Real.norm_of_nonneg hd.le]
lemma af_dist {x : ℂ} {d : ℝ} (hd : 0 < d) (z w : ℂ) :
    dist (af x d z) (af x d w) = dist z w / d :=
  by
  have e : af x d z - af x d w = (z - w) / d := by unfold af; ring
  rw [dist_eq_norm, e, norm_div, norm_real, Real.norm_of_nonneg hd.le, dist_eq_norm]
lemma af_inj {x : ℂ} {d : ℝ} (hd : 0 < d) : Function.Injective (af x d) := fun z w e => by
  rw [← ag_af hd z, e, ag_af hd]
lemma af_diff (x : ℂ) (d : ℝ) : Differentiable ℂ (af x d) := by unfold af; fun_prop
lemma ag_diff (x : ℂ) (d : ℝ) : Differentiable ℂ (ag x d) := by unfold ag; fun_prop

lemma af_diam {x : ℂ} {d : ℝ} (hd : 0 < d) (S : Set ℂ) : diam (af x d '' S) = diam S / d := by
  have h : ∀ z w, edist (af x d z) (af x d w) = ENNReal.ofReal (1 / d) * edist z w := fun z w => by
    rw [edist_dist, edist_dist, af_dist hd, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have h2 : Metric.ediam (af x d '' S) = ENNReal.ofReal (1 / d) * Metric.ediam S := by
    simp only [Metric.ediam, iSup_image, h, ENNReal.mul_iSup]
  rw [Metric.diam, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Metric.diam]; ring

/-- the affine map -/
def Af (x : ℂ) {d : ℝ} (hd : 0 < d) : ℂ ≃ₜ ℂ where
  toFun := af x d
  invFun := ag x d
  left_inv := ag_af hd
  right_inv := af_ag hd
  continuous_toFun := (af_diff x d).continuous
  continuous_invFun := (ag_diff x d).continuous

lemma cts_af {φ : Fin (k + 1) → ℂ → ℂ} (h : Cts r O φ a χ₀ χ) (x : ℂ) {d : ℝ} (hd : 0 < d) :
    Cts r (af x d '' O) (fun i w => af x d (φ i w)) (fun i => af x d (a i))
      ((Af x hd).symm.trans χ₀) fun i => (Af x hd).symm.trans (χ i) :=
  by
  have hq : QcH (Af x hd).symm :=
    by
    have h0 : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
    obtain ⟨K, hK⟩ := Str.geometric_mul h0
    refine ⟨K, ?_⟩
    have := TnE.geo_trans hK (x / d)
    convert this using 1
    funext z
    change x + (d : ℂ) * z = (d : ℂ) * (z + x / d)
    field_simp; ring
  have e : ∀ z, (Af x hd).symm (af x d z) = z := ag_af hd
  refine
    ⟨Qc.trans hq h.qc₀, fun i => Qc.trans hq (h.qc i), fun i => ?_, fun w h1 h2 => ?_,
      fun i w h1 h2 => ?_, fun i j hij z hz => h.disj i j hij _ hz, fun i z hz =>
      h.disj₀ i _ hz, ?_⟩
  · rw [Homeomorph.trans_apply, e, h.zero]
  · rw [h.outer w h1 h2]; rfl
  · rw [h.inner i w h1 h2]; rfl
  · rw [h.region]; ext z; constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_ofPred_eq, Homeomorph.trans_apply, e]; exact hz
    · intro hz; exact ⟨(Af x hd).symm z, hz, af_ag hd z⟩

/-- **a piece, normalized, satisfies `Pie`** -/
theorem pie (h : Pce hm r R C O a χ₀ χ τ) (hr : 1 < r) :
    ∃ (x : ℂ) (d : ℝ), 0 < d ∧ Pie r R (af x d '' O) fun i w => af x d (coll χ₀ χ i w) :=
  by
  obtain ⟨x, d, hd, s1, s2, s3⟩ := h.size
  have hO : (af x d '' O).Nonempty :=
    ⟨_,
      mem_image_of_mem _
        (h.cts.sub' hr 0 (mem_image_of_mem _ (x := (1 : ℂ)) (by
              simp only [mem_ofPred_eq, norm_one]
              exact ⟨by rw [div_lt_one (by linarith)]; exact hr, hr⟩)))⟩
  refine
    ⟨x, d, hd,
      (cts_af h.cts x hd).pie hr
        ⟨hO, (h.conn hr).image _ (af_diff x d).continuous.continuousOn⟩ ?_
        (fun i => (af_diff x d).comp_differentiableOn (h.hd hr i)) fun i => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [h.region] at hz
    rw [mem_ball_zero_iff, af_norm hd, div_lt_iff₀ hd]; exact s1 z hz.1
  · have e :
      (fun w => af x d (coll χ₀ χ i w)) '' sphere 0 1 =
        af x d '' (coll χ₀ χ i '' sphere 0 1) :=
      by rw [image_image]
    rw [e, af_diam hd, le_div_iff₀ hd, one_div, inv_mul_eq_div]
    obtain ⟨c1, c2⟩ := coll_sphere χ₀ χ
    revert i
    refine Fin.cases (fun _ => by rw [c1]; exact s2) fun i _ => by rw [c2]; exact s3 i

end Pce

/-! ## 3. The map between two pieces -/

lemma mqc_af (x : ℂ) {d : ℝ} (hd : 0 < d) {U : Set ℂ} (hU : IsOpen U) :
    MQc U (Pce.af x d) 2 :=
  Str.of_hol hU (Pce.af_diff x d).differentiableOn (Pce.af_inj hd).injOn
lemma mqc_ag (x : ℂ) {d : ℝ} (hd : 0 < d) {U : Set ℂ} (hU : IsOpen U) :
    MQc U (Pce.ag x d) 2 :=
  Str.of_hol hU (Pce.ag_diff x d).differentiableOn fun z _ w _ e => by
    rw [← Pce.af_ag hd (x := x) z, e, Pce.af_ag hd]

lemma univ_af {O : Set ℂ} {p : ℂ → ℂ} (h : Univ O p) (x : ℂ) {d : ℝ} (hd : 0 < d) :
    Univ (Pce.af x d '' O) (fun z => Pce.af x d (p z)) :=
  univ_aff h _ (one_div_ne_zero (ofReal_ne_zero.2 hd.ne'))

/-- **The map between two pieces**, with a constant that depends on the bounds only. The
hypotheses on `F` are those of `pcEx2`. -/
theorem pce_map (k₀ N₀ : ℕ) (r R C : ℝ) (hr : 1 < r) : ∃ K₁ : ℝ, ∀ k ≤ k₀, ∀ N ≤ N₀,
    ∀ (hm : Fin N → Fin k) (bs : Fin k → Fin N), (∀ i, hm (bs i) = i) → ∀ (O O' : Set ℂ)
    (a a' : Fin k → ℂ) (χ₀ χ₀' : ℂ ≃ₜ ℂ) (χ χ' : Fin k → ℂ ≃ₜ ℂ) (τ τ' : Fin N → ℝ → ℂ),
    Pce hm r R C O a χ₀ χ τ → Pce hm r R C O' a' χ₀' χ' τ' → ∀ (B B' : Set ℂ) (p p' : ℂ → ℂ)
        (F : ℂ ≃ₜ ℂ) (T : ℂ → ℂ) (o s : ℂ) (ω ω' : ℝ → ℂ),
    Cv B (range a)ᶜ p → Cv B' (range a')ᶜ p' → Lft B B' p p' F T → s ∈ B → p s = o → QcH F → (∀ i,
        F (a i) = a' i) → (∀ z, ‖χ₀ o‖ ≤ ‖χ₀ z‖ → 1 / r < ‖χ₀' (F z)‖) →
    Pth {z | 1 / r < ‖χ₀ z‖} o (χ₀.symm 1) ω → Pth {z | 1 / r < ‖χ₀' z‖} (F o) (χ₀'.symm 1) ω' →
    (∀ i, ∃ (α α' : ℝ → ℂ) (x e x' e' : ℂ), En B p (cat ω (τ (bs i))) s e ∧ En B p α x e ∧ En B'
        p' (cat ω' (τ' (bs i))) (T s) e' ∧ En B' p' α' x' e' ∧ T x = x' ∧ Lnd (range a')ᶜ (F ∘ cat
        α (rad (χ i))) (cat α' (rad (χ' i)))) →
    (∀ m, ∃ z e z' e' : ℂ, En B p (cat ω (τ m)) s e ∧ En B p (cat ω (τ (bs (hm m))))
        z e ∧ En B' p' (cat ω' (τ' m)) (T s) e' ∧ En B' p' (cat ω' (τ' (bs (hm m)))) z' e' ∧ T z =
        z') →
    ∃ H : ℂ → ℂ, MQc O H K₁ ∧ InjOn H O ∧ H '' O = O' ∧ (∀ z, 1 ≤ ‖χ₀ z‖ → ‖χ₀ z‖ < r → H z =
        χ₀'.symm (χ₀ z)) ∧ (∀ i z, 1 / r < ‖χ i z‖ → ‖χ i z‖ ≤ 1 → H z = (χ' i).symm (χ i z))
        ∧ ∀ m, Lnd O' (H ∘ τ m) (τ' m) := by
  obtain ⟨K, hK⟩ := pieceQc3 k₀ N₀ r R C hr
  obtain ⟨K₁, hK₁⟩ := Pb.comp_unif K 2
  obtain ⟨K₂, hK₂⟩ := Pb.comp_unif 2 K₁
  refine ⟨K₂, fun k hk N hN hm bs hb O O' a a' χ₀ χ₀' χ χ' τ τ' P P' B B' p p' F T o s ω ω' h h'
      hT hsB hso hF hFa hout hω hω' hbase hloop => ?_⟩
  have r0 : 0 < r := by linarith
  have ir1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  have c1 : coll χ₀ χ 0 1 = χ₀.symm 1 := by simp [coll]
  have c1' : coll χ₀' χ' 0 1 = χ₀'.symm 1 := by simp [coll]
  obtain ⟨q, q1, q2, q3⟩ := P.bdd
  obtain ⟨q', q1', q2', q3'⟩ := P'.bdd
  choose l l1 l2 l3 using fun m => q3 m (mem_univ m)
  choose l' l1' l2' l3' using fun m => q3' m (mem_univ m)
  have hO := P.cts.opn
  have hO' := P'.cts.opn
  obtain ⟨H₀, K₀, e1, e2⟩ := pcEx2 hm bs hb h h' hT hsB hso hr P.cts P'.cts q1 q1' (by rw [q2,
      c1]) (by rw [q2', c1']) hF hFa hout (by rw [c1]; exact hω) (by rw [c1']; exact hω')
    (fun m => ⟨by rw [c1]; exact P.pth m, by rw [c1']; exact P'.pth m⟩) (u := fun m => l m 1)
        (v := fun m => l' m 1)
    (fun m => ⟨⟨l m, ⟨(l1 m).1, fun t ht => ⟨(l1 m).2.1 ht, l2 m t ht⟩⟩, (l1 m).2.2.1, rfl⟩,
        ⟨l' m, ⟨(l1' m).1, fun t ht => ⟨(l1' m).2.1 ht, l2' m t ht⟩⟩, (l1' m).2.2.1, rfl⟩⟩)
        hbase hloop
  obtain ⟨x, d, hd, pi⟩ := P.pie hr
  obtain ⟨x', d', hd', pi'⟩ := P'.pie hr
  have oA : IsOpen (Pce.af x d '' O) := pi.opn.1
  have mg : MapsTo (Pce.ag x d) (Pce.af x d '' O) O :=
    by rintro _ ⟨z, hz, rfl⟩; rw [Pce.ag_af hd]; exact hz
  have mg' : MapsTo (Pce.ag x' d') (Pce.af x' d' '' O') O' :=
    by rintro _ ⟨z, hz, rfl⟩; rw [Pce.ag_af hd']; exact hz
  -- the normalized pair
  have pr : Pair2 (fun m => (hm m).succ) r R C (Pce.af x d '' O) (Pce.af x' d' '' O')
      (fun i w => Pce.af x d (coll χ₀ χ i w)) (fun i w => Pce.af x' d' (coll χ₀' χ' i w))
      (fun z => Pce.af x d (q z)) (fun z => Pce.af x' d' (q' z)) (fun m => l m 1)
      (fun m => l' m 1) := by
    refine ⟨pi, pi', univ_af q1 x hd, univ_af q1' x' hd', by simp only [q2, c1], by simp only
        [q2', c1'], fun m => ⟨?_, ?_, mem_ball_zero_iff.1 ((l1 m).2.1 i1), mem_ball_zero_iff.1
        ((l1' m).2.1 i1), l3 m, l3' m⟩⟩
    · simp only [l2 m 1 i1, (P.pth m).2.2.2]; rfl
    · simp only [l2' m 1 i1, (P'.pth m).2.2.2]; rfl
  obtain ⟨H₁, e3, e4, e5, e6, S, s1, s2, s3, s4, s5⟩ := hK k hk N hN _ _ _ _ _ _ _ _ _ pr ⟨fun z
      => Pce.af x' d' (H₀ (Pce.ag x d z)), by
    obtain ⟨S₁, hS₁⟩ := Pb.comp_unif K₀ 2
    obtain ⟨S₂, hS₂⟩ := Pb.comp_unif 2 S₁
    obtain ⟨a1, a2, a3, S, a4, a5, a6, a7, a8⟩ := e2
    refine ⟨S₂, hS₂ _ _ _ _ (mqc_af x' hd' isOpen_univ) (hS₁ _ _ _ _ e1 (mqc_ag x hd oA) mg)
        (mapsTo_univ _ _), fun z hz w hw e => ?_, ?_, fun i w b1 b2 => ?_, S, a4, a5,
        fun z hz => ?_, a7, a8⟩
    · have := a1 (mg hz) (mg hw) (Pce.af_inj hd' e)
      rw [← Pce.af_ag hd (x := x) z, this, Pce.af_ag hd]
    · rw [← a2, image_image, image_image]; simp only [Pce.ag_af hd]
    · simp only [Pce.ag_af hd, a3 i w b1 b2]
    · simp only [Pce.ag_af hd, a6 z hz]⟩
  have key : ∀ z ∈ O, Pce.ag x' d' (H₁ (Pce.af x d z)) ∈ O' := fun z hz => mg' (by
      rw [← e5]; exact mem_image_of_mem _ (mem_image_of_mem _ hz))
  refine ⟨fun z => Pce.ag x' d' (H₁ (Pce.af x d z)), hK₂ _ _ _ _ (mqc_ag x' hd' isOpen_univ)
      (hK₁ _ _ _ _ e3 (mqc_af x hd hO) (mapsTo_image _ _)) (mapsTo_univ _ _), fun z hz w hw e =>
      ?_, ?_, fun z b1 b2 => ?_, fun i z b1 b2 => ?_, fun m => ?_⟩
  · have e : Pce.ag x' d' (H₁ (Pce.af x d z)) = Pce.ag x' d' (H₁ (Pce.af x d w)) := e
    have e' : H₁ (Pce.af x d z) = H₁ (Pce.af x d w) := by rw [← Pce.af_ag hd' (x := x') (H₁ _), e,
        Pce.af_ag hd']
    exact Pce.af_inj hd (e4 (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) e')
  · have : (fun z => Pce.ag x' d' (H₁ (Pce.af x d z))) '' O = Pce.ag x' d' '' (H₁ '' (Pce.af x d
      '' O)) := by simp only [image_image]
    rw [this, e5, image_image]; simp only [Pce.ag_af hd', image_id']
  · have h1 : 0 < ‖χ₀ z‖ := by linarith
    have := e6 0 (1 / χ₀ z) (by rw [norm_div, norm_one]; exact one_div_lt_one_div_of_lt h1 b2)
        (by rw [norm_div, norm_one, div_le_one h1]; exact b1)
    simp only [coll, Fin.cases_zero, one_div_one_div, Homeomorph.symm_apply_apply] at this
    simp only [this, Pce.ag_af hd']
  · have := e6 i.succ (χ i z) b1 b2
    simp only [coll, Fin.cases_succ, Homeomorph.symm_apply_apply] at this
    simp only [this, Pce.ag_af hd']
  · have hL : Lft (ball 0 1) (ball 0 1) q q' (fun z => Pce.ag x' d' (H₁ (Pce.af x d z))) S := ⟨s1,
      s2, fun u hu => by
      have := s3 u (mem_ball_zero_iff.1 hu)
      simp only at this ⊢
      rw [← this, Pce.ag_af hd']⟩
    have E1 : En (ball 0 1) q (τ m) 0 (l m 1) := ⟨l m, ⟨(l1 m).1, fun t ht => ⟨(l1 m).2.1 ht,
        l2 m t ht⟩⟩, (l1 m).2.2.1, rfl⟩
    have E2 : En (ball 0 1) q' (τ' m) 0 (l' m 1) := ⟨l' m, ⟨(l1' m).1, fun t ht => ⟨(l1' m).2.1
        ht, l2' m t ht⟩⟩, (l1' m).2.2.1, rfl⟩
    have E3 := E1.map hL
    rw [s4, s5 m] at E3
    exact E3.toLnd (cv_univ q1') E2

end MLC.Re
