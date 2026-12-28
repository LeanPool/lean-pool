/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC
public import LeanPool.MandelbrotLocalConnectivity.TwA
public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.ArmWire
public import LeanPool.MandelbrotLocalConnectivity.McLC

/-!
# The dynamical input of the tower: bushes and flowers

`notes-review/Bounds-blueprint.md`, package A6d: the hypothesis structures `Bush`, `Flowers`, and
`Proj`, the output of A6e. Instances, which show that the fields do not contradict each other:

* `filled_self`: for a disk `U` and a full continuum `K ⊆ U`, `U` is the filled annular cover of
  `U ∖ K`.
* `bush_poly`: the level `j = 0`: `F = f_c`, `V = {G_c < 1}`, `𝔅 = K(f_c)`, for connected
  `K(f_c)`. This is also the instance that is used for `j = 0`.
* `flowers_model`: in it, the closed immediate basins of a superattracting cycle of primitive type
  satisfy `Flowers`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Fl
open MLC.Funnel MLC.CoverFacts MLC.Delay MLC.FinOrb
open MLC.Unif (Hull)

/-- The preimage of the ambient domain under the `k`-th iterate. -/
def Uk (F : ℂ → ℂ) (V : Set ℂ) (k : ℕ) : Set ℂ := F^[k] ⁻¹' V
/-- The preimage of the distinguished compact set under the `k`-th iterate. -/
def Kk (F : ℂ → ℂ) (𝔅 : Set ℂ) (k : ℕ) : Set ℂ := F^[k] ⁻¹' 𝔅
/-- The connected component containing the base point in the iterated preimage. -/
noncomputable def Yk (F : ℂ → ℂ) (𝔅 : Set ℂ) (b₀ : ℂ) (k : ℕ) : Set ℂ :=
  connectedComponentIn (F^[k] ⁻¹' 𝔅) b₀

/-- `F = f^{P_j}`, `𝔅 = 𝔅^j`, `b₀ ∈ B = Y_0`, `c₀` the critical point of `F` in `B` -/
structure Bush (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ c₀ : ℂ) : Prop where
  entire : Differentiable ℂ F
  isOpen : IsOpen V
  bdd : Bornology.IsBounded V
  conn : ∀ k, IsConnected (Uk F V k)
  pull : F ⁻¹' V ⊆ V
  cpt : IsCompact 𝔅
  sub : 𝔅 ⊆ F ⁻¹' V
  inv : MapsTo F 𝔅 𝔅
  fin : ∀ k, (connectedComponentIn (Kk F 𝔅 k) '' Kk F 𝔅 k).Finite
  full : ∀ k, ∀ x ∈ Kk F 𝔅 k, IsPreconnected (connectedComponentIn (Kk F 𝔅 k) x)ᶜ
  nontriv : ∀ k, ∀ x ∈ Kk F 𝔅 k, (connectedComponentIn (Kk F 𝔅 k) x).Nontrivial
  critv : ∀ z ∈ F ⁻¹' V, deriv F z = 0 → F z ∈ 𝔅
  mem : b₀ ∈ 𝔅
  binv : F b₀ ∈ Yk F 𝔅 b₀ 0
  c_mem : c₀ ∈ Yk F 𝔅 b₀ 0
  /-- (Y-a) -/
  img : ∀ k, F '' Yk F 𝔅 b₀ (k + 1) = Yk F 𝔅 b₀ k
  /-- (Y-b): `Y_{k+1}` contains no other component of `F^{-k}(𝔅)` -/
  step : ∀ k, Yk F 𝔅 b₀ (k + 1) ∩ Kk F 𝔅 k = Yk F 𝔅 b₀ k
  /-- (Y-c): degree two near `Y_{k+1}`, one critical point -/
  deg :
    ∀ k,
      ∃ N,
        IsOpen N ∧
          Yk F 𝔅 b₀ (k + 1) ⊆ N ∧
            (∀ w, {z ∈ N | F z = w}.encard ≤ 2) ∧ {z ∈ N | deriv F z = 0} = { c₀ }

/-- the flowers of level `n` in `B = Y_0`, numbered along the dynamics -/
structure Flowers (F : ℂ → ℂ) (B : Set ℂ) (c₀ : ℂ) (p : ℕ) [NeZero p] (C : ZMod p → Set ℂ) :
    Prop where
  two_le : 2 ≤ p
  cpt : ∀ i, IsCompact (C i)
  conn : ∀ i, IsConnected (C i)
  full : ∀ i, IsPreconnected (C i)ᶜ
  nontriv : ∀ i, (C i).Nontrivial
  disj : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  sub : ∀ i, C i ⊆ B
  cyc : ∀ i, F '' C i = C (i + 1)
  crit : c₀ ∈ C 0

/-- the projections of the tower to the plane of the dynamics -/
structure Proj (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ : ℂ) (U Y' : ℕ → Set ℂ)
    (pr fs is : ℕ → ℂ → ℂ) : Prop where
  cover : ∀ k, ∃ h P E, Filled (Uk F V k) (Kk F 𝔅 k) (Yk F 𝔅 b₀ k) h P (U k) (Y' k) (pr k) E
  pf : ∀ k, ∀ z ∈ U (k + 1), pr k (fs k z) = F (pr (k + 1) z)
  pi : ∀ k, ∀ z ∈ U (k + 1), pr k (is k z) = pr (k + 1) z

/-! ## Instances -/

/-- a disk is the filled annular cover of itself -/
theorem filled_self {U K : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    (hb : Bornology.IsBounded U) (hH : Hull U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hKc : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial) :
    ∃ h P, Filled U K K h P U K id P :=
  by
  obtain ⟨h, P, -, A⟩ :=
    Pw.exists_annular_family hU hc hb (ι := Unit) (K := fun _ => K) (fun _ => hK)
      (fun _ => hKc) (fun _ => hKf) (fun _ => hKn) (fun i j hij => absurd rfl hij)
      (fun _ => hKU) ()
  rw [iUnion_const] at A
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies U hU hc.isPreconnected
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)) hH a ha
  exact
    ⟨h, P,
      { k_cpt := hK, k_conn := hKc, k_full := hKf, k_nt := hKn, k_sub := Subset.rfl, ac := A
        disk :=
          ⟨ψ, a, h1, fun x hx y hy e => by rw [← h5 x hx, e, h5 y hy],
            Subset.antisymm (image_subset_iff.2 h2) fun z hz => ⟨χ z, h4 hz, h6 z hz⟩, h7⟩
        bdd := hb, sub := hKU, cpt := hK, conn := hKc, full := hKf,
        holo := differentiableOn_id, imm := fun z _ => by simp, maps := mapsTo_id _
        near := ⟨U, hU, hKU, Subset.rfl, injOn_id _⟩, img := image_id _,
        pre := inter_eq_right.2 hKU
        e_holo := A.diff, e_per := A.period,
        e_img := Subset.antisymm (image_subset_iff.2 A.maps) fun y hy => A.surj y hy
        e_inj := ann hU hc hb hH hKU hK hKc hKf hKn A, e_lift := fun z _ => rfl,
        e_low := A.low }⟩

section
variable {c : ℂ}

lemma KJ_full (c : ℂ) : IsPreconnected {z | Gr c z = 0}ᶜ :=
  by
  have hK := (McL.K_cpt c)
  refine PlaneArcs.conn_of_unbounded hK fun x hx hb => hx ?_
  have h1 : ∀ s : ℝ, Gr c x < (2 : ℝ) ^ (-s) := fun s =>
    by
    have hsub : {z | Gr c z = 0} ⊆ Om c s := fun z (hz : Gr c z = 0) => by
      rw [mem_Om, hz]
      positivity
    exact
      Om_hull c s _ hsub hK _ hK.isClosed.isOpen_compl.connectedComponentIn
        ⟨x, mem_connectedComponentIn hx⟩ hb (frontier_comp_subset hK.isClosed x)
        (subset_closure (mem_connectedComponentIn hx))
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Gr_nonneg c x)
  have h2 := h1 (-Real.logb 2 ε)
  rwa [neg_neg, Real.rpow_logb two_pos (by norm_num) hε, ← zero_add ε] at h2

lemma KJ_nontrivial (c : ℂ) : {z | Gr c z = 0}.Nontrivial :=
  by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 - 4 * c := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨z, hz, h0⟩ : ∃ z, f c z = z ∧ z ≠ 0 :=
    by
    by_cases h : (1 + s) / 2 = 0
    · refine ⟨(1 - s) / 2, by unfold f; linear_combination hs / 4, fun h' => ?_⟩
      have : (1 : ℂ) = 0 := by linear_combination h + h'
      exact one_ne_zero this
    · exact ⟨_, by unfold f; linear_combination hs / 4, h⟩
  have h1 : Gr c z = 0 :=
    ArmWire.Gr_zero_of_inv one_pos (isCompact_singleton (x := z))
      (by rintro w rfl; exact hz) z rfl
  have h2 : Gr c (-z) = 0 := by
    have h3 := FinOrb.Gr_f c (-z)
    have h4 := FinOrb.Gr_f c z
    rw [show f c (-z) = f c z by unfold f; ring] at h3
    linarith
  exact ⟨z, h1, -z, h2, fun h => h0 (by linear_combination h / 2)⟩

lemma Gr_iter (c : ℂ) (k : ℕ) (z : ℂ) : Gr c ((f c)^[k] z) = 2 ^ k * Gr c z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply, ih, FinOrb.Gr_f]; ring

lemma Kk_poly (c : ℂ) (k : ℕ) : Kk (f c) {z | Gr c z = 0} k = {z | Gr c z = 0} := by
  ext z; change Gr c _ = 0 ↔ Gr c z = 0; rw [Gr_iter]; simp

lemma Uk_poly (c : ℂ) (k : ℕ) : Uk (f c) (Om c 0) k = Om c k :=
  by
  ext z; change (f c)^[k] z ∈ Om c 0 ↔ z ∈ Om c k
  rw [mem_Om, mem_Om, Gr_iter, neg_zero, Real.rpow_zero, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, ← lt_div_iff₀' (by positivity), one_div]

lemma Yk_poly (h0 : Gr c 0 = 0) (k : ℕ) : Yk (f c) {z | Gr c z = 0} 0 k = {z | Gr c z = 0} := by
  have h1 : (f c)^[k] ⁻¹' {z | Gr c z = 0} = {z | Gr c z = 0} := Kk_poly c k
  rw [Yk, h1]; exact (McL.K_conn h0).connectedComponentIn h0

/-- **The level `j = 0`.** -/
theorem bush_poly (h0 : Gr c 0 = 0) : Bush (f c) (Om c 0) {z | Gr c z = 0} 0 0 :=
  by
  have hz : ∀ z, Gr c (f c z) = 0 ↔ Gr c z = 0 := fun z => by rw [FinOrb.Gr_f]; simp
  have hcc :
    ∀ x ∈ {z | Gr c z = 0}, connectedComponentIn {z | Gr c z = 0} x = {z | Gr c z = 0} :=
    fun x hx => (McL.K_conn h0).connectedComponentIn hx
  refine
    { entire := differentiable_f c, isOpen := isOpen_Om c 0, bdd := Om_bdd c 0,
      conn := fun k => ?_, pull := fun z hz' => ?_, cpt := McL.K_cpt c,
      sub := fun z hz' => ?_, inv := fun z hz' => (hz z).2 hz'
      fin := fun k => ?_, full := fun k x hx => ?_, nontriv := fun k x hx => ?_,
      critv := fun z _ h => ?_, mem := h0, binv := ?_, c_mem := ?_, img := fun k => ?_,
      step := fun k => ?_, deg := fun k => ?_ }
  · rw [Uk_poly]; exact ⟨⟨0, by rw [mem_Om, h0]; positivity⟩, Om_conn h0 k⟩
  · have h1 : f c z ∈ Om c 0 := hz'
    rw [mem_Om, FinOrb.Gr_f] at h1
    exact mem_Om.2 (lt_of_le_of_lt (by linarith [Gr_nonneg c z]) h1)
  · change f c z ∈ Om c 0; rw [mem_Om, (hz z).2 hz']; positivity
  · rw [Kk_poly];
    exact
      (finite_singleton {z | Gr c z = 0}).subset (by rintro _ ⟨x, hx, rfl⟩; exact hcc x hx)
  · rw [Kk_poly] at hx ⊢; rw [hcc x hx]; exact KJ_full c
  · rw [Kk_poly] at hx ⊢; rw [hcc x hx]; exact KJ_nontrivial c
  · have h1 : z = 0 := by rw [(hasDerivAt_f c z).deriv] at h; simpa using h
    rw [h1]; exact (hz 0).2 h0
  · rw [Yk_poly h0]; exact (hz 0).2 h0
  · rw [Yk_poly h0]; exact h0
  · rw [Yk_poly h0, Yk_poly h0]
    refine Subset.antisymm (image_subset_iff.2 fun z hz' => (hz z).2 hz') fun w hw => ?_
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = w - c := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have h1 : f c s = w := by unfold f; linear_combination hs
    exact ⟨s, (hz s).1 (h1 ▸ hw), h1⟩
  · rw [Yk_poly h0, Yk_poly h0, Kk_poly, inter_self]
  · refine ⟨univ, isOpen_univ, subset_univ _, fun w => ?_, ?_⟩
    · by_cases h : ∃ a, f c a = w
      · obtain ⟨a, rfl⟩ := h
        refine
          (encard_le_encard (fun z hz => ?_ : _ ⊆ ({a, -a} : Set ℂ))).trans
            ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
        have h1 : (z - a) * (z + a) = 0 := by
          have : f c z = f c a := hz.2
          unfold f at this
          linear_combination this
        rcases mul_eq_zero.1 h1 with h | h
        · exact .inl (by linear_combination h)
        · exact .inr (by rw [mem_singleton_iff]; linear_combination h)
      · push Not at h
        rw [show {z ∈ univ | f c z = w} = ∅ from
            eq_empty_of_forall_notMem fun z hz => h z hz.2];
        simp
    · ext z
      constructor
      · rintro ⟨-, h⟩; rw [(hasDerivAt_f c z).deriv] at h; simpa using h
      · rintro rfl; exact ⟨mem_univ _, by rw [(hasDerivAt_f c 0).deriv]; simp⟩
end

end MLC.Fl
