/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrE
public import LeanPool.MandelbrotLocalConnectivity.TnID
public import LeanPool.MandelbrotLocalConnectivity.TnLA
public import LeanPool.MandelbrotLocalConnectivity.TrA
public import LeanPool.MandelbrotLocalConnectivity.TrC

/-! # From `d` to `τ(d)`, VII: the tuned pair separates the images

Paper proof: `notes-review/Trans-proof.md`, Proposition 6.
* `meets_ray`, `single`, `two_sides`: the complement of one ray is connected; the complement of a
  pair has two components;
* `tune_per`: tuning of a periodic ray (from `TnI.tune_seq`) for the map `τ`;
* **`sides`**: `x` is between the rays `S 1 0 1 a`, `S 1 0 1 b` at `v` iff `τ(x)` is between the
  rays `S n A B a`, `S n A B b` at `τ(v)`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS MLC.TnI MLC.TnL
open MLC.ParamFacts (WP)
open MLC.Tun (Po Co HRes Tuned q4)
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi Rb Yb)

variable {n A B μ : ℕ} {t t' φ θ₁ θ₂ : ℝ} {a b : ℕ → ℕ} {v x y p : ℂ}

lemma cut_M (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v) (hx : x ∈ M)
    (hxv : x ≠ v) : x ∉ cut Phi θ₁ θ₂ v := fun h =>
  hxv
    (by
      have h1 : x ∈ M ∩ cut Phi θ₁ θ₂ v := ⟨hx, h⟩
      rwa [(line_cut itf.ext hv l1 l2).2] at h1)

/-- every component of the complement of the pair contains a point of a parameter ray -/
lemma meets_ray (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v)
    (hx : x ∉ cut Phi θ₁ θ₂ v) :
    ∃ ψ g, 0 < g ∧ rayG Phi ψ g ∈ connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ x :=
  by
  by_contra! hcon
  have hcl := isClosed_cut itf.ext l1 l2
  set O := connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ x with hO
  have ho : IsOpen O := hcl.isOpen_compl.connectedComponentIn
  have hOM : O ⊆ M := fun y hy => by
    by_contra h
    obtain ⟨ψ, g, hg, rfl⟩ := WakeD.exists_param itf.ext h
    exact hcon ψ g hg hy
  refine
    Tn.no_finite ho (isCompact_M.isBounded.subset hOM) ⟨x, mem_connectedComponentIn hx⟩
      (finite_singleton v) fun y hy => ?_
  have h1 : y ∈ cut Phi θ₁ θ₂ v := Near.frontier_comp hcl x hy
  have h2 : y ∈ M ∩ cut Phi θ₁ θ₂ v :=
    ⟨closure_minimal hOM isClosed_M (frontier_subset_closure hy), h1⟩
  rwa [(line_cut itf.ext hv l1 l2).2] at h2

/-- a ray in the complement, with its angle in a period -/
lemma meets_ray' (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v)
    (hx : x ∉ cut Phi θ₁ θ₂ v) :
    ∃ ψ ∈ Ioo θ₁ (θ₁ + 1),
      ∃ g, 0 < g ∧ ψ ≠ θ₂ ∧ rayG Phi ψ g ∈ connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ x :=
  by
  obtain ⟨ψ, g, hg, h⟩ := meets_ray hv l1 l2 hx
  have E := WakeD.param_ex itf.ext
  have e : rayG Phi ψ g = rayG Phi (θ₁ + Int.fract (ψ - θ₁)) g := by
    rw [← E.add (θ₁ + Int.fract (ψ - θ₁)) ⌊ψ - θ₁⌋ hg, add_assoc, Int.fract_add_floor];
    congr 1; ring
  rw [e] at h
  have h2 : rayG Phi (θ₁ + Int.fract (ψ - θ₁)) g ∉ cut Phi θ₁ θ₂ v :=
    connectedComponentIn_subset _ _ h
  refine
    ⟨_, ⟨?_, by linarith [Int.fract_lt_one (ψ - θ₁)]⟩, g, hg, fun e =>
      h2 (by rw [e]; exact Or.inl (Or.inr ⟨g, hg, rfl⟩)), h⟩
  refine
    lt_of_le_of_ne (by linarith [Int.fract_nonneg (ψ - θ₁)]) fun e =>
      h2 (by rw [← e]; exact Or.inl (Or.inl ⟨g, hg, rfl⟩))

/-- the rays with angles in an interval that avoids the pair are in one component -/
lemma box (hv : v ∈ M) {s s' : ℝ} (h0 : θ₁ ≤ s) (h1 : s' ≤ θ₁ + 1)
    (h2 : ∀ ψ ∈ Ioo s s', ψ ≠ θ₂) (h3 : θ₁ ≤ θ₂) (h4 : θ₂ < θ₁ + 1) {ψ ψ' g g' : ℝ}
    (hψ : ψ ∈ Ioo s s') (hψ' : ψ' ∈ Ioo s s') (hg : 0 < g) (hg' : 0 < g') :
    rayG Phi ψ' g' ∈ connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ (rayG Phi ψ g) :=
  by
  have E := WakeD.param_ex itf.ext
  have hc : IsPreconnected ((fun q : ℝ × ℝ => rayG Phi q.1 q.2) '' (Ioo s s' ×ˢ Ioi 0)) :=
    E.pre (isPreconnected_Ioo.prod isPreconnected_Ioi) (prod_mono_left (subset_univ _))
  refine
    hc.subset_connectedComponentIn ⟨(ψ, g), ⟨hψ, hg⟩, rfl⟩ ?_ ⟨(ψ', g'), ⟨hψ', hg'⟩, rfl⟩
  have hno : ∀ {x x' : ℝ}, x < x' → x' < x + 1 → ∀ m : ℤ, x' ≠ x + m :=
    fun {x x'} h h' m e => by
    have h3 : (0 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have h3 : 0 < m := by exact_mod_cast h3
    have h4 : m < 1 := by exact_mod_cast h4
    omega
  rintro _ ⟨⟨ρ, u⟩, ⟨hρ, hu⟩, rfl⟩ h
  have hu : 0 < u := hu
  have a1 := hρ.1; have a2 := hρ.2
  dsimp only at a1 a2 h
  rcases h with (⟨w, hw, e⟩ | ⟨w, hw, e⟩) | h
  · obtain ⟨-, m, hm⟩ := (E.inj _ _ _ _ hw hu).1 e
    exact hno (by linarith) (by linarith) m hm
  · obtain ⟨-, m, hm⟩ := (E.inj _ _ _ _ hw hu).1 e
    rcases lt_or_gt_of_ne (h2 ρ hρ) with h | h
    · exact hno h (by linarith) (-m) (by push_cast; linarith)
    · exact hno h (by linarith) m hm
  · exact Crossing.rayG_notMem itf.ext ρ hu ((show rayG Phi ρ u = v from h) ▸ hv)

/-- **One ray does not separate.** -/
theorem single (hv : v ∈ M) (l1 : PLands Phi φ v) (hx : x ∉ cut Phi φ φ v)
    (hy : y ∉ cut Phi φ φ v) : y ∈ connectedComponentIn (cut Phi φ φ v)ᶜ x :=
  by
  obtain ⟨ψ, h1, g, hg, -, h2⟩ := meets_ray' hv l1 l1 hx
  obtain ⟨ψ', h1', g', hg', -, h2'⟩ := meets_ray' hv l1 l1 hy
  have h3 :=
    box hv (s := φ) (s' := φ + 1) le_rfl le_rfl (fun ψ hψ => hψ.1.ne') le_rfl (by linarith)
      h1 h1' hg hg'
  rw [← connectedComponentIn_eq h2] at h3
  exact comp_eq h3 h2'

/-- **A pair has two sides.** -/
theorem two_sides (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v) (h12 : θ₁ < θ₂)
    (h1 : θ₂ < θ₁ + 1) (hx : x ∉ cut Phi θ₁ θ₂ v) (hy : y ∉ cut Phi θ₁ θ₂ v)
    (hx' : x ∉ WP Phi θ₁ θ₂ v) (hy' : y ∉ WP Phi θ₁ θ₂ v) :
    y ∈ connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ x :=
  by
  have key :
    ∀ {x},
      x ∉ cut Phi θ₁ θ₂ v →
        x ∉ WP Phi θ₁ θ₂ v →
          ∃ ψ ∈ Ioo θ₂ (θ₁ + 1),
            ∃ g, 0 < g ∧ rayG Phi ψ g ∈ connectedComponentIn (cut Phi θ₁ θ₂ v)ᶜ x :=
    fun {x} hx hxw =>
    by
    obtain ⟨ψ, h3, g, hg, hne, h4⟩ := meets_ray' hv l1 l2 hx
    rcases lt_or_gt_of_ne hne with h | h
    · refine absurd ?_ hxw
      have h5 := MilS.ray_WP itf.ext hv h12 h1 ⟨h3.1, h⟩ hg
      exact comp_eq h5 h4
    · exact ⟨ψ, ⟨h, h3.2⟩, g, hg, h4⟩
  obtain ⟨ψ, h3, g, hg, h4⟩ := key hx hx'
  obtain ⟨ψ', h3', g', hg', h4'⟩ := key hy hy'
  have h5 :=
    box hv (s := θ₂) (s' := θ₁ + 1) h12.le le_rfl (fun ψ hψ => hψ.1.ne') h12.le h1 h3 h3' hg
      hg'
  rw [← connectedComponentIn_eq h4] at h5
  exact comp_eq h5 h4'

/-- a point off the pair is on the same side as its neighbors -/
lemma side_near (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v) (hx : x ∉ cut Phi θ₁ θ₂ v) :
    ∀ᶠ y in 𝓝 x, (y ∈ WP Phi θ₁ θ₂ v ↔ x ∈ WP Phi θ₁ θ₂ v) :=
  by
  filter_upwards [(isClosed_cut itf.ext l1 l2).isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hx)] with
    y hy
  constructor
  · intro h
    exact comp_eq h hy
  · intro h
    rw [WP, connectedComponentIn_eq h]; exact hy

/-- the side of a landing point is given by the angle -/
theorem side_ray (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v) (h0 : 0 ≤ θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hp : p ∈ M) (hpv : p ≠ v) (hl : PLands Phi φ p)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) : p ∈ WP Phi θ₁ θ₂ v ↔ φ ∈ Ioo θ₁ θ₂ :=
  by
  obtain ⟨g, hg, hg0⟩ :=
    ((hl.eventually (side_near l1 l2 (cut_M hv l1 l2 hp hpv))).and
        self_mem_nhdsWithin).exists
  have hg0 : 0 < g := hg0
  rw [← hg]
  exact
    ⟨arc_of_WP hv l1 l2 h0 h12 h1 hφ0 hφ1 hg0, fun h =>
      MilS.ray_WP itf.ext hv h12 (by linarith) h hg0⟩

lemma quarter_land : PLands Phi 0 (1 / 4) := by
  obtain ⟨r, -, h, -⟩ := DynR.param_lands itf.ext itf.boe itf.dh one_pos (θ := 0) ⟨0, by simp⟩
  have e := land_quarter (θ := 0) ⟨0, by simp⟩ h
  rwa [e] at h

lemma Pre.unit {M m : ℕ} (h : Pre a M m) : 0 < S 1 0 1 a ∧ S 1 0 1 a < 1 := by
  have h0 := h.tail 0; rw [sh_zero] at h0
  exact ⟨S_gt ends01 h0.2, S_lt ends01 h0.1⟩

lemma Pre.arc (E : Ends n A B t t') {M m : ℕ} (h : Pre a M m) : t < S n A B a ∧ S n A B a < t' := by
  have h0 := h.tail 0; rw [sh_zero] at h0
  exact ⟨S_gt E h0.2, S_lt E h0.1⟩

variable {r : ℂ} {τ : M → M}

lemma tau_ne (H : Tuned n t t' r τ) {y : M} (hy : y ≠ q4) : ((τ y : M) : ℂ) ≠ r := fun e =>
  hy (H.inj (Subtype.ext (e.trans H.root.symm)))

lemma tau_mem (H : Tuned n t t' r τ) (y : M) : ((τ y : M) : ℂ) ∈ Co n t t' r :=
  H.img ▸ ⟨_, ⟨y, rfl⟩, rfl⟩

/-- **Tuning of a periodic ray**, for the map `τ` -/
theorem tune_per (P : Po n t t' r) (E : Ends n A B t t') (H : Tuned n t t' r τ)
    (ha : Dg a μ) (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1) {p : M}
    (hl : PLands Phi (S 1 0 1 a) p) : PLands Phi (S n A B a) (τ p : M) :=
  by
  obtain ⟨c, hc, hcr, l1, y₁, hy, l2⟩ := tune_seq P E ha h0 h1
  rw [S_dg one_pos ha] at hl
  obtain rfl : y₁ = p := Subtype.ext (tendsto_nhds_unique l2 hl)
  rw [← H.img] at hc
  obtain ⟨_, ⟨y, rfl⟩, e⟩ := hc
  have hy4 : y ≠ q4 := fun h => hcr (by rw [← e, h]; exact H.root)
  have h3 := H.cls y (Or.inl hy4)
  rw [e] at h3
  rw [Tun.hres_unique E.hn hy h3, e, S_dg E.hn ha]; exact l1

/-- a parabolic parameter and its image land rays with the same digits -/
lemma par_digits (P : Po n t t' r) (E : Ends n A B t t') (H : Tuned n t t' r τ) {p : M}
    (hp : (p : ℂ) ∈ Par) (h4 : (p : ℂ) ≠ 1 / 4) :
    ∃ a N, Pre a 0 N ∧ PLands Phi (S 1 0 1 a) p ∧ PLands Phi (S n A B a) (τ p : M) :=
  by
  obtain ⟨N, hN, hr⟩ := hp
  obtain ⟨θ, hθ, -, -, -, hl, -⟩ := itf.two_rays hN hr h4
  obtain ⟨a, ha, e, h0, h1⟩ := bin' hN hθ.1 hθ.2.1 hθ.2.2
  have hl' : PLands Phi (S 1 0 1 a) p := by rw [S_dg one_pos ha, ← e]; exact hl
  exact ⟨a, N, Pre.of ha h0 h1, hl', tune_per P E H ha h0 h1 hl'⟩

/-- **The sides correspond.** -/
theorem sides (P : Po n t t' r) (E : Ends n A B t t') (H : Tuned n t t' r τ) {M₁ m₁ M₂ m₂ : ℕ}
    (ha : Pre a M₁ m₁) (hb : Pre b M₂ m₂) {v : M} (l1 : PLands Phi (S 1 0 1 a) v)
    (l2 : PLands Phi (S 1 0 1 b) v)
    (l1' : PLands Phi (S n A B a) (τ v : M)) (l2' : PLands Phi (S n A B b) (τ v : M))
        (hab : S 1 0 1 a < S 1 0 1 b) {x : M} (hx : x ≠ v) :
    ((x : ℂ) ∈ WP Phi (S 1 0 1 a) (S 1 0 1 b) v ↔ ((τ x : M) : ℂ) ∈ WP Phi (S n A B a) (S n A B b)
        (τ v : M)) := by
  have hab' := ha.mono E hb hab
  have a1 := ha.unit; have b1 := hb.unit; have a2 := ha.arc E; have b2 := hb.arc E
  have p1 := P.pos; have p3 := P.lt_one
  have hne : ∀ {x : M}, x ≠ v → (x : ℂ) ≠ v := fun h e => h (Subtype.ext e)
  have hne' : ∀ {x : M}, x ≠ v → ((τ x : M) : ℂ) ≠ (τ v : M) := fun h e => h (H.inj (Subtype.ext e))
  let D : M → Prop := fun x => ((x : ℂ) ∈ WP Phi (S 1 0 1 a) (S 1 0 1 b) v ↔ ((τ x : M) : ℂ)
      ∈ WP Phi (S n A B a) (S n A B b) (τ v : M))
  -- parabolic parameters
  have hpar : ∀ x : M, x ≠ v → (x : ℂ) ∈ Par → D x := fun x hxv hxp => by
    by_cases h4 : (x : ℂ) = 1 / 4
    · have e : x = q4 := Subtype.ext h4
      have g1 := side_ray v.property l1 l2 a1.1.le hab b1.2 x.property (hne hxv) (φ :=
          0) (by rw [h4]; exact
          quarter_land) le_rfl one_pos
      have g2 := side_ray (τ v).property l1' l2' (by linarith) hab' (by linarith) (τ x).property
          (hne' hxv)
          (φ := t) (by rw [e, H.root]; exact P.lands) p1.le (by linarith [P.lt])
      change _ ↔ _
      rw [g1, g2]
      exact ⟨fun h => absurd h.1 a1.1.not_gt, fun h => absurd h.1 a2.1.not_gt⟩
    · obtain ⟨c, N, hc, lc, lc'⟩ := par_digits P E H hxp h4
      have c1 := hc.unit; have c2 := hc.arc E
      have g1 := side_ray v.property l1 l2 a1.1.le hab b1.2 x.property (hne hxv) lc c1.1.le c1.2
      have g2 := side_ray (τ v).property l1' l2' (by linarith) hab' (by linarith) (τ x).property
          (hne' hxv)
          lc' (by linarith) (by linarith)
      change _ ↔ _
      rw [g1, g2]
      have n1 : S 1 0 1 a ≠ S 1 0 1 c := fun e => hne hxv (tendsto_nhds_unique lc (e ▸ l1))
      have n2 : S 1 0 1 b ≠ S 1 0 1 c := fun e => hne hxv (tendsto_nhds_unique lc (e ▸ l2))
      refine ⟨fun h => ⟨ha.mono E hc h.1, hc.mono E hb h.2⟩, fun h => ⟨?_, ?_⟩⟩
      · exact (lt_or_gt_of_ne n1).resolve_right fun h2 => lt_asymm h.1 (hc.mono E ha h2)
      · exact (lt_or_gt_of_ne n2).resolve_left fun h2 => lt_asymm h.2 (hb.mono E hc h2)
  -- the statement is locally constant
  have hloc : ∀ x : M, x ≠ v → ∀ᶠ y in 𝓝 x, y ≠ v ∧ (D y ↔ D x) := fun x hxv => by
    have g1 := continuous_subtypeVal.continuousAt.eventually (side_near l1 l2
        (cut_M v.property l1 l2
        x.property (hne hxv)))
    have g2 := (continuous_subtypeVal.comp H.cont).continuousAt.eventually (side_near l1' l2'
        (cut_M (τ v).property l1' l2' (τ x).property (hne' hxv)))
    filter_upwards [g1, g2, isOpen_ne.mem_nhds hxv] with y h1 h2 h3
    refine ⟨h3, ?_⟩
    change (_ ↔ _) ↔ (_ ↔ _)
    rw [h1]; exact iff_congr Iff.rfl h2
  by_contra hx0
  have hx0 : ¬ D x := hx0
  -- the exceptional set is open and has at most the boundary point `v`
  let N : Set ℂ := {y | ∃ h : y ∈ M, (⟨y, h⟩ : M) ≠ v ∧ ¬ D ⟨y, h⟩}
  have hfr : ∀ y ∈ N, y ∈ interior M := fun y ⟨hy, hyv, hyD⟩ => by
    by_contra hint
    have h1 : y ∈ closure Par := dense_par ⟨subset_closure hy, hint⟩
    obtain ⟨U, hU, h2⟩ := mem_nhds_subtype _ _ _ |>.1 (hloc ⟨y, hy⟩ hyv)
    obtain ⟨p, hpU, hp⟩ := mem_closure_iff_nhds.1 h1 U hU
    have hpM : p ∈ M := by
      obtain ⟨N, hN, w, hw1, hw2⟩ := hp
      obtain ⟨p', q, l, D', hq, hl⟩ := MilS.cyc_of_one hN hw1 hw2
      exact MilS.mem_M itf.flower D' hl hq
    obtain ⟨h3, h4⟩ := h2 (show (⟨p, hpM⟩ : M) ∈ _ from hpU)
    exact hyD (h4.1 (hpar _ h3 hp))
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 fun y hyN => by
    obtain ⟨hy, hyv, hyD⟩ := hyN
    obtain ⟨U, hU, h2⟩ := mem_nhds_subtype _ _ _ |>.1 (hloc ⟨y, hy⟩ hyv)
    filter_upwards [hU, mem_interior_iff_mem_nhds.1 (hfr y ⟨hy, hyv, hyD⟩)] with w hw hwM
    obtain ⟨h3, h4⟩ := h2 (show (⟨w, hwM⟩ : M) ∈ _ from hw)
    exact ⟨hwM, h3, fun h => hyD (h4.1 h)⟩
  refine Tn.no_finite hNo (isCompact_M.isBounded.subset fun y hy => hy.1) ⟨x, x.property, hx, hx0⟩
      (finite_singleton (v : ℂ)) fun y hy => ?_
  have hyM : y ∈ M := closure_minimal (fun y (hy : y ∈ N) => hy.1) isClosed_M
      (frontier_subset_closure hy)
  by_contra hyv
  have hyv' : (⟨y, hyM⟩ : M) ≠ v := fun e => hyv (congrArg Subtype.val e)
  obtain ⟨U, hU, h2⟩ := mem_nhds_subtype _ _ _ |>.1 (hloc ⟨y, hyM⟩ hyv')
  obtain ⟨w, hwU, hwM, -, hwD⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy) U hU
  have h3 := (h2 (show (⟨w, hwM⟩ : M) ∈ _ from hwU)).2
  exact (hNo.frontier_eq ▸ hy).2 ⟨hyM, hyv', fun h => hwD (h3.2 h)⟩

end MLC.Tr
