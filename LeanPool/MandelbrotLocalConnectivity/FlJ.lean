/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlD
public import LeanPool.MandelbrotLocalConnectivity.RgH
public import LeanPool.MandelbrotLocalConnectivity.PtE
public import LeanPool.MandelbrotLocalConnectivity.FlH

/-!
# Instances of `Little`

* `Petals F B C L c₀`: the facts on the little filled Julia sets `L i` in the plane of the
  dynamics, `F = f^{P_j}`.
* `little_of_proj`: **they pass to the tower**: with `L k i = Y' k ∩ π_k⁻¹(L i)`, all fields of
  `Little` hold.
* `petals_chain`: **they hold for `z² + c`** and two consecutive levels `N - 1`, `N` of a chain of
  satellite levels: `L i = f^{Pi}(Kn c (n (N-1)))`, `C i` = the bushes in them; `F = f^P`, `P = n
  j` for some `j < N - 1`.
* `proj_poly`, `little_chain`: for `j = 0` the tower is `tower_poly`, so `Little` has an instance.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Tw MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.FinOrb

/-- the little filled Julia sets `L i ⊇ C i` in the bush `B` -/
structure Petals {p : ℕ} (F : ℂ → ℂ) (B : Set ℂ) (C L : ZMod p → Set ℂ) (c₀ : ℂ) : Prop where
  cpt : ∀ i, IsCompact (L i)
  conn : ∀ i, IsConnected (L i)
  full : ∀ i, IsPreconnected (L i)ᶜ
  sub : ∀ i, C i ⊆ L i
  sub' : ∀ i, L i ⊆ B
  meet : ∀ i j, i ≠ j → (L i ∩ L j).Subsingleton
  off : ∀ i j, i ≠ j → Disjoint (C i) (L j)
  cyc : ∀ i, F '' L i = L (i + 1)
  inj : ∀ i, i ≠ 0 → InjOn F (L i)
  mem : c₀ ∈ C 0
  crit : deriv F c₀ = 0
  iso : ∀ i, ∃ O, IsOpen O ∧ L i ⊆ O ∧ O ∩ F ⁻¹' L (i + 1) ⊆ L i

section
variable {p : ℕ} [NeZero p] {U Y' : ℕ → Set ℂ} {Cc : ℕ → ZMod p → Set ℂ}
  {pr fs is : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {V 𝔅 : Set ℂ} {b₀ c₀ : ℂ} {C L : ZMod p → Set ℂ}

/-- a critical point of `fs k` is the only preimage of its image -/
lemma crit_only (T : Tower p U Cc fs is) {k : ℕ} {x : ℂ} (hx : x ∈ U (k + 1))
    (hd : deriv (fs k) x = 0) : ∀ z ∈ U (k + 1), fs k z = fs k x → z = x :=
  by
  intro z hz e
  by_contra hne
  obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := t2_separation hne
  have h1 : IsOpen (fs k '' (U (k + 1) ∩ A)) :=
    tw_open T k _ inter_subset_left ((T.opn _).inter a1)
  have h2 : IsOpen ((U (k + 1) ∩ B) ∩ fs k ⁻¹' (fs k '' (U (k + 1) ∩ A))) := by
    rw [inter_right_comm];
    exact ((T.f_holo k).continuousOn.isOpen_inter_preimage (T.opn _) h1).inter a2
  have h3 : ¬InjOn (fs k) ((U (k + 1) ∩ B) ∩ fs k ⁻¹' (fs k '' (U (k + 1) ∩ A))) := fun h =>
    Koebe.deriv_ne_zero_of_injOn h2 ((T.f_holo k).mono fun y hy => hy.1.1) h
      ⟨⟨hx, a4⟩, z, ⟨hz, a3⟩, e⟩ hd
  simp only [InjOn, not_forall] at h3
  obtain ⟨u, ⟨⟨hu, huB⟩, w, ⟨hw, hwA⟩, hwu⟩, v, ⟨⟨hv, hvB⟩, -⟩, huv, huv'⟩ := h3
  have h4 : ({ w, u, v } : Set ℂ) ⊆ {z ∈ U (k + 1) | fs k z = fs k u} :=
    by
    rintro y (rfl | rfl | rfl)
    exacts [⟨hw, hwu⟩, ⟨hu, rfl⟩, ⟨hv, huv.symm⟩]
  have h5 := (encard_le_encard h4).trans (T.f_two k _)
  rw [encard_insert_of_notMem, encard_pair huv'] at h5
  · norm_num at h5
  · rintro (rfl | rfl)
    exacts [disjoint_left.1 a5 hwA huB, disjoint_left.1 a5 hwA hvB]

/-- **The little sets in the tower.** -/
theorem little_of_proj (T : Tower p U Cc fs is) (Q : Proj F V 𝔅 b₀ U Y' pr fs is)
    (hF : Differentiable ℂ F) (hinv : MapsTo F 𝔅 𝔅)
    (hstep : ∀ k, Yk F 𝔅 b₀ k ⊆ Yk F 𝔅 b₀ (k + 1))
    (hC : ∀ k i, Cc k i ⊆ Y' k ∧ pr k '' Cc k i = C i) (H : Petals F (Yk F 𝔅 b₀ 0) C L c₀) :
    Little U Cc (fun k i => Y' k ∩ pr k ⁻¹' L i) fs is :=
  by
  choose h P E hf using Q.cover
  have hLY : ∀ k i, L i ⊆ Yk F 𝔅 b₀ k := fun k i => by
    induction k with
    | zero => exact H.sub' i
    | succ k ih => exact ih.trans (hstep k)
  have hYK : ∀ k, Yk F 𝔅 b₀ k ⊆ Kk F 𝔅 k := fun k => connectedComponentIn_subset _ _
  have hK : ∀ k, Kk F 𝔅 k ⊆ Kk F 𝔅 (k + 1) := fun k z hz => by
    change F^[k + 1] z ∈ 𝔅
    rw [iterate_succ_apply']; exact hinv hz
  have hin : ∀ k, InjOn (pr k) (Y' k) := fun k => by
    obtain ⟨O, -, o2, -, o4⟩ := (hf k).near; exact o4.mono o2
  have hmem : ∀ {k x}, x ∈ U k → pr k x ∈ Kk F 𝔅 k → x ∈ Y' k := fun {k x} hx hx' =>
    (hf k).pre ▸ ⟨hx, hx'⟩
  have hsur : ∀ k i, ∀ l ∈ L i, ∃ x ∈ Y' k, pr k x = l := fun k i l hl =>
    ((hf k).img.symm ▸ hLY k i hl : l ∈ pr k '' Y' k)
  have him : ∀ k i, pr k '' (Y' k ∩ pr k ⁻¹' L i) = L i := fun k i =>
    by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun l hl => ?_
    obtain ⟨x, hx, rfl⟩ := hsur k i l hl
    exact
      ⟨x, ⟨hx, hl⟩, rfl⟩
        -- the inverse of `pr k` near `Y' k`
  have hσ :
    ∀ k,
      ∃ (W : Set ℂ) (σ : ℂ → ℂ),
        IsOpen W ∧
          DifferentiableOn ℂ σ W ∧
            InjOn σ W ∧ Y' k ⊆ σ '' W ∧ ∀ i, L i ⊆ W ∧ σ '' L i = Y' k ∩ pr k ⁻¹' L i :=
    fun k => by
    obtain ⟨O, o1, o2, o3, o4⟩ := (hf k).near
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv o1 ((hf k).holo.mono o3) o4
    refine
      ⟨_, σ, s1, s2, fun x hx y hy e => by rw [← s4 x hx, e, s4 y hy], fun x hx =>
        ⟨_, mem_image_of_mem _ (o2 hx), s5 x (o2 hx)⟩, fun i => ⟨fun l hl => ?_, ?_⟩⟩
    · obtain ⟨x, hx, rfl⟩ := hsur k i l hl; exact mem_image_of_mem _ (o2 hx)
    · ext x; constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hsur k i l hl
        rw [s5 x (o2 hx)]; exact ⟨hx, hl⟩
      · rintro ⟨hx, hx'⟩; exact ⟨_, hx', s5 x (o2 hx)⟩
  have hY'U : ∀ k, Y' k ⊆ U k := fun k => (hf k).sub
  have hcy : ∀ k i, fs k '' (Y' (k + 1) ∩ pr (k + 1) ⁻¹' L i) = Y' k ∩ pr k ⁻¹' L (i + 1) :=
    fun k i =>
    by
    have h1 : ∀ x ∈ Y' (k + 1), pr (k + 1) x ∈ L i → fs k x ∈ Y' k ∩ pr k ⁻¹' L (i + 1) :=
      fun x hx hx' =>
      by
      have h2 : pr k (fs k x) ∈ L (i + 1) := by
        rw [Q.pf k x (hY'U _ hx), ← H.cyc]
        exact mem_image_of_mem _ hx'
      exact ⟨hmem (T.f_maps k (hY'U _ hx)) (hYK k (hLY k _ h2)), h2⟩
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx.1 hx.2) fun y hy => ?_
    obtain ⟨l, hl, hly⟩ : pr k y ∈ F '' L i := H.cyc i ▸ hy.2
    obtain ⟨x, hx, rfl⟩ := hsur (k + 1) i l hl
    exact ⟨x, ⟨hx, hl⟩, hin k (h1 x hx hl).1 hy.1 (by rw [Q.pf k x (hY'U _ hx), hly])⟩
  refine
    { cpt := fun k i => ?_, conn := fun k i => ?_, full := fun k i => ?_,
      sub := fun k i x hx => ⟨(hC k i).1 hx, H.sub i ((hC k i).2 ▸ mem_image_of_mem _ hx)⟩,
      sub' := fun k i x hx => hY'U k hx.1
      meet := fun k i j hij x hx y hy =>
        hin k hx.1.1 hy.1.1 (H.meet i j hij ⟨hx.1.2, hx.2.2⟩ ⟨hy.1.2, hy.2.2⟩),
      off := fun k i j hij =>
        disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 (H.off i j hij) ((hC k i).2 ▸ mem_image_of_mem _ hx) hx'.2
      imm := fun k => ?_, cyc := hcy, inj := fun k i hi x hx y hy e => ?_,
      crit := fun k => ?_, iso := fun k i => ?_ }
  · obtain ⟨W, σ, w1, w2, w3, w4, w5⟩ := hσ k
    rw [← (w5 i).2]; exact (H.cpt i).image_of_continuousOn (w2.continuousOn.mono (w5 i).1)
  · obtain ⟨W, σ, w1, w2, w3, w4, w5⟩ := hσ k
    rw [← (w5 i).2]; exact (H.conn i).image _ (w2.continuousOn.mono (w5 i).1)
  · obtain ⟨W, σ, w1, w2, w3, w4, w5⟩ := hσ k
    simp only [← (w5 i).2]
    exact
      Pt.full_image w1 w2 w3 (H.cpt i) (w5 i).1 (H.full i)
        (by rw [(w5 i).2]; exact inter_subset_left) w4 (hf k).full (hf k).cpt.isBounded
  · have h1 : ∀ i x, x ∈ U (k + 1) → pr (k + 1) x ∈ L i → is k x ∈ Y' k ∩ pr k ⁻¹' L i :=
      fun i x hx hx' =>
      by
      have h2 : pr k (is k x) ∈ L i := by rw [Q.pi k x hx]; exact hx'
      exact ⟨hmem ((T.i_imm k).maps hx) (hYK k (hLY k i h2)), h2⟩
    refine
      ⟨(T.i_imm k).holo, (T.i_imm k).maps, (T.i_imm k).imm, fun i =>
        Subset.antisymm (fun x hx => ?_) fun x hx =>
          ⟨hY'U _ hx.1, h1 i x (hY'U _ hx.1) hx.2⟩,
        fun i => Subset.antisymm ?_ fun y hy => ?_, fun i => ?_⟩
    · have h2 : pr (k + 1) x ∈ L i := by rw [← Q.pi k x hx.1]; exact hx.2.2
      exact ⟨hmem hx.1 (hYK _ (hLY _ i h2)), h2⟩
    · rintro _ ⟨x, hx, rfl⟩; exact h1 i x (hY'U _ hx.1) hx.2
    · obtain ⟨x, hx, e⟩ := hsur (k + 1) i _ hy.2
      have hx' : pr (k + 1) x ∈ L i := by rw [e]; exact hy.2
      exact
        ⟨x, ⟨hx, hx'⟩,
          hin k (h1 i x (hY'U _ hx) hx').1 hy.1 (by rw [Q.pi k x (hY'U _ hx), e])⟩
    · obtain ⟨O, o1, o2, o3, o4⟩ := (hf (k + 1)).near
      exact
        ⟨O, o1, inter_subset_left.trans o2, o3, fun x hx y hy e =>
          o4 hx hy (by rw [← Q.pi k x (o3 hx), ← Q.pi k y (o3 hy), e])⟩
  · refine hin _ hx.1 hy.1 (H.inj i hi hx.2 hy.2 ?_)
    rw [← Q.pf k x (hY'U _ hx.1), ← Q.pf k y (hY'U _ hy.1), e]
  · obtain ⟨x, hx, e⟩ : c₀ ∈ pr (k + 1) '' Cc (k + 1) 0 := (hC (k + 1) 0).2 ▸ H.mem
    have hxU := (T.holes _).sub _ hx
    refine ⟨x, hx, crit_only T hxU ?_⟩
    have h1 : (fun z => pr k (fs k z)) =ᶠ[𝓝 x] fun z => F (pr (k + 1) z) := by
      filter_upwards [(T.opn _).mem_nhds hxU] with z hz using Q.pf k z hz
    have d1 := ((T.f_holo k).differentiableAt ((T.opn _).mem_nhds hxU)).hasDerivAt
    have d2 :=
      ((hf k).holo.differentiableAt ((T.opn _).mem_nhds (T.f_maps k hxU))).hasDerivAt
    have d3 := ((hf (k + 1)).holo.differentiableAt ((T.opn _).mem_nhds hxU)).hasDerivAt
    have d4 := (hF (pr (k + 1) x)).hasDerivAt
    have h2 := h1.deriv_eq
    have e1 : deriv (fun z => pr k (fs k z)) x = _ := (d2.comp x d1).deriv
    have e2 : deriv (fun z => F (pr (k + 1) z)) x = _ := (d4.comp x d3).deriv
    rw [e1, e2, e, H.crit, zero_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left ((hf k).imm _ (T.f_maps k hxU))
  · obtain ⟨O, o1, o2, o3⟩ := H.iso i
    refine
      ⟨U (k + 1) ∩ pr (k + 1) ⁻¹' O,
        (hf (k + 1)).holo.continuousOn.isOpen_inter_preimage (T.opn _) o1, fun x hx =>
        ⟨hY'U _ hx.1, o2 hx.2⟩, fun x hx => ?_⟩
    have h2 : pr (k + 1) x ∈ L i :=
      o3 ⟨hx.1.2, by rw [mem_preimage, ← Q.pf k x hx.1.1]; exact hx.2.2⟩
    exact ⟨hmem hx.1.1 (hYK _ (hLY _ i h2)), h2⟩
end

/-! ## The petals of `z² + c` -/

section
open MLC.Rg MLC.HC MLC.Delay
open MLC.Tun (Kn)
open MLC.Nc (Chain)
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma hda (z : ℂ) : HasDerivAt (f c) (2 * z) z :=
  by
  have h : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  exact h

lemma iter_deriv_ne {k : ℕ} {z : ℂ} (h : ∀ i < k, (f c)^[i] z ≠ 0) :
    deriv (f c)^[k] z ≠ 0 := by
  induction k with
  | zero => simp
  | succ k
    ih =>
    rw [iterate_succ',
      ((differentiable_f c _).hasDerivAt.comp z
          ((differentiable_f c).iterate k z).hasDerivAt).deriv]
    refine mul_ne_zero ?_ (ih fun i hi => h i (by omega))
    rw [(hda _).deriv]; exact mul_ne_zero two_ne_zero (h k (by omega))

/--
an iterate that is injective and without critical points on a compact set is isolated there
-/
lemma iso_of_inj {G : ℂ → ℂ} (hG : Differentiable ℂ G) {A : Set ℂ} (hA : IsCompact A)
    (hi : InjOn G A) (hd : ∀ z ∈ A, deriv G z ≠ 0) :
    ∃ O, IsOpen O ∧ A ⊆ O ∧ O ∩ G ⁻¹' (G '' A) ⊆ A :=
  by
  obtain ⟨t, h1, h2⟩ :=
    hi.exists_mem_nhdsSet hA (fun x _ => hG.continuous.continuousAt) fun x hx =>
      by
      obtain ⟨V, v1, v2, -, v3⟩ :=
        inj_near isOpen_univ hG.differentiableOn (mem_univ x) (hd x hx)
      exact ⟨V, v1.mem_nhds v2, v3⟩
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 h1
  refine ⟨O, o1, o2, ?_⟩
  rintro x ⟨hx, a, ha, e⟩
  exact h2 (o3 (o2 ha)) (o3 hx) e ▸ ha

/-- **The petals of a chain.** `P` = the period of the outer level, `F = f^P`; `n (N-1) = p P`. -/
theorem petals_chain (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {P p : ℕ} [NeZero p] (hP : 0 < P)
    (hp : p * P = n (N - 1)) {B : Set ℂ} (hB : ∀ i, (f c)^[P * i] '' Kn c (n (N - 1)) ⊆ B) :
    Petals (p := p) (f c)^[P] B (fun i => Bsh c (n (N - 1)) (n N) (P * i.val)) (fun i => (f c)^[P
        * i.val] '' Kn c (n (N - 1))) 0 := by
  have C' := chain_pred C hN
  obtain ⟨-, -, hm, ⟨K, T⟩, -, h0, -⟩ := lvl_facts C'
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hlt : ∀ i : ZMod p, P * i.val < n (N - 1) :=
    fun i => by rw [← hp, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left i.val_lt hP
  have hi1 : ∀ i : ZMod p, P * i.val + P ≤ n (N - 1) :=
    fun i => by rw [← hp, mul_comm p, ← Nat.mul_succ]; exact Nat.mul_le_mul_left P i.val_lt
  have hne : ∀ {i j : ZMod p}, i ≠ j → P * i.val ≠ P * j.val := fun h e => h (ZMod.val_injective p
      (Nat.eq_of_mul_eq_mul_left hP e))
  have hKK := T.img
  have hsh := T.succ
  -- `0` is only in the first petal
  have h00 : ∀ k, 0 < k → k < n (N - 1) → (0 : ℂ) ∉ (f c)^[k] '' Kn c (n (N - 1)) :=
      fun k h1 h2 h => by
    have := (T.meet 0 k h1 h2 0 (by rw [iterate_zero, image_id]; exact T.zero) h).2
    rw [iter_add] at this; exact h0 _ this.symm
  have hcy : ∀ i : ZMod p, (f c)^[P] '' ((f c)^[P * i.val] '' Kn c (n (N - 1))) =
      (f c)^[P * (i + 1).val] '' Kn c (n (N - 1)) := fun i => by
    rw [← image_comp, ← iterate_add, Rg.image_mod T.cyc (P + P * i.val), Rg.image_mod T.cyc (P *
        (i + 1).val)]
    congr 2
    have h1 : (i + 1).val ≡ i.val + 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp
    have h2 := (h1.mul_left' P).symm
    rw [mul_comm P p, hp] at h2
    rw [show P + P * i.val = P * (i.val + 1) by ring]; exact h2
  have hinj : ∀ i : ZMod p, i ≠ 0 → InjOn (f c)^[P] ((f c)^[P * i.val] '' Kn c (n (N - 1))) :=
      fun i hi => by
    have h1 : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).1 h)
    obtain ⟨k, hk⟩ : ∃ k, P * i.val = k + 1 := ⟨P * i.val - 1, by have := Nat.mul_pos hP h1; omega⟩
    have h2 := hi1 i
    rw [hk, hsh]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [iter_add, iter_add] at e
    rw [T.inj (P + k) (by omega) ha hb e]
  have hd : ∀ i k, 0 < i → i + k ≤ n (N - 1) → ∀ z ∈ (f c)^[i] '' Kn c (n (N - 1)),
      deriv (f c)^[k] z ≠ 0 := fun i k h1 h2 z hz => iter_deriv_ne fun m hm' h => by
    obtain ⟨a, ha, rfl⟩ := hz
    refine h00 (m + i) (by omega) (by omega) ⟨a, ha, by rw [← iter_add]; exact h⟩
  have hdf : ∀ k, Differentiable ℂ (f c)^[k] := fun k => (differentiable_f c).iterate k
  have hcp : ∀ k, IsCompact ((f c)^[k] '' Kn c (n (N - 1))) := fun k => T.cpt.image (hdf
      k).continuous
  refine
    { cpt := fun i => hcp _, conn := fun i => T.conn_i _, full := fun i => T.full_i (hlt i)
      sub := fun i => ?_, sub' := fun i => hB _, meet := fun i j hij => ?_, off :=
          fun i j hij => ?_, cyc := hcy, inj := hinj
      mem := (bsh_zero C _).2 (by simp), crit := ?_, iso := fun i => ?_ }
  · have := bsh_sub C hN (P * i.val); rwa [Nat.mod_eq_of_lt (hlt i)] at this
  · intro x hx z hz
    rcases lt_or_gt_of_ne (hne hij) with h | h
    · exact (T.meet _ _ h (hlt j) x hx.1 hx.2).1.trans (T.meet _ _ h (hlt j) z hz.1 hz.2).1.symm
    · exact (T.meet _ _ h (hlt i) x hx.2 hx.1).1.trans (T.meet _ _ h (hlt i) z hz.2 hz.1).1.symm
  · refine disjoint_left.2 fun x hx hx' => hne hij ?_
    have := bsh_only C hN (hlt j) ⟨x, hx, hx'⟩
    rwa [Nat.mod_eq_of_lt (hlt i)] at this
  · obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
    have h1 : HasDerivAt (f c) 0 0 := by simpa using hda 0
    rw [iterate_succ, ((hdf k _).hasDerivAt.comp 0 h1).deriv, mul_zero]
  · rw [← hcy]
    by_cases hi : i = 0
    · subst hi
      obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
      have h2 := hi1 0
      rw [ZMod.val_zero, mul_zero, zero_add] at h2
      obtain ⟨O, o1, o2, o3⟩ := iso_of_inj (hdf k) T.cptK (T.inj k (by omega)) fun z hz => hd 1 k
          one_pos (by omega) z (by rwa [iterate_one, hKK])
      refine ⟨f c ⁻¹' O, o1.preimage (differentiable_f c).continuous, ?_, ?_⟩
      · rw [ZMod.val_zero, mul_zero, iterate_zero, image_id]; exact fun x hx => o2 (hKK ▸
          mem_image_of_mem _ hx)
      · rintro x ⟨hx, hx'⟩
        rw [ZMod.val_zero, mul_zero, iterate_zero, image_id] at hx' ⊢
        rw [hsh] at hx'
        rw [T.pre]; exact o3 ⟨hx, hx'⟩
    · have h1 : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).1 h)
      exact iso_of_inj (hdf P) (hcp _) (hinj i hi) (hd _ P (Nat.mul_pos hP h1) (hi1 i))

/-! ## The level `j = 0` -/

/-- the projections of `tower_poly` are the identity -/
theorem proj_poly (h0 : Gr c 0 = 0) :
    Proj (f c) (Om c 0) {z | Gr c z = 0} 0 (fun k => Om c k) (fun _ => {z | Gr c z = 0})
      (fun _ => id) (fun _ => f c) (fun _ => id)
    where
  cover
    k :=
    by
    have hs : {z | Gr c z = 0} ⊆ Om c k := fun z hz => by
      rw [mem_Om, show Gr c z = 0 from hz]; positivity
    obtain ⟨h, P, hf⟩ :=
      filled_self (isOpen_Om c k) ⟨⟨0, hs h0⟩, Om_conn h0 k⟩ (Om_bdd c k)
        (fun Q hQ hQ' x hx hb =>
          unif_hull (om_unif h0 k) hQ' hQ hb (mem_connectedComponentIn hx))
        hs (McL.K_cpt c) ⟨⟨0, h0⟩, McL.K_conn h0⟩ (KJ_full c) (KJ_nontrivial c)
    exact ⟨h, P, P, by rw [Uk_poly, Kk_poly, Yk_poly h0]; exact hf⟩
  pf k z _ := rfl
  pi k z _ := rfl

/--
**`Little` has an instance**, with `Tower`: two consecutive satellite levels of `z² + c`. -/
theorem little_chain (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) [NeZero (n (N - 1))]
    (h0 : Gr c 0 = 0) :
    Tower (n (N - 1)) (fun k => Om c k) (fun _ i => Bsh c (n (N - 1)) (n N) i.val)
        (fun _ => f c) (fun _ => id) ∧
      Little (p := n (N - 1)) (fun k => Om c k) (fun _ i => Bsh c (n (N - 1)) (n N) i.val)
        (fun _ i => {z | Gr c z = 0} ∩ (f c)^[i.val] '' Kn c (n (N - 1))) (fun _ => f c)
        (fun _ => id) :=
  by
  obtain ⟨hp, -, hm, -⟩ := lvl_facts C
  obtain ⟨-, -, -, ⟨K, T⟩, -⟩ := lvl_facts (chain_pred C hN)
  have h2 : 2 ≤ n (N - 1) :=
    by
    have h := (C.lt (N - 2) (by omega)).1
    rw [show N - 2 + 1 = N - 1 by omega] at h
    have := (lvl_facts (chain_pred C hN)).1
    rw [show N - 1 - 1 = N - 2 by omega] at this; omega
  have hG : ∀ i, ∀ z ∈ (f c)^[i] '' Kn c (n (N - 1)), Gr c z = 0 :=
    by
    rintro i _ ⟨a, ha, rfl⟩
    rw [Gr_iter,
      ArmWire.Gr_zero_of_inv hp T.cpt (fun w hw => T.cyc ▸ mem_image_of_mem _ hw) a ha,
      mul_zero]
  have H :=
    petals_chain C hN (P := 1) (p := n (N - 1)) one_pos (mul_one _) (B := {z | Gr c z = 0})
      fun i z hz => hG _ z hz
  simp only [one_mul, iterate_one] at H
  have hT :=
    tower_poly h0 h2 (C := fun i : ZMod (n (N - 1)) => Bsh c (n (N - 1)) (n N) i.val)
      (fun i => (bsh_cont C _).1) (fun i => (bsh_cont C _).2.1)
      (fun i => (bsh_cont C _).2.2.2) (fun i => (bsh_cont C _).2.2.1)
      (fun i j hij => bsh_disj C (by
            rw [Nat.mod_eq_of_lt i.val_lt, Nat.mod_eq_of_lt j.val_lt]
            exact fun e => hij (ZMod.val_injective _ e)))
      (fun i z hz => hG _ z (H.sub i hz))
      (fun i =>
        by
        rw [bsh_img C, ← bsh_mod c _ _ (i.val + 1), ← bsh_mod c _ _ (i + 1).val]
        congr 1
        have : (i + 1).val ≡ i.val + 1 [MOD n (N - 1)] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simp
        exact this.symm)
      H.mem
  have H' :
    Petals (f c) (Yk (f c) {z | Gr c z = 0} 0 0)
      (fun i : ZMod (n (N - 1)) => Bsh c (n (N - 1)) (n N) i.val)
      (fun i => (f c)^[i.val] '' Kn c (n (N - 1))) 0 :=
    by rw [Yk_poly h0]; exact H
  exact
    ⟨hT,
      little_of_proj hT (proj_poly h0) (differentiable_f c)
        (fun z hz => by
          change Gr c _ = 0
          rw [FinOrb.Gr_f, show Gr c z = 0 from hz, mul_zero])
        (fun k => by rw [Yk_poly h0, Yk_poly h0])
        (fun k i => ⟨fun z hz => hG _ z (H.sub i hz), image_id _⟩) H'⟩
end

end MLC.Fl
