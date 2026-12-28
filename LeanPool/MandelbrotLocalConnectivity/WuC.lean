/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxD
public import LeanPool.MandelbrotLocalConnectivity.FlN
public import LeanPool.MandelbrotLocalConnectivity.WuA

/-!
# Waves, VIII: the island of a flower and the rays of its words

The topological half of R1 (`notes-review/W4-check.md`), for `EndPos`; the half on angles is
`Wv.words` (`MLC/WxD.lean`).
Two levels with the periods `P < m = P q` (`Cx`). `Fr` = the flower at `c`, `Es s` = the part of
the petal `K` that is in it after the time `s P`. In the petal `i` the island is `f^i (Es s)`.

* `kn_pre`: the little set at `0` is the preimage of `K`;
* `es_conn`: `Es s` is connected, as `c ∈ Es s` and `f^P` is two to one on `K`;
* `lit_full`: the level is full (from a chain); **`isl_full`**: the island is full;
* `isl_eq`: `f^i (Es s)` is the part of the petal over the bush `i + 1`; **`isl_comp`**: it is a
  component of the preimage of the level;
* **`word_land`**: for each word `w` of `s` digits, and a ray `θ` that lands at a point `p` of the
  flower, the ray `2^i h_w(θ)` lands in the island, over `f^i p`; `x_one`: the point `x 1` is in
  the flower; **`word_marks`**: the two rays of `Words`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- **the little set at `0` is the whole preimage of `K`** -/
lemma kn_pre {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K) :
    (f c)^[n - 1] '' K = f c ⁻¹' K :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, Pb.Ctx.f_pred L.hn]; exact L.I.maps hz
  · obtain ⟨z, hz, rfl⟩ := X.clos_surj (closure_mono L.sub (K_clos L hu))
    refine ⟨z, K_back L hz ?_, rfl⟩
    rw [← Pb.Ctx.f_pred L.hn]; exact hu

lemma k_surj {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K) :
    (f c)^[n] '' K = K :=
  by
  have e : (f c)^[n] = f c ∘ (f c)^[n - 1] := by funext z; exact (Pb.Ctx.f_pred L.hn z).symm
  rw [e, image_comp, kn_pre L]; exact image_preimage_eq _ f_surj

/--
the points over the petals of a deeper level are not mapped to the orbit of the root point, and
are in the filled set
-/
lemma lit_off {c y y' v v' : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}
    (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m) {M : ℕ} {u : ℂ}
    (hu : (f c)^[M] u ∈ PBw.Lit c m) : u ∈ fill c ∧ ∀ k j, (f c)^[k] u ≠ (f c)^[j] y :=
  by
  obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 hu
  rw [L₂.kn, ← image_comp, ← Function.iterate_add] at hr
  refine ⟨?_, fun k j e => deep_off L L₂ h hr k (M + j) ?_⟩
  · obtain ⟨q, hq, e⟩ := hr
    exact Gr.fill_iter M (e ▸ L.dyn.mem_iter (L₂.I.sub hq) _)
  · rw [iter_add, Nat.add_comm, ← iter_add, e, iter_add]

/-- the preimage of a full compact set is full (as `MLC/WzC.lean`, `full_pre`) -/
lemma pre_full' {Z : Set ℂ} (c : ℂ) (hZ : IsCompact Z) (hf : IsPreconnected Zᶜ) (s : ℕ) :
    IsPreconnected ((f c)^[s] ⁻¹' Z)ᶜ := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    have h1 := (Pb.proper_iter c s).isCompact_preimage hZ
    obtain ⟨R, hR⟩ := h1.isBounded.subset_ball 0
    exact
      PlanarPairs.isPreconnected_preimage (a := c) h1.isClosed.isOpen_compl ih (ρ := R)
        fun z hz h => absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 hz)

/-- **the level of a chain is full** -/
lemma lit_full {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : Nc.Chain c N n t t' ρ y) : IsPreconnected (PBw.Lit c (n N))ᶜ :=
  by
  have : NeZero (n (N - 1)) := ⟨(lvl_facts C).1.ne'⟩
  obtain ⟨D, G⟩ := Fl.cage_chain C
  rw [Fl.lit_iUnion C]; exact G.full_s 0

/-- the flower at `c` -/
def Fr (c : ℂ) (P q : ℕ) (K₂ : Set ℂ) : Set ℂ := ⋃ l ∈ Finset.range q, (f c)^[l * P] '' K₂
/-- the part of the petal that is in the flower after the time `s P` -/
def Es (c : ℂ) (P q : ℕ) (K K₂ : Set ℂ) (s : ℕ) : Set ℂ := K ∩ (f c)^[s * P] ⁻¹' Fr c P q K₂
/-- the island in the petal `i`: the part over the flower -/
def Il (c : ℂ) (P m : ℕ) (K : Set ℂ) (i s : ℕ) : Set ℂ :=
  (f c)^[i] '' K ∩ (f c)^[s * P] ⁻¹' Bsh c P m (i + 1)

namespace Cx
variable {c y y' v v' : ℂ} {P m q : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}
  (H : Cx c y y' v v' P m t t' s s' K K₂ x) (hq : m = P * q)
include H

lemma q_pos (hq : m = P * q) : 0 < q :=
  Nat.pos_of_ne_zero fun h => by
    have := H.L₂.hn
    rw [hq, h, mul_zero] at this
    exact lt_irrefl _ this

lemma K₂Fr (hq : m = P * q) : K₂ ⊆ Fr c P q K₂ := fun u hu =>
  mem_iUnion₂.2 ⟨0, Finset.mem_range.2 (H.q_pos hq), u, hu, by simp⟩

lemma fr_sub : Fr c P q K₂ ⊆ K := iUnion₂_subset fun l _ => by
  rintro _ ⟨u, hu, rfl⟩; rw [Nat.mul_comm]; exact K_mul H.L (H.K₂K hu) l

include hq in
lemma fr_maps (r : ℕ) : MapsTo (f c)^[r * P] (Fr c P q K₂) (Fr c P q K₂) := by
  have h1 : MapsTo (f c)^[P] (Fr c P q K₂) (Fr c P q K₂) := fun u₀ hu₀ => by
    obtain ⟨l, hl, u, hu, rfl⟩ := mem_iUnion₂.1 hu₀
    have hl := Finset.mem_range.1 hl
    rw [iter_add]
    rcases Nat.lt_or_ge (l + 1) q with h | h
    · exact mem_iUnion₂.2 ⟨l + 1, Finset.mem_range.2 h, u, hu, by congr 2; ring⟩
    · refine H.K₂Fr hq ?_
      rw [show P + l * P = m by rw [hq, show q = l + 1 by omega]; ring]; exact H.L₂.I.maps hu
  rw [Nat.mul_comm, Function.iterate_mul]; exact h1.iterate r

lemma fr_cpt : IsCompact (Fr c P q K₂) :=
  (Finset.range q).isCompact_biUnion fun _ _ =>
    (K_cpt H.L₂).image (Pseudo.f_iter_diff c _).continuous

lemma fr_conn : IsPreconnected (Fr c P q K₂) :=
  by
  refine isPreconnected_of_forall v fun z hz => ?_
  obtain ⟨l, hl, hz⟩ := mem_iUnion₂.1 hz
  refine
    ⟨_, subset_iUnion₂_of_subset l hl Subset.rfl, ⟨v, H.L₂.I.ymem, ?_⟩, hz,
      H.L₂.I.conn.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn⟩
  rw [Nat.mul_comm, Function.iterate_mul]; exact Function.iterate_fixed H.hv l

lemma es_step (r : ℕ) : (f c)^[P - 1] '' Es c P q K K₂ (r + 1) = f c ⁻¹' Es c P q K K₂ r :=
  by
  have e : ∀ z, (f c)^[r * P] ((f c)^[P] z) = (f c)^[(r + 1) * P] z := fun z => by
    rw [iter_add]; congr 2; ring
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, Pb.Ctx.f_pred H.L.hn]
    exact ⟨H.L.I.maps hz.1, by rw [mem_preimage, e]; exact hz.2⟩
  · have h1 : u ∈ f c ⁻¹' K := hu.1
    rw [← kn_pre H.L] at h1
    obtain ⟨z, hz, rfl⟩ := h1
    rw [mem_preimage, Pb.Ctx.f_pred H.L.hn] at hu
    exact ⟨z, ⟨hz, by rw [mem_preimage, ← e]; exact hu.2⟩, rfl⟩

lemma es_cpt (r : ℕ) : IsCompact (Es c P q K K₂ r) :=
  (K_cpt H.L).inter_right (H.fr_cpt.isClosed.preimage (Pseudo.f_iter_diff c _).continuous)

include hq in
/-- **the part of the petal is connected** -/
theorem es_conn (r : ℕ) : IsConnected (Es c P q K K₂ r) :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  have hcm : ∀ r, c ∈ Es c P q K K₂ r := fun r =>
    ⟨H.L.I.cmem, H.fr_maps hq r (H.K₂Fr hq H.L₂.I.cmem)⟩
  induction r with
  |
    zero =>
    have e : Es c P q K K₂ 0 = Fr c P q K₂ := by
      rw [Es, Nat.zero_mul, Function.iterate_zero, preimage_id];
      exact inter_eq_right.2 H.fr_sub
    exact ⟨⟨c, hcm 0⟩, e ▸ H.fr_conn⟩
  | succ r
    ih =>
    refine
      conn_of_image (H.es_cpt _) (Pseudo.f_iter_diff c _).continuous.continuousOn
        (X.clos_inj.mono fun z hz => K_clos H.L hz.1) ?_
    rw [H.es_step]
    exact ⟨⟨0, by simpa [f] using hcm r⟩, pre_conn ih.isPreconnected (hcm r)⟩

include hq in
/-- the bush `i + 1` is the image of the flower -/
lemma bsh_fr {i : ℕ} (hi : i < P) : Bsh c P m (i + 1) = (f c)^[i] '' Fr c P q K₂ :=
  by
  have hm := H.h
  have hP := H.L.hn
  refine Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨k, ⟨hk, hk'⟩, hw⟩ := mem_bsh.1 hw
    rw [H.L₂.kn] at hw
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hw
    have h1 : i ≡ k + (m - 1) [MOD P] :=
      by
      refine Nat.ModEq.add_right_cancel' 1 ?_
      rw [show k + (m - 1) + 1 = k + P * q by omega]
      exact (Nat.ModEq.symm hk').trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
    obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (by omega)).1 h1
    refine ⟨(f c)^[a * P] u, H.fr_maps hq a (H.K₂Fr hq hu), ?_⟩
    rw [iter_add, iter_add, show i + a * P = k + (m - 1) by rw [Nat.mul_comm a]; omega]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨l, hl, u, hu, rfl⟩ := mem_iUnion₂.1 hw
    have hl := Finset.mem_range.1 hl
    have h2 : (l + 1) * P ≤ m := by rw [hq, Nat.mul_comm P]; exact Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at h2
    rw [iter_add]
    rcases Nat.lt_or_ge (i + l * P + 1) m with h | h
    · obtain ⟨u', hu', rfl⟩ := (k_surj H.L₂).symm ▸ hu
      refine
        mem_bsh.2
          ⟨i + l * P + 1,
            ⟨h, by
              rw [show i + l * P + 1 = i + 1 + l * P by ring, Nat.add_mul_mod_self_right]⟩,
            ?_⟩
      rw [H.L₂.kn]
      exact
        ⟨_, ⟨u', hu', rfl⟩, by
          rw [iter_add, iter_add, show i + l * P + 1 + (m - 1) = i + l * P + m by omega]⟩
    · refine mem_bsh.2 ⟨0, ⟨by omega, ?_⟩, ?_⟩
      · rw [Nat.zero_mod, show i + 1 = P by omega, Nat.mod_self]
      · rw [H.L₂.kn, Function.iterate_zero, image_id]; exact ⟨u, hu, by congr 2; omega⟩

include hq in
/-- the island is the image of the part of the petal -/
theorem isl_eq {i : ℕ} (hi : i < P) (r : ℕ) :
    Il c P m K i r = (f c)^[i] '' Es c P q K K₂ r :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  have e : ∀ z, (f c)^[r * P] ((f c)^[i] z) = (f c)^[i] ((f c)^[r * P] z) := fun z => by
    rw [iter_add, iter_add, Nat.add_comm]
  rw [Il, H.bsh_fr hq hi]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨u, hu, rfl⟩, u', hu', h⟩
    rw [e] at h
    have h1 : (f c)^[r * P] u ∈ K := by rw [Nat.mul_comm]; exact K_mul H.L hu r
    have := X.inj_i hi (K_clos H.L (H.fr_sub hu')) (K_clos H.L h1) h
    exact ⟨u, ⟨hu, mem_preimage.2 (this ▸ hu')⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨mem_image_of_mem _ hu.1, by rw [mem_preimage, e]; exact mem_image_of_mem _ hu.2⟩

include hq in
/-- **the island is a continuum in the filled set** -/
theorem isl_conn {i : ℕ} (hi : i < P) (r : ℕ) :
    IsCompact (Il c P m K i r) ∧ IsConnected (Il c P m K i r) ∧ Il c P m K i r ⊆ fill c :=
  by
  rw [H.isl_eq hq hi]
  refine
    ⟨(H.es_cpt r).image (Pseudo.f_iter_diff c _).continuous,
      (H.es_conn hq r).image _ (Pseudo.f_iter_diff c _).continuous.continuousOn, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact H.dy.mem_iter (H.L.I.sub hu.1) i

include hq in
/-- **the island is a component of the preimage of the level** -/
theorem isl_comp {i : ℕ} (hi : i < P) (r : ℕ) {z : ℂ} (hz : z ∈ Il c P m K i r) :
    connectedComponentIn ((f c)^[r * P] ⁻¹' PBw.Lit c m) z = Il c P m K i r :=
  by
  have hb : Bsh c P m (i + 1) ⊆ PBw.Lit c m := fun w hw =>
    by
    obtain ⟨k, hk, hw⟩ := mem_bsh.1 hw
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk.1, hw⟩
  have h1 : Il c P m K i r ⊆ (f c)^[r * P] ⁻¹' PBw.Lit c m := fun w hw => hb hw.2
  refine
    Subset.antisymm (fun w hw => ?_)
      ((H.isl_conn hq hi r).2.1.isPreconnected.subset_connectedComponentIn hz h1)
  have hof := fun u (hu : u ∈ connectedComponentIn ((f c)^[r * P] ⁻¹' PBw.Lit c m) z) =>
    lit_off H.L H.L₂ H.h (M := r * P)
      (connectedComponentIn_subset ((f c)^[r * P] ⁻¹' PBw.Lit c m) z hu)
  have h2 :=
    in_petal H.L isPreconnected_connectedComponentIn (fun u hu => (hof u hu).1)
      (fun u hu => (hof u hu).2) hi ⟨z, mem_connectedComponentIn (h1 hz), hz.1⟩ hw
  refine ⟨h2, ?_⟩
  obtain ⟨k, hk, hk'⟩ :=
    mem_iUnion₂.1 (connectedComponentIn_subset ((f c)^[r * P] ⁻¹' PBw.Lit c m) z hw)
  refine
    mem_bsh.2
      ⟨k, ⟨Finset.mem_range.1 hk, ?_⟩, hk'⟩
        -- the petal is that of the strip `i`
  rw [H.L₂.kn, ← image_comp, ← Function.iterate_add] at hk'
  have h3 : (f c)^[r * P] w ∈ (f c)^[i] '' K :=
    by
    obtain ⟨u, hu, rfl⟩ := h2
    exact
      ⟨(f c)^[r * P] u, by rw [Nat.mul_comm]; exact K_mul H.L hu r, by
        rw [iter_add, iter_add, Nat.add_comm]⟩
  have h4 :=
    in_strip H.L (A := {(f c)^[r * P] w}) isPreconnected_singleton
      (singleton_subset_iff.2 (H.dy.mem_iter (hof w hw).1 _))
      (by rintro _ rfl k' j'; rw [iter_add]; exact (hof w hw).2 _ _) ⟨_, rfl, h3⟩ rfl
  have h5 : (k + (m - 1)) % P = i := by
    by_contra h
    exact disjoint_left.1 (petal_strip H.L hi h) (image_mono H.K₂K hk') h4
  have hm := H.L₂.hn
  have h6 : k + (m - 1) ≡ i [MOD P] := by rw [Nat.ModEq, h5, Nat.mod_eq_of_lt hi]
  have h7 := h6.add_right 1
  rw [show k + (m - 1) + 1 = k + P * q by omega] at h7
  have h8 : k + P * q ≡ k [MOD P] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  exact h8.symm.trans h7

include hq in
/-- **the island is full**, if the level is (`lit_full`) -/
theorem isl_full {i : ℕ} (hi : i < P) (r : ℕ) (hL : IsPreconnected (PBw.Lit c m)ᶜ)
    (hLc : IsCompact (PBw.Lit c m)) : IsPreconnected (Il c P m K i r)ᶜ :=
  by
  obtain ⟨z, hz⟩ := (H.isl_conn hq hi r).2.1.nonempty
  rw [← H.isl_comp hq hi r hz]
  exact Fl.comp_full ((Pb.proper_iter c _).isCompact_preimage hLc) (pre_full' c hLc hL _) z

/-! ## The rays of the words -/

/-- a ray of the flower, contracted by a word, lands in the part of the petal -/
theorem word_es (w : List Bool) {θ : ℝ} (hθ : θ ∈ Ioo t t') {p : ℂ} (hp : p ∈ Fr c P q K₂)
    (l : Ld (Rb c) θ p) :
    ∃ z ∈ Es c P q K K₂ w.length,
      Ld (Rb c) (hw P t t' w θ) z ∧ (f c)^[w.length * P] z = p :=
  by
  induction w with
  | nil => exact ⟨p, ⟨H.fr_sub hp, by simpa using hp⟩, l, by simp⟩
  | cons d w ih =>
    obtain ⟨z, hz, lz, ez⟩ := ih
    have h1 := hw_io H.L w hθ
    obtain ⟨z', hz', lz'⟩ := en_land H.L d (Ioo_subset_Icc_self h1) hz.1 lz
    obtain ⟨A, hA⟩ := en_int H.L d
    have e : (f c)^[P] z' = z := by
      have h2 := H.dy.ld_iter lz' P
      rw [hA] at h2
      exact tendsto_nhds_unique h2 (H.dy.ld_add A lz)
    have e' : (f c)^[(d :: w).length * P] z' = p := by
      rw [← ez, ← e, iter_add, List.length_cons]; congr 2; ring
    exact ⟨z', ⟨hz', by rw [mem_preimage, e']; exact hp⟩, lz', e'⟩

include hq in
/-- **The rays of the words land in the island.** -/
theorem word_land {i : ℕ} (hi : i < P) (w : List Bool) {θ : ℝ} (hθ : θ ∈ Ioo t t') {p : ℂ}
    (hp : p ∈ Fr c P q K₂) (l : Ld (Rb c) θ p) :
    ∃ z ∈ Il c P m K i w.length,
      Ld (Rb c) (2 ^ i * hw P t t' w θ) z ∧ (f c)^[w.length * P] z = (f c)^[i] p :=
  by
  obtain ⟨z, hz, lz, ez⟩ := H.word_es w hθ hp l
  refine ⟨_, by rw [H.isl_eq hq hi]; exact mem_image_of_mem _ hz, H.dy.ld_iter lz i, ?_⟩
  rw [← ez, iter_add, iter_add, Nat.add_comm]

include hq in
/-- the point `x 1` is in the flower, in the last petal -/
lemma x_one : x 1 ∈ Fr c P q K₂ :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  have hq0 := H.q_pos hq
  have hP := H.L.hn
  have h1 : f c ((f c)^[P - 1] (x 1)) = v := by rw [Pb.Ctx.f_pred H.L.hn, H.step 0, H.zero]
  have h2 : (f c)^[P - 1] (x 1) ∈ f c ⁻¹' K₂ := by rw [mem_preimage, h1]; exact H.L₂.I.ymem
  rw [← kn_pre H.L₂] at h2
  obtain ⟨u, hu, e⟩ := h2
  have h3 : (f c)^[(q - 1) * P] u ∈ Fr c P q K₂ :=
    mem_iUnion₂.2 ⟨q - 1, Finset.mem_range.2 (by omega), u, hu, rfl⟩
  have h4 : (f c)^[P - 1] ((f c)^[(q - 1) * P] u) = (f c)^[P - 1] (x 1) :=
    by
    rw [← e, iter_add]; congr 2
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel, Nat.mul_succ, Nat.mul_comm r]; omega
  exact X.clos_inj (K_clos H.L (H.fr_sub h3)) (K_clos H.L (H.mem 1)) h4 ▸ h3

include hq in
/-- **the two rays of `Words` land in the island**, over the point `f^i (x 1)` -/
theorem word_marks {i : ℕ} (hi : i < P) (w : List Bool) :
    (∃ z ∈ Il c P m K i w.length,
        Ld (Rb c) (2 ^ i * hw P t t' w (hh t (2 * P) s')) z ∧
          (f c)^[w.length * P] z = (f c)^[i] (x 1)) ∧
      ∃ z ∈ Il c P m K i w.length,
        Ld (Rb c) (2 ^ i * hw P t t' w (hh t' (2 * P) s)) z ∧
          (f c)^[w.length * P] z = (f c)^[i] (x 1) :=
  by
  have h1 := H.inn 1
  have e : P * (1 + 1) = 2 * P := by ring
  rw [e] at h1
  have h2 := (H.l_io 1 H.hs').1; have h3 := (H.l_io 1 H.hs).2
  rw [e] at h2 h3
  exact ⟨H.word_land hq hi w h2 (H.x_one hq) h1.1, H.word_land hq hi w h3 (H.x_one hq) h1.2⟩

include hq in
/-- the points `x j`, `j ≤ r + 1`, are in the part of the petal at the time `r P` -/
lemma x_es {r j : ℕ} (hj : j ≤ r + 1) : x j ∈ Es c P q K K₂ r := by
  refine ⟨H.mem _, ?_⟩
  have h : ∀ r j, (f c)^[r * P] (x (j + r)) = x j := fun r j => by
    induction r with
    | zero => simp
    | succ r ih => rw [← ih, ← H.step (j + r), iter_add]; congr 2; ring
  rw [mem_preimage]
  rcases Nat.lt_or_ge j (r + 1) with h1 | h1
  · obtain ⟨a, rfl⟩ : ∃ a, r = a + j := ⟨r - j, by omega⟩
    have h2 := h j 0
    rw [Nat.zero_add, H.zero] at h2
    rw [Nat.add_mul, ← iter_add, h2]
    exact H.fr_maps hq a (H.K₂Fr hq H.L₂.I.ymem)
  · obtain rfl : j = 1 + r := by omega
    rw [h]; exact H.x_one hq
end Cx

end MLC.Wv
