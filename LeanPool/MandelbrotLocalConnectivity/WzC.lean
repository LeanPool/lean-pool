/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzB

/-!
# Waves: the trees in the second cover, and the arcs over a side

`notes-review/WaveBd-blueprint.md`, for the assembly F2.

* `pre_tree`: a continuum `T` in a component `B` of a full set `Z` that contains all critical
  values of `f^M` in `B`: **the part of `f^{-M}(T)` in a component of `f^{-M}(Z)` is a full
  continuum.**
* `isT_facts`: the trees of the Wave Lemma are full continua and contain the critical orbit in
  their bush.
* `tsEx`: so `T* = Ts …` is a full continuum in the disk `D` of the second cover, and the cover
  `AC T* (D ∖ T*) Q h` exists.
* `Rm.uniq`: two marks of one ray differ by an integer.
* `ar_le`: the arcs of `Ar` have at most the width of the arcs in the strip.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw
  MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.HC MLC.StarRot
open MLC.Prim (fill)

/-! ## 1. Preimages of trees -/

lemma f_cont (c : ℂ) (k : ℕ) : Continuous (f c)^[k] := (Pseudo.f_iter_diff c k).continuous

/-- the preimage of a full set is full -/
lemma full_pre {Z : Set ℂ} (c : ℂ) (hZ : IsCompact Z) (hf : IsPreconnected Zᶜ) (s : ℕ) :
    IsPreconnected ((f c)^[s] ⁻¹' Z)ᶜ := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    have h1 := (Pb.proper_iter c s).isCompact_preimage hZ
    obtain ⟨R, hR⟩ := h1.isBounded.subset_ball 0
    exact
      PlanarPairs.isPreconnected_preimage (a := c) h1.isClosed.isOpen_compl ih (ρ := R)
        fun z hz h => absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 hz)

/-- the preimage of a connected set in a compact set on which `f` is injective -/
lemma pre_inj {c : ℂ} {X A : Set ℂ} (hX : IsCompact X) (hi : InjOn (f c) X)
    (hA : IsPreconnected A) (h : A ⊆ f c '' X) : IsPreconnected (X ∩ f c ⁻¹' A) :=
  by
  have hf : Continuous (f c) := f_cont c 1
  have h1 : ContinuousOn (invFunOn (f c) X) (f c '' X) :=
    continuousOn_iff_isClosed.2 fun C hC =>
      by
      refine ⟨f c '' (X ∩ C), ((hX.inter_right hC).image hf).isClosed, ?_⟩
      ext w; constructor
      · rintro ⟨hw, hw'⟩
        exact ⟨⟨_, ⟨invFunOn_mem hw', hw⟩, invFunOn_eq hw'⟩, hw'⟩
      · rintro ⟨⟨z, ⟨hz, hz'⟩, rfl⟩, hw'⟩
        exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hz]; exact hz', hw'⟩
  have e : X ∩ f c ⁻¹' A = invFunOn (f c) X '' A :=
    by
    ext z; constructor
    · rintro ⟨hz, hz'⟩; exact ⟨_, hz', hi.leftInvOn_invFunOn hz⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨invFunOn_mem (h hw), by rw [mem_preimage, invFunOn_eq (h hw)]; exact hw⟩
  rw [e]; exact hA.image _ (h1.mono h)

/-- **the preimage of a tree is a tree** -/
theorem pre_tree {c : ℂ} {Z T : Set ℂ} (hZ : IsCompact Z) (hZf : IsPreconnected Zᶜ)
    (hT : IsPreconnected T) (M : ℕ) :
    ∀ x,
      T ⊆ connectedComponentIn Z ((f c)^[M] x) →
        (f c)^[M] x ∈ Z →
          (∀ j < M, (f c)^[j] c ∈ connectedComponentIn Z ((f c)^[M] x) → (f c)^[j] c ∈ T) →
            IsPreconnected (connectedComponentIn ((f c)^[M] ⁻¹' Z) x ∩ (f c)^[M] ⁻¹' T) :=
  by
  have hcpt : ∀ s, IsCompact ((f c)^[s] ⁻¹' Z) := fun s =>
    (Pb.proper_iter c s).isCompact_preimage hZ
  induction M with
  | zero =>
    intro x h1 _ _
    have hEq : connectedComponentIn ((f c)^[0] ⁻¹' Z) x ∩ (f c)^[0] ⁻¹' T = T :=
      inter_eq_right.2 h1
    rwa [hEq]
  | succ M ih =>
    intro x h1 h2 h3
    rw [iterate_succ_apply] at h1 h2 h3
    have hA := ih (f c x) h1 h2 fun j hj => h3 j (by omega)
    set X' := connectedComponentIn ((f c)^[M] ⁻¹' Z) (f c x) with hX'
    set X := connectedComponentIn ((f c)^[M + 1] ⁻¹' Z) x with hX
    have e0 : (f c)^[M + 1] ⁻¹' Z = f c ⁻¹' ((f c)^[M] ⁻¹' Z) := by
      rw [← preimage_comp, ← iterate_succ]
    have hop : IsOpenMap (f c) := by simpa using Pseudo.isOpenMap_iter c 1
    have hpr : IsProperMap (f c) := by simpa using Pb.proper_iter c 1
    have himg : f c '' X = X' := by rw [hX, e0]; exact comp_onto hop hpr (hcpt M) h2
    have hXc : IsCompact X :=
      (hcpt _).of_isClosed_subset (Bd.closed_comp (hcpt _).isClosed)
        (connectedComponentIn_subset _ _)
    by_cases hc : c ∈ X'
    · have h4 : (f c)^[M] c ∈ connectedComponentIn Z ((f c)^[M] (f c x)) := by
        rw [← comp_onto (Pseudo.isOpenMap_iter c M) (Pb.proper_iter c M) hZ h2];
        exact mem_image_of_mem _ hc
      have h5 := pre_conn hA ⟨hc, h3 M (Nat.lt_succ_self M) h4⟩
      have h6 : f c ⁻¹' X' ⊆ X :=
        (pre_conn isPreconnected_connectedComponentIn hc).subset_connectedComponentIn
          (mem_connectedComponentIn h2)
          (by rw [e0]; exact preimage_mono (connectedComponentIn_subset _ _))
      have e : X ∩ (f c)^[M + 1] ⁻¹' T = f c ⁻¹' (X' ∩ (f c)^[M] ⁻¹' T) :=
        by
        ext z; simp only [mem_inter_iff, mem_preimage, iterate_succ_apply]
        exact and_congr_left fun _ => ⟨fun h => himg ▸ mem_image_of_mem _ h, fun h => h6 h⟩
      rw [e]; exact h5
    · have h0 : (0 : ℂ) ∉ X := fun h => hc (himg ▸ ⟨0, h, by simp [f]⟩)
      have hi : InjOn (f c) X :=
        inj_comp (fun z hz => by rw [mem_preimage, iterate_succ_apply] at hz ⊢; rwa [f_neg])
          hXc (comp_full (hcpt _) (full_pre c hZ hZf _) _) h0
      have e : X ∩ (f c)^[M + 1] ⁻¹' T = X ∩ f c ⁻¹' (X' ∩ (f c)^[M] ⁻¹' T) :=
        by
        ext z; simp only [mem_inter_iff, mem_preimage, iterate_succ_apply]
        exact
          and_congr_right fun h =>
            ⟨fun h' => ⟨himg ▸ mem_image_of_mem _ h, h'⟩, fun h' => h'.2⟩
      rw [e]; exact pre_inj hXc hi hA (himg ▸ inter_subset_left)

/-- all that the filled covers need of such a preimage -/
theorem pre_cont {c : ℂ} {Z T : Set ℂ} (hZ : IsCompact Z) (hZf : IsPreconnected Zᶜ)
    (hT : IsCompact T) (hTc : IsConnected T) (hTf : IsPreconnected Tᶜ) (hTn : T.Nontrivial)
    {M : ℕ} {x : ℂ} (h1 : T ⊆ connectedComponentIn Z ((f c)^[M] x)) (h2 : (f c)^[M] x ∈ Z)
    (h3 : ∀ j < M, (f c)^[j] c ∈ connectedComponentIn Z ((f c)^[M] x) → (f c)^[j] c ∈ T) :
    IsCompact (connectedComponentIn ((f c)^[M] ⁻¹' Z) x ∩ (f c)^[M] ⁻¹' T) ∧
      IsConnected (connectedComponentIn ((f c)^[M] ⁻¹' Z) x ∩ (f c)^[M] ⁻¹' T) ∧
        IsPreconnected (connectedComponentIn ((f c)^[M] ⁻¹' Z) x ∩ (f c)^[M] ⁻¹' T)ᶜ ∧
          (connectedComponentIn ((f c)^[M] ⁻¹' Z) x ∩ (f c)^[M] ⁻¹' T).Nontrivial :=
  by
  set X := connectedComponentIn ((f c)^[M] ⁻¹' Z) x with hX
  have hpr := Pb.proper_iter c M
  have hTp := hpr.isCompact_preimage hT
  have hXc : IsClosed X := Bd.closed_comp (hpr.isCompact_preimage hZ).isClosed
  have hon : ∀ w ∈ T, ∃ z ∈ X ∩ (f c)^[M] ⁻¹' T, (f c)^[M] z = w := fun w hw =>
    by
    have h4 : w ∈ (f c)^[M] '' X := by
      rw [hX, comp_onto (Pseudo.isOpenMap_iter c M) hpr hZ h2]; exact h1 hw
    obtain ⟨z, hz, rfl⟩ := h4; exact ⟨z, ⟨hz, hw⟩, rfl⟩
  have hc := pre_tree hZ hZf hTc.isPreconnected M x h1 h2 h3
  obtain ⟨w₀, hw₀⟩ := hTc.nonempty
  obtain ⟨z₀, hz₀, -⟩ := hon w₀ hw₀
  refine ⟨hTp.inter_left hXc, ⟨⟨z₀, hz₀⟩, hc⟩, ?_, ?_⟩
  · have e : X ∩ (f c)^[M] ⁻¹' T = connectedComponentIn ((f c)^[M] ⁻¹' T) z₀ :=
      by
      refine
        Subset.antisymm (hc.subset_connectedComponentIn hz₀ inter_subset_right)
          (subset_inter ?_ (connectedComponentIn_subset _ _))
      rw [hX, connectedComponentIn_eq hz₀.1]
      exact
        connectedComponentIn_mono _
          (preimage_mono (h1.trans (connectedComponentIn_subset _ _)))
    rw [e]; exact comp_full hTp (full_pre c hT hTf M) z₀
  · obtain ⟨a, ha, b, hb, hab⟩ := hTn
    obtain ⟨u, hu, rfl⟩ := hon a ha
    obtain ⟨v, hv, rfl⟩ := hon b hb
    exact ⟨u, hu, v, hv, fun e => hab (e ▸ rfl)⟩

/-! ## 2. The trees of the Wave Lemma -/

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {l a k M i₀ : ℕ} {T : Set ℂ}

lemma pet_of (H : Lvs b c n t t' ρ y) {m : ℕ} (S : Nst c m n t t' y y' K) (h1 : 1 ≤ k)
    (hk : k ≤ m) : Pet c (n k) (y k) (K k) :=
  by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have C := H.ch (j + 1) (by omega)
  exact
    exists_pet (C.po j (by omega)) (C.mem j (by omega)).1 (C.mem j (by omega)).2
      (S.lv _ h1 hk)

/-- the petals of the bush `a`: `f^i (K l)` is the petal `i + 1` -/
lemma petal_bsh (H : Lvs b c n t t' ρ y) {m : ℕ} (S : Nst c m n t t' y y' K) (h1 : 1 ≤ l)
    (hk : l ≤ m) {i : ℕ} (hi : (i + 1) % n (l - 1) = a % n (l - 1)) :
    (f c)^[i] '' K l ⊆ Bsh c (n (l - 1)) (n l) a := fun z hz =>
  (mem_bsh' (H.ch l h1)).2 ⟨i + 1, hi, by rw [(pet_of H S h1 hk).succ]; exact hz⟩

/-- **the trees**: full continua in the bush `a`, that contain the critical orbit in it -/
theorem isT_facts (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (h1 : 1 ≤ l)
    (hT : IsT c n t t' y y' l a k M i₀ T) :
    IsCompact T ∧
      IsConnected T ∧
        IsPreconnected Tᶜ ∧
          T.Nontrivial ∧
            T ⊆ Bsh c (n (l - 1)) (n l) a ∧
              ∀ j, (f c)^[j] c ∈ Bsh c (n (l - 1)) (n l) a → (f c)^[j] c ∈ T :=
  by
  obtain ⟨hk, hi, rfl⟩ := hT
  have C := H.ch l h1
  have k1 : l < k := by omega
  have k2 : k + 1 ≤ l + 3 := by omega
  have L := S.lv k (by omega) (by omega)
  have Ll := S.lv l h1 (by omega)
  have hsub := (Ll.K_sub L (S.mono k1 (by omega))).1
  obtain ⟨b1, b2, b3, -⟩ := bsh_cont C a
  have hM : n (l - 1) ∣ M ∧ M ∣ n k ∧ 0 < M :=
    by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨dvd_rfl, H.dvd (by omega), H.pos _⟩
    · exact ⟨H.dvd (by omega), H.dvd (by omega), H.pos _⟩
  have hpet : (f c)^[i₀] '' K k ⊆ Bsh c (n (l - 1)) (n l) a :=
    (image_mono hsub).trans (petal_bsh H S h1 (by omega) hi)
  have hcK : c ∈ K k := L.I.cmem
  obtain ⟨r1, r2, r3, -, -, r6, -⟩ :=
    tree c (n k) (t k) (t' k) (y k) (y' k) (K k) (Bsh c (n (l - 1)) (n l) a) M i₀ L
      (fun j e => crit_off L (S.lv (k + 1) (by omega) k2) (S.mono (by omega) k2) j 0 e)
      hM.2.2 hM.2.1 b1 b2 b3
      (fun z hz => by rw [Tn.fill_eq]; exact Pt.lit_gr C (Pt.bsh_lit C a hz))
      (fun z hz =>
        by
        have h2 := Pt.bsh_iter C a M ▸ mem_image_of_mem (f c)^[M] hz
        obtain ⟨r, hr⟩ := hM.1
        rwa [hr, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hr] at h2)
      ⟨_, hpet (mem_image_of_mem _ hcK), mem_image_of_mem _ hcK⟩ _ rfl
  refine
    ⟨r1, r2, r3, ?_, fun z hz => hz.1, fun j hj => r6 j ⟨mem_image_of_mem _ hcK, hj⟩⟩
      -- the petal `i₀ + 1` of level `k` has more than one point
  have hy : (f c)^[i₀] c ≠ (f c)^[i₀] (y k) := fun e =>
    crit_off L (S.lv (k + 1) (by omega) k2) (S.mono (by omega) k2) i₀ i₀ e
  have h5 : ((f c)^[i₀] '' K k).Nontrivial :=
    ⟨_, mem_image_of_mem _ hcK, _, mem_image_of_mem _ L.I.ymem, hy⟩
  exact h5.mono fun z hz => r6 i₀ ⟨hz, hpet hz⟩
end

/-! ## 3. The tree in the second cover -/

/-- the cover of the complement of a full continuum in a disk -/
lemma exists_ac {D A : Set ℂ} (hD : IsOpen D) (hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hA : A ⊆ D) (h1 : IsCompact A) (h2 : IsConnected A)
    (h3 : IsPreconnected Aᶜ) (h4 : A.Nontrivial) : ∃ h Q, AC A (D \ A) Q h :=
  by
  obtain ⟨h, Q, -, X⟩ :=
    Pw.exists_annular_family hD hDc hb (ι := Unit) (K := fun _ => A) (fun _ => h1)
      (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun i j hij => absurd rfl hij)
      (fun _ => hA) ()
  rw [iUnion_const] at X; exact ⟨h, Q, X⟩

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {J l p a s k M i₀ : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ}
  {T : Set ℂ}

/-- **`T*` is a full continuum in `D`, and its cover exists** -/
theorem tsEx (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is) (S : Nst c (l + 3)
    n t t' y y' K) (ha : Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0)
    (hS : Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
        (hT : IsT c n t t' y y' l a k M i₀ T) :
    IsCompact (Ts c n l p pr s D K' r T) ∧ IsConnected (Ts c n l p pr s D K' r T)
        ∧ IsPreconnected (Ts c n l p pr s D K' r T)ᶜ ∧ (Ts c n l p pr s D K' r T).Nontrivial ∧
      ∃ h Q, AC (Ts c n l p pr s D K' r T) (D \ Ts c n l p pr s D K' r T) Q h := by
  have h1 := Z.one_le
  have Cl := H.ch l h1
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := isT_facts H S h1 hT
  obtain ⟨x, hx⟩ := (bsh_cont Cl a).2.1.nonempty
  have hd : n (l - 1) ∣ s * n l := (H.dvd (Nat.sub_le l 1)).mul_left s
  have he : (f c)^[s * n l] x ∈ Bsh c (n (l - 1)) (n l) a := by
    have h2 := Pt.bsh_iter Cl a (s * n l) ▸ mem_image_of_mem (f c)^[s * n l] hx
    obtain ⟨r, hr⟩ := hd
    rwa [hr, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hr] at h2
  have hcomp := bsh_comp Cl he
  have : NeZero (n (l - 1)) := ⟨(H.pos _).ne'⟩
  obtain ⟨D', G⟩ := cage_chain Cl
  have hfull : IsPreconnected (Lit c (n l))ᶜ := by rw [lit_iUnion Cl]; exact G.full_s 0
  have key := pre_cont (M := s * n l) (x := x) (Pt.lit_cpt Cl) hfull t1 t2 t3 t4
      (by rw [hcomp]; exact t5) (Pt.bsh_lit Cl _ he) (fun j _ hj => t6 j (hcomp ▸ hj))
  rw [← cmp_eq H h1 hx] at key
  -- two copies: in `Y`, and in `D`
  obtain ⟨g, Pg, Eg, F⟩ := Z.proj.cover (s * p)
  have hM : n (J - 1) * (s * p) = s * n l := by rw [← Z.per]; ring
  have hJ : J ≤ l - 1 + 1 := by have := Z.le; omega
  have hsub : Cmp c n l a (s * n l) ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 (s * p) := by
    have h2 := comp_yk H (m := l - 1) hM hJ (yk_le (base_inv H J _) (s * p) (ha hx))
    rw [Nat.sub_add_cancel h1] at h2
    rw [cmp_eq H h1 hx]; exact h2
  obtain ⟨c1, c2, c3, c4, -⟩ := F.copy (inter_subset_left.trans hsub) key.1 key.2.1 key.2.2.1
      key.2.2.2
  obtain ⟨d1, d2, d3, d4, -⟩ := hS.copy (inter_subset_inter_right _ (preimage_mono
      inter_subset_left)) c1 c2 c3 c4
  have e : K' ∩ r ⁻¹' (Y (s * p) ∩ pr (s * p) ⁻¹' (Cmp c n l a (s * n l) ∩ (f c)^[s * n l] ⁻¹' T))
      = Ts c n l p pr s D K' r T := by
    ext z; constructor
    · rintro ⟨hz, h2, -, h3⟩; exact ⟨hz, h3⟩
    · rintro ⟨hz, h3⟩
      have h2 := hS.img ▸ mem_image_of_mem r hz
      exact ⟨hz, h2.1, h2.2, h3⟩
  rw [e] at d1 d2 d3 d4
  exact ⟨d1, d2, d3, d4, exists_ac hS.d_open hS.d_conn hS.bdd (inter_subset_left.trans hS.sub)
      d1 d2 d3 d4⟩

/-! ## 4. Marks -/

/-- **two marks of one ray differ by an integer** -/
theorem Rm.uniq (Z : Stage c n J l p U C L Y pr fs is)
    (hS : Snd c n l a (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    {A : Set ℂ} (hA : A ⊆ K') {h : ℝ} {Q : ℂ → ℂ} (X : AC A (D \ A) Q h) {θ u u' : ℝ}
    (h1 : Rm c (fun z => pr (s * p) (r z)) Q h θ u)
    (h2 : Rm c (fun z => pr (s * p) (r z)) Q h θ u') : ∃ k : ℤ, u' = u + k :=
  by
  obtain ⟨g, Pg, Eg, F⟩ := Z.proj.cover (s * p)
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  obtain ⟨O', q1, q2, q3, q4⟩ := hS.near
  obtain ⟨ε₀, e1, e2⟩ := X.inj
  have hop : IsOpen (O' ∩ r ⁻¹' O) :=
    (hS.holo.continuousOn.mono q3).isOpen_inter_preimage q1 o1
  have hK : A ⊆ O' ∩ r ⁻¹' O := fun z hz =>
    ⟨q2 (hA hz), o2 (hS.img ▸ mem_image_of_mem r (hA hz)).1⟩
  obtain ⟨ε₁, e3, e4⟩ := X.low _ hop hK
  obtain ⟨δ, d1, g₁, -, d3, d4⟩ := h1
  obtain ⟨δ', d1', g₂, -, d3', d4'⟩ := h2
  have him :
    ∀ {g : ℝ → ℂ} {x : ℝ},
      Tendsto g (𝓝[>] 0) (𝓝 (x : ℂ)) → ∀ᶠ y in 𝓝[>] (0 : ℝ), (g y).im < min ε₀ ε₁ :=
    fun hg => by
    have h3 := (continuous_im.tendsto _).comp hg
    rw [ofReal_im] at h3
    exact h3.eventually (gt_mem_nhds (lt_min e1 e3))
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), g₂ y - g₁ y ∈ range fun k : ℤ => (k : ℂ) :=
    by
    filter_upwards [him d4, him d4', Ioo_mem_nhdsGT d1, Ioo_mem_nhdsGT d1'] with y a1 a2 a3
      a4
    obtain ⟨b1, b2⟩ := d3 y a3
    obtain ⟨b1', b2'⟩ := d3' y a4
    have c1 := e4 _ b1 (a1.trans_le (min_le_right _ _))
    have c2 := e4 _ b1' (a2.trans_le (min_le_right _ _))
    have h3 : Q (g₁ y) = Q (g₂ y) := q4 c1.1 c2.1 (o4 c1.2 c2.2 (b2.trans b2'.symm))
    obtain ⟨m, hm⟩ :=
      e2 _ b1 _ b1' (a1.trans_le (min_le_left _ _)) (a2.trans_le (min_le_left _ _)) h3
    exact ⟨m, by rw [hm]; ring⟩
  have hcl : IsClosed (range fun k : ℤ => (k : ℂ)) := Complex.isClosed_range_intCast
  obtain ⟨m, hm⟩ := hcl.mem_of_tendsto (d4'.sub d4) hev
  refine ⟨m, ?_⟩
  have h3 : ((m : ℝ) : ℂ) = ((u' - u : ℝ) : ℂ) := by push_cast; exact hm
  have := ofReal_inj.1 h3
  linarith

/-- **the width of the arcs over a side in `U m`** -/
theorem ar_le (Z : Stage c n J l p U C L Y pr fs is) (hS : Snd c n l a (s * n l) (U (s * p))
    (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E) {A : Set ℂ} (hA : A ⊆ K') {h : ℝ} {Q : ℂ → ℂ}
    (X : AC A (D \ A) Q h) {I : ℝ × ℝ} {B : ℝ≥0∞}
    (hB : ∀ u v, Rm c (fun z => pr (s * p) (r z)) Q h I.2 u → Rm c (fun z => pr (s * p) (r z))
        Q h I.1 v → u < v → v < u + 1 →
      pw {g | In g (S h) ∧ ∃ x y : ℝ, x ≤ u ∧ v ≤ y ∧ y ≤ x + 1 ∧ Tendsto g.γ (𝓝[>] g.a)
          (𝓝 (x : ℂ)) ∧ Tendsto g.γ (𝓝[<] g.b) (𝓝 (y : ℂ))} ≤ B) : pw {κ | Ar c p pr s r Q h I
          κ} ≤ 2 * B := by
  by_cases hne : ∃ u v, Rm c (fun z => pr (s * p) (r z)) Q h I.2 u ∧ Rm c (fun z => pr (s * p)
      (r z)) Q h I.1 v ∧ u < v ∧ v < u + 1
  swap
  · have : {κ | Ar c p pr s r Q h I κ} = ∅ := eq_empty_of_forall_notMem fun κ ⟨u, v, h1, h2,
      h3, h4, _⟩ => hne ⟨u, v, h1, h2, h3, h4⟩
    rw [this, pw_empty]; exact zero_le
  obtain ⟨u, v, h1, h2, h3, h4⟩ := hne
  set Γ : Set Cv := {g | In g (S h) ∧ ∃ x y : ℝ, x ≤ u ∧ v ≤ y ∧ y ≤ x + 1 ∧ Tendsto g.γ (𝓝[>]
      g.a) (𝓝 (x : ℂ)) ∧ Tendsto g.γ (𝓝[<] g.b) (𝓝 (y : ℂ))} with hΓ
  have hB := hB u v h1 h2 h3 h4
  set G : ℂ → ℂ := fun z => r (Q z) with hG
  have hD : IsOpen D := hS.d_open
  have mQ : MapsTo Q (Funnel.S h) D := fun z hz => (X.maps hz).1
  have dG : DifferentiableOn ℂ G (Funnel.S h) := hS.holo.comp X.diff mQ
  have nG : ∀ z ∈ Funnel.S h, deriv G z ≠ 0 := fun z hz => by
    have a1 := (hS.holo.differentiableAt (hD.mem_nhds (mQ hz))).hasDerivAt
    have a2 := (X.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
    have a3 := a1.comp z a2
    rw [show deriv G z = deriv r (Q z) * deriv Q z from a3.deriv]
    exact mul_ne_zero (hS.imm _ (mQ hz)) (X.deriv_ne z hz)
  have cG : {z ∈ Funnel.S h | deriv G z = 0}.Countable := by
    rw [show {z ∈ Funnel.S h | deriv G z = 0} = ∅ from eq_empty_of_forall_notMem fun z hz =>
        nG z hz.1 hz.2]; exact countable_empty
  -- the arcs in the one direction
  have key : pw {κ | ∃ g ∈ Γ, Img G g κ} ≤ B := (w3 (Γ' := Γ) (isOpen_S h) dG cG (fun g hg =>
      hg.1) (by rintro κ ⟨g, hg, hi⟩; exact ⟨g, hg, κ, hi, Part.refl κ⟩)).trans hB
  have hsub : {κ | Ar c p pr s r Q h I κ} ⊆ {κ | ∃ g ∈ Γ, Img G g κ} ∪ {κ | ∃ g ∈ Γ,
      Img G g (rev κ)} := by
    rintro κ ⟨u', v', m1, m2, m3, m4, g, g1, ⟨x, y, x1, x2, x3, x4, x5⟩, hi⟩
    obtain ⟨i, rfl⟩ := Rm.uniq Z hS hA X h1 m1
    obtain ⟨j, rfl⟩ := Rm.uniq Z hS hA X h2 m2
    have hij : i = j := by
      have a1 : (i : ℝ) < j + 1 := by linarith
      have a2 : (j : ℝ) < i + 1 := by linarith
      have a3 : i < j + 1 := by exact_mod_cast a1
      have a4 : j < i + 1 := by exact_mod_cast a2
      omega
    subst hij
    -- move the arc back
    have hT : DifferentiableOn ℂ (fun z : ℂ => z + ((-i : ℤ) : ℂ)) (Funnel.S h) := by fun_prop
    have hm := g.map_img (isOpen_S h) hT g1
    set g' := g.map (isOpen_S h) hT g1 with hg'
    have hs : ∀ τ ∈ Ioo g.a g.b, g'.γ τ = g.γ τ + ((-i : ℤ) : ℂ) := fun τ hτ => hm.2.2 τ hτ
    have lim : ∀ {l : Filter ℝ} {x : ℝ}, Tendsto g.γ l (𝓝 (x : ℂ)) → (∀ᶠ τ in l,
        τ ∈ Ioo g.a g.b) → Tendsto g'.γ l (𝓝 ((x - i : ℝ) : ℂ)) := fun h5 h6 => by
      have h7 := h5.add_const (((-i : ℤ) : ℂ))
      rw [show ∀ x : ℝ, (x : ℂ) + ((-i : ℤ) : ℂ) = ((x - i : ℝ) : ℂ) from fun x => by
          push_cast; ring] at h7
      exact h7.congr' (h6.mono fun τ hτ => (hs τ hτ).symm)
    have g'Γ : g' ∈ Γ := by
      refine ⟨fun τ hτ => by rw [hs τ hτ]; exact CanonProof.add_mem (g1 τ hτ) _, x - i, y - i,
          by linarith, by linarith, by linarith, ?_, ?_⟩
      · exact lim x4 (Ioo_mem_nhdsGT g.lt)
      · exact lim x5 (Ioo_mem_nhdsLT g.lt)
    have tr : ∀ {κ}, Img G g κ → Img G g' κ := fun {κ} h5 => ⟨h5.1, h5.2.1, fun τ hτ => by
      rw [h5.2.2 τ hτ, hs τ hτ]; exact congrArg r (Pw.per_int X.period _ _ (g1 τ hτ)).symm⟩
    exact hi.imp (fun h5 => ⟨g', g'Γ, tr h5⟩) fun h5 => ⟨g', g'Γ, tr h5⟩
  calc _ ≤ _ := pw_mono hsub
    _ ≤ _ := pw_union_le _ _
    _ ≤ B + B := add_le_add key ((pw_rev fun κ hκ => hκ).trans key)
    _ = 2 * B := (two_mul B).symm
end

end MLC.Wv
