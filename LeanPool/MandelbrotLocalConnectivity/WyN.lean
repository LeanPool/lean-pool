/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyM
public import LeanPool.MandelbrotLocalConnectivity.WdI
public import LeanPool.MandelbrotLocalConnectivity.WvO
public import LeanPool.MandelbrotLocalConnectivity.WyH

/-!
# The Wave Lemma, part N: the assembly

* `EtEx`, `Place`, `Ord`: the three statements about strips and marks that are used.
* `low_width`: the height of the strip is at least `1 / w`.
* `side_place`: the boundary values of `η` over one side of the big preimage.
* `waveLem_of`: **the Wave Lemma from these three statements.**
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Wd MLC.Wv MLC.StarRot
open MLC.Btt (Rb)
open MLC.Prim (fill)

/-- the map of the strips of two continua `A ⊆ A'` in one disk -/
def EtEx : Prop :=
  ∀ (c : ℂ) (D : Set ℂ) (r : ℂ → ℂ) (A A' : Set ℂ) (E P : ℂ → ℂ) (h h' : ℝ),
    Dsk c D r A' E h →
      Dsk c D r A P h' → A ⊆ A' → ∃ η, Et η h h' 1 ∧ ∀ z ∈ S h, P (η z) = E z

/-- a ray with its mark between those of two rays has its angle between theirs -/
def Ord : Prop :=
  ∀ (c : ℂ) (D A : Set ℂ) (r Q : ℂ → ℂ) (h : ℝ),
    c ∈ M →
      Dsk c D r A Q h →
        ∀ θ₁ θ₂ θ u v x : ℝ,
          θ₁ < θ₂ →
            θ₂ < θ₁ + 1 →
              Rm c r Q h θ₂ u →
                Rm c r Q h θ₁ v →
                  u < v →
                    v < u + 1 → Rm c r Q h θ x → u < x → x < v → ∃ k : ℤ, θ + k ∈ Icc θ₁ θ₂

/--
the boundary values of `η` over the side `X` of `A'` lie between the marks of the larger side `I`
of `A`
-/
def Place : Prop :=
  ∀ (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (K : Set ℂ) (D : Set ℂ) (r : ℂ → ℂ) (A A' : Set ℂ)
    (E P η : ℂ → ℂ) (h h' : ℝ),
    c ∈ M →
      Rg.Lv c n t t' y y' K →
        Dsk c D r A' E h →
          Dsk c D r A P h' →
            A ⊆ A' →
              Et η h h' 1 →
                (∀ z ∈ S h, P (η z) = E z) →
                  ∀ i < n,
                    (f c)^[i] '' K ⊆ r '' A →
                      ∀ X I : ℝ × ℝ,
                        Side c ((f c)^[i] '' K) (r '' A') X.1 X.2 →
                          Side c ((f c)^[i] '' K) (r '' A) I.1 I.2 →
                            I.1 ≤ X.1 →
                              X.2 ≤ I.2 →
                                ∀ a b u v : ℝ,
                                  Rm c r E h X.2 a →
                                    Rm c r E h X.1 b →
                                      a < b →
                                        b < a + 1 →
                                          Rm c r P h' I.2 u →
                                            Rm c r P h' I.1 v →
                                              u < v →
                                                v < u + 1 →
                                                  ∃ j : ℤ,
                                                    ∀ s ∈ Ioo a b,
                                                      ∃ s' ∈ Icc (u + j) (v + j),
                                                        Tendsto η (𝓝[S h] (s : ℂ))
                                                          (𝓝 (s' : ℂ))

/-- the scaling of a map of strips -/
lemma et_scale {η : ℂ → ℂ} {h h' : ℝ} {e : ℕ} (he : 0 < e) (H : Et η (h / e) h' 1) :
    Et (fun z => η (z / e)) h h' e :=
  by
  have h0 : (0 : ℝ) < e := by exact_mod_cast he
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have im : ∀ z : ℂ, (z / (e : ℂ)).im = z.im / e := fun z => by
    rw [← ofReal_natCast, div_ofReal_im]
  have hh : 0 < h := by have := mul_pos H.h0 h0; rwa [div_mul_cancel₀ _ h0.ne'] at this
  refine
    ⟨hh, H.h0', he, H.hol.comp (by fun_prop) fun z hz => div_mem he hz, fun x hx y hy e' =>
      ?_, fun z hz => H.maps (div_mem he hz), fun z hz => ?_, fun ε hε => ?_, ?_, ?_⟩
  · have := H.inj (div_mem he hx) (div_mem he hy) e'
    field_simp at this; exact this
  · have := H.per _ (div_mem he hz)
    simp only [Nat.cast_one] at this
    rw [add_div, div_self hc, this]
  · obtain ⟨δ, d0, h1⟩ := H.top ε hε
    refine ⟨δ * e, by positivity, fun z hz h2 => h1 _ (div_mem he hz) ?_⟩
    rw [im, lt_div_iff₀ h0, sub_mul, div_mul_cancel₀ _ h0.ne']; exact h2
  · obtain ⟨ε, e0, h1⟩ := H.cov
    refine ⟨ε, e0, fun w hw h2 => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h1 w hw h2
    exact ⟨e * z, mul_mem he hz, by simp only; rw [mul_div_cancel_left₀ _ hc]⟩
  · obtain ⟨ε, e0, δ, d0, h1⟩ := H.low
    refine ⟨ε, e0, δ * e, by positivity, fun z hz h2 => h1 _ (div_mem he hz) ?_⟩
    rw [im, div_lt_iff₀ h0]; exact h2

lemma ac_le {K Y : Set ℂ} {P R : ℂ → ℂ} {h m : ℝ} (A : AC K Y P h) (B : AC K Y R m)
    (hd : Disjoint K Y) : m ≤ h :=
  by
  obtain ⟨J, J1, J2⟩ :=
    A.lift_LM hd B.h_pos B.diff.continuousOn (fun z hz => B.maps hz) B.period B.low B.inj
      B.onto ⟨1, one_pos, B.diff.mono inter_subset_left⟩
  exact
    Height.le_of_hol B.h_pos
      ⟨A.lift_diff (isOpen_S m) B.diff J1.cont J1.maps J2, J1.period, J1.maps, J1.lower⟩

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {l a k M i₀ : ℕ} {T : Set ℂ} {U Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}

/-- **the height of the strip is at least `1 / w`** -/
theorem low_width (H : Lvs b c n t t' ρ y) (h1 : 1 ≤ l) (hL : Low c n l a U Y pr fs is)
    {A : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A) (hAf : IsPreconnected Aᶜ)
    (hAn : A.Nontrivial) (hAY : A ⊆ Y 0) {h : ℝ} {Q : ℂ → ℂ} (hQ : AC A (U 0 \ A) Q h)
    (hi : ∀ z ∈ S h, ∀ w ∈ S h, Q z = Q w → ∃ i : ℤ, w = z + i) {w : ℝ}
    (hw : Wat c n (l - 1) w) : 1 / h ≤ w :=
  by
  obtain ⟨b₀, c₀, p, hp, C, hb, X⟩ := hL
  have Cl := H.ch l h1
  have hl : l - 1 + 1 = l := by omega
  obtain ⟨h₀, P₀, A₀, rfl⟩ := hw
  rw [hl] at A₀
  obtain ⟨g, P, E, F⟩ :=
    X.proj.cover
      0
        -- the cover at the bush `a`
  have : NeZero (n (l - 1)) := ⟨(H.pos _).ne'⟩
  obtain ⟨h₂, P₂, A₂⟩ := (cyc_bush Cl).covers (a : ZMod (n (l - 1)))
  have e1 :
    Bsh c (n (l - 1)) (n l) (a : ZMod (n (l - 1))).val = Bsh c (n (l - 1)) (n l) a := by
    rw [ZMod.val_natCast, bsh_mod]
  rw [e1, ← lit_iUnion Cl] at A₂
  have h2 :=
    (width_bush Cl a A₀ A₂).2
      -- it has the height `g`
  have eU : Uk (f c)^[n (l - 1)] (Om c 0) 0 = {z | Gr c z < 1} := om_zero
  have eK : Kk (f c)^[n (l - 1)] (Lit c (n l)) 0 = Lit c (n l) := rfl
  have G := F.ac
  rw [yk0 H h1 hb, eU, eK] at G
  have hs : Bsh c (n (l - 1)) (n l) a ⊆ Lit c (n l) := fun z hz => Pt.bsh_lit Cl a hz
  have hO : IsOpen ({z | Gr c z < 1} \ Lit c (n l)) :=
    by
    refine IsOpen.sdiff ?_ (Pt.lit_cpt Cl).isClosed
    exact isOpen_lt (dynM H.mem).gc continuous_const
  have hCn : IsConnected ({z | Gr c z < 1} \ Lit c (n l)) :=
    by
    have := ((convex_S g).isPreconnected.image P G.diff.continuousOn)
    have e : P '' S g = {z | Gr c z < 1} \ Lit c (n l) :=
      Subset.antisymm (image_subset_iff.2 G.maps) fun y hy => G.surj y hy
    rw [e] at this
    exact ⟨⟨_, G.maps (mid_mem G.h_pos)⟩, this⟩
  have h3 : h₂ ≤ g :=
    ac_le G (FunnelFacts.AC_of A₂ hO hCn)
      (disjoint_left.2 fun z hz hz' => hz'.2 (hs hz))
        -- the smaller continuum
  have h5 : (Y 0).Nontrivial :=
    by
    have h6 : (pr 0 '' Y 0).Nontrivial := by rw [F.img]; exact F.k_nt
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := h6
    exact ⟨u, hu, v, hv, fun e => huv (e ▸ rfl)⟩
  have h4 : g ≤ h :=
    ac_in (X.tower.opn 0) ⟨F.cpt, F.conn, F.full, h5⟩ ⟨hA, hAc, hAf, hAn⟩ hAY F.sub F.e_ac
      hQ hi
  exact (one_div_le_one_div_of_le A₂.pos (h3.trans h4)).trans h2

/-- the petals of the tree -/
lemma pet_sub (H : Lvs b c n t t' ρ y) (St : Nst c (l + 3) n t t' y y' K) (h1 : 1 ≤ l)
    (hT : IsT c n t t' y y' l a k M i₀ T) {i : ℕ} (hi : i % M = i₀ % M) :
    (f c)^[i] '' K k ⊆ T := by
  obtain ⟨hk, hi', rfl⟩ := hT
  have C := H.ch l h1
  have k1 : l < k := by omega
  have L := St.lv k (by omega) (by omega)
  have Ll := St.lv l h1 (by omega)
  have hsub := (Ll.K_sub L (St.mono k1 (by omega))).1
  obtain ⟨b1, b2, b3, -⟩ := bsh_cont C a
  have hM : n (l - 1) ∣ M ∧ M ∣ n k ∧ 0 < M :=
    by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨dvd_rfl, H.dvd (by omega), H.pos _⟩
    · exact ⟨H.dvd (by omega), H.dvd (by omega), H.pos _⟩
  have hpet : ∀ i, i % M = i₀ % M → (f c)^[i] '' K k ⊆ Bsh c (n (l - 1)) (n l) a :=
    fun i hi =>
    (image_mono hsub).trans
      (petal_bsh H St h1 (by omega)
        (by
          rw [← hi']
          exact (Nat.ModEq.of_dvd hM.1 (show i ≡ i₀ [MOD M] from hi)).add_right 1))
  have hcK : c ∈ K k := L.I.cmem
  obtain ⟨-, -, -, -, -, r6, -⟩ :=
    tree c (n k) (t k) (t' k) (y k) (y' k) (K k) (Bsh c (n (l - 1)) (n l) a) M i₀ L
      (fun j e =>
        crit_off L (St.lv (k + 1) (by omega) (by omega)) (St.mono (by omega) (by omega)) j 0
          e)
      hM.2.2 hM.2.1 b1 b2 b3
      (fun z hz => by rw [Tn.fill_eq]; exact Pt.lit_gr C (Pt.bsh_lit C a hz))
      (fun z hz =>
        by
        have h2 := Pt.bsh_iter C a M ▸ mem_image_of_mem (f c)^[M] hz
        obtain ⟨r, hr⟩ := hM.1
        rwa [hr, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hr] at h2)
      ⟨_, hpet i₀ rfl (mem_image_of_mem _ hcK), mem_image_of_mem _ hcK⟩ _ rfl
  exact fun z hz => r6 i ⟨hz, hpet i hi hz⟩
end

lemma side_mono {c : ℂ} {W T T' : Set ℂ} {u u' : ℝ} (h : T' ⊆ T) (H : Side c W T u u') :
    Side c W T' u u' :=
  by
  obtain ⟨h1, h2, z, hz, z', hz', h3, h4, h5⟩ := H
  exact ⟨h1, h2, z, hz, z', hz', h3, h4, h5.mono_left h⟩

section
variable {c : ℂ} {n : ℕ → ℕ} {l k N e : ℕ} {T T' A' : Set ℂ} {U : ℕ → Set ℂ}
  {pr fs : ℕ → ℂ → ℂ} {Q E P χ η : ℂ → ℂ} {h h' : ℝ} {β : ℝ ≃o ℝ}

/-- **the boundary values of `η` over one side of the big preimage** -/
theorem side_place (hO : Ord) (hPl : Place) (hc : c ∈ M) {A : Set ℂ} (C : Dsk c (U 0) (pr 0)
    A Q h) (B : Big c n l k T U pr fs Q h N e T' A' E P χ h' β) {m : ℕ} {τ τ' : ℝ} {q q' : ℂ}
    {K : Set ℂ} (L : Rg.Lv c m τ τ' q q' K)
    (hη : Et η (h / e) h' 1) (hηE : ∀ z ∈ S (h / e), P (η z) = E z) {i : ℕ} (hi : i < m)
        (hW : (f c)^[i] '' K ⊆ T) {I X : ℝ × ℝ} (sI : Side c ((f c)^[i] '' K) T I.1 I.2)
        (sX : Side c ((f c)^[i] '' K) ((f c)^[2 * n k] ⁻¹' T) X.1 X.2)
    (h1 : I.1 ≤ X.1) (h2 : X.2 ≤ I.2) (hon : Onto (2 * n k) X I) {u v : ℝ} (hu : Rm c (pr 0)
        Q h I.2 u) (hv : Rm c (pr 0) Q h I.1 v) (huv : u < v) (hvu : v < u + 1) :
    ∃ ja : ℤ, Rm c (pr N) E (h / e) X.2 ((u + ja) / e) ∧ ∀ s ∈ Ioo (u + ja) (v + ja),
        ∃ s' ∈ Icc (β.symm u) (β.symm v), Tendsto (fun z => η (z / e)) (𝓝[S h] (s : ℂ))
        (𝓝 (s' : ℂ)) := by
  have h0 : (0 : ℝ) < e := by exact_mod_cast B.e0
  obtain ⟨A₀, o1, o2⟩ := hon
  have p2 : (0 : ℝ) < 2 ^ (2 * n k) := by positivity
  have hWA : (f c)^[i] '' K ⊆ pr N '' A' := by rw [B.img]; exact hW
  have hWT : (f c)^[i] '' K ⊆ pr N '' T' := hWA.trans (image_mono B.sub)
  have sX' := side_mono (show pr N '' T' ⊆ (f c)^[2 * n k] ⁻¹' T from image_subset_iff.2 B.bimg) sX
  have sI' : Side c ((f c)^[i] '' K) (pr N '' A') I.1 I.2 := by rw [B.img]; exact sI
  obtain ⟨x1, x2, z, hz, z', hz', l1, l2, -⟩ := sX
  obtain ⟨i1, i2, -⟩ := sI
  -- the marks of `X`
  obtain ⟨a, ha⟩ := B.big.exists_mark hc (hWT hz') l2
  obtain ⟨b₀, hb₀⟩ := B.big.exists_mark hc (hWT hz) l1
  obtain ⟨b, hb, hab, hba⟩ : ∃ b, Rm c (pr N) E (h / e) X.1 b ∧ a < b ∧ b ≤ a + 1 := by
    refine ⟨b₀ + ((1 - ⌈b₀ - a⌉ : ℤ) : ℝ), hb₀.shift B.big.ac.period _, ?_, ?_⟩
    · push_cast; linarith [Int.ceil_lt_add_one (b₀ - a)]
    · push_cast; linarith [Int.le_ceil (b₀ - a)]
  -- downstairs
  have down : ∀ {θ θ' x : ℝ}, 2 ^ (2 * n k) * θ = θ' + A₀ → Rm c (pr N) E (h / e)
      θ x → Rm c (pr 0) Q h θ' (e * x) := fun hθ hx => rm_int A₀ (hθ ▸ mark_e hc B hx)
  obtain ⟨ja, hja⟩ := C.uniq hu (down o2 ha)
  obtain ⟨jb, hjb⟩ := C.uniq hv (down o1 hb)
  have g1 : ja ≤ jb := by
    have : (e : ℝ) * a < e * b := mul_lt_mul_of_pos_left hab h0
    have : (ja : ℝ) < jb + 1 := by linarith
    have : ja < jb + 1 := by exact_mod_cast this
    omega
  have g2 : b < a + 1 := by
    refine lt_of_le_of_ne hba fun h3 => ?_
    have h4 : v - u = ((ja + e - jb : ℤ) : ℝ) := by push_cast; rw [h3] at hjb; linarith
    have h5 : (0 : ℝ) < ((ja + e - jb : ℤ) : ℝ) := by rw [← h4]; linarith
    have h6 : ((ja + e - jb : ℤ) : ℝ) < 1 := by rw [← h4]; linarith
    have h5 : 0 < ja + e - jb := by exact_mod_cast h5
    have h6 : ja + e - jb < 1 := by exact_mod_cast h6
    omega
  have g3 : jb = ja := by
    by_contra hne
    have h3 : (ja : ℝ) + 1 ≤ jb := by exact_mod_cast (show ja + 1 ≤ jb by omega)
    have hu' := hu.shift C.ac.period (ja + 1)
    obtain ⟨θ', j, hj, hθ⟩ := mark_e_lift hc B hu'
    have q1 : a < (u + ((ja + 1 : ℤ) : ℝ)) / e := by rw [lt_div_iff₀ h0]; push_cast; linarith
    have q2 : (u + ((ja + 1 : ℤ) : ℝ)) / e < b := by rw [div_lt_iff₀ h0]; push_cast; linarith
    obtain ⟨r, r1, r2⟩ := hO c _ _ _ _ _ hc B.big X.1 X.2 θ' a b _ x1 x2 ha hb hab g2 hθ q1 q2
    have r3 := mul_le_mul_of_nonneg_left r1 p2.le
    have r4 := mul_le_mul_of_nonneg_left r2 p2.le
    rw [mul_add, hj] at r3 r4
    have r5 : (I.2 : ℝ) + j + 2 ^ (2 * n k) * r = I.2 + A₀ := by
      have e1 : ((j + 2 ^ (2 * n k) * r - A₀ : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
      have e2 : (-1 : ℝ) < ((j + 2 ^ (2 * n k) * r - A₀ : ℤ) : ℝ) := by push_cast; linarith
      have e1 : j + 2 ^ (2 * n k) * r - A₀ ≤ 0 := by exact_mod_cast e1
      have e2 : -1 < j + 2 ^ (2 * n k) * r - A₀ := by exact_mod_cast e2
      have e3 : j + 2 ^ (2 * n k) * r - A₀ = 0 := by omega
      have e4 : ((j + 2 ^ (2 * n k) * r - A₀ : ℤ) : ℝ) = 0 := by rw [e3]; simp
      push_cast at e4; linarith
    have r6 : θ' + r = X.2 := mul_left_cancel₀ p2.ne' (by rw [mul_add, hj, r5, o2])
    have r7 : Rm c (pr N) E (h / e) X.2 ((u + ((ja + 1 : ℤ) : ℝ)) / e) := rm_int (-r)
        (by rw [show X.2 + ((-r : ℤ) : ℝ) = θ' by push_cast; linarith]; exact hθ)
    obtain ⟨s, hs⟩ := B.big.uniq ha r7
    have e1 : (0 : ℝ) < s := by linarith
    have e2 : (s : ℝ) < 1 := by linarith
    have e1 : 0 < s := by exact_mod_cast e1
    have e2 : s < 1 := by exact_mod_cast e2
    omega
  subst g3
  -- upstairs
  have hu2 := mark_chi B hu
  have hv2 := mark_chi B hv
  have w1 : β.symm u < β.symm v := β.symm.strictMono huv
  have w2 : β.symm v < β.symm u + 1 := by rw
    [OrderIso.symm_apply_lt, B.per, OrderIso.apply_symm_apply]; exact hvu
  obtain ⟨j, hj⟩ := hPl c m τ τ' q q' K _ _ _ _ E P η _ _ hc L B.big B.small B.sub hη hηE i hi hWA
      X I sX' sI' h1 h2 a b _ _ ha hb hab g2 hu2 hv2 w1 w2
  have ea : a = (u + jb) / e := by rw [← hja]; field_simp
  have eb : b = (v + jb) / e := by rw [← hjb]; field_simp
  refine ⟨jb - e * j, ?_, fun s hs => ?_⟩
  · have := ha.shift B.big.ac.period (-j)
    rw [ea] at this
    convert this using 1; push_cast; field_simp; ring
  · push_cast at hs
    have hs' : s / e + j ∈ Ioo a b := by
      rw [ea, eb]
      constructor
      · rw [div_lt_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']; linarith [hs.1]
      · rw [lt_div_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']; linarith [hs.2]
    obtain ⟨s', k1, k2⟩ := hj _ hs'
    refine ⟨s' - j, ⟨by linarith [k1.1], by linarith [k1.2]⟩, ?_⟩
    have c1 : Tendsto (fun z : ℂ => z / e + j) (𝓝[S h] (s : ℂ)) (𝓝[S (h / e)] ((s / e + j : ℝ)
        : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun z : ℂ => z / e + j).tendsto'
          _ _ (by push_cast; ring)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using CanonProof.add_mem (div_mem B.e0 hz) j
    have c2 := (k2.comp c1).sub_const (j : ℂ)
    have c3 : ((s' - j : ℝ) : ℂ) = (s' : ℂ) - j := by push_cast; ring
    rw [c3]
    refine c2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have := per_int (f := η) (c := 1) (fun z hz => by simpa using hη.per z hz) (div_mem B.e0 hz) j
    simp only [Function.comp]; rw [this]; ring
end

/-- **The Wave Lemma from the three statements.** -/
theorem waveLem_of (hE : EtEx) (hO : Ord) (hPl : Place) : WaveLem :=
  by
  intro b c n t t' ρ y y' K H l a h1 St U Y pr fs is hL k M i₀ T hT h Q hQ i hi hii d u v hu
    hv huv hvu w hw
  have hc := H.mem
  obtain ⟨C, e, E, P, χ, h', β, B⟩ := low_data H h1 St hL hT hQ
  set N := 2 * (n k / n (l - 1)) with hN
  have hk : k = l + 1 ∧ M = n (l - 1) ∨ k = l + 2 ∧ M = n (l + 1) := hT.1
  have L := St.lv k (by omega) (by omega)
  have hM : 0 < M ∧ M ∣ n k :=
    by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨H.pos _, H.dvd (by omega)⟩
    · exact ⟨H.pos _, H.dvd (by omega)⟩
  obtain ⟨sI, X, Z, x1, x2, x3, o1, o2, s1, s2⟩ :=
    waveSide c (n k) (t k) (t' k) (y k) (y' k) (K k) _ M i₀ L hM.1 hM.2
      (bsh_sub_fill (St.lv l h1 (by omega)) (n (l - 1)) a) T hT.2.2 i hi hii d _ rfl
  set I := sd (n k) (t k) (t' k) i d with hI
  have hW := pet_sub H St h1 hT hii
  obtain ⟨η₀, e1, e2⟩ := hE c _ _ _ _ E P _ _ B.big B.small B.sub
  have xl := s1.1
  have zl := s2.1
  obtain ⟨ja, ja1, ja2⟩ :=
    side_place hO hPl hc C B L e1 e2 hi hW sI s1 x1 (by linarith) o1 hu hv huv hvu
  obtain ⟨jb, jb1, jb2⟩ :=
    side_place hO hPl hc C B L e1 e2 hi hW sI s2 (by linarith) x3 o2 hu hv huv hvu
  have hee : (e : ℝ) ≠ 0 := by exact_mod_cast B.e0.ne'
  have hj : ¬(e : ℤ) ∣ ja - jb := by
    rintro ⟨q, hq⟩
    have hq' : (ja : ℝ) = jb + e * q :=
      by
      have : ((ja - jb : ℤ) : ℝ) = ((e * q : ℤ) : ℝ) := by rw [hq]
      push_cast at this; linarith
    have h3 := jb1.shift B.big.ac.period q
    rw [show (u + jb) / e + q = (u + ja) / e by rw [hq']; field_simp; ring] at h3
    obtain ⟨A₁, -, a1⟩ := o1
    obtain ⟨A₂, -, a2⟩ := o2
    obtain ⟨s, hs⟩ := mark_e_inj hc C B ja1 h3 (j := A₂ - A₁) (by push_cast; linarith)
    have i2 := sI.2.1
    have r1 : (0 : ℝ) < s := by linarith
    have r2 : (s : ℝ) < 1 := by linarith
    have r1 : 0 < s := by exact_mod_cast r1
    have r2 : s < 1 := by exact_mod_cast r2
    omega
  have key :=
    wave hQ.h_pos huv hvu B.cm (et_scale B.e0 e1) B.le hj ja2 jb2 hQ.diff hQ.deriv_ne
      hQ.period C.fib
  have hwid := low_width H h1 hL C.cpt C.aconn C.full C.ntr inter_subset_left hQ C.fib hw
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : (2 : ℝ) ^ (N + 1) / h ≤ 2 ^ (N + 1) * w := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hwid (by positivity)
  linarith

end MLC.Wy
