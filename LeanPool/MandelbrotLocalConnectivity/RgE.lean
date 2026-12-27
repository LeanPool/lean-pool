/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgA

/-! # Nested satellite levels, V: the little filled Julia sets of one level

`K₀ = Kn c n ∋ 0`, `K = f(K₀) ∋ c`, `β = f^{n-1}(y)`. `Pet`: `K₀` is compact, connected, full;
`f^n(K₀) = K₀`; `β` is not a cut point; two of the sets `f^i(K₀)`, `i < n`, meet at most in
`f^i(β)`. `exists_pet`: from `Tn.Zero`.
For `i < n` the map `f^i` is injective on `K`; so the last statements hold for all sets `f^i(K₀)`:
`Pet.cut_i`, `Pet.full_i`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

/-- the petals of one level -/
structure Pet (c : ℂ) (n : ℕ) (y : ℂ) (K : Set ℂ) : Prop where
  zero : (0 : ℂ) ∈ Kn c n
  cpt : IsCompact (Kn c n)
  conn : IsConnected (Kn c n)
  pre : Kn c n = f c ⁻¹' K
  cptK : IsCompact K
  fullK : IsPreconnected Kᶜ
  cyc : (f c)^[n] '' Kn c n = Kn c n
  cut : IsPreconnected (Kn c n \ {(f c)^[n - 1] y})
  meet :
    ∀ i k,
      i < k →
        k < n →
          ∀ z ∈ (f c)^[i] '' Kn c n,
            z ∈ (f c)^[k] '' Kn c n →
              z = (f c)^[i] ((f c)^[n - 1] y) ∧ z = (f c)^[k] ((f c)^[n - 1] y)
  inj : ∀ i < n, InjOn (f c)^[i] K

theorem exists_pet {r : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r)
    (L : Lv c n t t' y y' K) : Pet c n y K :=
  by
  obtain ⟨y₂, y₂', α₂, U', W, e, β, Z⟩ := Tn.exists_zero P hc hr
  obtain ⟨U, D⟩ := Z.D
  obtain rfl : y₂ = y := tendsto_nhds_unique D.crit.land L.A.C.land
  obtain rfl : y₂' = y' := tendsto_nhds_unique D.pull.land L.A.l₃
  have hK : K = Kf (f c)^[n] U' := by rw [L.kf, D.Kf]
  obtain ⟨V, hV⟩ := Z.ql
  have hn := L.hn
  have hKn : Kn c n = Kf (f c)^[n] W := Tn.kn_of hn hV Z.zero Z.conn
  have hg := Pseudo.f_iter_diff c n
  have hT : TopQL c n W V := topQL hV
  have hQ : IsCompact (Kf (f c)^[n] U') := McL.QE.compact D.ql hg.continuous
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  refine
    ⟨by rw [hKn]; exact Z.zero, by rw [hKn]; exact K_compact Tn.hyps.riem hn hT, by
      rw [hKn]; exact Z.conn, by rw [hKn, hK]; exact Z.pre, by rw [hK]; exact hQ, ?_, ?_,
      ?_, fun i k h1 h2 z h3 h4 => ?_, fun i hi => ?_⟩
  · rw [hK];
    exact Sides.full_iff hQ (McL.QE.full D.ql hg.continuous (Pseudo.isOpenMap_iter c n))
  · rw [hKn]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => Kf_maps hz) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := K_surj Tn.hyps.riem hn hT hz
    exact ⟨u, hu, rfl⟩
  · rw [hKn, ← Z.β_eq]; exact Z.βconn.isPreconnected
  · rw [hKn] at h3 h4; rw [← Z.β_eq]; exact (Z.meet h1 h2 h3 h4).2
  · exact (X.inj_i hi).mono X.cl

lemma f_sq {z w : ℂ} : f c z = f c w ↔ z = w ∨ z = -w := by
  change z ^ 2 + c = w ^ 2 + c ↔ _
  rw [add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

lemma f_neg (z : ℂ) : f c (-z) = f c z := f_sq.2 (Or.inr rfl)

lemma f_surj (w : ℂ) : ∃ z, f c z = w := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) two_pos
  exact ⟨u, by change u ^ 2 + c = w; rw [hu]; ring⟩

namespace Pet
variable (T : Pet c n y K)
include T

lemma img : f c '' Kn c n = K := by rw [T.pre]; exact image_preimage_eq _ f_surj

lemma succ (i : ℕ) : (f c)^[i + 1] '' Kn c n = (f c)^[i] '' K := by
  rw [Function.iterate_succ, image_comp, T.img]

lemma neg {z : ℂ} (h : z ∈ Kn c n) : -z ∈ Kn c n := by
  rw [T.pre, mem_preimage] at h ⊢; rwa [f_neg]

lemma cpt_i (i : ℕ) : IsCompact ((f c)^[i] '' Kn c n) :=
  T.cpt.image (Pseudo.f_iter_diff c i).continuous
lemma conn_i (i : ℕ) : IsConnected ((f c)^[i] '' Kn c n) :=
  T.conn.image _ (Pseudo.f_iter_diff c i).continuous.continuousOn

/-- `f` is injective on the petals that do not contain the critical point -/
lemma inj_f {i : ℕ} (h0 : 0 < i) (hi : i < n) : InjOn (f c) ((f c)^[i] '' Kn c n) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [T.succ]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  rw [← Function.iterate_succ_apply' (f c), ← Function.iterate_succ_apply' (f c)] at h
  rw [T.inj (j + 1) hi ha hb h]

/-- **the petals are full** -/
lemma full_i {i : ℕ} (hi : i < n) : IsPreconnected ((f c)^[i] '' Kn c n)ᶜ :=
  by
  have key : ∀ j < n, IsPreconnected ((f c)^[j] '' K)ᶜ := fun j hj =>
    Tn.borsuk K _ T.cptK T.fullK (Pseudo.f_iter_diff c j).continuous.continuousOn
      (T.inj j hj)
  rcases i with _ | i
  · have h1 := key (n - 1) (by omega)
    rw [← T.succ, Nat.sub_add_cancel (by omega), T.cyc] at h1
    rwa [Function.iterate_zero, image_id]
  · rw [T.succ]; exact key i (by omega)

/-- `y` is not a cut point of `K` -/
lemma cutK (hn : 0 < n) (hKn : Kn c n = (f c)^[n - 1] '' K) (hy : y ∈ K) :
    IsPreconnected (K \ { y }) := by
  have h1 := T.cut
  have hi := T.inj (n - 1) (by omega)
  have e :
    Kn c n \ {(f c)^[n - 1] y} = K.domRestrict (f c)^[n - 1] '' {x : K | (x : ℂ) ≠ y} :=
    by
    rw [hKn]; ext z; constructor
    · rintro ⟨⟨a, ha, rfl⟩, h2⟩;
      exact ⟨⟨a, ha⟩, fun h => h2 (by rw [show a = y from h]; rfl), rfl⟩
    · rintro ⟨⟨a, ha⟩, h2, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun h => h2 (hi ha hy h)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 T.cptK
  have h2 : IsClosedEmbedding (K.domRestrict (f c)^[n - 1]) :=
    (Pseudo.f_iter_diff c (n - 1)).continuous.continuousOn.domRestrict.isClosedEmbedding
      (injOn_iff_injective.1 hi)
  rw [e, h2.isInducing.isPreconnected_image] at h1
  have h3 := h1.image _ continuous_subtype_val.continuousOn
  convert h3 using 1
  ext z; constructor
  · rintro ⟨a, b⟩; exact ⟨⟨z, a⟩, b, rfl⟩
  · rintro ⟨⟨a, ha⟩, b, rfl⟩; exact ⟨ha, b⟩

/-- **the base point is not a cut point of a petal** -/
lemma cut_i (hn : 0 < n) (hKn : Kn c n = (f c)^[n - 1] '' K) (hy : y ∈ K)
    (hfy : (f c)^[n] y = y) {i : ℕ} (hi : i < n) :
    IsPreconnected ((f c)^[i] '' Kn c n \ {(f c)^[i] ((f c)^[n - 1] y)}) :=
  by
  rcases i with _ | i
  · rw [Function.iterate_zero, image_id]; exact T.cut
  · have e : (f c)^[i + 1] ((f c)^[n - 1] y) = (f c)^[i] y := by
      rw [iter_add, show i + 1 + (n - 1) = i + n by omega, ← iter_add, hfy]
    rw [T.succ, e]
    have h1 := (T.cutK hn hKn hy).image _ (Pseudo.f_iter_diff c i).continuous.continuousOn
    rwa [(T.inj i (by omega)).image_sdiff_subset (singleton_subset_iff.2 hy),
      image_singleton] at h1

end Pet
end MLC.Rg
