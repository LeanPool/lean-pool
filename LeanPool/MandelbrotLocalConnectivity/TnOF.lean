/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOE
public import LeanPool.MandelbrotLocalConnectivity.PrimCopyB

/-! # The tuning data, package O, VI: the disks, and the assembly

Paper proof: `notes-review/TunPackages-proof.md`, O8 and O9.
* `Sys.disks : DiskChoice T (KK T)`, from `persist` and `semi`;
* `good_of : DHT → TuneRay → ∃ T, Good T (RR T) (KK T)`;
* **`assembly : Tun.Assembly`**. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill comp_snoc wordPeriod_snoc)
open MLC.Annul (wordPeriod_pos)
open MLC.Btt (Phi Rb Yb)

/-- the filled Julia set of the polynomial as that of a quadratic-like map -/
lemma kf_ball {c : ℂ} (hc : c ∈ M) : Kf (f c) (ball 0 8) = fill c :=
  by
  refine
    Subset.antisymm
      (fun z hz => (isBounded_ball (x := (0 : ℂ)) (r := 8)).subset (range_subset_iff.2 hz))
      fun z hz n => ?_
  have h1 := fill_ball hc (Prim.fill_iter hz n)
  exact ball_subset_ball' (by norm_num) h1

lemma Kf_iter_mem {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (hz : z ∈ Kf g U) : ∀ j, g^[j] z ∈ Kf g U
  | 0 => hz
  | j + 1 => by rw [Function.iterate_succ_apply]; exact Kf_iter_mem (Kf_maps hz) j

namespace Sys
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a')
include S

/-- **the disks of the renormalizations** -/
theorem disks (hT : Tun.DHT) : Annul.DiskChoice T (KK T) := fun w hw y₀ h0 => by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
  · refine ⟨fun _ => ball 0 8, fun y => ball (y : ℂ) 64, Eventually.of_forall fun y => ?_,
      fun C _ h => Eventually.of_forall fun _ => h, fun O _ h => Eventually.of_forall fun _ =>
      subset_closure.trans h⟩
    have h1 := Primitive.quadLike_of_ql (PrimCopy.f_ql (PrimCopy.norm_two y.property))
        isBounded_ball (by
        rw [kf_ball y.property]; exact fill_connected y.property)
    rw [kf_ball y.property] at h1
    exact h1
  · rw [List.concat_eq_append] at hw h0 ⊢
    have hi : T.satellite i := hw i (by simp)
    have hy : (y₀ : ℂ) ≠ 1 / 4 := by
      rcases h0 with h | h | ⟨u, j, h1, h2⟩
      · simp at h
      · exact h
      · obtain ⟨-, h3⟩ := List.append_inj' h1 rfl
        rw [List.singleton_inj] at h3; exact absurd (h3 ▸ hi) h2
    obtain ⟨s, s', P, h, -⟩ := S.word hT w i
    have hp := npos P
    set n := T.wordPeriod (w ++ [i])
    have hc : Continuous fun y : M => ((T.comp (w ++ [i]) y : M) : ℂ) :=
        continuous_subtypeVal.comp (PrimCopy.continuous_comp _)
    have hm : ∀ y : M, ((T.comp (w ++ [i]) y : M) : ℂ) ∈ Co n s s' (T.root (w ++ [i])) :=
        fun y => by rw [← h.img]; exact ⟨_, ⟨y, rfl⟩, rfl⟩
    have hr : ((T.comp (w ++ [i]) y₀ : M) : ℂ) ≠ T.root (w ++ [i]) := fun e => hy (congrArg
        Subtype.val (h.inj (Subtype.ext (e.trans h.root.symm))))
    obtain ⟨U, V, a1, a2, a3, -⟩ := h.cls y₀ (Or.inl fun e => hy (congrArg Subtype.val e))
    obtain ⟨U', V', W, b1, b2, b3, b4, b5⟩ := persist _ n U V hp a1 a2 a3
    have e : Kf (f (T.comp (w ++ [i]) y₀ : M))^[n] U' = Kf (f (T.comp (w ++ [i]) y₀ : M))^[n] U :=
        McM.mcm511 _ _ _ _ _ a1 b2 b1
    have hVb : Bornology.IsBounded V' := by
      rw [← Primitive.ql_image b2]; exact (b2.2.1.image (Pseudo.f_iter_diff _
          n).continuous).isBounded.subset (image_mono subset_closure)
    -- a compact neighborhood of the small filled Julia set in `U'`
    obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between (McL.QE.compact (McL.ql_qe b2)
        (Pseudo.f_iter_diff _ n).continuous) (McL.QE.opU (McL.ql_qe b2)) Kf_subset
    have h1 := semi n s s' _ P _ (hm y₀) hr (interior C) isOpen_interior (by
        rw [kn_of hp a1 a2 a3, ← e]; exact hKC)
    have ht := hc.tendsto y₀
    -- the disks `W b`, and `U'` at the point itself
    classical
    set D' := Function.update (fun y => W (T.comp (w ++ [i]) y : M)) y₀ U'
    have k0 : D' y₀ = U' := Function.update_self _ _ _
    have key : ∀ p : M → Set ℂ → Prop, p y₀ U' → (∀ᶠ y in 𝓝 y₀, p y (W (T.comp (w ++ [i]) y : M)))
        → ∀ᶠ y in 𝓝 y₀, p y (D' y) := fun p h1 h2 => by
      filter_upwards [h2] with y h3
      by_cases h4 : y = y₀
      · rw [h4, k0]; exact h1
      · rw [show D' y = _ from Function.update_of_ne h4 _ _]; exact h3
    refine ⟨D', fun _ => V', ?_, fun C hC h => ?_, fun O hO h => ?_⟩
    rotate_left
    · rw [k0] at h; exact key (fun _ A => C ⊆ A) h (ht.eventually (b4 C h hC))
    · rw [k0] at h; exact key (fun _ A => A ⊆ O) (subset_closure.trans h) (ht.eventually (b5 O hO
        h))
    refine key (fun y A => Pseudo.QuadLike (f (T.comp (w ++ [i]) y : M))^[n] A V' (KK T (w ++ [i])
        y)) ?_ ?_
    · rw [kk_snoc, kn_of hp a1 a2 a3, ← e]; exact Primitive.quadLike_of_ql b2 hVb (e ▸ a3)
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hm⟩).eventually h1,
        ht.eventually (b4 C hCU hC), ht.eventually b3,
        continuous_subtypeVal.continuousAt.eventually_ne hy] with y k1 k2 k3 k4
    obtain ⟨U₁, V₁, d1, d2, d3, -⟩ := h.cls y (Or.inl fun e => k4 (congrArg Subtype.val e))
    have k5 : Kn (T.comp (w ++ [i]) y : M) n ⊆ W (T.comp (w ++ [i]) y : M) := k1.trans
        (interior_subset.trans k2)
    rw [kn_of hp d1 d2 d3] at k5
    have k6 : (0 : ℂ) ∈ Kf (f (T.comp (w ++ [i]) y : M))^[n] (W (T.comp (w ++ [i]) y : M)) :=
        fun j => k5 (Kf_iter_mem d2 j)
    have k7 := McL.mcM71 n _ U₁ V₁ _ _ hp d1 k3 d2 d3 k6
    rw [kk_snoc, kn_of hp d1 d2 d3, k7]
    exact Primitive.quadLike_of_ql k3 hVb (k7 ▸ d3)

end Sys

/-- **all properties of the constructed data** -/
theorem good_of (hT : Tun.DHT) (hR : Tun.TuneRay) :
    Tun.Good (TT hT) (RR (TT hT)) (KK (TT hT)) :=
  have S := sys hT
  ⟨S.cover hT, S.copies hT, S.cardSat, S.touch hT, S.small hT, S.tuning hT, fun _ => rfl,
    S.satTuning, S.angleTuning hT hR, fun i _ => rr_half _ i, S.disks hT⟩

/--
**The assembly.** Only `DHT` and `TuneRay` are used: the other hypotheses are proved (`nest`,
`inCopy`, `comp_of`, `persist`, `semi`, `resOff`, `resRoot`).
-/
theorem assembly : Tun.Assembly := fun hT _ _ _ hR _ _ _ _ => ⟨_, _, _, good_of hT hR⟩

end MLC.Tn
