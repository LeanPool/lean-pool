/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdH

/-!
# The renormalized parameter and its levels

`notes-review/Bounds-blueprint.md`, package A6e, part 2, first half. `c` has the levels `n 0 = 1 <
n 1 < …` (`Wd.Lvs`), and `d` is the class of the renormalization of period `n j`.

* `lvs_shift`: **`d` has the levels `n (j + k) / n j`**. `d` is taken from the tuning maps: `c =
  τ(d)`, `τ` = the composition of the first `j` letters of the itinerary of `c`; so the itinerary
  of `d` is the shifted one, and `HRes c (n j) d` is `Tn.dht`.
* `lvs_dat`: the hybrid conjugacy `ψ` of `f_c^{n j}` near `Kn c (n j)` to `f_d`.
* `Conj`, `lvs_conj`: **`ψ` maps the little filled Julia sets of level `j + k` onto those of level
  `k` of `d`** (`Tn.hdat_img`), so petals to petals (`Conj.petal`) and flowers to flowers
  (`Conj.flower`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Fl
open MLC.HC MLC.Lit MLC.LitRen MLC.FinOrb MLC.Rg MLC.Wd
open MLC.Tun (Po Co Kn HRes q4)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Tn (HDat)

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma hres_one {c : ℂ} (hc : c ∈ M) : HRes c 1 ⟨c, hc⟩ :=
  ⟨ball 0 8, ball c 64, by rw [iterate_one]; exact PrimCopy.f_ql (PrimCopy.norm_two hc), by
    rw [iterate_one]; exact PrimCopy.f_cls hc (Lg.fj_conn hc)⟩

/-- the product of the periods of a shifted itinerary -/
lemma lvl_shift (T : TuningData) (l : ℕ → T.P) (j k : ℕ) :
    T.lvlPeriod l (j + k) = T.lvlPeriod l j * T.lvlPeriod (fun i => l (j + i)) k :=
  Finset.prod_range_add _ _ _

/-- **The levels of the renormalized parameter.** -/
theorem lvs_shift (H : Lvs b c n t t' ρ y) (j : ℕ) :
    ∃ (d : M) (n' : ℕ → ℕ) (s s' : ℕ → ℝ) (σ v : ℕ → ℂ),
      Lvs b d n' s s' σ v ∧ (∀ k, n j * n' k = n (j + k)) ∧ HRes c (n j) d :=
  by
  have S := Tn.sys Tn.dht
  have L := Ck.out.ren
  have hinf : (renPeriods c).Infinite := by
    rw [H.per]
    exact infinite_range_of_injective (H.mono.injective.comp (add_left_injective 1))
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := ⟨c, H.mem⟩) L hinf).exists_itin
  have hQ : (𝕋).Quarter :=
    ⟨fun i x => (Tn.co_card (S.po i) (S.mem i x)).2⟩
      -- the levels are those of the itinerary
  have hlm := Wr.lvl_mono l
  have hn : ∀ k, n k = (𝕋).lvlPeriod l k := fun k =>
    by
    rcases k with _ | k
    · rw [H.zero]; simp [TuningData.lvlPeriod]
    · have h1 : (fun k => n (k + 1)) = fun k => (𝕋).lvlPeriod l (k + 1) :=
        (StrictMono.range_inj_of_wellFoundedLT (H.mono.comp fun _ _ h => Nat.succ_lt_succ h)
              (hlm.comp fun _ _ h => Nat.succ_lt_succ h)).1
          (H.per.symm.trans (Ck.periods_eq hl))
      exact congrFun h1 k
  have hsat : ∀ k, (𝕋).satellite (l k) := fun k =>
    by
    have C := H.ch (k + 1) (by omega)
    obtain ⟨k', e, -, h1⟩ :=
      Wr.level_of S Tn.dht L hl (C.po k (by omega)) (C.mem k (by omega)).1
    rw [hn] at e
    have : k = k' := by have := hlm.injective e; omega
    subst this
    exact h1.1 (C.sat k (by omega))
  obtain ⟨d, hd, hd'⟩ := Wr.shift j hl
  have hper := Ck.periods_eq hd'
  have hpos : ∀ k, 0 < (𝕋).lvlPeriod l k := fun k => by rw [← hn]; exact H.pos k
  have hF : TuningData.FeigType (renPeriods d) b :=
    by
    refine
      TuningData.feigType_of_bounded (𝕋) (l := fun k => l (j + k)) (fun k hk => ?_)
        (fun k => ?_) (fun m hm => ?_)
    · rw [hper]; exact ⟨k - 1, by simp only [Nat.sub_add_cancel hk]⟩
    · have h1 := H.le (j + k)
      rw [hn, hn, (𝕋).lvlPeriod_succ, mul_comm b] at h1
      exact Nat.le_of_mul_le_mul_left h1 (hpos _)
    · exact hm.1.le
  obtain ⟨n', s, s', σ, v, H'⟩ :=
    exists_lvs (Wr.satFrom_zero S Tn.dht L hd' fun k => hsat (j + k)) hF
  refine ⟨d, n', s, s', σ, v, H', fun k => ?_, ?_⟩
  · rw [hn, hn, lvl_shift]
    congr 1
    rcases k with _ | k
    · rw [H'.zero]; simp [TuningData.lvlPeriod]
    · have h1 :
        (fun k => n' (k + 1)) = fun k => (𝕋).lvlPeriod (fun i => l (j + i)) (k + 1) :=
        (StrictMono.range_inj_of_wellFoundedLT
              (H'.mono.comp fun _ _ h => Nat.succ_lt_succ h)
              ((Wr.lvl_mono _).comp fun _ _ h => Nat.succ_lt_succ h)).1
          (H'.per.symm.trans hper)
      exact congrFun h1 k
  · rcases j with _ | i
    · rw [H.zero]
      obtain rfl : d = ⟨c, H.mem⟩ := by simpa [TuningData.pre, TuningData.comp] using hd
      exact hres_one H.mem
    · obtain ⟨a, a', P, T, -⟩ := S.word Tn.dht ((𝕋).pre l i) (l i)
      have hp : (𝕋).pre l (i + 1) = (𝕋).pre l i ++ [l i] := by
        simp [TuningData.pre, List.range_succ]
      rw [← hp, ← Lit.lvl_eq, ← hn] at T
      have h1 :=
        T.cls d
          (.inl fun e =>
            TuningData.Itin.ne_root (𝕋) hd' 0
              (by rw [e]; simp [TuningData.pre, TuningData.comp, q4]))
      rwa [hd] at h1

/-- hybrid data for the period one -/
lemma dat_one (hc : c ∈ M) : ∃ U V N ψ β, HDat c 1 c U V N ψ β :=
  by
  have hN := PrimCopy.norm_two hc
  have hQ : QL (f c)^[1] (ball 0 8) (ball c 64) := by rw [iterate_one]; exact PrimCopy.f_ql hN
  have hK : Kf (f c)^[1] (ball 0 8) = fill c := by rw [iterate_one]; exact PrimCopy.f_Kf hN
  obtain ⟨w, w1, w2, -⟩ := MilS.itf.ray_zero hc
  have hw : w ∈ fill c :=
    by
    refine (Bornology.isBounded_singleton (x := w)).subset ?_
    rintro _ ⟨k, rfl⟩; exact Function.iterate_fixed w1 k
  refine
    ⟨ball 0 8, ball c 64, univ, id, w,
      ⟨topQL hQ, by rw [hK]; exact hc, by rw [hK]; exact Lg.fj_conn hc, isOpen_univ,
        subset_univ _, continuousOn_id, injOn_id _, fun z _ _ => rfl, by rw [image_id, hK],
        by rw [hK]; exact hw, w1, w2, fun i hi j hj hij => by omega⟩,
      ⟨1, isOpen_univ, continuousOn_id, injOn_id _, fun z _ =>
        Eventually.of_forall fun r a b ha hb => by
          simp only [id, ha, hb, one_mul, le_refl]⟩,
      Eventually.of_forall fun z _ => ?_,
      Eventually.of_forall fun z _ => differentiableAt_id⟩
  rw [fderiv_id]; simp [ContinuousLinearMap.det]

/-- hybrid data at every level -/
lemma lvs_dat (H : Lvs b c n t t' ρ y) (j : ℕ) {d : M} (hd : HRes c (n j) d) :
    ∃ U V N ψ β, HDat c (n j) d U V N ψ β :=
  by
  rcases j with _ | i
  · rw [H.zero] at hd ⊢
    rw [Tun.hres_unique one_pos hd (hres_one H.mem)]
    exact dat_one H.mem
  · have C := H.ch (i + 1) (by omega)
    obtain ⟨U, V, N, ψ, β, D, -⟩ :=
      Tn.exists_hdat (C.po i (by omega)) (C.mem i (by omega)).1 (C.mem i (by omega)).2 hd
    exact ⟨U, V, N, ψ, β, D⟩

/-- the class exists at every level -/
lemma lvs_hres (H : Lvs b c n t t' ρ y) (j : ℕ) : ∃ d : M, HRes c (n j) d := by
  obtain ⟨d, -, -, -, -, -, -, -, h⟩ := lvs_shift H j; exact ⟨d, h⟩

/--
**The conjugacy `ψ` of `f_c^P` near the little filled Julia set to `f_d`.** `n' k` = the levels of
`d`.
-/
structure Conj (c : ℂ) (P : ℕ) (d : ℂ) (n' : ℕ → ℕ) (N : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  ql : ∃ U V, QL (f c)^[P] U V ∧ Kf (f c)^[P] U = Kn c P
  opN : IsOpen N
  sub : Kn c P ⊆ N
  cont : ContinuousOn ψ N
  inj : InjOn ψ N
  opn : ∀ O ⊆ N, IsOpen O → IsOpen (ψ '' O)
  conj : ∀ z ∈ N, (f c)^[P] z ∈ N → ψ ((f c)^[P] z) = f d (ψ z)
  img : ψ '' Kn c P = fill d
  zero : ψ 0 = 0
  maps : MapsTo (f c)^[P] (Kn c P) (Kn c P)
  lvl_sub : ∀ k, Kn c (P * n' k) ⊆ Kn c P
  lvl : ∀ k, ψ '' Kn c (P * n' k) = Kn d (n' k)

theorem lvs_conj (H : Lvs b c n t t' ρ y) (j : ℕ) {d : M} (hd : HRes c (n j) d) {n' : ℕ → ℕ}
    {s s' : ℕ → ℝ} {σ v : ℕ → ℂ} (H' : Lvs b d n' s s' σ v) :
    ∃ N ψ, Conj c (n j) d n' N ψ :=
  by
  obtain ⟨U, V, N, ψ, β, D⟩ := lvs_dat H j hd
  have A := D.dat
  have hn := H.pos j
  have hQ := ql_of_top Tn.hyps.riem hn A.ql
  have hK : Kn c (n j) = Kf (f c)^[n j] U := Tn.kn_of hn hQ A.zero A.conn
  have hK1 : Kn (d : ℂ) 1 = fill (d : ℂ) :=
    by
    have h1 : QL (f d)^[1] (ball 0 8) (ball (d : ℂ) 64) :=
      by rw [iterate_one]; exact PrimCopy.f_ql (PrimCopy.norm_two d.property)
    have h2 : Kf (f d)^[1] (ball 0 8) = fill (d : ℂ) := by
      rw [iterate_one]
      exact PrimCopy.f_Kf (PrimCopy.norm_two d.property)
    rw [Tn.kn_of one_pos h1 (by rw [h2]; exact d.property)
        (by rw [h2]; exact Lg.fj_conn d.property), h2]
  have key : ∀ k, Kn c (n j * n' k) ⊆ Kn c (n j) ∧ ψ '' Kn c (n j * n' k) = Kn d (n' k) :=
    fun k => by
    rcases k with _ | k
    · rw [H'.zero, mul_one, hK1, hK]; exact ⟨Subset.rfl, A.img⟩
    · obtain ⟨e, he⟩ := lvs_hres H' (k + 1)
      obtain ⟨U', V', N₂, φ, β', D'⟩ := lvs_dat H' (k + 1) he
      have h2 : 2 ≤ n' (k + 1) := by
        have h1 := H'.mono (Nat.succ_pos k)
        rw [H'.zero] at h1
        exact h1
      obtain ⟨h3, h4⟩ := Tn.hdat_img hn h2 D D'
      have A' := D'.dat
      rw [hK, Tn.kn_of (H'.pos _) (ql_of_top Tn.hyps.riem (H'.pos _) A'.ql) A'.zero A'.conn]
      exact ⟨h3, h4⟩
  refine
    ⟨N, ψ, ⟨U, V, hQ, hK.symm⟩, A.opN, hK ▸ A.sub, A.cont, A.inj, fun O hO ho => ?_, A.conj,
      hK ▸ A.img, Tn.dat_zero hn A, fun z hz => by rw [hK] at hz ⊢; exact Kf_maps hz,
      fun k => (key k).1, fun k => (key k).2⟩
  obtain ⟨Q, hQc⟩ := D.mqc
  obtain ⟨g, L, g1, -⟩ :=
    Str.exists_inv (Str.mono hQc ho hO)
      (by filter_upwards [D.pos] with z hz hzO using hz (hO hzO))
  exact g1.isOpen

namespace Conj
variable {P : ℕ} {d : ℂ} {n' : ℕ → ℕ} {N : Set ℂ} {ψ : ℂ → ℂ} (X : Conj c P d n' N ψ)
include X

lemma iter {z : ℂ} (hz : z ∈ Kn c P) (k : ℕ) :
    (f c)^[P * k] z ∈ Kn c P ∧ ψ ((f c)^[P * k] z) = (f d)^[k] (ψ z) := by
  induction k with
  | zero => exact ⟨hz, rfl⟩
  | succ k
    ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, iterate_succ_apply', ← ih.2]
    exact ⟨X.maps ih.1, X.conj _ (X.sub ih.1) (X.sub (X.maps ih.1))⟩

/-- petals to petals -/
lemma petal (k i : ℕ) : ψ '' ((f c)^[P * i] '' Kn c (P * n' k)) = (f d)^[i] '' Kn d (n' k) := by
  rw [← X.lvl k, image_image, image_image]
  exact image_congr fun z hz => (X.iter (X.lvl_sub k hz) i).2

/-- **flowers to flowers**: `p` flowers with the petals of level `k` -/
theorem flower {p m : ℕ} (hP : 0 < P) (k : ℕ) (hm : m = n' k) (i : ℕ) : ψ '' Bsh c (P * p) (P * m)
    (P * i) = Bsh d p m i := by
  subst hm
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ⟨h1, h2⟩, h3⟩ := mem_bsh.1 hz
    -- `a` is a multiple of `P`
    obtain ⟨a', rfl⟩ : P ∣ a := by
      have h4 : a ≡ P * i [MOD P] := Nat.ModEq.of_mul_right p h2
      exact (Nat.modEq_zero_iff_dvd).1 (h4.trans ((Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _)))
    refine mem_bsh.2 ⟨a', ⟨Nat.lt_of_mul_lt_mul_left h1, ?_⟩, X.petal k a' ▸ mem_image_of_mem ψ h3⟩
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
    exact Nat.eq_of_mul_eq_mul_left hP h2
  · intro hw
    obtain ⟨a, ⟨h1, h2⟩, h3⟩ := mem_bsh.1 hw
    rw [← X.petal k a] at h3
    obtain ⟨z, hz, rfl⟩ := h3
    exact ⟨z, mem_bsh.2 ⟨P * a, ⟨Nat.mul_lt_mul_of_pos_left h1 hP, by rw [Nat.mul_mod_mul_left,
        Nat.mul_mod_mul_left, h2]⟩, hz⟩, rfl⟩

end Conj
end MLC.Fl
