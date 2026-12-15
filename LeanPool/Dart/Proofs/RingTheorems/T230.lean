/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P107.Def
public import LeanPool.Dart.Proofs.RingProperties.P91.Def

public import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000230 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

open IdealHomExtension in
/-- DART `LOG_000230`: Kasch + simple-injective ⟹ dual ring.

DART states all three properties on the right (side code `3`); following this repo's settled
convention we read all three left-handedly (`Ideal R = Submodule R R` is Mathlib's lattice of
*left* ideals). So the statement proved here is: if every simple left `R`-module embeds in `R`
(left Kasch) and every `R`-linear map from a left ideal to `R` with simple image extends to `R`
(left simple-injective), then `l.ann (r.ann B) = B` for every left ideal `B` (left dual ring).

This is the classical Nicholson–Yousif argument, spelled out:

* `B ⊆ l.ann (r.ann B)` always. For the converse, suppose `b ∉ B`. Zorn's lemma gives a left
  ideal `M` maximal among those containing `B` but not `b`; so every left ideal strictly
  containing `M` contains `b`.
* `N = {r | r * b ∈ M}` is then a *maximal* left ideal: if `N < J` pick `r ∈ J` with `r * b ∉ M`;
  then `M < M + R(rb)`, so `b = m + s(rb)`, whence `1 - sr ∈ N ⊆ J` and `sr ∈ J`, so `1 ∈ J`.
* Kasch applied to the simple module `R ⧸ N` yields a minimal left ideal `I ≅ R ⧸ N`; the
  composite `ψ : R ↠ R ⧸ N ≅ I ↪ R` is right multiplication by `c₀ = ψ 1 ≠ 0` and has kernel
  exactly `N`.
* On `T = M + Rb` the assignment `m + r * b ↦ r * c₀` is therefore well defined and `R`-linear,
  with range `I` simple. Simple-injectivity extends it to `g : R →ₗ[R] R`, i.e. right
  multiplication by some `c`. By construction `M * c = 0` — in particular `c ∈ r.ann B` — while
  `b * c = c₀ ≠ 0`, contradicting `b ∈ l.ann (r.ann B)`.
-/
@[dart_ring_theorem]
theorem T230 : P81.left R ∧ P107.left R → P91.left R := by
  rintro ⟨hKasch, hSI⟩
  dsimp [P81, P107, P91] at hKasch hSI ⊢
  classical
  intro B
  ext b
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hb => ?_, fun hb y hy => hy b hb⟩
  by_contra hbB
  -- Step 1: Zorn's lemma — a left ideal maximal among those containing `B` but not `b`.
  have hchain : ∀ c ⊆ {J : Ideal R | B ≤ J ∧ b ∉ J}, IsChain (· ≤ ·) c →
      ∃ ub ∈ {J : Ideal R | B ≤ J ∧ b ∉ J}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨J₀, hJ₀⟩
    · exact ⟨B, ⟨le_rfl, hbB⟩, by simp⟩
    · refine ⟨sSup c, ⟨le_trans (hcs hJ₀).1 (le_sSup hJ₀), ?_⟩, fun z hz => le_sSup hz⟩
      intro hmem
      obtain ⟨J, hJc, hbJ⟩ := (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hc.directedOn).1 hmem
      exact (hcs hJc).2 hbJ
  obtain ⟨M, hMmem, hMmax⟩ := zorn_le₀ {J : Ideal R | B ≤ J ∧ b ∉ J} hchain
  obtain ⟨hBM, hbM⟩ := hMmem
  have hkey : ∀ J : Ideal R, M < J → b ∈ J := by
    intro J hJ
    by_contra hbJ
    exact absurd (hMmax (Set.mem_ofPred.mpr ⟨le_trans hBM hJ.le, hbJ⟩) hJ.le) (not_le_of_gt hJ)
  -- Step 2: `N = {r | r * b ∈ M}` is a maximal left ideal.
  set N : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R b) M with hNdef
  have hmemN : ∀ r : R, r ∈ N ↔ r * b ∈ M := by
    intro r
    simp [hNdef, LinearMap.toSpanSingleton_apply]
  have hNcoatom : IsCoatom N := by
    constructor
    · intro htop
      have h1 : (1 : R) ∈ N := htop ▸ Submodule.mem_top
      exact hbM (by simpa using (hmemN 1).mp h1)
    · intro J hJ
      obtain ⟨r, hrJ, hrN⟩ := IsConcreteLE.exists_of_lt hJ
      have hrb : r * b ∉ M := fun h => hrN ((hmemN r).mpr h)
      have hlt : M < M ⊔ Ideal.span {r * b} := by
        refine lt_of_le_of_ne le_sup_left fun heq => hrb ?_
        exact heq ▸ (le_sup_right : Ideal.span {r * b} ≤ _) (Submodule.mem_span_singleton_self _)
      obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp (hkey _ hlt)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hw
      have hsr : (1 - s * r) * b ∈ M := by
        have hrw : (1 - s * r) * b = b - s * (r * b) := by noncomm_ring
        rw [hrw]
        have : s * (r * b) = w := by rw [← hs]; rfl
        rw [this, ← hmw]
        simpa using hm
      have h1J : (1 : R) - s * r ∈ J := hJ.le ((hmemN _).mpr hsr)
      have h2J : s * r ∈ J := by
        have := J.smul_mem s hrJ
        simpa using this
      have : (1 : R) ∈ J := by
        have := J.add_mem h1J h2J
        simpa using this
      exact (Ideal.eq_top_iff_one J).mpr this
  -- Step 3: Kasch gives a minimal left ideal isomorphic to `R ⧸ N`.
  have hsimpleQ : IsSimpleModule R (R ⧸ N) := isSimpleModule_iff_isCoatom.mpr hNcoatom
  obtain ⟨I, hIsimple, ⟨e⟩⟩ := hKasch (R ⧸ N) hsimpleQ
  -- Step 4: the embedding `ψ : R → R` with kernel `N`, i.e. right multiplication by `c₀`.
  set ψ : R →ₗ[R] R := I.subtype ∘ₗ (e : (R ⧸ N) →ₗ[R] I) ∘ₗ N.mkQ with hψdef
  set c₀ : R := ψ 1 with hc₀def
  have hψr : ∀ r : R, ψ r = r * c₀ := by
    intro r
    have h := ψ.map_smul r 1
    simpa using h
  have hkerψ : ∀ r : R, ψ r = 0 ↔ r ∈ N := by
    intro r
    simp [hψdef, Submodule.Quotient.mk_eq_zero]
  have hc₀ne : c₀ ≠ 0 := by
    intro h
    exact hbM (by simpa using (hmemN 1).mp ((hkerψ 1).mp h))
  -- Step 5: the map `m + r * b ↦ r * c₀` on `T = M + R·b`.
  set T : Ideal R := M ⊔ Ideal.span {b} with hTdef
  have hbT : b ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  have hdecomp : ∀ z : T, ∃ r : R, (z : R) - r * b ∈ M := by
    intro z
    obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨r, ?_⟩
    have hrb : r * b = w := by rw [← hr]; rfl
    rw [← hmw, hrb]
    simpa using hm
  have hwd : ∀ r s : R, (r - s) * b ∈ M → r * c₀ = s * c₀ := by
    intro r s h
    have h0 : ψ (r - s) = 0 := (hkerψ _).mpr ((hmemN _).mpr h)
    rw [hψr, sub_mul] at h0
    exact sub_eq_zero.mp h0
  let f : (T : Ideal R) →ₗ[R] R :=
    { toFun := fun z => (hdecomp z).choose * c₀
      map_add' := by
        intro z w
        have hz := (hdecomp z).choose_spec
        have hw := (hdecomp w).choose_spec
        have ht := (hdecomp (z + w)).choose_spec
        have hkey2 : ((hdecomp (z + w)).choose - ((hdecomp z).choose + (hdecomp w).choose)) * b
            ∈ M := by
          have hrw : ((hdecomp (z + w)).choose - ((hdecomp z).choose + (hdecomp w).choose)) * b
              = (((z : R) - (hdecomp z).choose * b) + ((w : R) - (hdecomp w).choose * b))
                - (((z : R) + (w : R)) - (hdecomp (z + w)).choose * b) := by noncomm_ring
          rw [hrw]
          refine M.sub_mem (M.add_mem hz hw) ?_
          have hco : ((z + w : T) : R) = (z : R) + (w : R) := rfl
          rw [← hco]
          exact ht
        rw [hwd _ _ hkey2, add_mul]
      map_smul' := by
        intro a z
        have hz := (hdecomp z).choose_spec
        have ht := (hdecomp (a • z)).choose_spec
        have hkey2 : ((hdecomp (a • z)).choose - a * (hdecomp z).choose) * b ∈ M := by
          have hrw : ((hdecomp (a • z)).choose - a * (hdecomp z).choose) * b
              = (a * (z : R) - (hdecomp (a • z)).choose * b) * (-1)
                + a * ((z : R) - (hdecomp z).choose * b) := by noncomm_ring
          rw [hrw]
          refine M.add_mem ?_ (M.smul_mem a hz)
          have hco : ((a • z : T) : R) = a * (z : R) := rfl
          rw [← hco]
          have := M.smul_mem (-1 : R) ht
          simpa [mul_comm] using (by simpa using M.smul_mem (-1 : R) ht :
            (-1 : R) * (((a • z : T) : R) - (hdecomp (a • z)).choose * b) ∈ M)
        rw [hwd _ _ hkey2, RingHom.id_apply, smul_eq_mul, mul_assoc] }
  have hfapply : ∀ z : T, f z = (hdecomp z).choose * c₀ := fun _ => rfl
  have hfb : f ⟨b, hbT⟩ = c₀ := by
    have hsp := (hdecomp ⟨b, hbT⟩).choose_spec
    have : ((hdecomp ⟨b, hbT⟩).choose - 1) * b ∈ M := by
      have hrw : ((hdecomp ⟨b, hbT⟩).choose - 1) * b = -(((⟨b, hbT⟩ : T) : R)
          - (hdecomp ⟨b, hbT⟩).choose * b) := by
        change ((hdecomp ⟨b, hbT⟩).choose - 1) * b = -(b - (hdecomp ⟨b, hbT⟩).choose * b)
        noncomm_ring
      rw [hrw]
      exact M.neg_mem hsp
    rw [hfapply, hwd _ _ this, one_mul]
  have hfM : ∀ m (hm : m ∈ M), f ⟨m, Submodule.mem_sup_left hm⟩ = 0 := by
    intro m hm
    have hsp := (hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose_spec
    have hmem : ((hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose - 0) * b ∈ M := by
      have hrw : ((hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose - 0) * b
          = m - (((⟨m, Submodule.mem_sup_left hm⟩ : T) : R)
              - (hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose * b) := by
        change ((hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose - 0) * b
            = m - (m - (hdecomp ⟨m, Submodule.mem_sup_left hm⟩).choose * b)
        noncomm_ring
      rw [hrw]
      exact M.sub_mem hm hsp
    rw [hfapply, hwd _ _ hmem, zero_mul]
  -- Step 6: the range of `f` is the minimal left ideal `I`.
  have hψrange : LinearMap.range ψ = I := by
    rw [hψdef, LinearMap.range_comp, LinearMap.range_comp]
    simp
  have hrange : LinearMap.range f = I := by
    rw [← hψrange]
    ext u
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(hdecomp z).choose, by rw [hψr]; rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r • ⟨b, hbT⟩, ?_⟩
      rw [f.map_smul, hfb, hψr, smul_eq_mul]
  -- Step 7: simple-injectivity extends `f` to right multiplication by some `c`.
  obtain ⟨g, hg⟩ := hSI T f (by rw [hrange]; exact hIsimple)
  set c : R := g 1 with hcdef
  have hgr : ∀ r : R, g r = r * c := by
    intro r
    have h := g.map_smul r 1
    simpa using h
  have hBc : ∀ β ∈ B, β * c = 0 := by
    intro β hβ
    have hβM : β ∈ M := hBM hβ
    have := hg β (Submodule.mem_sup_left hβM)
    rw [hgr] at this
    rw [this, hfM β hβM]
  have hbc : b * c = c₀ := by
    have := hg b hbT
    rw [hgr] at this
    rw [this, hfb]
  exact hc₀ne (by rw [← hbc]; exact hb c hBc)

end DartLean
