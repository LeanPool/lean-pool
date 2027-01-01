/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnLA
public import LeanPool.MandelbrotLocalConnectivity.TnID
public import LeanPool.MandelbrotLocalConnectivity.TnFI
public import LeanPool.MandelbrotLocalConnectivity.TnAC
public import LeanPool.MandelbrotLocalConnectivity.TnBC
public import LeanPool.MandelbrotLocalConnectivity.TnCB
public import LeanPool.MandelbrotLocalConnectivity.TnCC
public import LeanPool.MandelbrotLocalConnectivity.TnJA
public import LeanPool.MandelbrotLocalConnectivity.TnHB
public import LeanPool.MandelbrotLocalConnectivity.TnEJ

/-! # The tuning data, package L, II: `Onto`

Paper proof: `notes-review/TunPackages-proof.md`, L2 and L3.
* `par_class`: a parabolic parameter `≠ 1/4` is the class of a point of the copy other than its
  root;
* **`onto_of : ChiCont → Uniq → Onto`**: every parameter of `M` other than `1/4` is the class of a
  point of the copy. `Tun.DHT`, `Tun.Comp` are not used;
* `Tn.dht_uniq : Uniq → DHT`, `Tn.dht_pull : PullBack → DHT`: what is left to prove of the tuning
  theorem. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.TnL
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.MilS MLC.Tun
open MLC.TnI (T Dg Ends)

variable {n : ℕ} {t t' : ℝ} {r : ℂ}

/-- the digits of the angles of a portrait -/
lemma exists_ends (P : Po n t t' r) : ∃ A B : ℕ, Ends n A B t t' :=
  by
  have hn : 0 < n := by have := P.two_le; omega
  have h1 : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two hn.ne')
  have key :
    ∀ x : ℝ, 0 < x → (∃ m : ℤ, 2 ^ n * x = x + m) → ∃ A : ℕ, (A : ℝ) = (2 ^ n - 1) * x :=
    fun x hx ⟨m, hm⟩ =>
    by
    have h2 : (m : ℝ) = (2 ^ n - 1) * x := by linarith
    have h3 : (0 : ℝ) < m := by rw [h2]; positivity
    have h4 : 0 ≤ m := by exact_mod_cast h3.le
    refine ⟨m.toNat, ?_⟩
    rw [← h2]; exact_mod_cast Int.toNat_of_nonneg h4
  obtain ⟨A, hA⟩ := key t P.pos P.per
  obtain ⟨B, hB⟩ := key t' (P.pos.trans P.lt) P.per'
  exact ⟨A, B, TnI.ends_of P hA hB⟩

/-- **A parabolic parameter other than `1/4` is the class of a point of the copy.** -/
theorem par_class (P : Po n t t' r) {y : ℂ} (hy : y ∈ Par) (h4 : y ≠ 1 / 4) :
    ∃ c ∈ Co n t t' r, c ≠ r ∧ ∃ y₁ : M, HRes c n y₁ ∧ (y₁ : ℂ) = y :=
  by
  obtain ⟨N, hN, hr⟩ := hy
  obtain ⟨θ, hθ, -, -, -, hl, -⟩ := itf.two_rays hN hr h4
  obtain ⟨a, ha, e, h0, h1⟩ := TnI.bin' hN hθ.1 hθ.2.1 hθ.2.2
  obtain ⟨A, B, E⟩ := exists_ends P
  obtain ⟨c, hc, hcr, -, y₁, hy₁, hl₁⟩ := TnI.tune_seq P E ha h0 h1
  exact ⟨c, hc, hcr, y₁, hy₁, tendsto_nhds_unique hl₁ (e ▸ hl)⟩

/-- a subset of `M` that is compact, full and contains the boundary of `M` is `M` -/
lemma full_eq {X : Set ℂ} (hf : IsPreconnected Xᶜ) (hX : X ⊆ M) (hb : frontier M ⊆ X) : M ⊆ X := by
  intro y hy
  by_contra hyX
  obtain ⟨z, hz⟩ : ∃ z, z ∉ M := by
    by_contra! h
    exact noncompact_univ ℂ (eq_univ_of_forall h ▸ isCompact_M)
  obtain ⟨w, h1, h2⟩ := hf.inter_frontier_nonempty ⟨y, hyX, hy⟩ ⟨z, fun h => hz (hX h), hz⟩
  exact h1 (hb h2)

/-- **Surjectivity of the straightening**, from its continuity and injectivity. -/
theorem onto_of (h2 : ChiCont) (hU : Uniq) : Onto := by
  classical
  intro n t t' r P
  have h1 := Tn.coCompact n t t' r P
  have hn : 0 < n := by have := P.two_le; omega
  have hr : r ∈ Co n t t' r := ⟨P.root_mem, Or.inl rfl⟩
  have hex : ∀ c, c ∈ Co n t t' r → c ≠ r → ∃ y : M, HRes c n y := fun c hc hcr => by
    obtain ⟨U, V, β, a1, a2, a3, -⟩ := Tn.resOff n t t' r P c hc hcr
    obtain ⟨y, hy⟩ := Str.strExists _ U V a1 a2 a3
    exact ⟨y, U, V, a1, a2, a3, hy⟩
  have : Nonempty M := ⟨q4⟩
  choose! g hg using hex
  let χ : ℂ → M := fun c => if c = r then q4 else g c
  have x0 : χ r = q4 := by simp [χ]
  have x1 : ∀ c ∈ Co n t t' r, c ≠ r → HRes c n (χ c) := fun c hc h => by
    simp only [χ, h, ite_false]; exact hg c hc h
  -- the limits
  have key : ∀ (c : ℕ → ℂ) (c₀ : ℂ) (y : M), (∀ k, c k ∈ Co n t t' r) → c₀ ∈ Co n t t' r → Tendsto
      c atTop (𝓝 c₀) → Tendsto (fun k => χ (c k)) atTop (𝓝 y) → y = χ c₀ := by
    intro c c₀ y hc hc₀ hl hy
    by_cases hq : ∃ᶠ k in atTop, c k = r
    · obtain ⟨ρ, hρ, hρ'⟩ := extraction_of_frequently_atTop hq
      have e1 : c₀ = r := tendsto_nhds_unique (hl.comp hρ.tendsto_atTop)
          (by simp only [Function.comp_def, hρ']; exact tendsto_const_nhds)
      have e2 : y = q4 := tendsto_nhds_unique (hy.comp hρ.tendsto_atTop)
          (by simp only [Function.comp_def, hρ', x0]; exact tendsto_const_nhds)
      rw [e1, e2, x0]
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hq)
      have hs := tendsto_add_atTop_nat N
      have hA : ∀ k, c (k + N) ∈ Co n t t' r ∧ c (k + N) ≠ r ∧ HRes (c (k + N)) n (χ (c (k + N)))
          := fun k =>
        ⟨hc _, hN _ (by omega), x1 _ (hc _) (hN _ (by omega))⟩
      by_cases e : c₀ = r
      · rw [e, x0]; exact tendsto_nhds_unique (hy.comp hs) (TnF.rootLimit n t t' r P _ _ hA (e ▸
          hl.comp hs))
      · exact hres_unique hn (h2 n t t' r P _ _ c₀ y hA hc₀ e (hl.comp hs) (hy.comp hs))
          (x1 c₀ hc₀ e)
  have hcont : ContinuousOn χ (Co n t t' r) := by
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_seqContinuous.2 fun c c₀ hc
        => tendsto_of_subseq_tendsto fun ns hns => ?_)
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq fun k => χ (c (ns k))
    refine ⟨φ, ?_⟩
    have hl := (continuous_subtypeVal.tendsto c₀).comp (hc.comp (hns.comp hφ.tendsto_atTop))
    have e := key (fun k => c (ns (φ k))) c₀ y (fun k => (c _).property) c₀.property hl hy
    change Tendsto (fun k => χ (c (ns (φ k)))) atTop (𝓝 (χ c₀))
    rw [← e]; exact hy
  have hinj : InjOn χ (Co n t t' r) := fun c hc c' hc' h => by
    by_cases e : c = r <;> by_cases e' : c' = r
    · rw [e, e']
    · exact absurd (by rw [← x0, ← e, h]; exact x1 c' hc' e') (Tn.notQuarter n t t' r P c' hc' e')
    · exact absurd (by rw [← x0, ← e', ← h]; exact x1 c hc e) (Tn.notQuarter n t t' r P c hc e)
    · exact hU n t t' r P c hc c' hc' e e' (χ c) (x1 c hc e) (h ▸ x1 c' hc' e')
  -- the image
  let h : ℂ → ℂ := fun c => (χ c : ℂ)
  have hhc : ContinuousOn h (Co n t t' r) := continuous_subtypeVal.comp_continuousOn hcont
  have hX : h '' Co n t t' r ⊆ M := by rintro _ ⟨c, -, rfl⟩; exact (χ c).property
  have hP : Par ⊆ h '' Co n t t' r := fun y hy => by
    by_cases h4 : y = 1 / 4
    · exact ⟨r, hr, by simp only [h, x0]; exact h4.symm⟩
    · obtain ⟨c, hc, hcr, y₁, hy₁, e⟩ := par_class P hy h4
      exact ⟨c, hc, by rw [← e]; exact congrArg Subtype.val (hres_unique hn (x1 c hc hcr) hy₁)⟩
  have hfull := Tn.borsuk _ h h1 (Tn.coFull n t t' r P).isPreconnected hhc
      (Subtype.val_injective.comp_injOn hinj)
  have hall := full_eq hfull hX (dense_par.trans (closure_minimal hP (h1.image_of_continuousOn
      hhc).isClosed))
  intro y hy
  obtain ⟨c, hc, e⟩ := hall y.property
  have e' : χ c = y := Subtype.ext e
  have hcr : c ≠ r := fun e2 => hy (by rw [← e', e2, x0])
  exact ⟨c, hc, hcr, e' ▸ x1 c hc hcr⟩

end MLC.TnL

namespace MLC
open MLC.Tun

/-- **The tuning theorem from the uniqueness of the parameter with a given class.** -/
theorem Tn.dht_uniq (hU : Uniq) : DHT :=
  dht_of Tn.resOff Tn.resRoot Tn.coCompact TnE.chiCont TnF.rootLimit Tn.notQuarter hU
    (TnL.onto_of TnE.chiCont hU)

/-- **The tuning theorem from the pull-back argument**, which is proved (`Pb.pullBack`). -/
theorem Tn.dht_pull (hP : PullBack) : DHT :=
  Tn.dht_uniq
    (uniq_of hP TnH.deform (closed_of Tn.coCompact TnE.chiCont TnF.rootLimit Tn.notQuarter))

end MLC
