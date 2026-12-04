/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Background.AnswerReduction.SoundIsolate
public import LeanPool.AldousLyons.MIPRE.Background.LIDT.ModelSoundness

/-!
# Soundness of answer reduction: the extracted low-degree measurements

Piece AR-5c of `planning/answer-reduction.md` (`claim:ar-3`, `claim:ar-4`): the quantum soundness
of the seeded CL test applied to each per-seed strategy of
`MIPRE/Background/AnswerReduction/SoundIsolate`, giving for each copy and each oracle half a pair of
projective measurements of polynomials, one in each player's algebra (`GA1`, `GB1` for copies
`1`–`5`, `JA`, `JB` for the sixth copy), each consistent with the other player's point
measurements and with each other, at the error `δ_sim` of that seed's failure.

The soundness of the seeded test is a hypothesis on the model, `hL : LIDT.Simul.SoundIn M`, in
the shape of `LIDT.Simul.clSoundness`: that theorem is its tensor-product instance
(`LIDT.Simul.soundIn_tensor`), and its commuting-operator form is Phase 6 of
`planning/mipco-track.md`. The extracted measurements are the ones it provides, chosen per seed.

The errors are averaged over the seeds by Jensen's inequality (`sum_deltaSim_le`): `δ_sim` is
concave in the failure, so the average error is at most the error of the average failure, which
is at most `324` times the typed failure.
-/

@[expose] public section

noncomputable section

namespace MIPRE.LIDT.Simul

open Finset

/-- **Jensen's inequality for `ε ↦ ε^b`**, `0 ≤ b ≤ 1`, on a finite family with average at most
`E`. -/
theorem sum_rpow_le {ι : Type*} [Fintype ι] {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ε : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i) {E : ℝ} (hE : ∑ i, ε i ≤ Fintype.card ι * E) :
    ∑ i, ε i ^ b ≤ Fintype.card ι * E ^ b := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  · set N : ℝ := (Fintype.card ι : ℝ) with hNdef
    have hN : 0 < N := by rw [hNdef]; exact_mod_cast h
    have hJ := (Real.concaveOn_rpow hb0 hb1).le_map_sum (t := univ) (w := fun _ => N⁻¹)
      (p := ε) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef, mul_inv_cancel₀ hN.ne'])
      (fun i _ => Set.mem_Ici.mpr (hε i))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have havg : N⁻¹ * ∑ i, ε i ≤ E := by
      rw [inv_mul_le_iff₀ hN]
      exact hE
    have h0 : 0 ≤ N⁻¹ * ∑ i, ε i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hε i)
    have hpow := Real.rpow_le_rpow h0 havg hb0
    calc ∑ i, ε i ^ b = N * (N⁻¹ * ∑ i, ε i ^ b) := by field_simp
      _ ≤ N * (N⁻¹ * ∑ i, ε i) ^ b := by gcongr
      _ ≤ N * E ^ b := by gcongr

/-- **`δ_sim` averages**: the average of `δ_sim` over a family of failures is at most `δ_sim` of
any bound on their average. -/
theorem sum_deltaSim_le {ι : Type*} [Fintype ι] (q m d r : ℕ) (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    {E : ℝ} (hE : ∑ i, ε i ≤ Fintype.card ι * E) :
    ∑ i, deltaSim q m d r (ε i) ≤ Fintype.card ι * deltaSim q m d r E := by
  have hb0 := clB_pos
  have hb1 := clB_lt_one
  have h := sum_rpow_le hb0.le hb1.le ε hε hE
  have hA : 0 ≤ simA * ((d * m * r : ℕ) : ℝ) ^ simA := by
    have := forty_le_simA
    positivity
  simp only [deltaSim]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left h hA
  nlinarith

theorem deltaSim_nonneg (q m d r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ deltaSim q m d r ε := by
  have := forty_le_simA
  have h1 : 0 ≤ ε ^ clB := Real.rpow_nonneg hε _
  have h2 : 0 ≤ (q : ℝ) ^ (-clB) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(clB * m * d)) := Real.rpow_nonneg (by norm_num) _
  have h4 : 0 ≤ ((d * m * r : ℕ) : ℝ) ^ simA := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold deltaSim
  positivity

end MIPRE.LIDT.Simul

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT SAT Pcp

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ) (T : M.ProjStrat (typedGame V n P hk S S' check B))
  (hL : LIDT.Simul.SoundIn M)

/-- The failure of the per-seed strategy of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def eps1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  1 - (copyStrategy V n P hk S S' check B T r i y).value

/-- The failure of the sixth copy's per-seed strategy at oracle half `y`. -/
def eps6 (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  1 - (copyStrategy6 V n P hk S S' check B T y).value

theorem eps1_nonneg (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    0 ≤ eps1 V n P hk S S' check B T r i y :=
  sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)

theorem eps6_nonneg (y : Fin (V.sampler.dim n) → 𝔽₂) : 0 ≤ eps6 V n P hk S S' check B T y :=
  sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)

/-- The polynomial measurements of copy `i ≤ 5`: tuples of one polynomial in `m` variables. -/
abbrev Poly1 (P : PcpParams) (hk : 1 ≤ P.k) :=
  Fin 1 → LIDT.LowIndDegPoly (F := Fq P hk) (m := P.m) (d := dPcp)

/-- The polynomial measurements of the sixth copy: `m' + 6` polynomials in `m'` variables. -/
abbrev Poly6 (P : PcpParams) (hk : 1 ≤ P.k) :=
  Fin (P.m' + 6) → LIDT.LowIndDegPoly (F := Fq P hk) (m := P.m') (d := dPcp)

omit [NeZero P.m] in
theorem card_fq : Fintype.card (Fq P hk) = 2 ^ P.k := (shoupBinField P.k hk).card_carrier

omit [NeZero P.m] in
theorem one_le_dPcp : 1 ≤ dPcp := by
  change 1 ≤ PcpParams.d
  simp [PcpParams.d]

include hL in
theorem exists_ext1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    ∃ GA : POVMIn (Poly1 P hk) 𝒜, ∃ GB : POVMIn (Poly1 P hk) ℬ,
      IsPVMIn GA.op ∧ IsPVMIn GB.op ∧
      M.inconsistency (uniform (Fin P.m → Fq P hk))
          (Simul.tuplePOVMAIn hm (copyStrategy V n P hk S S' check B T r i y))
          (Simul.evalTuplePOVMIn GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
        ∧ M.inconsistency (uniform (Fin P.m → Fq P hk)) (Simul.evalTuplePOVMIn GA)
          (Simul.tuplePOVMBIn hm (copyStrategy V n P hk S S' check B T r i y))
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
        ∧ M.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
            (eps1 V n P hk S S' check B T r i y) :=
  hL (card_fq P hk) hm one_le_dPcp le_rfl (copyStrategy V n P hk S S' check B T r i y) _
    (eps1_nonneg V n P hk S S' check B T r i y) (by rw [eps1]; linarith)

include hL in
theorem exists_ext6 (y : Fin (V.sampler.dim n) → 𝔽₂) :
    ∃ GA : POVMIn (Poly6 P hk) 𝒜, ∃ GB : POVMIn (Poly6 P hk) ℬ,
      IsPVMIn GA.op ∧ IsPVMIn GB.op ∧
      M.inconsistency (uniform (Fin P.m' → Fq P hk))
          (Simul.tuplePOVMAIn hm' (copyStrategy6 V n P hk S S' check B T y))
          (Simul.evalTuplePOVMIn GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y)
        ∧ M.inconsistency (uniform (Fin P.m' → Fq P hk)) (Simul.evalTuplePOVMIn GA)
          (Simul.tuplePOVMBIn hm' (copyStrategy6 V n P hk S S' check B T y))
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y)
        ∧ M.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y) :=
  hL (card_fq P hk) hm' one_le_dPcp (by omega) (copyStrategy6 V n P hk S S' check B T y) _
    (eps6_nonneg V n P hk S S' check B T y) (by rw [eps6]; linarith)

/-- **Alice's polynomial measurement** of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def GA1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly1 P hk) 𝒜 :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose

/-- **Bob's polynomial measurement** of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def GB1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly1 P hk) ℬ :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose

/-- **Alice's simultaneous polynomial measurement** of the sixth copy at oracle half `y`. -/
def JA (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly6 P hk) 𝒜 :=
  (exists_ext6 V n P hk S S' check B T hL y).choose

/-- **Bob's simultaneous polynomial measurement** of the sixth copy at oracle half `y`. -/
def JB (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly6 P hk) ℬ :=
  (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose

/-- The polynomial measurements of copies `1`–`5` are projective. -/
theorem ext1_proj (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    IsPVMIn (GA1 V n P hk S S' check B T hL r i y).op ∧
      IsPVMIn (GB1 V n P hk S S' check B T hL r i y).op :=
  ⟨(exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.1,
    (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.2.1⟩

/-- The simultaneous polynomial measurements of the sixth copy are projective. -/
theorem ext6_proj (y : Fin (V.sampler.dim n) → 𝔽₂) :
    IsPVMIn (JA V n P hk S S' check B T hL y).op ∧ IsPVMIn (JB V n P hk S S' check B T hL y).op :=
  ⟨(exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.1,
    (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.2.1⟩

/-- The three conclusions for copies `1`–`5`. -/
theorem ext1_spec (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.inconsistency (uniform (Fin P.m → Fq P hk))
        (Simul.tuplePOVMAIn hm (copyStrategy V n P hk S S' check B T r i y))
        (Simul.evalTuplePOVMIn (GB1 V n P hk S S' check B T hL r i y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
      ∧ M.inconsistency (uniform (Fin P.m → Fq P hk))
        (Simul.evalTuplePOVMIn (GA1 V n P hk S S' check B T hL r i y))
        (Simul.tuplePOVMBIn hm (copyStrategy V n P hk S S' check B T r i y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
      ∧ M.inconsistency (uniform Unit) (fun _ => GA1 V n P hk S S' check B T hL r i y)
          (fun _ => GB1 V n P hk S S' check B T hL r i y)
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
          (eps1 V n P hk S S' check B T r i y) :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.2.2

/-- The three conclusions for the sixth copy. -/
theorem ext6_spec (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.inconsistency (uniform (Fin P.m' → Fq P hk))
        (Simul.tuplePOVMAIn hm' (copyStrategy6 V n P hk S S' check B T y))
        (Simul.evalTuplePOVMIn (JB V n P hk S S' check B T hL y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y)
      ∧ M.inconsistency (uniform (Fin P.m' → Fq P hk))
        (Simul.evalTuplePOVMIn (JA V n P hk S S' check B T hL y))
        (Simul.tuplePOVMBIn hm' (copyStrategy6 V n P hk S S' check B T y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y)
      ∧ M.inconsistency (uniform Unit) (fun _ => JA V n P hk S S' check B T hL y)
          (fun _ => JB V n P hk S S' check B T hL y)
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y) :=
  (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.2.2

/-- **The averaged error of copies `1`–`5`**, at a role pair where the copy is tested. -/
theorem sum_deltaSim1_le {r : Role} {i : Fin 5} (hr : LDStep r i) :
    ∑ x₀, Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
        (eps1 V n P hk S S' check B T r i ((roleFamily (V.sampler.cl n) r).eval x₀))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (324 * (1 - T.value)) :=
  Simul.sum_deltaSim_le _ _ _ _ _ (fun _ => eps1_nonneg V n P hk S S' check B T _ _ _)
    (sum_one_sub_value_copyStrategy_le V n P hk S S' check B T hr)

/-- **The averaged error of the sixth copy.** -/
theorem sum_deltaSim6_le :
    ∑ x₀, Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
        (eps6 V n P hk S S' check B T ((roleFamily (V.sampler.cl n) .oracle).eval x₀))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6) (324 * (1 - T.value)) :=
  Simul.sum_deltaSim_le _ _ _ _ _ (fun _ => eps6_nonneg V n P hk S S' check B T _)
    (sum_one_sub_value_copyStrategy6_le V n P hk S S' check B T)

end MIPRE.AnswerReduction

end

end
