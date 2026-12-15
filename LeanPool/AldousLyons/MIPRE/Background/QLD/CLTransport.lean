/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Background.QLD.CLBinary
public import LeanPool.AldousLyons.MIPRE.Foundations.ModelStrategy

/-! # Exact strategy transport between the Pauli game and its binary CL form

Question content has a canonical ambient encoding, with unused registers set
to zero. This encoding inverts the decoder on every attained CL output.
Consequently arbitrary strategies for the binary typed game pull back to the
existing Pauli game with exactly the same state, dimensions, and value.

The strategies are projective strategies of any bipartite model (Phase 4 of
`planning/mipco-track.md`); the pullback stays in the same model.
-/

@[expose] public section

noncomputable section
namespace MIPRE.QLD.PauliCL
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Place a point in the selected basis block with the provided seed and direction. -/
def pointContent (W : Bas) (u : Fin m → F) (s : F) (v : Fin m → F) : Content F m :=
  match W with
  | .X => ⟨u, 0, s, v, 0, 0⟩
  | .Z => ⟨0, u, s, v, 0, 0⟩

/-- Place the tuple's two points and two scalars into the Pauli sample registers. -/
def omegaContent (ω : Omega F m) : Content F m := ⟨ω.uX, ω.uZ, 0, 0, ω.rX, ω.rZ⟩

/-- The canonical ambient encoding of question content. -/
def canonicalVector (q : Question F m) : Coord m → F :=
  contentVector (match q with
    | .point W u => pointContent W u 0 0
    | .aline W u s => pointContent W u s 0
    | .dline W u s v => pointContent W u s v
    | .pauli _ => ⟨0, 0, 0, 0, 0, 0⟩
    | .pairB _ ω | .pair ω | .con _ ω | .var _ ω => omegaContent ω)

omit [Fintype F] [DecidableEq F] in
omit [DecidableEq F] in
omit [Fintype F] in
theorem canonicalVector_pauli [Finite F] (W : Bas) :
    canonicalVector (F := F) (m := m) (.pauli W) = 0 := by
  let : Fintype F := Fintype.ofFinite F
  classical
  funext i
  cases i with
  | point W i => cases W <;> rfl
  | scalar W => cases W <;> rfl
  | seed => rfl
  | direction i => rfl

omit [Fintype F] [DecidableEq F] in
omit [DecidableEq F] in
omit [Fintype F] in
theorem questionOfVector_canonical [Finite F] (q : Question F m) :
    questionOfVector q.ty (canonicalVector q) = q := by
  let : Fintype F := Fintype.ofFinite F
  classical
  cases q <;> (try cases ‹Bas›) <;>
    simp [questionOfVector, canonicalVector, pointContent, omegaContent,
      vectorContent, contentVector, Question.ty, Content.pt, Content.omega]

omit [DecidableEq F] in
omit [DecidableEq F] in
/-- No information is lost by decoding an attained field CL output. -/
theorem canonicalVector_question [NeZero m] (hm : m ∣ Fintype.card F)
    (T : Ty) (c : Content F m) :
    canonicalVector (c.question hm T) = (presentation hm T).eval (contentVector c) := by
  classical
  cases T <;> (try cases ‹Bas›) <;> funext i
  all_goals cases i
  all_goals (try cases ‹Bas›)
  all_goals
    simp only [canonicalVector, pointContent, omegaContent, presentation,
      seedMap, secondMap, finalMap, CL.CLFun.eval, CL.RegLinear.zero_apply,
      CL.RegLinear.id_apply, pointMap_apply, directionMap_apply,
      Pi.add_apply, Pi.zero_apply, Content.question, Content.pt, Content.omega,
      contentVector, LIDT.CL.rep]
    simp [CL.proj_apply, seedSet, directionSet, finalSet, contentVector]
  all_goals rfl

variable [Algebra (ZMod 2) F] [NeZero m] {t d : ℕ}

/-- A Pauli question tag and its binary register vector. -/
abbrev BinaryQuestion (m t : ℕ) := Ty × (Fin ((3 * m + 3) * t) → ZMod 2)

/-- Build a canonical binary encoding of the semantic question. -/
def encodeQuestion (b : Module.Basis (Fin t) (ZMod 2) F) (q : Question F m) :
    BinaryQuestion m t := (q.ty, binaryVectorEquiv b (canonicalVector q))

/-- Interpret a binary question vector in the specified field basis. -/
def decodeQuestion (b : Module.Basis (Fin t) (ZMod 2) F) (q : BinaryQuestion m t) :
    Question F m := binaryQuestion b q.1 q.2

omit [DecidableEq F] in
theorem encodeQuestion_seed (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (c : Content F m) :
    encodeQuestion b (c.question hm T) =
      (T, (binaryPresentation hm b T).eval (binaryVectorEquiv b (contentVector c))) := by
  classical
  simp only [encodeQuestion, Content.question_ty, canonicalVector_question,
    binaryPresentation_eval]

omit [DecidableEq F] in
/-- The inverse law is restricted to actual CL outputs, as required. -/
theorem encode_decode_eval (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty)
    (x : Fin ((3 * m + 3) * t) → ZMod 2) :
    encodeQuestion b (decodeQuestion b (T, (binaryPresentation hm b T).eval x)) =
      (T, (binaryPresentation hm b T).eval x) := by
  classical
  obtain ⟨z, rfl⟩ := (binaryVectorEquiv (m := m) b).surjective x
  obtain ⟨c, rfl⟩ := (contentEquiv (F := F) (m := m)).surjective z
  change encodeQuestion b (binaryQuestion b T
    ((binaryPresentation hm b T).eval (binaryVectorEquiv b (contentVector c)))) = _
  rw [binaryQuestion_presentation, encodeQuestion_seed]
  rfl

/-- Evaluate one side of a typed-edge sample to obtain the corresponding binary question. -/
def binaryQuery (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (w : Bool) (p : TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2)) : BinaryQuestion m t :=
  let T := if w then p.1.val.2 else p.1.val.1
  (T, (binaryPresentation hm b T).eval p.2)

/-- The actual typed binary CL game, with the existing Pauli acceptance rule
applied to decoded questions. -/
def binaryGame (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) :
    Game (BinaryQuestion m t) (BinaryQuestion m t) (Answer F m d) (Answer F m d) := by
  letI : Nonempty TyEdge := ⟨⟨(.pair, .pair), by decide⟩⟩
  exact SampledGame.game (binaryQuery hm b false) (binaryQuery hm b true)
    (fun x y a b' => accepts hm (decodeQuestion b x) (decodeQuestion b y) a b')

section Model

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

/-- Play the binary game's measurements at the canonical encoding of each
Pauli question. The model, and so the shared state, is unchanged. -/
def pullbackStrategy (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (S : M.ProjStrat (binaryGame (d := d) hm b)) : M.ProjStrat (qldGame (d := d) hm) where
  PA q := S.PA (encodeQuestion b q)
  PB q := S.PB (encodeQuestion b q)
  projA q := S.projA (encodeQuestion b q)
  projB q := S.projB (encodeQuestion b q)
  ψ_unit := S.ψ_unit

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
theorem pullbackStrategy_value (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F)
    (S : M.ProjStrat (binaryGame (d := d) hm b)) :
    (pullbackStrategy hm b S).value = S.value := by
  unfold BipartiteModel.ProjStrat.value BipartiteModel.povmValue
  simp_rw [qldGame_mu_binaryPresentation hm b]
  rw [SampledGame.sum_dist_mul]
  change _ = ∑ x, ∑ y, SampledGame.dist (binaryQuery hm b false)
    (binaryQuery hm b true) x y * M.condWin _ S.PA S.PB x y
  rw [SampledGame.sum_dist_mul]
  apply congrArg (fun r : ℝ => r /
    (Fintype.card (TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2)) : ℝ))
  refine Finset.sum_congr rfl fun p _ => ?_
  have hA := encode_decode_eval hm b p.1.val.1 p.2
  have hB := encode_decode_eval hm b p.1.val.2 p.2
  simp only [decodeQuestion] at hA hB
  unfold BipartiteModel.condWin
  simp only [pullbackStrategy, binaryGame, SampledGame.game, binaryQuery, Bool.false_eq_true,
    ↓reduceIte, decodeQuestion, hA, hB, qldGame_D]
  rfl

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
theorem pullbackStrategy_pauli_A (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F)
    (S : M.ProjStrat (binaryGame (d := d) hm b)) (W : Bas) :
    (pullbackStrategy hm b S).PA (.pauli W) = S.PA (.pauli W, 0) := by
  simp only [pullbackStrategy, encodeQuestion, Question.ty, canonicalVector_pauli, map_zero]

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
theorem pullbackStrategy_pauli_B (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F)
    (S : M.ProjStrat (binaryGame (d := d) hm b)) (W : Bas) :
    (pullbackStrategy hm b S).PB (.pauli W) = S.PB (.pauli W, 0) := by
  simp only [pullbackStrategy, encodeQuestion, Question.ty, canonicalVector_pauli, map_zero]

end Model

end MIPRE.QLD.PauliCL
end

end
