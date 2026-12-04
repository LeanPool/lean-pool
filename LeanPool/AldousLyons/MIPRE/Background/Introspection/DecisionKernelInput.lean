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
public import LeanPool.AldousLyons.MIPRE.Background.QLD.PauliBinaryInterface
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.DecisionPreparation
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.Types
public import LeanPool.AldousLyons.MIPRE.Foundations.Cost.FiniteEncoding
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryReadProgram

/-! # Canonical raw input parsing for the introspection decision kernel

Only the fixed finite question labels are decoded by a lookup table. The
source programs arrive as typed compiler metadata, never through a claimed
polynomial-time decoder for arbitrary program syntax.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram

/-- The Pauli or auxiliary question type used by the seven-level introspection kernel. -/
abbrev Label := QuestionType QLD.Ty 7
/-- The index followed by the two typed questions and the two raw answers. -/
abbrev Fields := ℕ × Label × BitStr × Label × BitStr × BitStr × BitStr
/-- The raw query, source metadata, and resource bounds accepted by the decision kernel. -/
abbrev Input := DecisionPreparation.KernelInput

/-- The finite list of valid data encodings of question types. -/
def labelKeys : List Data := (Finset.univ.image (encode : Label → Data)).toList
/-- Decode a question type only when the data is a valid table key. -/
def labelOption (d : Data) : Option Label := if d ∈ labelKeys then decode d else none

theorem table_not_mem (f : Data → Data) (xs : List Data) (d : Data)
    (h : d ∉ xs) : finiteTable f xs d = .nil := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [finiteTable, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, id_apply, const_apply,
      h.1, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

/-- Look up the option-valued question type in a finite table. -/
def labelDecoder : PolyTimeFun Data (Option Label) := by
  let table := finiteTable (fun d => encode (labelOption d)) labelKeys
  exact {
    toFun := labelOption
    code := table.code
    closed := table.closed
    timeBound := table.timeBound
    computes := fun d => by
      obtain ⟨t, ht, hr⟩ := table.computes d
      have he : table d = encode (labelOption d) := by
        by_cases h : d ∈ labelKeys
        · exact finiteTable_apply_of_mem _ _ _ h
        · rw [table_not_mem _ _ _ h]
          simp only [labelOption, ite_eq_right h]
          rfl
      rw [he] at hr
      exact ⟨t, ht, hr⟩ }

/-- Read the encoded question type, defaulting to the Pauli X type on malformed data. -/
def labelReader : PolyTimeFun Data Label :=
  (finiteFunction (fun t : Option Label => t.getD (.inl (.pauli .X)))).comp labelDecoder

@[simp] theorem labelReader_encode (t : Label) : labelReader (encode t) = t := by
  have ht : encode t ∈ labelKeys := by simp [labelKeys]
  simp [labelReader, labelDecoder, labelOption, ht, SizedEncoding.decode_encode]

/-- Take the right branch of the encoded data tree the prescribed number of times. -/
def tailN : ℕ → PolyTimeFun Data Data
  | 0 => PolyTimeFun.id Data
  | n + 1 => treeTail.comp (tailN n)

/-- Read the game index from the first field of the raw tuple. -/
def indexField : PolyTimeFun Data ℕ := readNat.comp treeHead
/-- Read the question type at the first endpoint. -/
def leftLabelField : PolyTimeFun Data Label := labelReader.comp (treeHead.comp (tailN 1))
/-- Read the first question's register bits from the raw tuple. -/
def leftQuestionField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 2))
/-- Read the question type at the second endpoint. -/
def rightLabelField : PolyTimeFun Data Label := labelReader.comp (treeHead.comp (tailN 3))
/-- Read the second question's register bits from the raw tuple. -/
def rightQuestionField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 4))
/-- Read the first player's answer bits from the raw tuple. -/
def leftAnswerField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 5))
/-- Read the second player's answer bits from the tail of the raw tuple. -/
def rightAnswerField : PolyTimeFun Data BitStr := readBits.comp (tailN 6)

/-- Decode all seven fields of the raw decision query. -/
def readFields : PolyTimeFun Data Fields :=
  indexField.pair (leftLabelField.pair (leftQuestionField.pair
    (rightLabelField.pair (rightQuestionField.pair (leftAnswerField.pair rightAnswerField)))))

@[simp] theorem readFields_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    readFields (encode (n,T,x,U,y,a,b)) = (n,T,x,U,y,a,b) := by
  simp [readFields, indexField, leftLabelField, leftQuestionField, rightLabelField,
    rightQuestionField, leftAnswerField, rightAnswerField, tailN,
    encode_prod, readBits_encode, readNat_encode]

@[simp] theorem leftLabelField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftLabelField (encode (n,T,x,U,y,a,b)) = T :=
  congrArg (fun z : Fields => z.2.1) (readFields_encode n T U x y a b)

@[simp] theorem leftQuestionField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftQuestionField (encode (n,T,x,U,y,a,b)) = x :=
  congrArg (fun z : Fields => z.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightLabelField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightLabelField (encode (n,T,x,U,y,a,b)) = U :=
  congrArg (fun z : Fields => z.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightQuestionField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightQuestionField (encode (n,T,x,U,y,a,b)) = y :=
  congrArg (fun z : Fields => z.2.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem leftAnswerField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftAnswerField (encode (n,T,x,U,y,a,b)) = a :=
  congrArg (fun z : Fields => z.2.2.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightAnswerField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightAnswerField (encode (n,T,x,U,y,a,b)) = b :=
  congrArg (fun z : Fields => z.2.2.2.2.2.2) (readFields_encode n T U x y a b)

/-- Project the original encoded query before parsing. -/
def raw : PolyTimeFun Input Data := fst
/-- Project the source program metadata from the prepared input. -/
def metadata : PolyTimeFun Input DecisionPreparation.Metadata := fst.comp snd
/-- Project the clock, source index, Pauli parameters, register width, and cutoff. -/
def resourceTail : PolyTimeFun Input (Unary × ℕ × PauliSamplerParameters.Parameters × ℕ × ℕ) :=
  snd.comp snd
/-- Read the unary simulation clock from the prepared input. -/
def budget : PolyTimeFun Input Unary := fst.comp resourceTail
/-- Read the original source-verifier index. -/
def sourceIndex : PolyTimeFun Input ℕ := fst.comp (snd.comp resourceTail)
/-- Read the unary parameters of the Pauli comparison. -/
def parameters : PolyTimeFun Input PauliSamplerParameters.Parameters :=
  fst.comp (snd.comp (snd.comp resourceTail))
/-- Read the padded binary register width. -/
def registerWidth : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp (snd.comp resourceTail)))
/-- Read the answer cutoff inherited from the source game. -/
def originalCutoff : PolyTimeFun Input ℕ := snd.comp (snd.comp (snd.comp (snd.comp resourceTail)))
/-- Read the original sampler program. -/
def sourceSampler : PolyTimeFun Input Prog := fst.comp (fst.comp metadata)
/-- Read the original decider program. -/
def sourceDecider : PolyTimeFun Input Prog := snd.comp (fst.comp metadata)

/-- Read the first endpoint type from the prepared query. -/
def leftType : PolyTimeFun Input Label := leftLabelField.comp raw
/-- Read the second endpoint type from the prepared query. -/
def rightType : PolyTimeFun Input Label := rightLabelField.comp raw
/-- Read the first endpoint question bits from the prepared query. -/
def leftQuestion : PolyTimeFun Input BitStr := leftQuestionField.comp raw
/-- Read the second endpoint question bits from the prepared query. -/
def rightQuestion : PolyTimeFun Input BitStr := rightQuestionField.comp raw
/-- Read the raw first-player answer. -/
def leftBits : PolyTimeFun Input BitStr := leftAnswerField.comp raw
/-- Read the raw second-player answer. -/
def rightBits : PolyTimeFun Input BitStr := rightAnswerField.comp raw

/-- Check that decoding and re-encoding recovers the input data tree. -/
def canonical : PolyTimeFun Input Bool := equal raw (encoded.comp (readFields.comp raw))

theorem canonical_encode (M : DecisionPreparation.Metadata) (clock : Unary) (N Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (n : ℕ) (T U : Label) (x y a b : BitStr) :
    canonical (encode (n,T,x,U,y,a,b),M,clock,N,p,Q,R) = true := by
  simp [canonical, raw, readFields_encode, equal_iff]

end MIPRE.Introspection.DecisionKernel
end

end
