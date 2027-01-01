/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
meta import LeanPool.ErdosNesetril.Replay.SparseVectorLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedSquare
meta import LeanPool.ErdosNesetril.Replay.MatrixLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedMatrix

/-! Check the exact matrix and square-decomposition data for the flag certificate for block 0. -/

@[expose] public section

/- EN.Certificate.ReplaySquareRows.Block000Matrix -/
section
/- EN.Certificate.ReplaySquareRows.Block001Matrix -/
section
section
section
namespace EN.Certificate.ReplaySquareRows.Block001


/-- The nonzero integer entries of vector 0 in group 0 of the square decomposition. -/
noncomputable def vector0Entry0 : Array (Nat × Int) :=
  sparseVector% "0 -410682332845239;1 2427453104\
    45568;2 253246171881612;3 176619054432256;4 92034260031441;5 65401900932186;6 32512902430720;\
    7 408917125365760"

/-- The nonzero integer entries of vector 1 in group 0 of the square decomposition. -/
noncomputable def vector0Entry1 : Array (Nat × Int) :=
  sparseVector% "0 1004643565620240;1 -575970549\
    432320;2 -608620691887026;3 -447132603514880;4 -239800326646062;5 -156222547087152;6 -12282264\
    2892800;7 -941248256933888"

/-- The nonzero integer entries of vector 2 in group 0 of the square decomposition. -/
noncomputable def vector0Entry2 : Array (Nat × Int) :=
  sparseVector% "0 206384874356388;1 -1363943368\
    94976;2 -144433527990297;3 -73281671528448;4 -31482069291855;5 -30469277074236;6 -175085683998\
    72;7 -195161233555456"

/-- The nonzero integer entries of vector 3 in group 0 of the square decomposition. -/
noncomputable def vector0Entry3 : Array (Nat × Int) :=
  sparseVector% "0 -703778174773128;1 3774034068\
    11136;2 395670629126955;3 339677085171712;4 214089697202199;5 94017848443974;6 163734823632896;\
    7 569113835470848"

/-- The nonzero integer entries of vector 4 in group 0 of the square decomposition. -/
noncomputable def vector0Entry4 : Array (Nat × Int) :=
  sparseVector% "0 -295815333526986;1 1312482949\
    85728;2 135149702143911;3 170947348791296;4 133094601859947;5 27571029523128;6 125907033391104;\
    7 171131159969792"

/-- The nonzero integer entries of vector 5 in group 0 of the square decomposition. -/
noncomputable def vector0Entry5 : Array (Nat × Int) :=
  sparseVector% "0 -549536653629327;1 3398544538\
    99264;2 349468075994037;3 221329328439296;4 143969531255823;5 56099046379467;6 211727459287040;\
    7 333324694323200"

/-- The nonzero integer entries of vector 6 in group 0 of the square decomposition. -/
noncomputable def vector0Entry6 : Array (Nat × Int) :=
  sparseVector% "0 72396255470721;1 -65961168207\
    872;2 -72263244338922;3 -8883468763136;4 40164663943131;5 -40297675074930;6 165300674756608;7 \
    -279454664359936"

/-- Part 0 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch0 : Array (Array (Nat × Int)) := #[vector0Entry0, vector0Entry1,
    vector0Entry2, vector0Entry3, vector0Entry4, vector0Entry5, vector0Entry6]

/-- The packed integer codes for vector batch 0 in square group 0. -/
noncomputable def codePart0Batch0 : List Int := [
    (certificateNumeral% "359925879568176666460616873518294715517239534697756320014149258969344\
    6039666024227064765854691730685942438631241804102912007219430760934398490287464676082961\
    636498852090908770522653727546107354421392022265672904696841347174976442777035936")
    ,
    -(certificateNumeral% "82847986976803180609704076876894473093405837506729109506734536113338\
    4352829573463789874377437551565127995248669982995823705324741950732747796160130920146466\
    6067228347894291511967493640145239055120539568675245447589304032372045865972892224")
    ,
    -(certificateNumeral% "17177949830843544605379763606952591581525692122147581529065838957123\
    1221358628690506339703387999812313702646947949245665513546539110173773734586544121177449\
    2886365582679878102465625248514299985641467473726559082729559871603689788386388704")
    ,
    (certificateNumeral% "500929858643223714469011016839097447468493359367439990324761446896434\
    2676000530868319744600959287488877789920210291170278515628565043151792614382588378474200\
    547476262975152951070529007717035426418532282937542401257433299816415605898347520")
    ,
    (certificateNumeral% "150628402316376176750008277917522494580147774026412296228361490707986\
    1876825721612010839541836663585963961678987831747706892552133985615693328994651552216238\
    264915121493063227030769412102754829588754911608356233816152791035248919406943072")
    ,
    (certificateNumeral% "293389971571283711242093739147966474435982142266961713422799188538699\
    6890366851479388061851583722745534938068449568403715050033794361371409893229517324221282\
    920580957212952333091400055552123365821888447104269550982138033181124728526254064")
    ,
    -(certificateNumeral% "24597396301074972121999335735212463187746775462455887093030841914580\
    5100453433419555668092286621509595438898284541155431888644620125759422726479545879870276\
    3410884163842356760259962899464791162572664133411365898414769337839455849645576544")]

end EN.Certificate.ReplaySquareRows.Block001
end

section
namespace EN.Certificate.ReplaySquareRows.Block001


/-- The nonzero integer entries of vector 0 in group 1 of the square decomposition. -/
noncomputable def vector1Entry0 : Array (Nat × Int) := sparseVector% "1 67108864"

/-- The nonzero integer entries of vector 1 in group 1 of the square decomposition. -/
noncomputable def vector1Entry1 : Array (Nat × Int) := sparseVector% "0 -47453133;2 47453133"

/-- The nonzero integer entries of vector 2 in group 1 of the square decomposition. -/
noncomputable def vector1Entry2 : Array (Nat × Int) := sparseVector% "3 67108864"

/-- The nonzero integer entries of vector 3 in group 1 of the square decomposition. -/
noncomputable def vector1Entry3 : Array (Nat × Int) := sparseVector% "0 -47453133;4 47453133"

/-- The nonzero integer entries of vector 4 in group 1 of the square decomposition. -/
noncomputable def vector1Entry4 : Array (Nat × Int) := sparseVector% "0 -47453133;5 47453133"

/-- The nonzero integer entries of vector 5 in group 1 of the square decomposition. -/
noncomputable def vector1Entry5 : Array (Nat × Int) := sparseVector% "6 67108864"

/-- The nonzero integer entries of vector 6 in group 1 of the square decomposition. -/
noncomputable def vector1Entry6 : Array (Nat × Int) := sparseVector% "7 67108864"

/-- Part 0 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch0 : Array (Array (Nat × Int)) := #[vector1Entry0, vector1Entry1,
    vector1Entry2, vector1Entry3, vector1Entry4, vector1Entry5, vector1Entry6]

/-- The packed integer codes for vector batch 0 in square group 1. -/
noncomputable def codePart1Batch0 : List Int := [(67108864) * (70668422442346489040683827239857 :
    Int)^1,
    (certificateNumeral% "236982176684987921219476270660632949456491053334168117906673050646543\
    584")
    , (67108864) * (70668422442346489040683827239857 : Int)^3,
    (certificateNumeral% "118349513542877838388088248292526728518609906863316308804508281682232\
    0692067317313528232273990703201775842539962933008088265081762532800")
    ,
    (certificateNumeral% "836357341889429797302209403335687268056099388697868247831195410213036\
    1326388544361784880650965877089099786028805050395473910486270608778879456844146454929830\
    3339478448")
    , (67108864) * (70668422442346489040683827239857 : Int)^6, (67108864) *
    (70668422442346489040683827239857 : Int)^7]

end EN.Certificate.ReplaySquareRows.Block001
end

section
namespace EN.Certificate.ReplaySquareRows.Block001


/-- The root size and ordered flag specifications of this certificate block. -/
noncomputable def block : CertificateBlock := ⟨1, #[
  ⟨1, 1, 3, 0⟩,
  ⟨2, 3, 3, 0⟩,
  ⟨2, 3, 7, 0⟩,
  ⟨2, 5, 3, 0⟩,
  ⟨2, 5, 7, 0⟩,
  ⟨2, 5, 7, 2⟩,
  ⟨2, 7, 7, 0⟩,
  ⟨2, 7, 7, 2⟩
], #[
  ⟨mkRat (1) 20282409603651670423947251286016, vectorPart0Batch0⟩,
  ⟨mkRat (1) 36893488147419103232, vectorPart1Batch0⟩
]⟩

/-- The checked integer encodings of the sparse vectors, in square group order. -/
noncomputable def encodings : List (List Int) :=
  [
  codePart0Batch0,
  codePart1Batch0
]

theorem boundOK : sparseSquareBound block 20282409603651670423947251286016 =
    35334211221173244520341913619928 := by
  decide +kernel

theorem baseOK : sparseSquareBase block 20282409603651670423947251286016 =
    70668422442346489040683827239857 := by
  rw [sparseSquareBase, boundOK]
  decide +kernel

theorem denOK : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ 20282409603651670423947251286016 := by
  have h : (block.squares.toList.all fun sq => decide (sq.weight.den ∣
    20282409603651670423947251286016)) = true := by
    decide +kernel
  exact fun sq hs => of_decide_eq_true (List.all_eq_true.mp h sq hs)

theorem encodingsOK : (block.squares.toList.map fun sq =>
    sq.vectors.toList.map (packSparseVector 70668422442346489040683827239857 8)) = encodings := by
  decide +kernel

theorem packedOK :
    proposedPackedVectors block 20282409603651670423947251286016 encodings =
      packSparseSquares block (sparseSquareBase block 20282409603651670423947251286016) 8
        20282409603651670423947251286016 := by
  rw [baseOK]
  exact proposedPackedVectors_eq block 70668422442346489040683827239857 8
    20282409603651670423947251286016 encodings encodingsOK

end EN.Certificate.ReplaySquareRows.Block001
end
end

section
section
namespace EN.Certificate.ReplaySquareRows.Block001


/-- The integer numerators of row 0 of the flag certificate matrix. -/
noncomputable def matrixRow0 : List Int := integerRow% "2114319391288700798965831179111 -120245740\
    4794255964898638954496 -1262218238960744786129785480923 -948765321357688249210317570048 -55269\
    7906308083965268959854735 -299403246019872047567085843453 -397222032179929502904074895360 -180\
    8391096525064749273474662400"
/-- The integer numerators of row 1 of the flag certificate matrix. -/
noncomputable def matrixRow1 : List Int := integerRow% "-1202457404794255964898638954496 691258026\
    728101365217763524608 722322291709342947735553179648 536841422755658932717262733312 3092987858\
    02398672115967459328 170836327282514345047118315520 220394907431557357202764201984 10369740886\
    97933421889340833792"
/-- The integer numerators of row 2 of the flag certificate matrix. -/
noncomputable def matrixRow2 : List Int := integerRow% "-1262218238960744786129785480923 722322291\
    709342947735553179648 758822355587213874305578707660 562939796394549502803934445568 3239088582\
    34588288663051374870 179487025138942623161155398393 229363177798474564307886538752 10895982823\
    99411779971667984384"
/-- The integer numerators of row 3 of the flag certificate matrix. -/
noncomputable def matrixRow3 : List Int := integerRow% "-948765321357688249210317570048 5368414227\
    55658932717262733312 562939796394549502803934445568 432637044869292065564666101760 25276601878\
    8358688344834572288 133059506174780058061548552192 184476957510356967209633316864 806213485496\
    834162722175188992"
/-- The integer numerators of row 4 of the flag certificate matrix. -/
noncomputable def matrixRow4 : List Int := integerRow% "-552697906308083965268959854735 3092987858\
    02398672115967459328 323908858234588288663051374870 252766018788358688344834572288 15409256006\
    7150964580900843082 74696488006344712025007636783 121929451177769429095195607040 4508725436207\
    71918920711929856"
/-- The integer numerators of row 5 of the flag certificate matrix. -/
noncomputable def matrixRow5 : List Int := integerRow% "-299403246019872047567085843453 1708363272\
    82514345047118315520 179487025138942623161155398393 133059506174780058061548552192 74696488006\
    344712025007636783 45219732874584712380922808277 45929403203685509500992749568 267920270504881\
    050381094748160"
/-- The integer numerators of row 6 of the flag certificate matrix. -/
noncomputable def matrixRow6 : List Int := integerRow% "-397222032179929502904074895360 2203949074\
    31557357202764201984 229363177798474564307886538752 184476957510356967209633316864 12192945117\
    7769429095195607040 45929403203685509500992749568 133739424096204767875330736128 2714289911553\
    74733895474872320"
/-- The integer numerators of row 7 of the flag certificate matrix. -/
noncomputable def matrixRow7 : List Int := integerRow% "-1808391096525064749273474662400 103697408\
    8697933421889340833792 1089598282399411779971667984384 806213485496834162722175188992 45087254\
    3620771918920711929856 267920270504881050381094748160 271428991155374733895474872320 163610197\
    6675062314760239316992"

/-- The contiguous group 0 of rows of integer matrix numerators. -/
noncomputable def matrixPart0 : List (List Int) := [matrixRow0, matrixRow1, matrixRow2,
    matrixRow3, matrixRow4, matrixRow5, matrixRow6, matrixRow7]

theorem matrixPartOK0 : ∀ row ∈ matrixPart0, row.length = 8 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 20282409603651670423947251286016 := by
  have h : matrixPart0.all (fun row => decide (row.length = 8) &&
      row.all (fun d => decide (d.natAbs ≤ 35334211221173244520341913619928))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block001
end

section
namespace EN.Certificate.ReplaySquareRows.Block001


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

theorem matrixCheck :
    packRow (70668422442346489040683827239857 ^ 8) (matrixRows.map (packRow
      70668422442346489040683827239857)) =
      packSparseMatrix block 70668422442346489040683827239857 8 20282409603651670423947251286016
        := by
  decide +kernel

theorem checkedNumerators : matrixRows = List.ofFn (fun i : Fin 8 =>
    List.ofFn fun j : Fin 8 => replaySquareNumerator block 20282409603651670423947251286016
      i.val j.val) := by
  refine packedSparseMatrix_sound block 8 20282409603651670423947251286016 matrixRows
    (by decide +kernel) ?_ ?_
  · intro row hr
    have checks : ∀ l ∈ matrixParts, ∀ z ∈ l, z.length = 8 ∧
        ∀ d ∈ z, d.natAbs ≤ sparseSquareBound block 20282409603651670423947251286016 := by
      intro l hl
      simp only [matrixParts, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl
      · exact matrixPartOK0
    obtain ⟨part, hpart, hrow⟩ := List.mem_flatten.mp hr
    exact checks part hpart row hrow
  · rw [baseOK]
    exact matrixCheck

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 8) : ℚ :=
  (((matrixRows[i.val]?.getD [])[j.val]?.getD 0 : Int) : ℚ) / 20282409603651670423947251286016

theorem matrixQ_eq (i j : Fin 8) : matrixQ i j = replaySquareCoefficient block i.val j.val := by
  have hr : matrixRows[i.val]?.getD [] =
      List.ofFn (fun h : Fin 8 => replaySquareNumerator block 20282409603651670423947251286016
        i.val h.val) := by
    rw [checkedNumerators, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  exact replaySquareCoefficient_of_row block 8 20282409603651670423947251286016 i.val _ hr denOK
    (by decide) j


end EN.Certificate.ReplaySquareRows.Block001
end
end
end

/- EN.Certificate.ReplaySquareRows.Block003Matrix -/
section
section
section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The nonzero integer entries of vector 0 in group 0 of the square decomposition. -/
noncomputable def vector0Entry0 : Array (Nat × Int) :=
  sparseVector% "0 7950880;1 18707135;2 -1073331;\
    3 8830230;4 30538351;5 -8855291;6 -25057025;7 -6025257;8 -5473792"

/-- The nonzero integer entries of vector 1 in group 0 of the square decomposition. -/
noncomputable def vector0Entry1 : Array (Nat × Int) :=
  sparseVector% "0 3953405;1 7250701;2 -1207950;\
    3 2916324;4 13556004;5 -2409005;6 -11062343;7 -1769113;8 -1703791"

/-- The nonzero integer entries of vector 2 in group 0 of the square decomposition. -/
noncomputable def vector0Entry2 : Array (Nat × Int) :=
  sparseVector% "0 815385;1 2601617;2 1204933;3 \
    -1226080;4 3798048;5 -38959;6 -2081554;7 -139322;8 -1112282"

/-- The nonzero integer entries of vector 3 in group 0 of the square decomposition. -/
noncomputable def vector0Entry3 : Array (Nat × Int) :=
  sparseVector% "0 4196481;1 5873523;2 -539588;\
    3 1547395;4 8665431;5 -1976863;6 -9119394;7 -763587;8 -2107754"

/-- The nonzero integer entries of vector 4 in group 0 of the square decomposition. -/
noncomputable def vector0Entry4 : Array (Nat × Int) :=
  sparseVector% "0 5233874;1 13628412;2 -1116045;\
    3 7669294;4 21727639;5 -6130894;6 -19227079;7 -3626866;8 -4037303"

/-- The nonzero integer entries of vector 5 in group 0 of the square decomposition. -/
noncomputable def vector0Entry5 : Array (Nat × Int) :=
  sparseVector% "0 1308902;1 7232957;2 716442;3 \
    2977052;4 11192351;5 -1539499;6 -9510138;7 -2931350;8 -1532539"

/-- The nonzero integer entries of vector 6 in group 0 of the square decomposition. -/
noncomputable def vector0Entry6 : Array (Nat × Int) :=
  sparseVector% "0 -6938720;1 -15036281;2 -15946\
    9;3 -4615419;4 -22460417;5 3940942;6 21512185;7 3937930;8 3086479"

/-- The nonzero integer entries of vector 7 in group 0 of the square decomposition. -/
noncomputable def vector0Entry7 : Array (Nat × Int) :=
  sparseVector% "0 -5809133;1 -7662489;2 3510877;\
    3 -5251866;4 -16679123;5 3501354;6 14256960;7 3356946;8 3658494"

/-- The nonzero integer entries of vector 8 in group 0 of the square decomposition. -/
noncomputable def vector0Entry8 : Array (Nat × Int) :=
  sparseVector% "0 -3930037;1 -10327539;2 433004;\
    3 -3997496;4 -18174526;5 3771769;6 13679869;7 2199745;8 2802072"

/-- Part 0 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch0 : Array (Array (Nat × Int)) := #[vector0Entry0, vector0Entry1,
    vector0Entry2, vector0Entry3, vector0Entry4, vector0Entry5, vector0Entry6, vector0Entry7,
      vector0Entry8]

/-- The packed integer codes for vector batch 0 in square group 0. -/
noncomputable def codePart0Batch0 : List Int := [
    -(certificateNumeral% "70459710107554454936912469587818803742715332189114698263334783597561\
    21034662181272541079504041504208690805516464074286692109589839670842891002")
    ,
    -(certificateNumeral% "21931527530432342375197082078188151975453077066111412856704980431738\
    17443214603389335297144613314782158603570360379057723070809082351294292434")
    ,
    -(certificateNumeral% "14317509192503274376946267599579516463507014885018763926485852183288\
    76117017134196537783312660371851360576502783355661738399159117828071964798")
    ,
    -(certificateNumeral% "27131417455767104631311984201557562628538233526581539164273749257419\
    73598722255620405903530638418887990623120664357077399539395682419866214524")
    ,
    -(certificateNumeral% "51968945658943548245201239838568188715274088744573254351155120169860\
    27783256839121575156263159686197069574143355741485634428381390524999064196")
    ,
    -(certificateNumeral% "19727138639634351825476735296967364598311244972377335814127297166960\
    90583473653706355965457140644437294258023246740397923084086023349948913982")
    ,
    (certificateNumeral% "397297550935538959118832963683104561845501169759854805268241886489336\
    5668192965034196543751181029542625675472340793263667544754026875154101326")
    ,
    (certificateNumeral% "470928428903084602867403570262214912589193121422697421649756956342779\
    1761215086068345946535574606252496071594195079243267872068578207483973006")
    ,
    (certificateNumeral% "360688131409624855764737033624664852835773562260198112995699966858454\
    6065415699441707058350096965635126483602185782323411935093997741843679819")]

end EN.Certificate.ReplaySquareRows.Block003
end

section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The nonzero integer entries of vector 0 in group 1 of the square decomposition. -/
noncomputable def vector1Entry0 : Array (Nat × Int) := sparseVector% "0 1"

/-- The nonzero integer entries of vector 1 in group 1 of the square decomposition. -/
noncomputable def vector1Entry1 : Array (Nat × Int) := sparseVector% "1 1"

/-- The nonzero integer entries of vector 2 in group 1 of the square decomposition. -/
noncomputable def vector1Entry2 : Array (Nat × Int) := sparseVector% "2 1"

/-- The nonzero integer entries of vector 3 in group 1 of the square decomposition. -/
noncomputable def vector1Entry3 : Array (Nat × Int) := sparseVector% "3 1"

/-- The nonzero integer entries of vector 4 in group 1 of the square decomposition. -/
noncomputable def vector1Entry4 : Array (Nat × Int) := sparseVector% "4 1"

/-- The nonzero integer entries of vector 5 in group 1 of the square decomposition. -/
noncomputable def vector1Entry5 : Array (Nat × Int) := sparseVector% "5 1"

/-- The nonzero integer entries of vector 6 in group 1 of the square decomposition. -/
noncomputable def vector1Entry6 : Array (Nat × Int) := sparseVector% "6 1"

/-- The nonzero integer entries of vector 7 in group 1 of the square decomposition. -/
noncomputable def vector1Entry7 : Array (Nat × Int) := sparseVector% "7 1"

/-- The nonzero integer entries of vector 8 in group 1 of the square decomposition. -/
noncomputable def vector1Entry8 : Array (Nat × Int) := sparseVector% "8 1"

/-- Part 0 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch0 : Array (Array (Nat × Int)) := #[vector1Entry0, vector1Entry1,
    vector1Entry2, vector1Entry3, vector1Entry4, vector1Entry5, vector1Entry6, vector1Entry7,
      vector1Entry8]

/-- The packed integer codes for vector batch 0 in square group 1. -/
noncomputable def codePart1Batch0 : List Int := [(1) * (77393871165799843 : Int)^0, (1) *
    (77393871165799843 : Int)^1, (1) * (77393871165799843 : Int)^2, (1) * (77393871165799843 :
    Int)^3, (1) * (77393871165799843 : Int)^4, (1) * (77393871165799843 : Int)^5, (1) *
    (77393871165799843 : Int)^6, (1) * (77393871165799843 : Int)^7, (1) * (77393871165799843 :
    Int)^8]

end EN.Certificate.ReplaySquareRows.Block003
end

section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The root size and ordered flag specifications of this certificate block. -/
noncomputable def block : CertificateBlock := ⟨2, #[
  ⟨1, 3, 5, 1⟩,
  ⟨2, 7, 5, 1⟩,
  ⟨2, 7, 13, 1⟩,
  ⟨2, 13, 9, 2⟩,
  ⟨2, 35, 5, 1⟩,
  ⟨2, 35, 13, 1⟩,
  ⟨2, 35, 13, 5⟩,
  ⟨2, 39, 13, 1⟩,
  ⟨2, 39, 13, 5⟩
], #[
  ⟨mkRat (1) 4503599627370496, vectorPart0Batch0⟩,
  ⟨mkRat (1) 8192, vectorPart1Batch0⟩
]⟩

/-- The checked integer encodings of the sparse vectors, in square group order. -/
noncomputable def encodings : List (List Int) :=
  [
  codePart0Batch0,
  codePart1Batch0
]

theorem boundOK : sparseSquareBound block 4503599627370496 = 38696935582899921 := by
  decide +kernel

theorem baseOK : sparseSquareBase block 4503599627370496 = 77393871165799843 := by
  rw [sparseSquareBase, boundOK]
  decide +kernel

theorem denOK : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ 4503599627370496 := by
  have h : (block.squares.toList.all fun sq => decide (sq.weight.den ∣ 4503599627370496)) = true
    := by
    decide +kernel
  exact fun sq hs => of_decide_eq_true (List.all_eq_true.mp h sq hs)

theorem encodingsOK : (block.squares.toList.map fun sq =>
    sq.vectors.toList.map (packSparseVector 77393871165799843 9)) = encodings := by
  decide +kernel

theorem packedOK :
    proposedPackedVectors block 4503599627370496 encodings =
      packSparseSquares block (sparseSquareBase block 4503599627370496) 9 4503599627370496 := by
  rw [baseOK]
  exact proposedPackedVectors_eq block 77393871165799843 9 4503599627370496 encodings encodingsOK

end EN.Certificate.ReplaySquareRows.Block003
end
end

section
section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The integer numerators of row 0 of the flag certificate matrix. -/
noncomputable def matrixRow0 : List Int := integerRow% "224114678928837 474401785178415 -404851770\
    29408 209512378646885 788394089675440 -184870259010652 -681855896587274 -136507723176809 -1368\
    27143860805"
/-- The integer numerators of row 1 of the flag certificate matrix. -/
noncomputable def matrixRow1 : List Int := integerRow% "474401785178415 1073856830547928 -67875968\
    828264 469211153382848 1760643134689231 -414565374561012 -1512740679260128 -308673102530804 -2\
    99513979148379"
/-- The integer numerators of row 2 of the flag certificate matrix. -/
noncomputable def matrixRow2 : List Int := integerRow% "-40485177029408 -67875968828264 1920198291\
    2677 -41172796383031 -128328707131640 32471312565176 109861988805105 22906192410869 2470384808\
    2120"
/-- The integer numerators of row 3 of the flag certificate matrix. -/
noncomputable def matrixRow3 : List Int := integerRow% "209512378646885 469211153382848 -411727963\
    83031 223470439158862 781815708566686 -191489085663185 -669698732644493 -140515644983057 -1353\
    87727853041"
/-- The integer numerators of row 4 of the flag certificate matrix. -/
noncomputable def matrixRow4 : List Int := integerRow% "788394089675440 1760643134689231 -12832870\
    7131640 781815708566686 2916756633696386 -686266097489411 -2495881915933791 -511159199244374 -\
    498890460052849"
/-- The integer numerators of row 5 of the flag certificate matrix. -/
noncomputable def matrixRow5 : List Int := integerRow% "-184870259010652 -414565374561012 32471312\
    565176 -191489085663185 -686266097489411 170653408203322 585459649751157 121450822306434 11944\
    0240987872"
/-- The integer numerators of row 6 of the flag certificate matrix. -/
noncomputable def matrixRow6 : List Int := integerRow% "-681855896587274 -1512740679260128 1098619\
    88805105 -669698732644493 -2495881915933791 585459649751157 2151573023720585 438076136150179 4\
    26629666520159"
/-- The integer numerators of row 7 of the flag certificate matrix. -/
noncomputable def matrixRow7 : List Int := integerRow% "-136507723176809 -308673102530804 22906192\
    410869 -140515644983057 -511159199244374 121450822306434 438076136150179 93947941264256 874943\
    35377811"

/-- The contiguous group 0 of rows of integer matrix numerators. -/
noncomputable def matrixPart0 : List (List Int) := [matrixRow0, matrixRow1, matrixRow2,
    matrixRow3, matrixRow4, matrixRow5, matrixRow6, matrixRow7]

theorem matrixPartOK0 : ∀ row ∈ matrixPart0, row.length = 9 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 4503599627370496 := by
  have h : matrixPart0.all (fun row => decide (row.length = 9) &&
      row.all (fun d => decide (d.natAbs ≤ 38696935582899921))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block003
end

section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The integer numerators of row 8 of the flag certificate matrix. -/
noncomputable def matrixRow8 : List Int := integerRow% "-136827143860805 -299513979148379 24703848\
    082120 -135387727853041 -498890460052849 119440240987872 426629666520159 87494335377811 885058\
    86375864"

/-- The contiguous group 8 of rows of integer matrix numerators. -/
noncomputable def matrixPart8 : List (List Int) := [matrixRow8]

theorem matrixPartOK8 : ∀ row ∈ matrixPart8, row.length = 9 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 4503599627370496 := by
  have h : matrixPart8.all (fun row => decide (row.length = 9) &&
      row.all (fun d => decide (d.natAbs ≤ 38696935582899921))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block003
end

section
namespace EN.Certificate.ReplaySquareRows.Block003


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0, matrixPart8]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

theorem matrixCheck :
    packRow (77393871165799843 ^ 9) (matrixRows.map (packRow 77393871165799843)) =
      packSparseMatrix block 77393871165799843 9 4503599627370496 := by
  decide +kernel

theorem checkedNumerators : matrixRows = List.ofFn (fun i : Fin 9 =>
    List.ofFn fun j : Fin 9 => replaySquareNumerator block 4503599627370496 i.val j.val) := by
  refine packedSparseMatrix_sound block 9 4503599627370496 matrixRows (by decide +kernel) ?_ ?_
  · intro row hr
    have checks : ∀ l ∈ matrixParts, ∀ z ∈ l, z.length = 9 ∧
        ∀ d ∈ z, d.natAbs ≤ sparseSquareBound block 4503599627370496 := by
      intro l hl
      simp only [matrixParts, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · exact matrixPartOK0
      · exact matrixPartOK8
    obtain ⟨part, hpart, hrow⟩ := List.mem_flatten.mp hr
    exact checks part hpart row hrow
  · rw [baseOK]
    exact matrixCheck

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 9) : ℚ :=
  (((matrixRows[i.val]?.getD [])[j.val]?.getD 0 : Int) : ℚ) / 4503599627370496

theorem matrixQ_eq (i j : Fin 9) : matrixQ i j = replaySquareCoefficient block i.val j.val := by
  have hr : matrixRows[i.val]?.getD [] =
      List.ofFn (fun h : Fin 9 => replaySquareNumerator block 4503599627370496 i.val h.val) := by
    rw [checkedNumerators, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  exact replaySquareCoefficient_of_row block 9 4503599627370496 i.val _ hr denOK (by decide) j


end EN.Certificate.ReplaySquareRows.Block003
end
end
end

/- EN.Certificate.ReplaySquareRows.Block004Matrix -/
section
section
section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 0 of the square decomposition. -/
noncomputable def vector0Entry0 : Array (Nat × Int) :=
  sparseVector% "0 1231120875125319;1 -396570705\
    002496;2 -222897995202792;3 131276435069052;4 771459341352960;5 -1000192651557372;6 1230653347\
    47264;7 -282338533572608;8 -648587037900800;9 630233300467712;10 -818684117385216;11 -13162652\
    0543232;12 -321505605576792;13 -1574815257329664;14 -89585251290444;15 -231458740371456;16 -34\
    2150516572160;17 -32370631639040;18 283929596795812;19 -484992002031616;20 59920967239892;21 1\
    085694986420224;22 -336388731323172;23 461323511005184;24 -491303456473088;25 -110615164721561\
    6;26 -212177290002432;27 -304683369365504;28 1586273424769024;29 -946964589969408;30 -10012618\
    34960896;31 -865473759543296;32 146853400507632;33 220742796967936"

/-- The nonzero integer entries of vector 1 in group 0 of the square decomposition. -/
noncomputable def vector0Entry1 : Array (Nat × Int) :=
  sparseVector% "0 -112174506565217;1 2890402931\
    67104;2 181344615322416;3 -2935450807380;4 -179705189761024;5 133813279559232;6 -2084959693372\
    92;7 -533682435653632;8 34869228863488;9 319232034209792;10 303439171026944;11 -44337081614336\
    0;12 -177101545982088;13 603074880077824;14 94959982946556;15 -256964672094208;16 -32519908596\
    1216;17 165498780123136;18 -174993818466104;19 -153784256823296;20 -90441485454760;21 -1766350\
    93450752;22 263914707780548;23 -335705649709056;24 -261655044816896;25 -449474233106432;26 227\
    911365820416;27 412149625126912;28 106446737899520;29 74468290461696;30 191221876129792;31 -14\
    4660404109312;32 90969743898852;33 372193007501312"

/-- The nonzero integer entries of vector 2 in group 0 of the square decomposition. -/
noncomputable def vector0Entry2 : Array (Nat × Int) :=
  sparseVector% "0 -930587491708001;1 5471922552\
    8320;2 318950349271008;3 429192139168884;4 -139151571681280;5 -46383159757116;6 -2231589874342\
    92;7 945971915653120;8 -698800037429248;9 532773781635072;10 139609254133760;11 -3687124733788\
    16;12 122699755810632;13 352421662425088;14 -221256876051120;15 946456710086656;16 -1461021709\
    43488;17 63466194862080;18 46100183242168;19 132688182771712;20 -242340419949012;21 6332829956\
    83328;22 214957449653056;23 -461796225843200;24 69481833431040;25 -837706527539200;26 44928820\
    7335424;27 94393180618752;28 404223262982144;29 565752151146496;30 238096343891968;31 35368169\
    8455552;32 545864967463452;33 433398975823872"

/-- The nonzero integer entries of vector 3 in group 0 of the square decomposition. -/
noncomputable def vector0Entry3 : Array (Nat × Int) :=
  sparseVector% "0 2741014996521874;1 -955366351\
    306752;2 -1559046870210648;3 581253805742064;4 -598858027499520;5 -681754606310232;6 -59531056\
    2611856;7 -2132980885618688;8 843748472782848;9 -549868019908608;10 -566711539466240;11 -11090\
    04579241984;12 204257645310264;13 612277652815872;14 -159801842003076;15 -715029108228096;16 5\
    50999206920192;17 -813829193728000;18 -109712092269472;19 307091503841280;20 -708558998711300;\
    21 5017595543552;22 805293288607676;23 214110025285632;24 -897632595607552;25 1520884695171072;\
    26 -542304582500352;27 -849750689579008;28 -359283141115904;29 29429921218560;30 -72166617487\
    7696;31 -712919205543936;32 -527368115845116;33 -527075165339648"

/-- The nonzero integer entries of vector 4 in group 0 of the square decomposition. -/
noncomputable def vector0Entry4 : Array (Nat × Int) :=
  sparseVector% "0 -3065800557095362;1 822532139\
    646976;2 -266276422578348;3 791849671120872;4 548489872277504;5 1920205072972368;6 -3381736134\
    49308;7 1018617797804032;8 1205220705042432;9 -369922580414464;10 1225881376784384;11 -7518928\
    12529664;12 929378341181472;13 3225713981259776;14 -224015611391208;15 -227565352517632;16 534\
    735239512064;17 536685691535360;18 213017576275900;19 -612378852982784;20 -843865492293736;21 \
    -1400974308540416;22 692870217434164;23 -754979820273664;24 1433269778251776;25 18968331147018\
    24;26 109860431593472;27 788039257292800;28 -1863524301144064;29 1055076164567040;30 139450581\
    9357184;31 512612668276736;32 237327543885432;33 918484124958720"

/-- The nonzero integer entries of vector 5 in group 0 of the square decomposition. -/
noncomputable def vector0Entry5 : Array (Nat × Int) :=
  sparseVector% "0 877892064605418;1 16032925011\
    1488;2 -432060396339936;3 -397714767737196;4 -374105341689856;5 -85683085257588;6 409135787787\
    636;7 -735368731164672;8 218238562598912;9 -207965806133248;10 -395294294409216;11 -4258932520\
    38656;12 -82635265431264;13 254910067113984;14 152461411765572;15 -472476467331072;16 44849122\
    246656;17 -669754247348224;18 332459504646500;19 1502898982748160;20 163910576278108;21 -60674\
    6808680448;22 -512403138293112;23 705196049039360;24 -375829502623744;25 1189068943654912;26 6\
    7468835946496;27 -408495144828928;28 -824156174155776;29 79000017829888;30 -527469228589056;3\
    1 -281333511225344;32 -437387485050516;33 -979998525620224"

/-- The nonzero integer entries of vector 6 in group 0 of the square decomposition. -/
noncomputable def vector0Entry6 : Array (Nat × Int) :=
  sparseVector% "0 270779536547359;1 -1571904343\
    24480;2 -17134187451108;3 -75867309790272;4 -565040528752640;5 -697830019457844;6 352197722563\
    596;7 49078054420480;8 101401761939456;9 267870399365120;10 -381301559394304;11 15402021158912;\
    12 267425547647076;13 -775025237950464;14 -246282899145192;15 913696847036416;16 -34967529927\
    4752;17 -943410236096512;18 141756071251740;19 1392301695827968;20 338280166460544;21 87432246\
    5914880;22 -523198094828200;23 -564025037422592;24 188107487969280;25 -237276810444800;26 8044\
    6884937728;27 -226276057022464;28 650289187127296;29 -608207365996544;30 -21386521214976;31 26\
    7674173046784;32 157502073365364;33 -540023686430720"

/-- The nonzero integer entries of vector 7 in group 0 of the square decomposition. -/
noncomputable def vector0Entry7 : Array (Nat × Int) :=
  sparseVector% "0 1056171970656074;1 -430613421\
    09696;2 306864415920972;3 -533288938155792;4 -433113360498688;5 -1178505201493620;6 5554024777\
    58856;7 -556371674136576;8 -631251207716864;9 1031932733292544;10 -659068637151232;11 94430332\
    0858624;12 -243809262228168;13 -2432470565781504;14 -76416437445348;15 350197943107584;16 -429\
    330299617280;17 28196728733696;18 -94261856302240;19 17711371386880;20 923899006290392;21 6268\
    35981336576;22 -853359908132688;23 84854326689792;24 -412926477336576;25 -1278383325446144;26 \
    -82378814914560;27 181629335109632;28 1293410610708480;29 -1706755042050048;30 -15849315159244\
    8;31 -506599177191424;32 119511664523160;33 627972537057280"

/-- The nonzero integer entries of vector 8 in group 0 of the square decomposition. -/
noncomputable def vector0Entry8 : Array (Nat × Int) :=
  sparseVector% "0 -1981329070231509;1 -83850914\
    955264;2 287000534447172;3 1000591257874572;4 685761322024960;5 989616866711928;6 -81470063241\
    0756;7 861535542968320;8 1131771395571712;9 -1104111537750016;10 701132741541888;11 -516722146\
    67264;12 599074545121416;13 1508180987215872;14 -144501053798556;15 283130149732352;16 1071670\
    576021504;17 187212792594432;18 -8558724465060;19 -1538717130948608;20 -1086756181063520;21 47\
    130555187200;22 1130508411779384;23 -349113195429888;24 1488335017082880;25 909980358148096;2\
    6 -440126505222144;27 332659175718912;28 -782194075238400;29 1128572181807104;30 8773455860203\
    52;31 245292293160960;32 55449175723032;33 829983371034624"

/-- The nonzero integer entries of vector 9 in group 0 of the square decomposition. -/
noncomputable def vector0Entry9 : Array (Nat × Int) :=
  sparseVector% "0 -1681036482847034;1 902455843\
    88096;2 1456602389314800;3 -1448054181936180;4 -255688261500928;5 -546626495341836;6 159567879\
    0761328;7 1604754400608256;8 -1718865239212032;9 2515119426764800;10 380918501998592;11 166630\
    9603459072;12 -197624456566992;13 -2186157412581376;14 -138442617402180;15 2131728902651904;1\
    6 -1514134348759040;17 593127467384832;18 -3963341781036;19 1777296658661376;20 21932527677835\
    28;21 814449816502272;22 -2189557659265812;23 -439100276473856;24 466374124109824;25 -24445957\
    95329024;26 1171743314018304;27 63260036431872;28 1868491430821888;29 -1730442860429312;30 -71\
    692130975744;31 -557062090129408;32 959570112333924;33 1266619946893312"

/-- The nonzero integer entries of vector 10 in group 0 of the square decomposition. -/
noncomputable def vector0Entry10 : Array (Nat × Int) :=
  sparseVector% "0 -54827347387566;1 -779536564\
    22400;2 60126536136576;3 93720507112596;4 284265900146688;5 395006142905556;6 -399582902677140;\
    7 282747629207552;8 271067734081536;9 -760077946454016;10 -284594733580288;11 -42806623705497\
    6;12 -126821155317948;13 402507960418304;14 182236924035348;15 81916300623872;16 6372300706283\
    52;17 104833977679872;18 -220141382992520;19 -470883302899712;20 -330811041969980;21 -10089522\
    4233984;22 554913422957740;23 -88875758256128;24 136624520298496;25 260482250309632;26 -695172\
    937547776;27 193485860765696;28 89331561660416;29 437439197872128;30 -80102213812224;31 297013\
    094645760;32 -150848954306232;33 -384270187102208"

/-- The nonzero integer entries of vector 11 in group 0 of the square decomposition. -/
noncomputable def vector0Entry11 : Array (Nat × Int) :=
  sparseVector% "0 1044125226771861;1 -47442530\
    8741632;2 172652530044540;3 -714617229600456;4 359527954251776;5 -470782532493000;6 2734562714\
    13780;7 -255968508116992;8 -781300722040832;9 606398379458560;10 -301997404192768;11 764167023\
    755264;12 -478257729628224;13 -1568172016664576;14 119816503449552;15 -255018246602752;16 -422\
    448688267264;17 298029928153088;18 -491928085999900;19 -105563853684736;20 896193895657808;21 \
    315645199646720;22 -406002554932744;23 144740129439744;24 -760368930488320;25 -528760134696960;\
    26 -15744544800768;27 -252067067199488;28 1167218029101056;29 -665454448214016;30 -7348404501\
    87264;31 -619636810842112;32 54041146360656;33 218395597340672"

/-- The nonzero integer entries of vector 12 in group 0 of the square decomposition. -/
noncomputable def vector0Entry12 : Array (Nat × Int) :=
  sparseVector% "0 -397543714231250;1 -38966896\
    099328;2 354418149562932;3 -443196317967312;4 -298171393638400;5 -134208848875920;6 5754518060\
    76420;7 540776111013888;8 -519453477437440;9 328099531063296;10 -102452418314240;11 7278471696\
    87552;12 -153397567173396;13 -1295125913272320;14 8641215519300;15 1031090651267072;16 -711637\
    157806080;17 164111774121984;18 286496823504364;19 897533811359744;20 523186636319864;21 65625\
    3554524160;22 -870311989953868;23 135000485789696;24 416413185474560;25 -1618178857762816;26 3\
    11931395112960;27 405260229148672;28 1227671304404992;29 -596467341328384;30 -103505759043584;\
    31 -226853730123776;32 204992409621636;33 254452116226048"

/-- The nonzero integer entries of vector 13 in group 0 of the square decomposition. -/
noncomputable def vector0Entry13 : Array (Nat × Int) :=
  sparseVector% "0 -93237080164765;1 -424776828\
    977152;2 619890905880792;3 38143777368060;4 -530875406090240;5 -287601101298420;6 -41581661947\
    644;7 100589744685056;8 -267125759410176;9 265758886068224;10 45276203057152;11 73177115918336\
    0;12 -185072723263428;13 -1357024713506816;14 -61321406025516;15 1086188102352896;16 -29015537\
    4051328;17 -541465721700352;18 -3655003738540;19 610858971430912;20 50622648145872;21 11399648\
    50995200;22 -91086807810592;23 -464826593705984;24 -142893025067008;25 -1182240482525184;26 53\
    4454456025088;27 -148922085408768;28 994562759720960;29 -288442218971136;30 154433870626816;3\
    1 411351029645312;32 21809080301736;33 -370886263701504"

/-- The nonzero integer entries of vector 14 in group 0 of the square decomposition. -/
noncomputable def vector0Entry14 : Array (Nat × Int) :=
  sparseVector% "0 -84646566719731;1 1605058806\
    41536;2 134096859482040;3 212067671751936;4 466809526419456;5 -300663050688;6 -339985753692312;\
    7 -137040326819840;8 -2917088100352;9 117606673547264;10 147826063441920;11 -107027900661760;\
    12 19072173402828;13 319038492246016;14 -20428383943968;15 -498083599220736;16 203914578231296;\
    17 -148009136422912;18 -271136953500600;19 -473884411297792;20 -177906362948600;21 -167360916\
    881408;22 478629966234684;23 87562303569920;24 -186370979004416;25 208067274735616;26 -4137798\
    3365120;27 66815732482048;28 -194702141816832;29 240182624256000;30 -127117073317888;31 479173\
    39508736;32 72728000323524;33 -113225806905344"

/-- The nonzero integer entries of vector 15 in group 0 of the square decomposition. -/
noncomputable def vector0Entry15 : Array (Nat × Int) :=
  sparseVector% "0 -408540355268226;1 349827770\
    61376;2 831202174692708;3 -922773054880404;4 86174760697856;5 -768613959828624;6 9485805361687\
    20;7 627466536222720;8 -489634861678592;9 1220508641132544;10 -212598465232896;11 223605661106\
    176;12 -2078257412868;13 -848139539972096;14 -109959348850260;15 654855274233856;16 -527399972\
    241408;17 -124702496391168;18 -108729785600304;19 584672018956288;20 1421404521222840;21 55271\
    2898871296;22 -1311891911166672;23 -459109455364096;24 65920500236288;25 -1118939375468544;26 \
    19564381339648;27 108608985497600;28 517157817417728;29 -1286657848377344;30 79329388134400;3\
    1 -773455158968320;32 431986559264988;33 1306386512216064"

/-- Part 0 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch0 : Array (Array (Nat × Int)) := #[vector0Entry0, vector0Entry1,
    vector0Entry2, vector0Entry3, vector0Entry4, vector0Entry5, vector0Entry6, vector0Entry7,
      vector0Entry8, vector0Entry9,
    vector0Entry10, vector0Entry11, vector0Entry12, vector0Entry13, vector0Entry14, vector0Entry15]

/-- Chunk 0 of the packed integer codes in this vector batch. -/
noncomputable def codePart0Batch0Chunk0 : List Int := [
    (certificateNumeral% "461904297662446788593891861137461167907165745608914955917548738477710\
    6313614898752359489715916911620820059824597733060443832583887794292759166432284171356543\
    5362294608585228380924857370927017487573844082092746169786143470747822861979526325348083\
    2943093701484880465073142618221185708621452532475680322908517734492902568485393231981430\
    1987836811445733946507299182590109318958578094635296539876824049281120048264904265435984\
    1864824595220072142442523200619291745688569842190448798447652695080754803200619177685329\
    6296005699314802758012490492094504938522195392656618178442644390006775445901542787847707\
    4234859602820797230589324652571033333218964008571482170460344276693577245625343328476277\
    0815357629405557351532759114023074510548407247075318852958399583551934027287288341733470\
    3625329897662618540416739046603239085505298000060661900750257932274935899552756033018063\
    5220783182040290783360053234912406689397132450580603034404863278256777254522429102422526\
    9611209146433820151193152230276790044871506081195378440226139705350599043474511386551140\
    2236416707836635122935206078250475305050859454192539795995821032425740651815410438626108\
    3563693117987757306014680650520753075769951356681691524978066071201090924504689611131012\
    7105830735407047395618749789716621249349259158982634921627577820457278555103656554480610\
    5443705507270530304458177543878274928273097424676741449961494281778653097904397727853377\
    8348758563571559915476567829413350891657193593581588622537597194591669139304502761046886\
    7462988163876803806016686338571066998255910133630441173455661490814713706427861336242755\
    4897487085335864247833740274887539362041294118710615145589185527013692007097347242384822\
    4330223855572149278163283063579113806116708276001072513672680638233705250165259062337643\
    5472024234227877821863177100077280745028254992696148109402850714678892184799320009482388\
    3144246166592110843091690493965876087333503948357038280361730871511297328566647352860011\
    266370280820188622642003485872639878494852789512199999")
    ,
    (certificateNumeral% "778813859777898873383981754971344410893932978036693286624838043472184\
    6195019180657624738974589410400199164873256443294319262274291549221820388192621326268168\
    0990485970855811224365645397860951217899959575805336003373073421825086646259497926200683\
    6629367757696982163913436781183419383477753688013739334838704166715831642354388121085348\
    6937151425525824168377629355282364979086580186971057000899388535793459086943289528413222\
    5828273324367396014344806607976027087617480200840642253800273865275483579356727439093844\
    5237977796349247942691283325663647744311304997708187447582447852928850096105853774949799\
    3265378276861935796422394533558657461011032237105262270253811241728446856760314382543254\
    7369439948962938539295200008045468549849446837604058509309882024176069128225837635828269\
    6642322908886017709159524141696192212182523429485509883644079524791524448926293804492488\
    4794201727935447535694297907881098070663283948596841924375122651196578668093209130339496\
    6753627751581143449919543893313059499288725861526464619469982065956088740014906683719238\
    1702527196127504376617974979192185105236947383791360579195023523556755294173523352826102\
    8510474149653659540232751975261507990854511138653663574047887735159336784303250110443836\
    4632137519663001880499331267676725019014433965607528479947400743146826602382246111227550\
    8258728895351433625172742979053497514655745832123582025171931053905992413446501908396442\
    1471204479036330094252651788685928353951831737112479501946301749463365741497564693779177\
    0245715715156275789861218020198553681366182250028413781448984085140498695088130092971907\
    9693098933610788038570213646527275081049393731921707572865427322604463935759184669037802\
    6850605187923138732991112596511088945974611041422847494769611255315218067784642046788295\
    3045452303328272505702028740677119450941391131309863097642244572929900482849795648613040\
    0466312469759174500446349032386545333776708402090715498966384048457281246121158374255012\
    584589257613295526596611685981894432835240791746850875")
    ,
    (certificateNumeral% "906887347108443985105774175855334581390378888085431202499059016649537\
    0086484879647242511094513472674434828191254306116832160934656602098840257489584494172804\
    4962786053935134194666078037985101148275547836962064573283822848008302363970366928725433\
    2475547338235887666437101973594407657839907772497795804286453258855759892296028487854665\
    2999227032643957043320693817321149524506036609746717470806640382312953257418918353730658\
    2466366389759201367757134050230764119329784978156692501495322777509856090369773335725283\
    7676401726731525953093143620928752698480446661370612339355977454632565632112063268221970\
    7702291961965093642184886144684548714266193899417315792615832442326947493622714842400670\
    0872903049146607100248047548006815242627428993139400678375959927351640689942278631347094\
    9256645602212461823832216834126411879615971030646506740729511514362011608107953577530883\
    8259132163767445033270092463083912708411116952772196251546624633933595606799062691761392\
    9812512387001866285239028684134394858094366706130535463763945840030236566483514127083485\
    4462647222902636642242768311973326459087027436540089279055334089979989203009557407781173\
    9114949806658094480285207315926460848164888753518064660724499603732207243736126196701908\
    5143019392377400981162589524547994265500603359733624966145019484886035361709208637165251\
    3419802687997405409797040017575489842017040580711093504326854934757319561964271401742500\
    4200452244972603805471711666332749637862192744758926774145690941392281648067793488225971\
    3639279416700772758769394489939745331271767811632659429122714866468406521391711610791643\
    2149454836516178050017165074666402065287712778237522446421685696152183617756094824787396\
    5463417838548414943379808163723002642947371636753316955710753329862509918152118550184877\
    5881865493357744650233004049885683454577909213551043952352997973825184545945747178080790\
    1620699788189468084243056941341111839667576520065297033596338942107016789682456527993791\
    636500087093653336701229861929837752508053440539110907")
    ,
    -(certificateNumeral% "11029047715513528846394157832774078842644424189639809119001422484568\
    7974033388977185859822274859366459795671287942487013614534939230053891197369988759022408\
    8333745635541167879923527338698386019888988853001057865592983566738406308640708293305656\
    6891262888768315551987705301547531626049660099256890430685750644631435653200956533328441\
    0298934089684114189474069097615314261557813423266814473993205229839491952962889387163200\
    8399739974429375375963754293363387511523275333069761839296185253396518611943499457211088\
    9228838836965278478240456249876525990915169553753724686103168377509625410761178522769993\
    0822361967535626309189999960704256815201039741073154907451741796059731321890220883338310\
    9654316750244275007702041571127576185129435590347041841078167639594402099497422772572648\
    0335265242106189208553067783130138034519194898504129645586320517665828579238444969230319\
    5431119789048876436438613101013031591930340080813229574510592670479075719869421401573827\
    3411793625353503757335211415645308643794777946341523314634053429632845488951569770170517\
    3751537065172272146693134006034261725036864136115397560348846962449387327832650954939988\
    6426052225503503305064175832544003817681662052160110021258493348064354198942509981568078\
    0554449939887197882418028330835257437591960877526972463010849167768361311395604577099991\
    4613699895862544107112238564972232502056501054791768376342698899672900798332977618994711\
    7668916505666568716565314167213254984979350429013499570055243770295380315072893797548990\
    0481871888749096883399464667465735259231007447609006165432972716587664501888584241474985\
    8232723590421852332667176719615100352491322199539937882232307869577250962620213441009997\
    8892836186008245702952425928844007105238623761525430720404593676516020518226110179393569\
    5937732455931453703307523921189423697100342640643055365808889277740428610964107293453206\
    5436660189408785345866627786469707750669488989297443314577991529101039168447939384807946\
    04592007045048057110024883516721377783369931339139769614")
    ,
    (certificateNumeral% "192192801070102085509196694506854281467501098522416835978042875519156\
    1872032437319530251564804829463941813959486262078769745059128526951591032446306428465601\
    6819879547371135250047619884116981930294971996669609606248365853551268543807327967313318\
    1773167699746380952534452657019089871854054190819069111646427295946945504058152136988398\
    0185994877613139482883783800856780023583009236288571578132294552407440247641292716372848\
    9662199683511626836439861177218708949315172792718870253704258209906044111653289302024068\
    6194344250911939959058231748724329857612734086728691165794514000395009756525701434051005\
    3888452652567133886511895016871221457148654790172222364459802610742184445201419727559223\
    7509088165263051505201587147237891693737203736091767972296842603183016684844836346661882\
    0129625967585694883549268995578332683807548495326210949535609500281892588560633508860858\
    1329587271446419743537222642426952367474329923222652631013604862587612933654500113330872\
    5340358370052562219448970422088146189528212771191701043723307033354861262482052226215442\
    8605309413323283700478481099116726847442104785674535528265364640098840297256590442044120\
    7698464207641717029131240462458519102642483371475589532036637824494554203242869983838304\
    8558643936485229223630375463198947315085169047022593917942481744857559728281134429104593\
    6263211447261476003015543917093161351271457888285113869661205254602027295654982557011780\
    4554373351557886505771748780633257145407007075420878131851538629422113436183623934136350\
    8600603617641775182055424626603363164772013117936497310161620403364497417818694438549449\
    6479352235896640722195795846003772903124510565382309221744693978372745209238416619455953\
    5607722519029205868217899267984381984949610117084331596414257161691692980051660225295813\
    6382703209186868831797347073023951219310380441399359005843410507725483363798684621950939\
    0719632584940931439160050403483431101886026250701793460716991716105618091383960260806779\
    5500358329245278473955281761636898434789411350955225862")
    ,
    -(certificateNumeral% "20506468926938298865250366761213663903111455771317984289169576959422\
    1735186587599258655459600921246886491753615139867401920790012080424624546178002664203307\
    3842444649458020175608284909257531132813851367580744599416797352644919631850531925337103\
    5254411957116493005074789870693302782134160948572340550254364319456954851318975260324250\
    7458351447855038570087698852773304723366854762741020977439754276000502202649067804471551\
    1501898272916376159919183358161139201505721145455819665446922595878283457073537498605067\
    4689626336232076421639444821118964224522459934314712973050121830773325527086250761686230\
    2299339313740757334620505229958805251259271748635869306086994638015289547011023292414927\
    4012677063897329100587350235376390515572439446173082449191530562840349131283217665631311\
    9605985070564782651728770991518744732257108499708786423595165330498415737219038870952028\
    5983382643551136518568601753420630630973554368281408433733934880392739213481939286510545\
    8184455576114477612502857947089188237501094361116383710061401773375960836266039343640912\
    9671889954850257684498049626232882543122155763150217566206229737356216089952881620209656\
    9156058821250898795724735216833927212339209054731412615071117374335542508951170499816660\
    6977220233468398372087513396997671279200414219529078665330784226999744146183664192266962\
    6532022156667390102652635697236931856034104399499633522418611847312359866683045402053848\
    7398513314530238994559992300318605154945016988093842237599656402494120699643799555151891\
    3846975354235216972135061514781663140296030359430855394121923998915524514098016288413080\
    5465238791216158140537671593380561209629808249350154884676257620860199907852776423023583\
    1164653250534313527207452347158985987218664917220566196969598336222317324811239748735017\
    9489411882379345136876375758491668971324401297269331147988887150856976423497835828491242\
    7823898157143479346379160291100878589231105670477226721424427942557909914936926132619171\
    64152657959007646808921859872542541918647171542965223562")
    ,
    -(certificateNumeral% "11299995516415397385235616584854296107423910236875499257505121981866\
    8702685934110546335805704295268864010149914750756151975704033142445820242759008155340959\
    6245071804859305404709941301462584182145832118973305875093963566470583814127513759350848\
    0411581640848348802547823074846462805869618524872418375944007269578917312471197806198020\
    4842607394536139374682080926503915825696606322634607848058704144921911088893517340403593\
    2086675173278619565939013297182552139706581619633018505753291925531132293504698672337612\
    1108646749302831512980891332525430050247770717047536756303625204503782842890734999785976\
    7761028653804683852837471102684352637497801445997003317907634719323776264677515782719593\
    0075979947573904683426576198705528836750993006857950235243518366898019567309227117900085\
    3792661792231852187679672480523745749782346394095682081571438618233337198517201572520966\
    0515657474302545648045459438025799912389569596952419000321098655890901013834192720023782\
    0916552055935527972548877269863150223497751479816178978819928658027862808715728472237151\
    2573316346199163928510008227351944726039484439556357832808215709211293077018954817150948\
    0391557088762034731080231198265735903302270888080824532934607820521766492893920115908346\
    3355148887387199108392105025546146161143901114710096132313131822752471722101160940948133\
    1352992429030056240900562564662844257858469808693405078731646419703003303584831460588170\
    5394958646839603157721346817603701234101151880261583620633676169707134359431486805856590\
    1675480125093907783262784151129587954412811295966690017588144706380640166705444122803231\
    0706538031553050154338598487392743120711943306939190817941542690800364219523386340310409\
    0396022053366303523502978827779694064249485084192940838917420398397243224553210706429594\
    2136819671075422743432194604331553047890088005573382091162577570442984938132130035057800\
    4123170496734514273787111808925464042595430686341741150969260230528794135402680042805394\
    29710005766742281681050397709005719482218273194680880729")
    ,
    (certificateNumeral% "131403251958831026472403295279851289441680467106625369781072644653527\
    8401547782769695755476307221870662235128500561533782831218983319318091456045275414323104\
    2319746817766708990407451429994403066950945319624779201218863282917189266186150505267223\
    5648752686741092796532342349831343619208993309921703136264072789485118792229437682210847\
    4699092075781368397472377582424544290068036172299108691764331188788798261098931704149377\
    2958297658483237655549222234637185420269345466512606918349261516233285048281275311508139\
    5238656671063712455335228223526793843278407668853748970156157579178344331791500088935245\
    2187842619964419358363052711803499816360121179089619655319698257865052577868168463038435\
    4048009499222208219568551878873850759953720826478141996140503663604671151705959946695945\
    5644750719627676475698758826310018218869628021947011784260302413247798656290821426487112\
    3512616066837393063120193423866815637856747827454507026418721966606184512225336158030959\
    7074400932170309866844015021329476470183102902213579058373047552434383981973601190659367\
    9463882755149909010787511390238298955526539173510231348219992296204744844706792418067539\
    8450654158106363708602659298328104658265290363915435868436309705806987934524224705832027\
    9355572622356693681088461073507329772720295721013849679651819914070464249287622564330123\
    2867758606755751339539478243026480716395862262107614986194699978574011802970465679591039\
    8506868359339762929245559762208456025121717473344283589912790744475999694979293548401097\
    7741989409755688771915467370895315565855022099141723233994022511605201090504055592414846\
    2782043875153294401709370799361181447018075940755253804220206106366325846205913326882959\
    9343274859829203439149680554934814392942040117364545479314671003358210129915970408637006\
    8703283836536193650103079933536623181610101577541183461224039053286900096882456049654250\
    9992704313576108686187397318538102868800393695922196484427300605337847231646562279472659\
    0169459003890312985771917091993416257575890949419153470")
  ]

/-- Chunk 1 of the packed integer codes in this vector batch. -/
noncomputable def codePart0Batch0Chunk1 : List Int := [
    (certificateNumeral% "173674018511663969449081144735500567463227712035035382435440971216713\
    2128115840837070456363770323018404441061575580955118445469381296375953778244078119759751\
    9878509374752460344452693400275363515428050906985466236766940392977751048473948083868409\
    2033488196837826588869704990033823165107038291762815135233554891862338210602369111701548\
    0499388039501008499598169620780304478966259375563015107005335933279577224803489310200397\
    3267052516309891529745712487396115421162530481182611321864833597306144589055793698854249\
    9354997117831576957305590012662623456190062738716257448641056416646331952800730404554221\
    3854009999139292012927451772646137326010006176223038131311636137976121637427531932647819\
    1519379742824422375071043019979711725527174276915116722888702211722477968654148446143289\
    6835325005286292546052904484353809068543995842706559381739382442629532216998219130051243\
    2196906421037022946492662358548839942709894767074001998253740153081693525582542741715055\
    9861713395297750455027608196327382653659938004733421349251942841318243172817525858936247\
    6399558084195720377108866781053957997295043523563348109157997070077403250095222081580265\
    7323296212523553899257641451501705268268647949510560304308574046735621777385082126694631\
    4123971719170009534557336849978621453862332963696879387197873990933498091166938104002790\
    4282364874461915533779668720708328983042522551438209284047347059913249122640925279103253\
    7487184800705404912508765227198295957717460720527107289041278728300270921902673190446241\
    0039992182148040207550143991578474810833044751864044986557387590665342591852163952303817\
    2408030945323433929073871375041318590065633165699391172919959226419089565302507087503560\
    5329706896948650340174027320585704217227107969879978877539613089410449764890671533566268\
    0116734073208642093432424828323704440857682692931099175080101551604492075263796973744075\
    6823755426903046352104921231189782698752597484843403385313619218899633386838699442095700\
    9576302583067504951526953534850812977696023371291873655")
    ,
    (certificateNumeral% "265040221022470520756674718800259412842455782906250239891328983864726\
    8213388147122011540796726414555030889167159944589216113046370901424252048318637613281239\
    6942071494932248409380132426378138760612704564831221525826136692465838236835579642343392\
    9488597600183724538565376914240602800070795289848754097280353743403249880883744225256173\
    5653347136048635209801757022867004676713545574860303012591590222641948353541982994630412\
    2123987793117811018158695211305526372086273882487683742493231158691844166926648304624568\
    2631920638092492706589742484679821677728097596962839105890390664366646567849467166009704\
    6548950619876714414178878520195407641857976335260173353823694268013235913713009428265103\
    3528191603209941304238051064825656886109213052088016560845013364806476889699195722501066\
    8383168662240504986215709033049678981470206218444528277444017044634749441506057662892015\
    7239077347373458269798759435599407595123772065594633300294143448269424455206785957398351\
    6228214265296503572603337367742927073745731093602013430284002143118126309479485468296516\
    9439363523150370630775696902891724908261576287667347828320729452265816252547222295322808\
    0954525294493618910457427501782539731607146039806587895613558687329334031945675664652074\
    0089571011832168040359862382142469252128106750601695225208714967876890727447628544213005\
    3923539064117112070768404590412079057140816704782801508932183995532464649043451287672024\
    2268449183697900346709769233099431692714952158207106112516014904799986216492575355687844\
    5542829377612579403651426375739065544709653095818020204496230457895035075109752388437689\
    3025267060981183649253754589460873051558862134025816340105974905248453658096979769407739\
    9757507272405648164744284330229587384248605504623348286266165175682643302580345673029231\
    8106445106451617423692473894413674327653126504575652775097307423937025238370907665411509\
    4453082229946974684616151764519911765334620208220724904518167488684239697538067939254469\
    1894890301875689777855242741619985447716709007447680990")
    ,
    -(certificateNumeral% "80408535781960123346237815340997254896158614210407089099787870574616\
    2215317309398973838051326281054764854758755731315497068366576345744078942304193245723553\
    8527670621505237236130703706339078717155341607511663063644262607558720026220619127867328\
    7659802274081928177815700384672354667238962682662065834908054447291589704123904063402223\
    1091811139732871510634245936068348933418868093361710163594327207785388614180691917627016\
    8341852625731018816299573086562226395954251805905704235886718250982870756138722135878787\
    7909585179881105081762867668617549376530025083159029942060818222808134366510645600146916\
    9308461957040185444882706369835025812370024949552468030842606817030921936663708848546526\
    5264155273344552358545263829875227886835832175080872798618042531175119004978683340419877\
    0030177868916145637845744499578580582561906802993680285896793732953655628150988532136142\
    7851141803767717311176821137448577326114715101771625457756962518786497331051295119862909\
    8390283500848191750460713318651168997068250880806143742534847561980234180526462369320564\
    2649231663119204358622384378642128867831330276131189425396356728576454919879163964573348\
    4597584223898755378453079131032656918317186551064990518548191919613121381017385276847528\
    7654260396992143435154525767706598981844701117347011872040548306439833255236471575681802\
    9167758425147415702458528127068116401453699995418067438965624240379651138949265386225919\
    8680817078081440440602816446067893197718675740871500576376642742413464244417155466434889\
    0648499056234597336346641039166582041259392698892724914248843451104241639092465291125170\
    3566487789474517412412960884694076691647546393883017692864660793979868173185052500524765\
    8618537327258080549508404348767500628221130021584228811472149864098950668538680462290703\
    6127143855202039939662962252203419567758444033058544437594738986992908767497376892165929\
    5644420973324180422896853848253347618852053378472675936508641526187982835806117008356148\
    6190050228481750618050379005828808353844132738016566322")
    ,
    (certificateNumeral% "456992782495487942679697953290394767087811668869008090708108907576797\
    0799230631657316941516296587750465049089564945011023638047910373637351697801451071403082\
    7721510222888899188797503945370535911184624824737939298670045334230644025953478638880172\
    4455299817135455922434444997694019592258573600116247966121384602882454674466335338445362\
    4111831784253872148008397504012742050097539062055771257992026138154745364147635644781413\
    2714124726171672863922531775590730303328866492003848770893877035881284569255457684283420\
    6331659040371037203599132703737168262116279340425661433272862536413100845499934110747590\
    3254796365518758072616796832692313843630347723965281888494345818360647176363631496444378\
    5549253710237191345743564107930378382610882795100276347081264061288661269853580997419614\
    1910936520216100645698359162861489620213209202351380213133876997319010729556082102580781\
    5981423357444705717890467591909736704799159645626971925527107384654021416963563255241052\
    9736713415713269522278109229656969997327822314323993333746761324541502426690194808575444\
    8222640674227060667773174869130216783451752456058871732912661302367262122033993271652973\
    6450744488552680644510616089690045958903941553796758579204383390198241477476789661894558\
    6001426623359432145759168162876181508958347491345528242932119594056437479306768834872400\
    0011484199708958269960304396415219440021254217462766303875693770786725640995118500976973\
    6146792781748478796512659273987422791853723713374215920640038078266629152064119214559407\
    0018891466210790018039400963595533136549619174538806660490536019555257457121820634029233\
    4877533924713786828018914991994586117991101388995954130576436578739050670645959238381078\
    3492279704437058196528925611762569464245395727452388019478670691186870920004125754426840\
    1529589808481802914484233885991998238723498702633083621881737027681567926235167511830855\
    1951561130621912435732866489085317920387912443861553278327396282006875163976878805896429\
    773765443962625880196374744653204526956445671400520001")
    ,
    (certificateNumeral% "532441047447578420955137099668002958356848601826582432176206552217309\
    2154059299759635721141506639260625293743389849489703426410996370901018521372975154864454\
    9858022054636918000870467805310665461346880761721846073937938172831882810723868151648807\
    0029363126965310070497518076552911375367865207800122423672683683012021103208068219376995\
    0732698375486940216206615925830204419051972673815501780175855387124305594432015911657641\
    0705757628907963884335928479439834082035682405267851480447629777544954432663948376750414\
    7755540440463585659004738331243902945777023278378086953642400907529918084354171455801165\
    3517973357940718380052630064509368240472020021069299419211577476899327612209831590474039\
    1829435750069611303651851415098952531779998220343378499560287727978938105949598194898635\
    0683682435542973957545292340908676157872015675281589014081008004421698641720349794472360\
    7851301566156230273292262092417834744425077463050847786768769592056311970981756931979861\
    6650196545809685580052080597827205455621076570374836089247944008615235002799401201064348\
    2487737812097115830593971703039023397261586095090500852341567855554167288866430231021595\
    8115401330390113371685324154550829825705771936319612278847569881270517517860109386280652\
    3772231885586278526514137842675047131239809119373789081634888173527145213558340743307695\
    1566218714627504015296732387210877252205199562590287960933349184930511220677790051587683\
    5759040166627941880071683525682144651034982528760955964824001532239299946324124336054662\
    4135635003438565263909115619217322657812787846267012139667235937448221757376106274160766\
    7148156270302802287541108343185389686172772292263919965966810261249882141447365809060111\
    0101595646931242468853980113830497162832402225861118597883158648437438443464160116902914\
    3128525132857792087735088195506172094326648756414997490652710302315772457250549728888792\
    4980234074105057639652381420635350717426770897069189047971635203822563293036360650613232\
    087619676072432546578006438381948072035596065976561714")
    ,
    -(certificateNumeral% "77607949840635774096057188038311028015415534245002052589295801926518\
    9625901235557993180710290007046386069421543382211875724697495698631760083458626516582726\
    6145381297021413647130022128536117600030144982396693034943783676191226664603469118183671\
    1338565768566360222921970958953618605247835184050084275821846217715591000046945151033975\
    2136437511947807378555739364966934018248149757445872921881786382871580445844394592752284\
    8332604516942436195138804088434134341456790979817249639891880473293751359561576081538069\
    5271093246276501059330695669821754378340753048668543270569442783640838544450217010378306\
    3604874712788707621530338761969290202617911552446032591475781519799930643735871896821483\
    5431777982988386949895855259754318037517276278325437335434834999904384516070026643947547\
    6939445485523923244919710262850630121722062456397168383372995745343538756760520278952692\
    2226889328215456342084911452914961937336464053768051657342663132740703115599296133029790\
    4963188559994480160338389408407304721305532486377184628172297918162336804703483080252846\
    8047448460163200440993529649864167024355256997678349616242619089476290083554114267337465\
    5099473347025429118182313363863001282252573900500755486589660650741463050983940840764254\
    2260365990167643766356305470947103317850262925176940628343918823517494553972870791305898\
    9884313135483712659244176424118524484022304281513574628408382362095739349359090366403373\
    7674512196094066079854375207537930081438073466267038861230225244914328267471134852136003\
    9659072235435889996770781751976912493928049925267527874931134400707870712827646482498099\
    8140434241482003878018757351035661369871324878812791068437854000306038312884552705097890\
    3364202949997749790456497799538399694611954065117880723261176955824108877501154629947544\
    3494248465891912289210842372511268645106118857206179592479493567913726806616144289411270\
    9765403448620010488676889107612164687292218599407026969628141349275385957161739497436182\
    9324042605613771382502186427615644671612534778575369245")
    ,
    -(certificateNumeral% "23692499838838909512363633760118490384294718833668525142681573581169\
    2179668775739939637489911450742923227247059639378620435265562761436769324145847157242807\
    9597542313791053523010260859137879476556605169475126862392535735647731873382236370854495\
    9461081357238830239309624060184998684218663925042282161301663804874107081662687953990968\
    9083224141549868934630233194895765388174708992904100878569807917619979433891454712054321\
    7150611660177938685583160847786353569000710673593653456514056016665248358785191885851386\
    1191248389868136158407608416459912076433859769796894387057268863778901071847817583842903\
    3248938098246714204051774474387498517255967958116805675530516287008581265044512561654230\
    1307458267509390504227639671001511154303887695706339313024288915295993400769781501294072\
    6189432760881548973768581622560313337279433696639970910543137488612564277037118035087017\
    1753427279068939985996467781531117737151252606492077457360144400922748734669162460456959\
    7347189128359403650403507318818014308132936043585838651307856255324463407302446619960418\
    9995905664670074309544907988134278871205041471419779527941817210352798953596250865419438\
    4525794796669125974544317696055251048948191968209240765044688601445764094085376734084363\
    6324259944128615957046507858687867662590233886927691829550440202705047933879914694330566\
    1140340517049783399119187476759260187119888812091886047783023457374816979061296819863921\
    3884779811132895566763757049827095816485750838544985535561807859300744511295169332385194\
    2168202085252626007797780867533446496508126767282418740749873824187961026834074745711520\
    2660999619950708305870524936317068082768814114660487578749921062322776181147180276953381\
    2991356052772929417347763172835261887244751562077997209200419084439364306314793006536694\
    0121727166360791143755015333388795244667045495358153980400263241604145958050129144257656\
    2341339979253210496863499917658668677305414570982996348824198599183681338962268093752258\
    7876416440134343097534734852012658288544203049813133559")
    ,
    (certificateNumeral% "273361374726308779578958729507945949326682128244805624450531121452128\
    0731904465040344328573211828156798859258754130855287922055819843554572127877539702279814\
    9019192093661340527640308680550629867587690346376443103904495058785805652778417806697132\
    0297419182046561134466938847701986183828112458463572311652241872340050401024455661931744\
    4410526773938457795795511146666061072752839081104474947163679714383730229703867903478094\
    9961029461876530914858599183107877310797686085587911827406630328546762866477731352525990\
    6509459775954649852599596894721315537893401095944514653512652488804870957946123597963681\
    4958481666684622550400535696250436426639439280911329174016011581198091583521806412839125\
    6646157492498999407100671805078886163972558078096962231100446339141528635469000559329004\
    4589139141628740361797906726920316816777799560877109303007854986008949906341243742604691\
    1056587582655809204512168013113512463279188735965468684588113551203228608957299648353829\
    3836294915634965163649232896559208628300485828099714923328661801448381669311647575913726\
    2433219984969263389483624042920642271057654024340743344761995284869638937901754461059874\
    7382521727129329928008523276074990329620223309121299414968366891916661334274576719054853\
    4987138226655146258455969906676097822136829842688188450136071760519899133474853780239677\
    8914918614762268397710878695067024124056821477568060888629243778866817417233944993658281\
    1716534036885336865582678163103838009796168224464920081315068260772208511422113132345684\
    6509114557610104659853042001060199509414238686227731656394037604963292424852694969601664\
    0171147721410485592272528928206290594848091155383654797895783618277449334233571564667400\
    0308288176440739557707029289859471998990899022023086973671437935221415407735440031224005\
    1661561893580289863532156029445358821404560918111154594916175068567810777716916198887100\
    6720355562074036169140618754161050831115690302010711715487397708800948018058497098897750\
    1134184548506284351676533027297237296998362668871954874")
  ]

/-- The packed integer codes for vector batch 0 in square group 0. -/
noncomputable def codePart0Batch0 : List Int :=
  codePart0Batch0Chunk0 ++ codePart0Batch0Chunk1

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 16 in group 0 of the square decomposition. -/
noncomputable def vector0Entry16 : Array (Nat × Int) :=
  sparseVector% "0 1353569166359057;1 186734440\
    61184;2 -258747128871504;3 -617862948788904;4 493015269376000;5 -716210136369000;6 41513063698\
    5792;7 -339724933791744;8 -430515442155520;9 232693006598144;10 -331528794013696;11 6740414300\
    1600;12 -272341692225876;13 -263262436327424;14 181663120751112;15 -1360833275756544;16 264160\
    621363200;17 -6729945317376;18 -180874377028268;19 -452768741457920;20 664324208542104;21 -939\
    237675368448;22 -463013321475936;23 -7420361310208;24 -583455737905152;25 755589974065152;26 -\
    556128471613440;27 -252335771090944;28 -570117180096512;29 -752241241751552;30 -47302783375769\
    6;31 -679859500089344;32 -90310145350152;33 299219902529536"

/-- The nonzero integer entries of vector 17 in group 0 of the square decomposition. -/
noncomputable def vector0Entry17 : Array (Nat × Int) :=
  sparseVector% "0 -1222233461957278;1 16142419\
    8336512;2 475830406969008;3 -172368570496668;4 -92505810927616;5 1045713682794144;6 -110446977\
    244968;7 428129856258048;8 408946384830464;9 -477122279768064;10 572079980150784;11 4345199622\
    88128;12 94852549053444;13 666171707752448;14 107322093530652;15 426666614587392;16 7660694258\
    31936;17 392231177420800;18 -431701124503308;19 -334385215700992;20 123946163829224;21 -103661\
    4247645184;22 335045481641420;23 60943975317504;24 53151562465280;25 798454552985600;26 705561\
    658130432;27 -46523085750272;28 -1332062363582464;29 366781885579264;30 767842173583360;31 863\
    594174480384;32 -225492352890168;33 -434828931497984"

/-- The nonzero integer entries of vector 18 in group 0 of the square decomposition. -/
noncomputable def vector0Entry18 : Array (Nat × Int) :=
  sparseVector% "0 -1062216688009684;1 -4553067\
    9869440;2 172957368970932;3 493746432239424;4 231755898421248;5 482949895419264;6 -37974958102\
    0992;7 564876246253568;8 210201336610816;9 164127074942976;10 149224075296768;11 2003551240847\
    36;12 365169700813008;13 -155532308512768;14 -317241846670476;15 920248819646464;16 -828619987\
    35360;17 100771475488768;18 -266595998731172;19 -33447057817600;20 -205474752743084;21 7348737\
    36183808;22 508191094797056;23 -625040416571392;24 300181169897472;25 -385205416230912;26 3396\
    70172958720;27 -234952159395840;28 712879208660992;29 282562945613824;30 28330409590784;31 -15\
    570867060736;32 235354632427824;33 298714170130432"

/-- The nonzero integer entries of vector 19 in group 0 of the square decomposition. -/
noncomputable def vector0Entry19 : Array (Nat × Int) :=
  sparseVector% "0 1874483691474125;1 212021060\
    56704;2 -310266995369604;3 -1009421526675744;4 -400020100612096;5 -871361191713012;6 778876364\
    183736;7 -950257756143616;8 -1051482082246656;9 782904623890432;10 -125389422723072;11 3745428\
    91483136;12 -641624630607324;13 -701563312013312;14 344871528265992;15 -949864766636032;16 -33\
    6040120287232;17 530410475880448;18 65844755628960;19 349572756930560;20 929761595828120;21 -1\
    206314311090176;22 -991882596668524;23 526229056782336;24 -1091197107961856;25 -4060891578368;\
    26 371443267272704;27 -473242582122496;28 231195405189120;29 -860551995457536;30 -751646925651\
    968;31 -414588361244672;32 -166488178255308;33 -445111620075520"

/-- Part 16 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch16 : Array (Array (Nat × Int)) := #[vector0Entry16,
  vector0Entry17,
    vector0Entry18, vector0Entry19]

/-- The packed integer codes for vector batch 16 in square group 0. -/
noncomputable def codePart0Batch16 : List Int := [
    (certificateNumeral% "626117639275028971006356289212697018723515738165156040544654824938513\
    2989857205665538162921852117909383633489414318562228330264679125420244484174301594860417\
    4278743743765929607003106969962316816641531079065196966056983030568898533570802984325411\
    0517891152142501664756744096201852809474067567893449777073134347458184993177096639869884\
    4322857675968052965049622560897460521257285170954481565748099277464832291823733376118331\
    2066824695898401707945357432541631481306851974475254195816246561875513393407326774027462\
    9973132386531669062461011800700237167888107355416871029457598856433966616358945151632200\
    0837272524116691373577150816562718398710919859485006547960393882519835823655958559989500\
    1760045133518649103485431089510767090203327360196124676006116303795799406405950733363113\
    7034269292736817966911423808578717928203524016639785411731157329592835010907828070615618\
    8452542598197045507071927110417832903115533434977268232408890432282259988143367876053270\
    2861011395867203443053187733207801185749898452431077029236685144828847175354158548671295\
    3838480032402044885597430892283625974521516188314803819210472181165350977037747321581837\
    8513497832315978024366515165290348282937308441117659465888196313643427102533310738900669\
    4450061261792072300058842036475439476202804918891989535982020891405804800683909213631082\
    3284585218471363842496384675008528057184869454505550284036923303694081233329457896812994\
    9676597886897208533701077779993955655891443580979827038856488660966485014417663627364208\
    0836711365461480461448465814863885123144074095013586892097249975047751865907537176245215\
    3863945819160193503576012695078971437922787129977059907104813301106004955268565236009179\
    2664284311064888166930497728808280839312321822025450516971023175933999750687727925457523\
    3132615284684680163486454675351991653619046166085404349686236068805794121946878283974306\
    9726982391522814183894077191330094284361989605687866750957269439934894288533322983218463\
    665453304231683904545921661474432448859313777690425417")
    ,
    -(certificateNumeral% "90987952932417932044256637017158832306063268117709221244538220852524\
    1942426361333235400499867156061567598733892453751075764458521946061247462951710010239209\
    2210998588042655244551239312167018374254016616193373438479932501189362732222045344812036\
    6216434789023628032004281698045097838308618205341646778365850293323781056638708180983114\
    6960822540954161308651764936049455689130299808885549936567504049463062377166340967992425\
    6699499622939549817086712423443343918922453255115500270103789560858420426393841298315048\
    5721580752884498057031296185367122202595106767600947749725646348203148532640162526104068\
    8304828851914223541907013093646589217856837930288119641308696820712946648687624252149459\
    4802573014611442810566039190589103418389928106777279310437066961352210760041176758153665\
    1078342214203952731039957741123620972372747645830611839910456344887888368428465643012602\
    5070521410725997170709535909580721887293787185348559955044763017819712524334273443023205\
    2098877309521147801696566750054931168863212902807102113519930586241251246860036368737531\
    5518007960995607545405433374632491525653528380856860041312375101466864056133963130210001\
    6295334630880899862366212396593633108179315943343014136800541288931167572411430660190113\
    5092112295001396557299591453614793499353648026710309246597347262842192304647619503345749\
    9285205911485922426743174458492209232102775577754754990655501558231486063831454195922329\
    5068999694677681415998565490636637151412483503387627944625570007165189324401396357259671\
    5188900903165963698870423316640687114024354240906206353101061330589905583565562866190977\
    2946107377029644977131675211367518185407170238424340707491141923548176805680472300000419\
    5214671401813672033458595423065139196191808681546301378239806650446208888606341590557807\
    1025664447492148109083381795674771273533369726744616861091149783330551748260482119207737\
    8846656160582762441063190653648011808492583959693942198127221240430221377263577425096132\
    4195777138864226385474493168648417906847711955706841042")
    ,
    (certificateNumeral% "625059394241342961662538663139518484969665889059714076448754592075604\
    5153463036623403624578662495897883191322136572206166028602005742411988109910760910300626\
    8546425602176281740443782120210380949906571015964217165894031562712373154171828498758143\
    4160683854527887827311769502739287252125029508852861905224583017424213447869286411876879\
    0316584355701689621406787685593808281882052726973720793968431344435838427659532202759052\
    0962665720762573878971385671402501137285543376377925776476142296000001905165953263618380\
    0480809692999833326870515719614117099723797541821739471356958303805991947231811922075294\
    2884128870311089796731881618530977105030677121656586185169949084513297339674038671379528\
    2632438782432267307362919036849684454124133684687098540251307835711110604097048144071902\
    9050711116773301538760598080050318523452448691755308627000498247424579068572750526517569\
    7225041999268791689426124627454859423065285900533946727339588220161727719669793293486004\
    0144802455158872281410599352754195864790159275708720738721975954764472990234090508207827\
    8621057997685560519270544185953864940172098568662377544499599725894730542075914833846548\
    3073712997354898395128028167979601206297254447292660035140456464653436989868827675856317\
    7476073197312689252140488353063541491326372248815632901723460887501853183670929207338878\
    8843459642227532505752460316744634549381663592969058487376560042854724625783837064408766\
    2252256230246774711134869439355496299482793681187488792518206696646401102195490926336906\
    6116110855270814735885167984366544646011951145149795375453951018473131230529800565497947\
    3355149186662352033152101332972251240510928907804171942979110296620995230925855181153892\
    9972061786426460969842770366671761037342756927636577541839343551218140058502668097703205\
    1257256814240931786247575807143032197708634975577191746106384451891944496449891428344851\
    1537999373365873890649572990754547981151579874795207007293241016468021071373135109867441\
    326264328908224609234656398471705158425483013017825316")
    ,
    -(certificateNumeral% "93139605494009029386309608586117267230424856219251677542717060115592\
    1387996698517746288759899185064771022543275378783757395410262329745831496790934557590052\
    4111379654697365922153894358453600936865414313692676252785692550684239157437229180061548\
    3014559200396412799570871179176265721173436439662642358264800474050858052720766339625498\
    6717766321276709542664537527107477355254842488976388690461980210341611543468790461984318\
    3399790007624721702647412860472999478577839669100943174007237203632514882731282051992136\
    6920734910792891054985890198287571915727246532115830427825620059034813627359501530011215\
    4404549344135355878018938019343276089221235885371510943878852857646958844559618800204299\
    1058744614057692127064305406624795422915116503053628820303385973755683317463463486905317\
    6962169440190293545274813290281245233870574665240427303563084599655142213244402008601715\
    5009309085858795175175249635633631762164196064317534490657205979189136927983301061872003\
    7492379551786644761335909979046597793723694413603347227162133743624632992787649134465891\
    3772770779193031961680539781555057495568695774130189763440764192964021508038781017486477\
    9401702043505474648458264932013048600155544747140229772003137805696632556979451639693921\
    7994705961064311409819888768445149870739528090783890636364638830180761785443744399081421\
    5117103888437728743737886050463917907704267661787769441910818516866769583555089331518269\
    1737274434161642438796901661893012000805444112653324704776142116743038768510992215315648\
    5658842197967075166439271989900647464178390300044271284358174336268737105279251647145535\
    6152820089842718134588815401647771583734928230621396623796671231603927084143557281721417\
    3169530542198897564811904803546180672677869996167119023156968655469184208729180957392829\
    6406904207137673250514483510921036276416608561502565572121757869875222550086263353459089\
    4346943053797636382606619425174573228062401240590655651288168522537567242415874167045136\
    9848363310531555906430844457147102583130090176676583447")]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 1 of the square decomposition. -/
noncomputable def vector1Entry0 : Array (Nat × Int) := sparseVector% "1 268435456"

/-- The nonzero integer entries of vector 1 in group 1 of the square decomposition. -/
noncomputable def vector1Entry1 : Array (Nat × Int) := sparseVector% "0 -189812532;2 189812532"

/-- The nonzero integer entries of vector 2 in group 1 of the square decomposition. -/
noncomputable def vector1Entry2 : Array (Nat × Int) := sparseVector% "4 268435456"

/-- The nonzero integer entries of vector 3 in group 1 of the square decomposition. -/
noncomputable def vector1Entry3 : Array (Nat × Int) := sparseVector% "0 -189812532;5 189812532"

/-- The nonzero integer entries of vector 4 in group 1 of the square decomposition. -/
noncomputable def vector1Entry4 : Array (Nat × Int) := sparseVector% "0 -189812532;6 189812532"

/-- The nonzero integer entries of vector 5 in group 1 of the square decomposition. -/
noncomputable def vector1Entry5 : Array (Nat × Int) := sparseVector% "7 268435456"

/-- The nonzero integer entries of vector 6 in group 1 of the square decomposition. -/
noncomputable def vector1Entry6 : Array (Nat × Int) := sparseVector% "8 268435456"

/-- The nonzero integer entries of vector 7 in group 1 of the square decomposition. -/
noncomputable def vector1Entry7 : Array (Nat × Int) := sparseVector% "9 268435456"

/-- The nonzero integer entries of vector 8 in group 1 of the square decomposition. -/
noncomputable def vector1Entry8 : Array (Nat × Int) := sparseVector% "10 268435456"

/-- The nonzero integer entries of vector 9 in group 1 of the square decomposition. -/
noncomputable def vector1Entry9 : Array (Nat × Int) := sparseVector% "11 268435456"

/-- The nonzero integer entries of vector 10 in group 1 of the square decomposition. -/
noncomputable def vector1Entry10 : Array (Nat × Int) := sparseVector% "0 -189812532;12 189812532"

/-- The nonzero integer entries of vector 11 in group 1 of the square decomposition. -/
noncomputable def vector1Entry11 : Array (Nat × Int) := sparseVector% "13 268435456"

/-- The nonzero integer entries of vector 12 in group 1 of the square decomposition. -/
noncomputable def vector1Entry12 : Array (Nat × Int) := sparseVector% "0 -189812532;14 189812532"

/-- The nonzero integer entries of vector 13 in group 1 of the square decomposition. -/
noncomputable def vector1Entry13 : Array (Nat × Int) := sparseVector% "15 268435456"

/-- The nonzero integer entries of vector 14 in group 1 of the square decomposition. -/
noncomputable def vector1Entry14 : Array (Nat × Int) := sparseVector% "16 268435456"

/-- The nonzero integer entries of vector 15 in group 1 of the square decomposition. -/
noncomputable def vector1Entry15 : Array (Nat × Int) := sparseVector% "17 268435456"

/-- Part 0 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch0 : Array (Array (Nat × Int)) := #[vector1Entry0, vector1Entry1,
    vector1Entry2, vector1Entry3, vector1Entry4, vector1Entry5, vector1Entry6, vector1Entry7,
      vector1Entry8, vector1Entry9,
    vector1Entry10, vector1Entry11, vector1Entry12, vector1Entry13, vector1Entry14, vector1Entry15]

/-- The packed integer codes for vector batch 0 in square group 1. -/
noncomputable def codePart1Batch0 : List Int := [(268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^1,
    (certificateNumeral% "696969379560044459159874698187622416786073719213409239988537584525110\
    1420929791424955415764902406600955046404373529432790818336")
    , (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^4,
    (certificateNumeral% "490396003438235379616096372233944352999499399713879090223024849172859\
    3036604030471522467194790739523118732846807217719826840074429095883850300653098944965604\
    6348943071602618174612537735111366311678877481973633801499701707597395391407568961569351\
    832897524208802890527943677685614551914258086688463766356144")
    ,
    (certificateNumeral% "939704550905523727491438201807519952497791410840423838210948892777570\
    5245985788449302172314854334891620606693221063616899315205165466986682848388761976193669\
    5424311560240342380543061042374137704189100931260961564294536855520091087640432715157763\
    3500913094432311388698946124466327016972468484873001671012067687909346586589235814214339\
    1393501897752302608505092215136")
    , (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^7, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^8, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^9, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^10, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^11,
    (certificateNumeral% "465219358115170200950326266979399379477892229822036192911925999548497\
    7261093738233986384468894555844839538418758680982993531640841005535456057803948821856772\
    0629941208593683811605399978217174155017928615573918819150839111882715377421181368351094\
    9222295198434354453831093598201453152278440515575140584749721621550758869243955838210802\
    8263928513861910011044983562948081011276269189978522665445831373463832552287174508079084\
    9249530229431075441658408454842532930152664000641040077928185549915801871402982306646831\
    5165110027787907452732917794259218768028925133760693115451390500877052983208518059648499\
    1222057062027091786980493548967137120548916110655332007751137692672162696817820502060822\
    65589732104488130483542777922289600")
    , (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^13,
    (certificateNumeral% "170823097910549082840309336107412136924882313168127929633750743969107\
    2030686528550969882649580879623016686697022206986847318796900260908271133203553439751159\
    0906460239626159239841887154940715118318990628973278469135114872581050043749724899408039\
    6600077189361787096115789160411449169372330312746916154277805765944203170256820055120842\
    1733053345441854088947566946229330268754294021064408682885946621546224217845293032291102\
    3070309990287422741300250702914489826087874086007189812171433428423461774798636069092837\
    4679558523922366666469760131019460939842037233087315593440668410324840615051584168545890\
    8816197113707273267689632134860470590159357912925130155440264122318746450546900468244935\
    1819876680009755514226763392243567255657073261524048678356561637415445483840402119720890\
    384143940812745205318083996980396963171866731809862916131750048736")
    , (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^15, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^16, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
    : Int)^17]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 16 in group 1 of the square decomposition. -/
noncomputable def vector1Entry16 : Array (Nat × Int) := sparseVector% "19 268435456"

/-- The nonzero integer entries of vector 17 in group 1 of the square decomposition. -/
noncomputable def vector1Entry17 : Array (Nat × Int) := sparseVector% "21 268435456"

/-- The nonzero integer entries of vector 18 in group 1 of the square decomposition. -/
noncomputable def vector1Entry18 : Array (Nat × Int) := sparseVector% "23 268435456"

/-- The nonzero integer entries of vector 19 in group 1 of the square decomposition. -/
noncomputable def vector1Entry19 : Array (Nat × Int) := sparseVector% "24 268435456"

/-- The nonzero integer entries of vector 20 in group 1 of the square decomposition. -/
noncomputable def vector1Entry20 : Array (Nat × Int) := sparseVector% "25 268435456"

/-- The nonzero integer entries of vector 21 in group 1 of the square decomposition. -/
noncomputable def vector1Entry21 : Array (Nat × Int) := sparseVector% "26 268435456"

/-- The nonzero integer entries of vector 22 in group 1 of the square decomposition. -/
noncomputable def vector1Entry22 : Array (Nat × Int) := sparseVector% "27 268435456"

/-- The nonzero integer entries of vector 23 in group 1 of the square decomposition. -/
noncomputable def vector1Entry23 : Array (Nat × Int) := sparseVector% "28 268435456"

/-- The nonzero integer entries of vector 24 in group 1 of the square decomposition. -/
noncomputable def vector1Entry24 : Array (Nat × Int) := sparseVector% "29 268435456"

/-- The nonzero integer entries of vector 25 in group 1 of the square decomposition. -/
noncomputable def vector1Entry25 : Array (Nat × Int) := sparseVector% "30 268435456"

/-- The nonzero integer entries of vector 26 in group 1 of the square decomposition. -/
noncomputable def vector1Entry26 : Array (Nat × Int) := sparseVector% "31 268435456"

/-- The nonzero integer entries of vector 27 in group 1 of the square decomposition. -/
noncomputable def vector1Entry27 : Array (Nat × Int) := sparseVector% "0 -189812532;32 189812532"

/-- The nonzero integer entries of vector 28 in group 1 of the square decomposition. -/
noncomputable def vector1Entry28 : Array (Nat × Int) := sparseVector% "33 268435456"

/-- Part 16 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch16 : Array (Array (Nat × Int)) := #[vector1Entry16,
  vector1Entry17,
    vector1Entry18, vector1Entry19, vector1Entry20, vector1Entry21, vector1Entry22,
      vector1Entry23, vector1Entry24,
    vector1Entry25, vector1Entry26, vector1Entry27, vector1Entry28]

/-- The packed integer codes for vector batch 16 in square group 1. -/
noncomputable def codePart1Batch16 : List Int := [(268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^19, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^21, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^23, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^24, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^25, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^26, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^27, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^28, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^29, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^30, (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     : Int)^31,
    (certificateNumeral% "207274528790740467323365346527105589839689838294465869518897721614171\
    3371877013241696744347930176867990238933812948331573707154145676299383231117374978344193\
    4299666159248640672807132473819685393272178206349681815251192515783163090455718727592733\
    5287763805270799794174236998285130869852340053606982233894331778933616334913039781010446\
    8305461486266448554651564229807621838556345998975012754442473475047333434999219982859105\
    8874962448048759212722204745076964184383868429309335516495810092714399186752019613559158\
    1908408287161574038375837942274630995980804119945125243465554656231562687655923161697114\
    1308494224648284121046140456996872750493354723912544700823275533893734777138650408368812\
    6966062012994202081008987773993892514999985722915288909804030638658752683482677779020340\
    2740013704997429309713724161861446701669860501367924259786144139856281064561982467468216\
    1182398553860992893762429620548153510823525551722409137796872547896415277501474901884146\
    1960482408894953610812347830033936133235069242096761515925728962178275180041355076151524\
    5111681842237139799748874896528562875438429814404020488385257796410811036583280594905481\
    0878622331563979948527063962770716199281216602415784681282313481755753878560569032595834\
    3668641292290225854750602723195104197932413056607981780909682449066877662983154997357849\
    0631345221321648362849505252071066225635408388701605618898344621226417957465908975464048\
    1181751936806498446669633818530737124350588651578562701733677453204770095687647859024265\
    1592831740010594353960368580401649615604444104274371532264634726987317583974379597320104\
    4709050749019975700361612277141761289852963831696776871515731792137992688159744146104326\
    8230051431229014829089472755010809692345160763448776601296477329780006304884550178737139\
    6336576693492543663368049550625489893692574122702948667095567250483649842148220478522934\
    92448179547908421369322465116443377222658451973125281697926294812853932505600")
    , (268435456) * (
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
    : Int)^33]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 2 of the square decomposition. -/
noncomputable def vector2Entry0 : Array (Nat × Int) := sparseVector% "0 -189812532;3 189812532"

/-- The nonzero integer entries of vector 1 in group 2 of the square decomposition. -/
noncomputable def vector2Entry1 : Array (Nat × Int) := sparseVector% "0 -65105161;18 260420644"

/-- Part 0 of the ordered sparse vectors in square group 2. -/
noncomputable def vectorPart2Batch0 : Array (Array (Nat × Int)) := #[vector2Entry0, vector2Entry1]

/-- The packed integer codes for vector batch 0 in square group 2. -/
noncomputable def codePart2Batch0 : List Int := [
    (certificateNumeral% "133554371002711982186324079551399687052833188578624496496209151479226\
    8376879121226454838798054836675717038572135305425544163575379959227489444500290837645037\
    087808736163699617856489752592")
    ,
    (certificateNumeral% "315991027751685319416425037045499021591877691383421390296431322472009\
    1245066115715602675230865324308515234507668378676145653902314803996743255982700398884367\
    8218019678132937411193506302492357294387097667861939719238227581054572201803130812612673\
    7270948414361277401109674591567334252656418365314974657442461068127305869627376924819797\
    2453988723121326188142837779698484332409231002129478664112523272260279481391026460492381\
    6642129308302073186693925091783262199821423779505350155691258863218838112439398596036425\
    7567388482153917172602674270876978084641210481003219768769121775890888343562709292342106\
    1784019352385695304721225730629119098480949402808769229346360657829928556582095181210294\
    1848015256683582449768692119191618661821259080364342539081362481135609107793775194415801\
    4603682074884186243758713441826044753222396482994058618979511331157971091204055051000309\
    0771265795357421648514356637681327715462611829481326764130018905495001872754155107332946\
    9960906169556516321767209221559204236072518639516245339877551508804479487999326984260580\
    027265135590033902825860374415951934395")]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 3 of the square decomposition. -/
noncomputable def vector3Entry0 : Array (Nat × Int) := sparseVector% "0 -65105161;20 260420644"

/-- The nonzero integer entries of vector 1 in group 3 of the square decomposition. -/
noncomputable def vector3Entry1 : Array (Nat × Int) := sparseVector% "0 -65105161;22 260420644"

/-- Part 0 of the ordered sparse vectors in square group 3. -/
noncomputable def vectorPart3Batch0 : Array (Array (Nat × Int)) := #[vector3Entry0, vector3Entry1]

/-- The packed integer codes for vector batch 0 in square group 3. -/
noncomputable def codePart3Batch0 : List Int := [
    (certificateNumeral% "116028203321492443667338024716020706763671970352660146934838160844448\
    9112370252108739783285336936963957699000327680119304741240815926420730895970173095165824\
    6794492976870029180986945622459378653117373795324635692959761362664862363481176535802272\
    7437410235641085349294856642339461106264149072540698101777546256455202295729657688773038\
    7104220748579073072948938196795478540550721844887618428564872458794863908290442395325418\
    7258982176877312808391181263206666227052257413924175444225806265346536910001169863651643\
    1496715465203646860489501045691742153653423772708681422424683006551099033102642370646508\
    9937453195663355256009219287585422549386175487294056502139819444916001702980964991664958\
    9534554554776363849083647497847656595071033530969882981818218508557438768683169254223765\
    5971825787742205543743116206935870786081289308789883761618371593780359525140812716287713\
    8171799598220312649218969201304313260917493243810760053254065390740803585917758428568976\
    8455372354262282085624365620399155146206341754772598040451418308516189193669886172246936\
    3021348471919138158947274211198502301632347014442016823006766360719903333003542748204601\
    2847450492907666254357495521194841292638923259303422372791076016187483")
    ,
    (certificateNumeral% "426041969033147285514816684195275350046708379503802616944050062430090\
    6782536094842565096122440862244913924182530017086370980176027319440008912976652397906827\
    7919455332648207951178780109210313546118934743809863476211198198652508305272884653541393\
    1164383501350716184611363908877564334049412183744796716494518162170713629906507637808871\
    2448495928094483950691596007722797449121196814995333242433738300794394833365438642359065\
    9554049243819679181606056322965169349629423145067890708228167079327118213493829175063687\
    5468068156713115399659671407840689034187918976239336070530439487189471063049850100571770\
    3969358623774995226901834551299025437351333988500688274722030431505303168426753793550344\
    8351054532547444838381307301938104110773328644677089910250148313408862684222055749980914\
    6014258891491911009663920572165784694675060338696119757142834113759293244355411683227577\
    7360834589718907727836799436654217279410389917115886257304293269390366420040288574928115\
    3004644573174919971117700695553000168513501610356392526605632389193862834328238226482150\
    1591377681559150554949891897183024710930398753147226308345184511020400184275034592797216\
    0602468739573075382691848787500738836856823750534822347157258476752350423593314968414137\
    5557069805176473728919150245983155305827732972752297375800900156233044952652020881234369\
    370548159995")]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 4 of the square decomposition. -/
noncomputable def vector4Entry0 : Array (Nat × Int) :=
  sparseVector% "0 -254917693;18 260420644;3 189\
    812532"

/-- Part 0 of the ordered sparse vectors in square group 4. -/
noncomputable def vectorPart4Batch0 : Array (Array (Nat × Int)) := #[vector4Entry0]

/-- The packed integer codes for vector batch 0 in square group 4. -/
noncomputable def codePart4Batch0 : List Int := [
    (certificateNumeral% "315991027751685319416425037045499021591877691383421390296431322472009\
    1245066115715602675230865324308515234507668378676145653902314803996743255982700398884367\
    8218019678132937411193506302492357294387097667861939719238227581054572201803130812612673\
    7270948414361277401109674591567334252656418365314974657442461068127305869627376924819797\
    2453988723121326188142837779698484332409231002129478664112523272260279481391026460492381\
    6642129308302073186693925091783262199821423779505350155691258863218838112439398596036425\
    7567388482153917172602674270876978084641210481003219768769121775890888343562709292342106\
    1784019352385695304721225730629119098480949402808769229346360657829928556582095181210294\
    1848015256683582449768692119191618661821259080364342539081362481135609107793775194415801\
    4603682074884186243758713441826044753222396482994058618979511331157971091204055051000309\
    0771265795357421648514356637814882086465323811667650843681418592547835061332779603829156\
    1475698437933395442993664060357259072748235678088380645303095672379859447226816428760870\
    864910172677842638989559992272441686987")]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The nonzero integer entries of vector 0 in group 5 of the square decomposition. -/
noncomputable def vector5Entry0 : Array (Nat × Int) := sparseVector% "22 260420644;20 -260420644"

/-- Part 0 of the ordered sparse vectors in square group 5. -/
noncomputable def vectorPart5Batch0 : Array (Array (Nat × Int)) := #[vector5Entry0]

/-- The packed integer codes for vector batch 0 in square group 5. -/
noncomputable def codePart5Batch0 : List Int := [
    (certificateNumeral% "426041969033147285514816684195275350046708379503802616944050062430090\
    6782536094842565096122440862244913924182530017086254951972705826996341574951936377200064\
    1199751806046738602797171664721201175866826004026578139274234240953507977592765348800152\
    3005119294041756482880412250630769841072542154563809770872058783517596256111183002115911\
    4834869279470849138926237984995360038885555729646038385791398839688130684292897944257288\
    4091484691796721885029168592578065128880844071994941770031371600786567491648941556635122\
    6743480208074032495235718153653430052011041663430944889267232820962418805635925925127544\
    5906705158405895215203198034867528721886130341640198773676338689351649744654045112127920\
    1520989021557113811957600836848166657577665289421080690962562890859476508734761693478774\
    7819809731474881200014003922576250140120283974847036109644986457164222210824441800245759\
    5175749015331220896144257198998245453622647711572143141097357398604285130731498691166496\
    9288706769579668562990537818414828368915281297707173557404328075932945341084427466428896\
    0937470273523291377365606207414569338576136471061601942724785355874193842520261994756764\
    6419383577681138683830126318137717488384904612375875072946059974450718076578872951591130\
    7893462606143143693491668199970307855334825306497939880279705314940406029392717458861578\
    294531972512")]

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The root size and ordered flag specifications of this certificate block. -/
noncomputable def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 7, 3, 0⟩,
  ⟨2, 7, 7, 0⟩,
  ⟨2, 7, 15, 0⟩,
  ⟨2, 7, 7, 1⟩,
  ⟨2, 7, 15, 1⟩,
  ⟨2, 13, 3, 0⟩,
  ⟨2, 13, 7, 0⟩,
  ⟨2, 13, 11, 0⟩,
  ⟨2, 13, 15, 0⟩,
  ⟨2, 13, 11, 2⟩,
  ⟨2, 13, 15, 2⟩,
  ⟨2, 13, 7, 3⟩,
  ⟨2, 13, 15, 3⟩,
  ⟨2, 15, 7, 0⟩,
  ⟨2, 15, 15, 0⟩,
  ⟨2, 15, 7, 1⟩,
  ⟨2, 15, 15, 1⟩,
  ⟨2, 15, 15, 2⟩,
  ⟨2, 15, 7, 3⟩,
  ⟨2, 15, 15, 3⟩,
  ⟨2, 25, 3, 0⟩,
  ⟨2, 25, 7, 0⟩,
  ⟨2, 25, 15, 0⟩,
  ⟨2, 25, 7, 3⟩
], #[
  ⟨mkRat (1) 324518553658426726783156020576256, vectorPart0Batch0 ++ vectorPart0Batch16⟩,
  ⟨mkRat (1) 590295810358705651712, vectorPart1Batch0 ++ vectorPart1Batch16⟩,
  ⟨mkRat (106971936336204793522858919767) 63162656822665841255019714076639951890969331236864,
    vectorPart2Batch0⟩,
  ⟨mkRat (1164750795396612070629579331) 687765474217528372563133167044818125776526245888,
    vectorPart3Batch0⟩,
  ⟨mkRat (29766393624384399008168105) 63162656822665841255019714076639951890969331236864,
    vectorPart4Batch0⟩,
  ⟨mkRat (369237895837068892956093) 687765474217528372563133167044818125776526245888,
    vectorPart5Batch0⟩
]⟩

/-- The checked integer encodings of the sparse vectors, in square group order. -/
noncomputable def encodings : List (List Int) :=
  [
  codePart0Batch0 ++ codePart0Batch16,
  codePart1Batch0 ++ codePart1Batch16,
  codePart2Batch0,
  codePart3Batch0,
  codePart4Batch0,
  codePart5Batch0
]

theorem boundOK : sparseSquareBound block
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
     =
    (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446") := by
  decide +kernel

theorem baseOK : sparseSquareBase block
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
     =
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893") := by
  rw [sparseSquareBase, boundOK]
  decide +kernel

theorem denOK : ∀ sq ∈ block.squares.toList, sq.weight.den ∣
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : (block.squares.toList.all fun sq => decide (sq.weight.den ∣
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
    )) = true := by
    decide +kernel
  exact fun sq hs => of_decide_eq_true (List.all_eq_true.mp h sq hs)

theorem encodingsOK : (block.squares.toList.map fun sq =>
    sq.vectors.toList.map (packSparseVector
      (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
      34)) = encodings := by
  decide +kernel

theorem packedOK :
    proposedPackedVectors block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
      encodings =
      packSparseSquares block (sparseSquareBase block
        (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
        ) 34
        (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  rw [baseOK]
  exact proposedPackedVectors_eq block
    (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
     34
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
    encodings encodingsOK

end EN.Certificate.ReplaySquareRows.Block004
end
end

section
section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The integer numerators of row 0 of the flag certificate matrix. -/
noncomputable def matrixRow0 : List Int := integerRow% "476017011765474822100975235394184937453713\
    089661988430702 -78471135903766863239171654518306861294655052317687021568 -1167732106561025473\
    88511577792532363347419050392057328400 -612649463387244057317555684809622707329329322651219548\
    88 -48835439573276751160133801126671566177619083348456505344 -20328414946634261570331263743704\
    9799313379802217480757588 25657361681244267065906699129186869860433324263555467352 -2518919655\
    17563366187511292454067774287535698179705012224 -634944589126383390825576397427029259145029443\
    68711696384 12836772577132606006608785952565647411702874047567101952 -144328414406970943431569\
    154419805008464167029706061774848 -27169073487682937333505998889171183263261471411357614080 -8\
    1122479045037182867094447287294141117094680554733882668 -1955614162802958324038427030407301733\
    01320610022445547520 26377478644360064095333000254783019317084759433119032304 -158015430626803\
    725835973606005799018676595494159145500672 -19681275874490945325051676578437339977948862714669\
    432832 -68710817935710209486840144698881955528979428384312393728 -3052039068576756845962501835\
    485797294644055318072351912 45386185591506724885413055084301633341854378755767664640 444393847\
    82017502889794565692928687349524852124367451600 8740293890640220312127193321151731475888825691\
    742928896 -46399808302762866701729232550016447255340803580183594000 99020785635715263784791450\
    036920981711722449823976128512 -204350679044303894993195245630398426577710862598896877568 1055\
    0756880717775421281352010596852462595658297953484800 -6422253618780635877217962154642227435383\
    6890227965165568 -96825853952158730035583326265778896459444204018822283264 8225698596113747248\
    9161600129280995554791281985950056448 -1192277691360682105653157151430082870686395523248852828\
    16 -174346486748844149329793934255124720803669109226933846016 -1038964462991550017250090238371\
    44824730174543255429971968 -64353950937541871407066411607172862820289706235796883236 -11541055\
    7382522721058564759755829425395331800619743707136"
/-- The integer numerators of row 1 of the flag certificate matrix. -/
noncomputable def matrixRow1 : List Int := integerRow% "-78471135903766863239171654518306861294655\
    052317687021568 30528422879473417094990446272996021916675246981820448768 152149666399472858977\
    71371088452880979083177941136310272 943253448772140506847729907117348603603404483534520320 915\
    2444884448525086105265112579527037088193084481601536 39103954974859727721056061239337159683372\
    022691006513152 3382487552099186042134797620466962757694941007133540352 3685541720350904121381\
    5812736189132598357971420873490432 8898986203165540499676318306454440489944448543517310976 -80\
    9345851357348936635369639277500870512039145265692672 28048838048381871831246486275370738410774\
    164181675409408 -2778217317587170897184281911131429536288445383179239424 106928253536376085657\
    92324473737296164362349359908519936 54310857948456951604836711059450414936377704130113699840 9\
    54886166954153955285661979672927719951807937091993600 4669044200537891667442306878057576845969\
    16951736909824 3073109345473193477093958303534048840485769833827270656 18708454003387040866087\
    642830876751304798129561498812416 3660766615383500618384300394105403901337656401544085504 -821\
    0727472227650352475057408825213266066816350923259904 -2744552023531097999895112824830065922370\
    115785713516544 -34205828578934997589670122596534365842827736974574485504 26119093715261885664\
    2354249846283727410589835043274752 -9698025160186688774712195582645686904940927491615227904 29\
    557689479163101071040535124885143625057168914961661952 165580219011639641214699089001201630218\
    12512732244606976 10642747768925359018859260788287476913923069034555768832 2281087651749718091\
    4392928083834788632145109059658317824 -3952317745571261668679309934327536768256584982241424179\
    2 20701455015522303579281197809923276837722196757127888896 31945447242141108778387584321081791\
    455689505527476256768 18899667083014685249532199378135397647594672974811103232 788441038524550\
    5181500822754741879959992816285157163008 15992725550267258908561731939857868209736473743837888\
    512"
/-- The integer numerators of row 2 of the flag certificate matrix. -/
noncomputable def matrixRow2 : List Int := integerRow% "-11677321065610254738851157779253236334741\
    9050392057328400 15214966639947285897771371088452880979083177941136310272 86960529492698819386\
    982731469345844829157959396706470320 -4227097923194052698654447091804669626813360795410918300\
    8 2188427034382761290489388883280272254910874337618690048 932963559520954882643205891602748152\
    056067794892499792 43549601663449872402518710025854517478801458050872567696 946212380544590531\
    58080422882626755780089687376740220928 -555537065938893315658896281309800777830569311193750568\
    96 71724715478193282983565063566478622004948633067385257984 2228476907162906079653354129074881\
    6535312222702679359488 72779219696377807836623640444080581362993392709084905472 -6684116023021\
    765293522313575575005694728060293770077824 -81968514148543791128303115220080842779747190881923\
    366912 -3903853281047204306267645310759150417410765333806677936 944132812816462839773364513270\
    02180578716188164975755264 -45180074490306622201954806584712658442794573012767080448 267784785\
    15300786453810230276180278693578323144755642368 -633592859094579274345961532788987772958637424\
    4505595072 27912381506380361468341320102868634073791733805747273728 68229183998652657508106626\
    911098957585924124086406912528 45724184028271456054186822332735639597720825754256670720 -62066\
    161071043557521579995252229518956550245502904900880 -28936216201057544777607399274901021868040\
    770272215695360 35144187158964764192227843903784320063473884073578987520 -11841831842112079632\
    4458454225097107729822052266681565184 4313422388351959596900131370045231858570515597615117107\
    2 25083277162245574334610292812345178423071778264489918464 67382391477384894471648953343093115\
    608863124935808122880 -44312266307648536312215226162518057017942346681846595584 26822350807520\
    149484570705564444634696114039913457909760 806843103091229897117312016098781456823819498315736\
    6784 38232290892276570491934606127365215042729122646522625216 54402754983119083770781017604554\
    918260901950516864483328"
/-- The integer numerators of row 3 of the flag certificate matrix. -/
noncomputable def matrixRow3 : List Int := integerRow% "-61264946338724405731755568480962270732932\
    932265121954888 943253448772140506847729907117348603603404483534520320 -4227097923194052698654\
    4470918046696268133607954109183008 101633894069553044199976391352724056024508876261097799840 2\
    2023448645259175129499446882242656955661266199345364992 75793984897085568501706500814403630012\
    318595733224834912 -88098328183070697604595654451380895488070393175075076160 -2524754651862584\
    127974877916240758965728321163457724416 955306559043557836753924529159216104122709308950949396\
    48 -101991538845457913041437375443267530526294949079497572352 25986214906455980740543981613522\
    367506248584059896725504 -72479869773584973628347177207642818778233820531426066432 41442810467\
    220545714752025881054198703523045208797602208 151964625947298345164641317347568527738519114401\
    418575872 -11856479971141148619558854153867095475335051999554016080 -2339261149878834314001864\
    6488018235759395559349854142464 67647054377842661654494877138715093048192592763154333696 -1439\
    7249360847339406868911935230926508896301144216698880 38224656715794407662083214380036153203164\
    60832482954896 -77980843163275659802303449222917591613040762773678587904 -12349114610455789485\
    4358067492926449434317438723261762784 -850909304929871049523667535613061295037137383581129113\
    6 121412249232823967483642071905143286658582088629890368496 -151966896515242226147863660695252\
    20727667312279745986560 45813557964201968487662703997342317570230188298729422848 1003638431727\
    01380835202944003599124332819842458888175616 -300812197589596634330486997369707592177870565516\
    93910016 11480100292623106168184614506211089339470377793536131072 -804990876961906126031916833\
    34508521016441184171153424384 113394819591826218958309955744269556838840850799514353664 422528\
    61290618992865791199875039894235258380897386233856 4354943441932372751595773267405811639062399\
    2536140611584 -15815847908943757822853451506480039912023809494037896976 -169120968101094356989\
    84518171525763353103282010629079040"
/-- The integer numerators of row 4 of the flag certificate matrix. -/
noncomputable def matrixRow4 : List Int := integerRow% "-48835439573276751160133801126671566177619\
    083348456505344 9152444884448525086105265112579527037088193084481601536 2188427034382761290489\
    388883280272254910874337618690048 22023448645259175129499446882242656955661266199345364992 481\
    50567474748976234545847787870844913018083856433020928 3177410378555685510460864568539308635624\
    8143750909394944 -20924351766731540802552538873300440090048145935650783232 2938697584510899582\
    5915940767271505049914225567262048256 1729701902956006604530514118065905414516227716769487257\
    6 -20690692104780768734481202189060289912793819296858898432 1361599130137880541948321928592053\
    0143915507544982814720 -13079535593498258143431653782128326202478234901705392128 9426251372398\
    021836997645837612895336369147302568263680 482263540242897463966657262946785171398982256969960\
    65280 -722685347017049823149830702773441144803675161988431872 -2595789898381957945222450424788\
    9170476666302848049348608 23908600987166226578506470842287393638139730138171965440 19432576154\
    957654372844908656381390993807632953669320704 -42845433062899207410915068837029019224886873828\
    11901952 -63681063795779115008582826522829729052649031582535909376 -24326378587412232452936600\
    919810902838458431305343303680 -14769487301312006283850853131455475105970215920051683328 30896\
    800689338980020243129201220136866967674175864438784 -38130051512052978985758576882842982785165\
    41761119059968 24658097995400186143397519851729219223502431438839480320 2751493091712911838840\
    3872212944179853466172515223076864 -19331190718726525362602403117406478625074477432435638272 1\
    2807591178304604285469873858742425492693365652860174336 -2372792077132044290127574956681603849\
    3532465041009278976 28262781738724352173196287304777133315367809168571367424 10993586750550821\
    432083467649534291681119609294006779904 -10762430005973050388505530607896081571058369353335439\
    36 4498776150519321717687288064789953482776333983726698496 26517725042326770633932611631329669\
    150974755620962435072"
/-- The integer numerators of row 5 of the flag certificate matrix. -/
noncomputable def matrixRow5 : List Int := integerRow% "-20328414946634261570331263743704979931337\
    9802217480757588 39103954974859727721056061239337159683372022691006513152 93296355952095488264\
    3205891602748152056067794892499792 75793984897085568501706500814403630012318595733224834912 31\
    774103785556855104608645685393086356248143750909394944 152335819994763801473133584892803997721\
    323394401720496944 -67841187938857011719986912771719513802800099976569240144 71941915983938147\
    350467915173931735950643167405946175488 999850709009537688376422603401742227404699370014491279\
    36 -97741739094652067758223809123991132058323556583392411648 806737061770267786113112596479564\
    01757359367145184559104 -44094052933862072912154700077486108391328095693455753216 510208615294\
    66810309751854253886904040355625363385524032 2157214375051798175858198954274687850789401799903\
    02425088 -4842245997309382539033047606855859997168373520503129664 2536967093874483021974589122\
    984332939411021289515646976 69574488294929595388359766045465042359016955596788203520 293055551\
    58297730353690514739831202616897233269783789568 -209665756459489706914768468789376754322392476\
    2856013936 -73118930240284871283339286619236083117904425441483030528 -987991292832954538265121\
    07396116557802771044776704287712 -70484605860431935977817589298624716887785075702428073984 104\
    247866404713110005591326311602722623398979781389890848 -28879919067624332274653637374301210688\
    305987848761245696 92992981990019558228881257474016000452141922402512666624 118834072789440153\
    297286438265438120845933593720080302080 329934645457171348386923142457708994871942186271978291\
    2 41215100549566141384587787940116497940751849931914870784 -1372559197922238940021166101612082\
    29076046809850804436992 137807538182552876866772554326061330209718859623399686144 934323288937\
    70359001484822788570232078876516124295430144 7528549479273955872005248922020267724855245245393\
    3514752 -4954066467533814982385431593970206132056410139127625584 58114877128823962656040527306\
    31702571835999886887616512"
/-- The integer numerators of row 6 of the flag certificate matrix. -/
noncomputable def matrixRow6 : List Int := integerRow% "256573616812442670659066991291868698604333\
    24263555467352 3382487552099186042134797620466962757694941007133540352 43549601663449872402518\
    710025854517478801458050872567696 -88098328183070697604595654451380895488070393175075076160 -2\
    0924351766731540802552538873300440090048145935650783232 -6784118793885701171998691277171951380\
    2800099976569240144 87750764144885048337104678719655160446998884971863992288 21285879829973115\
    706098881406488213797759782829764378624 -87781572045574656907665319836438519506430025820044001\
    280 105195702235237031364352987670244989798432088833667366912 -1944600205125146530896617095094\
    3817394827150334982356992 67694772422926825262384281652578292180941729239536762880 -2883390929\
    4788615474130819842970223550518761939966437568 -1387818410011946499159926546763208871781816670\
    94853058560 4336317160670264473583400706368543612477926309628347328 42390524904993874697880308\
    074962421358925490136731877376 -71283469128111897838286641240607696130889092218449035264 11036\
    596781251852302380233452746008729696330753712848896 533836495132753892616334943541029227747603\
    9435575909264 84542959090779126840083460424482722637616777180729049088 11431502002826111920593\
    7747718085803934827139765462593136 21706126360082826781240676130162049869000373843531923456 -1\
    21300739116451952727890404782081891021899236198520482208 5356135464942502404563976704604580901\
    931766924940673024 -23569403721124931992933233739171408475682615337257271296 -1044889252487135\
    71233238398471673662169433044520565473280 3377246370562209561075569413252821826136719375822592\
    4096 -5406593836466740098392111693986654039433623062001483776 82125922549327515354694561485809\
    223756493324751537700864 -108516502616947373701498054232789966244451388536267997184 -303178778\
    97876754823442364804194602405454287869386424320 -402392147263398771302664120594606353818888128\
    40088764416 23891219300682696168547225392151990145076675745060874160 2944300252922717147968656\
    1891577263646000948348278800384"
/-- The integer numerators of row 7 of the flag certificate matrix. -/
noncomputable def matrixRow7 : List Int := integerRow% "-25189196551756336618751129245406777428753\
    5698179705012224 36855417203509041213815812736189132598357971420873490432 94621238054459053158\
    080422882626755780089687376740220928 -2524754651862584127974877916240758965728321163457724416 \
    29386975845108995825915940767271505049914225567262048256 7194191598393814735046791517393173595\
    0643167405946175488 21285879829973115706098881406488213797759782829764378624 17027910914172183\
    3031376295822893369649242031970364424192 -1970313103632981604419345214763894255581904857736203\
    4688 41534911286696465737968648175793348117473070227447087104 61661699793005785380997387800386\
    663065950029708097748992 52823260384322450848981441310382027023115894899519520768 272578923944\
    50448465602799881023028679570194424232148992 1787751286768104076006172187011740199809491365956\
    2098688 -14190909564403638645297518849768388212570948847072706560 1210821521314867869000690696\
    28981361680620260537162268672 -22685847073855812424500853996761585670158232628332855296 438421\
    62069628328248496085432250174021457575267176284160 2023048322698617006446828343548542632465922\
    732414992384 982738948794949154749786292659452725585222834759663616 26970577503648412083944562\
    329589162900885644441253052416 32992806049247692489920951252201331606976560558371766272 -27189\
    010737568359488277601162632367897389104825817366528 -55414443604022040976005306272931065709743\
    140231257784320 103947754370031728807332056964007287785526097382110920704 -8249445316521419048\
    5608132327388453648353105204285014016 4449089239704607809675136107178964577497417318714572800\
    0 49573240020483715481613075090666153087587160026492436480 20740595086228148509116789394952894\
    648045500564903034880 16776310713698028372145569099401593405136118535925268480 746793592619497\
    32617420180372134562568140978768761061376 4021326212804319394270281545078489836087274716019451\
    4944 53049549698814156880005222498380852848781520566589849600 80797032674822130481317342018276\
    041445510292314267844608"

/-- The contiguous group 0 of rows of integer matrix numerators. -/
noncomputable def matrixPart0 : List (List Int) := [matrixRow0, matrixRow1, matrixRow2,
    matrixRow3, matrixRow4, matrixRow5, matrixRow6, matrixRow7]

theorem matrixPartOK0 : ∀ row ∈ matrixPart0, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : matrixPart0.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤
        (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446")
        ))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The integer numerators of row 8 of the flag certificate matrix. -/
noncomputable def matrixRow8 : List Int := integerRow% "-63494458912638339082557639742702925914502\
    944368711696384 8898986203165540499676318306454440489944448543517310976 -555537065938893315658\
    89628130980077783056931119375056896 95530655904355783675392452915921610412270930895094939648 1\
    7297019029560066045305141180659054145162277167694872576 99985070900953768837642260340174222740\
    469937001449127936 -87781572045574656907665319836438519506430025820044001280 -1970313103632981\
    6044193452147638942555819048577362034688 13398217836117943671170221367826032750126627010889383\
    9360 -133373801239872837102972532865799753687793869125893226496 344249393904836165856341013507\
    72151876054080488485158912 -85196081806015965945123291753768298090458235574887120896 502633365\
    10417635775241084877144577465424908358403489792 2034107494880209663478348688117944375513133344\
    95944376320 -6334420097197119062663839180985924063452180067534241792 -499770552093869532594393\
    03009916262604358112170834132992 91565411646054519306171802913854115859729700999233798144 -200\
    39952174881215735903343010390628993724294246015434752 1167824860080720368707560788325638070643\
    825106239881216 -74468893399657003885012018952427865129186523663497691136 -1270634741957418006\
    56085109545059458931579787365301878784 -558739562683574258099140066421608845245367623209797550\
    08 127726702576223881092684012777691898569593950100900544512 -10515961219842196060157067025509\
    072861141943115248041984 53426306060501129065980870642562478333135297666692939776 167807315291\
    937876584521809111930308561215923693796982784 -40707656268911288728831631768643614394625476977\
    605214208 12455413961205638839503252587715466325133468306065326080 -14344867211394243234868786\
    1979292555700770470002241306624 125390450662953722980336957639023368855559075386584203264 5703\
    3404027923334368892819765013073817653294509311655936 49112691897613852781490208771638395889633\
    653925146001408 -33072668976568441870825987247372482777888191839742197760 -3037008041711069976\
    3602416036931050799643163200470384640"
/-- The integer numerators of row 9 of the flag certificate matrix. -/
noncomputable def matrixRow9 : List Int := integerRow% "128367725771326060066087859525656474117028\
    74047567101952 -809345851357348936635369639277500870512039145265692672 71724715478193282983565\
    063566478622004948633067385257984 -101991538845457913041437375443267530526294949079497572352 -\
    20690692104780768734481202189060289912793819296858898432 -977417390946520677582238091239911320\
    58323556583392411648 105195702235237031364352987670244989798432088833667366912 415349112866964\
    65737968648175793348117473070227447087104 -133373801239872837102972532865799753687793869125893\
    226496 171517033103913680485010498211535622407976535009370570752 -2099660192637050657267793425\
    1967950381789812383461408768 93758570929955092820636657211853695859146970323455311872 -3567885\
    0251779544216750092358710312437344180056010784768 -2036417513034827393799484863037023319075155\
    59917815595008 -4376884656601064222863904153954608876624708609272446976 8293561760041414818736\
    6279452990520017563684838152601600 -110081196856644365898038237342227443411578519162902806528 \
    20280338052157201924255327173727798049175296677490196480 -388467557289198619261574818837400154\
    232846594609250304 98234950829110353642053461946837610697324554773531197440 149415459966985735\
    063722074886669243229624105184299843584 681471165936766737980251009230214905988944424407536762\
    88 -150351516985724868019502217631838253771667954069716074496 -1299339569673593746002842617799\
    1652247532632644043931648 -32116987120096861691548432364089091647589905593211551744 -184812320\
    485855471641947408457220577311119446478000488448 564428543650371392053903884703870690305955504\
    56242503680 -4340549658068081866688272272258948580211970060362711040 1532723419532264635652448\
    03097587053413771055760616194048 -148828879535979907786471491123092618206605530516007419904 -3\
    9621629070820440081807089626405414643396467259709849600 -5914723722703449743297264187431940161\
    6921018789435277312 50362953701934751778508773281635927357572972249559859200 68219374483524544\
    597469900045838195722522833019801174016"
/-- The integer numerators of row 10 of the flag certificate matrix. -/
noncomputable def matrixRow10 : List Int := integerRow% "-1443284144069709434315691544198050084641\
    67029706061774848 28048838048381871831246486275370738410774164181675409408 2228476907162906079\
    6533541290748816535312222702679359488 2598621490645598074054398161352236750624858405989672550\
    4 13615991301378805419483219285920530143915507544982814720 80673706177026778611311259647956401\
    757359367145184559104 -19446002051251465308966170950943817394827150334982356992 61661699793005\
    785380997387800386663065950029708097748992 344249393904836165856341013507721518760540804884851\
    58912 -20996601926370506572677934251967950381789812383461408768 601280145982221553785286755076\
    33511372079704010488020992 -3009018933757819311570641582558866733304019449016221696 2733179540\
    2177972604966240348461754054187005299245711360 10571191345829226589496982785082862142068106003\
    5954999296 -4353991153750196484645284418557745227845408616519565312 21846790647955551771457353\
    776212656299239860850409865216 20353327321840957545513642126027600246945362857949134848 277054\
    46257032398921917125394680823893818302176342048768 -198911057390954756324392520837684430719835\
    7704775041024 -28854562630583213147229815943927883696326878045304520704 -294661506811135435221\
    87613609836923639151011659316723712 -37798275983535322603455724207299362494759894238015520768 \
    33533573941887632974296310808164582145219598906191511552 -277156460454426585304472465251737663\
    35439516212857405440 59226535320316164371942991711207867274279142356754104320 3676337058704763\
    3890763809185316636438968911094949609472 21022139904213930888145554746788424191656757215665061\
    888 28658079830577137776707207051671041272189003207813365760 -63296792348948817491326738131497\
    049979076795795364642816 58975479175990949187938495221207127257120590021387091968 615798997301\
    02090405122141118865188287252890073805357056 3971771511829629830246511332905273695362761701987\
    6605952 11332343882966676999609393891129527684014852065032404992 26860417659143392472629041227\
    705409584054822788417978368"
/-- The integer numerators of row 11 of the flag certificate matrix. -/
noncomputable def matrixRow11 : List Int := integerRow% "-2716907348768293733350599888917118326326\
    1471411357614080 -2778217317587170897184281911131429536288445383179239424 72779219696377807836\
    623640444080581362993392709084905472 -7247986977358497362834717720764281877823382053142606643\
    2 -13079535593498258143431653782128326202478234901705392128 -440940529338620729121547000774861\
    08391328095693455753216 67694772422926825262384281652578292180941729239536762880 5282326038432\
    2450848981441310382027023115894899519520768 -8519608180601596594512329175376829809045823557488\
    7120896 93758570929955092820636657211853695859146970323455311872 -3009018933757819311570641582\
    558866733304019449016221696 105238315734592872053972630077779622332918721214913970176 -2668610\
    4448812608088295654101508472622185880973970767872 -1645428173060861173354031399284927477181899\
    35027636142080 1392254658931149055774648643048001227144738608143925248 79583306610808249423354\
    906652657244117979143179625037824 -63811837680541862802362011289608706625822437168652484608 24\
    904634065509642734887375307801594659075605927731134464 -69632465936164172785824823125519278589\
    84373961518743552 50600162737536825407495893351343095033101323422805262336 1019741390788453095\
    23170306343975867797876614468212883456 4926317616546164421007824597603717194667358176420456038\
    4 -96512679387472790424897219397265618872229737922870378496 -584612383135882126515475382686262\
    1880104082728309227520 -2851027948721903769822770743949510556704715155561250816 -1369641602462\
    40626725438127597738072434888696846111211520 4484198436709643918751839716560589067040931560456\
    3492864 3405890576460309048548835385656848712827660026861584384 105867323218460378999945375543\
    155616358233717783213899776 -93147602422442491414034557845146275070677489795819634688 -1028229\
    4782585984082869039186369079612625878219745132544 -1665454126249036281658426986836814606996154\
    5645759135744 28938300591267784352598308377562128017263782407488667648 36539958144327630390249\
    000410582309964298086150857293824"
/-- The integer numerators of row 12 of the flag certificate matrix. -/
noncomputable def matrixRow12 : List Int := integerRow% "-8112247904503718286709444728729414111709\
    4680554733882668 10692825353637608565792324473737296164362349359908519936 -6684116023021765293\
    522313575575005694728060293770077824 41442810467220545714752025881054198703523045208797602208 \
    9426251372398021836997645837612895336369147302568263680 51020861529466810309751854253886904040\
    355625363385524032 -28833909294788615474130819842970223550518761939966437568 27257892394450448\
    465602799881023028679570194424232148992 502633365104176357752410848771445774654249083584034897\
    92 -35678850251779544216750092358710312437344180056010784768 273317954021779726049662403484617\
    54054187005299245711360 -26686104448812608088295654101508472622185880973970767872 322109945579\
    34973411272368400533481691428347399825734320 8807926798828472890685645360225497688474749618622\
    1428736 -10416285363947190512688127452695777569202964308071383600 1169553341671533923847287425\
    1923440160974724191083298816 27662817422201592944302095901010950562289953641831858176 -2981561\
    336480586489192778885493300028766958489306136576 296117489817305991948430206203171508180090465\
    6942118224 -20678737378934907470624397412576702557630854379325095936 -445816184522467771319365\
    65525809715856996858434783903408 -10099396436294596863410878860299574073181186845814292480 428\
    62794229838644023842763808606209533252287715419272528 -215890345589469885320604618798197088406\
    98174157117980672 45895986149550710332075801655345593907427252150416179200 5080442635624152069\
    7078924066598699987355894228788969472 -421597333508856939080521900081684039119988938174470553\
    6 13377900730871020253507893703278738505476609168958816256 -5070701654940935747941061328062147\
    4957634515087547957248 49700960621874210435936181604589908387502317723059224576 39570521501294\
    043790783531099454245195811769604198367232 240852528850126116912420960049937248464429378666296\
    77056 2071535503231193008811834536853511306723365640138549264 11830074393202537309474159111623\
    470325235209068724879360"
/-- The integer numerators of row 13 of the flag certificate matrix. -/
noncomputable def matrixRow13 : List Int := integerRow% "-1955614162802958324038427030407301733013\
    20610022445547520 54310857948456951604836711059450414936377704130113699840 -819685141485437911\
    28303115220080842779747190881923366912 1519646259472983451646413173475685277385191144014185758\
    72 48226354024289746396665726294678517139898225696996065280 2157214375051798175858198954274687\
    85078940179990302425088 -138781841001194649915992654676320887178181667094853058560 17877512867\
    681040760061721870117401998094913659562098688 203410749488020966347834868811794437551313334495\
    944376320 -203641751303482739379948486303702331907515559917815595008 1057119134582922658949698\
    27850828621420681060035954999296 -164542817306086117335403139928492747718189935027636142080 88\
    079267988284728906856453602254976884747496186221428736 448766721316580399793564835083177129560\
    504776005947228160 -4111340858630126790493596052373397214380426768496459776 -10729838419198251\
    1105358416604078328874562612759189520384 15260363561643014317263410387469513371449670416556516\
    9664 11588074545624358662917800427618783871005636190781046784 45771397846749335909107633036526\
    94487637344809186754560 -139651993930596614151997306795952764819959067182448508928 -2097372829\
    99410089955210539344022989473238339222448898048 -169061440129373803243530515387794888716502583\
    950901772288 211278538108900000364671565698826060598987162933805449216 -2750976515194231333525\
    1856368487009447902873023143739392 106398927428511633374535368757558215322365420801951268864 3\
    11523470628065065039155611800919507104693745302791782400 -447194687892832847165323412034365190\
    15426203423550210048 41307072437288330406074402776169681808047504397390839808 -302760337781383\
    769267504617775438099571905176643353706496 251392566147717063486240423473631054999341751993335\
    021568 122608603747581215481650007539131164720612057187803463680 97622840784564770517100109596\
    612669140297497968153460736 -36871817875639702418778544802400930631923437940359823360 -2251260\
    4843661515907717364879655598178399690597360205824"
/-- The integer numerators of row 14 of the flag certificate matrix. -/
noncomputable def matrixRow14 : List Int := integerRow% "26377478644360064095333000254783019317084\
    759433119032304 954886166954153955285661979672927719951807937091993600 -3903853281047204306267\
    645310759150417410765333806677936 -11856479971141148619558854153867095475335051999554016080 -7\
    22685347017049823149830702773441144803675161988431872 -484224599730938253903304760685585999716\
    8373520503129664 4336317160670264473583400706368543612477926309628347328 -14190909564403638645\
    297518849768388212570948847072706560 -6334420097197119062663839180985924063452180067534241792 \
    -4376884656601064222863904153954608876624708609272446976 -435399115375019648464528441855774522\
    7845408616519565312 1392254658931149055774648643048001227144738608143925248 -10416285363947190\
    512688127452695777569202964308071383600 -41113408586301267904935960523733972143804267684964597\
    76 7847840268188305375360759016461375281839088292459748592 -2108317201993998587968129023546461\
    5000268663650391162880 2234874550744781091443883408161993121983069339560968192 419826902205278\
    6395659363474186788614552537483677007872 -1374211481978793674576055797021877284494801408152899\
    520 -2800130058871871683285348289107285260988717800791998464 610868307879863856717908706497412\
    1229749356213480332304 -18369050907667966184146838917166051839415834191123709952 -490367277343\
    4501364895306395667957926067332187035183120 12412390603324568445224296384575267170558509987085\
    156352 -14631691917266944072686205801687045994384805676990857216 78986940391188027555824895656\
    81739956437956088289034240 -3338728341219280564237189382203925773585469317557780480 -263029485\
    1810633354401773160256590784362401235984187392 -7817794698195692784032857740914876722037975203\
    895574528 -3043750270699021632252584140508957731257706280562720768 -90305444441887882174604887\
    24980206066319982843876343808 -2228787160243504339602187980849381481699407202325889024 -750047\
    1165620043848656416671506126257081424527844983360 -1219497468066145737586504564350545473650462\
    7874708324352"
/-- The integer numerators of row 15 of the flag certificate matrix. -/
noncomputable def matrixRow15 : List Int := integerRow% "-1580154306268037258359736060057990186765\
    95494159145500672 466904420053789166744230687805757684596916951736909824 944132812816462839773\
    36451327002180578716188164975755264 -23392611498788343140018646488018235759395559349854142464 \
    -25957898983819579452224504247889170476666302848049348608 253696709387448302197458912298433293\
    9411021289515646976 42390524904993874697880308074962421358925490136731877376 12108215213148678\
    6900069069628981361680620260537162268672 -4997705520938695325943930300991626260435811217083413\
    2992 82935617600414148187366279452990520017563684838152601600 21846790647955551771457353776212\
    656299239860850409865216 79583306610808249423354906652657244117979143179625037824 116955334167\
    15339238472874251923440160974724191083298816 -107298384191982511105358416604078328874562612759\
    189520384 -21083172019939985879681290235464615000268663650391162880 17991120292829954236479430\
    9385413844061201524393508864000 -63766009246120049701821528112830749312792066753990492160 6813\
    386307273349024776590954802539866817138408363655168 251129632511927414780394335215240355300046\
    2233425149952 81419728634532491034089378836402619243775964928966393856 61286001487391227598234\
    514225982961896883374461366042624 110151145401435400022188150583898486767981978079228592128 -6\
    5439411081453129210798691715039359668147478057369731072 -5177247113535157677201539977976584957\
    7189114335979372544 62439255128189126543617069588951190488125846641178574848 -1620884048018147\
    11195850719025704759736539578307115483136 6417957941591481401789495740583352690590495533301130\
    8544 21441056259019657127989582985073073899894443859939164160 11407781210045135951813335050954\
    9761692844205181067329536 -44516594025486709523518858261937595721439986894365523968 3731648446\
    4425026852459474382929209486864926722553282560 20089386707433471022926143164168565392361567077\
    212880896 51865435765537730786199378486635492952798203717728862208 550603043065025955265354232\
    11398292922800485473055670272"

/-- The contiguous group 8 of rows of integer matrix numerators. -/
noncomputable def matrixPart8 : List (List Int) := [matrixRow8, matrixRow9, matrixRow10,
    matrixRow11, matrixRow12, matrixRow13, matrixRow14, matrixRow15]

theorem matrixPartOK8 : ∀ row ∈ matrixPart8, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : matrixPart8.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤
        (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446")
        ))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The integer numerators of row 16 of the flag certificate matrix. -/
noncomputable def matrixRow16 : List Int := integerRow% "-1968127587449094532505167657843733997794\
    8862714669432832 3073109345473193477093958303534048840485769833827270656 -45180074490306622201\
    954806584712658442794573012767080448 67647054377842661654494877138715093048192592763154333696 \
    23908600987166226578506470842287393638139730138171965440 6957448829492959538835976604546504235\
    9016955596788203520 -71283469128111897838286641240607696130889092218449035264 -226858470738558\
    12424500853996761585670158232628332855296 9156541164605451930617180291385411585972970099923379\
    8144 -110081196856644365898038237342227443411578519162902806528 203533273218409575455136421260\
    27600246945362857949134848 -63811837680541862802362011289608706625822437168652484608 276628174\
    22201592944302095901010950562289953641831858176 1526036356164301431726341038746951337144967041\
    65565169664 2234874550744781091443883408161993121983069339560968192 -6376600924612004970182152\
    8112830749312792066753990492160 87363028079956613519206700869683025502552674072120000512 -6262\
    802506820801149477198411907139469622498528524763136 -63693004099687862234151644502142090111476\
    77968273244160 -84846012568285847111713030323776063493594467929279168512 -96023497264193455937\
    472103470776049954213965379925966848 -6280717726705644110880150012911555304971792467349628518\
    4 104556973744521527675479436727298337553959818278557712384 4015666413305172262824572692333586\
    997311643037187702784 22902939994063158202606426567063672878236751192548966400 142204705434831\
    946401417237654524135243496002795908104192 -39717281143757505872844182592539819038593804044762\
    873856 2157790631857429664544125726104405705844206480486563840 -120845284409382343942916305109\
    721466298687924020281606144 97822261723417930814216060753727632526324988350547623936 333049915\
    29325044535628024786420344373061461117302210560 3704964069324603645397835586034980379521837017\
    0053459968 -31515459170398987091955540291172404186999587128039440384 -312252000066637478014120\
    24731229802187912682370588737536"
/-- The integer numerators of row 17 of the flag certificate matrix. -/
noncomputable def matrixRow17 : List Int := integerRow% "-6871081793571020948684014469888195552897\
    9428384312393728 18708454003387040866087642830876751304798129561498812416 26778478515300786453\
    810230276180278693578323144755642368 -1439724936084733940686891193523092650889630114421669888\
    0 19432576154957654372844908656381390993807632953669320704 29305555158297730353690514739831202\
    616897233269783789568 11036596781251852302380233452746008729696330753712848896 438421620696283\
    28248496085432250174021457575267176284160 -200399521748812157359033430103906289937242942460154\
    34752 20280338052157201924255327173727798049175296677490196480 2770544625703239892191712539468\
    0823893818302176342048768 24904634065509642734887375307801594659075605927731134464 -2981561336\
    480586489192778885493300028766958489306136576 115880745456243586629178004276187838710056361907\
    81046784 4198269022052786395659363474186788614552537483677007872 68133863072733490247765909548\
    02539866817138408363655168 -6262802506820801149477198411907139469622498528524763136 4627003352\
    9049707089716774803070856886220661327996649472 -5343401680433052767150634428458728186828296502\
    770663424 -29734458401306525293395391187315268562437331356141748224 18279764362088929314173780\
    110711215198248230274017001472 -26931575373992151255946051905245144454082718793480536064 -1132\
    3213474679478081191170461378410004277390662866829312 -4445322891624500923318425498641172695107\
    108750384693248 19307085885665318121045068658181811303509054549710077952 -20015006244988663133\
    854924131342902929225123443901464576 15994862475008689206894193994477842111999341875668451328 \
    19871327098097992253964356741985721744406514482068586496 -150402715720409386237108665667003834\
    5219367924257521664 386782153351146128025253025669643307166705910514974720 1894482361903604458\
    6206420672851251258702602377669640192 4012528097786155578121338320694358538039369963447255040 \
    14367441854390880260903499771443384160132627588811063296 3594592888037823434075025152449184919\
    3764616535334191104"
/-- The integer numerators of row 18 of the flag certificate matrix. -/
noncomputable def matrixRow18 : List Int := integerRow% "-3052039068576756845962501835485797294644\
    055318072351912 3660766615383500618384300394105403901337656401544085504 -633592859094579274345\
    9615327889877729586374244505595072 3822465671579440766208321438003615320316460832482954896 -42\
    84543306289920741091506883702901922488687382811901952 -209665756459489706914768468789376754322\
    3924762856013936 5338364951327538926163349435410292277476039435575909264 202304832269861700644\
    6828343548542632465922732414992384 1167824860080720368707560788325638070643825106239881216 -38\
    8467557289198619261574818837400154232846594609250304 -1989110573909547563243925208376844307198\
    357704775041024 -6963246593616417278582482312551927858984373961518743552 296117489817305991948\
    4302062031715081800904656942118224 4577139784674933590910763303652694487637344809186754560 -13\
    74211481978793674576055797021877284494801408152899520 2511296325119274147803943352152403553000\
    462233425149952 -6369300409968786223415164450214209011147677968273244160 -53434016804330527671\
    50634428458728186828296502770663424 13939377811840834577332816410084487379539002318590353344 1\
    4778541558281757276978189516360640031940503713127333888 -5660431468645720755618947836154776602\
    460130264248356240 3890225248760064335813442355139048486685685079227760640 -833649169831567694\
    7629842342860549952041222852569466384 4138385259375481552763105970669414116074944904373993472 \
    8581430674458736647319132349909908031467477111010230272 -1557956877591505730042976346783386928\
    273911536236363776 397838666860826608922611907314465196544843094010363904 23321338590250233772\
    95734986732124406736502567196426240 539135182964479675009766526450470297939936341477294080 577\
    286168175617168890257301699528536812101391628632064 -37309595898381827375933773788347406668569\
    1437151944704 -676426516112000009116592618883277041046838344585052160 751217523796341502768878\
    155078406966096338508142745376 -3015292450834725978068659194129020735221142946494545920"
/-- The integer numerators of row 19 of the flag certificate matrix. -/
noncomputable def matrixRow19 : List Int := integerRow% "45386185591506724885413055084301633341854\
    378755767664640 -8210727472227650352475057408825213266066816350923259904 279123815063803614683\
    41320102868634073791733805747273728 -77980843163275659802303449222917591613040762773678587904 \
    -63681063795779115008582826522829729052649031582535909376 -73118930240284871283339286619236083\
    117904425441483030528 84542959090779126840083460424482722637616777180729049088 982738948794949\
    154749786292659452725585222834759663616 -74468893399657003885012018952427865129186523663497691\
    136 98234950829110353642053461946837610697324554773531197440 -28854562630583213147229815943927\
    883696326878045304520704 50600162737536825407495893351343095033101323422805262336 -20678737378\
    934907470624397412576702557630854379325095936 -13965199393059661415199730679595276481995906718\
    2448508928 -2800130058871871683285348289107285260988717800791998464 81419728634532491034089378\
    836402619243775964928966393856 -84846012568285847111713030323776063493594467929279168512 -2973\
    4458401306525293395391187315268562437331356141748224 14778541558281757276978189516360640031940\
    503713127333888 163813775844578857055552411610774526270935568721865867264 10165929704799185313\
    9356931837432906919559122933512142848 5275604813718982468428780897257441836732020526373928960\
    0 -120201404778593687134107559603440120647507019265380188160 877333613954705830445090119324421\
    936747780678791200768 -29816027002620548454819123010747736166251834276988321792 -1026772320325\
    63281979052435624876428587204999423857786880 5025894003624281480026546105690005341227884822410\
    3497728 -22295611477632217177018906519655963067698477830961627136 9139118781049020114450174426\
    8709995355359100569898713088 -94914616262913146075968383336796304114360785225321021440 -376788\
    08691165933900038123798886660707358972574653480960 -265801374730726384817485362249783394979082\
    53058247163904 17678006195781116225157755494596315920303718807719903232 -158288259492208311301\
    58504039453716758847701356560515072"
/-- The integer numerators of row 20 of the flag certificate matrix. -/
noncomputable def matrixRow20 : List Int := integerRow% "44439384782017502889794565692928687349524\
    852124367451600 -2744552023531097999895112824830065922370115785713516544 682291839986526575081\
    06626911098957585924124086406912528 -12349114610455789485435806749292644943431743872326176278\
    4 -24326378587412232452936600919810902838458431305343303680 -987991292832954538265121073961165\
    57802771044776704287712 114315020028261119205937747718085803934827139765462593136 269705775036\
    48412083944562329589162900885644441253052416 -127063474195741800656085109545059458931579787365\
    301878784 149415459966985735063722074886669243229624105184299843584 -2946615068111354352218761\
    3609836923639151011659316723712 101974139078845309523170306343975867797876614468212883456 -445\
    81618452246777131936565525809715856996858434783903408 -209737282999410089955210539344022989473\
    238339222448898048 6108683078798638567179087064974121229749356213480332304 6128600148739122759\
    8234514225982961896883374461366042624 -9602349726419345593747210347077604995421396537992596684\
    8 18279764362088929314173780110711215198248230274017001472 -5660431468645720755618947836154776\
    602460130264248356240 101659297047991853139356931837432906919559122933512142848 16362420056993\
    9268226652023533275675159976255609509253408 39592179573226554837829864437255609788269844129013\
    301248 -159430843597435357420165032933100360295428112352125780880 2955284927317551362056396334\
    160620912601597371335311360 -43293333827519401977868269773677195004889534575457337344 -1563137\
    72645149094755578134135344580942120691943902019584 4554970354493455968009938029468016609603412\
    7548254257152 -10743504284893411200206770811008050052842879718011174912 1273017421407480535521\
    27023359027857486264757106950275072 -15402507564525167706589046299666564556511790249395250790\
    4 -45846554035889817982344417137135857507405973953531871232 -576577931061769711309096707870886\
    74231801292717899644928 34146390576405660129071702336760018428537866496748885264 4523460913163\
    6827622686733475968160968218311177239789568"
/-- The integer numerators of row 21 of the flag certificate matrix. -/
noncomputable def matrixRow21 : List Int := integerRow% "87402938906402203121271933211517314758888\
    25691742928896 -34205828578934997589670122596534365842827736974574485504 457241840282714560541\
    86822332735639597720825754256670720 -8509093049298710495236675356130612950371373835811291136 -\
    14769487301312006283850853131455475105970215920051683328 -704846058604319359778175892986247168\
    87785075702428073984 21706126360082826781240676130162049869000373843531923456 3299280604924769\
    2489920951252201331606976560558371766272 -5587395626835742580991400664216088452453676232097975\
    5008 68147116593676673798025100923021490598894442440753676288 -3779827598353532260345572420729\
    9362494759894238015520768 49263176165461644210078245976037171946673581764204560384 -1009939643\
    6294596863410878860299574073181186845814292480 -1690614401293738032435305153877948887165025839\
    50901772288 -18369050907667966184146838917166051839415834191123709952 110151145401435400022188\
    150583898486767981978079228592128 -62807177267056441108801500129115553049717924673496285184 -2\
    6931575373992151255946051905245144454082718793480536064 38902252487600643358134423551390484866\
    85685079227760640 52756048137189824684287808972574418367320205263739289600 3959217957322655483\
    7829864437255609788269844129013301248 15117228776850520179521450918317590302417349185333152972\
    8 -46386190496356212291331363461188454267882992280841224192 -218054534786874087679960691648082\
    40318609343096341659648 1039396359589485809552133364049918763745447541238398976 -1653897837422\
    07174357626747091100002283189846162054053888 1594072546330750338754810730994373365170808960309\
    4216704 -6229894502003275751951039786953784706818233120774422528 16107306907422792812449321641\
    1927818280365037126391169024 -67418915901416919515592416569038564154539735832477040640 -280951\
    02464619616290027576858731924765767110618073006080 -237697146123058678465323323713748982298188\
    92981247148032 32017488393291104652479304815369983806375311053795885056 2869953279832101135625\
    3775578220398645325692073989373952"
/-- The integer numerators of row 22 of the flag certificate matrix. -/
noncomputable def matrixRow22 : List Int := integerRow% "-4639980830276286670172923255001644725534\
    0803580183594000 261190937152618856642354249846283727410589835043274752 -620661610710435575215\
    79995252229518956550245502904900880 121412249232823967483642071905143286658582088629890368496 \
    30896800689338980020243129201220136866967674175864438784 1042478664047131100055913263116027226\
    23398979781389890848 -121300739116451952727890404782081891021899236198520482208 -2718901073756\
    8359488277601162632367897389104825817366528 12772670257622388109268401277769189856959395010090\
    0544512 -150351516985724868019502217631838253771667954069716074496 335335739418876329742963108\
    08164582145219598906191511552 -96512679387472790424897219397265618872229737922870378496 428627\
    94229838644023842763808606209533252287715419272528 2112785381089000003646715656988260605989871\
    62933805449216 -4903672773434501364895306395667957926067332187035183120 -654394110814531292107\
    98691715039359668147478057369731072 104556973744521527675479436727298337553959818278557712384 \
    -11323213474679478081191170461378410004277390662866829312 -83364916983156769476298423428605499\
    52041222852569466384 -120201404778593687134107559603440120647507019265380188160 -1594308435974\
    35357420165032933100360295428112352125780880 -463861904963562122913313634611884542678829922808\
    41224192 170928774174484741668271810911394198551269804104914587616 -78614971596118584200890545\
    51417683356737171712987103232 36388329275455818887030112482459250737183565716649934848 1617954\
    51104821394747511583885774872235405956479723765760 -462384480665816733459136806721341413770608\
    15868683878400 9058375057024297503104006767626918705038099721429712896 -1317941702956949504405\
    18635559810029914123118467939827712 156408376695694459236299974019916049301622323854165671936 \
    48029437089351642872634519788667986016469371206957531136 5911255245954457036697540617623140783\
    8608972105715286016 -34642888323366270022100456954214725731325855883110206752 -406216416134360\
    55640022674086455331314576406207283593216"
/-- The integer numerators of row 23 of the flag certificate matrix. -/
noncomputable def matrixRow23 : List Int := integerRow% "99020785635715263784791450036920981711722\
    449823976128512 -9698025160186688774712195582645686904940927491615227904 -28936216201057544777\
    607399274901021868040770272215695360 -1519668965152422261478636606952522072766731227974598656\
    0 -3813005151205297898575857688284298278516541761119059968 -2887991906762433227465363737430121\
    0688305987848761245696 5356135464942502404563976704604580901931766924940673024 -55414443604022\
    040976005306272931065709743140231257784320 -10515961219842196060157067025509072861141943115248\
    041984 -12993395696735937460028426177991652247532632644043931648 -2771564604544265853044724652\
    5173766335439516212857405440 -5846123831358821265154753826862621880104082728309227520 -2158903\
    4558946988532060461879819708840698174157117980672 -2750976515194231333525185636848700944790287\
    3023143739392 12412390603324568445224296384575267170558509987085156352 -5177247113535157677201\
    5399779765849577189114335979372544 4015666413305172262824572692333586997311643037187702784 -44\
    45322891624500923318425498641172695107108750384693248 4138385259375481552763105970669414116074\
    944904373993472 877333613954705830445090119324421936747780678791200768 29552849273175513620563\
    96334160620912601597371335311360 -21805453478687408767996069164808240318609343096341659648 -78\
    61497159611858420089054551417683356737171712987103232 4415452938091469470573311152275934395065\
    4770403054977024 -42781735485694275848790918523112753818416951496909258752 2009293469911006256\
    7908457440196145897391358782019207168 -1363108753062419036716934322004641375980300489474860646\
    4 -18567269585682074853496726558644941230385036568551227392 -427200639793769439413465583200822\
    9310552200983326228480 -12228640589740943788029074198168162841200873020355248128 -391183260482\
    24548821533610162565444857745436005116149760 -179488894518270740476310102654550924398261155109\
    06388480 -21995495481599540059154470465906755577485324818841600000 -37958583297733024944137965\
    227330021361720456906146840576"

/-- The contiguous group 16 of rows of integer matrix numerators. -/
noncomputable def matrixPart16 : List (List Int) := [matrixRow16, matrixRow17, matrixRow18,
    matrixRow19, matrixRow20, matrixRow21, matrixRow22, matrixRow23]

theorem matrixPartOK16 : ∀ row ∈ matrixPart16, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : matrixPart16.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤
        (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446")
        ))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The integer numerators of row 24 of the flag certificate matrix. -/
noncomputable def matrixRow24 : List Int := integerRow% "-2043506790443038949931952456303984265777\
    10862598896877568 29557689479163101071040535124885143625057168914961661952 3514418715896476419\
    2227843903784320063473884073578987520 4581355796420196848766270399734231757023018829872942284\
    8 24658097995400186143397519851729219223502431438839480320 92992981990019558228881257474016000\
    452141922402512666624 -23569403721124931992933233739171408475682615337257271296 10394775437003\
    1728807332056964007287785526097382110920704 53426306060501129065980870642562478333135297666692\
    939776 -32116987120096861691548432364089091647589905593211551744 59226535320316164371942991711\
    207867274279142356754104320 -2851027948721903769822770743949510556704715155561250816 458959861\
    49550710332075801655345593907427252150416179200 1063989274285116333745353687575582153223654208\
    01951268864 -14631691917266944072686205801687045994384805676990857216 624392551281891265436170\
    69588951190488125846641178574848 22902939994063158202606426567063672878236751192548966400 1930\
    7085885665318121045068658181811303509054549710077952 85814306744587366473191323499099080314674\
    77111010230272 -29816027002620548454819123010747736166251834276988321792 -43293333827519401977\
    868269773677195004889534575457337344 1039396359589485809552133364049918763745447541238398976 3\
    6388329275455818887030112482459250737183565716649934848 -4278173548569427584879091852311275381\
    8416951496909258752 107049191988154444449920349649268328002629690916968857600 1922991972165095\
    4388962125981076372626269720111201910784 85334618425200457326743515143508663144883924646777323\
    52 44283760773520678401098090981602583364242118507170365440 -473236942586066849387594970652629\
    47057565060273839013888 64821651980268141037820513093977325435271363047291092992 7975589381721\
    6657044234353773892344247211482791970603008 44626096656572866656969328151462129095521879750856\
    409088 22285954889359981428846834376095658113564659624857042944 490720476608423803132508002602\
    34351950311737487196684288"
/-- The integer numerators of row 25 of the flag certificate matrix. -/
noncomputable def matrixRow25 : List Int := integerRow% "10550756880717775421281352010596852462595\
    658297953484800 16558021901163964121469908900120163021812512732244606976 -11841831842112079632\
    4458454225097107729822052266681565184 10036384317270138083520294400359912433281984245888817561\
    6 27514930917129118388403872212944179853466172515223076864 11883407278944015329728643826543812\
    0845933593720080302080 -104488925248713571233238398471673662169433044520565473280 -82494453165\
    214190485608132327388453648353105204285014016 167807315291937876584521809111930308561215923693\
    796982784 -184812320485855471641947408457220577311119446478000488448 3676337058704763389076380\
    9185316636438968911094949609472 -136964160246240626725438127597738072434888696846111211520 508\
    04426356241520697078924066598699987355894228788969472 3115234706280650650391556118009195071046\
    93745302791782400 7898694039118802755582489565681739956437956088289034240 -1620884048018147111\
    95850719025704759736539578307115483136 1422047054348319464014172376545241352434960027959081041\
    92 -20015006244988663133854924131342902929225123443901464576 -15579568775915057300429763467833\
    86928273911536236363776 -102677232032563281979052435624876428587204999423857786880 -1563137726\
    45149094755578134135344580942120691943902019584 -165389783742207174357626747091100002283189846\
    162054053888 161795451104821394747511583885774872235405956479723765760 20092934699110062567908\
    457440196145897391358782019207168 19229919721650954388962125981076372626269720111201910784 316\
    823795637131970126355634370722382623673140197950750720 -67009075382737216122995600116128110091\
    473280589205864448 -9885238839972015716513102783252597823791284627433324544 -25894687949525695\
    3251055861599316341063856944190435885056 16656104891381811941221728311283390147826622100430179\
    5328 43198400319747877866549055280310199457299748540695707648 48069960049647986002094660399821\
    813805054740228781113344 -66525479963905464014207913566055493777140686256649273344 -7506127495\
    8548890963686166276942808806063293276327247872"
/-- The integer numerators of row 26 of the flag certificate matrix. -/
noncomputable def matrixRow26 : List Int := integerRow% "-6422253618780635877217962154642227435383\
    6890227965165568 10642747768925359018859260788287476913923069034555768832 43134223883519595969\
    001313700452318585705155976151171072 -3008121975895966343304869973697075921778705655169391001\
    6 -19331190718726525362602403117406478625074477432435638272 3299346454571713483869231424577089\
    948719421862719782912 33772463705622095610755694132528218261367193758225924096 444908923970460\
    78096751361071789645774974173187145728000 -407076562689112887288316317686436143946254769776052\
    14208 56442854365037139205390388470387069030595550456242503680 2102213990421393088814555474678\
    8424191656757215665061888 44841984367096439187518397165605890670409315604563492864 -4215973335\
    088569390805219000816840391199889381744705536 -44719468789283284716532341203436519015426203423\
    550210048 -3338728341219280564237189382203925773585469317557780480 641795794159148140178949574\
    05833526905904955333011308544 -39717281143757505872844182592539819038593804044762873856 159948\
    62475008689206894193994477842111999341875668451328 3978386668608266089226119073144651965448430\
    94010363904 50258940036242814800265461056900053412278848224103497728 4554970354493455968009938\
    0294680166096034127548254257152 15940725463307503387548107309943733651708089603094216704 -4623\
    8448066581673345913680672134141377060815868683878400 -1363108753062419036716934322004641375980\
    3004894748606464 8533461842520045732674351514350866314488392464677732352 -67009075382737216122\
    995600116128110091473280589205864448 52690328165250028800888888796844816261615893716997767168 \
    4852460144924490767646579705810522084053552813593067520 35995993158964834176240096333991338867\
    231277856248037376 -26240609018430505948428238062673569442694186910678515712 13593427157902197\
    060456485829442195796413554139280179200 101306834623142425965335175607043634599571352688001024\
    00 21725150043057038860867412526391050461737995188469497856 1539654231664405703078267250626671\
    7208969080650548117504"
/-- The integer numerators of row 27 of the flag certificate matrix. -/
noncomputable def matrixRow27 : List Int := integerRow% "-9682585395215873003558332626577889645944\
    4204018822283264 22810876517497180914392928083834788632145109059658317824 25083277162245574334\
    610292812345178423071778264489918464 11480100292623106168184614506211089339470377793536131072 \
    12807591178304604285469873858742425492693365652860174336 4121510054956614138458778794011649794\
    0751849931914870784 -5406593836466740098392111693986654039433623062001483776 49573240020483715\
    481613075090666153087587160026492436480 124554139612056388395032525877154663251334683060653260\
    80 -4340549658068081866688272272258948580211970060362711040 2865807983057713777670720705167104\
    1272189003207813365760 3405890576460309048548835385656848712827660026861584384 133779007308710\
    20253507893703278738505476609168958816256 4130707243728833040607440277616968180804750439739083\
    9808 -2630294851810633354401773160256590784362401235984187392 21441056259019657127989582985073\
    073899894443859939164160 2157790631857429664544125726104405705844206480486563840 1987132709809\
    7992253964356741985721744406514482068586496 23321338590250233772957349867321244067365025671964\
    26240 -22295611477632217177018906519655963067698477830961627136 -10743504284893411200206770811\
    008050052842879718011174912 -6229894502003275751951039786953784706818233120774422528 905837505\
    7024297503104006767626918705038099721429712896 -1856726958568207485349672655864494123038503656\
    8551227392 44283760773520678401098090981602583364242118507170365440 -9885238839972015716513102\
    783252597823791284627433324544 4852460144924490767646579705810522084053552813593067520 3381675\
    8914213342716435220730231643012410624089861914624 -1568136564035791228082266514233798115657770\
    9325115457536 21337920862084294262514541284284913807158314621061824512 39725411147796985880335\
    469534840810632936972915002310656 19854317966430753703633379982168440573512483749903728640 135\
    44612747341283927438379422232888809736682515254476800 3218623483806646967877987923636937919605\
    6871382361833472"
/-- The integer numerators of row 28 of the flag certificate matrix. -/
noncomputable def matrixRow28 : List Int := integerRow% "82256985961137472489161600129280995554791\
    281985950056448 -39523177455712616686793099343275367682565849822414241792 67382391477384894471\
    648953343093115608863124935808122880 -8049908769619061260319168333450852101644118417115342438\
    4 -23727920771320442901275749566816038493532465041009278976 -137255919792223894002116610161208\
    229076046809850804436992 82125922549327515354694561485809223756493324751537700864 207405950862\
    28148509116789394952894648045500564903034880 -143448672113942432348687861979292555700770470002\
    241306624 153272341953226463565244803097587053413771055760616194048 -6329679234894881749132673\
    8131497049979076795795364642816 105867323218460378999945375543155616358233717783213899776 -507\
    07016549409357479410613280621474957634515087547957248 -302760337781383769267504617775438099571\
    905176643353706496 -7817794698195692784032857740914876722037975203895574528 114077812100451359\
    518133350509549761692844205181067329536 -12084528440938234394291630510972146629868792402028160\
    6144 -1504027157204093862371086656670038345219367924257521664 53913518296447967500976652645047\
    0297939936341477294080 91391187810490201144501744268709995355359100569898713088 12730174214074\
    8053552127023359027857486264757106950275072 16107306907422792812449321641192781828036503712639\
    1169024 -131794170295694950440518635559810029914123118467939827712 -42720063979376943941346558\
    32008229310552200983326228480 -47323694258606684938759497065262947057565060273839013888 -25894\
    6879495256953251055861599316341063856944190435885056 35995993158964834176240096333991338867231\
    277856248037376 -15681365640357912280822665142337981156577709325115457536 25398810091724470211\
    2387632702975838562610443819484708864 -1590644450157824102356864635663902824366060301835797790\
    72 -77231421652314347382276235980202531191917981911958421504 -66800698753584740941167509558817\
    768000169801069784727552 45502841991165278856592110977652692384492358894983577600 432021344782\
    03707686388905979151841361003232457505374208"
/-- The integer numerators of row 29 of the flag certificate matrix. -/
noncomputable def matrixRow29 : List Int := integerRow% "-1192277691360682105653157151430082870686\
    39552324885282816 20701455015522303579281197809923276837722196757127888896 -443122663076485363\
    12215226162518057017942346681846595584 1133948195918262189583099557442695568388408507995143536\
    64 28262781738724352173196287304777133315367809168571367424 1378075381825528768667725543260613\
    30209718859623399686144 -108516502616947373701498054232789966244451388536267997184 16776310713\
    698028372145569099401593405136118535925268480 125390450662953722980336957639023368855559075386\
    584203264 -148828879535979907786471491123092618206605530516007419904 5897547917599094918793849\
    5221207127257120590021387091968 -93147602422442491414034557845146275070677489795819634688 4970\
    0960621874210435936181604589908387502317723059224576 25139256614771706348624042347363105499934\
    1751993335021568 -3043750270699021632252584140508957731257706280562720768 -4451659402548670952\
    3518858261937595721439986894365523968 9782226172341793081421606075372763252632498835054762393\
    6 386782153351146128025253025669643307166705910514974720 5772861681756171688902573016995285368\
    12101391628632064 -94914616262913146075968383336796304114360785225321021440 -15402507564525167\
    7065890462996665645565117902493952507904 -6741891590141691951559241656903856415453973583247704\
    0640 156408376695694459236299974019916049301622323854165671936 -122286405897409437880290741981\
    68162841200873020355248128 64821651980268141037820513093977325435271363047291092992 1665610489\
    13818119412217283112833901478266221004301795328 -262406090184305059484282380626735694426941869\
    10678515712 21337920862084294262514541284284913807158314621061824512 -159064445015782410235686\
    463566390282436606030183579779072 180450970706344184298394246188348513329189583000459804672 70\
    126427141406584627547684690803103280340860604837265408 785054784244290113190832956800514516683\
    08493151120654336 -26543176869544763884562054077333010442100165010371117056 -38545700348246511\
    549288932684130897483720508258098610176"
/-- The integer numerators of row 30 of the flag certificate matrix. -/
noncomputable def matrixRow30 : List Int := integerRow% "-1743464867488441493297939342551247208036\
    69109226933846016 31945447242141108778387584321081791455689505527476256768 2682235080752014948\
    4570705564444634696114039913457909760 4225286129061899286579119987503989423525838089738623385\
    6 10993586750550821432083467649534291681119609294006779904 93432328893770359001484822788570232\
    078876516124295430144 -30317877897876754823442364804194602405454287869386424320 74679359261949\
    732617420180372134562568140978768761061376 570334040279233343688928197650130738176532945093116\
    55936 -39621629070820440081807089626405414643396467259709849600 615798997301020904051221411188\
    65188287252890073805357056 -10282294782585984082869039186369079612625878219745132544 395705215\
    01294043790783531099454245195811769604198367232 1226086037475812154816500075391311647206120571\
    87803463680 -9030544444188788217460488724980206066319982843876343808 3731648446442502685245947\
    4382929209486864926722553282560 33304991529325044535628024786420344373061461117302210560 18944\
    823619036044586206420672851251258702602377669640192 -37309595898381827375933773788347406668569\
    1437151944704 -37678808691165933900038123798886660707358972574653480960 -458465540358898179823\
    44417137135857507405973953531871232 -28095102464619616290027576858731924765767110618073006080 \
    48029437089351642872634519788667986016469371206957531136 -391183260482245488215336101625654448\
    57745436005116149760 79755893817216657044234353773892344247211482791970603008 4319840031974787\
    7866549055280310199457299748540695707648 13593427157902197060456485829442195796413554139280179\
    200 39725411147796985880335469534840810632936972915002310656 -77231421652314347382276235980202\
    531191917981911958421504 70126427141406584627547684690803103280340860604837265408 844198269351\
    05648382962585626566309138787882821815894016 5547094081726761694464718606421994850027253418377\
    7140736 11164399824086645573933837228378359458788246946790244352 31086026927266408364087129328\
    276864644447131609639944192"
/-- The integer numerators of row 31 of the flag certificate matrix. -/
noncomputable def matrixRow31 : List Int := integerRow% "-1038964462991550017250090238371448247301\
    74543255429971968 18899667083014685249532199378135397647594672974811103232 8068431030912298971\
    173120160987814568238194983157366784 43549434419323727515957732674058116390623992536140611584 \
    -1076243000597305038850553060789608157105836935333543936 7528549479273955872005248922020267724\
    8552452453933514752 -40239214726339877130266412059460635381888812840088764416 4021326212804319\
    3942702815450784898360872747160194514944 49112691897613852781490208771638395889633653925146001\
    408 -59147237227034497432972641874319401616921018789435277312 39717715118296298302465113329052\
    736953627617019876605952 -16654541262490362816584269868368146069961545645759135744 24085252885\
    012611691242096004993724846442937866629677056 976228407845647705171001095966126691402974979681\
    53460736 -2228787160243504339602187980849381481699407202325889024 2008938670743347102292614316\
    4168565392361567077212880896 37049640693246036453978355860349803795218370170053459968 40125280\
    97786155578121338320694358538039369963447255040 -676426516112000009116592618883277041046838344\
    585052160 -26580137473072638481748536224978339497908253058247163904 -5765779310617697113090967\
    0787088674231801292717899644928 -23769714612305867846532332371374898229818892981247148032 5911\
    2552459544570366975406176231407838608972105715286016 -1794888945182707404763101026545509243982\
    6115510906388480 44626096656572866656969328151462129095521879750856409088 48069960049647986002\
    094660399821813805054740228781113344 10130683462314242596533517560704363459957135268800102400 \
    19854317966430753703633379982168440573512483749903728640 -668006987535847409411675095588177680\
    00169801069784727552 78505478424429011319083295680051451668308493151120654336 5547094081726761\
    6944647186064219948500272534183777140736 65349771131936718380384004937831853576788925726947540\
    992 -4818748151563713510285099875352355601535024802824192000 -22918704241311222807092293593622\
    783019718300916909080576"

/-- The contiguous group 24 of rows of integer matrix numerators. -/
noncomputable def matrixPart24 : List (List Int) := [matrixRow24, matrixRow25, matrixRow26,
    matrixRow27, matrixRow28, matrixRow29, matrixRow30, matrixRow31]

theorem matrixPartOK24 : ∀ row ∈ matrixPart24, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : matrixPart24.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤
        (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446")
        ))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The integer numerators of row 32 of the flag certificate matrix. -/
noncomputable def matrixRow32 : List Int := integerRow% "-6435395093754187140706641160717286282028\
    9706235796883236 7884410385245505181500822754741879959992816285157163008 382322908922765704919\
    34606127365215042729122646522625216 -15815847908943757822853451506480039912023809494037896976 \
    4498776150519321717687288064789953482776333983726698496 -4954066467533814982385431593970206132\
    056410139127625584 23891219300682696168547225392151990145076675745060874160 530495496988141568\
    80005222498380852848781520566589849600 -330726689765684418708259872473724827778881918397421977\
    60 50362953701934751778508773281635927357572972249559859200 1133234388296667699960939389112952\
    7684014852065032404992 28938300591267784352598308377562128017263782407488667648 20715355032311\
    93008811834536853511306723365640138549264 -368718178756397024187785448024009306319234379403598\
    23360 -7500471165620043848656416671506126257081424527844983360 5186543576553773078619937848663\
    5492952798203717728862208 -31515459170398987091955540291172404186999587128039440384 1436744185\
    4390880260903499771443384160132627588811063296 75121752379634150276887815507840696609633850814\
    2745376 17678006195781116225157755494596315920303718807719903232 34146390576405660129071702336\
    760018428537866496748885264 32017488393291104652479304815369983806375311053795885056 -34642888\
    323366270022100456954214725731325855883110206752 -21995495481599540059154470465906755577485324\
    818841600000 22285954889359981428846834376095658113564659624857042944 -66525479963905464014207\
    913566055493777140686256649273344 21725150043057038860867412526391050461737995188469497856 135\
    44612747341283927438379422232888809736682515254476800 4550284199116527885659211097765269238449\
    2358894983577600 -26543176869544763884562054077333010442100165010371117056 1116439982408664557\
    3933837228378359458788246946790244352 -481874815156371351028509987535235560153502480282419200\
    0 28365610839240095489233014438352593711095099084639984544 42630890488020913806719682183627336\
    451360412178459918336"
/-- The integer numerators of row 33 of the flag certificate matrix. -/
noncomputable def matrixRow33 : List Int := integerRow% "-1154105573825227210585647597558294253953\
    31800619743707136 15992725550267258908561731939857868209736473743837888512 5440275498311908377\
    0781017604554918260901950516864483328 -1691209681010943569898451817152576335310328201062907904\
    0 26517725042326770633932611631329669150974755620962435072 58114877128823962656040527306317025\
    71835999886887616512 29443002529227171479686561891577263646000948348278800384 8079703267482213\
    0481317342018276041445510292314267844608 -3037008041711069976360241603693105079964316320047038\
    4640 68219374483524544597469900045838195722522833019801174016 26860417659143392472629041227705\
    409584054822788417978368 36539958144327630390249000410582309964298086150857293824 118300743932\
    02537309474159111623470325235209068724879360 -225126048436615159077173648796555981783996905973\
    60205824 -12194974680661457375865045643505454736504627874708324352 550603043065025955265354232\
    11398292922800485473055670272 -31225200006663747801412024731229802187912682370588737536 359459\
    28880378234340750251524491849193764616535334191104 -301529245083472597806865919412902073522114\
    2946494545920 -15828825949220831130158504039453716758847701356560515072 4523460913163682762268\
    6733475968160968218311177239789568 28699532798321011356253775578220398645325692073989373952 -4\
    0621641613436055640022674086455331314576406207283593216 -3795858329773302494413796522733002136\
    1720456906146840576 49072047660842380313250800260234351950311737487196684288 -7506127495854889\
    0963686166276942808806063293276327247872 15396542316644057030782672506266717208969080650548117\
    504 32186234838066469678779879236369379196056871382361833472 432021344782037076863889059791518\
    41361003232457505374208 -38545700348246511549288932684130897483720508258098610176 310860269272\
    66408364087129328276864644447131609639944192 -229187042413112228070922935936227830197183009169\
    09080576 42630890488020913806719682183627336451360412178459918336 1033860396873355441871733296\
    37763325355514576255856934912"

/-- The contiguous group 32 of rows of integer matrix numerators. -/
noncomputable def matrixPart32 : List (List Int) := [matrixRow32, matrixRow33]

theorem matrixPartOK32 : ∀ row ∈ matrixPart32, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  have h : matrixPart32.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤
        (certificateNumeral% "95810788048548815971484927428180463891945644575938292325446")
        ))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block004
end

section
namespace EN.Certificate.ReplaySquareRows.Block004


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0, matrixPart8,
    matrixPart16, matrixPart24, matrixPart32]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

theorem matrixCheck :
    packRow (
      (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
       ^ 34) (matrixRows.map (packRow
      (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893"))) =
      packSparseMatrix block
        (certificateNumeral% "191621576097097631942969854856360927783891289151876584650893")
         34
        (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104") := by
  decide +kernel

theorem checkedNumerators : matrixRows = List.ofFn (fun i : Fin 34 =>
    List.ofFn fun j : Fin 34 => replaySquareNumerator block
      (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
      i.val j.val) := by
  refine packedSparseMatrix_sound block 34
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
    matrixRows (by decide +kernel) ?_ ?_
  · intro row hr
    have checks : ∀ l ∈ matrixParts, ∀ z ∈ l, z.length = 34 ∧
        ∀ d ∈ z, d.natAbs ≤ sparseSquareBound block
          (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
          := by
      intro l hl
      simp only [matrixParts, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact matrixPartOK0
      · exact matrixPartOK8
      · exact matrixPartOK16
      · exact matrixPartOK24
      · exact matrixPartOK32
    obtain ⟨part, hpart, hrow⟩ := List.mem_flatten.mp hr
    exact checks part hpart row hrow
  · rw [baseOK]
    exact matrixCheck

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 34) : ℚ :=
  (((matrixRows[i.val]?.getD [])[j.val]?.getD 0 : Int) : ℚ) /
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")

theorem matrixQ_eq (i j : Fin 34) : matrixQ i j = replaySquareCoefficient block i.val j.val := by
  have hr : matrixRows[i.val]?.getD [] =
      List.ofFn (fun h : Fin 34 => replaySquareNumerator block
        (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
        i.val h.val) := by
    rw [checkedNumerators, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  exact replaySquareCoefficient_of_row block 34
    (certificateNumeral% "4112214941627408044108500543133610406893812756238359855104")
    i.val _ hr denOK (by decide) j


end EN.Certificate.ReplaySquareRows.Block004
end
end
end
end

/- EN.Certificate.ReplaySquareRows.Block005Matrix -/
section
/- EN.Certificate.ReplaySquareRows.Block005Matrix -/
section
section
section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The nonzero integer entries of vector 0 in group 0 of the square decomposition. -/
noncomputable def vector0Entry0 : Array (Nat × Int) :=
  sparseVector% "0 -2464775163057500;1 200046423\
    310336;2 2219944685692188;3 -2210393888519544;4 908927822725120;5 774177365141544;6 4273266426\
    231348;7 -1029803234820096;8 -1441181108011008;9 2547602801295360;10 -2586219854691564;11 1698\
    953770827776;12 -231949440385024;13 -633773427261440;14 232078826274816;15 2115941676613632;1\
    6 1531028334182400;17 -48262010634240;18 819600287596544;19 -1547431619592192;20 -134989639784\
    8812;21 -1660222561058816;22 -1389510544531516;23 4398430457276460;24 -639656458715136;25 -761\
    232218914816;26 1361506243444736;27 276970898194432;28 -1149644365103104;29 -75013385242268;3\
    0 4136059143192576;31 -1599333801188112;32 -8674611651640;33 8580807786496"

/-- The nonzero integer entries of vector 1 in group 0 of the square decomposition. -/
noncomputable def vector0Entry1 : Array (Nat × Int) :=
  sparseVector% "0 -1532050733093171;1 116091355\
    398144;2 -633988662257496;3 4087451346155268;4 581780432224256;5 1106207126555076;6 -644781061\
    1644584;7 887641696370688;8 3487431839973376;9 -1020399672360960;10 3298628805294732;11 -75425\
    1286446080;12 744117311111168;13 1426213146984448;14 -587405228769280;15 -1405926137397248;16 \
    644423603978240;17 136209519083520;18 10157597655040;19 652739465969664;20 416419120272100;21 \
    3065303126769664;22 -717417727758248;23 -3647526801430116;24 -629359006187520;25 -836416695173\
    120;26 -1229371843018752;27 722676834369536;28 522816168394752;29 845263951152016;30 -32972249\
    18302720;31 155438832308144;32 3434073541416804;33 129149398155264"

/-- The nonzero integer entries of vector 2 in group 0 of the square decomposition. -/
noncomputable def vector0Entry2 : Array (Nat × Int) :=
  sparseVector% "0 487243559047454;1 -5224457274\
    65472;2 -507764657165220;3 904071015914976;4 52455509327872;5 100543508387868;6 -1891099788753\
    084;7 81013820620800;8 532991751225344;9 -224260643618816;10 887906201064792;11 43903263073894\
    4;12 -240296977760256;13 544686141865984;14 -324208022257664;15 -738583782621184;16 3899999419\
    10528;17 -252920691949568;18 -101837969555456;19 -311196955705344;20 -445128152487304;21 12138\
    10639634432;22 -9264985251588;23 -780074934704648;24 -469570921955328;25 -606742513713152;26 5\
    70420780597248;27 80600430018560;28 -179164023881728;29 108841245635936;30 -437851783168000;3\
    1 13018427993560;32 1189009044826900;33 211697058971648"

/-- The nonzero integer entries of vector 3 in group 0 of the square decomposition. -/
noncomputable def vector0Entry3 : Array (Nat × Int) :=
  sparseVector% "0 -3618755569592990;1 101245854\
    6266112;2 3853637232237156;3 -8003180623297860;4 542227004653568;5 961021988391192;6 138787764\
    91786752;7 -1953412866375680;8 -4083120181608448;9 3283191917969408;10 -6888867172938660;11 11\
    52138667360256;12 494763321065472;13 -753791188074496;14 532597151105024;15 2925259007197184;1\
    6 736197391417344;17 1360321637777408;18 1370223953313792;19 -2031741795565568;20 -61375911335\
    8556;21 -5413635014787072;22 78601721295944;23 8510338309404800;24 617017417662464;25 16192646\
    79182336;26 1232515490643968;27 681008940711936;28 -662704326967296;29 -889643795619920;30 630\
    5588589887488;31 -2062339310044728;32 -5753727198019900;33 148983825563648"

/-- The nonzero integer entries of vector 4 in group 0 of the square decomposition. -/
noncomputable def vector0Entry4 : Array (Nat × Int) :=
  sparseVector% "0 -832197313261952;1 3029761198\
    65344;2 -816202429163940;3 2993742805394796;4 307094456631296;5 365775202790088;6 -43450848449\
    01528;7 1169123115532288;8 2589428803436544;9 -1463028532903936;10 2566468152424176;11 -847560\
    256258048;12 736043041030144;13 1162535709442048;14 -752723351830528;15 -2190994082627584;16 -\
    205090057093120;17 753059164585984;18 163387803697152;19 1623655477936128;20 1508636582660944;\
    21 1440543036932096;22 -202261422416768;23 -3503425121437868;24 135793175691264;25 31608758127\
    8208;26 -1846169680478208;27 108866683535360;28 803932515336192;29 732701554933964;30 -3373822\
    975672320;31 398932394868788;32 1335409718264380;33 337583355723776"

/-- The nonzero integer entries of vector 5 in group 0 of the square decomposition. -/
noncomputable def vector0Entry5 : Array (Nat × Int) :=
  sparseVector% "0 -1588881344650473;1 -15504670\
    8772864;2 -736034347023612;3 6860541828413364;4 369243707146240;5 1250142159383208;6 -10991024\
    814448224;7 1016948397703168;8 5623750988922880;9 -2027592051851264;10 4926468862040544;11 358\
    836464517120;12 112574314053632;13 116051090079744;14 -250151243350016;15 -157792803487744;16 \
    1305839172321280;17 446523859009536;18 -93961804840960;19 24326694764544;20 -680622894967488;2\
    1 6302196102594560;22 -2761854681051840;23 -3766669506480760;24 -1774970665435136;25 -36253515\
    61347072;26 -772906745331712;27 911628820283392;28 -509345271906304;29 600840947312936;30 -346\
    2158641790976;31 -1296190108857336;32 9019646869185260;33 646281714204672"

/-- The nonzero integer entries of vector 6 in group 0 of the square decomposition. -/
noncomputable def vector0Entry6 : Array (Nat × Int) :=
  sparseVector% "0 4067599817178194;1 -620571771\
    535360;2 -2000383784614488;3 -1348122818964012;4 -1645117697949696;5 -1732495663826928;6 14129\
    76636210048;7 -84788560003072;8 -2049371025702912;9 -1086947506257920;10 -262709465477004;11 -\
    759067018526720;12 -310608008314880;13 548382766530560;14 -2793607790592;15 -1415333726388224;\
    16 -1419235435741184;17 -808834683633664;18 -903292825632768;19 1061219846848512;20 1057729696\
    083280;21 -1844292242898944;22 2476117244145380;23 -1858316923233232;24 1265448226127872;25 22\
    42067417792512;26 -484316081553408;27 -409909262811136;28 1221691636187136;29 -259152395463720;\
    30 -1337664611549184;31 2378439710676436;32 -4342276214231384;33 -364258323857408"

/-- The nonzero integer entries of vector 7 in group 0 of the square decomposition. -/
noncomputable def vector0Entry7 : Array (Nat × Int) :=
  sparseVector% "0 5502645972316110;1 -924786989\
    465600;2 -2734831109058048;3 -36624517861932;4 -1736889069469696;5 -2217134511155928;6 -116616\
    2641600320;7 -101410888744960;8 -832645445451776;9 -2018015616958464;10 712558902503448;11 -91\
    5384769183744;12 -1157739841585152;13 68470100197376;14 -231849313959936;15 -1456638158438400;\
    16 -1436867350233088;17 -1707156889927680;18 -1541316391469056;19 841407984041984;20 407496848\
    588016;21 -299498806968320;22 2133116693091692;23 -2524530743968200;24 759043933077504;25 1153\
    517351862272;26 58702807695360;27 -990160149807104;28 636828491186176;29 -516056579507788;30 -\
    1542861237518336;31 2291762866051340;32 -2033597464828380;33 -725743441018880"

/-- The nonzero integer entries of vector 8 in group 0 of the square decomposition. -/
noncomputable def vector0Entry8 : Array (Nat × Int) :=
  sparseVector% "0 1274843266955263;1 -656885988\
    458496;2 -1737502159170960;3 4849915190134560;4 -293089105149952;5 -16743553260252;6 -82478392\
    96606728;7 878361077350400;8 3289872471162880;9 -2632572018360320;10 3676826289241560;11 -7253\
    0723340288;12 -197629967335424;13 -767579912142848;14 256092256862208;15 -190317517078528;16 -\
    457753051004928;17 514992617029632;18 -489722371637248;19 596897106493440;20 -275849004633136;\
    21 4642865284120576;22 -1559456890075612;23 -3080783249877388;24 -600930080784384;25 -28493229\
    11662080;26 -561290485432320;27 -211869126098944;28 -559639607377920;29 -186176280919464;30 -2\
    867377880432640;31 -597450270528056;32 6501716746859884;33 -175730197528576"

/-- The nonzero integer entries of vector 9 in group 0 of the square decomposition. -/
noncomputable def vector0Entry9 : Array (Nat × Int) :=
  sparseVector% "0 -1281729855798368;1 -85262885\
    453824;2 176232963835656;3 1178277426455220;4 361726440636416;5 783975867668448;6 -16642022536\
    88520;7 155350040838144;8 1661742711046144;9 -854657421279232;10 728336309975820;11 -386748651\
    667456;12 323223937875968;13 58537988325376;14 293212853895168;15 -217342256611328;16 46385029\
    3952512;17 760287594545152;18 366527408766976;19 -49519093874688;20 -17857824821012;21 1396383\
    793807360;22 -786549773176420;23 -329125339141368;24 -282062045052928;25 -813752689623040;26 -\
    678583894802432;27 433196575490048;28 66059012931584;29 65058806125368;30 -887638743580672;31 \
    -695667135150724;32 2080579432371132;33 -108611938287616"

/-- The nonzero integer entries of vector 10 in group 0 of the square decomposition. -/
noncomputable def vector0Entry10 : Array (Nat × Int) :=
  sparseVector% "0 1680392776579711;1 -43487751\
    8315520;2 -74368550037600;3 -2281827367374828;4 -28556969115648;5 -1051992111915108;6 37701489\
    49287084;7 -1057810179686400;8 -1846119483047936;9 1144027621621760;10 -1962297330631092;11 51\
    110379257856;12 -205189378211840;13 -293185205043200;14 -855455479889920;15 1019343378841600;1\
    6 -266369576730624;17 -1369759559974912;18 -365621707538432;19 -556961695268864;20 -4896009671\
    25116;21 -2433624032935936;22 489274920478828;23 1940823391665312;24 275511146184704;25 622513\
    096753152;26 1300873921691648;27 -759400952233984;28 -197375490523136;29 -39749304996940;30 24\
    44423459766272;31 411717746385968;32 -2632691250040720;33 -156356673798144"

/-- The nonzero integer entries of vector 11 in group 0 of the square decomposition. -/
noncomputable def vector0Entry11 : Array (Nat × Int) :=
  sparseVector% "0 -4202446933497195;1 11718957\
    85357312;2 1534952447023632;3 1631582400626724;4 1181866015064064;5 1864228218410376;6 -165381\
    3244374564;7 131045089345536;8 1958673396006912;9 820224131596288;10 727745423563704;11 726499\
    08682752;12 590966025093120;13 528263797538816;14 448980580302848;15 597144872419328;16 138065\
    3476085760;17 1445940200210432;18 707455201837056;19 241842629115904;20 158927166834524;21 984\
    952770396160;22 -1920148336317508;23 476750510446936;24 -352477228564480;25 -1343832453021696;\
    26 -728258412806144;27 871100703571968;28 -647369951543296;29 385931675479020;30 3306131606732\
    8;31 -1541540210189056;32 2831085946735376;33 392994607857664"

/-- The nonzero integer entries of vector 12 in group 0 of the square decomposition. -/
noncomputable def vector0Entry12 : Array (Nat × Int) :=
  sparseVector% "0 -4247052752914786;1 10010379\
    59790592;2 2683048352203128;3 -1111296949600656;4 1244126666293248;5 1976151177904176;6 228650\
    2829663052;7 92197647024128;8 -151090507022336;9 1094456719704064;10 -1628789878655940;11 1368\
    285849321472;12 400578983231488;13 -1782047429361664;14 1035332468342784;15 2333260310904832;1\
    6 1817323337940992;17 1669768125874176;18 769836380585984;19 -1506221676822528;20 -13381006447\
    78832;21 331781660213248;22 -1884761077107568;23 3833329378725440;24 -856152069898240;25 -1650\
    203207663616;26 605182366842880;27 890633141092352;28 -1241297893457920;29 -299439469090520;3\
    0 2823023753166848;31 -2415458244800392;32 2270178942655976;33 877336996085760"

/-- The nonzero integer entries of vector 13 in group 0 of the square decomposition. -/
noncomputable def vector0Entry13 : Array (Nat × Int) :=
  sparseVector% "0 -4742387043484478;1 55462120\
    6528000;2 652400857486560;3 5840854860381996;4 1729109273083904;5 2604465204705000;6 -89263450\
    71619248;7 1631728405839872;8 3695998673092608;9 -476392940634112;10 4402082701073148;11 -4476\
    30886830080;12 1434766037483520;13 900020328988672;14 859621866602496;15 -723383893360640;16 2\
    124108288491520;17 1998467073310720;18 1150346323820544;19 1124056292130816;20 341556779003352;\
    21 3898798707310592;22 -1978550530361592;23 -3989638015984544;24 -856067512729600;25 -2141625\
    044172800;26 -1883525695406080;27 1138515567968256;28 103191957995520;29 1204525688058352;30 -\
    3553927597391872;31 -555052748002280;32 5652872793114800;33 606360261623808"

/-- The nonzero integer entries of vector 14 in group 0 of the square decomposition. -/
noncomputable def vector0Entry14 : Array (Nat × Int) :=
  sparseVector% "0 -873072521005354;1 385789263\
    347712;2 1459429077541344;3 -4641387332291892;4 126250832101376;5 -109267482171120;6 810394146\
    7034868;7 -721808177233920;8 -2782066945032192;9 1469454072414208;10 -3774880406272248;11 3764\
    61131251712;12 -421583789228032;13 -288757899067392;14 -294358804856832;15 761271142055936;16 \
    741853058039808;17 220335580381184;18 457459651051520;19 -655137131462656;20 190697183299304;2\
    1 -4065377403273216;22 880817358732828;23 3648960937916624;24 541362105614336;25 2040502455107\
    584;26 565984079380480;27 139999827722240;28 466174676566016;29 -56971443025948;30 28135211380\
    24448;31 -122544319502572;32 -5200010928762628;33 -731035914469376"

/-- The nonzero integer entries of vector 15 in group 0 of the square decomposition. -/
noncomputable def vector0Entry15 : Array (Nat × Int) :=
  sparseVector% "0 -3359272321639122;1 11616316\
    18826240;2 2016560367841656;3 -1411372720314648;4 466945891631104;5 1031012512378212;6 3384130\
    239959196;7 262259561463808;8 -664334535491584;9 1340557808893952;10 -1622297720623944;11 5375\
    08714643456;12 585027159064576;13 -616759719624704;14 231177956884480;15 1161352982822912;16 1\
    213364231471104;17 716121908969472;18 784428800409600;19 -126165738061824;20 299954320703708;2\
    1 -1862650812170240;22 -739074048092644;23 2144001494748960;24 66963640418304;25 6157944257249\
    28;26 -436708248125440;27 936557078904832;28 -102389604417536;29 337818961500020;30 1665782664\
    658944;31 -841302953156776;32 -1356439206108668;33 598632541716480"

/-- Part 0 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch0 : Array (Array (Nat × Int)) := #[vector0Entry0, vector0Entry1,
    vector0Entry2, vector0Entry3, vector0Entry4, vector0Entry5, vector0Entry6, vector0Entry7,
      vector0Entry8, vector0Entry9,
    vector0Entry10, vector0Entry11, vector0Entry12, vector0Entry13, vector0Entry14, vector0Entry15]

/-- Chunk 0 of the packed integer codes in this vector batch. -/
noncomputable def codePart0Batch0Chunk0 : List Int := [
    (certificateNumeral% "193045662188950354678019688630290914609478828037473700606945827179525\
    2342957720320670330834253059307782413037650131809456992504385349422347699430805364665523\
    2346420999063910579723733495923561143225381641269820686906329993583631736968343354905046\
    1680447699005927298386733301783200863514686470528153406004006003687144202160015409798956\
    6862674234281695022973113632222019801767224319113088829970456826971509332225391829673682\
    2141118183901313272402075052743428980540039648192532459696187618369701690866450789930387\
    3048531577264322729686228739802370380377195454500153216777782708539204109956669455343518\
    1827732982589080041729484172804287325350124014075599413206473675690425785347234649767205\
    6104232255933517431767510950617821698429714168211423229514710611368214372115550558223093\
    1915799396412469833410237046425034862299406334394693569412313242477204740247732234988533\
    6836060476874961886576580505633453643149946274965013835426606257724489906062937099403676\
    1914148363960542186436096399356874759654419698847971409301864577888364506266311500491275\
    9803991247434908787617464975566887732317277795611623433948512532370412765134918079038111\
    7307303269742326019818956480733453107414296")
    ,
    (certificateNumeral% "290552261611354582031953183301373213309583481487736690198341667343954\
    3281608460391121222271095595294302060728906899573913925592909526202516755943571212788049\
    3294520864673462264704176316088268386246227486342503115737090310030948534624099348585628\
    5479862597978909657353641703756327779842122878422349277138900292105867921636591422375829\
    0795806396417056713305040361337539757545738558006126194241992719258099100243495754510656\
    5763479896670752594159026329738161104901714428312222454322938466664929228230134474614364\
    4359155680947350491214518830055036587919572988887097934853630545642367372487981531846168\
    7637939543246127566201622023030446668264977448969697837632777364807896440138330029502232\
    3209003755426675949768176310832325777821737493874315053487567342478736165453562768479316\
    7054951864288797068110774084997314722828606658017078231932150258275172681916117851674223\
    2903982005952269049844978995487094646670088455932055515415425860163378970691396027152423\
    3114697974651877658328701517890926338026218932395940052887903312737051548574102814503925\
    8014770051651601735365635203417709370645447814216141134889948791326327553315099567970665\
    75672084458715939504616368879191821798644805")
    ,
    (certificateNumeral% "476262840859220687795753929498755632289411489792033042883082553735203\
    8387820480049383262391131865816851750065104094084095296856872650872756338438507769637385\
    2915057174782472164893886329574779433769739956681945406305838058626486940586167939529211\
    2226739462788086858775281302318741433496388620412152838823081532669959087309326576820350\
    7890839073463647236172098192727575271789035555669112748248219997425725354252895125750284\
    1155272274139180089188208881561338579160103850865320441230909129361903631075570042004965\
    1873100799195498725351729754304452370242873837275852195756705236665930533284645327347207\
    4715159524202000397217045499563375504255113909862216874929850154946257601136540987540286\
    4466815572461333786658451317957122281410563953137175832978717721014406178340360998323981\
    9620753129679290142281918336301118259888991575232702405140677943286004579443714140908125\
    1832310426238115534824706464022560381177480940830495320974619338214546705011929852794304\
    8368539294923360689572527218892556512576397440160174723306533317451265626405530352145053\
    3834493661391574319783659386913552601575996261559247586365148195043459255142397782204353\
    28742623959197591475047976168178045325674754")
    ,
    (certificateNumeral% "335174519427407115213471661600827309570727055165638033733872276058087\
    2293816062946854046162486829179329440308853142777579686861081235452997829321104327405032\
    1399739701768925879881651725660674122500301654254999506340469183775209515374973371511803\
    7497842587936261714385242880462782576047356172265660743225775908516887470167054582026023\
    4935546220876199617247072759139759339695268129856151877370384467207031009164852725047726\
    9860254578235434297598353846866623493088599883865484097088831408255069559553182130550989\
    7203046660800696830588182291238444460171542342661295172201073539444012239592192425802981\
    6971180065117026696757535621957285251855118386757581739283167823435850344426624921030568\
    6531268507457762585122670954663914071827494054037016978957849841253991076167657022873968\
    1405204106373190647922769556596925716145198380619785345544641903814720456069246818726168\
    9637913134448135008752085887322342827204800512765812384111844067196717128591503617802578\
    3678777539403013797064915920738152258720817092196957697951168786088254132238153446138200\
    1095926491460109432461486934558625965261287569837636416983580969006736278624045501798321\
    20654005585682521294283045372128231947833238")
    ,
    (certificateNumeral% "759473980436010793473249228376085045563090514084209173719563094752734\
    2119493924944778527064747932720272812712876649491834402541795965947319336702782174654354\
    3610491761999475677382580498857714607163110350568284795861491502572503590789691784005496\
    0900079867494127798326307002608155279655949127750797898208754699257404637046014931348112\
    0951062480064241378598271642970350354966672967453211249221391005889952791305959591051640\
    5865696967800706238146836899300606346486472860282687896049958558402623486349040623600055\
    7840377535458975438339901652795009710846914563540844867885739649963680250249685535408171\
    8834345485319888549639373217381973692567627044450722237962085257059212681198409845284157\
    4073442595086754504881408106666218652114669067207153160256400415057920513088342655093879\
    5523806139891223839629937227825341799238004598316682352375150891029816061734118669743526\
    7871740374064110014367556289814511836422855543439329733728247434131489775825860854296933\
    6935949046251577937798198712240198683899775657012723790084046750388289358066581845843773\
    7619375393586170489872705896752510796910626139167761701862231042717692349706875386480607\
    61338208431944715606840363138187143207960600")
    ,
    (certificateNumeral% "145396429547803421625536316114101321720616785535020933782876438432918\
    9336218461182220850385381146082094660750084407061420603846069829746396655459957357416266\
    1946065339025486634416905618946305474810926353788995978725518766008257041467494664958702\
    8690729242387471427749216939190002096395048344480660922742082398145165779619704808965132\
    1157772517198138724645205166358739048568301544238647194235362034872303100050551772585240\
    2231768218595257890547108393000418439830460583271470376901484100779608236686861629134989\
    6925957470655202459786241275015153282192420670128271342948509795114213919799834078482219\
    8026572757522348097832182790781101160943651455064345822692606653469173966644793172001411\
    1044822544654858316002395471647104378157131141308936574969582485235829754535169929698314\
    9276810256147301413457592086489267372010924219311236054851359301815396303748904655683772\
    1358737512885958928835939025025517937035160829661481842217090682019699855449680810992592\
    8307362386858958323103626427629949789944756291679158283373765313417244830426694481793464\
    4490138957692869262585401602440563766479573786347599085164344268475427334936222910322356\
    369730573933796641683721896626668972714997699")
    ,
    -(certificateNumeral% "81948566016772691261566358268556790733287783211088132460167895535092\
    5066267172046457701851414783751843892016204886572018886599395269037552386816068415419224\
    3292585540724610640840602304881830058969323515409945822869070936708487983835305768769646\
    4203284432018487819719483901270636290815126344725345017504392598080237528155898978390750\
    2080054513269201008913872641829521488379349514984346173076188058499916172649318862599769\
    6427805627953778596296840315919640035649397082334754066328494228828469966252183918221875\
    4525107675490870547464619966254450718361962233699475771346369435061241662787962222057285\
    6830412978418643788044937333880978044896962622443379211722516386355424444849512074837692\
    8516127535495826573887532068296558302265159226841268615771649892374994713265688798918356\
    9319022272534978444884855348710148281190442390582961036746236049678508616782956071252072\
    8178981928412690362109585347520565230125902154118768352872613377383094523687494446920071\
    4851256111867050042756510531357919246957088174550846360414034005541209189009588428201262\
    6119632976997792467464690176754487957522940561496352356375282947700105902095990826570307\
    897405710176104338480510403096080902651771190")
    ,
    -(certificateNumeral% "16327323328610308567204761943292801383154410256023137605841912442760\
    7628045477072602844664124337805414997962036911356065799578560482757209727168190842717657\
    2199958150502924705295830699658769330169481610073044308493263395370217977103348790749745\
    9074670477653218262510162020961452729876953446829121772111969228753168545688488270762537\
    1060944272030548994719249356566737018681350056120558410503066340643349183200158839735450\
    0369617672609288789756895999126174257508860837714905876925439401882484836596119191877423\
    8138409923446087900497850491604033787535383570548551654961991562842389918140987482665820\
    4950027165513028957764377255356925117078534025777679068033119782458129940966892715522755\
    3939202056394840641650938003372416568904901659296266870087423500800463416923090142486180\
    2803678230067671133231487815758210111840661570680621557418529935795114872480910155301318\
    2593396298361039158555608218834460368419346055243009825265304125490369582424316715876429\
    2929216123359670381252269849812534405421903647061289447052030803262188803603949887879385\
    1816736079284211489941433927752849866205051723111683071858297244605538047123338241886477\
    6481084497070986284231253776283775496884792030")
    ,
    -(certificateNumeral% "39534683904569728426624187287450847307375738587192611300225918749180\
    9487274011984868391192294663368360388702065307166956520504005998653544989403033347490127\
    0380460101871680932283599676845420389321784859823153331580322541141112882116461777075249\
    2622833858602112655555702984770201917357066018520486305385668320053480583619888218868389\
    0502856734896411583728549126308400115105179345973839910704685818778420520095108319393267\
    6199150355631688850871525370670183231803067087555009975943977770832462215324132570254527\
    9829887817387138082326151640680761166123920255286973215678806016817629928244992481694834\
    1863005808176239793656384530695886493040339173385690236355058827187503374409036760934418\
    8669477070285091583724267232928179985147285500728160107879245710067984278405786036392005\
    9559338892724432230440593524743565961198738482092717986527516143912521820383068477315498\
    1779986759821570761261129388388720238096895104465356063518111098875895171859962992380511\
    8614705231798267870550214729626111294602266308266275502746558132327102436396163856419193\
    0482800129450002655271407637553047568302800045061884157618286954001303339781896323188556\
    459917309570243250057705869066782089760315609")
    ,
    -(certificateNumeral% "24434836521283048225185579752358950892441294878553616300800497402844\
    4283945868568051560636374035689654255310003878941662509480620982209282726021146921398942\
    3125192012730843748778701071543428138949532872073367151105060330025421524388607675031790\
    5747617078383977156605933817746981312279292416196851371332496190788597338076455576456786\
    7291625988403586409514111014892825771722507421195752683826072005263450368966174248826691\
    3986277094197699350467762246920909378481334334844110450680818210131112913530679760554156\
    3990755986105198859852152527808251703461334967811517520399631637215136652693401684525985\
    4858508115409401890478598601174595309225554349507661560828676025450440903806125012286835\
    9217163011803267242500540052180994677937778697830627457040255608904188349812130256071463\
    7139114678295327200182713750788568771114709689157872196759558701120471170995956683680785\
    3944036937819776569249708160499318249224423661400228739990156502755566060636736111527267\
    7828576864317551267176141657640016407766710027347217155624774912429504326516977260526798\
    3535876120424627664028149022872520593077588687652526002323964921801995595138212080764761\
    309461086720188377576917765000276956416731936")
    ,
    -(certificateNumeral% "35176149358019980257374973445298157790802703714824795366319192272463\
    7250383234682440252562748114771940645299156262323377354068016899563757249745079963374737\
    3244705326553951145078663807363543863129863727367292427807820862877740626394504952095011\
    3635700327515364023146672246020243775521975604157752447406442278901033293924569355324700\
    6780401589722231739500713968456358135336778766507784521915553397908025918198144839535681\
    8115136671978674670234294726398781777095739701531741955201687996817538701025379604661518\
    1660446644544144215008777244704140468821405924159523270824380953963113043883969125297493\
    1969793590123898467229517500670186181033940194519634668158085704447187482636095222941233\
    7872887450683575396207332615165623036746195572882461707845480849128259399768481018349342\
    9020417649788876566572492630016539435194474034616214808982316762581976900432044529721822\
    1167467120900663050519380112808017054219989964430313781012297712783378292203557592254968\
    9903975251727337338035238460409295327937814420372936069841431498272835445250800490324463\
    2079429723005816472579275009356254764113168935711798025717340014154425905007576046740936\
    097328461726103581509731823054036135298803885")
    ,
    (certificateNumeral% "884134759782909683117561491987830503679442500409198902934410500409283\
    8012771858974136453099734642254308630667415931523065437265078986222870129637640214817621\
    8818116304881162520860835489475590876282864038178935486859613877623285662550333740462870\
    7908406170048743125936828297807227237997212507005651165969856976729223772937978803339985\
    9478834589799607346835274212736111233540743625187425245949513474772315623771218546131332\
    6114924984978213482278170498410299534365350499379455395340671940892267873102290189994877\
    8513088000675626492934614069990595623432483627709921942638482495824793042717452114782522\
    0608883592443944355299045725023831737545103869717006741336759666017085273636641945267905\
    9271233703043475207036558647906032533593701792127736960004280057462092800448093621531580\
    1345469090477720130051857632549885014613180940826182074407232711692699078296443269206285\
    1162492606407065737437627235330206542997707775633860651298043042356356901286160474879932\
    0057073324780481206956446812983976162071091957506798529265024862457290046735909964357311\
    6813907398895386701360223040134228267732713421414022871770563475928622678630681678391076\
    36001066051403049878467041179624535338460881")
    ,
    (certificateNumeral% "197377805896991508933424725971182468921494041225747849082642691091873\
    6557560591273700769357725622064781991644997319224982196602559724706626752760633174847015\
    5189241241481634219351235246850579001315889120053309472231076260706740803423073738080402\
    5378429453561471632544102241718030474765646452369609412620668323177531305125223549606396\
    2744704926077969268824067921386724295926111473694909351595882876778528092913229924308796\
    9330874668181744789861342170761932588233824664823602409751331482981990895202502961601798\
    3671577424731310504750142293473189764932341984799227727830557142722661035044158351695744\
    9456043349785645233363928625308010554060889470876129739453606265605899960620630984638036\
    2320532901095536246070732465531715205198402062523567771620068491751641011710389460263163\
    9090766665493610198227433666065212076059218479494676151234777604162410895780899334537022\
    8296345840627797056092104898226745904754052661059952482742987273523525031412465381967862\
    0480861379739355814496781668793627425120769693319296557941847322901081560597217422581642\
    5448083485943308168430227032301895901842644141848279833757462675961582267987168986786640\
    568690599180523501847479678679458526574593222")
  ]

/-- Chunk 1 of the packed integer codes in this vector batch. -/
noncomputable def codePart0Batch0Chunk1 : List Int := [
    (certificateNumeral% "136415150114943974776584176317627486969540913565931282702275015852205\
    3929414074519579662591512310395984945188384155443240309625610347379907074804976560986892\
    2449040322645178209063332496466184945099932504838465306230899863951808372605340221541641\
    9342643735912828047722106502627348280291575007961492297482965340882660016547188855465747\
    4071055898194451789982034028383677510371405664462293017628491915595989145764948306298723\
    0939006372094301219556866713669366806516173820529470991552607053779634014359160456995417\
    7579050529646351431394002102158959422214560946705436478159973337068934061247187391253451\
    4124275658922546943772478198586683519503830567800556128780806332227980144879366486667373\
    2886673001644567227351323029088094766555494112755181534376648197191946935324903150473043\
    9290894586084409869849738600130703462998553873729246784256457825612752273603698176380607\
    8146001543610276372844345326329374632392428241081135059027243629397127843499695440422918\
    7412099686987826665783402976956540490819304844089248960399963872293708759138624336913290\
    9596283396061589417425372654637432101990128781574250009092840882292387064904047044363671\
    122301527844319788298910424123316632926643570")
    ,
    -(certificateNumeral% "16446390095666472778955742240515939703150571574290468036245072376277\
    9127619025420430429894899324301281375210110045928455951908660755275644337323230449822539\
    7867150204422474379455520788299098416021640426393048049989327749526214053457477545842150\
    1669625095546281222874338209313207246705396287129242417688416154872023063606876266269019\
    1047339438632296905383792320157695922555825103377721824321105184369408190152084226726829\
    0071248577002094581197003979393025618719604884047992728452309714338743159855914887975849\
    4074451528557043101822404215112523254681684941433966129463420181610443538309208360939492\
    2799878741115445185330336359689671512689709302761163413433410244249625176482767794150364\
    8209612304507002165687722229559390090175333725414118644581989991232641706951975345610159\
    6371087687842965071395634943913213922471660716746655496843599207862466299778476721735886\
    4517751215110128778577128326395820614957967979374451923438418635667739784683997262614901\
    1075638763175780783892021555873632785759484578643728653063116078536090017947206493404382\
    4600902655146165260625991490489068622124742404780351692812114597268766947436031415804304\
    9391854488017008005321524923685637027994779170")
    ,
    (certificateNumeral% "134676615883856099280597555909603690546129808722559882115483323731812\
    7381263695053693944551385629794434496633449488917673273987152026954523625303652121434976\
    9063208193988776534549025917274796674373298316234835657601552998054638129132626690082068\
    0950689305701640629975458503831339249414101034219562032389649202171114269366941824791317\
    3181219141871386662987685218775465495064292101951580365655497919632514809855765819421131\
    4241475171520122316447757609618113794703361771990034595901768814649895633898825121064575\
    9990672072757657197512798088692640557727224900975399299275977614301775089609332225104309\
    3121350773740104765151165801863825492250442943575410492700802397389696785147650119339784\
    2306901609617431134000032419718757804759797041741626775700750735335029954359267366773092\
    3025475727149771867076668580070788582964424116932501881411330909058423984613855919121379\
    1419361608143642676336711379680784982908314604913381475605106062774989898208683634613756\
    4879504255367623474134059915332460886902711472895418515970990508666086437226291917395070\
    5324710650635464129260725310530076757150818691733614611371954474166168996366554414175641\
    077604057184360318875694846042531371726909854")
  ]

/-- The packed integer codes for vector batch 0 in square group 0. -/
noncomputable def codePart0Batch0 : List Int :=
  codePart0Batch0Chunk0 ++ codePart0Batch0Chunk1

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The nonzero integer entries of vector 16 in group 0 of the square decomposition. -/
noncomputable def vector0Entry16 : Array (Nat × Int) :=
  sparseVector% "0 3423850063758493;1 -10272224\
    96346112;2 -2746856492210376;3 4006448468499204;4 -589020673343488;5 -1069847397175284;6 -7569\
    753576727524;7 416492910804992;8 2064846866612224;9 -2326234281279488;10 3886935285475788;11 -\
    1176102705823744;12 -336375396171776;13 -380378141425664;14 -179321863929856;15 -1677358138392\
    576;16 -716510335074304;17 -759119631876096;18 -760900432691200;19 1216993210400768;20 6059894\
    63444816;21 3102965158117376;22 1059571130457004;23 -5594249241523316;24 135297643839488;25 -2\
    94595564929024;26 -1034245036310528;27 -906963948929024;28 1050283786371072;29 150858293600828;\
    30 -4640665187123200;31 2036724335500888;32 2018000612038576;33 -447949251280896"

/-- The nonzero integer entries of vector 17 in group 0 of the square decomposition. -/
noncomputable def vector0Entry17 : Array (Nat × Int) :=
  sparseVector% "0 1753917742872603;1 600447165\
    39904;2 -738233704831896;3 539256264536808;4 -750607812001792;5 -709040727222828;6 -1258534151\
    047992;7 1191503653240832;8 -690613024456704;9 -1796422416465920;10 384616374341472;11 2821874\
    0441088;12 -435706178568192;13 -1087248690839552;14 864139366891520;15 504122323238912;16 -464\
    461253050368;17 76037027266560;18 -932538600128512;19 -35236985438208;20 -349148561617240;21 8\
    92064438943744;22 -156862291548248;23 -272620309488824;24 -144428475875328;25 -625794183331840;\
    26 -904090615808;27 -203492329259008;28 14714826391552;29 -361495885611212;30 -35392892751052\
    8;31 -42745444506160;32 1294945298179016;33 367887839657984"

/-- The nonzero integer entries of vector 18 in group 0 of the square decomposition. -/
noncomputable def vector0Entry18 : Array (Nat × Int) :=
  sparseVector% "0 1267553115298303;1 -33877333\
    0100224;2 -169948460713668;3 -488998271751444;4 -734328812208128;5 -784016107925232;6 86682903\
    7886448;7 13451032264704;8 -802401091059712;9 53228603441152;10 -701209631590104;11 3979552950\
    84544;12 -431306789879808;13 -358422000173056;14 -110268185051136;15 1158865659887616;16 -6927\
    94330972160;17 -479561552756736;18 -331674554466304;19 -640784424501248;20 -608698098563060;2\
    1 -183838558912512;22 -518293853260392;23 1298508633850868;24 -231848777089024;25 -55213925230\
    1824;26 912958112661504;27 3342558298112;28 -427995906965504;29 -188783091565904;30 1367194927\
    628288;31 -435078259414700;32 491505944135976;33 114396990799872"

/-- The nonzero integer entries of vector 19 in group 0 of the square decomposition. -/
noncomputable def vector0Entry19 : Array (Nat × Int) :=
  sparseVector% "0 1413074329927651;1 -83725824\
    032768;2 -812613833433948;3 334711053240564;4 -504095748128768;5 -1014346212818484;6 -38571007\
    4150856;7 -90527978487808;8 8952859328512;9 158855539458048;10 528888514226436;11 -10417249902\
    91968;12 -44825499926528;13 87714238038016;14 -1073376214908928;15 18513456529408;16 -33979714\
    2929408;17 -1269742924988416;18 -100295270989824;19 1035730021253120;20 1053143167701152;21 -1\
    229777717428224;22 1057527088822248;23 -2012912513496104;24 736163568549888;25 138674454501785\
    6;26 -446473930014720;27 -420273824202752;28 768212346077184;29 380501384210332;30 -1145359061\
    483520;31 1639892233125960;32 -2374166468329040;33 -37338835058688"

/-- Part 16 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch16 : Array (Array (Nat × Int)) := #[vector0Entry16,
  vector0Entry17,
    vector0Entry18, vector0Entry19]

/-- The packed integer codes for vector batch 16 in square group 0. -/
noncomputable def codePart0Batch16 : List Int := [
    -(certificateNumeral% "10077682893288218851772297229074650546205733983643537646050056079179\
    5351554842825442996750415867121458123692175283702777216334229411557743770318278541406731\
    0556413199994293942477610049439351220385084061376534586672948596930779690718755526254490\
    2114853274526552495919221534582376007224217124677442862843291685019404214340163346224893\
    3136878957657000100483251333395295537634078086723815983577281443136313305299259538923549\
    7456672339484623134912226149340062957613984497563204377724015132880711963144221363856606\
    9916895627189674368403021803022941514831990334107391372651383215909800417160003620347948\
    4076250452502718975304206277939847060435256451233792560417910645285816972639743947043428\
    3804902356939059194369048152911613541518100105607214300276673339316880218879978929023784\
    7015242671358015532381714914034612132783849193385216573762008925748885930896060926802244\
    8933845052130582194226373900661266204874463443679349653971911855124875701127306227619224\
    9799091965336001446217294731343050762736695758669965509730036776678813671997610161846082\
    5078905950735054723979764695475051762578672085500968987267140332292750365570721174192362\
    5183726785983361480341279761734245774278234919")
    ,
    (certificateNumeral% "827651118462342434562737048899576981210517374913977883635201723333752\
    2088488890768743612488496648623388930172598484119581160364331232031762401435111777340927\
    8889377401659077193880077727389507057200734413501524072775141791114037862038517708516362\
    8298816055675744010330047182941083274399274754439283374181751110436313804032270888690583\
    3399792496155844722223785677911517219433906664829172320934534946353144963487487012695629\
    7280508354144060046419414693254770374262981408794965044686237363848931757137415826154919\
    3386436588983101631468068426321580427104834794935232695332290578958104469339473551554748\
    9328202226628942615534846315937201381289317142258038052324902257629405105609219929056399\
    7612986096680623572951762902733450396306735123893695190071863604417646014118304481552480\
    2672979353473849564599256282740843802225945387841719104645395411958424088872438727226122\
    8083374184601196523766770919487853507808754946289859413036944760009922438328436372890641\
    0969013153039071043532842578745944878233601227903393563374026723995193719670431891723339\
    9937748430820974327453390670583577911476336214034163405463038855459046580765815730303905\
    75440994506942440445669543396058895793842075")
    ,
    (certificateNumeral% "257363215572068638710799682619226807608293521725615910709041269527947\
    9653527047557356811646604075393265541893602675776574281384790423720838356486868609970144\
    6187726077195550584826797835627739342682872117383945012844409417923337038812903707915595\
    3513122147373267463511531075419740525375414004752240405706373131623579847516035939042354\
    4856483022884262313498395441398387419414857315076454318871665120665019519956766390268424\
    3851824256191826917058092295032789983052406034932368441788432302497427459788909046428143\
    3714294865862076318787850732041814796191520178528547029998545795109849604056567801636028\
    9338880693960584197007409868683965586248311839968129892079166721389148539135211446491509\
    5912519381772505706041595111653225574514784423095956825161255858719458233766117228207208\
    4792155661524693153449486469448317571612584749140820189660314526701410015825625504315121\
    5250807987382074359021717275882469323811927464793366989835803003140694283388286794995890\
    7656265250597073214803494071164768989116073396589018402417557458862590513391008577393820\
    6385066552098714032923161742727597147360434716254024647678837647235913383031713208471620\
    97395363844448761861913701159166151866219387")
    ,
    -(certificateNumeral% "84002582491267648235635308293487529837148888429349554461414385505571\
    8523024862404527305243353577552375345353256874365606395274235731861194930876167703922161\
    1023724610807480176502225810291691876053151824687437527941183595832053428825633032870309\
    8569816307381988428257933126028788235491103750718085484289006759512490819081709519384796\
    1310277051544378568916265236550706136701431262215217800499296323716760234808905600261952\
    4745002500318436456408685023107330328877345281772911639217431016748086506213297494501838\
    4307370234088281687604234451965955148227052853828971782739258234736068001705514848951798\
    2560645934796286956506777682618602036885807312222902293317874240410200961053181630932566\
    1442184490374819534118144557547673406544096445085719125832168144428353121550221239223431\
    9330628006449106478669766726609715852760094270101488082555872933964850447190723428096365\
    6624857698222756562058081631269501706813630389105695708163076485401336923907488358855861\
    1377376484757962288398660269394323645620770647841646347431695518839860046484423199040927\
    4213503067371661925546251694336561985981799594522136485425187286957232638935184446434418\
    48426333734310576375052497089331536505327857")]

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The nonzero integer entries of vector 0 in group 1 of the square decomposition. -/
noncomputable def vector1Entry0 : Array (Nat × Int) := sparseVector% "1 268435456"

/-- The nonzero integer entries of vector 1 in group 1 of the square decomposition. -/
noncomputable def vector1Entry1 : Array (Nat × Int) := sparseVector% "0 -189812532;2 189812532"

/-- The nonzero integer entries of vector 2 in group 1 of the square decomposition. -/
noncomputable def vector1Entry2 : Array (Nat × Int) := sparseVector% "0 -189812532;3 189812532"

/-- The nonzero integer entries of vector 3 in group 1 of the square decomposition. -/
noncomputable def vector1Entry3 : Array (Nat × Int) := sparseVector% "4 268435456"

/-- The nonzero integer entries of vector 4 in group 1 of the square decomposition. -/
noncomputable def vector1Entry4 : Array (Nat × Int) := sparseVector% "0 -189812532;5 189812532"

/-- The nonzero integer entries of vector 5 in group 1 of the square decomposition. -/
noncomputable def vector1Entry5 : Array (Nat × Int) := sparseVector% "0 -189812532;6 189812532"

/-- The nonzero integer entries of vector 6 in group 1 of the square decomposition. -/
noncomputable def vector1Entry6 : Array (Nat × Int) := sparseVector% "7 268435456"

/-- The nonzero integer entries of vector 7 in group 1 of the square decomposition. -/
noncomputable def vector1Entry7 : Array (Nat × Int) := sparseVector% "8 268435456"

/-- The nonzero integer entries of vector 8 in group 1 of the square decomposition. -/
noncomputable def vector1Entry8 : Array (Nat × Int) := sparseVector% "9 268435456"

/-- The nonzero integer entries of vector 9 in group 1 of the square decomposition. -/
noncomputable def vector1Entry9 : Array (Nat × Int) := sparseVector% "0 -189812532;10 189812532"

/-- The nonzero integer entries of vector 10 in group 1 of the square decomposition. -/
noncomputable def vector1Entry10 : Array (Nat × Int) := sparseVector% "11 268435456"

/-- The nonzero integer entries of vector 11 in group 1 of the square decomposition. -/
noncomputable def vector1Entry11 : Array (Nat × Int) := sparseVector% "12 268435456"

/-- The nonzero integer entries of vector 12 in group 1 of the square decomposition. -/
noncomputable def vector1Entry12 : Array (Nat × Int) := sparseVector% "13 268435456"

/-- The nonzero integer entries of vector 13 in group 1 of the square decomposition. -/
noncomputable def vector1Entry13 : Array (Nat × Int) := sparseVector% "14 268435456"

/-- The nonzero integer entries of vector 14 in group 1 of the square decomposition. -/
noncomputable def vector1Entry14 : Array (Nat × Int) := sparseVector% "15 268435456"

/-- The nonzero integer entries of vector 15 in group 1 of the square decomposition. -/
noncomputable def vector1Entry15 : Array (Nat × Int) := sparseVector% "16 268435456"

/-- Part 0 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch0 : Array (Array (Nat × Int)) := #[vector1Entry0, vector1Entry1,
    vector1Entry2, vector1Entry3, vector1Entry4, vector1Entry5, vector1Entry6, vector1Entry7,
      vector1Entry8, vector1Entry9,
    vector1Entry10, vector1Entry11, vector1Entry12, vector1Entry13, vector1Entry14, vector1Entry15]

/-- The packed integer codes for vector batch 0 in square group 1. -/
noncomputable def codePart1Batch0 : List Int := [(268435456) * (95580133445888784578480495822981571
    : Int)^1,
    (certificateNumeral% "173404413729138599175892537596309160713741721787557690289483208512737\
    0922597280")
    ,
    (certificateNumeral% "165740170043371765628950857230903851976477432968490095818689598316457\
    221232976731516201518703466301807984485762120")
    , (268435456) * (95580133445888784578480495822981571 : Int)^4,
    (certificateNumeral% "151412958432789996038091503470348898661610159639953561262911143689866\
    2941823032726389218219099809651567893242713562594548510291044336827455326749517122062362\
    868341481973239748050204200")
    ,
    (certificateNumeral% "144720707724428793874189792968802029935442921678365451514902375132495\
    6977651686783862222668063493388204381900335235141874949361614109325068222021020687410891\
    61955266634473140089027189524265602085499173901855794977833440")
    , (268435456) * (95580133445888784578480495822981571 : Int)^7, (268435456) *
    (95580133445888784578480495822981571 : Int)^8, (268435456) *
    (95580133445888784578480495822981571 : Int)^9,
    (certificateNumeral% "120781719414447256692085067917838234976902395492159086025109425264474\
    5370380548747141480781443748736833541873068567038418171223454767720936081829891789864941\
    1668725814472521459883180037933362397424708720276745299817289466790035449744791281390187\
    1913782449989173748478505600792708147652969974821273255665046878506667710081057569091861\
    20988684844114168165178400")
    , (268435456) * (95580133445888784578480495822981571 : Int)^11, (268435456) *
    (95580133445888784578480495822981571 : Int)^12, (268435456) *
    (95580133445888784578480495822981571 : Int)^13, (268435456) *
    (95580133445888784578480495822981571 : Int)^14, (268435456) *
    (95580133445888784578480495822981571 : Int)^15, (268435456) *
    (95580133445888784578480495822981571 : Int)^16]

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The nonzero integer entries of vector 16 in group 1 of the square decomposition. -/
noncomputable def vector1Entry16 : Array (Nat × Int) := sparseVector% "17 268435456"

/-- The nonzero integer entries of vector 17 in group 1 of the square decomposition. -/
noncomputable def vector1Entry17 : Array (Nat × Int) := sparseVector% "18 268435456"

/-- The nonzero integer entries of vector 18 in group 1 of the square decomposition. -/
noncomputable def vector1Entry18 : Array (Nat × Int) := sparseVector% "19 268435456"

/-- The nonzero integer entries of vector 19 in group 1 of the square decomposition. -/
noncomputable def vector1Entry19 : Array (Nat × Int) := sparseVector% "0 -65105161;20 260420644"

/-- The nonzero integer entries of vector 20 in group 1 of the square decomposition. -/
noncomputable def vector1Entry20 : Array (Nat × Int) := sparseVector% "21 268435456"

/-- The nonzero integer entries of vector 21 in group 1 of the square decomposition. -/
noncomputable def vector1Entry21 : Array (Nat × Int) := sparseVector% "0 -65105161;22 260420644"

/-- The nonzero integer entries of vector 22 in group 1 of the square decomposition. -/
noncomputable def vector1Entry22 : Array (Nat × Int) := sparseVector% "0 -65105161;23 260420644"

/-- The nonzero integer entries of vector 23 in group 1 of the square decomposition. -/
noncomputable def vector1Entry23 : Array (Nat × Int) := sparseVector% "24 268435456"

/-- The nonzero integer entries of vector 24 in group 1 of the square decomposition. -/
noncomputable def vector1Entry24 : Array (Nat × Int) := sparseVector% "25 268435456"

/-- The nonzero integer entries of vector 25 in group 1 of the square decomposition. -/
noncomputable def vector1Entry25 : Array (Nat × Int) := sparseVector% "26 268435456"

/-- The nonzero integer entries of vector 26 in group 1 of the square decomposition. -/
noncomputable def vector1Entry26 : Array (Nat × Int) := sparseVector% "27 268435456"

/-- The nonzero integer entries of vector 27 in group 1 of the square decomposition. -/
noncomputable def vector1Entry27 : Array (Nat × Int) := sparseVector% "28 268435456"

/-- The nonzero integer entries of vector 28 in group 1 of the square decomposition. -/
noncomputable def vector1Entry28 : Array (Nat × Int) := sparseVector% "0 -65105161;29 260420644"

/-- The nonzero integer entries of vector 29 in group 1 of the square decomposition. -/
noncomputable def vector1Entry29 : Array (Nat × Int) := sparseVector% "30 268435456"

/-- The nonzero integer entries of vector 30 in group 1 of the square decomposition. -/
noncomputable def vector1Entry30 : Array (Nat × Int) := sparseVector% "0 -65105161;31 260420644"

/-- The nonzero integer entries of vector 31 in group 1 of the square decomposition. -/
noncomputable def vector1Entry31 : Array (Nat × Int) := sparseVector% "0 -65105161;32 260420644"

/-- Part 16 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch16 : Array (Array (Nat × Int)) := #[vector1Entry16,
  vector1Entry17,
    vector1Entry18, vector1Entry19, vector1Entry20, vector1Entry21, vector1Entry22,
      vector1Entry23, vector1Entry24,
    vector1Entry25, vector1Entry26, vector1Entry27, vector1Entry28, vector1Entry29,
      vector1Entry30, vector1Entry31]

/-- The packed integer codes for vector batch 16 in square group 1. -/
noncomputable def codePart1Batch16 : List Int := [(268435456) * (95580133445888784578480495822981571
    : Int)^17, (268435456) * (95580133445888784578480495822981571 : Int)^18, (268435456) *
    (95580133445888784578480495822981571 : Int)^19,
    (certificateNumeral% "105445502116866042052092742596882498098518768344158314640633331693511\
    4626713023156030147618539149506373141841874092834200682304884352160862409530000748029076\
    3891790059362544116781459599599369754068201989133204208634467980854172498654134276982057\
    7117188660912914582134060020766759977255681642633682521281224940050384830995729925291280\
    1397476242016426718093039270485976405105367215745798450569058261364875370672464663625612\
    9327985914281717665421289382028291810046653031355853442161296600234702312534711759671896\
    6924118693737710621490336971798581926836840537779575946843961983374267957389532933299062\
    0095838154504652397706378011230869364209845715237077154306193213889172832335573528817037\
    251333007034040812981083")
    , (268435456) * (95580133445888784578480495822981571 : Int)^21,
    (certificateNumeral% "963303912670518463162736513601907489540497456947845350683995591742266\
    2316924089131071521854758741072363162012576951929402390651866435344917158519380394070212\
    0302043090854133559690065954243040164341335273975248073579295391287698305095081416377623\
    0505259177273954340590435161658652288502298465462633141327816880840809420419973902759247\
    2803095885445102727132845859662981522882478356155473069775702209335242075719328419535506\
    7479803066999168941605854313920200832305972913076978149933045312579934579134456407294236\
    2272332598495671671883103999907954882283546095307588023964271619134583101750744810504570\
    9186157377153439147314615247689836437465359511911172927841169392918425227538870445049838\
    5586253238538127996778346836181624542719641278043705156179410582378773152212384960581176\
    62843")
    ,
    (certificateNumeral% "920727165219949506884021518330676649433800205541221646321300402468153\
    0369745778071860222021546875140078939233669396648374722457674075363067767273503222778069\
    6816715001976505460379515355069521902757674708161777725194413376880722022287507452532469\
    6365982234705350124452350695230076416258639153168090199496890739681013824202229624738440\
    6716483251771619870026672806514485023431165859922138296387586699050901343364005187390552\
    8625151711878084271461044223238546870319232195506296029964711495596714100131274916249412\
    6724834655707576588865432620809863639240504871191906038260458385710842597925973421580015\
    6946491702617726796326397384885892662553786300296528641362982141011096476657445961115583\
    6224704336081653128658882839698496804701220708292811144237671665134602466204660056274807\
    3637966216505887853623064643796995349123")
    , (268435456) * (95580133445888784578480495822981571 : Int)^24, (268435456) *
    (95580133445888784578480495822981571 : Int)^25, (268435456) *
    (95580133445888784578480495822981571 : Int)^26, (268435456) *
    (95580133445888784578480495822981571 : Int)^27, (268435456) *
    (95580133445888784578480495822981571 : Int)^28,
    (certificateNumeral% "701999417887424698217749141417836017065556755478502999883476954778123\
    8674420605877067335758366397022235018384903764903020808189412439377644496726362255076473\
    3725473486193893064701847615183033049982870875243530278653869583510168276614237870724529\
    2003042868335915902453235822821630325733254125637054282209171407773467205034743252262431\
    6098663580806384634704319746588040645521366789567857465126855802833161185546989086264450\
    2179171938646241274037035276633877213850852316515471235849976117057608150644440923327151\
    8325643310677461747149790673740148317494292471179835807531253340947065389585967715127907\
    6560849412054275629840619728798040524468155436576684426940968465992797333284811590197219\
    0274621276022393254271710643495217368868239273488423645805072242506541731483128872638400\
    5528371794625537562558776519502961551572406023724997257338732137265864291735359312641583\
    9963949208521826705520262816422833233199992873024673496417303391097692801865739793656393\
    35863685780367577856943975540218547397545427723115749027089926926097738403")
    , (268435456) * (95580133445888784578480495822981571 : Int)^30,
    (certificateNumeral% "641315914256733333375900487058737736264586699073813845226855428442710\
    7678208488580833243400033658357888146892170468240466113036875629586914545677731823158182\
    2544231638009997413061044043251269760288291868723173107518052250904978244684949779946244\
    7636856933347661185488194881191580735831811838775153124017304700565538926644124363312342\
    1759164524548316830029126565282902830831082096770279711457146586456233392221822217926606\
    4535328273986156884408279027607768725162136313839323350750688006382436610530762673071950\
    7884586013979064290507817794433853186716189220510497932329918647091169048443103551705585\
    3479782433414861974016068411368781942069270291036907852917667107307431650892898172728837\
    0509495184704634231145819837060908927166979222060674139695734866162775295899808124319471\
    9185246823153365024665195384746911687953952336699609669344873539601517596559048498702053\
    3895005228337283380281629805030711800800703079096862926463366140416726695561058201424585\
    2033800150872746423779996937591462113511550560341998658908015375643810323607691812270017\
    20731141172069969126362671645839867783549596352989672963")
    ,
    (certificateNumeral% "612970606656307416883737454374896491205150565396803857854037548315421\
    5719512445080117162867871589761809907156440294847764002475772127793188846238981068161742\
    9689751818883787266504198806089278512166283430900072625058863815654808194296315478041440\
    9310437683746542740827002590743629533227791296559443411708527686531678454518759601382467\
    9070169195237400859268263777953977392853233366582651118717691062985012342544898612349547\
    8154985066173959203421333361231768073029727202281190278391201170664171981148003884107562\
    7240840318056823689311806950799974810213844948149941973694885224308784455657646371736826\
    8001602676214503651876275741832622893524755000270635001554352271121026006412418953414658\
    8695305247304661143805052122906921945420073297746025795445028240099314477516799535234116\
    3674849248965669211939422337101042986266308198901098983788672678131238956332252152090318\
    7805112127802323855829783586290948629593235175043491727918247984393382584709141287239471\
    8771156883729760670183497753691475930032983026529347558817805532490890553469512731179134\
    4983313345882747984859235149697031207874823292992355803944613553403418790339583329480847\
    643")]

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The nonzero integer entries of vector 32 in group 1 of the square decomposition. -/
noncomputable def vector1Entry32 : Array (Nat × Int) := sparseVector% "33 268435456"

/-- Part 32 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch32 : Array (Array (Nat × Int)) := #[vector1Entry32]

/-- The packed integer codes for vector batch 32 in square group 1. -/
noncomputable def codePart1Batch32 : List Int := [(268435456) * (95580133445888784578480495822981571
    : Int)^33]

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The root size and ordered flag specifications of this certificate block. -/
noncomputable def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 25, 15, 3⟩,
  ⟨2, 27, 7, 0⟩,
  ⟨2, 27, 15, 0⟩,
  ⟨2, 27, 7, 1⟩,
  ⟨2, 27, 15, 1⟩,
  ⟨2, 27, 7, 3⟩,
  ⟨2, 27, 15, 3⟩,
  ⟨2, 27, 15, 4⟩,
  ⟨2, 35, 3, 0⟩,
  ⟨2, 35, 7, 0⟩,
  ⟨2, 35, 15, 0⟩,
  ⟨2, 35, 7, 1⟩,
  ⟨2, 35, 15, 1⟩,
  ⟨2, 35, 15, 5⟩,
  ⟨2, 39, 15, 0⟩,
  ⟨2, 39, 15, 1⟩,
  ⟨2, 39, 15, 5⟩,
  ⟨2, 41, 3, 0⟩,
  ⟨2, 41, 7, 0⟩,
  ⟨2, 41, 15, 0⟩,
  ⟨2, 41, 7, 3⟩,
  ⟨2, 41, 15, 3⟩,
  ⟨2, 41, 15, 5⟩,
  ⟨2, 43, 7, 0⟩
], #[
  ⟨mkRat (1) 324518553658426726783156020576256, vectorPart0Batch0 ++ vectorPart0Batch16⟩,
  ⟨mkRat (1) 590295810358705651712, vectorPart1Batch0 ++ vectorPart1Batch16 ++ vectorPart1Batch32⟩
]⟩

/-- The checked integer encodings of the sparse vectors, in square group order. -/
noncomputable def encodings : List (List Int) :=
  [
  codePart0Batch0 ++ codePart0Batch16,
  codePart1Batch0 ++ codePart1Batch16 ++ codePart1Batch32
]

theorem boundOK : sparseSquareBound block 324518553658426726783156020576256 =
    47790066722944392289240247911490785 := by
  decide +kernel

theorem baseOK : sparseSquareBase block 324518553658426726783156020576256 =
    95580133445888784578480495822981571 := by
  rw [sparseSquareBase, boundOK]
  decide +kernel

theorem denOK : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ 324518553658426726783156020576256 := by
  have h : (block.squares.toList.all fun sq => decide (sq.weight.den ∣
    324518553658426726783156020576256)) = true := by
    decide +kernel
  exact fun sq hs => of_decide_eq_true (List.all_eq_true.mp h sq hs)

theorem encodingsOK : (block.squares.toList.map fun sq =>
    sq.vectors.toList.map (packSparseVector 95580133445888784578480495822981571 34)) = encodings
      := by
  decide +kernel

theorem packedOK :
    proposedPackedVectors block 324518553658426726783156020576256 encodings =
      packSparseSquares block (sparseSquareBase block 324518553658426726783156020576256) 34
        324518553658426726783156020576256 := by
  rw [baseOK]
  exact proposedPackedVectors_eq block 95580133445888784578480495822981571 34
    324518553658426726783156020576256 encodings encodingsOK

end EN.Certificate.ReplaySquareRows.Block005
end
end

section
section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The integer numerators of row 0 of the flag certificate matrix. -/
noncomputable def matrixRow0 : List Int := integerRow% "166639129795718434871400049459761 -3367207\
    6036622303559262884855808 -83666927512463576900891101182444 3802733174361657473375519845764 -4\
    8150806242735939180406788587520 -70663639482932202553819906529232 -398994169756504428464746689\
    24276 -1588268334364857756182151954432 -27404175135717490453537064222720 -50576797640401570912\
    497165139968 25577883056744324297949585150432 -25560561104136834685349578932224 -2702445587547\
    7014340902626263040 2144036446014177265500324626432 -15142565426764575078206194843648 -4087459\
    1125715463043329871052800 -57387935736180635347631067889664 -51886837978862431168649656008704 \
    -40429959562704455433834612129792 23262133298006642482616056414208 143034712649749256285205122\
    76184 -4758018527147776661368499863552 61795027518175515813535827517152 -798157108044651233334\
    96111398432 21604781582097651218252547751936 34539055415398995385535837503488 5182196068401527\
    663435565760512 -35134171230680965190203958362112 23432390594933644179593653911552 -1065940001\
    5234715556663566054692 -51928858827924426866609642012672 66965155813137217761890472007828 -597\
    47591999700597679945045628060 -18207703614795810168035589750784"
/-- The integer numerators of row 1 of the flag certificate matrix. -/
noncomputable def matrixRow1 : List Int := integerRow% "-33672076036622303559262884855808 87370050\
    22378210169910999384064 19988344288890040515957161459712 -13459599929721182576406498902016 863\
    9535923144733495836014542848 12817712520604020001736434384896 2955194865873075804528838076006\
    4 -1086529718863719799678461542400 -3383872243155272679008587743232 13716057616482899450505673\
    572352 -15132537697628111686214206095360 5391403596347979160338122670080 520239389321308961774\
    6818236416 -1505621866766934066560858324992 3450143970505731406481068130304 105301165749434401\
    49508930928640 10526840472927209648962710536192 10392130939391373470832202350592 8276882583505\
    683736030118674432 -5344565351610083358097813798912 -1752763626379402570402543697920 -10373235\
    070719326255107478126592 -9304299242912293011632219488256 25238892449475216430646696083456 -17\
    91932224812662369774899036160 -998888467067800912097485783040 -43678621820883822611108200448 6\
    920153497792260503615439896576 -4203772167746058502640748199936 107290894186320784481300827340\
    8 18017804842520264161466240729088 -13039092303221264641847942184960 -259081343583834701597054\
    5991680 3683989200994601293864174092288"
/-- The integer numerators of row 2 of the flag certificate matrix. -/
noncomputable def matrixRow2 : List Int := integerRow% "-83666927512463576900891101182444 19988344\
    288890040515957161459712 61158856491623679736647927545136 -69423020110599264732289792520304 21\
    918114659061183859321410158592 29427691912435476978058494936000 132086615749488903025640571068\
    160 -14057530895364092545966496808960 -31998397695967879262654133436416 5009715424512205291436\
    9292926976 -68521999763156507443197052396848 22082980811863069140271006482432 9399264860400387\
    478613340979200 -9656592649364300897251712040960 9023183794991630495631041101824 4035357407429\
    9130300734971576320 27116383432875484932920196464640 22772987857847514877035357929472 23113503\
    666855171809127633518592 -26489033198989633712467614892032 -13247414750099028643275968748912 -\
    48948467195755469109399486726144 -21442543575052437264297791208288 101718317749907534717429462\
    714640 -4137869911697318718162182602752 1490651821192210232109025984512 1417651277128484335513\
    4597529600 15554017036217265157573680562176 -16044818894316746836802191491072 -221041934397812\
    4017064506932752 79113818598226269425170378653696 -39021363411479060017263754504608 -300414437\
    38613727431403631118880 7126650626864880095679102320640"
/-- The integer numerators of row 3 of the flag certificate matrix. -/
noncomputable def matrixRow3 : List Int := integerRow% "3802733174361657473375519845764 -134595999\
    29721182576406498902016 -69423020110599264732289792520304 252686863328401230922452634895520 77\
    06607954558732124800159842304 21026596043270402932739037740640 -420750489665925113526256455471\
    168 53959265094599185868803195011072 168950944503406945696289264762880 -9105148213425593186334\
    9155856384 204932736940052621999839782615264 -27367559278609902634023323172864 113484932979862\
    91315909987401728 22709862121757366288852956741632 -2802348989354745358734021623808 -617135060\
    30853017403307459608576 7543388961630429810028091277312 9489796546426219640204210208768 -12453\
    958493918048137373892476928 47110739571590830658945594425344 12682549175293277083968621929472 \
    198484754784551057263848088141824 -43946449691435284990009944442512 -2175524090401912047098772\
    89670528 -30308244546131968593323492376576 -82423782069201381621623232135168 -5366445162561036\
    5227392967901184 6573132271542801982506280157184 8465011096472911172506056916992 2520215081648\
    7304176933078110448 -185089452996898172551575996727296 12624129607978924127105823569760 241888\
    350293620844032436802080496 8937895663278604136022112468992"
/-- The integer numerators of row 4 of the flag certificate matrix. -/
noncomputable def matrixRow4 : List Int := integerRow% "-48150806242735939180406788587520 86395359\
    23144733495836014542848 21918114659061183859321410158592 7706607954558732124800159842304 15544\
    564411456174133659249410048 21349465849740460620077391151104 -3404777895147320502239769919488 \
    1423010380239561446622024957952 13655071614759957158013083582464 12933661643381984872269678116\
    864 -195359377829619663174836944896 6561126091349758489109265907712 82100381592196568854765869\
    46560 404990856474633260049482383360 3735123047008547174459933458432 9473551490911061599833028\
    558848 17421861479449528466784525484032 14601191149895779728188204122112 116029323864785846222\
    00859394048 -5549417569961065147750911311872 -4389334424048461405827513712640 8133016234786418\
    649746622119936 -19268178190821488567496262811648 15609984431215333486318164377600 -7619759780\
    617319765375488884736 -13192516406271225090332371714048 -2387674809956931208580910022656 95079\
    15750841485235280601415680 -6795682567289466153618638897152 4241854744571265488027796897792 93\
    64345703494812441101278904320 -18688415594939408840968984592384 256011092434327708064365370408\
    96 5107807438489674821050822557696"
/-- The integer numerators of row 5 of the flag certificate matrix. -/
noncomputable def matrixRow5 : List Int := integerRow% "-70663639482932202553819906529232 12817712\
    520604020001736434384896 29427691912435476978058494936000 21026596043270402932739037740640 213\
    49465849740460620077391151104 32641560811307445385614814800576 -215084569067354375539569860837\
    76 5422543142088777120031105351680 26934352829719987634781548445696 12666462683954728930165596\
    880896 7587320850572098570344893665728 8929231028125190284868812013568 12414172497637595656013\
    073088512 825822496574142000003551330304 7212170438424878728203951144960 117272230200635548812\
    74630897664 25349383789038397250296017321984 23780191921573549114410594729984 1598906830357993\
    1770547727237120 -6484239956731648796321875230720 -5910168828225588066858794988912 21476185615\
    767966899903743918080 -30450112891792167550951367304912 15135620548967211973936241185200 -1236\
    7128206961491581432743591936 -23270015767390831585557536047104 -662292321951976914794682777600\
    0 15741205785977334737308760408064 -9694316547144839126671291318272 62175268322394579080481161\
    52912 5626934672106602526758878052352 -28109355795295989094936814767008 4907219722243593979484\
    1225602976 8477097955037663338212712513536"
/-- The integer numerators of row 6 of the flag certificate matrix. -/
noncomputable def matrixRow6 : List Int := integerRow% "-39899416975650442846474668924276 29551948\
    658730758045288380760064 132086615749488903025640571068160 -420750489665925113526256455471168 \
    -3404777895147320502239769919488 -21508456906735437553956986083776 708655119181002830601055966\
    671360 -89277133516092787060249303449600 -274998882912872141327066424410112 162063192150063086\
    174536363671552 -346068252253206740620789780614624 49939622618777779587288278237184 -132409749\
    98727001582772510785536 -37406002333643455322034146377728 6181893810247529818504619360256 1107\
    94780192369804391000492212224 -1356021046602068495990412804096 -621418797002584918967051511398\
    4 28909439571394541563902274043904 -81912224888042862595980839092224 -226183625063450488442621\
    42080800 -331083043092718682936086112501760 60541602510145158590387508092784 37712580179560188\
    3827845808621856 46615463742296646206667865718784 131448893113253298724106278010880 8750284510\
    0437495503622814826496 -3907165867539658514388190494720 -18185661543313389297637521358848 -389\
    88930432040794664377270319968 318002939499618632567378361188352 -33877646192820232677142013329\
    584 -392242941690436962549326477566992 -11239989646516734178845869998080"
/-- The integer numerators of row 7 of the flag certificate matrix. -/
noncomputable def matrixRow7 : List Int := integerRow% "-1588268334364857756182151954432 -10865297\
    18863719799678461542400 -14057530895364092545966496808960 53959265094599185868803195011072 142\
    3010380239561446622024957952 5422543142088777120031105351680 -8927713351609278706024930344960\
    0 14923043475138849010656751910912 34837265429041773922498350415872 -2149277779345917202897713\
    2863488 43946312455791799619156246003712 -6362838713203834406139949219840 33781205464582635479\
    93365938176 4457505577522810618848053559296 1118371834300819303816985837568 -14150465714399653\
    639864253939712 1661659846343740101627440267264 4604550825992377307622679773184 -2685117826477\
    881644948903690240 11499285452260001490764742787072 4264729139998747067701688008704 4168475906\
    4708948275886173454336 -9172865841419769912450005073920 -47398446284093066045747005227008 -591\
    7604013094301625271434870784 -16218198859068200074872914706432 -137537687570662932910368138199\
    04 2522988479316005655762842943488 2894662477362839144252649242624 571804013956813197249145418\
    5472 -41337390331027669329359413444608 2640877249602224544842816421888 50326913809711631390790\
    675070976 3045647920310102740934066176000"

/-- The contiguous group 0 of rows of integer matrix numerators. -/
noncomputable def matrixPart0 : List (List Int) := [matrixRow0, matrixRow1, matrixRow2,
    matrixRow3, matrixRow4, matrixRow5, matrixRow6, matrixRow7]

theorem matrixPartOK0 : ∀ row ∈ matrixPart0, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart0.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤ 47790066722944392289240247911490785))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The integer numerators of row 8 of the flag certificate matrix. -/
noncomputable def matrixRow8 : List Int := integerRow% "-27404175135717490453537064222720 -3383872\
    243155272679008587743232 -31998397695967879262654133436416 168950944503406945696289264762880 1\
    3655071614759957158013083582464 26934352829719987634781548445696 -2749988829128721413270664244\
    10112 34837265429041773922498350415872 122537831605816051894717765386240 -53133847303429502503\
    625345204224 132906519013240202052864747503616 -14283671249880465005449425453056 1232250580922\
    0350756261835309056 15948049665055020913428602552320 -1301275370697860064480203898880 -3509422\
    2655932144653091634937856 14721509981147239971465434497024 15512899627657955449529849348096 -1\
    027340220036718984674733457408 26834766442093305252859521007616 624133458273058561689282150400\
    0 135887177904178901241641836740608 -41099206326013983396404073070592 -13122350724938309733623\
    8587248640 -24556605587417719961122257240064 -61860001787002298100636373221376 -37172617275557\
    145341205759918080 10910666785682518234775584505856 1487758263953782128301444169728 1845568386\
    0503777211878110920704 -115917358963774529769761346158592 -4853108574220218738584961679360 174\
    917361299144439279744935002112 8575302926708294683370211770368"
/-- The integer numerators of row 9 of the flag certificate matrix. -/
noncomputable def matrixRow9 : List Int := integerRow% "-50576797640401570912497165139968 13716057\
    616482899450505673572352 50097154245122052914369292926976 -91051482134255931863349155856384 12\
    933661643381984872269678116864 12666462683954728930165596880896 162063192150063086174536363671\
    552 -21492777793459172028977132863488 -53133847303429502503625345204224 5359636115696786727764\
    2095919104 -80904982548136247048217229787136 18131858419493370296938128211968 3645726922279977\
    837982717575168 -7066098628111122857922175959040 2845526762856523441410597191680 3557579150815\
    2294685190295388160 15407502512973194323180660981760 7752775676757376974770682200064 172108725\
    15393583191087181201408 -24406316798049750611232190103552 -9859108212092172579782503956480 -72\
    063795831102027936716006883328 -2744850593964300147965116284928 101508607523172412593496456691\
    712 3891250724504520056816804036608 19335009503076016508552389591040 2045737636791634161217796\
    9381376 6957665252404898838938904428544 -10924689407026131864025229688832 -4443962648775746512\
    782970847232 84828387812432989630978173435904 -22909454951643206911939227680768 -7072541814208\
    1459221057448706048 1867790996401402536987281326080"
/-- The integer numerators of row 10 of the flag certificate matrix. -/
noncomputable def matrixRow10 : List Int := integerRow% "25577883056744324297949585150432 -1513253\
    7697628111686214206095360 -68521999763156507443197052396848 204932736940052621999839782615264 \
    -195359377829619663174836944896 7587320850572098570344893665728 -34606825225320674062078978061\
    4624 43946312455791799619156246003712 132906519013240202052864747503616 -809049825481362470482\
    17229787136 170637994985548203318984285098592 -27767895155030934926474713497600 65839854120586\
    10117400110039040 21016395106815599648835121446912 -4683913602264034191919829483520 -592790368\
    96466253264492806799360 -2157081851813832711198725898240 1121967607672721287705264128000 -1514\
    7908866024871412455675265024 43703620142652438060735148326912 1495959546795712745540699337432\
    0 158245819236162630518849157464064 -24027588059231250210291759103920 -19149707207012572753192\
    0351961904 -19992659722032077153801462611968 -58275231797514715537598299766784 -45179920757410\
    792855848546729984 566120723161821035654195183616 12374320614680115065836303024128 19708160838\
    700582496047642690848 -161129623130351016016841325674496 22271823252467661247990509454560 1820\
    02345304015606050240111471920 4390932054495673953279232966656"
/-- The integer numerators of row 11 of the flag certificate matrix. -/
noncomputable def matrixRow11 : List Int := integerRow% "-25560561104136834685349578932224 5391403\
    596347979160338122670080 22082980811863069140271006482432 -27367559278609902634023323172864 65\
    61126091349758489109265907712 8929231028125190284868812013568 4993962261877777958728827823718\
    4 -6362838713203834406139949219840 -14283671249880465005449425453056 1813185841949337029693812\
    8211968 -27767895155030934926474713497600 12569877097672457493611523604480 4630739228314421161\
    22333151232 -7246770253415059944865777319936 4282968462491905818416029630464 18958852112793861\
    139347556794368 9485132441190291346007540105216 6558625525656971383838068441088 67429634777517\
    20883105946402816 -14221828193619096741032654536704 -10008074080370302340805978750976 -1529122\
    4125923253440468595245056 -10399479284070782276239743778816 44252770525933809834746374520832 -\
    3944374679906825973890881159168 -4469871879720943671887657959424 10523167349205192762847947390\
    976 4835363895451064465972088799232 -9435828350921472325822267260928 -291204559447085446623326\
    2145536 35903300623043984712668148662272 -17522847907283863651264067796992 -443359934369147416\
    6525246570496 2740911513196884701611569446912"
/-- The integer numerators of row 12 of the flag certificate matrix. -/
noncomputable def matrixRow12 : List Int := integerRow% "-27024455875477014340902626263040 5202393\
    893213089617746818236416 9399264860400387478613340979200 11348493297986291315909987401728 8210\
    038159219656885476586946560 12414172497637595656013073088512 -1324097499872700158277251078553\
    6 3378120546458263547993365938176 12322505809220350756261835309056 364572692227997783798271757\
    5168 6583985412058610117400110039040 463073922831442116122333151232 67058345559849636736836399\
    26784 2957249930391117401604763942912 1709516475687361167770278428672 793681785126287059430680\
    821760 8536396641421098656629262385152 9306357448489727748211845627904 64376375831119394620306\
    40021504 979201651965025076691653885952 1115621268641656751223291772928 8053394976911024192171\
    005706240 -9559484746907082642674996477952 -1395076724961860763612809789440 -31866270186255651\
    61595468775424 -6014040149516232214402006253568 -5906526934876155167426815721472 5990314529383\
    130224798352801792 -1236766201144561671763337936896 3760045070999285892593710268416 -406439801\
    7754597563017094758400 -7640254219907967292279336468480 15797208576620493477704642854912 34780\
    59265241024673933948878848"
/-- The integer numerators of row 13 of the flag certificate matrix. -/
noncomputable def matrixRow13 : List Int := integerRow% "2144036446014177265500324626432 -15056218\
    66766934066560858324992 -9656592649364300897251712040960 22709862121757366288852956741632 4049\
    90856474633260049482383360 825822496574142000003551330304 -37406002333643455322034146377728 44\
    57505577522810618848053559296 15948049665055020913428602552320 -706609862811112285792217595904\
    0 21016395106815599648835121446912 -7246770253415059944865777319936 29572499303911174016047639\
    42912 11880706366767024199241352347648 -4230703368077825162139549040640 -153138102529860625206\
    59176587264 -1464687000085796583356476948480 -1172485065974972333537835876352 -675891939950780\
    315577524158464 9492337479870569807738503692288 7302165355312365002035315081216 12340132268355\
    160325647386017792 2560107350019532110112179093504 -29518838568267033661970493472768 473338326\
    890912549757180182528 1396949806248773752669043949568 -8746857648448051580777011347456 5439461\
    25769220691136807436288 5653330326095222081672762621952 4951772964778276562437603852288 -24538\
    514581134958625504804995072 7985051063802710277055821381632 8185657081740033774705191157760 -6\
    67965570752797642094372978688"
/-- The integer numerators of row 14 of the flag certificate matrix. -/
noncomputable def matrixRow14 : List Int := integerRow% "-15142565426764575078206194843648 3450143\
    970505731406481068130304 9023183794991630495631041101824 -2802348989354745358734021623808 3735\
    123047008547174459933458432 7212170438424878728203951144960 6181893810247529818504619360256 11\
    18371834300819303816985837568 -1301275370697860064480203898880 284552676285652344141059719168\
    0 -4683913602264034191919829483520 4282968462491905818416029630464 170951647568736116777027842\
    8672 -4230703368077825162139549040640 6489306966508350224117373337600 685536603972969225980034\
    5214976 5211636970249385732190505009152 7775600289755180417821765009408 3127313232132123103023\
    700377600 -4145920788359502174293548072960 -3941152247110803868985902235648 208938510644741162\
    8567229890560 -6911020309192498138310961528832 12532741551180252270777470025728 -2446018487430\
    589932159115460608 -6258488585150459758278755745792 600962697129062817327359197184 35242018499\
    01702420252535554048 -4053680801639846854828998262784 -1332560246566036968315396554752 8122841\
    100640435609550771453952 -8731202584868323189286380765184 9229513735434672240202908434432 2132\
    553346004559465831209107456"
/-- The integer numerators of row 15 of the flag certificate matrix. -/
noncomputable def matrixRow15 : List Int := integerRow% "-40874591125715463043329871052800 1053011\
    6574943440149508930928640 40353574074299130300734971576320 -61713506030853017403307459608576 9\
    473551490911061599833028558848 11727223020063554881274630897664 110794780192369804391000492212\
    224 -14150465714399653639864253939712 -35094222655932144653091634937856 3557579150815229468519\
    0295388160 -59279036896466253264492806799360 18958852112793861139347556794368 7936817851262870\
    59430680821760 -15313810252986062520659176587264 6855366039729692259800345214976 3833216152913\
    1968813761541701632 13919484954108016176046299676672 9169619220860287771229779132416 116904694\
    68973385793203030982656 -24475824109805795628587589566464 -15298883355676336063388827254784 -4\
    1034202917059158075368829616128 -13199179889903397030339679354880 8521643099009736740385359029\
    8624 -2428259897895792010688859209728 -140798513608108066344664039424 191880618781525626321541\
    42474240 6698521100679655624530093670400 -14778256294497740862414355693568 -626841608867299554\
    4055905517568 69888171972501618911786385276928 -27471564624251866357644199460864 -270121599663\
    83795855944807612416 3795300008648409525979692662784"

/-- The contiguous group 8 of rows of integer matrix numerators. -/
noncomputable def matrixPart8 : List (List Int) := [matrixRow8, matrixRow9, matrixRow10,
    matrixRow11, matrixRow12, matrixRow13, matrixRow14, matrixRow15]

theorem matrixPartOK8 : ∀ row ∈ matrixPart8, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart8.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤ 47790066722944392289240247911490785))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The integer numerators of row 16 of the flag certificate matrix. -/
noncomputable def matrixRow16 : List Int := integerRow% "-57387935736180635347631067889664 1052684\
    0472927209648962710536192 27116383432875484932920196464640 7543388961630429810028091277312 174\
    21861479449528466784525484032 25349383789038397250296017321984 -135602104660206849599041280409\
    6 1661659846343740101627440267264 14721509981147239971465434497024 154075025129731943231806609\
    81760 -2157081851813832711198725898240 9485132441190291346007540105216 85363966414210986566292\
    62385152 -1464687000085796583356476948480 5211636970249385732190505009152 13919484954108016176\
    046299676672 22882613032590094078875155824640 17008501115524824753433523257344 134150373023554\
    78524471206215680 -8148337737259332292474266714112 -6649897400045733754973177511936 8950015581\
    506044520950308798464 -23669901491973912402348709249024 21527875851035401978704155377664 -9772\
    682432688788896636569911296 -16355805352482927169054508580864 -176568206795063935452300129075\
    2 12460041178271838617044917420032 -8553234782111751029749805219840 46631177830600263611012549\
    18144 13881934592968716703061763948544 -22967498191282227580796019933184 306638332534153436446\
    16102510592 6387320081899477050496959643648"
/-- The integer numerators of row 17 of the flag certificate matrix. -/
noncomputable def matrixRow17 : List Int := integerRow% "-51886837978862431168649656008704 1039213\
    0939391373470832202350592 22772987857847514877035357929472 9489796546426219640204210208768 146\
    01191149895779728188204122112 23780191921573549114410594729984 -621418797002584918967051511398\
    4 4604550825992377307622679773184 15512899627657955449529849348096 775277567675737697477068220\
    0064 1121967607672721287705264128000 6558625525656971383838068441088 9306357448489727748211845\
    627904 -1172485065974972333537835876352 7775600289755180417821765009408 9169619220860287771229\
    779132416 17008501115524824753433523257344 20887904178924062816772852547584 118847461243653808\
    68806927187968 -4638065593912600175955027165184 -3401458684114673848675909763072 1241659627937\
    0408396567227662336 -21145872403646080686601353035776 15677832463852112415506493865984 -742777\
    1478079885397608412217344 -15231161325546334444499178094592 -5812121741355450469970845106176 1\
    1691058414564944536459181817856 -6733923009026269291455484788736 29597116991411147229968036003\
    84 5935642377774228492237397819392 -21649368963223749141457084088320 3130348394946437829409002\
    5926656 6156956935764987434182301974528"
/-- The integer numerators of row 18 of the flag certificate matrix. -/
noncomputable def matrixRow18 : List Int := integerRow% "-40429959562704455433834612129792 8276882\
    583505683736030118674432 23113503666855171809127633518592 -12453958493918048137373892476928 11\
    602932386478584622200859394048 15989068303579931770547727237120 289094395713945415639022740439\
    04 -2685117826477881644948903690240 -1027340220036718984674733457408 1721087251539358319108718\
    1201408 -15147908866024871412455675265024 6742963477751720883105946402816 64376375831119394620\
    30640021504 -675891939950780315577524158464 3127313232132123103023700377600 116904694689733857\
    93203030982656 13415037302355478524471206215680 11884746124365380868806927187968 1114401497817\
    5525703936991297536 -6991751882569011270651457044480 -3104810995190490378131839385600 -8864726\
    980822763002678294347776 -11895286058618451492548873551872 27670132856969087337336596856832 -3\
    229493123706450219917046185984 -3309658481653741450083291889664 63274364698446045798827085004\
    8 7859225856518026555654674579456 -5272100935147631759633651073024 185315578794026830454412070\
    0928 19811347441383495008849796005888 -15577777661866149750334881267712 1133847594036655339481\
    056935936 3486106630933135502203347271680"
/-- The integer numerators of row 19 of the flag certificate matrix. -/
noncomputable def matrixRow19 : List Int := integerRow% "23262133298006642482616056414208 -5344565\
    351610083358097813798912 -26489033198989633712467614892032 47110739571590830658945594425344 -5\
    549417569961065147750911311872 -6484239956731648796321875230720 -81912224888042862595980839092\
    224 11499285452260001490764742787072 26834766442093305252859521007616 -24406316798049750611232\
    190103552 43703620142652438060735148326912 -14221828193619096741032654536704 97920165196502507\
    6691653885952 9492337479870569807738503692288 -4145920788359502174293548072960 -24475824109805\
    795628587589566464 -8148337737259332292474266714112 -4638065593912600175955027165184 -69917518\
    82569011270651457044480 19226466336814763103224445534208 12259099646898459011823517564928 2914\
    0212612151777439789535461376 6776740743740218180065623539712 -6153466150475897665146267159756\
    8 2091942681460268788745425125376 -908968109488740562559806996480 -159244734652821893381813572\
    73088 -3754719856503707604831862521856 10304499906991727535412215808000 5448711396447953341826\
    967011328 -50526345127154276058373126356992 18564868368882318571533729005568 21721261474846963\
    156106954670080 -1554874226201131465594816692224"
/-- The integer numerators of row 20 of the flag certificate matrix. -/
noncomputable def matrixRow20 : List Int := integerRow% "14303471264974925628520512276184 -1752763\
    626379402570402543697920 -13247414750099028643275968748912 12682549175293277083968621929472 -4\
    389334424048461405827513712640 -5910168828225588066858794988912 -22618362506345048844262142080\
    800 4264729139998747067701688008704 6241334582730585616892821504000 -9859108212092172579782503\
    956480 14959595467957127455406993374320 -10008074080370302340805978750976 11156212686416567512\
    23291772928 7302165355312365002035315081216 -3941152247110803868985902235648 -1529888335567633\
    6063388827254784 -6649897400045733754973177511936 -3401458684114673848675909763072 -3104810995\
    190490378131839385600 12259099646898459011823517564928 10975468746824129688616801079040 209275\
    8641212041177575301578752 10413844207154557550019211432464 -29425466017863197322752565118320 5\
    497736371418483017520821305344 9910578907329566345596132917248 -982192899425112583598039996825\
    6 -2677612922855870122280909537280 8969583850774019957288863793152 292967243483291458200705959\
    7184 -24475486421950622840699003863040 14155853084715067158279649417120 -972805174988613011016\
    7043452896 -2001218716217993630411219009536"
/-- The integer numerators of row 21 of the flag certificate matrix. -/
noncomputable def matrixRow21 : List Int := integerRow% "-4758018527147776661368499863552 -1037323\
    5070719326255107478126592 -48948467195755469109399486726144 198484754784551057263848088141824 \
    8133016234786418649746622119936 21476185615767966899903743918080 -3310830430927186829360861125\
    01760 41684759064708948275886173454336 135887177904178901241641836740608 -72063795831102027936\
    716006883328 158245819236162630518849157464064 -15291224125923253440468595245056 8053394976911\
    024192171005706240 12340132268355160325647386017792 2089385106447411628567229890560 -410342029\
    17059158075368829616128 8950015581506044520950308798464 12416596279370408396567227662336 -8864\
    726980822763002678294347776 29140212612151777439789535461376 2092758641212041177575301578752 1\
    65933307138854605277958774980608 -43253156426751182375379911311360 -15759666620738450731048358\
    0125184 -29049808025626428113716305199104 -76295331693750745334805203779584 -37559371651798128\
    407105037664256 7389574280146760231320876482560 414362031338307811931699806208 167534105193873\
    60722473164210176 -136878758027751070287556692148224 -1175588607192432520005190418432 20951031\
    8797289816402832654336000 8555697599152501171695256600576"
/-- The integer numerators of row 22 of the flag certificate matrix. -/
noncomputable def matrixRow22 : List Int := integerRow% "61795027518175515813535827517152 -9304299\
    242912293011632219488256 -21442543575052437264297791208288 -43946449691435284990009944442512 -\
    19268178190821488567496262811648 -30450112891792167550951367304912 605416025101451585903875080\
    92784 -9172865841419769912450005073920 -41099206326013983396404073070592 -27448505939643001479\
    65116284928 -24027588059231250210291759103920 -10399479284070782276239743778816 -9559484746907\
    082642674996477952 2560107350019532110112179093504 -6911020309192498138310961528832 -131991798\
    89903397030339679354880 -23669901491973912402348709249024 -21145872403646080686601353035776 -1\
    1895286058618451492548873551872 6776740743740218180065623539712 104138442071545575500192114324\
    64 -43253156426751182375379911311360 39139340983292034832562616017584 -29844285683337310449329\
    21515440 17790490881427865259176762540032 37948513819681403484755101483008 5325959525847614136\
    721743020032 -14447346080336020781392682024960 13533243420862510807869395304448 -6046489111865\
    526663158762319344 3237876990522317792433303191552 31155045581020200688677090846144 -815570563\
    34505672916657128662624 -9440471036871925325324781355008"
/-- The integer numerators of row 23 of the flag certificate matrix. -/
noncomputable def matrixRow23 : List Int := integerRow% "-79815710804465123333496111398432 2523889\
    2449475216430646696083456 101718317749907534717429462714640 -21755240904019120470987728967052\
    8 15609984431215333486318164377600 15135620548967211973936241185200 37712580179560188382784580\
    8621856 -47398446284093066045747005227008 -131223507249383097336238587248640 10150860752317241\
    2593496456691712 -191497072070125727531920351961904 44252770525933809834746374520832 -13950767\
    24961860763612809789440 -29518838568267033661970493472768 12532741551180252270777470025728 852\
    16430990097367403853590298624 21527875851035401978704155377664 1567783246385211241550649386598\
    4 27670132856969087337336596856832 -61534661504758976651462671597568 -294254660178631973227525\
    65118320 -157596666207384507310483580125184 -2984428568333731044932921515440 24123549239433749\
    0709916199102368 9104504625261246093383388102656 38334264819028579721818952171520 536116174608\
    46242057453901447168 10583030158992003222579456245760 -27899111120000444161042310758400 -20649\
    395443353438334219625635888 198327235164158502920854167355392 -5429390367055779660657641171977\
    6 -154340491413007627177105713076272 2211766716316927773500394962944"

/-- The contiguous group 16 of rows of integer matrix numerators. -/
noncomputable def matrixPart16 : List (List Int) := [matrixRow16, matrixRow17, matrixRow18,
    matrixRow19, matrixRow20, matrixRow21, matrixRow22, matrixRow23]

theorem matrixPartOK16 : ∀ row ∈ matrixPart16, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart16.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤ 47790066722944392289240247911490785))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The integer numerators of row 24 of the flag certificate matrix. -/
noncomputable def matrixRow24 : List Int := integerRow% "21604781582097651218252547751936 -1791932\
    224812662369774899036160 -4137869911697318718162182602752 -30308244546131968593323492376576 -7\
    619759780617319765375488884736 -12367128206961491581432743591936 46615463742296646206667865718\
    784 -5917604013094301625271434870784 -24556605587417719961122257240064 38912507245045200568168\
    04036608 -19992659722032077153801462611968 -3944374679906825973890881159168 -31866270186255651\
    61595468775424 473338326890912549757180182528 -2446018487430589932159115460608 -24282598978957\
    92010688859209728 -9772682432688788896636569911296 -7427771478079885397608412217344 -322949312\
    3706450219917046185984 2091942681460268788745425125376 5497736371418483017520821305344 -290498\
    08025626428113716305199104 17790490881427865259176762540032 9104504625261246093383388102656 98\
    31625376043593105281701117952 20666409759227348515107224158208 278342937910046524025974082764\
    8 -5636547042341607708429821935616 5640303170866331792773885198336 -32106227459367392192063351\
    02976 9507497388228120393122557460480 11973159114526524507579771518976 -4681263999698314517125\
    6537513984 -4046362821839578258467071197184"
/-- The integer numerators of row 25 of the flag certificate matrix. -/
noncomputable def matrixRow25 : List Int := integerRow% "34539055415398995385535837503488 -9988884\
    67067800912097485783040 1490651821192210232109025984512 -82423782069201381621623232135168 -131\
    92516406271225090332371714048 -23270015767390831585557536047104 131448893113253298724106278010\
    880 -16218198859068200074872914706432 -61860001787002298100636373221376 1933500950307601650855\
    2389591040 -58275231797514715537598299766784 -4469871879720943671887657959424 -601404014951623\
    2214402006253568 1396949806248773752669043949568 -6258488585150459758278755745792 -14079851360\
    8108066344664039424 -16355805352482927169054508580864 -15231161325546334444499178094592 -33096\
    58481653741450083291889664 -908968109488740562559806996480 9910578907329566345596132917248 -76\
    295331693750745334805203779584 37948513819681403484755101483008 383342648190285797218189521715\
    20 20666409759227348515107224158208 49442537235421082811319508271104 9884959193125536467524083\
    777536 -9721153175003545514821336170496 11034354676744049405049421430784 -65253713664063517995\
    06945703936 36126158159241179586969032720384 21485500214197290426992519282688 -115191769256780\
    790567544054349824 -8010882941982893100450860498944"
/-- The integer numerators of row 26 of the flag certificate matrix. -/
noncomputable def matrixRow26 : List Int := integerRow% "5182196068401527663435565760512 -43678621\
    820883822611108200448 14176512771284843355134597529600 -53664451625610365227392967901184 -2387\
    674809956931208580910022656 -6622923219519769147946827776000 87502845100437495503622814826496 \
    -13753768757066293291036813819904 -37172617275557145341205759918080 20457376367916341612177969\
    381376 -45179920757410792855848546729984 10523167349205192762847947390976 -5906526934876155167\
    426815721472 -8746857648448051580777011347456 600962697129062817327359197184 19188061878152562\
    632154142474240 -1765682067950639354523001290752 -5812121741355450469970845106176 632743646984\
    460457988270850048 -15924473465282189338181357273088 -9821928994251125835980399968256 -3755937\
    1651798128407105037664256 5325959525847614136721743020032 53611617460846242057453901447168 278\
    3429379100465240259740827648 9884959193125536467524083777536 19018496474734739909155221405696 \
    -2994804611525781426970122256384 -6744818311672405668366789902336 -729764921262843773707722791\
    3216 47862973027131158980512268156928 -6543538136030232587810690301952 -4085149399411581719732\
    5869121536 -1851172698690715749342840356864"
/-- The integer numerators of row 27 of the flag certificate matrix. -/
noncomputable def matrixRow27 : List Int := integerRow% "-35134171230680965190203958362112 6920153\
    497792260503615439896576 15554017036217265157573680562176 6573132271542801982506280157184 9507\
    915750841485235280601415680 15741205785977334737308760408064 -3907165867539658514388190494720 \
    2522988479316005655762842943488 10910666785682518234775584505856 69576652524048988389389044285\
    44 566120723161821035654195183616 4835363895451064465972088799232 5990314529383130224798352801\
    792 543946125769220691136807436288 3524201849901702420252535554048 669852110067965562453009367\
    0400 12460041178271838617044917420032 11691058414564944536459181817856 78592258565180265556546\
    74579456 -3754719856503707604831862521856 -2677612922855870122280909537280 7389574280146760231\
    320876482560 -14447346080336020781392682024960 10583030158992003222579456245760 -5636547042341\
    607708429821935616 -9721153175003545514821336170496 -2994804611525781426970122256384 869509239\
    8731559828780096684032 -4479885586925181822732729319424 2860995132139200370378453024768 515854\
    2284658063037696602800128 -14064207611648339051061006303232 20172586448994629527973618778112 4\
    436855612714324950620317941760"
/-- The integer numerators of row 28 of the flag certificate matrix. -/
noncomputable def matrixRow28 : List Int := integerRow% "23432390594933644179593653911552 -4203772\
    167746058502640748199936 -16044818894316746836802191491072 8465011096472911172506056916992 -67\
    95682567289466153618638897152 -9694316547144839126671291318272 -181856615433133892976375213588\
    48 2894662477362839144252649242624 1487758263953782128301444169728 -10924689407026131864025229\
    688832 12374320614680115065836303024128 -9435828350921472325822267260928 -12367662011445616717\
    63337936896 5653330326095222081672762621952 -4053680801639846854828998262784 -1477825629449774\
    0862414355693568 -8553234782111751029749805219840 -6733923009026269291455484788736 -5272100935\
    147631759633651073024 10304499906991727535412215808000 8969583850774019957288863793152 4143620\
    31338307811931699806208 13533243420862510807869395304448 -27899111120000444161042310758400 564\
    0303170866331792773885198336 11034354676744049405049421430784 -674481831167240566836678990233\
    6 -4479885586925181822732729319424 9341250827676814554460344811520 156355637908852750947127079\
    7312 -22176760067805667663946469867520 16390054762458263265969891704832 -139450285784296580068\
    57149579264 -3147612368223350357474532130816"
/-- The integer numerators of row 29 of the flag certificate matrix. -/
noncomputable def matrixRow29 : List Int := integerRow% "-10659400015234715556663566054692 1072908\
    941863207844813008273408 -2210419343978124017064506932752 25202150816487304176933078110448 424\
    1854744571265488027796897792 6217526832239457908048116152912 -3898893043204079466437727031996\
    8 5718040139568131972491454185472 18455683860503777211878110920704 -44439626487757465127829708\
    47232 19708160838700582496047642690848 -2912045594470854466233262145536 3760045070999285892593\
    710268416 4951772964778276562437603852288 -1332560246566036968315396554752 -626841608867299554\
    4055905517568 4663117783060026361101254918144 2959711699141114722996803600384 1853155787940268\
    304544120700928 5448711396447953341826967011328 2929672434832914582007059597184 16753410519387\
    360722473164210176 -6046489111865526663158762319344 -20649395443353438334219625635888 -3210622\
    745936739219206335102976 -6525371366406351799506945703936 -7297649212628437737077227913216 286\
    0995132139200370378453024768 1563556379088527509471270797312 4973219171120460024902615882976 -\
    17762066470737170455133952147456 62943764008425594737535794768 2165369440056232342403720209312\
    0 1762313006305751359074546483200"
/-- The integer numerators of row 30 of the flag certificate matrix. -/
noncomputable def matrixRow30 : List Int := integerRow% "-51928858827924426866609642012672 1801780\
    4842520264161466240729088 79113818598226269425170378653696 -185089452996898172551575996727296 \
    9364345703494812441101278904320 5626934672106602526758878052352 318002939499618632567378361188\
    352 -41337390331027669329359413444608 -115917358963774529769761346158592 848283878124329896309\
    78173435904 -161129623130351016016841325674496 35903300623043984712668148662272 -4064398017754\
    597563017094758400 -24538514581134958625504804995072 8122841100640435609550771453952 698881719\
    72501618911786385276928 13881934592968716703061763948544 5935642377774228492237397819392 19811\
    347441383495008849796005888 -50526345127154276058373126356992 -2447548642195062284069900386304\
    0 -136878758027751070287556692148224 3237876990522317792433303191552 1983272351641585029208541\
    67355392 9507497388228120393122557460480 36126158159241179586969032720384 47862973027131158980\
    512268156928 5158542284658063037696602800128 -22176760067805667663946469867520 -17762066470737\
    170455133952147456 166628207993966089784049400807424 -38929310318060700347376099917824 -138781\
    280203043883407201028538368 327914653226541273597907828736"
/-- The integer numerators of row 31 of the flag certificate matrix. -/
noncomputable def matrixRow31 : List Int := integerRow% "66965155813137217761890472007828 -1303909\
    2303221264641847942184960 -39021363411479060017263754504608 12624129607978924127105823569760 -\
    18688415594939408840968984592384 -28109355795295989094936814767008 -33877646192820232677142013\
    329584 2640877249602224544842816421888 -4853108574220218738584961679360 -229094549516432069119\
    39227680768 22271823252467661247990509454560 -17522847907283863651264067796992 -76402542199079\
    67292279336468480 7985051063802710277055821381632 -8731202584868323189286380765184 -2747156462\
    4251866357644199460864 -22967498191282227580796019933184 -21649368963223749141457084088320 -15\
    577777661866149750334881267712 18564868368882318571533729005568 141558530847150671582796494171\
    20 -1175588607192432520005190418432 31155045581020200688677090846144 -542939036705577966065764\
    11719776 11973159114526524507579771518976 21485500214197290426992519282688 -654353813603023258\
    7810690301952 -14064207611648339051061006303232 16390054762458263265969891704832 6294376400842\
    5594737535794768 -38929310318060700347376099917824 36901834919613673168434058072608 -313927467\
    74753655394128812134656 -7929279155215192309923435249664"

/-- The contiguous group 24 of rows of integer matrix numerators. -/
noncomputable def matrixPart24 : List (List Int) := [matrixRow24, matrixRow25, matrixRow26,
    matrixRow27, matrixRow28, matrixRow29, matrixRow30, matrixRow31]

theorem matrixPartOK24 : ∀ row ∈ matrixPart24, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart24.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤ 47790066722944392289240247911490785))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The integer numerators of row 32 of the flag certificate matrix. -/
noncomputable def matrixRow32 : List Int := integerRow% "-59747591999700597679945045628060 -259081\
    3435838347015970545991680 -30041443738613727431403631118880 241888350293620844032436802080496 \
    25601109243432770806436537040896 49072197222435939794841225602976 -392242941690436962549326477\
    566992 50326913809711631390790675070976 174917361299144439279744935002112 -7072541814208145922\
    1057448706048 182002345304015606050240111471920 -4433599343691474166525246570496 1579720857662\
    0493477704642854912 8185657081740033774705191157760 9229513735434672240202908434432 -270121599\
    66383795855944807612416 30663833253415343644616102510592 31303483949464378294090025926656 1133\
    847594036655339481056935936 21721261474846963156106954670080 -9728051749886130110167043452896 \
    209510318797289816402832654336000 -81557056334505672916657128662624 -1543404914130076271771057\
    13076272 -46812639996983145171256537513984 -115191769256780790567544054349824 -408514939941158\
    17197325869121536 20172586448994629527973618778112 -13945028578429658006857149579264 216536944\
    00562323424037202093120 -138781280203043883407201028538368 -31392746774753655394128812134656 2\
    91640990306306353306649555867488 17457357032225323427837692084224"
/-- The integer numerators of row 33 of the flag certificate matrix. -/
noncomputable def matrixRow33 : List Int := integerRow% "-18207703614795810168035589750784 3683989\
    200994601293864174092288 7126650626864880095679102320640 8937895663278604136022112468992 51078\
    07438489674821050822557696 8477097955037663338212712513536 -11239989646516734178845869998080 3\
    045647920310102740934066176000 8575302926708294683370211770368 186779099640140253698728132608\
    0 4390932054495673953279232966656 2740911513196884701611569446912 3478059265241024673933948878\
    848 -667965570752797642094372978688 2132553346004559465831209107456 37953000086484095259796926\
    62784 6387320081899477050496959643648 6156956935764987434182301974528 348610663093313550220334\
    7271680 -1554874226201131465594816692224 -2001218716217993630411219009536 85556975991525011716\
    95256600576 -9440471036871925325324781355008 2211766716316927773500394962944 -4046362821839578\
    258467071197184 -8010882941982893100450860498944 -1851172698690715749342840356864 443685561271\
    4324950620317941760 -3147612368223350357474532130816 1762313006305751359074546483200 327914653\
    226541273597907828736 -7929279155215192309923435249664 17457357032225323427837692084224 391662\
    7429409151531073159561216"

/-- The contiguous group 32 of rows of integer matrix numerators. -/
noncomputable def matrixPart32 : List (List Int) := [matrixRow32, matrixRow33]

theorem matrixPartOK32 : ∀ row ∈ matrixPart32, row.length = 34 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart32.all (fun row => decide (row.length = 34) &&
      row.all (fun d => decide (d.natAbs ≤ 47790066722944392289240247911490785))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block005
end

section
namespace EN.Certificate.ReplaySquareRows.Block005


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0, matrixPart8,
    matrixPart16, matrixPart24, matrixPart32]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

theorem matrixCheck :
    packRow (95580133445888784578480495822981571 ^ 34) (matrixRows.map (packRow
      95580133445888784578480495822981571)) =
      packSparseMatrix block 95580133445888784578480495822981571 34
        324518553658426726783156020576256 := by
  decide +kernel

theorem checkedNumerators : matrixRows = List.ofFn (fun i : Fin 34 =>
    List.ofFn fun j : Fin 34 => replaySquareNumerator block 324518553658426726783156020576256
      i.val j.val) := by
  refine packedSparseMatrix_sound block 34 324518553658426726783156020576256 matrixRows (by
    decide +kernel) ?_ ?_
  · intro row hr
    have checks : ∀ l ∈ matrixParts, ∀ z ∈ l, z.length = 34 ∧
        ∀ d ∈ z, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
      intro l hl
      simp only [matrixParts, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact matrixPartOK0
      · exact matrixPartOK8
      · exact matrixPartOK16
      · exact matrixPartOK24
      · exact matrixPartOK32
    obtain ⟨part, hpart, hrow⟩ := List.mem_flatten.mp hr
    exact checks part hpart row hrow
  · rw [baseOK]
    exact matrixCheck

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 34) : ℚ :=
  (((matrixRows[i.val]?.getD [])[j.val]?.getD 0 : Int) : ℚ) / 324518553658426726783156020576256

theorem matrixQ_eq (i j : Fin 34) : matrixQ i j = replaySquareCoefficient block i.val j.val := by
  have hr : matrixRows[i.val]?.getD [] =
      List.ofFn (fun h : Fin 34 => replaySquareNumerator block 324518553658426726783156020576256
        i.val h.val) := by
    rw [checkedNumerators, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  exact replaySquareCoefficient_of_row block 34 324518553658426726783156020576256 i.val _ hr
    denOK (by decide) j


end EN.Certificate.ReplaySquareRows.Block005
end
end
end

/- EN.Certificate.ReplaySquareRows.Block006Matrix -/
section
section
section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The nonzero integer entries of vector 0 in group 0 of the square decomposition. -/
noncomputable def vector0Entry0 : Array (Nat × Int) :=
  sparseVector% "0 3861802401700743;1 -163485514\
    2031360;2 -1812424392364404;3 64274699210904;4 -2115194620739584;5 -2303136291654744;6 6845038\
    5102372;7 -1578668916736000;8 -1913924937056256;9 314393485115392;10 -503932270936064;11 -4278\
    70279172096;12 798789828870144;13 -288086810427392;14 322552580800512;15 -2085719602364416;16 \
    110650383041184;17 515968592738424;18 542239189603272;19 -1007480568042708;20 -516053742387200;\
    21 1013323176869888;22 1172494664859648"

/-- The nonzero integer entries of vector 1 in group 0 of the square decomposition. -/
noncomputable def vector0Entry1 : Array (Nat × Int) :=
  sparseVector% "0 -750202650224991;1 5476094039\
    81824;2 535906452972072;3 3053893827348;4 240165444386816;5 261010263690540;6 -16161398224608;\
    7 125062199902208;8 -45807168389120;9 109186390163456;10 292114684444672;11 -305540483776512;1\
    2 425680919592960;13 -126282507485184;14 -569367171432448;15 1232591457878016;16 1169216795150\
    76;17 -690487071968484;18 338004476007984;19 190752167058276;20 491065622659072;21 -4615744981\
    56544;22 -632324949540864"

/-- The nonzero integer entries of vector 2 in group 0 of the square decomposition. -/
noncomputable def vector0Entry2 : Array (Nat × Int) :=
  sparseVector% "0 -1149944213691621;1 344376114\
    937856;2 419350549197216;3 -23206290349788;4 751293396156416;5 871348474273368;6 -644442018019\
    80;7 149604179902464;8 836875719802880;9 260354206597120;10 9722195345408;11 1020054732800;12 \
    -527679950422016;13 124285616128;14 -408910682914816;15 738150259359744;16 -49645526789520;17 \
    -413526536414412;18 -198522407112888;19 590888713480560;20 234713520275456;21 -489200533110784;\
    22 -372726388752384"

/-- The nonzero integer entries of vector 3 in group 0 of the square decomposition. -/
noncomputable def vector0Entry3 : Array (Nat × Int) :=
  sparseVector% "0 923596774341936;1 -3262220934\
    84032;2 -427966899274824;3 57045119492088;4 -558508688801792;5 -638745933747012;6 394282387721\
    04;7 -328750487044096;8 -262232181047296;9 -18023024951296;10 -500198065307648;11 -59148437395\
    8656;12 351296112558080;13 -291198245797888;14 -37107712131072;15 -375997274783744;16 20780683\
    7882064;17 -239082360118296;18 385186409565696;19 -291720620108520;20 108637439655936;21 19079\
    4526883840;22 66424085151744"

/-- The nonzero integer entries of vector 4 in group 0 of the square decomposition. -/
noncomputable def vector0Entry4 : Array (Nat × Int) :=
  sparseVector% "0 377826987863460;1 -2595032662\
    01600;2 -280582023677592;3 24299420721576;4 -115867480227840;5 -105866611035276;6 -12055183719\
    852;7 -162027104370688;8 393291765907456;9 -140171089543168;10 -378056174731264;11 54393720694\
    3744;12 -455804478029824;13 -126404377182208;14 -82780394356736;15 -7286948888576;16 998101003\
    74828;17 -68468220894120;18 -112231360496952;19 76059360813156;20 79465753346048;21 -839384249\
    13920;22 109266652364800"

/-- The nonzero integer entries of vector 5 in group 0 of the square decomposition. -/
noncomputable def vector0Entry5 : Array (Nat × Int) :=
  sparseVector% "0 -472562525241240;1 9971035013\
    1200;2 230399576279964;3 -90750700236924;4 325378937716736;5 490850272626168;6 -12387925088448\
    0;7 311307819548672;8 -251487783485440;9 -11742977458176;10 225232111534080;11 65432216141824;\
    12 -361582559232000;13 -227920224190464;14 -511398266273792;15 1290952278802432;16 -3976007977\
    40172;17 -207656514027264;18 -12986692564536;19 572834174273988;20 -80771960274944;21 -1722504\
    68712448;22 -189154117812224"

/-- The nonzero integer entries of vector 6 in group 0 of the square decomposition. -/
noncomputable def vector0Entry6 : Array (Nat × Int) :=
  sparseVector% "0 339611768897085;1 -3199554677\
    63712;2 -359354224457592;3 17392142682096;4 -4094982881280;5 -32437443218544;6 3506596716168;\
    7 -466726848299008;8 308178399002624;9 -175432234172416;10 488371335987200;11 112457276194816;\
    12 -509647261794304;13 -214952107311104;14 568641590394880;15 -696689866309632;16 350591736615\
    48;17 380293368091956;18 -288523875962016;19 -85120453283772;20 -80217372622848;21 24018128207\
    8720;22 221250408415232"

/-- The nonzero integer entries of vector 7 in group 0 of the square decomposition. -/
noncomputable def vector0Entry7 : Array (Nat × Int) :=
  sparseVector% "0 -1726935755220510;1 127267772\
    9828864;2 1317146742429336;3 6351696758316;4 366604449742848;5 377654240480244;6 5849300948618\
    4;7 652810064494592;8 -42551851614208;9 1282912636895232;10 26174067572736;11 -412292164354048;\
    12 339512332910592;13 887622369017856;14 -1144871045824512;15 439793645256704;16 144576114837\
    540;17 -912991287882708;18 344810495908236;19 379991431892172;20 145366389358592;21 -143679540\
    953088;22 -706972286451712"

/-- The nonzero integer entries of vector 8 in group 0 of the square decomposition. -/
noncomputable def vector0Entry8 : Array (Nat × Int) :=
  sparseVector% "0 228495869293278;1 29394917235\
    0976;2 402650842631856;3 -102329834126520;4 -541882601963520;5 -523183508764644;6 661211955222\
    0;7 104668353003520;8 -1102479181742080;9 684987422605312;10 -593474017558528;11 -767614540316\
    672;12 296845590921216;13 1069249825079296;14 -1109161345548288;15 1479150766391296;16 -962768\
    45541936;17 -600417957384696;18 336093430316748;19 344274054494964;20 97480456798208;21 -13510\
    0343779328;22 -344317864443904"

/-- The nonzero integer entries of vector 9 in group 0 of the square decomposition. -/
noncomputable def vector0Entry9 : Array (Nat × Int) :=
  sparseVector% "0 -859033110500091;1 9550141639\
    88480;2 929556575149020;3 -483452519004;4 -54176985907200;5 -179489197822116;6 122506906278120;\
    7 736275237699584;8 -1055383791599616;9 409383397752832;10 291688140505088;11 -13053006907965\
    44;12 1230391092445184;13 465608277753856;14 -359613316726784;15 546899929071616;16 2986608577\
    36272;17 -532295481356616;18 339643650270396;19 -123419320764624;20 188826358120448;21 4122255\
    9236096;22 -661451538694144"

/-- The nonzero integer entries of vector 10 in group 0 of the square decomposition. -/
noncomputable def vector0Entry10 : Array (Nat × Int) :=
  sparseVector% "0 -600913799522220;1 222216239\
    185920;2 247902379668216;3 -9730739452980;4 363170354954240;5 427099456003584;6 -5104590460569\
    6;7 40654818246656;8 1060806724681728;9 -179305757802496;10 -152836142792704;11 56899726737408\
    0;12 -788421509382144;13 458241335099392;14 -249021130080256;15 692150354313216;16 -3149091484\
    5324;17 -360627142413564;18 191079014068284;19 183290520402732;20 338482077630464;21 -48584401\
    6168960;22 -97235912097792"

/-- The nonzero integer entries of vector 11 in group 0 of the square decomposition. -/
noncomputable def vector0Entry11 : Array (Nat × Int) :=
  sparseVector% "0 -477369063298785;1 -10229269\
    9217920;2 40316181796800;3 -63111148389744;4 500163705569280;5 691367472180840;6 -127633363142\
    376;7 43294344085504;8 1166509896368128;9 -1090845725949952;10 -105540499800064;11 97466981338\
    3168;12 -844519687847936;13 61483799019520;14 279916440453120;15 1259725719076864;16 -33980965\
    0755768;17 92031699882384;18 -366249254583084;19 529267099927488;20 145277805658112;21 -466669\
    671546880;22 -243704497438720"

/-- The nonzero integer entries of vector 12 in group 0 of the square decomposition. -/
noncomputable def vector0Entry12 : Array (Nat × Int) :=
  sparseVector% "0 -534076689718581;1 280246616\
    06400;2 109269190483908;3 -39431845210212;4 462225991008256;5 506764155309048;6 -6118037531424;\
    7 215201483849728;8 873909612183552;9 -118422985768960;10 -133369471959040;11 -11275550798643\
    2;12 -512536969478144;13 398519009542144;14 -213362432540672;15 67125775433728;16 -11875369780\
    8360;17 -39321284441856;18 -153226823184552;19 262759440991116;20 -138539807277056;21 27916482\
    117632;22 -227983574958080"

/-- The nonzero integer entries of vector 13 in group 0 of the square decomposition. -/
noncomputable def vector0Entry13 : Array (Nat × Int) :=
  sparseVector% "0 -127315958532756;1 -17248212\
    8510976;2 -232414056682080;3 32953543493052;4 343372166332416;5 330000665446452;6 -13641636862\
    308;7 -134072772853760;8 241990805487616;9 -257915738914816;10 464202749706240;11 -24163271258\
    9312;12 -25959050772480;13 -1349357660012544;14 612822039920640;15 -476083166117888;16 6939357\
    1594596;17 270537411986832;18 -288624807693096;19 -37416251704812;20 37367826087936;21 6105457\
    0725376;22 8227009855488"

/-- The nonzero integer entries of vector 14 in group 0 of the square decomposition. -/
noncomputable def vector0Entry14 : Array (Nat × Int) :=
  sparseVector% "0 -313762465336635;1 323683767\
    812096;2 345415720795236;3 -22809392345376;4 -1225944727552;5 -25488786047088;6 29888830351380;\
    7 -49616804380672;8 -840802393653248;9 406508185583616;10 585249960493056;11 -637625476055040;\
    12 923963966357504;13 -35884451758080;14 134615817781248;15 -306578523684864;16 -415057048004\
    64;17 -136852475177916;18 87231644450256;19 73467992304768;20 -79375559032832;21 4901094555648\
    0;22 -79347373309952"

/-- The nonzero integer entries of vector 15 in group 0 of the square decomposition. -/
noncomputable def vector0Entry15 : Array (Nat × Int) :=
  sparseVector% "0 12170640070161;1 -2947410569\
    46176;2 -380177418468120;3 63696720050964;4 313774204518400;5 363434814270528;6 -8858399018414\
    4;7 254130262114304;8 610799647195136;9 -700213081669632;10 56072408662016;11 941169605345280;\
    12 -346481991090176;13 -1213590254125056;14 -68587406491648;15 107495246790656;16 -57804890879\
    700;17 67554251856936;18 170939912492364;19 -141410294455452;20 109561394495488;21 -1162416792\
    53504;22 255726916206592"

/-- Part 0 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch0 : Array (Array (Nat × Int)) := #[vector0Entry0, vector0Entry1,
    vector0Entry2, vector0Entry3, vector0Entry4, vector0Entry5, vector0Entry6, vector0Entry7,
      vector0Entry8, vector0Entry9,
    vector0Entry10, vector0Entry11, vector0Entry12, vector0Entry13, vector0Entry14, vector0Entry15]

/-- The packed integer codes for vector batch 0 in square group 0. -/
noncomputable def codePart0Batch0 : List Int := [
    (certificateNumeral% "646219016623373977638806533825814069215179453760770301804313474299957\
    0765091456720652347102673244823997506317136464560677314672758631652658760103633703243039\
    3710741329056446300401254188042376130456937926918963186645930170918511715520312908852562\
    0031766044327311167319522999711020589152026920252177719450459088126799271625938104182840\
    8526465808073151127504552954534007751374959067704477789284461459785452438334761920047988\
    8613749461643623784852673382332932739783417417789359339448771062199683426736947264944971\
    1565311525671443949517761677334759704126347096390510698141144738110628005555940988552459\
    6764403975235921534261104452175556511444862920239826134681762131457988923906841902614366\
    611767494967929639197866893871683678893647518230127820174104139487643")
    ,
    -(certificateNumeral% "34850513126013677598097449914315118163394355693869451983551084457579\
    0740328695272884597677162165607636968034739137443013960127515178373285730666877000807316\
    5291093018231863731126174047074424169136877061374205721238098684898432422864931917359520\
    0337906963336095696129050048348758446241467477086641940276764289355361195148700650669754\
    3161388575644053645372990037998425658175117604702119504589916103470679626588650126351640\
    8550400520069083364359811519477141709202141335585719696347846079520372116494292789775694\
    3593660574604829923367664108056289366183241475313479552164957237850821792881492360109073\
    8121577275231652773888847132532181073904087154958502375860293044755936459753844482988162\
    7313819882184949085090614838247401104887096343087591720805239116330851")
    ,
    -(certificateNumeral% "20542769841769742806461844685597496601912153287199354779638306787156\
    7977390904732827603025517808752855472449408390000534286098250057867714401550039007479177\
    6506739186066546586154766936743742685318294048701850717668998526483886491923081974861143\
    7408237745114805235584210704187155263790202988160835377345820586269322473347511087071485\
    1207122089466035165926214297048803768336337912106970147482504122983324461625925005985337\
    0423372357211069098221057508208249123346707149148724882803553368316645776381148815024530\
    8828577255910299113003069470937543794369148768122317477542182859452294281629244521024719\
    3526260850446461948263120065063690514952404765547854057519920177285290027039800285168821\
    1570101659136919386501162091864489447410128207503614288489314276183209")
    ,
    (certificateNumeral% "366095542038184785152773180940661529257836513600969255469166415772259\
    9871459729877852806377075347220963569550470636800816174921846438933222943038167517909930\
    4265312322701497386287922720863751408633127311882290389879119525830474970234015885957145\
    0577259005687734010787198207203455040546018078988338041445371716060935727131940677053131\
    1777353800276002998612072102587561349425925816798886708948048994952465335040452576490647\
    1387962188219690719263448559469628512597618687544837991352525384206502498437912791923916\
    9836601495510396433981303985161094498828160651494873831456105755854972165712670131024759\
    9347059412958574602705136822074000142760233864069088796613205983767555417958402265279422\
    11696215062802394718153194275207342111476067947999431944024741331756")
    ,
    (certificateNumeral% "602221833131849863189733332128625019735543519837279669551115727844952\
    7312978484712234621813942805916988361119028641727092576551532012543350733484751349423200\
    4065892988821738756452199236538936501242869637157520968702001325829030888570635544907343\
    0899259258941377672487402454635049318542541617050310815169064478156676869830383650791006\
    9435477990587895076175591387019165154686626062604461203544641169862322016500122363152344\
    8501301140636706977914651442998299020501580480708299030975149072281106901521576627931127\
    8618199968414370776342417942518390186161413147810795689946323119341080363744673700932785\
    4946211839690014641695965041244741890586969924496388641695998518398401365505860657312102\
    84228920828448428062702865528550096942782545870972967314272415212476")
    ,
    -(certificateNumeral% "10425206328551542402557384876987208510298908308159254972310538004342\
    9353922484833730959505734622786423670875192485566182574024435265569256496460813153155461\
    0450015492503218554157475718302445210740614824501446326849039034258934437724122432377812\
    4877438178265249041282268172413237599270620683234389261085727734082313011533360925048329\
    0651521631889860533184546439628852487472325805712074590827911695718120585108263905543224\
    7072529214400807353160275982472408342747122826775471733237104885530220106534294193113739\
    4634935495350874848348133212774018375759899919574303853088126861277086711236521740013876\
    8552638086819322553861724116310083679439047607938478295069137671365947317581209608453319\
    9792072250550671417607674783528717036905654220669496598397402724043584")
    ,
    (certificateNumeral% "121941895036874968170487258684122297878196261673743535671972562210949\
    4812222105056722413948274516977568042915716726180983077074514897510119699160148598563647\
    0047219386701232369783024534025360524558840955309685985469572469815889959175234678295970\
    1948800333531865633691468900062790538348816939627033520695652354652941846409186678098447\
    8027450930307199345338557010141840823983482308076382039584621011465134065822342838418208\
    1779915549043361763741281398744213438309267013388850868358356316187331184747358391037182\
    0798787729562464311375826699173209557943657002018537003179978102408754497253211775829359\
    4936417395538885890093454313195789629032419063093939471545816403126199416799940019555679\
    708087674063423217350813205388493614216546148475713955517801052670753")
    ,
    -(certificateNumeral% "38964692072649329373196101534468030024675144058406293398406535947712\
    3332159950480463254540635190124006394530830818050604843129666083270662222569361165502161\
    4239266015224948620607345977093479064795337683491598922537523674285310770431942011059700\
    7999779072910164738617755612704407378118948545168350246684351805557123381313565818002834\
    8178898915191347762149709065645832706353608095462630299293036498849743326262165151352015\
    2150275915380583854566121521675942816948836779019593859178241182844704985722730546829986\
    7808553963378816842703779066432534425203336825644509431995718452949575354887506143061391\
    5938916695914356901427854737620543538842824517916234414709864794450944357199537037140632\
    2127350592134228227828926613647796423877992854706335964945460830471046")
    ,
    -(certificateNumeral% "18977037459990018668852964239972325048004250334288422739766333525242\
    4934798700479556718799642061293141912118036575981662048730158275890690964213321847143459\
    7683606236753898154565395981339936015258389798448535235173794558206185004238292066856258\
    8446828179591443794292356793218707592006066830310757448384571851065042030632521360901804\
    9167847340096774485435273651841207264372650321660471130069607517106117086709739831847873\
    7154457928417498733455673495435649778168239164913662978115902750119023659167489445935519\
    2806973915038905813304598254424472359208837836714527657298901226129310504473201056202058\
    3915032105895280879778377828906715951622117193831013639163056599790335631063429870853264\
    3397351421390003166614487843569994152481228496465485345460599225663002")
    ,
    -(certificateNumeral% "36455821564877978529319707995696181269128230032014418027885461501141\
    5047726610476604142523978621401645882773715895768194603609693751319257204106678100487784\
    1733135408831428091773618891321212078812043696013901146809719559993480405846489077212665\
    3044572125489176352343285428182465702122599642002439020326081099055313518848560391251768\
    3717955269045561168139307553691929292385301883762169065426792109578732006633187385656378\
    8382357488086079918924764678225312882837821169304200850100378407519180636782676469103286\
    1576893473396225299640799669031857177947449409935342639534098923835904442631504671025227\
    0933712336395582490310050750661954839411219085745195763223097946405982997391501992113431\
    7723383606032768081855833428194905758999218703308970708227637456397331")
    ,
    -(certificateNumeral% "53591455363964191043592552355636022495026530126883772116946672835794\
    3031755646189384168723085518570085617610802976361988720423728742638114970368968618697610\
    8688416126644230549291899249683452755988700352778910447006569089723302468041863530645069\
    5928612095588479904793478902513991112590715115393788386452439690856482498046706303360016\
    2215181952773621559544982035431739960972293507456558569141911514616067189830516471241526\
    1133818464141296408239174936247841316701970007361784116333540710917325741767243437087509\
    4977092640461912013313227230863341942051128528591087864780367438902104774043405133672425\
    0648754145867552432406855226612537748671330433733223771554812487161984240802454355786076\
    789938298970374781597992949480448519478536491107432716157324432190304")
    ,
    -(certificateNumeral% "13431743904812984530010151092976665846280383824338050134934559678930\
    3157219272512178457026810556241408207675053460976875124654533343138885472535373608327753\
    6508237355953355706931570108788623129623687430605121160427479215605681484179360163069643\
    2403956351495103326866944280737795283877792749176656618326161680766574741296646828552754\
    9550680682629138078403801636350618847923350112149263601479667439645592989649087950107126\
    2694362880227222469200651077170857225014843703606848121947803315674492995487541432786936\
    1489984052110974671609778747540637129081769046685614801330522244440921026355694362857813\
    1749245180220779865140980449438875448788404128332120971997023834422549709913978869283867\
    9441254112116813107090521680715149254089901933342859187659567637307061")
    ,
    -(certificateNumeral% "12565287163445418205536333807726371684798498645324198562073148575879\
    5777200228991951817230286337305331792317209840951625753219944445666137218624935741930630\
    0207846531468654892462240929414618921513748610167353776271886966504871634447399403779930\
    7762318267974115001120736086579186543150660110235231984322249855202680730509706164421246\
    5273210816023924873876870848393245715166456996636941702646987781797845547243652381652954\
    1838927386468529305747804848777079059036193601451794863763633423560588129650916494543786\
    5201582181204054365000813953675494472161720340164237367073256924317599301641335534155884\
    2315532436331698803622418338781625460299320217072157654577968221488040165066287195863908\
    9016526978175158810979481644096355015768209870081304483938699440461953")
    ,
    (certificateNumeral% "453430653281536288098242160989513313837795636902685094537821792165273\
    2078866777057657353259051402183385985345167667116751720776378783860492088484221981533113\
    7133150358843246853371159215810427460089868281610142179249624647633134487118242278848230\
    4188646707536262791854142698491547037945090891174586451073230786177724883761291922670084\
    9337382619742249437936317144218261200875133661520106690029081835001333182830562999584784\
    8943793401197352202212500435292830094282792061309861627666470004450457105743222249191999\
    2895517823593847067415499137721043878159143689168383493170930004970302189138774840339016\
    2488055736698234353128860179631774954998713321826249895788100686785830211516813862525497\
    7408830491982099157157760306752653429015627421105597214532894749232")
    ,
    -(certificateNumeral% "43732208843903639543048680778912795453934707612455548566723194231935\
    9894053622498665658117488698876733780110508825868189045733727691339544762638643549697638\
    8633092188922690966877370665430769843730643897312709780650299687776997065718314222630555\
    8203270409199796547948046581619816895063617379761435054840384967531255925634387112276479\
    0078157305626866315527520508038303540177689218931580190677201462371242554965414858672257\
    4564917716021759448782620473438171211804232737157083368121006260850247497680542230888497\
    5657170698970557588656272859076762456598204185642206750606038968449767491832383300776835\
    8300956679575373216601957412836820257778863726233665465745689190081271153191913039393522\
    971686397612369181794077666997306711469524971423800905137168360795607")
    ,
    (certificateNumeral% "140943580613165138218091582603036377066303168749680100524808186047964\
    4491313017271786150021768565844290629395924138073644943657485197023228391796477964369779\
    1840566007185332927607111988006701651976941653886457309790460423852445940337186818116119\
    6374180826790008706461519737582411112025241130233685453847594494678671282038994333142135\
    5693201034160113632655773899037138958475578910508146838848976572313759995312626023380066\
    0552344910269397698776241324773186093995070647636923515654424964875997069131461648591433\
    4266792499401761254471806311742068248749777639999545879048974992813375718707176571138773\
    4247151852503169499240285398764637325597638393253511585842808332952003283152019546654417\
    953129591460485687219670996916188414081801198835544238952757039510017")]

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The nonzero integer entries of vector 16 in group 0 of the square decomposition. -/
noncomputable def vector0Entry16 : Array (Nat × Int) :=
  sparseVector% "0 581919633412398;1 -365092889\
    690112;2 -457111284875700;3 71409372663720;4 -209879214063616;5 -203847080803548;6 -3263048256\
    3588;7 188372702199808;8 -132690867126272;9 -476087461085184;10 -275683213312000;11 7035296017\
    28512;12 -163220299972608;13 -349620001570816;14 439924373323776;15 -527359170052096;16 329754\
    70285656;17 -75886917876864;18 287557078827288;19 -190965841680456;20 -105073958977536;21 3023\
    13084289024;22 343455649759232"

/-- The nonzero integer entries of vector 17 in group 0 of the square decomposition. -/
noncomputable def vector0Entry17 : Array (Nat × Int) :=
  sparseVector% "0 770785342957755;1 -531312955\
    883520;2 -609530937884232;3 32424725778900;4 -189724006285312;5 -269696654592456;6 26789950953\
    948;7 118522575323136;8 100011803148288;9 -464613455953920;10 -715169768407040;11 160774047662\
    08;12 -372497144872960;13 -151957553545216;14 398399287328768;15 -285532647063552;16 182736684\
    371976;17 291639230478564;18 -109893180309720;19 -298845970826040;20 56081535467520;21 2726418\
    3959552;22 445100345786368"

/-- The nonzero integer entries of vector 18 in group 0 of the square decomposition. -/
noncomputable def vector0Entry18 : Array (Nat × Int) :=
  sparseVector% "0 671847542772261;1 -177517709\
    230080;2 -209032759177788;3 12567108118656;4 -464820151255040;5 -473807574815484;6 -3260789487\
    228;7 -60554743906304;8 -1095524019077120;9 205328159342592;10 -96056675139584;11 -58350083506\
    1760;12 927709177839616;13 -212609471086592;14 -305853479518208;15 53647631187968;16 -18747961\
    673928;17 -81169512882900;18 236990281556208;19 -134824176879936;20 -163207415070720;21 274212\
    992319488;22 -77064598192128"

/-- The nonzero integer entries of vector 19 in group 0 of the square decomposition. -/
noncomputable def vector0Entry19 : Array (Nat × Int) :=
  sparseVector% "0 -1210503926450658;1 85308358\
    4200704;2 914288055074940;3 -29289212562792;4 324357540806656;5 338446753682856;6 176950834831\
    68;7 167758469791744;8 360225618001920;9 794713904906240;10 185128122843136;11 -77499705222758\
    4;12 -161093217419264;13 208254911119360;14 -876655438462976;15 743356833464320;16 97753670041\
    164;17 -646126072920276;18 46883003835024;19 460640394740736;20 298652161540096;21 -4371777417\
    37984;22 -510036224770048"

/-- Part 16 of the ordered sparse vectors in square group 0. -/
noncomputable def vectorPart0Batch16 : Array (Array (Nat × Int)) := #[vector0Entry16,
  vector0Entry17,
    vector0Entry18, vector0Entry19]

/-- The packed integer codes for vector batch 16 in square group 0. -/
noncomputable def codePart0Batch16 : List Int := [
    (certificateNumeral% "189295166019131361787272935984590700402366386686116190500012070420921\
    4575210912684950187478510380185887650279286896798006307577753079608628486119100913470271\
    8196862399701401633096349322658220836557746656225736543328419289187905284432086952462825\
    0609550516836884470409586524824110862662906490680334011675802510878337705884235093131198\
    6214782080326921916424745662133897664816595207760617043353556586543013301141296507243359\
    1536451187442594075923102255873066864176223182398484069953746871343493790469726840609749\
    5803626925768268207837268091651182481459124739252934434604453744451168805864090554645499\
    4455913502702566092336521454392069818146819496553971475710301511465033759268641123005617\
    880014255300580037169890625318959704299075271302218340449689157894018")
    ,
    (certificateNumeral% "245316517314150092114252831479123686280730181347184149736292450276909\
    6739141180242043767545379623198275486232076795616079731919462475388761648654826753951694\
    3323861913905533395037375176007820627018025669915620069612512469576638200408397597901267\
    5458530726357004903295464807181065518041954612193696016514062993673600463328032850547330\
    5246964855503314857990751729763359439558721003749373774685338370745584313712788863572306\
    3739178247258714166070057504773516466352985339385027164880062127760241513648813285494016\
    8786311685487871774438311470158189112320887688406211261918214692369869596348530932087965\
    2523167706598750831076242674351138930778981477326677228152016661789179315897641326203796\
    820109662433656506840571712340615287258511142162353768703278257441799")
    ,
    -(certificateNumeral% "42474060098306476728513490444452173575932771811830052308411845952947\
    3230154178159008369455807690331939117612608621927348388511182461592179431274504857606136\
    5911488728731544211833133154024025693359795369033852273466344434292051666355585937715587\
    5160145754563548203342690351085994879493284639134942655730935428279547053907871880722624\
    2845248160500820858722107332060952656713730448743187085875089119827955474174251688517391\
    9600269750984308430229263751614491126943506492275224277616269328838271562165674174697022\
    6498549431528371059997903714017014894448351516675458640546284644841483632692282500262137\
    4721430769607070414918987397853069532001205635608106010240707089973802366249966663932873\
    084672911830043943409483858384698612532975346405487267673234679408603")
    ,
    -(certificateNumeral% "28110584848814840710133364261008433171796164368046174722502913985672\
    7756145305796041000757972373323752821949122213618973621771548223694548937733029414681266\
    1945811204122404448448457731812773631150044455098473907520149885926049592634311125487636\
    8913691049908494497800841544348976680512439839934755435628944330008818420449769500829885\
    5280614791790931248887204645681648852866301258321818244501388859465824126804650126018260\
    2820703603164616370589965722873830367405457622226171185561667104014620797942169330466920\
    9803012719229596747910965384811152667335771752613085619479570401004062268659257420195025\
    2408736292270670471844984217123102047313892372893062275268494948915790813090508912875091\
    6747665173008382598961696239921410074867821995380071189706006465835318")]

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The nonzero integer entries of vector 0 in group 1 of the square decomposition. -/
noncomputable def vector1Entry0 : Array (Nat × Int) := sparseVector% "1 268435456"

/-- The nonzero integer entries of vector 1 in group 1 of the square decomposition. -/
noncomputable def vector1Entry1 : Array (Nat × Int) := sparseVector% "0 -189812532;2 189812532"

/-- The nonzero integer entries of vector 2 in group 1 of the square decomposition. -/
noncomputable def vector1Entry2 : Array (Nat × Int) := sparseVector% "0 -189812532;3 189812532"

/-- The nonzero integer entries of vector 3 in group 1 of the square decomposition. -/
noncomputable def vector1Entry3 : Array (Nat × Int) := sparseVector% "4 268435456"

/-- The nonzero integer entries of vector 4 in group 1 of the square decomposition. -/
noncomputable def vector1Entry4 : Array (Nat × Int) := sparseVector% "0 -189812532;5 189812532"

/-- The nonzero integer entries of vector 5 in group 1 of the square decomposition. -/
noncomputable def vector1Entry5 : Array (Nat × Int) := sparseVector% "0 -189812532;6 189812532"

/-- The nonzero integer entries of vector 6 in group 1 of the square decomposition. -/
noncomputable def vector1Entry6 : Array (Nat × Int) := sparseVector% "7 268435456"

/-- The nonzero integer entries of vector 7 in group 1 of the square decomposition. -/
noncomputable def vector1Entry7 : Array (Nat × Int) := sparseVector% "8 268435456"

/-- The nonzero integer entries of vector 8 in group 1 of the square decomposition. -/
noncomputable def vector1Entry8 : Array (Nat × Int) := sparseVector% "9 268435456"

/-- The nonzero integer entries of vector 9 in group 1 of the square decomposition. -/
noncomputable def vector1Entry9 : Array (Nat × Int) := sparseVector% "10 268435456"

/-- The nonzero integer entries of vector 10 in group 1 of the square decomposition. -/
noncomputable def vector1Entry10 : Array (Nat × Int) := sparseVector% "11 268435456"

/-- The nonzero integer entries of vector 11 in group 1 of the square decomposition. -/
noncomputable def vector1Entry11 : Array (Nat × Int) := sparseVector% "12 268435456"

/-- The nonzero integer entries of vector 12 in group 1 of the square decomposition. -/
noncomputable def vector1Entry12 : Array (Nat × Int) := sparseVector% "13 268435456"

/-- The nonzero integer entries of vector 13 in group 1 of the square decomposition. -/
noncomputable def vector1Entry13 : Array (Nat × Int) := sparseVector% "14 268435456"

/-- The nonzero integer entries of vector 14 in group 1 of the square decomposition. -/
noncomputable def vector1Entry14 : Array (Nat × Int) := sparseVector% "15 268435456"

/-- The nonzero integer entries of vector 15 in group 1 of the square decomposition. -/
noncomputable def vector1Entry15 : Array (Nat × Int) := sparseVector% "0 -161061273;16 214748364"

/-- Part 0 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch0 : Array (Array (Nat × Int)) := #[vector1Entry0, vector1Entry1,
    vector1Entry2, vector1Entry3, vector1Entry4, vector1Entry5, vector1Entry6, vector1Entry7,
      vector1Entry8, vector1Entry9,
    vector1Entry10, vector1Entry11, vector1Entry12, vector1Entry13, vector1Entry14, vector1Entry15]

/-- The packed integer codes for vector batch 0 in square group 1. -/
noncomputable def codePart1Batch0 : List Int := [(268435456) * (3794447816190998941896779364517287 :
    Int)^1,
    (certificateNumeral% "273288937047397025278885329552479215876948564109233466564181394677754\
    9891776")
    ,
    (certificateNumeral% "103698061036865502886251160756463190223816711146606594600046326902436\
    17273134704122408009410301692938344559864")
    , (268435456) * (3794447816190998941896779364517287 : Int)^4,
    (certificateNumeral% "149302749276012348415908174736884601009056531511182925576668926266603\
    4144974589968927163537995472468236206797170399261963445199153115870142866946010010507274\
    08812286418122241592")
    ,
    (certificateNumeral% "566521490941677303769772333153705823404139004743044692278065315440620\
    3480046841391038229139345386060124704959059343375545194263359875532065852419282524654234\
    37663157983570881676414456367940685739323684487829056")
    , (268435456) * (3794447816190998941896779364517287 : Int)^7, (268435456) *
    (3794447816190998941896779364517287 : Int)^8, (268435456) *
    (3794447816190998941896779364517287 : Int)^9, (268435456) *
    (3794447816190998941896779364517287 : Int)^10, (268435456) *
    (3794447816190998941896779364517287 : Int)^11, (268435456) *
    (3794447816190998941896779364517287 : Int)^12, (268435456) *
    (3794447816190998941896779364517287 : Int)^13, (268435456) *
    (3794447816190998941896779364517287 : Int)^14, (268435456) *
    (3794447816190998941896779364517287 : Int)^15,
    (certificateNumeral% "396558456794721925147960933000066805413875418105039807358350677829342\
    9141635078653729588391654176932280573951706715630021042384812555022586587672597826618024\
    2733066357843191416048674011497037351044380498676879872770022609097172330383442085239749\
    6797046222726574148072684287758193134483466990089792624248111984634221447601912964764082\
    1943618076639196242514221076643811248383095647367031393551750765057758378135412391132843\
    3363057143994456801036899455540729238266497632521225594439145728441194717345529433260906\
    3339086441735165581572489537371782451")]

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The nonzero integer entries of vector 16 in group 1 of the square decomposition. -/
noncomputable def vector1Entry16 : Array (Nat × Int) := sparseVector% "0 -161061273;17 214748364"

/-- The nonzero integer entries of vector 17 in group 1 of the square decomposition. -/
noncomputable def vector1Entry17 : Array (Nat × Int) := sparseVector% "0 -161061273;18 214748364"

/-- The nonzero integer entries of vector 18 in group 1 of the square decomposition. -/
noncomputable def vector1Entry18 : Array (Nat × Int) := sparseVector% "0 -161061273;19 214748364"

/-- The nonzero integer entries of vector 19 in group 1 of the square decomposition. -/
noncomputable def vector1Entry19 : Array (Nat × Int) := sparseVector% "20 268435456"

/-- The nonzero integer entries of vector 20 in group 1 of the square decomposition. -/
noncomputable def vector1Entry20 : Array (Nat × Int) := sparseVector% "21 268435456"

/-- The nonzero integer entries of vector 21 in group 1 of the square decomposition. -/
noncomputable def vector1Entry21 : Array (Nat × Int) := sparseVector% "22 268435456"

/-- Part 16 of the ordered sparse vectors in square group 1. -/
noncomputable def vectorPart1Batch16 : Array (Array (Nat × Int)) := #[vector1Entry16,
  vector1Entry17,
    vector1Entry18, vector1Entry19, vector1Entry20, vector1Entry21]

/-- The packed integer codes for vector batch 16 in square group 1. -/
noncomputable def codePart1Batch16 : List Int := [
    (certificateNumeral% "150472037037680521485300742204649436520017660097471821605332180061555\
    7885377640529776075782044284620671202619997348822214223453975273429302446226257555688786\
    1447564226765190765103351750652555271465495109207161191911399835582982596450886809649556\
    3072789237480117752289760459240244452505916476409678010617958749620501516239567305642309\
    6990095843961822080467111007511182363226587143788548383654957534017120010241051167450231\
    0964234401666998074338839355135248578552421724407570880510061091762444486865508951431380\
    79361668288593522854796271600022114368066585573562742403321863506395515")
    ,
    (certificateNumeral% "570958292335437964314890451813904078992500677150432643550005682853157\
    8072502472723944171929723502701660994252156957668883695714172467284828125912869187620230\
    0561487255815064600941779974153350572395411564810173978466897519592462660777232480065600\
    3834949802030477679405880291398646041807649456079400753883030686109839750018406040711558\
    7910877345602862385856241283899842255924852868688158662002503979553027881692563274240332\
    8660237730727379445840984532321156939335221954241402631519830292352093549942353546588132\
    1233436603757281701591249002385474924621041764509195036938225212954666154174399338784527\
    0731070390432883")
    ,
    (certificateNumeral% "216647144548834455280138269368631087226113673630903050751430060003396\
    2872581713377237125112925830029608336333390841447272796595227997613001267164240776397854\
    4953767905041089651565555444031967409877670719992092325158330381457778924631026028577218\
    6773827603883753418751541632243828406372073390646061495110072356686310798024009932976835\
    8644771491114473676880882002772546501064647177766247775659044626384509230644515509311211\
    5599641893767268242774361723073976125096722316888392071877917241108228479335137281393755\
    5295612465595195694915369625192500650734363978326728833160289656495606332242509565745355\
    96304694068190524754419201344457517759767380413499")
    , (268435456) * (3794447816190998941896779364517287 : Int)^20, (268435456) *
    (3794447816190998941896779364517287 : Int)^21, (268435456) *
    (3794447816190998941896779364517287 : Int)^22]

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The root size and ordered flag specifications of this certificate block. -/
noncomputable def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 43, 15, 0⟩,
  ⟨2, 43, 7, 1⟩,
  ⟨2, 43, 15, 1⟩,
  ⟨2, 43, 7, 3⟩,
  ⟨2, 43, 15, 3⟩,
  ⟨2, 43, 15, 5⟩,
  ⟨2, 45, 15, 0⟩,
  ⟨2, 45, 15, 2⟩,
  ⟨2, 45, 15, 3⟩,
  ⟨2, 45, 15, 5⟩,
  ⟨2, 57, 15, 0⟩,
  ⟨2, 57, 15, 3⟩,
  ⟨2, 57, 15, 5⟩
], #[
  ⟨mkRat (1) 324518553658426726783156020576256, vectorPart0Batch0 ++ vectorPart0Batch16⟩,
  ⟨mkRat (1) 590295810358705651712, vectorPart1Batch0 ++ vectorPart1Batch16⟩
]⟩

/-- The checked integer encodings of the sparse vectors, in square group order. -/
noncomputable def encodings : List (List Int) :=
  [
  codePart0Batch0 ++ codePart0Batch16,
  codePart1Batch0 ++ codePart1Batch16
]

theorem boundOK : sparseSquareBound block 324518553658426726783156020576256 =
    1897223908095499470948389682258643 := by
  decide +kernel

theorem baseOK : sparseSquareBase block 324518553658426726783156020576256 =
    3794447816190998941896779364517287 := by
  rw [sparseSquareBase, boundOK]
  decide +kernel

theorem denOK : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ 324518553658426726783156020576256 := by
  have h : (block.squares.toList.all fun sq => decide (sq.weight.den ∣
    324518553658426726783156020576256)) = true := by
    decide +kernel
  exact fun sq hs => of_decide_eq_true (List.all_eq_true.mp h sq hs)

theorem encodingsOK : (block.squares.toList.map fun sq =>
    sq.vectors.toList.map (packSparseVector 3794447816190998941896779364517287 23)) = encodings
      := by
  decide +kernel

theorem packedOK :
    proposedPackedVectors block 324518553658426726783156020576256 encodings =
      packSparseSquares block (sparseSquareBase block 324518553658426726783156020576256) 23
        324518553658426726783156020576256 := by
  rw [baseOK]
  exact proposedPackedVectors_eq block 3794447816190998941896779364517287 23
    324518553658426726783156020576256 encodings encodingsOK

end EN.Certificate.ReplaySquareRows.Block006
end
end

section
section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The integer numerators of row 0 of the flag certificate matrix. -/
noncomputable def matrixRow0 : List Int := integerRow% "25880317289896727837573264168595 -12583264\
    035732542842703217426432 -13909637384243584187303836537164 500743684527100322637617077608 -123\
    54397462617564668172775194624 -13543786717770577999176612335988 28181951030039870964356352514\
    8 -8935848574198573106422672785408 -10053924054470730064691982237696 -257219897108439294066018\
    7987968 -4182086278616904338517019066368 363296871206941121192392654848 3242842764936538385684\
    065419264 -4053244672927799604183608328192 5972498492808938816174775336960 -142019368327499193\
    82816941932544 556034999665932747433631012796 5955760049187849377920157005200 1799198972820609\
    105773387176740 -7256935865287810808959169725668 -3547253568488963887724016697344 669701624296\
    9748718373130207232 8840572613607778475363851567104"
/-- The integer numerators of row 1 of the flag certificate matrix. -/
noncomputable def matrixRow1 : List Int := integerRow% "-12583264035732542842703217426432 74919528\
    18315715901676949864448 8059493402502362183858506432512 -272553947759103388124782264320 477687\
    9063722626248202438836224 5115541549929855675201491042304 80256190694990452262279577600 456021\
    6497327144992579608641536 2009835173306961067160943722496 3470779137188403077128745123840 1973\
    627308895310731265653604352 -2683535703107856015551155404800 828451049469289701925197971456 35\
    73650094904669595453114810368 -4503521582584107918580294615040 727890790052224958977906258739\
    2 156060955106541267876543725568 -4123026916204936354185552592896 1413192278725600729793172602\
    88 3293015853711752239337321791488 1833311433616434680101951504384 -29618856909262204134673990\
    28736 -5052661525595109258630698893312"
/-- The integer numerators of row 2 of the flag certificate matrix. -/
noncomputable def matrixRow2 : List Int := integerRow% "-13909637384243584187303836537164 80594934\
    02502362183858506432512 8825899815949336640910562483584 -347095363841415238133564376624 540617\
    0287305200935749480873984 5858776591125565405925029345488 34693227304230766353431836032 496341\
    2091951623431707389067264 2532089297486636692178982666240 3601090491219017501253241405440 2104\
    662910005244150394640138240 -2649990469460270679382453911552 478766628787180605069582139392 40\
    81309195980970768065984724992 -4958247254723308904468975714304 842141020382212929019620989337\
    6 -26700607594895465738266617312 -4423347385809007126464300237840 -353858131866812981880921190\
    56 3868584624865072706721828639120 1962462989302895556154374488064 -33796133504480160008725636\
    05504 -5550978800328366815680829325312"
/-- The integer numerators of row 3 of the flag certificate matrix. -/
noncomputable def matrixRow3 : List Int := integerRow% "500743684527100322637617077608 -2725539477\
    59103388124782264320 -347095363841415238133564376624 65843395215908011561026419616 -2176018556\
    58231494450199134208 -267887873005265195726362195968 18739373510906763152924867472 -1576308584\
    77562765479080099840 -89635197397160722644785430528 -110936432681540558019838869504 -512132534\
    29012620839988756480 93651610160224035885652377600 98810776952516781106727485440 -309313977049\
    004892669779902464 259147589902074462069546024960 -605902647254963813232188325888 101386677891\
    203605866682944864 144240173667754281207799620912 68791973826069572932065034368 -2748764472613\
    40344662069989616 -45658330515082925804460441600 181910989904784036188871720960 23721644654406\
    1333575303168000"
/-- The integer numerators of row 4 of the flag certificate matrix. -/
noncomputable def matrixRow4 : List Int := integerRow% "-12354397462617564668172775194624 47768790\
    63722626248202438836224 5406170287305200935749480873984 -217601855658231494450199134208 721137\
    9320939680901482395205632 7935931630542254628322116894720 -355505362582016645681878401024 4120\
    120906249661300594576457728 7606210161157212652001246052352 -966840330468856718523654733824 21\
    57788993699489425950364401664 2180381037077790357602202288128 -378874784231078917560215168614\
    4 209778698156826798797954744320 -1234237285491719804704880852992 6390241952487753891611603369\
    984 -643129492756567208885810626560 -1676163310074973323764799897600 -185884385714885838509952\
    3096576 3625340343994208576727806902272 1643236878795480391474651070464 -350773079628188214430\
    2375632896 -3526485330647182318602249306112"
/-- The integer numerators of row 5 of the flag certificate matrix. -/
noncomputable def matrixRow5 : List Int := integerRow% "-13543786717770577999176612335988 51155415\
    49929855675201491042304 5858776591125565405925029345488 -267887873005265195726362195968 793593\
    1630542254628322116894720 8873546265022867605261403969104 -449849816182628454541696373808 4474\
    435039408003907021879377920 8534624780781797286731587780608 -1236500265163167956275109560320 2\
    277666186550690731902657101824 2740186515997427001121163968512 -447214990499969480207971752345\
    6 255573851586485680516733337600 -1468312293177234836744476557312 7460880253302785416856359403\
    520 -875473636693781865477547974528 -1854734100195475361692586942640 -208135978986884928059063\
    6469360 4183836261171491358771754841424 1790061579924516028316217507840 -396307073803080225649\
    2849266688 -3866414126099564645881447710720"
/-- The integer numerators of row 6 of the flag certificate matrix. -/
noncomputable def matrixRow6 : List Int := integerRow% "281819510300398709643563525148 80256190694\
    990452262279577600 34693227304230766353431836032 18739373510906763152924867472 -35550536258201\
    6645681878401024 -449849816182628454541696373808 94404263293803355321868331984 -72746165356578\
    867926079111168 -580081952816208666601942155264 377801832179295839973789401088 -26148311661697\
    395603296747520 -537332038987202646611035422720 516012847234160286476519079936 218744795569559\
    487778671034368 -34010426030134700254993317888 -471035118843111896393478832128 163908434683621\
    953970440292224 -38741690546098285615987729248 142645658764103177470424385840 -240887813870575\
    032398333197920 -49868736287310326667537285120 212172808933776754000867098624 1961413534750859\
    1900670033920"
/-- The integer numerators of row 7 of the flag certificate matrix. -/
noncomputable def matrixRow7 : List Int := integerRow% "-8935848574198573106422672785408 456021649\
    7327144992579608641536 4963412091951623431707389067264 -157630858477562765479080099840 4120120\
    906249661300594576457728 4474435039408003907021879377920 -72746165356578867926079111168 421432\
    5515146681772230892847104 2580880492121072855987492225024 606355378602824732308376911872 85480\
    5824185404885116381036544 -214915780518747370319763210240 -511878398294932020257175371776 1564\
    061328678315025425986748416 -2317476892811992487716546674688 5445426405480198424725253259264 -\
    105990714455465922187468210176 -2280639253763928916969717235712 -23952183681134526263032440422\
    4 2263989760594856636585594585088 1182884404647288307245224296448 -212691691651671599516559081\
    4720 -3131269031909237981067096358912"

/-- The contiguous group 0 of rows of integer matrix numerators. -/
noncomputable def matrixPart0 : List (List Int) := [matrixRow0, matrixRow1, matrixRow2,
    matrixRow3, matrixRow4, matrixRow5, matrixRow6, matrixRow7]

theorem matrixPartOK0 : ∀ row ∈ matrixPart0, row.length = 23 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart0.all (fun row => decide (row.length = 23) &&
      row.all (fun d => decide (d.natAbs ≤ 1897223908095499470948389682258643))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The integer numerators of row 8 of the flag certificate matrix. -/
noncomputable def matrixRow8 : List Int := integerRow% "-10053924054470730064691982237696 20098351\
    73306961067160943722496 2532089297486636692178982666240 -89635197397160722644785430528 7606210\
    161157212652001246052352 8534624780781797286731587780608 -580081952816208666601942155264 25808\
    80492121072855987492225024 12863855406673962705941753233408 -4052225612639217483014868041728 7\
    70605183966650586377041739776 6425262548700742035539624984576 -832183960215318642532272203366\
    4 -925395586541432504641032028160 868501581351469572882738184192 46039495883070524423650934784\
    00 -825874130073667098857598615552 -26562682151341770991447572480 -288299608696921759187005656\
    2688 3278002401081780428423288586240 1703130336774926161836878331904 -380991093025673845466793\
    0894336 -1740071406987235187366983368704"
/-- The integer numerators of row 9 of the flag certificate matrix. -/
noncomputable def matrixRow9 : List Int := integerRow% "-2572198971084392940660187987968 347077913\
    7188403077128745123840 3601090491219017501253241405440 -110936432681540558019838869504 -966840\
    330468856718523654733824 -1236500265163167956275109560320 377801832179295839973789401088 60635\
    5378602824732308376911872 -4052225612639217483014868041728 5626159351853803460414467473408 424\
    324340600461969173390557184 -4928711308386254372709188239360 3515491710596147179447935565824 3\
    366476999734771205240365514752 -3969222351226806017612274728960 98936826232561536205321771417\
    6 626538995491127996181204959232 -2704994359638861701171946455040 1400567282187301917863121518\
    592 598879209334815938765094125568 191392538866415818934931423232 7976016841810462133609247539\
    2 -1958822302868319388982686253056"
/-- The integer numerators of row 10 of the flag certificate matrix. -/
noncomputable def matrixRow10 : List Int := integerRow% "-4182086278616904338517019066368 19736273\
    08895310731265653604352 2104662910005244150394640138240 -51213253429012620839988756480 2157788\
    993699489425950364401664 2277666186550690731902657101824 -26148311661697395603296747520 854805\
    824185404885116381036544 770605183966650586377041739776 424324340600461969173390557184 2743725\
    691459360276116764884992 -549948772559085324766908776448 554272073854354859655459504128 -91116\
    9825572610556945739284480 260206140908468881791698075648 692806879734397624853754544128 -14684\
    5368057980797163912822784 -203679470017661874900761051136 -620109463363150244731674427392 8067\
    92630974365547013691408384 253338057905907791876149215232 -586817114539130151216661659648 -125\
    2695245027803868003087417344"
/-- The integer numerators of row 11 of the flag certificate matrix. -/
noncomputable def matrixRow11 : List Int := integerRow% "363296871206941121192392654848 -268353570\
    3107856015551155404800 -2649990469460270679382453911552 93651610160224035885652377600 21803810\
    37077790357602202288128 2740186515997427001121163968512 -537332038987202646611035422720 -21491\
    5780518747370319763210240 6425262548700742035539624984576 -4928711308386254372709188239360 -54\
    9948772559085324766908776448 7515231173540465216532577779712 -5643145222645275329385472196608 \
    -2371530476715516405708518064128 2866280483106433945921667465216 -2467271882530125627833282723\
    84 -968481979061655235634361532416 2129063760499501678925036126208 -15311975196956871260870100\
    91008 357532419701682239855375941632 -60303084792430977484656214016 -8245894436347615469263095\
    07072 1854138082576598997670136119296"
/-- The integer numerators of row 12 of the flag certificate matrix. -/
noncomputable def matrixRow12 : List Int := integerRow% "3242842764936538385684065419264 828451049\
    469289701925197971456 478766628787180605069582139392 98810776952516781106727485440 -3788747842\
    310789175602151686144 -4472149904999694802079717523456 516012847234160286476519079936 -5118783\
    98294932020257175371776 -8321839602153186425322722033664 3515491710596147179447935565824 55427\
    2073854354859655459504128 -5643145222645275329385472196608 7200166287151228232364304891904 742\
    751831343955117547351703552 -1170749651441653220661872558080 -2339729558271908765444429840384 \
    951691532716024698678741565440 -975795397552284897220598169600 212707180278734728698485381529\
    6 -1922012088498688763452566011904 -578463725827946456279613964288 199023023538963694865447544\
    4224 -336819293535958245183292702720"
/-- The integer numerators of row 13 of the flag certificate matrix. -/
noncomputable def matrixRow13 : List Int := integerRow% "-4053244672927799604183608328192 35736500\
    94904669595453114810368 4081309195980970768065984724992 -309313977049004892669779902464 209778\
    698156826798797954744320 255573851586485680516733337600 218744795569559487778671034368 1564061\
    328678315025425986748416 -925395586541432504641032028160 3366476999734771205240365514752 -9111\
    69825572610556945739284480 -2371530476715516405708518064128 742751831343955117547351703552 638\
    6777639328712198047743868928 -3637425459115140530476639322112 3953324571372601337611034820608 \
    8153365088199920742140215296 -2470345704902225861618794758144 650044793037354614968893308928 1\
    554721955896389406563760078848 455237866918858881499085668352 -986266632030997192131943071744 \
    -2345786014853315211358977916928"
/-- The integer numerators of row 14 of the flag certificate matrix. -/
noncomputable def matrixRow14 : List Int := integerRow% "5972498492808938816174775336960 -45035215\
    82584107918580294615040 -4958247254723308904468975714304 259147589902074462069546024960 -12342\
    37285491719804704880852992 -1468312293177234836744476557312 -34010426030134700254993317888 -23\
    17476892811992487716546674688 868501581351469572882738184192 -3969222351226806017612274728960 \
    260206140908468881791698075648 2866280483106433945921667465216 -117074965144165322066187255808\
    0 -3637425459115140530476639322112 5697033854731427389943765270528 -62472791368789272989604637\
    57312 16888987360340064682087809024 3909037076599003613357873823744 -1313612778161735589643274\
    944512 -2307081430838054537431187718144 -1144541062645015609858272002048 179337601250342945179\
    6910702592 3311405632986416169426230444032"
/-- The integer numerators of row 15 of the flag certificate matrix. -/
noncomputable def matrixRow15 : List Int := integerRow% "-14201936832749919382816941932544 7278907\
    900522249589779062587392 8421410203822129290196209893376 -605902647254963813232188325888 63902\
    41952487753891611603369984 7460880253302785416856359403520 -471035118843111896393478832128 544\
    5426405480198424725253259264 4603949588307052442365093478400 989368262325615362053217714176 69\
    2806879734397624853754544128 -246727188253012562783328272384 -2339729558271908765444429840384 \
    3953324571372601337611034820608 -6247279136878927298960463757312 14745536134449083127189911633\
    920 -1137640796216995356298451091456 -4999678886540928687623689469952 -26917757038581965077697\
    3180928 5601942775441184208552500133888 2755417717280336813158222004224 -520119611723335889788\
    3536949248 -6139288415521441837338203258880"

/-- The contiguous group 8 of rows of integer matrix numerators. -/
noncomputable def matrixPart8 : List (List Int) := [matrixRow8, matrixRow9, matrixRow10,
    matrixRow11, matrixRow12, matrixRow13, matrixRow14, matrixRow15]

theorem matrixPartOK8 : ∀ row ∈ matrixPart8, row.length = 23 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart8.all (fun row => decide (row.length = 23) &&
      row.all (fun d => decide (d.natAbs ≤ 1897223908095499470948389682258643))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The integer numerators of row 16 of the flag certificate matrix. -/
noncomputable def matrixRow16 : List Int := integerRow% "556034999665932747433631012796 1560609551\
    06541267876543725568 -26700607594895465738266617312 101386677891203605866682944864 -6431294927\
    56567208885810626560 -875473636693781865477547974528 163908434683621953970440292224 -105990714\
    455465922187468210176 -825874130073667098857598615552 626538995491127996181204959232 -14684536\
    8057980797163912822784 -968481979061655235634361532416 951691532716024698678741565440 81533650\
    88199920742140215296 16888987360340064682087809024 -1137640796216995356298451091456 5703946039\
    51512788494344679632 -202443993226415507088713104656 384841307611201221204363522864 -644999742\
    272406470683247975232 111516450956376066420356677632 341726769019045743938802548736 6165126194\
    8171114764293898240"
/-- The integer numerators of row 17 of the flag certificate matrix. -/
noncomputable def matrixRow17 : List Int := integerRow% "5955760049187849377920157005200 -41230269\
    16204936354185552592896 -4423347385809007126464300237840 144240173667754281207799620912 -16761\
    63310074973323764799897600 -1854734100195475361692586942640 -38741690546098285615987729248 -22\
    80639253763928916969717235712 -26562682151341770991447572480 -2704994359638861701171946455040 \
    -203679470017661874900761051136 2129063760499501678925036126208 -97579539755228489722059816960\
    0 -2470345704902225861618794758144 3909037076599003613357873823744 -49996788865409286876236894\
    69952 -202443993226415507088713104656 3417769292197458560810998231440 -10388086771738399239856\
    10114592 -1887419350203900310210117300704 -1269573212871721387886653734912 1699787588996232120\
    870723649536 2991563683813578476585666740224"
/-- The integer numerators of row 18 of the flag certificate matrix. -/
noncomputable def matrixRow18 : List Int := integerRow% "1799198972820609105773387176740 141319227\
    872560072979317260288 -35385813186681298188092119056 68791973826069572932065034368 -1858843857\
    148858385099523096576 -2081359789868849280590636469360 142645658764103177470424385840 -2395218\
    36811345262630324404224 -2882996086969217591870056562688 1400567282187301917863121518592 -6201\
    09463363150244731674427392 -1531197519695687126087010091008 2127071802787347286984853815296 65\
    0044793037354614968893308928 -1313612778161735589643274944512 -269177570385819650776973180928 \
    384841307611201221204363522864 -1038808677173839923985610114592 153201478601961615802414965436\
    8 -736568752930645825105767074016 16364118851660073788428517376 59448399690143180497661775052\
    8 11531035008169723259120517120"
/-- The integer numerators of row 19 of the flag certificate matrix. -/
noncomputable def matrixRow19 : List Int := integerRow% "-7256935865287810808959169725668 32930158\
    53711752239337321791488 3868584624865072706721828639120 -274876447261340344662069989616 362534\
    0343994208576727806902272 4183836261171491358771754841424 -240887813870575032398333197920 2263\
    989760594856636585594585088 3278002401081780428423288586240 598879209334815938765094125568 806\
    792630974365547013691408384 357532419701682239855375941632 -1922012088498688763452566011904 15\
    54721955896389406563760078848 -2307081430838054537431187718144 560194277544118420855250013388\
    8 -644999742272406470683247975232 -1887419350203900310210117300704 -73656875293064582510576707\
    4016 2896026832584502100033784926832 995367397815612655311765110784 -2300552959356031338049418\
    821632 -2638093006198475233645811466240"
/-- The integer numerators of row 20 of the flag certificate matrix. -/
noncomputable def matrixRow20 : List Int := integerRow% "-3547253568488963887724016697344 18333114\
    33616434680101951504384 1962462989302895556154374488064 -45658330515082925804460441600 1643236\
    878795480391474651070464 1790061579924516028316217507840 -49868736287310326667537285120 118288\
    4404647288307245224296448 1703130336774926161836878331904 191392538866415818934931423232 25333\
    8057905907791876149215232 -60303084792430977484656214016 -578463725827946456279613964288 45523\
    7866918858881499085668352 -1144541062645015609858272002048 2755417717280336813158222004224 111\
    516450956376066420356677632 -1269573212871721387886653734912 16364118851660073788428517376 995\
    367397815612655311765110784 1004111502725990239197422682112 -1337995047017313203642137837568 -\
    1403853105913296254108556066816"
/-- The integer numerators of row 21 of the flag certificate matrix. -/
noncomputable def matrixRow21 : List Int := integerRow% "6697016242969748718373130207232 -29618856\
    90926220413467399028736 -3379613350448016000872563605504 181910989904784036188871720960 -35077\
    30796281882144302375632896 -3963070738030802256492849266688 212172808933776754000867098624 -21\
    26916916516715995165590814720 -3809910930256738454667930894336 79760168418104621336092475392 -\
    586817114539130151216661659648 -824589443634761546926309507072 199023023538963694865447544422\
    4 -986266632030997192131943071744 1793376012503429451796910702592 -520119611723335889788353694\
    9248 341726769019045743938802548736 1699787588996232120870723649536 59448399690143180497661775\
    0528 -2300552959356031338049418821632 -1337995047017313203642137837568 25229066780858152958969\
    75310848 2311675572014043276423603421184"
/-- The integer numerators of row 22 of the flag certificate matrix. -/
noncomputable def matrixRow22 : List Int := integerRow% "8840572613607778475363851567104 -50526615\
    25595109258630698893312 -5550978800328366815680829325312 237216446544061333575303168000 -35264\
    85330647182318602249306112 -3866414126099564645881447710720 19614135347508591900670033920 -313\
    1269031909237981067096358912 -1740071406987235187366983368704 -195882230286831938898268625305\
    6 -1252695245027803868003087417344 1854138082576598997670136119296 -33681929353595824518329270\
    2720 -2345786014853315211358977916928 3311405632986416169426230444032 -61392884155214418373382\
    03258880 61651261948171114764293898240 2991563683813578476585666740224 11531035008169723259120\
    517120 -2638093006198475233645811466240 -1403853105913296254108556066816 231167557201404327642\
    3603421184 3884817914790803935096228282368"

/-- The contiguous group 16 of rows of integer matrix numerators. -/
noncomputable def matrixPart16 : List (List Int) := [matrixRow16, matrixRow17, matrixRow18,
    matrixRow19, matrixRow20, matrixRow21, matrixRow22]

theorem matrixPartOK16 : ∀ row ∈ matrixPart16, row.length = 23 ∧
    ∀ d ∈ row, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
  have h : matrixPart16.all (fun row => decide (row.length = 23) &&
      row.all (fun d => decide (d.natAbs ≤ 1897223908095499470948389682258643))) = true := by
    decide +kernel
  intro row hr
  obtain ⟨hlen, hbound⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)
  exact ⟨of_decide_eq_true hlen, fun d hd => boundOK.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hbound d hd)⟩

end EN.Certificate.ReplaySquareRows.Block006
end

section
namespace EN.Certificate.ReplaySquareRows.Block006


/-- The matrix row groups, in row order. -/
noncomputable def matrixParts : List (List (List Int)) := [matrixPart0, matrixPart8, matrixPart16]

/-- The complete matrix of integer numerators in row order. -/
noncomputable def matrixRows : List (List Int) := matrixParts.flatten

theorem matrixCheck :
    packRow (3794447816190998941896779364517287 ^ 23) (matrixRows.map (packRow
      3794447816190998941896779364517287)) =
      packSparseMatrix block 3794447816190998941896779364517287 23
        324518553658426726783156020576256 := by
  decide +kernel

theorem checkedNumerators : matrixRows = List.ofFn (fun i : Fin 23 =>
    List.ofFn fun j : Fin 23 => replaySquareNumerator block 324518553658426726783156020576256
      i.val j.val) := by
  refine packedSparseMatrix_sound block 23 324518553658426726783156020576256 matrixRows (by
    decide +kernel) ?_ ?_
  · intro row hr
    have checks : ∀ l ∈ matrixParts, ∀ z ∈ l, z.length = 23 ∧
        ∀ d ∈ z, d.natAbs ≤ sparseSquareBound block 324518553658426726783156020576256 := by
      intro l hl
      simp only [matrixParts, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact matrixPartOK0
      · exact matrixPartOK8
      · exact matrixPartOK16
    obtain ⟨part, hpart, hrow⟩ := List.mem_flatten.mp hr
    exact checks part hpart row hrow
  · rw [baseOK]
    exact matrixCheck

/-- The rational matrix reconstructed from the integer numerator rows and scale. -/
noncomputable def matrixQ (i j : Fin 23) : ℚ :=
  (((matrixRows[i.val]?.getD [])[j.val]?.getD 0 : Int) : ℚ) / 324518553658426726783156020576256

theorem matrixQ_eq (i j : Fin 23) : matrixQ i j = replaySquareCoefficient block i.val j.val := by
  have hr : matrixRows[i.val]?.getD [] =
      List.ofFn (fun h : Fin 23 => replaySquareNumerator block 324518553658426726783156020576256
        i.val h.val) := by
    rw [checkedNumerators, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  exact replaySquareCoefficient_of_row block 23 324518553658426726783156020576256 i.val _ hr
    denOK (by decide) j


end EN.Certificate.ReplaySquareRows.Block006
end
end
end
end
