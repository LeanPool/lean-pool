/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0117Slice000

public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0059Slice003

public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0059Slice034
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0234.source ++
    EN.Certificate.ReplayResidualRows.Merge02Part0235.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (416, 137,
    (certificateNumeral% "438997181003825958313056770625483394145461663321035829783224117458016\
    1223528690506524290961332012630027102823752546140775425690522262240348910887880838334649\
    0298537782032320790686007895842622895670406865572348297987157283472384644635200117862894\
    772205801959343904761362955093580158097486350159397714395136")
    ), (404, 200,
    (certificateNumeral% "118434446418052440472484835699269679339836167772851874590711767624358\
    5977332040173451413931548706450754944532007281144441578485134948475900925021683811177785\
    1606237093320430064954416470392863498566078935719002742115918392161469191668063106542110\
    4337067047156702750985203073241607733609716978261255680025509892")
    ), (305, 287,
    (certificateNumeral% "117552751320021443377842043578771337114839057958865477592041388897710\
    3418473578308910571973991663314573822249082997353013336465432644801655517753994171521680\
    3612867112534826846424797279656428307358931342034637583161045224868114426797404642171252\
    68005847592"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice028.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge02Part0234.rows
    EN.Certificate.ReplayResidualRows.Merge02Part0235.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 14437 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge02Part0235.rows.drop 624 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0117Slice028.checked, leftEnd, rightEnd,
      List.nil_append, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0234.checked.append
    EN.Certificate.ReplayResidualRows.Merge02Part0235.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge02Part0234.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0235.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0234.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge02Part0235.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge02Part0234.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0235.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge03Part0117
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0118.source ++
    EN.Certificate.ReplayResidualRows.Merge03Part0119.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (214, 298,
    (certificateNumeral% "864482410183540199690084971602325239794259631717174354165761943685552\
    6690443558638332723018639799571433745597106876644129989898073774531891430989237737424348\
    0441287570864781743445")
    ), (285, 317,
    (certificateNumeral% "579489685506877468894264157323336105567297492711697259204217274431379\
    6200256741073476333278452987192445887141497699805313155383318119068528398250839024486312\
    5928698654586187998233956627513074247907737544021679384353767201487305143050388328591609\
    36146084919935832088593182156877529907705112372424665599049728")
    ), (349, 276,
    (certificateNumeral% "151232835984788484254268019871414311302841351790301469509277103021433\
    9800268453248915262299774079982790684921760169789039016188498039519070470630892922107359\
    4550073553470132096526531412033793494495054272235292633483367800797684785865701905915011\
    032650700373532006417852597414863692715592744289632329384083588")
    ), (260, 374,
    (certificateNumeral% "268896448904195845013343069879395425838611917338172049535846534239393\
    5227296215870626363326278791946055223606608441580367293308040077755904757179620860258560\
    7024113331194522042819389333731200676833329998243264579586113948700564880254867789197141\
    9839205704473350802")
    ), (235, 356,
    (certificateNumeral% "267531523956008054660221347182528537369634497981595055822301291662776\
    9072799822998785860709807375834447995144516585997235723758028773447399004990736634125692\
    3855426597499770462812656686828344322244660690437987014364796066695714219068930504816197\
    423863508366528040205747399910859547730865456541707373179655509")
    ), (282, 410,
    (certificateNumeral% "108390482733578951044645710850237901969853579026283165510840859700291\
    9835433380960632165259230092090132171960941038112237921392936408566173307725263947091469\
    3126923423875656809379605175962992558475641415244141359911122227538535057940818876372012\
    4505135702521069658160652709826538764386032705336412732065866136")
    ), (279, 466,
    (certificateNumeral% "119846210330181590907170963298699773236223836917373596262908375165154\
    2923336811030625049707120057388580005682927840125097034181212189474586816413886810274130\
    8547446881522627959623659079379868141719085272827671900721626715630890859700955569053473\
    356710890339563766282388768501102295876211701680315499089864342")
    ), (257, 414,
    (certificateNumeral% "105746655149485349112526522039247586071593299188694939260143219617872\
    2712024940756754505999022501147131425857808682684670991650511889646302527820854321343350\
    8020920634221071617733424758581413486514307172238869545418480598603739210122523050282727\
    2204057135531272864020039963435098899073732009820804086117978385")
    ), (224, 429,
    (certificateNumeral% "101540314578652885291114058687958929265784375380707194778684066288536\
    2953080512996536987712351881393245008796408991373852538837903677450613887882889557208045\
    7564388771848837259403259704274082934363255718495106686250185929271846543743136371200407\
    3255039959718912255122856819249565715569940127732757123876628134")
    ), (275, 348,
    (certificateNumeral% "130963110168986941194565969027384116831331221280640555689024281039862\
    5144387137554995692658192875773611882535359830022352625372600879549933176456977152586519\
    9660351252230643429465072607516891620557879692989123996941459400034983408821122144070809\
    36155559252758672")
    ), (286, 366,
    (certificateNumeral% "104818761300349829791629041235335413992244239265910460101237389054229\
    5683308627388730467546773392122821012571211185540598097264307662007934790877498457067455\
    7350187203122746655271123994254601678182728371421065036137152477353281781864016557078698\
    1275213007759420999083022444831502656876390097064607289636640085")
    ), (246, 432,
    (certificateNumeral% "938583722422537208938937349988684448797560350424876244039866134280389\
    5599235579464938225415001359050083234047891499190003462844606859593388751657284641273488\
    2573713878575769030978674289401278654880389007716051441219799855983023698118002226346007\
    1197479114802926802658884204888158461702464853711203869476433")
    ), (259, 376,
    (certificateNumeral% "140890550666890224249315685117487106283812904563535125352416523660335\
    0336708841524106759621712896177467644763679563899471940997455205980652049748758171292040\
    3278150289660373738198640372898878844462349932863810383019126687846686805487144290026650\
    299305753271000896035924404705957540729588952370194429960869121")
    ), (237, 353,
    (certificateNumeral% "142783370621901596233151587333777206507603024363780056238803829375805\
    1032651973294949387186477731391928046497621697946391598759025577795545928868164807778204\
    1943864454881612727651892174509208183671186560173506372687441291586001543498347178592208\
    937821768070192070942343370451931322742018526331966231120450580")
    ), (193, 434,
    (certificateNumeral% "659798139555682064927234386799586028138834132994242360552941086018772\
    5302934823781888567391209567502005672068774089993903831830108261545203870920468168063404\
    1601842356598437864581078405087892383996691989855853090086193671529879954267335546022940\
    52334042641082669288495645699918266343514357246678404241036624")
    ), (292, 337,
    (certificateNumeral% "707715363077058988312728520286943429847627086919098114751686401490698\
    0951890086370319769883082669114359033167123506174588919526035650399685608214209508042374\
    2826350353743330742943557128868193354520546966350566164098784522343041310779606422519727\
    37844432981910512290218068576147506170470203001279905890900309")
    ), (327, 262,
    (certificateNumeral% "377271548781435194064748981821757854686013181080297742231018433254643\
    3793376340419090667875291002791367704926470997593284330266274651028988548162940689596523\
    2399006602981843948727350559237295284744428642634672183678278344522836822829099248152236\
    033")
    ), (286, 341,
    (certificateNumeral% "365812759433423519253348709652103565071017592880856267251229197071873\
    5256621018901032355372552173411340032215956692747670575759266586860042043646910029928138\
    4137298731342100404917171417394152088694563670288418605286683374161442442517632048911688\
    30937971614862232932907144014072671777413720456651339005952")
    ), (193, 161,
    (certificateNumeral% "354091995211177987168841620586200913187341641229086054697104000124426\
    7820696036211677644994333764772561992613283453777401004322639046196863968279375817228254\
    21839823298693845575794773"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge03Part0118.rows
    EN.Certificate.ReplayResidualRows.Merge03Part0119.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4979 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16990 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.checked, leftEnd, rightEnd,
      List.nil_append, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge03Part0118.checked.append
    EN.Certificate.ReplayResidualRows.Merge03Part0119.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge03Part0118.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0119.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge03Part0118.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge03Part0119.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge03Part0118.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0119.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge04Part0059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "41939268111 -51 132053029;-1548877271\
    905 -51 132053027;379873019331 -47 132053026;-2111958581683 -48 132053025;27363827661097 -\
    51 132052464;192779067412153 -52 132052463;-104885009340371 -50 132052431;122829367648801 \
    -51 132052430;-16910332636181 -49 132052368;-138756138142769 -51 132052367;13790489561395\
    3 -51 132052366;-37411701070167 -51 132052365;91567927027917 -51 132052364;-23576228603639\
    7 -51 132052143;-30755644114433 -51 132052142;4327804533373 -49 132052140;102348540275069 \
    -52 132052138;19472477333209 -51 132052133;14316793358621 -50 132052080;2918908301985 -50 \
    132052079;61453153246955 -50 132052078;61439606780153 -50 132052077;125489454174639 -51 13\
    2052076;150195068908037 -51 132052074;-39568507835273 -51 132052073;150521226731999 -51 13\
    2052072;111522690489221 -51 132052069;33409154644077 -51 132052068;15205848579993 -50 1320\
    52067;-6788763481775 -50 132052047;-42146998883203 -51 132052046;1079116508041 -47 1320520\
    44;27215612772957 -51 132052042;9279824875039 -49 132052040;67968224243973 -52 132052039;-\
    1158386225543 -50 132052037;6430376128907 -51 132052035;2166124403051 -49 132052034;135945\
    76741151 -51 132051983;3864224973069 -51 132051982;5092328690263 -51 132051980;30133522268\
    29 -51 132051973;-32389517198493 -51 132051971;28259194179381 -51 132051970;1055363254957 \
    -48 132051968;210092043624030761097 -73 132051406;1943969358183662945739 -75 132051118;186\
    0825442407136786415 -75 132051116;-43296761007523016873 -75 132051114;20261885057201976462\
    1 -74 132051109;924694972592346511899 -74 132051054;92790637224374387455 -75 132051050;-97\
    8901325036128574619 -75 132051049;1016220183968743385141 -74 132051045;1362028852841173672\
    271 -75 132051044;-618596881143039521511 -74 132051043;-67815006237191 -51 132051023;-5304\
    65381860692339841 -73 132051022;273913205899858450703 -74 132051020;-55889121979474022417 \
    -70 132051018;-3067764065099391913403 -75 132051016;53223555554629 -52 132051015;112355223\
    462226415793 -74 132051013;-265995551331812541655 -73 132051011;171155862720775 -52 132051\
    010;15770288124321 -51 131988976;9406173449817 -48 131988975;1881101808913 -51 131988815;4\
    5159575781383 -51 131988814;-15465796168677 -49 131988810;-108411581611413 -51 131988752;1\
    034956907671 -51 131988751;-28540708316699 -49 131988750;12874519074017 -51 131988749;1231\
    7925713251 -49 131988748;-28879731462181 -50 131988746;3651166149353 -47 131988745;4307829\
    5512853 -50 131988744;-11504463818039 -50 131988687;39986476019095 -51 131988682;-53940862\
    27665 -47 131988680;4187271282375 -49 131988678;29131059711279 -51 131988655;359079428961\
    7 -51 131988650;-92757592663287 -51 131988648;3221314695949 -47 131988646;28809580549407 -\
    51 131988645;-2538284011651 -48 131988592;10234776236761 -49 131988591;2725569136791 -51 1\
    31988586;47039113990511 -51 131988585;-19067221163003 -51 131988584;13450082345075 -50 131\
    988582;-35638101376043 -51 131988581;-33536253960641 -51 131988580;235135097847547 -52 131\
    988579;-971707630159 -50 131988559;-21920768201209 -49 131988554;60360813405661 -51 131988\
    552;35301742460981 -51 131988550;4792556127619 -50 131988549;16808540424509 -51 131988547;\
    28178580079539 -52 131988546;1622048631287 -46 131988495;3448083451209 -51 131988494;14684\
    390158163 -50 131988492;206052530397 -44 131988490;-6043832211165 -51 131988488;2687476293\
    7609 -50 131988486;-22916192247185 -51 131988485;44376947163453 -51 131988483;-66582500180\
    69 -50 131988482;4022282622193 -50 131988481;4355337774633 -49 131988480;6279614045037 -5\
    1 131986928;66878023106425 -51 131986927;-211530010421315 -51 131986895;-511614666643 -50 \
    131986894;-168482839052503 -51 131986832;-43113260087975 -51 131986831;-189635632024143 -5\
    1 131986830;20071940236751 -51 131986829;-21022375046403 -51 131986828;-120231586679423 -5\
    1 131986767;-3518056066671 -46 131986766;102679942607933 -51 131986764;-19041345703113 -5\
    0 131986762;-74385876691263 -51 131986704;-1000724934657 -44 131986703;-83442310476607 -5\
    1 131986702;1317101808891 -45 131986701;-6678429305769 -51 131986700;-28662402698645 -49 1\
    31986698;24865503427901 -51 131986697;4916948558251 -50 131986696;9565034339225 -48 131986\
    639;-15868737965789 -49 131986638;2140418658303 -47 131986636;1524098500465 -50 131986634;\
    14197257958717 -50 131986632;-917397665737 -51 131986630;1087141850279 -50 131986607;17301\
    544317291 -51 131986606;-38690599919017 -51 131986604;20039457543487 -50 131986602;3251710\
    6779805 -51 131986600;-22561894589703 -51 131986598;11341065370495 -50 131986597;-66319265\
    94953 -47 131986544;-57823483799377 -50 131986543;4842603528373 -48 131986542;884334260243\
    01 -51 131986541;1183597040361 -50 131986540;-45270038357157 -50 131986538;34079156760689 \
    -51 131986537;22561637526455 -51 131986536;-10456690704601 -51 131986534;-138984845149595 \
    -51 131986533;-54448094934699 -51 131986532;15537349192487 -51 131986531;-86016455751133 -\
    51 131986511;1258076576841 -51 131986510;-2142904399217 -50 131986508;-27216184444793 -50 \
    131986506;-11475772947043 -48 131986504;5590119597885 -50 131986502;407930202699 -46 13198\
    6501;6945041439655 -50 131986499;-1264491563247 -51 131986498;-2567752365683 -51 131986447\
    \x3b9286998137273 -50 131986446;-496275203395 -49 131986444;-5048939986209 -50 131986442;-\
    28984694210559 -50 131986440;5040198862475 -50 131986438;28296313561869 -51 131986437;6802\
    090051305 -51 131986435;-114074779017 -51 131986434;-14834520832305 -51 131986432;10135747\
    307369 -51 131985904;28560626865973 -49 131985903;-10715262781651 -47 131985743;2011124844\
    005 -51 131985742;173110451161 -45 131985738;-55295801935363 -50 131985680;56102398891539 \
    -50 131985679;-4825601303491 -51 131985678;21493367739 -40 131985677;261465802522739 -52 1\
    31985676;-10478623820687 -49 131985674;355987014849 -46 131985673;53705271762275 -51 13198\
    5672;67994025095569 -51 131985615;26515321227091 -51 131985610;25937853978515 -51 13198560\
    8;9696261347889 -51 131985606;-18804297531639 -49 131985583;-54694164391177 -50 131985578;\
    -4530222157261 -46 131985576;-25704687407399 -51 131985574;3185161533887 -49 131985573;-59\
    654909392567 -50 131985520;-31516840517547 -49 131985519;-241295978854869 -51 131985514;77\
    174479491701 -51 131985513;41157278608465 -50 131985512;-7257654191847 -48 131985510;55319\
    563037331 -51 131985509;16122582367277 -50 131985508;147483896417013 -52 131985507;-224376\
    82628783 -49 131985487;-14271427642093 -51 131985482;-136436290845651 -51 131985480;-91216\
    60837087 -50 131985478;48011007019175 -51 131985477;310248917513 -45 131985475;21876570550\
    7 -45 131985474;31006925159265 -51 131984880;107392724596105 -51 131984879;23577499863041\
    1 -51 131984559;75191600388081 -50 131984554;-1392208381401 -52 131984549;99467747189471 -\
    51 131984496;178144470445579 -51 131984495;115519372826033 -50 131984490;74077282849399 -5\
    0 131984489;192234152076323 -52 131984488;-20590069294103 -50 131984485;57692604446493 -5\
    1 131984484;193513227534743 -52 131984483;19026415850697 -51 131984399;43128324907609 -51 \
    131984398;22410277477189 -50 131984396;24967366181299 -51 131984389;-49661688577951 -51 13\
    1984387;19445230666815 -50 131984385;4187271282375 -49 131984384;-8793636483813934800735 -\
    76 131923279;-637731151511070983183 -75 131923278;1638398899736201863007 -76 131923274;-26\
    29791102012627826547 -76 131923214;-7758495166454701401793 -77 131923213;-4123537998403622\
    020291 -77 131923210;-7748432153888501232265 -77 131923209;-541797098835008537171 -77 1319\
    23208;8742076757326986694545 -77 131923023;263424340518151874481 -77 131923018;94375350761\
    0637922259 -75 131923016;458408369827 -50 131923013;82083079232535 -52 131923010;485150704\
    6427999708631 -76 131922959;-372240277460847522285 -73 131922958;-1405676799164360817047 -\
    77 131922956;2055072212536052692725 -76 131922954;-340971586294483307415 -76 131922952;133\
    23334088831 -51 131922949;17403377738047 -51 131922947;1438653925089 -48 131922946;-156932\
    13121991 -51 131922945;101504212666757 -52 131922944;-19633146942171 -51 125828560;3528586\
    1378467 -51 125828558;21734521509213 -51 125828496;-13282639018397 -51 125828495;332069212\
    16815 -51 125828494;32068763678867 -52 125828492;9559877145959 -50 125828462;208312020835\
    7 -49 125828460;2559399598399 -48 125828459;1053880206533 -48 125828240;-6394595898735 -5\
    0 125828239;-4324629606369 -50 125828238;-21028888610051 -51 125828236;-3360494505063 -48 \
    125828235;-56580086502623 -51 125828234;22225014564045 -50 125828233;14677534411021 -49 12\
    5828229;-240246849465 -45 125828228;-6874878897171 -51 125828206;222978771113 -48 12582820\
    4;3436295957743 -51 125828203;52536607713883 -51 125828201;70850007355175 -52 125828200;12\
    246094397627 -49 125828196;-17382126741119 -51 125828195;-29800647812941 -50 125828144;-64\
    204163738427 -51 125828143;3615653071581 -49 125828142;7101688389829 -49 125828140;2579673\
    4421789 -51 125828139;-13292742381307 -49 125828138;-3373978748519 -48 125828137;331033445\
    44745 -51 125828136;-2107693754165 -47 125828135;19083937803453 -50 125828134;-89313081850\
    77 -51 125828133;-17667104027705 -51 125828132;18453628188245 -50 125828131;1505697260451\
    3 -51 125828130;-6590319414001 -50 125828129;-8414066570621 -50 125828110;-2667056842173 -\
    49 125828108;-4532928675531 -50 125828107;-3820784601971 -51 125828100;16193880101407 -50 \
    125828099;16256185125413 -50 125828097;-10475377354003 -51 125828096;16638071213289 -51 12\
    5827536;24294266923951 -51 125827534;-512187716381 -46 125827472;-8953315047479 -49 125827\
    471;-5332642254119 -51 125827470;73650599145593 -52 125827468;2361300031221 -47 125827438;\
    3311834103177 -51 125827436;2559399598399 -48 125827435;-9227794008955 -50 125827216;-2507\
    824121839 -47 125827215;3127797966157 -47 125827214;20416252831 -47 125827212;-56583600553\
    9 -48 125827211;-13926798823747 -50 125827210;15254563203415 -50 125827209;28228781408899 \
    -51 125827205;58515950636199 -51 125827204;-55821207841269 -51 125827182;22854728513813 -5\
    0 125827180;12324393623 -50 125827179;-60719636915903 -51 125827177;-43946953919563 -52 12\
    5827176;-2515898468781 -51 125827172;-1361995653597 -51 125827171;-6518201396983 -49 12582\
    7120;-19733728911663 -50 125827119;-966816529495 -47 125827118;-10268372998037 -51 1258271\
    16;2628982016687 -50 125827115;28023500842671 -51 125827114;45772950201673 -51 125827113;-\
    17853980366479 -50 125827112;2150046846383 -50 125827111;5639374904143 -49 125827110;-3299\
    4619250533 -51 125827109;-2050327382441 -48 125827108;-6409408966347 -51 125827107;3509067\
    338587 -50 125827106;-72852266475 -49 125827105;3129455599637 -48 125697552;4489651970403\
    7 -50 125697520;23572090781915 -49 125697519;2842193747019 -51 125697488;37011830129911 -5\
    1 125697487;10865212234957 -51 125697486;1088509821803 -48 125697424;2784836154821 -48 125\
    697423;35649366526277 -51 125697422;3688804495977 -51 125697420;-12751637710639 -51 125697\
    392;3884266387125 -50 125697391;8811293957711 -51 125697390;38960328595583 -51 125697388;-\
    19290123095 -44 125697387;9325836452001 -51 125697360;1112400934573 -50 125697359;43845930\
    416057 -51 125697358;13959907069037 -50 125697356;28446972277439 -51 125697355;-2882155759\
    631 -48 125697354;-8075286897917 -51 125697328;101290056297617 -51 125697327;-405226241750\
    87 -51 125697326;28244793068881 -51 125697324;30364571099413 -51 125697323;-8912301712015 \
    -51 125697322;4361826192827 -48 125697321;3656221733121 -50 125697296;-23975329315483 -51 \
    125697295;-6697569801369 -49 125697294;-217308043047 -50 125697292;40625021613989 -51 1256\
    97291;68461929225255 -51 125697290;27274264660667 -51 125697289;-24723128966113 -51 125697\
    288;17615134976579 -51 125697232;-49186606328545 -51 125697231;-6500652246735 -51 12569723\
    0;27013026281783 -50 125697228;38897571285379 -51 125697227;-39108814262645 -51 125697226;\
    -16668977294715 -51 125697225;21344969587861 -51 125697224;-21657229209301 -51 125697222;-\
    24121656001147 -51 125697200;-43166826553507 -50 125697199;-12189606762415 -49 125697198;-\
    3516488126977 -49 125697196;-39359775269143 -51 125697195;19374315425771 -51 125697194;-78\
    13431423593 -49 125697193;19120770653745 -51 125697192;-60655627306547 -51 125697190;-4585\
    080691219 -48 125697189;-245691007463 -49 125697168;-12847800266719 -50 125697167;22706375\
    834059 -50 125697166;-6438434955725 -49 125697164;-34994239137889 -51 125697163;1914489480\
    4199 -51 125697162;6928432333801 -51 125697161;16469787241765 -51 125697160;-1966961115526\
    9 -51 125697158;-33794671747303 -51 125697157;-14093852175445 -50 125697156;-179098968090\
    1 -50 125697136;-841376512071 -47 125697135;-1395076419815 -48 125697134;981663041163 -49 \
    125697132;1045296323077 -46 125697131;16694846796355 -49 125697130;-11811448873639 -49 125\
    697129;-2209212508827 -49 125697128;-11401132739141 -51 125697126;2042753372121 -48 125697\
    125;41064645355263 -51 125697124;-10747342418947 -51 125697123;20801572855195 -51 12569710\
    4;-5755482557699 -49 125697103;-37726956223811 -51 125697102;93522230120187 -51 125697100;\
    28887339539 -45 125697099;18581158531807 -51 125697098;-11665286114997 -50 125697097;-3990\
    494824843 -47 125697096;-654453414575 -47 125697094;14965417755609 -51 125697093;-28551373\
    796931 -51 125697092;-70345320939675 -51 125697091;-102936467561 -50 125697090;-2662703580\
    1653 -51 125697072;-3170117717983 -51 125697071;-5230586091637 -51 125697070;3851654843037\
    5 -51 125697068;481680531153 -50 125697067;-22468638606657 -50 125697066;-14146123944981 -\
    51 125697065;-13022034698009 -50 125697064;8615493743743 -51 125697062;16030036903377 -51 \
    125697061;-8452712828481 -51 125697060;39102019262167 -51 125697059;-14923628468939 -51 12\
    5697058;-6590319414001 -50 125697057;8775380844673 -51 125697040;-50465113962367 -51 12569\
    7039;-2455321660879 -49 125697038;-5978937674139 -49 125697036;4249757265755 -49 125697035\
    \x3b4354397028851 -49 125697034;13546228276751 -50 125697033;-12643419222415 -51 125697032\
    \x3b4352076137459 -51 125697030;-11402129124591 -49 125697029;-1169869753159 -46 125697028\
    \x3b58514178329955 -51 125697027;26345707168313 -50 125697026;32325977435383 -50 125697025\
    \x3b-18363115365943 -50 125697024;74768426083375 -51 125696528;87896660378675 -51 12569649\
    6;100432982860475 -51 125696495;-19096513277329 -50 125696464;1665237804283 -49 125696463;\
    117827851765 -48 125696462;8848100815141 -50 125696400;43438375023839 -51 125696399;109227\
    10620661 -50 125696398;15986108855247 -51 125696396;-3102730521061 -51 125696368;604906480\
    767 -51 125696367;27604582005119 -51 125696366;6225395370755 -49 125696364;-19290123095 -4\
    4 125696363;-57351532611473 -50 125696336;-31826561229203 -49 125696335;-8515761772645 -4\
    8 125696334;-9438947384457 -49 125696332;-19863502865795 -51 125696331;181882099223825 -5\
    1 125696330;-59977175899337 -51 125696304;-164631946275567 -51 125696303;33024745329511 -5\
    1 125696302;-17707815735015 -50 125696300;-15191570176799 -50 125696299;-4289648276973 -4\
    8 125696298;5369159384567 -50 125696297;8579249729077 -48 125696272;2912153452889 -50 1256\
    96271;-58933690762113 -50 125696270;79364451766905 -51 125696268;130683524675 -46 12569626\
    7;15862911082085 -51 125696266;56259636559883 -51 125696265;19974914966965 -51 125696264;6\
    0029817953681 -51 125696208;17378482011835 -50 125696207;-45104224633809 -51 125696206;584\
    0431488025 -51 125696204;-9228645554603 -50 125696203;-15621160045791 -49 125696202;-94888\
    78473179 -50 125696201;1239153545247 -49 125696200;-5527864692367 -51 125696198"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 512).take 508) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.rows).drop 0).take 508 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 508
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 685
    (certificateNumeral% "467924233792741143171480867566114728848662221376644391726834163469630\
    6147278896285199079713473380577970326299525983866685005664739951964311543780183615793906\
    3674239494638266726431864964522555508141938868548043661218977615399822182973408386883538\
    3670765611618891358112032665885990318737317999779019880748373")
    (EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.take 177)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 512).take 508) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-12308177273333 -50 125696176;-132888\
    42096659 -49 125696175;-236412981085 -44 125696174;1490815311141 -48 125696172;-2108165557\
    375 -51 125696171;-94143628884019 -51 125696170;97944855411973 -51 125696169;1551197616764\
    5 -51 125696168;-20022253806167 -50 125696166;-23398396679395 -50 125696165;1828313265473\
    3 -50 125696144;7855880926447 -49 125696143;41823647253939 -51 125696142;-3637103139963 -5\
    0 125696140;44482515338441 -51 125696139;-780723589003 -46 125696138;-34111052607131 -50 1\
    25696137;-23279801860441 -51 125696136;907548198779 -46 125696134;7553879629853 -49 125696\
    133;6595122378779 -51 125696132;12104771414241 -51 125696112;-6317962785349 -51 125696111;\
    -9326603501775 -49 125696110;12568622521263 -49 125696108;32200142024675 -51 125696107;-38\
    065071514205 -51 125696106;33862544982057 -50 125696105;-102866707017319 -51 125696104;-13\
    26349570555 -48 125696102;-9850359277249 -49 125696101;-18580023243841 -51 125696100;-3493\
    551133111 -47 125696099;-25429902603135 -50 125696080;-15890129351525 -51 125696079;-10731\
    479867341 -49 125696078;-1104243876543 -49 125696076;5130467796477 -51 125696075;241835634\
    43147 -51 125696074;2280679658053 -48 125696073;-51839151295159 -51 125696072;394941757374\
    9 -50 125696070;-88620632326541 -51 125696069;7942011186355 -48 125696068;-10173714527751 \
    -51 125696067;-1030740412479 -51 125696066;54204340080979 -51 125696048;16322291933301 -5\
    1 125696047;-24708451895245 -51 125696046;3427500619073 -51 125696044;-1189084529371 -50 1\
    25696043;-16438069508075 -51 125696042;14871929702939 -51 125696041;-39629422131891 -51 12\
    5696040;-2972721953951 -50 125696038;-1970615030503 -48 125696037;-16012575031653 -51 1256\
    96036;-44696246422281 -51 125696035;-58320878214477 -51 125696034;-72852266475 -49 1256960\
    33;17534791164345 -51 125695440;24416772807365 -50 125695438;83528563752127 -51 125695376;\
    54177121935487 -51 125695375;48014017344781 -50 125695374;44013090229571 -50 125695372;114\
    5099552671 -51 125695342;-8459244028205 -50 125695340;-1768174219863 -49 125695339;-189980\
    55977201 -50 125695152;-25724138040799 -51 125695151;3439556540117 -49 125695150;-54273957\
    71881 -48 125695148;-24276975256105 -50 125695147;-21986663547103 -50 125695145;-262583304\
    43321 -51 125695141;24149757558049 -51 125695120;-117072786673227 -51 125695119;3786894817\
    169 -49 125695118;-891191611025 -50 125695116;-15500919971381 -51 125695115;7412964253631 \
    -50 125695114;2499955712173 -49 125695113;-67181313581671 -51 125695109;34644535219627 -5\
    1 125695108;-57774916839991 -51 125695088;52744246943879 -51 125695087;-4034652482753 -51 \
    125695086;28480897765291 -51 125695084;6604134048857 -49 125695083;82597775965955 -51 1256\
    95082;-799289488263 -47 125695081;-50750942883455 -51 125695080;-15382167408853 -51 125695\
    077;1306842148169 -48 125695076;-27964489617359 -51 125695075;400827382797 -46 125695056;6\
    939627421433 -49 125695055;1650478278347 -47 125695054;9752171734397 -51 125695052;8884419\
    866725 -50 125695051;-20607157239979 -51 125695050;-1838247204967 -48 125695049;1638246884\
    261 -49 125695048;-18324779324323 -50 125695046;-31381805676035 -50 125695045;-17371256273\
    827 -51 125695044;10673273064749 -50 125695043;8052874458631 -51 125695042;2374595639885 -\
    49 125694990;-22829913389309 -51 125694988;1774851575887 -51 125694987;1166380645765 -46 1\
    25694981;3109234808797 -49 125694980;41943157954189 -50 125694979;-7300352410715 -51 12569\
    4978;5315466956493 -50 125694976;5349639851559 -48 125694416;8373084840051 -50 125694414;5\
    7160057154107 -50 125694352;99329289719871 -51 125694351;121672443820901 -51 125694350;130\
    173808439029 -51 125694348;21123191895349 -50 125694318;-3924642597397 -48 125694316;-1768\
    174219863 -49 125694315;-68688645902809 -51 125694128;-154737480355909 -51 125694127;-1111\
    68216302531 -51 125694126;-141431526256283 -50 125694124;-15270071929045 -51 125694123;-28\
    487954445241 -50 125694121;5180583384781 -49 125694117;-40970073406757 -50 125694096;-1946\
    388217519 -48 125694095;-49999694625615 -51 125694094;-54770472417433 -50 125694092;164435\
    250563 -50 125694091;-2437715807681 -51 125694090;-189396613353193 -51 125694089;-69475355\
    704875 -51 125694085;32474879826275 -49 125694084;-55865807897855 -51 125694064;1935385284\
    63 -49 125694063;7849731518271 -48 125694062;23067919642641 -50 125694060;3722184506473 -4\
    8 125694059;5375309249549 -50 125694058;33617246133775 -51 125694057;-12599251461729 -49 1\
    25694056;107407138362605 -51 125694053;-35127474977635 -50 125694052;-331908756919 -44 125\
    694051;-13297143535681 -51 125694032;-22631322515369 -51 125694031;27349251096083 -51 1256\
    94030;14250553062997 -51 125694028;14005128608773 -51 125694027;1148021287919 -48 12569402\
    6;-774970650387 -48 125694025;-16537961801449 -51 125694024;-3201679088051 -48 125694022;1\
    4949393759925 -51 125694021;-54357982246717 -51 125694020;-32237934510249 -51 125694019;40\
    4933191389 -51 125694018;74824986733625 -51 125693456;46867953731875 -51 125693424;1490015\
    46212269 -52 125693423;8277031429867 -48 125693392;-1086948357497 -51 125693391;6535542034\
    5407 -52 125693390;-8807800967867 -50 125693328;2343917722433 -51 125693327;-130481723537\
    5 -47 125693326;107811092743061 -52 125693324;-50941062566231 -51 125693296;1859161234765 \
    -51 125693295;-14484353670311 -51 125693294;7058719601099 -50 125693292;62365971788191 -5\
    2 125693291;-4994910771619 -47 125693104;-156019459610253 -51 125693103;63187444666917 -5\
    0 125693102;-11671731550149 -51 125693100;-94733301145797 -51 125693099;-280662929447417 -\
    52 125693098;685952246183 -50 125693093;-69000986349563 -51 125693072;-50743437981781 -50 \
    125693071;24318021845191 -51 125693070;-16170297593387 -50 125693068;-47255955300365 -51 1\
    25693067;-25272139463161 -50 125693066;2362208780601 -50 125693065;8558529787377 -50 12569\
    3061;-17397950456865 -51 125693060;2262778355921 -50 125693040;-160840321909981 -51 125693\
    039;-7216409341039 -50 125693038;-53666315151053 -51 125693036;48586994652577 -51 12569303\
    5;-35431798078335 -50 125693034;-56849337285805 -51 125693033;1714199514569 -51 125693032;\
    -134943254481533 -51 125693029;-3058565841881 -51 125693028;-17902841288195 -51 125693027;\
    35057084400359 -51 125692976;-11891396334751 -51 125692975;13195984212697 -51 125692974;54\
    554770706527 -51 125692972;23153493347299 -51 125692971;-30795124082905 -50 125692970;-700\
    74370729859 -51 125692969;-3136451279541 -47 125692968;90306027822653 -52 125692966;194329\
    00589345 -51 125692965;22283032116633 -51 125692964;41682386820891 -51 125692963;-21657229\
    209301 -51 125692961;42229687728651 -51 125692944;-3092166724449 -51 125692943;12170469956\
    773 -51 125692942;-6444267734389 -50 125692940;6880283765815 -51 125692939;-9015922320387 \
    -51 125692933;12893410245015 -51 125692932;-8443791924673 -50 125692931;16884170267003 -5\
    1 125692929;-978967398241 -47 125692928;25550626167118178128995 -77 125692432;-11842276032\
    964336150307 -77 125692400;2860372805137623683793 -76 125692399;1545042176392785027447 -7\
    6 125692368;-426245029813612067595 -72 125692367;64964447286271 -52 125692366;121907647815\
    691725455 -75 125692304;6334434044980412618065 -77 125692303;14448564661511 -50 125692302;\
    57032528687947 -52 125692300;2917544146834628966637 -76 125692272;25845472717798521429061 \
    -77 125692271;8057168600523 -51 125692270;-2617287445713 -48 125692268;129805335434053 -5\
    2 125692267;-41082146464535084980869 -77 125692080;-19698191133091004776841 -75 125692079;\
    -4168869961761382873591 -76 125692078;-321756248603455875595 -76 125692076;-56524143905662\
    99789009 -76 125692075;-4035439887882857653691 -76 125692074;2538153846735514640531 -75 12\
    5692069;12170816966336914010743 -77 125692048;-3348986575348670889789 -74 125692047;-27759\
    42621768950043277 -77 125692046;-858886818945421687279 -77 125692044;-46917789437509693615\
    31 -77 125692043;-21449458362396385707263 -77 125692042;-1092549494020111763 -69 125692041\
    \x3b-13945893097335163122575 -76 125692037;5776499951807768231195 -76 125692036;1684745105\
    5460961056599 -77 125692016;-808892395685249447817 -77 125692015;-813950166249189106405 -7\
    6 125692014;-6279416861002661528013 -77 125692012;824882425131154697207 -75 125692011;-282\
    0587801170011158551 -74 125692010;-4660681729981008318881 -77 125692009;-27880861773913284\
    42245 -76 125692008;-381254556478921494795 -77 125692005;5573993518566340182085 -76 125692\
    004;-5700214299592311712449 -76 125692003;1180718547651912607617 -76 125691952;51953764199\
    11552318489 -76 125691951;7999306596073 -51 125691950;8394696762853 -49 125691948;-2323774\
    382071 -50 125691947;1891997827261681475039 -76 125691946;7368579554631689054347 -76 12569\
    1945;-2193333992272572396279 -75 125691944;115467959448455 -52 125691942;58059544866565329\
    87681 -76 125691941;639231360430688549459 -75 125691940;22762808755389328754217 -77 125691\
    939;48678515581595 -51 125691937;506016924235 -47 125631952;25614492139877 -51 125631950;4\
    693249713423 -46 125631888;10539865229915 -49 125631887;119670423000545 -51 125631886;9018\
    9306804823 -51 125631884;3815235289977 -48 125631854;51896642082183 -51 125631852;56996381\
    43583 -51 125631851;-49743543002387 -51 125631792;43086430877381 -50 125631791;-4528669045\
    5895 -51 125631790;-27819833522435 -51 125631788;-25422997044411 -51 125631787;81128828423\
    91 -49 125631786;74018789424783 -51 125631785;-6655308559767 -49 125631758;73050257226987 \
    -51 125631756;-7755045501235 -50 125631755;-8547733038299 -50 125631753;-9674928051261 -5\
    1 125631752;-2139338915503 -48 125631632;-14742908730609 -51 125631631;-38027615320967 -5\
    1 125631630;-4933660609663 -47 125631628;-2846642944525 -49 125631627;5502137781259 -50 12\
    5631626;151907138685835 -51 125631625;-3379660069467 -47 125631624;-7396986521733 -49 1256\
    31621;-5603088143483 -49 125631620;46218703578229 -51 125631598;35331986353893 -51 1256315\
    96;3242817789115 -47 125631595;-62469546116575 -51 125631593;-51662007822717 -51 125631592\
    \x3b-46166295664681 -51 125631588;3233645363761 -48 125631587;11703455806703 -51 125631536\
    \x3b-466810719989 -49 125631535;-1688234803909 -51 125631534;3769343823859 -49 125631532;3\
    5500504441983 -51 125631531;28773449722079 -51 125631530;1418239851829 -50 125631529;-5154\
    243931145 -50 125631528;4596127156585 -48 125631525;-2944215736013 -49 125631524;-52997112\
    73463 -50 125631523;-5245876132539 -49 125631522;-102936467561 -50 125631521;-176527023670\
    17 -49 125631502;8518754457815 -51 125631500;-11042306323721 -51 125631499;-3943847764382\
    5 -50 125631497;12316634203263 -51 125631496;43059112923337 -51 125631492;3993601653359 -4\
    8 125631491;29508343083833 -51 125631489;387686269655 -51 125631488;143331963110723 -51 12\
    5630928;25345479599307 -49 125630926;122209241211827 -50 125630864;49817835861149 -51 1256\
    30863;183932878414947 -51 125630862;97577510419367 -51 125630860;-7134191844505 -51 125630\
    830;136642454284163 -51 125630828;5699638143583 -51 125630827;-76719158764377 -50 12563076\
    8;-199321769821283 -50 125630767;-32042792763819 -48 125630766;-112523864865207 -51 125630\
    764;-107711920731955 -50 125630763;103691586712075 -51 125630762;212367520571871 -51 12563\
    0761;-77654967699285 -51 125630734;37745737266727 -50 125630732;-23249444979561 -51 125630\
    731;-125505395623233 -50 125630729;-94893339260605 -51 125630728;-18609603960085 -49 12563\
    0608;9301844039423 -49 125630607;-120021456395891 -51 125630606;-189602817394107 -51 12563\
    0604;9605163579669 -49 125630603;-47316000143457 -50 125630602;-7990269692439 -48 12563060\
    1;-53550553426469 -51 125630600;-41196532818213 -51 125630597;3262124976977 -51 125630596;\
    41339428837291 -51 125630574;89672824032893 -51 125630572;69343801778319 -51 125630571;375\
    702122452345 -51 125630569;24212776568177 -51 125630568;2601101120287 -50 125630564;-28808\
    650580827 -51 125630563;-113807888893043 -51 125630512;-3893833218011 -49 125630511;-15676\
    866031539 -48 125630510;10932097808903 -49 125630508;-44936858676983 -51 125630507;5140650\
    3359469 -51 125630506;240746828285 -50 125630505;4748509338023 -50 125630504;-486000294742\
    41 -51 125630501;-8918121544797 -51 125630500;-17138169727515 -51 125630499;-4900571479049\
    1 -51 125630498;-1030740412479 -51 125630497;168202820210143 -51 125627920;7376099843457 -\
    51 125627888;4110268350879 -48 125627887;103683217130219 -50 125627856;61464847805681 -50 \
    125627855;18339868979 -41 125627854;177879796766161 -51 125627792;94917343366051 -50 12562\
    7791;57013603159451 -50 125627790;30468436031469 -51 125627788;-35412066192303 -51 1256277\
    60;32492669711563 -50 125627759;37740987884071 -50 125627758;-10668910750755 -51 125627756\
    \x3b14163901910009 -50 125627755;-41474689776491 -51 125627728;-45388373886807 -49 1256277\
    27;13016596571951 -50 125627726;9032192092885 -49 125627724;-144407822141701 -51 125627723\
    \x3b12223176567569 -50 125627722;31618990918823 -50 125627696;-92792292280565 -50 12562769\
    5;-24706957461553 -50 125627694;-32715306997447 -50 125627692;-57626167918309 -51 12562769\
    1;7983514272295 -47 125627690;-60378225935397 -51 125627689;-161554853372185 -51 125627664\
    \x3b-17793748229227 -48 125627663;2220812413753 -51 125627662;8281692056975 -50 125627660;\
    20293013278709 -50 125627659;-72468365675561 -51 125627658;-33076004121483 -49 125627657;-\
    48740275414971 -51 125627656;-8392986148617 -50 125627568;-85913325799369 -51 125627567;24\
    9150472084997 -51 125627566;64554386435119 -50 125627564;88764103092933 -51 125627563;-775\
    50425449211 -51 125627562;51134080168783 -50 125627561;-18507219613407 -48 125627560;42998\
    850183983 -51 125627557;-117698610792723 -51 125627536;-46573328127245 -49 125627535;87351\
    433040329 -50 125627534;-5580964816225 -49 125627532;-62704279353 -44 125627531;5249880953\
    3087 -51 125627530;1548316379367 -46 125627529;-24622765502387 -48 125627528;131924506551\
    7 -51 125627525;-8401158995765 -51 125627524;11369799732611 -49 125627504;-77445480185331 \
    -51 125627503;93552053950273 -51 125627502;25020498719941 -51 125627500;96152927603439 -5\
    1 125627499;-65886519898083 -51 125627498;2177304680861 -50 125627497;-144982963781517 -5\
    1 125627496;-8919921352165 -50 125627493;11765947305931 -51 125627492;12620984553131 -51 1\
    25627491;-5733734382111 -47 125627440;-5866629775891 -48 125627439;-259893365645 -46 12562\
    7438;29116643105131 -51 125627436;26352946027541 -50 125627435;-3912282721295 -48 12562743\
    4;14537636773721 -49 125627433;35249973044439 -51 125627432;1336548358011 -46 125627429;-7\
    057452760359 -48 125627428;-19919503219009 -51 125627427;8052874458631 -51 125627425;-2041\
    4570474007 -51 125627408;-18370771431 -39 125627407;-32217734732975 -51 125627406;-2268913\
    176333 -51 125627404;-15822001036505 -51 125627403;-508154654415 -50 125627402;-4692061156\
    5007 -50 125627401;4195899772827 -50 125627400;-29369244570999 -51 125627397;182936800963\
    5 -51 125627396;-5559771334209 -51 125627395;24562801615379 -51 125627393;-22556500393019 \
    -51 125627392;34639139326135 -50 125626734;20527549345479 -50 125626731;-15191784125750851\
    5373 -70 125626704;-14126952943769973970253 -75 125626702;-8632585033963571613175 -75 1256\
    26699;18690190617553055409301 -76 125626698;-9273799910545014276445 -77 125626667;-1535057\
    7217624761705455 -77 125626666;10598678083960352659535 -76 125626665;-33256200733300134214\
    063 -76 125626544;-69860616954005912091659 -77 125626543;17508962349327126461305 -76 12562\
    6542;7648497758389235877947 -75 125626539;1019829364423359820457 -77 125626538;-3584949555\
    7711339079591 -77 125626537;8598079268443966626853 -76 125626533;-5280956947936339144815 -\
    75 125626512;-15185644633881828973857 -75 125626511;12705762191088056990299 -77 125626510;\
    5305672009895622492437 -76 125626507;-299994572204964097041 -77 125626506;-120451849091691\
    9874621 -75 125626505;-24978265888687438889539 -77 125626504;-20422096960511303935711 -77 \
    125626501"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 1020).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.rows).drop 508).take 506 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 508 506
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 880
    (certificateNumeral% "119846208948965042657440440849561993147794565119308741113754827017466\
    0506998901568786270293491902242502794519140929526341675743022138932006997763089752520056\
    8304561457642335170185609381284567104524802353244987370201221874684387945933053378763899\
    2357042469332421874978849669306889277248185021002243934886734506")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 177).take 374)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 1020).take 506) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-547659349488706428229 -77 125626500;\
    8308313533232974565583 -75 125626475;3369763746319828257625 -75 125626474;4534985671595311\
    710917 -76 125626473;3764484318668028879571 -77 125626469;-11828221835370892206267 -77 125\
    626468;-929230710791216505825 -77 125626467;-6575796578196776663865 -75 125626416;52388077\
    11116681213909 -76 125626415;-19743647850821 -51 125626414;246025964935 -51 125626412;4276\
    3397409875 -49 125626411;5913014221234175436855 -75 125626410;-210585806052721266955 -74 1\
    25626409;-21961439430839876019763 -77 125626408;17634639084063871783149 -77 125626405;4192\
    4217877027816507 -70 125626404;13167270794857804201689 -77 125626403;37132290542237 -50 12\
    5626401;98309059578977 -51 125625808;606739618771697 -52 125625806;405207789098433 -51 125\
    625744;156754682428241 -51 125625743;1286794001149 -48 125625742;115866964915755 -52 12562\
    5740;38544303706671 -49 125625710;84926621163293 -50 125625708;152042034367307 -52 1256257\
    07;363930141484191 -51 125625488;-105739364615743 -51 125625487;57671813784239 -49 1256254\
    86;-109749093497521 -50 125625484;12454808868369 -51 125625483;41798752133239 -51 12562548\
    2;56480894247901 -51 125625481;5346745402887 -48 125625477;20644952318071 -50 125625476;13\
    9797026787319 -51 125625454;-94462531390187 -51 125625452;146432133247097 -51 125625451;-3\
    5705394004129 -48 125625449;-83172278688633 -52 125625448;-52149636278503 -50 125625444;-9\
    6352380282819 -51 125625443;-6483363336327 -51 125625358;-22800933126919 -50 125625356;315\
    7514089899 -49 125625355;-5045222719199 -47 125625348;1228447175279 -49 125625347;-5875811\
    22621 -50 125625344;19270904881139 -51 125566256;-970315323533 -50 125566254;3210616361844\
    7 -51 125566252;-2878994542421 -51 125566250;12295789917581 -51 125566249;-18872773145217 \
    -51 125566159;2734773838695 -49 125566154;6560260621263 -50 125566153;-3930485352879 -51 1\
    25566151;577131720777 -50 125566150;-6330967821245 -50 125566062;-3935238597965 -48 125566\
    060;924146737587 -47 125566059;-15134677518345 -51 125566057;-11877796063807 -50 125566054\
    \x3b-16578522944521 -50 125566052;-1424159182839 -51 125566051;2916663009955 -50 125565966\
    \x3b-30698136320031 -51 125565964;264634931301 -49 125565963;-6380845334863 -51 125565961;\
    -9443307986117 -51 125565958;6671517708043 -50 125565956;-22774177950261 -51 125565955;-48\
    7138406733 -51 125565953;4251247781291 -50 125565952;84481782977581 -51 125562352;26752789\
    465883 -49 125562351;13513140361989 -50 125562192;56349797352513 -51 125562191;36202554369\
    83 -49 125562190;18573559841373 -51 125562186;72949133517313 -51 125562160;613498555907 -4\
    9 125562159;-15470277206201 -50 125562158;27677837783651 -51 125562156;18760729603425 -50 \
    125562154;-9464211427585 -51 125562153;54311711968579 -51 125562096;977999247655 -49 12556\
    2095;39655700319645 -51 125562094;13384219993773 -50 125562092;8419822295591 -51 125562091\
    \x3b12465968843005 -51 125562090;-6324182253243 -51 125562089;3357990529125 -49 125562087;\
    9649249156377 -50 125562063;992008905943 -47 125562058;5424401039839 -49 125562057;-484149\
    2276125 -50 125562055;577131720777 -50 125562054;-27287910145199 -51 125562031;-3054544580\
    1537 -51 125562026;-389537740955 -44 125562025;-1982748097587 -50 125562023;-398573345587\
    7 -49 125562022;1706842614595 -50 125562021;17200133786619 -51 125561968;929037555905 -49 \
    125561967;117843742395 -47 125561966;9778511255311 -51 125561964;2559494926425 -49 1255619\
    63;1567009407507 -47 125561962;1077796145141 -47 125561961;-12555114572017 -50 125561959;-\
    53493054349265 -51 125561958;1448549089953 -50 125561957;-11640110028057 -49 125561956;201\
    84970012181 -51 125561955;-8630423034937 -51 125561872;-78530649760459 -51 125561871;-6218\
    422338491 -49 125561870;1839899696561 -49 125561868;34595180512647 -51 125561867;704896792\
    67833 -51 125561866;7329929086285 -50 125561865;-1796882223235 -51 125561863;-122785670103\
    9 -48 125561862;-42732291202157 -51 125561861;26168943906125 -51 125561860;4158482716229 -\
    50 125561859;1151600949987 -48 125561857;16643035274407 -51 125561856;24134694577849 -49 1\
    25560272;22400271743709 -49 125560270;184882652860645 -51 125560208;78800322618871 -51 125\
    560207;173005654997869 -51 125560206;58581753814817 -50 125560204;2850948826547 -47 125560\
    174;34982013507771 -51 125560172;21955701928279 -51 125560171;71328341712537 -51 125560112\
    \x3b47345080204563 -50 125560111;-1200274752157 -50 125560110;16715004172043 -48 125560108\
    \x3b-11233049784005 -51 125560107;21732183036407 -51 125560106;-23825780513227 -51 1255601\
    05;10429984384725 -51 125560016;63183443033813 -51 125560015;72075245850739 -51 125560014;\
    15828579836197 -51 125560012;66331963231191 -51 125560011;-12012382309591 -51 125560010;18\
    01211873779 -48 125560009;395365864369 -49 125560007;3357990529125 -49 125560006;-40965984\
    378385 -51 125559952;-86199973394809 -51 125559951;-82165246137379 -51 125559950;-70742219\
    711981 -50 125559948;-21177648854393 -50 125559947;-3195324976433 -46 125559946;-227370821\
    30181 -50 125559945;-9425226840387 -49 125559943;-9525793534221 -50 125559942;-55840872425\
    19 -47 125559941;-669298777815 -49 125559940;35336374955259 -50 125559918;36014486359679 -\
    50 125559916;6392151625295 -49 125559915;59068539462847 -51 125559913;28358582818573 -50 1\
    25559910;-130609347297917 -51 125559908;6704435800323 -51 125559907;2478047143171 -51 1255\
    59822;3665736890177 -51 125559820;-24063670174931 -51 125559819;13541854271637 -49 1255598\
    17;-8083793745431 -50 125559814;6321994785641 -49 125559812;36530894375299 -51 125559811;4\
    859771810405 -51 125559808;99132728931929 -50 125559088;572839820000477 -51 125559086;1203\
    39353539291 -51 125559084;-1952701844125 -50 125559082;94091983838555 -51 125559081;311691\
    343349689 -51 125558991;83422448864989 -50 125558986;1016669502931 -45 125558985;434418602\
    11765 -50 125558983;21955701928279 -51 125558982;65355288928669 -51 125558894;176002647856\
    871 -51 125558892;119865724795053 -51 125558891;-67095098418115 -49 125558889;972388224116\
    17 -51 125558886;-59391690673429 -49 125558884;-77514506545475 -50 125558883;-455345840019\
    5 -49 123731408;5937718197111 -51 123731406;4904117886403 -49 123731344;-24555343792757 -5\
    1 123731343;10206874284881 -51 123731342;281044844505 -50 123731340;-32881006073315 -51 12\
    3731088;32969334363957 -51 123731087;-1561253499861 -49 123731086;-16076139704491 -51 1237\
    31084;-712699370515 -46 123731082;-8660401690995 -51 123731081;46372081385143 -51 12373107\
    7;8219018430371 -51 123731076;33029169831627 -51 123731054;8142490641091 -50 123731052;521\
    8460528457 -48 123731049;17779353564145 -51 123731048;-21064556660147 -51 123731044;-13371\
    271268711 -50 123731043;-104251535987781 -51 123730992;-17784389713503 -49 123730991;41971\
    897540677 -51 123730990;-15790384520941 -49 123730988;-822512187483 -51 123730986;-2422506\
    1196219 -51 123730985;41611896719505 -51 123730984;5777806381759 -51 123730983;-9923544578\
    679 -50 123730982;-13521498955205 -51 123730981;9485764832479 -49 123730980;1907831213163\
    5 -51 123730979;45959781539289 -51 123730978;-101768470005 -50 123730977;14858197625585 -5\
    1 123730958;435022488975 -49 123730956;-27575494107999 -51 123730948;18619850891469 -51 12\
    3730947;3631253299943 -50 123730945;-10475377354003 -51 123730944;702762546601 -47 1237303\
    84;9478819989019 -50 123730382;9134638901531 -51 123730320;-7637677837705 -49 123730319;94\
    1300731445 -51 123730318;-458130481163 -47 123730316;-45855681929635 -51 123730064;-718830\
    72124567 -51 123730063;-2609977945075 -51 123730062;-21647651527979 -50 123730060;-2684225\
    0009629 -51 123730058;-1236529223109 -46 123730057;-13156321287091 -51 123730053;595855167\
    03707 -51 123730052;-37665214758441 -51 123730030;7074590887457 -50 123730028;-80244125100\
    529 -51 123730025;-40011664527 -48 123730024;27645067743073 -51 123730020;16594937207497 -\
    50 123730019;-12752596321733 -51 123729968;-564401511177 -44 123729967;-19033451178245 -5\
    1 123729966;-13657973964465 -50 123729964;1225409861189 -48 123729962;14394674397383 -49 1\
    23729961;-19458327144901 -50 123729960;4967614243243 -50 123729959;-9247951469793 -51 1237\
    29958;-29477567445121 -50 123729957;-13507517362491 -51 123729956;18934334701065 -50 12372\
    9955;22146885271679 -50 123729954;-501159321909 -49 123729953;27095330509173 -51 123600400\
    \x3b9271237825559 -49 123600368;23550405161479 -50 123600367;-14629097291879 -50 123600336\
    \x3b53393887776113 -51 123600335;13125848638753 -51 123600334;16821878089683 -51 123600272\
    \x3b-1127316305509 -49 123600271;1021669722699 -48 123600270;1977879122897 -49 123600268;-\
    46146577771229 -51 123600208;-22873276587 -44 123600207;3037773541071 -49 123600206;-25423\
    75155201 -48 123600204;-3651110081859 -50 123600202;-7937941692977 -50 123600176;826332534\
    1063 -50 123600175;-482968045397 -47 123600174;1732495678099 -51 123600172;-1586031046590\
    3 -49 123600170;31857376175245 -50 123600169;-3905015027779 -47 123600144;-25230605056035 \
    -50 123600143;29814877920249 -50 123600142;-51057340314467 -51 123600140;74049395719049 -5\
    1 123600138;21541721982263 -51 123600137;4593556407555 -51 123600136;12292601992877 -50 12\
    3600080;1497768690293 -49 123600079;42839653078967 -51 123600078;1123952900747 -49 1236000\
    76;-56731431116261 -51 123600074;13043093918725 -51 123600073;33507776283455 -51 123600072\
    \x3b2769766262871 -51 123600070;6847897971863 -49 123600048;-18571635978527 -51 123600047;\
    -129709942871 -43 123600046;10540981713913 -50 123600044;8927316156143 -50 123600042;-5877\
    765558181 -50 123600041;31744070516735 -51 123600040;-9081989973983 -51 123600038;-2908253\
    0919181 -51 123600037;41344810448899 -51 123600016;-12059366384715 -50 123600015;-34725081\
    55541 -48 123600014;43766585026037 -51 123600012;17283010861433 -50 123600010;294372524714\
    71 -50 123600009;6319752094101 -49 123600008;4848110158609 -51 123600006;-17893199365407 -\
    50 123600005;-708489388185 -51 123600004;-25084590482841 -51 123599984;240615170831 -46 12\
    3599983;213384809 -46 123599982;-12937476707255 -51 123599980;100202797450893 -51 12359997\
    8;2095687487103 -50 123599977;25389443526813 -51 123599976;553687646281 -51 123599974;1615\
    5510726341 -50 123599973;-8885290223967 -51 123599972;-17839065376319 -51 123599971;-16787\
    740376431 -51 123599952;-7819023424807 -50 123599951;-60006124951953 -51 123599950;6047707\
    3358467 -51 123599948;-8810166759079 -49 123599946;-1878094847023 -51 123599945;-457366454\
    47311 -51 123599944;32780803240161 -51 123599942;16050808912027 -51 123599941;-44948481114\
    995 -51 123599940;-50534670732743 -51 123599939;2920672439777 -50 123599938;597720058173 -\
    51 123599920;-14085768047065 -50 123599919;1774374788005 -49 123599918;-2601194196095 -47 \
    123599916;-7461203154865 -51 123599914;-33954016648279 -51 123599913;-3273451990997 -51 12\
    3599912;-26145575161671 -51 123599910;39519755785191 -51 123599909;66496161337343 -51 1235\
    99908;4919430511137 -48 123599907;2681886074721 -51 123599906;-101768470005 -50 123599905;\
    18298934082093 -50 123599888;-59287060093057 -51 123599887;-289644052677 -48 123599886;-30\
    579077059753 -51 123599884;-21434533000975 -51 123599882;-1630789747607 -50 123599881;-205\
    76937170197 -50 123599880;21942512198171 -51 123599878;-565887087629 -45 123599877;-943716\
    7121905 -50 123599876;15209802293837 -50 123599875;23928732377359 -51 123599874;1980947559\
    283 -47 123599873;-18363115365943 -50 123599872;87331197619381 -51 123599376;4977463448687\
    9 -51 123599344;17427101315131 -50 123599343;-290371427381 -50 123599312;-5173399090783 -5\
    0 123599311;4863451509889 -50 123599310;39987789853829 -50 123599248;2482218805739 -50 123\
    599247;22300447286581 -51 123599246;-11650190146631 -51 123599244;-39273360276447 -51 1235\
    99184;-115426253531865 -51 123599183;-69834302156629 -50 123599182;-41849638930691 -51 123\
    599180;161386833734359 -51 123599178;10363718031535 -51 123599152;-3445844695567 -46 12359\
    9151;-11108013569947 -51 123599150;-2340855934293 -47 123599148;-1685293003049 -47 1235991\
    46;40325453296843 -51 123599145;-13919584734367 -48 123599120;-91698684301653 -51 12359911\
    9;-132210579233213 -51 123599118;-8185855278479 -50 123599116;66422056728875 -50 123599114\
    \x3b2044395020133 -48 123599113;90655094150989 -51 123599112;6119645616035 -47 123599056;5\
    919270874875 -51 123599055;-17482102893523 -50 123599054;-1008971690289 -47 123599052;-873\
    2793869911 -48 123599050;-111767321175 -45 123599049;-40971908800067 -51 123599048;-509527\
    2972577 -49 123599046;-3138235862381 -49 123599024;36047341786619 -51 123599023;1758117451\
    5433 -51 123599022;-14168529196201 -51 123599020;-104771814667933 -51 123599018;8407268411\
    379 -48 123599017;2796600721503 -51 123599016;-16697714905209 -51 123599014;-2144300130648\
    1 -51 123599013;39457190609631 -51 123598992;113732582943707 -51 123598991;-2207308115905 \
    -48 123598990;-41625165965145 -51 123598988;32130342033 -43 123598986;-108304041579135 -5\
    1 123598985;3204740557907 -51 123598984;32500103530539 -50 123598982;-12525266509497 -51 1\
    23598981;2280951353379 -48 123598980;72926221050787 -51 123598960;10903173578889 -50 12359\
    8959;-11228270309719 -50 123598958;53392609303657 -51 123598956;-25730236696197 -50 123598\
    954;49763740394569 -50 123598953;-36618905900637 -51 123598952;-77275248233797 -51 1235989\
    50;8209803962583 -50 123598949;-8158689789881 -51 123598948;20460812012813 -51 123598947;4\
    857176429809 -49 123598928;-13216777101473 -51 123598927;-6464758367075 -48 123598926;2915\
    636257783 -49 123598924;32957788093845 -51 123598922;2892680072759 -48 123598921;726289357\
    0373 -51 123598920;1872142292637 -48 123598918;-6094825086805 -48 123598917;6556709859901\
    5 -51 123598916;37980030956167 -51 123598915;-7306586021633 -51 123598914;24549844512827 -\
    49 123598896;41149048360045 -51 123598895;-12035325373053 -51 123598894;599977946487 -50 1\
    23598892;17977494172849 -50 123598890;-27200037571013 -50 123598889;-2305255342159 -48 123\
    598888;-4744252284793 -51 123598886;-20753916934265 -50 123598885;-38988325551327 -51 1235\
    98884;7737597871601 -49 123598883;746186332109 -49 123598882;-501159321909 -49 123598881;-\
    5954389696937 -51 123598288;-1530014322519 -50 123598286;53328827979769 -50 123598224;2525\
    0421002895 -51 123598223;26345978026423 -51 123598222;62567660503853 -51 123598220;-105480\
    9486357 -46 123598000;1763877033081 -49 123597999;20433640693373 -50 123597998;-3990903585\
    1849 -50 123597996;-7726336758859 -48 123597993;6122193814805 -51 123597989;3885125917338\
    5 -50 123597968;-97184596242515 -51 123597967;-1285726015 -37 123597966;59681450288411 -5\
    1 123597964;4367915255311 -48 123597962;31201199024495 -50 123597961;-33966462508515 -50 1\
    23597957;39599559867611 -51 123597956;-68854448647605 -51 123597936;21694590812147 -51 123\
    597935;-33365190345221 -51 123597934;20829062837183 -51 123597932;26240920552001 -49 12359\
    7930;716058202263 -50 123597929;-26428943139735 -51 123597928;-9211826820199 -49 123597925\
    \x3b48123604575303 -51 123597924;-5374485542855 -49 123597923;-13135660149169 -50 12359790\
    4;-10718614078499 -50 123597903;15039450437283 -51 123597902;11357710652659 -50 123597900;\
    -4456592189633 -48 123597898;-15913822685795 -50 123597897;1587521948767 -48 123597896;-10\
    270725325879 -50 123597894;-17633319788935 -51 123597893;-1157993577669 -47 123597892;1169\
    9606874647 -50 123597891"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 551).take 165) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.rows).drop 39).take 165 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 39
    165 EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 1526).take 505) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.rows).drop 502).take 505 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 502 505 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 670
    (certificateNumeral% "430059763434299831774369526215359104468456013726894742865604645068583\
    983641071979228763062022249056073889723160787065513")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 551).take 165)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 1526).take 505) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8440033739793 -51 123597890;29770242\
    48593 -49 123597838;-11594829986875 -49 123597836;968775652947 -49 123597829;-239183846490\
    5 -50 123597828;69742242007111 -51 123597827;12468687938571 -51 123597826;5315466956493 -5\
    0 123597824;14502534926139 -51 123597264;33758384118445 -50 123597262;9298486830237 -48 12\
    3597200;65464293817253 -51 123597199;7439628849989 -51 123597198;48019813711833 -51 123597\
    196;-20331865114487 -51 123596976;-112260454009505 -51 123596975;8925146104281 -49 1235969\
    74;-218968149346367 -51 123596972;-29526710725487 -51 123596969;22746862721443 -50 1235969\
    65;-3064886473455 -47 123596944;-30239723482951 -51 123596943;4779434698453 -48 123596942;\
    -19968605122867 -50 123596940;226939328487 -47 123596938;-43606615707269 -49 123596937;-57\
    788894324723 -51 123596933;91747414625171 -51 123596932;-6628389046607 -48 123596912;21648\
    528489203 -51 123596911;-105788016753327 -51 123596910;-18817561645717 -49 123596908;15955\
    37466527 -46 123596906;83310686699529 -51 123596905;-13348137448055 -51 123596904;52069500\
    696533 -51 123596901;11737257783247 -50 123596900;45197643504319 -51 123596899;20601352423\
    261 -51 123596880;-23083320305609 -51 123596879;875311388865 -49 123596878;11292355204779 \
    -49 123596876;423853571965 -51 123596874;-9214167004675 -51 123596873;-1353865738889 -46 1\
    23596872;-2953326933151 -49 123596870;-5672530597719 -49 123596869;-84619323783389 -51 123\
    596868;-10443607867653 -48 123596867;2601580786779 -51 123596866;5341774873191 -50 1235963\
    04;-39802747369495 -50 123596272;29318001215991 -50 123596271;18727051443389 -50 123596240\
    \x3b19662108932151 -50 123596239;3594065220821 -50 123596238;6350017949801 -50 123596176;-\
    4210992805673 -49 123596175;-2033516503289 -51 123596174;3674713401289 -50 123596172;-7354\
    9714363853 -51 123595952;-18839327989793 -49 123595951;28962150163303 -49 123595950;713221\
    9334321 -50 123595948;-48103256657609 -51 123595946;807947622357 -45 123595941;-2292668977\
    8267 -49 123595920;-77853751399653 -51 123595919;10130391014801 -50 123595918;202809188287\
    1 -50 123595916;-18053645815071 -51 123595914;-44639895053533 -51 123595913;-286081483574\
    1 -48 123595909;31777437554103 -51 123595908;-102160328318745 -51 123595888;-5893614660681\
    3 -51 123595887;55161952835895 -50 123595886;-82573902202677 -51 123595884;-4984727725889\
    7 -51 123595882;-9765116916479 -50 123595881;-20893679745869 -51 123595880;-1052393893601\
    3 -48 123595877;-185799896295 -45 123595876;454559583337 -47 123595875;81617718375659 -51 \
    123595824;12337612762361 -51 123595823;3982627345155 -50 123595822;1627390159327 -47 12359\
    5820;-7608309842755 -51 123595818;-107277406563979 -51 123595817;-49121261378069 -51 12359\
    5816;-6298486004313 -51 123595814;-9208418291337 -50 123595813;23955840608327 -51 12359581\
    2;723777321107 -45 123595811;2769766262871 -51 123595809;15284406550401 -51 123595792;-308\
    6280348537 -50 123595791;6588675382695 -50 123595790;-2837530456325 -49 123595788;-3068602\
    2718503 -51 123595781;2660147072549 -50 123595780;-37687804953649 -51 123595779;8024917999\
    33 -48 123595777;-978967398241 -47 123595776;18444179323363 -49 123534800;-2706336270305 -\
    50 123534798;-17023780952211 -48 123534640;17623483001327 -51 123534639;66719006856369 -4\
    8 123534638;-104760364147487 -51 123534636;76476020498089 -51 123534634;137974549466425 -5\
    1 123534633;53314613795959 -51 123534606;191323329847321 -51 123534601;-8887622478125 -51 \
    123534600;-24364774171665 -51 123534384;-58725069093817 -51 123534383;-78773449065289 -51 \
    123534382;-35486728423383 -51 123534380;-8706958213953 -49 123534378;89091216829295 -51 12\
    3534377;-10656638093715 -50 123534376;24225909793279 -50 123534373;8647239020569 -51 12353\
    4372;-26761207866387 -50 123534370;-5088494917233 -51 123534369;-160323356972485 -51 12353\
    4350;49953457581061 -51 123534348;-25751163013927 -50 123534345;-4089690540627 -51 1235343\
    44;122060659908541 -51 123534340;550692149873 -46 123534339;-8529785832137 -50 123534337;1\
    4262771009337 -50 123534336;-4879252255555 -50 123469264;-8168868182949 -50 123469262;-174\
    48257792441 -51 123469200;11044257956017 -51 123469199;2805476151685 -49 123469198;-284415\
    33480973 -51 123469196;393672070329 -50 123469104;-885861289379 -45 123469103;256545242964\
    5 -49 123469102;-10340440042525 -51 123469100;-15044998490855 -50 123469098;44761258477 -4\
    9 123469097;-3853443923639 -50 123469008;-12637387789479 -51 123469007;-4312054604075 -51 \
    123469006;-19193304594461 -51 123469004;3539352903983 -50 123469002;6055366485061 -51 1234\
    69001;2751371942235 -50 123468999;3691562373631 -51 123468998;14619865898463 -50 123468944\
    \x3b-9179567190421 -49 123468943;48471087031577 -51 123468942;24131195850587 -51 123468940\
    \x3b42987746870289 -51 123468938;-2663729673427 -50 123468937;892874428251 -46 123468935;-\
    396234896951 -48 123468934;-19341020788391 -50 123468933;-87426077487 -43 123468932;915371\
    1379443 -50 123468910;-24964815805377 -51 123468908;8911946071 -47 123468905;260197430043 \
    -47 123468902;-17946825287045 -50 123468900;16292727203385 -51 123468899;19807360445861 -5\
    1 123468848;18859973378565 -50 123468847;12133972469285 -51 123468846;15100808556329 -51 1\
    23468844;33579054341701 -51 123468842;-29131227818095 -51 123468841;4275058956125 -50 1234\
    68839;-9134278009603 -51 123468838;11659138041 -42 123468837;-70388462404229 -51 123468836\
    \x3b2262092514429 -50 123468835;11317998763909 -50 123468834;-8166252771949 -51 123468833;\
    27569548757189 -51 123468814;-4960965350805 -49 123468812;-13757131638287 -51 123468809;-1\
    3085193282355 -51 123468806;-15146322669445 -50 123468804;-7899930255705 -50 123468803;-12\
    594198059239 -51 123468801;4251247781291 -50 123468800;33398768471 -43 123468240;222603718\
    4765 -48 123468238;19054495949449 -51 123468176;-6163057920849 -50 123468175;-579657467682\
    1 -51 123468174;15420568879981 -50 123468172;20695905839007 -50 123468080;20238200753089 -\
    50 123468079;3777645120977 -49 123468078;30467206895207 -49 123468076;94169746547133 -51 1\
    23468074;48607646806447 -50 123468073;7225253912705 -50 123467984;8145354458851 -50 123467\
    983;35087985956673 -51 123467982;-30092405103643 -51 123467980;58485711808531 -51 12346797\
    8;6602683366567 -49 123467977;-3120152985119 -50 123467975;1287049681487 -49 123467974;909\
    8470111721 -50 123467920;5204150746055 -51 123467919;-9086015525367 -51 123467918;19211233\
    177627 -51 123467916;64838370366213 -51 123467914;-7817493634101 -50 123467913;31723159304\
    993 -51 123467911;5307736555003 -48 123467910;-35469182043599 -51 123467909;1579857233398\
    1 -51 123467908;6248115156099 -50 123467886;-4661304506215 -49 123467884;-60370484907509 -\
    51 123467881;5478922753825 -51 123467878;-26506982943473 -51 123467876;-1109277327427 -50 \
    123467875;44631195511189 -51 123467824;-10130798441877 -51 123467823;12359396717769 -51 12\
    3467822;767224862401 -51 123467820;-334362076903 -50 123467818;-19437150126591 -51 1234678\
    17;28190111597719 -51 123467815;11842156192829 -51 123467814;-1039543071363 -48 123467813;\
    249780828871 -50 123467812;-1144356412333 -50 123467811;1166580303235 -48 123467810;242870\
    4764257 -50 123467809;112316853951541 -51 123465232;61641517643045 -50 123465200;274598023\
    86087 -50 123465199;9719516143877 -50 123465168;15771733304039 -50 123465167;-854280672642\
    5 -51 123465166;4551154768275 -47 123465104;6945929394411 -49 123465103;-6130730274571 -5\
    1 123465102;-33734456342187 -51 123465100;-8132630408365 -51 123465040;42845616146859 -51 \
    123465039;-31907712851691 -51 123465038;548986084681 -51 123465036;19365967155281 -51 1234\
    65034;37739923261709 -51 123465008;7283319366943 -51 123465007;2086991531821 -50 123465006\
    \x3b17234092486781 -51 123465004;-26111296007227 -51 123465002;-15477228567213 -51 1234650\
    01;20271446926843 -50 123464944;22708568411253 -51 123464943;482759846197 -50 123464942;-1\
    1543920826761 -51 123464940;10950331449721 -50 123464938;-7029691411791 -51 123464937;-272\
    20219670783 -51 123464935;24813555401091 -50 123464912;10271127976047 -51 123464911;-10486\
    438502647 -51 123464910;4609962043579 -50 123464908;12551408603925 -51 123464906;535879850\
    01 -48 123464905;-11158813800327 -50 123464903;3691562373631 -51 123464902;-5436914385633\
    9 -51 123464880;-11728012657595 -49 123464879;10656759718773 -51 123464878;-8382495972985\
    9 -51 123464876;-11214455074451 -49 123464874;-13469467937181 -51 123464873;-5748001529530\
    9 -51 123464871;182487085435 -48 123464870;24960746671345 -51 123464869;5171500737823 -49 \
    123464848;1164252512923 -48 123464847;19807400798235 -51 123464846;2826569833171 -47 12346\
    4844;31397717674751 -51 123464842;-1503404604061 -50 123464841;-35881625896505 -51 1234648\
    39;-447040625455 -46 123464838;12660255720337 -49 123464837;-14610927058745 -51 123464836;\
    -49095576852801 -51 123464816;-3879915365651 -47 123464815;-14279141701817 -51 123464814;6\
    131603178195 -49 123464812;6972955492223 -51 123464810;4425813100915 -48 123464809;-832622\
    61804699 -51 123464807;701828559569 -51 123464806;3715066963931 -49 123464805;-19338229918\
    1 -47 123464804;-29905855436005 -51 123464803;-1899764613739 -51 123464752;-2039700429039 \
    -49 123464751;19779294528705 -51 123464750;-5184116004163 -50 123464748;-5156334255233 -5\
    0 123464746;-5585477056205 -50 123464745;20765246569685 -51 123464743;-10413494885483 -51 \
    123464742;-802318430171 -50 123464741;-16112807358261 -51 123464740;14967520046275 -51 123\
    464739;13072168196573 -51 123464737;-9739124759071 -50 123464720;-1382606897611 -47 123464\
    719;-1571890056195 -48 123464718;18914416467913 -50 123464716;33992145087293 -51 123464714\
    \x3b-12864225261597 -50 123464713;-19193533216215 -51 123464711;-12038186734519 -50 123464\
    710;-19030100768521 -51 123464709;19968777657923 -50 123464708;6824936835281 -49 123464707\
    \x3b10729893851657 -50 123464705;16643035274407 -51 123464704;44161605794737 -50 123464208\
    \x3b-16639079355965 -50 123464176;73338884277561 -51 123464175;107544430870247 -51 1234641\
    44;51441815695797 -50 123464143;22449849330829 -51 123464142;48684724503013 -50 123464080;\
    108377771224333 -51 123464079;13288796585485 -51 123464078;12413883072877 -51 123464076;91\
    171772564857 -51 123464016;156079879636187 -51 123464015;88241413172981 -51 123464014;2522\
    7141953901 -51 123464012;44313883418719 -51 123464010;143682494348541 -51 123463984;132998\
    52699237 -49 123463983;143422857461109 -51 123463982;66719064295337 -50 123463980;10375698\
    4680255 -50 123463978;48719952864181 -50 123463977;735564769569 -46 123463920;-13575931586\
    739 -51 123463919;-11558077320521 -49 123463918;2766099235073 -49 123463916;-2631120141172\
    7 -49 123463914;41699812688869 -51 123463913;-5484913967091 -48 123463911;15281883709665 -\
    51 123463888;-44600617103877 -51 123463887;20032192232505 -50 123463886;-29996581282205 -5\
    1 123463884;25657358967835 -51 123463882;20554721951767 -51 123463881;-11163353072587 -51 \
    123463879;1287049681487 -49 123463878;-96745712033999 -50 123463856;51955661955583 -50 123\
    463855;17620146085233 -49 123463854;-79220524901253 -51 123463852;-2788548268823 -50 12346\
    3850;-17096758802349 -51 123463849;-17338399020177 -49 123463847;-62697467699499 -51 12346\
    3846;47051868676501 -50 123463845;-14236216648209 -49 123463824;9645937001827 -51 12346382\
    3;3417400839571 -50 123463822;19526487167577 -50 123463820;1273995322225 -50 123463818;139\
    7001655941 -51 123463817;-38396130127899 -51 123463815;3461531566339 -50 123463814;-150390\
    593786113 -51 123463813;-1941144228277 -48 123463812;-9026495689075 -46 123463792;-2757860\
    0280857 -49 123463791;-45694045462523 -51 123463790;-89706071336317 -51 123463788;-2279751\
    86572429 -51 123463786;-45711003691305 -49 123463785;-102028885603465 -51 123463783;329443\
    16767499 -50 123463782;57645574236067 -51 123463781;-58623072614465 -49 123463780;63173167\
    67569 -51 123463779;65149442589337 -51 123463728;73893661974453 -51 123463727;143257671514\
    1 -50 123463726;-1204524836601 -51 123463724;82661852714391 -51 123463722;91908279320057 -\
    51 123463721;-1348362578913 -48 123463719;1475105330057 -48 123463718;1561932799707 -47 12\
    3463717;42467627416415 -50 123463716;42674891997033 -51 123463715;-6289092634993 -50 12346\
    3713;150787071350073 -50 123463120;189954057538715 -51 123463118;165675061367979 -50 12346\
    3056;-114155972502295 -51 123463055;-253466458066363 -50 123463054;26853698135455 -50 1234\
    63052;139830723655335 -51 123462960;39656584316515 -49 123462959;-106269931691077 -50 1234\
    62958;91083089226437 -50 123462956;-39665296852143 -51 123462954;-24236231476907 -51 12346\
    2953;51127185331817 -50 123462864;94920650379361 -51 123462863;70470890035431 -49 12346286\
    2;-159253277225479 -51 123462860;-58529654163351 -51 123462858;14713701395379 -51 12346285\
    7;-63038623979409 -51 123462855;748663733703 -47 123462854;92616462547169 -51 123462800;-1\
    099009538448621 -51 123462799;50042982528179 -50 123462798;-179570702965065 -50 123462796;\
    -299010652287815 -51 123462794;23208620943415 -51 123462793;77453013667707 -51 123462791;-\
    265501921659347 -51 123462790;122677552550487 -50 123462789;-18387880603035 -49 123462788;\
    8496344675481 -49 123462766;12034942215605 -49 123462764;24750322119639 -49 123462761;-171\
    87180178197 -48 123462758;-29352009113559 -51 123462756;-13608183719805 -48 123462755;-107\
    641853517197 -51 123462670;151290612983353 -51 123462668;47041995810279 -51 123462665;-903\
    83079109 -46 123462662;-64191996519907 -51 123462660;-5227899405659 -50 123462659;22321101\
    62947 -48 123462656;114319276878553 -50 123462096;197811902165837 -51 123462094;7390123725\
    44995 -50 123461840;64116657134665 -47 123461838;30742702547055 -49 123461834;-51782866522\
    077 -50 123461833;11240869872605 -49 123461831;-1250567276231 -49 123461830;16345028254936\
    3 -49 123461776;77591196027421 -49 123461775;1177212562255703 -51 123461774;42956264435320\
    7 -51 123461772;378392666633969 -50 123461770;79768312894903 -49 123461769;114467429835409\
    9 -51 123461767;689416913498553 -51 123461766;534156940990251 -51 123461765;57402395225699\
    7 -51 123461764;237643914686807 -50 123461742;-89461062618739 -49 123461734;5108171021513\
    9 -50 123461732;-200215005174185 -51 123461731;16542982697 -48 123338224;8049568546315 -5\
    1 123338223;-12484111536221 -50 123338064;-364963011269 -47 123338063;-7078540056759 -49 1\
    23338062;-6365030105787 -51 123338058;14116697453013 -51 123338032;-6009084120297 -50 1233\
    38031;-22340012776309 -50 123338030;-10176113962335 -51 123338028;29307440301249 -51 12333\
    8026;-19034235091761 -51 123338025;2632807510451 -51 123337935;6458801660791 -49 123337930\
    \x3b-13419076724105 -49 123337929;-2426357641347 -50 123337926;-1520826018871 -50 12333790\
    3;21308456334339 -51 123337898;96898603445 -51 123337897;-3863892008799 -50 123337894;1161\
    5657432135 -51 123337893;-28500037542633 -50 123337840;-19988307526571 -51 123337839;-8615\
    97903929 -49 123337838;-4772383992667 -50 123337836;9421120878613 -51 123337834;-155822691\
    5931 -49 123337833;-10611644982579 -50 123337830;-11159584007449 -49 123337829;-9567677400\
    393 -50 123337828;-7026218222987 -49 123337827;-4277601932297 -50 123337807;-161962449681\
    1 -47 123337802;14589310377337 -51 123337801;8435879948407 -51 123337798;968242455009 -47 \
    123337797;-12813038827707 -50 123337795"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 716).take 310) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows).drop 204).take 310 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 204 310
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 2031).take 505) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows).drop 495).take 505 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 495
    505 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 815
    (certificateNumeral% "457166521344160517280222887753952703797324685512690908180944213253970\
    1705015759656464422437636419172130779136416789299182355135335982438783342913907156963995\
    7091983700116178777434372913252186331226089214071665714324296788510809446103560596121652\
    6022848817555324745820942304398992645504543011277750228309")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 716).take 310)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 2031).take 505) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8791519215289 -51 123337794;427496068\
    8515 -50 123337744;9861079809073 -50 123337743;18645982613707 -51 123337742;-245998853963\
    9 -50 123337740;18935200848819 -51 123337738;15710302544223 -51 123337737;-7331677132313 -\
    50 123337734;-2972217024961 -51 123337733;-21794935193235 -51 123337732;-48422520822353 -5\
    1 123337731;991676928953 -48 123337730;830407045207 -49 123337729;-8166252771949 -51 12333\
    7728;-5468232751871 -51 123336208;144127435587 -48 123336176;-6662594773073 -51 123336175;\
    13933385031517 -51 123336144;5464042911395 -48 123336143;9017397242171 -48 123336142;-2238\
    2001156067 -51 123336080;-27324495146237 -50 123336079;54741520903497 -51 123336078;138783\
    35329345 -51 123336076;1634806574009 -48 123336016;3893523159657 -48 123336015;37195302349\
    307 -51 123336014;8782758105041 -50 123336012;-15731216754585 -51 123336010;-271769183079\
    5 -49 123335984;-21006155419595 -51 123335983;15657169621115 -51 123335982;15766538193285 \
    -51 123335980;8806658500547 -50 123335978;-4500514171223 -51 123335977;194186113361 -46 12\
    3335888;-16381188544309 -51 123335887;178348766501 -46 123335886;-10448389415501 -50 12333\
    5884;618753970537 -48 123335882;-6303675169757 -50 123335881;-146664737433 -51 123335878;1\
    6446776512835 -51 123335856;14712020049477 -51 123335855;37412885812325 -51 123335854;8821\
    2831162387 -51 123335852;15269929850141 -51 123335850;-5523876784189 -48 123335849;-142237\
    45634461 -50 123335846;-16691397536255 -50 123335845;-67374629593469 -51 123335824;-171029\
    62069981 -49 123335823;-39864380343495 -51 123335822;-5801918525329 -50 123335820;-1482815\
    997109 -50 123335818;-23722464563043 -50 123335817;-17938580855979 -49 123335814;227371011\
    26371 -51 123335813;23521826829939 -51 123335812;-1844025152501 -46 123335792;673001164850\
    7 -49 123335791;-40597934147113 -51 123335790;664289377381 -48 123335788;-27605053007937 -\
    51 123335786;-30758333223141 -50 123335785;-54669195480195 -51 123335782;41800847877905 -5\
    1 123335781;996097174361 -48 123335780;-15109471608709 -51 123335779;-8427002887563 -50 12\
    3335760;2112234306353 -50 123335759;20087200516003 -50 123335758;16591546758177 -51 123335\
    756;4924730676677 -50 123335754;2797110796987 -49 123335753;20312060235285 -51 123335750;-\
    236849145913 -48 123335749;-36757242326925 -51 123335748;8012699392157 -50 123335747;19076\
    888348157 -51 123335746;-10810314053619 -51 123335696;84139855103777 -51 123335695;2559764\
    2314243 -51 123335694;7668417867151 -51 123335692;-9473279946995 -51 123335690;-2665996255\
    5883 -51 123335689;457639268639 -48 123335686;3213209846333 -50 123335685;-29361950710597 \
    -51 123335684;-5042919374655 -51 123335683;-15721075601555 -51 123335682;2428704764257 -5\
    0 123335680;-13396550444825 -51 123335152;-2030859714027 -51 123335151;197106563884747 -5\
    1 123334992;43543745631819 -50 123334991;7546047203295 -51 123334990;44378931502625 -50 12\
    3334986;105753031034529 -50 123334960;13388895965601 -47 123334959;172063821132331 -51 123\
    334958;41892343414397 -51 123334956;107861706857761 -51 123334954;214032990968973 -51 1233\
    34953;77946367841091 -51 123334863;85024228285515 -51 123334858;35544763559497 -50 1233348\
    57;5922258942623 -51 123334854;7174192893117 -49 123334831;-17080740465711 -49 123334826;-\
    36131445292473 -51 123334825;-32543029446617 -51 123334822;-124904499475 -44 123334821;-88\
    62618975725 -49 123334768;17886563574247 -50 123334767;-7877306710641 -47 123334766;-11126\
    6342151593 -51 123334764;-151362123145193 -51 123334762;50530003245371 -50 123334761;-2337\
    9553114365 -49 123334758;-230017618358247 -51 123334757;58567164377645 -50 123334756;11606\
    9489388239 -51 123334755;28676425811303 -51 123334735;112142379214137 -51 123334730;381982\
    73054107 -49 123334729;9142175181397 -50 123334726;39832674410825 -51 123334725;8120445863\
    809 -49 123334723;2211029526631 -49 123334722;1792039956447 -51 123334128;48290678800027 -\
    51 123334127;-2618297643183 -50 123333968;7881841498537 -51 123333967;2667589140361 -50 12\
    3333966;714949766843 -50 123333962;-53696685589 -47 123333936;13870591382641 -49 123333935\
    \x3b26987228995157 -51 123333934;-9403406332563 -51 123333932;5977402709969 -50 123333930;\
    -24327157952975 -51 123333929;4946527909243 -51 123333839;1228801421537 -47 123333834;-252\
    63078214801 -51 123333833;-2426357641347 -50 123333830;-2507954897619 -47 123333807;-18987\
    82753335 -50 123333802;-48891494874601 -51 123333801;-12866788249647 -51 123333798;1739759\
    4175397 -50 123333797;-82945238422447 -51 123333744;-88831538833749 -51 123333743;-3365059\
    7842903 -51 123333742;-10531690654019 -50 123333740;-17268281723981 -49 123333738;-2443180\
    0563509 -51 123333737;-16694096598327 -50 123333734;2828702597429 -51 123333733;-339879301\
    1763 -49 123333732;-480817038019 -49 123333731;-44745741624397 -51 123333648;-116482922168\
    97 -50 123333647;1818002379939 -49 123333646;52749811400323 -51 123333644;26580522908239 -\
    51 123333642;-609921126277 -47 123333641;-7971285570253 -50 123333638;11171139577447 -49 1\
    23333637;4812329747697 -49 123333636;-18750865789611 -51 123333635;810270389263 -46 123333\
    633;13072168196573 -51 123333632;-29032635834429 -51 123272494;2919259866295 -51 123272492\
    \x3b-1066828890697 -51 123272490;8049568546315 -51 123272489;-4888245603481 -49 123272206;\
    -71536129507631 -51 123272204;7112931030663 -49 123272201;-4312803206121 -49 123272196;304\
    83503423169 -51 123272195;-5407234707903 -49 123272193;-758376698519 -49 123272192;-108221\
    49360331 -50 117439888;251111106278941 -52 117439887;3388904908391 -50 117439885;-32970728\
    87261 -51 117439884;-6935138510029 -50 117439852;48327159462001 -51 117439660;559705728554\
    7 -51 117439659;7086370546529 -51 117439658;183924174026947 -52 117439653;6774957735229 -5\
    0 117439597;-33076895722093 -51 117439596;6925751752011 -51 117439595;680124523935 -47 117\
    439594;22342205648975 -51 117439593;-11172836775271 -50 117439592;9653720672415 -50 117439\
    589;321774873397 -48 117439588;365853373855591 -52 117439587;5422836599777 -49 117439535;9\
    561019794103 -49 117439532;-21558065058745 -51 117439531;-3824836913081 -51 117439530;-259\
    71865007215 -51 117439528;-17768757631699 -51 117439527;-7728530541589 -51 117439526;45581\
    820481 -51 117439525;-25577104498155 -51 117439523;46688138334409 -50 117439522;-520834943\
    9733 -50 117439521;14955666534697 -50 117439500;-2773783882791 -51 117439499;-390533859652\
    17 -51 117439493;95610182081141 -51 117439491;-380244598983 -45 117439489;142932334517017 \
    -52 117439488;1698575700101 -48 117438864;94624044662847 -51 117438863;793405652373 -47 11\
    7438861;210861733871 -48 117438860;-953071516575 -48 117438828;31580691238221 -51 11743863\
    6;-5142664297409 -50 117438635;5007440134473 -50 117438634;115953096217729 -51 117438629;-\
    176799588025 -50 117438573;-79718213247187 -51 117438572;3490844850149 -51 117438571;-1055\
    8554178159 -51 117438570;-48953752281777 -51 117438569;-18750752533535 -50 117438568;89701\
    21260221 -51 117438565;-10481813060181 -50 117438564;186041655918807 -51 117438563;5048512\
    682977 -50 117438511;32850673564253 -51 117438508;2303368566651 -51 117438507;519457169334\
    17 -51 117438506;18243184976623 -49 117438504;-6019682127397 -50 117438503;-964003286543 -\
    47 117438502;1050988700433 -47 117438501;13702069836957 -50 117438499;245945767093369 -52 \
    117438498;10018044448545 -50 117438497;48007942789755 -51 117308912;39255360265611 -51 117\
    308911;3968326599271 -50 117308816;7024732231393 -50 117308815;-2914230808333 -50 11730881\
    3;48821382363 -47 117308812;-16074584093423 -51 117308783;-256525649301 -47 117308780;1918\
    81297701 -47 117308751;42953750358399 -51 117308748;-9845554598817 -50 117308747;-39997231\
    34521 -51 117308746;5029319204093 -48 117308688;17244808979857 -49 117308687;504414080995 \
    -50 117308685;-44688287325917 -51 117308684;7645187717269 -50 117308683;20107373477661 -5\
    0 117308682;-27162540627017 -51 117308681;-10302074893425 -51 117308680;-4917363862551 -5\
    1 117308623;2554620471179 -48 117308620;-9299963370019 -51 117308619;-25248875329673 -51 1\
    17308618;4358318401219 -50 117308616;15284418539553 -51 117308614;-268690180749 -50 117308\
    591;48948405578077 -51 117308588;4578593836035 -49 117308587;-72497952911 -48 117308586;33\
    074430059571 -50 117308584;21528551629159 -51 117308582;1070443226981 -51 117308581;206201\
    11224331 -51 117308528;-9718601936355 -50 117308527;-101225453743 -47 117308525;-202223698\
    9751 -49 117308524;-108365623881 -49 117308523;-2551524937233 -49 117308522;-439088231356\
    1 -51 117308521;15636057952905 -51 117308520;34688108883635 -51 117308518;-19848106624139 \
    -51 117308517;-10683486003377 -50 117308516;-32330209174063 -51 117308515;2190290538419 -5\
    0 117308495;4106594770457 -51 117308492;-44460499631 -46 117308491;-8653891001953 -51 1173\
    08490;-25008714845909 -51 117308488;-13954031193891 -50 117308486;34070700852455 -51 11730\
    8485;34491580107613 -51 117308483;828138012379 -50 117308482;32036410349295 -51 117308463;\
    11998286895245 -50 117308460;-3910092412495 -51 117308459;22578281131759 -51 117308458;-22\
    682539524851 -51 117308456;-78295106293 -49 117308454;-3785966220499 -50 117308453;1898832\
    2774753 -51 117308451;708673857011 -51 117308450;-5208349439733 -50 117308449;453985249581\
    07 -51 117308431;-29389068848569 -51 117308428;-19797787450749 -51 117308427;-112839995589\
    17 -51 117308426;7598911641455 -49 117308424;11312738682003 -51 117308422;-2339466233471 -\
    50 117308421;-4808304473573 -49 117308419;-17290947246981 -51 117308418;22612881638795 -5\
    1 117308417;6211653593289 -50 117308416;75671980986869 -51 117307888;44015989168611 -51 11\
    7307887;4611925889117 -51 117307792;-17191980519513 -51 117307791;14565206467641 -51 11730\
    7789;7352019125417 -50 117307788;-5203379714095 -48 117307759;-347476930313 -48 117307756;\
    -97287048874055 -50 117307727;-2048511501831 -50 117307724;-19629847449029 -51 117307723;3\
    4386511644157 -50 117307722;-22772220143661 -51 117307664;-8321086926487 -48 117307663;-60\
    8537881479 -49 117307661;-458533261579 -43 117307660;-4291410063419 -50 117307659;-8729467\
    5766651 -51 117307658;-57999020173537 -51 117307657;-45743085232445 -51 117307656;37034484\
    304801 -51 117307599;5756890589471 -49 117307596;1208711404353 -50 117307595;-29237065354\
    3 -48 117307594;-3480061453133 -50 117307592;8531836806751 -51 117307590;-41617765322329 -\
    50 117307567;21330892285381 -51 117307564;303844180869 -50 117307563;-10124321921857 -49 1\
    17307562;22436464971295 -50 117307560;10070250063355 -51 117307558;21706598714423 -51 1173\
    07557;6827325295091 -49 117307504;-52713630232501 -50 117307503;14739355958501 -51 1173075\
    01;-8393344325253 -49 117307500;10466743743933 -49 117307499;23341427070915 -50 117307498;\
    -30339284960381 -51 117307497;-95993641465 -48 117307496;6245589106009 -51 117307494;-1676\
    3113083031 -50 117307493;-26351818831625 -51 117307492;-2380672374367 -49 117307491;-43844\
    406433977 -51 117307471;-19375573401477 -50 117307468;-11357307161043 -51 117307467;466001\
    5391469 -50 117307466;32002775629513 -51 117307464;-13773868830937 -50 117307462;-57589258\
    45595 -48 117307461;-8448958693227 -50 117307459;2366675961279 -50 117307458;3296948011922\
    3 -50 117307439;36929426475557 -51 117307436;9256020498463 -51 117307435;5584096363473 -4\
    8 117307434;-4905840486137 -49 117307432;-10956261987417 -50 117307430;-1390103902269 -47 \
    117307429;4858728301209 -50 117307427;-10370413533825 -51 117307426;10018044448545 -50 117\
    307425;-5077844849303 -50 117306768;-32930084827025 -51 117306767;64260216394065 -51 11730\
    6765;4940302960735 -48 117306764;-12410179263119 -50 117306732;-11704697421321 -50 1173065\
    43;-2146800858117 -47 117306540;1125722462585 -50 117306539;15822839590725 -50 117306538;-\
    1101154842783 -50 117306533;30535893540779 -51 117306480;-10922313083003 -50 117306479;190\
    04943000647 -51 117306477;10111538724407 -50 117306476;27271045348173 -51 117306475;124233\
    51998701 -49 117306474;2604696933341 -51 117306473;-3193323243271 -51 117306472;2757697676\
    8129 -50 117306469;4047309933859 -51 117306468;7340371117573 -50 117306467;-5182402747597 \
    -51 117306447;-5795911349507 -50 117306444;-4233843115189 -50 117306443;561351756353 -49 1\
    17306442;-19609366482717 -51 117306440;2917913014005 -48 117306438;469068425855 -47 117306\
    437;38686554515657 -51 117306435;-589881063951 -47 117306434;8647824146833 -50 117306380;-\
    9443768674205 -51 117306379;776529815819 -49 117306373;13537053650195 -50 117306371;-21125\
    560274023 -51 117306370;-12205926638577 -50 117306368;-1508660211163 -50 117305744;-220167\
    5828271 -48 117305743;81604510025927 -51 117305741;17778981315399 -50 117305740;-362637864\
    58775 -51 117305708;-51768597230799 -50 117305519;-50549653186045 -50 117305516;1516986054\
    955 -51 117305515;-5996371494929 -48 117305514;99657574633523 -51 117305509;8171388660983\
    5 -51 117305456;-27742280022813 -51 117305455;37420506464709 -51 117305453;37076727665613 \
    -51 117305452;11567027808089 -50 117305451;11920020596163 -48 117305450;-23009496209575 -5\
    1 117305449;15011553618019 -50 117305448;-18809383725727 -48 117305445;-22932439975095 -4\
    9 117305444;20308738409203 -50 117305443;-49667351717305 -51 117305423;75527400840237 -51 \
    117305420;-307998176883 -47 117305419;32746016234785 -50 117305418;-33944413825249 -51 117\
    305416;-3971037009677 -51 117305414;53338055025911 -51 117305413;-15507292698603 -51 11730\
    5411;2157174046915 -50 117305410;38387518679089 -50 117304816;2484942699347 -46 117304815;\
    26255418737295 -51 117304720;-16831543972719 -51 117304719;-1575783929181 -48 117304717;40\
    78215005069 -51 117304716;-301964562939 -51 117304687;4882933315621 -50 117304684;65097338\
    11979 -48 117304495;-35430902437911 -51 117304492;14118936175415 -49 117304491;-5116211702\
    71 -45 117304490;-12584408279733 -51 117304485;20687472036997 -51 117304432;5217101531406\
    3 -51 117304431;32775128112819 -51 117304429;-40318796061141 -51 117304428;44000481457065 \
    -51 117304427;-44834540823323 -51 117304426;2453149028219 -51 117304425;27282458046265 -5\
    1 117304424;79568900735047 -51 117304421;19906421805723 -51 117304420;19663006718387 -50 1\
    17304419;2945461853285 -48 117304367;3094729191755 -50 117304364;8348009276231 -51 1173043\
    63;-22787413237957 -51 117304362;-1853151223525 -50 117304360;7415350116417 -51 117304358;\
    6070439996857 -50 117304357;56498724234101 -51 117304355;15284418539553 -51 117304353;3761\
    434589957 -47 117304335;-21755565851181 -51 117304332;-6822299596855 -50 117304331;7617834\
    210719 -50 117304325;16610367419551 -50 117304323;-12830223270167 -51 117304321;-628267787\
    1251 -50 117304320;1863505809657692593577 -77 117303792;339728878625360825075 -73 11730379\
    1;1615184798455546363837 -76 117303696;-275088951065595392927 -73 117303695;903260917917 -\
    51 117303693;12099746714129 -51 117303692;21563876043331532621685 -77 117303663;-906685583\
    183 -49 117303660;-2489747744625 -52 117303659;4660144863376450746037 -77 117303471;541825\
    2294773005987515 -76 117303468;-2757831249769242960655 -75 117303467;-90954171247815898970\
    3 -73 117303466;2466966938627291293829 -75 117303461;17443855078927145064859 -76 117303408\
    \x3b-17476467375158849580129 -77 117303407;1543238763694105740909 -76 117303405;-369753739\
    686322305071 -77 117303404;38106296480435551026157 -77 117303403"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1026).take 117) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows).drop 2).take 117 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 2 117 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 2536).take 509) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows).drop 488).take 509 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 488 509
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 626
    (certificateNumeral% "933198941057161813498413062539308129985040972107761970272223515831166\
    75312472828497017675108821871273")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1026).take 117)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 2536).take 509) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9596995245710713271189 -77 117303402;\
    561344613797894954805 -74 117303401;-853500983247028941453 -73 117303400;23309177528760072\
    687533 -77 117303397;121679015453172233019 -75 117303396;-6523225633721426320589 -77 11730\
    3395;25007545497106234570585 -76 117303343;51341693706347 -51 117303340;-3014236176751 -4\
    9 117303339;-2544509584858970861769 -76 117303338;26895089880400085275643 -77 117303336;11\
    303578090027 -50 117303334;-538513358600188684901 -74 117303333;9740341887480469706243 -7\
    6 117303331;145403946242095 -52 117303329;19061442956751 -51 117243280;187718633574721 -5\
    1 117243279;5714973420185 -48 117243277;19116197192769 -50 117243276;-6749120758447 -51 11\
    7243244;69264254903947 -50 117243212;433790557661 -49 117243211;258576610531725 -52 117243\
    210;-1142496156805 -47 117243149;48718999498431 -51 117243148;-16928808789641 -51 11724314\
    7;-17146605706093 -51 117243146;31724266170775 -51 117243145;477360391599483 -52 117243144\
    \x3b3559075647303 -48 117243052;-729009567049 -47 117243051;-1361582831497 -50 117243050;-\
    5599856117601 -47 117243048;195530995752709 -52 117243045;26420674402209 -50 117242989;488\
    23398374143 -51 117242988;-5663251221745 -51 117242987;18202934939481 -51 117242986;-39993\
    00611439 -49 117242985;-5411491198425 -51 117242984;-5882735794087 -50 117242981;797448077\
    1233 -51 117242980;51885739414805 -49 117242979;-22605928278351 -51 117242927;-24395143691\
    99 -50 117242924;2417641701505 -49 117242923;-2333663309451 -47 117242922;-9198243379009 -\
    51 117242920;-3746830781145 -50 117242917;4039193733219 -51 117242915;114793797213749 -51 \
    117242914;828138012379 -50 117242913;4814181891175 -50 117242892;-297023628187 -50 1172428\
    91;7375627501157 -51 117242890;-3732252470355 -51 117242888;20955629099665 -51 117242885;8\
    73847122649 -50 117242883;7889189014019 -50 117242881;193199168066621 -52 117242880;488688\
    51578895 -49 117242256;779302210876543 -52 117242255;55733215351801 -51 117242253;25603683\
    62109 -46 117242252;-3669379126115 -50 117242220;130054890355013 -51 117242188;21806823698\
    153 -51 117242187;122730112254305 -52 117242186;90126778188873 -51 117242125;313631896801\
    7 -46 117242124;33409489940755 -51 117242123;-218439948002151 -51 117242122;-8827428639749\
    5 -51 117242121;160272612661247 -51 117242120;-53336246796029 -51 117242028;-895371063867 \
    -49 117242027;-3991847999329 -47 117242026;1651679852521 -50 117242024;282254533865727 -5\
    2 117242021;-19148127206913 -49 117241965;-255761245416123 -51 117241964;980464217967 -48 \
    117241963;-16022784719553 -50 117241962;-1711152713559 -47 117241961;-7786995960061 -50 11\
    7241960;-1947437921739 -49 117241957;-4531874054251 -51 117241956;55711667378627 -49 11724\
    1955;15141324068641 -49 117241903;9369032390667 -51 117241900;-5138951509391 -51 117241899\
    \x3b-50186045265437 -51 117241898;-10614164534363 -50 117241896;14285828958949 -51 1172418\
    93;-25461367064011 -51 117241891;132407484104377 -51 117241890;2366675961279 -50 117241889\
    \x3b84390965654535 -51 117239280;140669782777181 -51 117239279;-9866884529053 -48 11723918\
    4;548906080709 -51 117239183;30986030482895 -50 117239181;38499457805807 -51 117239180;481\
    483939933 -51 117239151;-7747447595631 -50 117239148;110683704167385 -50 117239119;3769659\
    5429711 -51 117239116;8052494838403 -49 117239115;43736052873487 -51 117239114;81668417588\
    17 -51 117239056;-3934123741323 -47 117239055;-41637434366877 -50 117239053;-3240791458043\
    3 -50 117239052;13490366434671 -50 117239051;-12025323198531 -51 117239050;10304902614717\
    5 -51 117239049;44265503264745 -50 117239048;-132973132982971 -51 117238959;-3217442147007\
    5 -50 117238956;14565497022401 -50 117238955;-67248971879397 -51 117238954;-1556846967089\
    1 -48 117238952;8459208116503 -51 117238949;1122327301213 -47 117238896;45653726322767 -5\
    0 117238895;-81307046241799 -51 117238893;-41831292214693 -50 117238892;-15491023895401 -5\
    1 117238891;-48217628430179 -50 117238890;-4758577314267 -51 117238889;-39761270169791 -5\
    0 117238888;63243394393521 -51 117238885;60670246839131 -51 117238884;34931697084351 -51 1\
    17238883;22025297509527 -50 117238831;-14442012562833 -51 117238828;1312808281917 -50 1172\
    38827;-6865713237915 -51 117238826;-26986353153823 -51 117238824;-3719722750001 -48 117238\
    821;7411386007701 -48 117238819;-589881063951 -47 117238817;63733415630891 -51 117238799;-\
    1115847362667 -46 117238796;-6154235567341 -50 117238795;5217553687247 -47 117238794;46172\
    319573249 -51 117238792;-18086912822959 -51 117238789;4012018228953 -50 117238787;-7775254\
    022233 -49 117238785;-4616590889115 -49 117238784;-12332314992529971006611 -77 117238256;1\
    4832541063294347361563 -77 117238255;5385857485827391841591 -77 117238160;1099581928956112\
    7682647 -76 117238159;66169443575859 -51 117238157;53092669159367 -51 117238156;-308538935\
    9694204220347 -77 117238127;-29941586980099 -51 117238124;-2307684239565 -49 117238123;-86\
    54776148769260970989 -76 117238095;-7076121801607321078965 -77 117238092;31879531438223943\
    4855 -76 117238091;-13988983937172136824835 -77 117238090;409096208061205831261 -74 117238\
    032;-14539741897307397747613 -77 117238031;-711688113280480619027 -76 117238029;-985710973\
    003355171761 -76 117238028;-762579609729842938129 -75 117238027;-38285879649160162020683 -\
    77 117238026;-990761148624710838879 -74 117238025;-913803512107581770515 -74 117238024;-11\
    1981765571455787935 -68 117237935;-1468342004841298279611 -73 117237932;158189801194246441\
    99 -77 117237931;-2321476353684271952473 -75 117237930;1103760652312871986517 -77 11723792\
    8;14432446102748633894141 -77 117237925;-9426807749238260820979 -76 117237872;-23513672362\
    1516285527 -73 117237871;-1863752556639865792583 -75 117237869;-14289645495196797160701 -7\
    7 117237868;5251386908941177743545 -77 117237867;-14755109011044373235905 -76 117237866;65\
    97390113441237199701 -76 117237865;-8923139221178204245955 -75 117237864;51802309715898197\
    64381 -77 117237861;13239285864148488939931 -77 117237860;-98398090989002904459 -73 117237\
    859;-7070951970077815452669 -77 117237807;15918443884619 -51 117237804;5662382844165 -49 1\
    17237803;627317108036167894053 -73 117237802;-282016489446749612121 -77 117237800;-2271664\
    764572839810279 -76 117237797;-10027953316829264650533 -77 117237795;-5754354193 -51 11723\
    7793;-14197099062153 -50 117237136;303647589574981 -52 117237135;7615928296357 -51 1172371\
    33;61151616398077 -51 117237132;97931062859 -48 117237100;-13235021363837 -49 117236908;55\
    68983474683 -51 117236907;-23572442787517 -51 117236906;318406813844847 -52 117236901;-135\
    145008387901 -51 117236845;-82057322146355 -51 117236844;-7314649158227 -49 117236843;-179\
    180333476125 -51 117236842;27097607123901 -51 117236841;-22469153875631 -51 117236840;-743\
    7812978105 -50 117236837;51873890492469 -50 117236836;247750751137579 -51 117236835;-39650\
    141922071 -51 117236748;-5650059578351 -51 117236747;-1464197276697 -51 117236741;19084880\
    106929 -50 117236739;99997491332841 -52 117236736;24567185362967 -52 116915632;-2104663084\
    641 -48 116915629;19025367089491 -51 116915600;85211481900983 -51 116915599;-1776133122890\
    1 -51 116915597;-5043952105775 -51 116915596;8257067641025 -51 116915565;-1639994953199 -5\
    0 116915564;-44254067572777 -51 116915533;5115633506271 -51 116915532;1607040366011 -51 11\
    6915531;6550487583689 -48 116915530;-1821801270139 -50 116915469;-47437288505003 -51 11691\
    5468;-6512745929033 -51 116915467;-304836444637 -45 116915466;4326033025879 -48 116915464;\
    22780294303451 -50 116915408;2789965034673 -51 116915407;16336456032649 -51 116915405;4317\
    6931089985 -51 116915404;-5035859180411 -49 116915403;-21977066986095 -51 116915402;-18485\
    07129547 -49 116915400;-5454699184023 -52 116915399;-7335772614203 -51 116915398;365843959\
    09079 -51 116915373;-3985982419775 -50 116915372;5254055061039 -50 116915371;-374001780792\
    5 -51 116915370;-2548859678693 -49 116915368;-23285334246501 -51 116915366;11435965190834\
    5 -52 116915365;9790051583651 -51 116915341;11267189675383 -51 116915340;1242691204079 -4\
    9 116915339;4624638304083 -51 116915338;550724668943 -48 116915336;23159096229987 -51 1169\
    15334;-20611232319403 -51 116915333;86972188516139 -52 116915332;-4721421902557 -48 116915\
    309;-7972407344091 -50 116915308;4545170760647 -51 116915307;8608948912769 -50 116915306;1\
    87849348033 -47 116915304;2612999961893 -48 116915302;-7962496129711 -49 116915301;-571296\
    6378949 -49 116915300;125723305464867 -52 116915299;11425994504303 -50 116915248;328405396\
    31671 -51 116915247;1814721303529 -50 116915245;-7380432046499 -50 116915244;-145722364809\
    89 -51 116915243;16974764088919 -51 116915242;10197461184961 -50 116915240;-3105852682039\
    9 -51 116915239;-13841600596517 -51 116915238;-12852320561109 -50 116915237;1193553016939 \
    -50 116915236;-138947251981 -46 116915235;24610664621455 -51 116915234;18329973558257 -51 \
    116915233;-4803586936135 -50 116915213;-33804496564159 -51 116915212;5766320699213 -50 116\
    915211;-4987187983111 -49 116915210;-6109244471561 -51 116915208;-13606002579751 -50 11691\
    5206;-40817091723 -49 116915205;1495540661969 -51 116915204;6230025084313 -50 116915203;21\
    778258836993 -51 116915201;38895649239179 -51 116915200;108060007921425 -52 116914608;4239\
    238368087 -50 116914605;15273763304481 -50 116914576;55025079233217 -51 116914575;99591520\
    58911 -49 116914573;-2505440082153 -49 116914572;-1295447592061 -50 116914541;145093385753\
    3 -50 116914540;-814200481361 -47 116914509;21539797208083 -50 116914508;10892438526407 -5\
    1 116914507;126565825882983 -52 116914506;15514879592495 -51 116914445;97839337591673 -51 \
    116914444;-10394551120119 -51 116914443;6433402084661 -48 116914442;64119770366997 -50 116\
    914440;609577859013 -49 116914384;-10234606835 -44 116914383;2050468532367 -49 116914381;-\
    8320869484683 -51 116914380;509491808317 -51 116914379;7178085505487 -49 116914378;1353099\
    5055633 -51 116914376;145929223436589 -52 116914375;1375958210403 -49 116914374;2239152627\
    4733 -50 116914349;-2596823643705 -51 116914348;-12006077967807 -51 116914347;165851271236\
    33 -50 116914346;7995683038933 -49 116914344;22555039741773 -51 116914342;20398356294269 -\
    50 116914341;-29276050239935 -51 116914317;-1461561910535 -49 116914316;-6508458709215 -5\
    1 116914315;-39687183875427 -51 116914314;-3475606667885 -51 116914312;-12651100317083 -5\
    1 116914310;-10182119255891 -51 116914309;33482231717049 -50 116914308;-17833670513249 -5\
    1 116914285;-7008136086583 -48 116914284;1849510596063 -50 116914283;4191329114341 -49 116\
    914282;-343030112855 -45 116914280;-41364955896155 -51 116914278;-1634261554591 -47 116914\
    277;23959911822627 -50 116914276;154760995590991 -52 116914275;-658330501115 -46 116914224\
    \x3b4005477421955 -50 116914223;-2599789113257 -51 116914221;-64344287980767 -51 116914220\
    \x3b12045150575817 -51 116914219;2567999751187 -48 116914218;13101238776853 -51 116914216;\
    -909451913761 -48 116914215;-2127824073833 -47 116914214;-3611356960505 -48 116914213;9010\
    638371033 -51 116914212;-3333398219947 -50 116914211;25524067467621 -50 116914210;-2674503\
    123121 -51 116914209;64673339093511 -51 116911632;207542350919887 -51 116911600;9331658117\
    4157 -51 116911599;7653540112381 -51 116911536;5387037646719 -51 116911535;-5295058838941 \
    -50 116911533;-246025248861 -48 116911504;33060586029485 -51 116911503;12118068037093 -51 \
    116911501;-4796811134011 -51 116911500;-474584303383 -47 116911472;-82872873451 -50 116911\
    471;365978739523 -48 116911469;-2793595746385 -51 116911468;590525452773 -45 116911440;518\
    1287961805 -50 116911439;-29149448271597 -50 116911437;1477922717475 -51 116911436;-474351\
    8450189 -51 116911435;752627806257 -46 116911434;29196509153087 -51 116911376;412181129401\
    07 -51 116911375;24792756694461 -51 116911373;-6877428774513 -51 116911372;-1070612013072\
    3 -49 116911371;-18177485499477 -50 116911370;-3073238826295 -51 116911368;-2611892994762\
    9 -51 116911344;226028233355 -46 116911343;-19855054300655 -50 116911341;-11463445761445 -\
    51 116911340;138915067689 -44 116911339;-1091957778015 -50 116911338;-7812305985705 -50 11\
    6911336;-5452876041145 -50 116911335;7623293758893 -50 116911312;7167796123795 -51 1169113\
    11;14779099519777 -51 116911309;1257097188711 -47 116911308;-632080267667 -50 116911307;-6\
    990761045685 -51 116911306;-3923423708943 -48 116911304;-21318031130745 -51 116911303;-733\
    5772614203 -51 116911302;-15483343496141 -50 116911280;-72607732255169 -51 116911279;85833\
    56753475 -49 116911277;-1919975473917 -50 116911276;-20322986174473 -51 116911275;-1558063\
    7185555 -51 116911274;-27214217809239 -50 116911272;-3649167653295 -49 116911271;248875631\
    1349 -51 116911270;29832019475625 -51 116911269;-292871719895 -49 116911248;8236267062602\
    3 -51 116911247;-270116588437 -45 116911245;9184722140277 -49 116911244;-3217986546383 -5\
    0 116911243;-757457576427 -48 116911242;17633138379811 -51 116911240;5025805098287 -51 116\
    911239;-22529882779011 -51 116911238;-85863998676187 -51 116911237;17467425881939 -51 1169\
    11236;3468924519881 -50 116911216;18894132815823 -50 116911215;-12022699998989 -49 1169112\
    13;16687540587581 -51 116911212;-35683095187383 -51 116911211;680356398347 -47 116911210;3\
    2672833370779 -50 116911208;8424451640593 -49 116911207;37828149909291 -51 116911206;-3050\
    125395335 -50 116911205;5032239424677 -50 116911204;11369526689659 -51 116911203;-37250431\
    86617 -51 116911152;6712997490041 -49 116911151;488428890801 -51 116911149;-5615355177381 \
    -49 116911148;-3162181258719 -50 116911147;-27183827775805 -51 116911146;-4276795130293 -5\
    0 116911144;-11510579208745 -51 116911143;7270038571745 -51 116911142;-17273595986827 -51 \
    116911141;-569063173913 -48 116911140;215727012261 -47 116911139;-3386370754769 -50 116911\
    137;29015783139639 -51 116911120;2508192898865 -51 116911119;-17823327750955 -50 116911117\
    \x3b-22627839279191 -50 116911116;-11607573280557 -51 116911115;-12923540990559 -50 116911\
    114;-10133711164719 -50 116911112;-579133821059 -45 116911111;4118272769795 -49 116911110;\
    17341700824685 -51 116911109;45416868727553 -51 116911108;-6089746928343 -50 116911107;-17\
    246756506265 -51 116911105;4701192048171 -50 116911104;178619321679773 -51 116910608;70311\
    863941045 -51 116910576;34950086759997 -50 116910575;52203284524269 -51 116910512;26968673\
    2219 -45 116910511;-3818219862463 -50 116910509;31825595846603 -50 116910480;5016548849594\
    7 -51 116910479;37102697468315 -51 116910477;141319798459 -50 116910476;97282119757417 -5\
    1 116910448;-5555974073933 -51 116910447;2530588210747 -51 116910445;2914941491811 -51 116\
    910444;53892388570767 -49 116910416;206835098133431 -51 116910415;58876504397457 -51 11691\
    0413;63980908754805 -51 116910412;112699137545819 -51 116910411;13631023192403 -51 1169104\
    10;182665107545045 -51 116910352;156164966720207 -51 116910351;845995356417 -50 116910349;\
    22543404050175 -49 116910348;55425340940285 -50 116910347;210384433154743 -51 116910346;12\
    3370021650009 -51 116910344;69650538037169 -51 116910320;5277243704165 -48 116910319;25834\
    087172329 -51 116910317;10551303196207 -51 116910316;17703294066269 -50 116910315;15391873\
    007523 -49 116910314;-2915640317559 -50 116910312;-27394525431057 -51 116910311;2615718273\
    3135 -50 116910288;34981400541899 -51 116910287;-5215656502305 -51 116910285;-600524514784\
    1 -51 116910284;1444368688167 -50 116910283;-63155382854427 -51 116910282;15761104423695 -\
    48 116910280;88875513820139 -51 116910279;1375958210403 -49 116910278;-1540020909679 -50 1\
    16910256;-90297192779093 -50 116910255;28341704074985 -50 116910253;133474026966217 -51 11\
    6910252;58911979941393 -50 116910251"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1143).take 250) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows).drop 119).take 250 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 119 250
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3045).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows).drop 485).take 506 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 485 506 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 756
    (certificateNumeral% "119758430670873921750646379942677593068756883368459558966511762960163\
    1597341408905732038128788681171413040617112445884251554330087386432583547668390256008468\
    3607049077211613628227524274849827783228643415379100301461750297479485707282616295368234\
    9563502950682317958999901529273136950763202372966577599512139093")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1143).take 250)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3045).take 506) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-132090333911533 -51 116910250;-34361\
    500523533 -49 116910248;-12311504473529 -51 116910247;9811216323241 -48 116910246;57649828\
    874401 -50 116910245;22085465046539 -51 116910224;-51454537082937 -51 116910223;-157869769\
    76313 -49 116910221;3417895676725 -47 116910220;48741457849207 -51 116910219;-819038684208\
    71 -51 116910218;-68692077577867 -50 116910216;-166026976271 -42 116910215;-8503216403157\
    3 -51 116910214;-62758660520167 -51 116910213;2852999506383 -48 116910212;8748699278821 -5\
    1 116910192;10853712215941 -51 116910191;289316900515 -48 116910189;13483156525625 -50 116\
    910188;-16456840496987 -51 116910187;4357646881827 -46 116910186;118202908195519 -51 11691\
    0184;-90758520371947 -51 116910183;12340170361069 -49 116910182;8915552371317 -50 11691018\
    1;32778971108769 -50 116910180;59307721377779 -51 116910179;4986664604907 -50 116910128;20\
    051048469531 -50 116910127;11607685766323 -51 116910125;-4767624948597 -50 116910124;-5980\
    221649505 -51 116910123;76040578112591 -51 116910122;70128175503689 -51 116910120;-4174889\
    245651 -51 116910119;2105285132559 -48 116910118;-50012924209811 -51 116910117;-2565660201\
    633 -48 116910116;2880599483825 -48 116910115;-8839298869587 -50 116910113;652562279517 -4\
    4 116909488;32417917240759 -50 116909485;166739256912463 -51 116909456;82198632267673 -51 \
    116909455;40848764916753 -49 116909453;95380476852875 -51 116909452;-5552448133101 -49 116\
    909421;3303337530855 -51 116909420;42844044901045 -51 116909389;-21617119552909 -51 116909\
    388;-6828500117493 -51 116909387;116543804719265 -52 116909386;6992368268885 -48 116909325\
    \x3b32172972817759 -50 116909324;-10482169054723 -51 116909323;-15867699293961 -50 1169093\
    22;75994100873171 -52 116909320;-41134956816089 -51 116909264;12254527203209 -51 116909263\
    \x3b-20422141157691 -50 116909261;578733570939 -49 116909260;-555528030577 -50 116909259;7\
    824437675671 -51 116909258;-572416488395 -46 116909256;40256164950969 -51 116909255;-54528\
    76041145 -50 116909254;107037903548099 -51 116909229;164192095374103 -51 116909228;1522342\
    6150285 -51 116909227;38355466335607 -51 116909226;-136289006575 -46 116909224;66738458423\
    25 -51 116909222;3477201244511 -48 116909221;62613050265779 -50 116909197;53848632405533 -\
    50 116909196;-2288220636077 -49 116909195;-2750330701595 -49 116909194;5727362837393 -48 1\
    16909192;59506789854151 -51 116909190;-18691117108965 -51 116909189;104070589231951 -52 11\
    6909188;160038037084479 -51 116909165;48044476361995 -49 116909164;-739289954967 -49 11690\
    9163;-14416498647921 -51 116909162;39710939420603 -51 116909160;54927721467963 -51 1169091\
    58;-20826514025417 -51 116909157;18614896306005 -50 116909156;16818493733963 -50 116909155\
    \x3b-1186852514303 -51 116909069;-7994414079047 -50 116909068;-6836721013861 -50 116909067\
    \x3b-6805212473131 -50 116909066;-12769149470237 -51 116909064;9614829582163 -50 116909062\
    \x3b5697413781511 -51 116909061;7634366232323 -51 116909060;14319926281755 -50 116909059;1\
    6215046774489 -50 116909056;368987379938163 -51 116908464;438204904277 -43 116908461;21007\
    920516049 -48 116908432;288039908108547 -51 116908431;-53244650842733 -51 116908429;202838\
    3456535 -46 116908428;-429763031751 -50 116908397;-32525223194565 -51 116908396;2348590938\
    84789 -51 116908365;338688873472771 -51 116908364;-3486715934533 -51 116908363;31813823743\
    8731 -51 116908362;127637857802609 -51 116908301;75170841715753 -51 116908300;-19987285121\
    145 -51 116908299;132250328083025 -51 116908298;321887462491239 -52 116908296;186651845973\
    579 -51 116908240;21905996260155 -50 116908239;-13412849856209 -50 116908237;1316468466143\
    5 -51 116908236;-2181736853713 -48 116908235;54120997828825 -51 116908234;27907699429181 -\
    50 116908232;185084858696297 -51 116908231;-27394525431057 -51 116908230;317523473497831 -\
    51 116908205;-104083111870875 -51 116908204;891431950821 -45 116908203;58071625608617 -49 \
    116908202;198311073638573 -51 116908200;148156661935093 -51 116908198;129951811106211 -51 \
    116908197;106672733042241 -50 116908173;33643199602827 -48 116908172;-2765129071829 -51 11\
    6908171;71367918777285 -48 116908170;59592478023165 -51 116908168;120651719454779 -51 1169\
    08166;134072455114771 -51 116908165;245685560215147 -50 116908164;84670970415267 -49 11690\
    8141;117301360360073 -50 116908140;-40662929611973 -51 116908139;131627327546321 -50 11690\
    8138;150863966325007 -50 116908136;139160105653109 -51 116908134;196449289815615 -51 11690\
    8133;39900548591703 -48 116908132;463604041656939 -52 116908131;-36133163179749 -51 116907\
    408;38012938667547 -51 116907407;-16634147463905 -50 116907405;3793801002607 -49 116907404\
    \x3b3504325307695 -49 116907372;21699730923011 -50 116907181;42839089431801 -51 116907180;\
    5533463746945 -51 116907179;4073038302803 -49 116907178;6440123104819 -52 116907173;-12092\
    239012941 -50 116907149;53128594863771 -51 116907148;-27444482599415 -51 116907147;-742681\
    4810333 -48 116907146;-5494069266529 -50 116907144;-7024381396343 -50 116907141;3061513858\
    9665 -50 116907140;5731661484785 -51 116907056;-42422679402659 -51 116907055;135494006500\
    7 -49 116907053;-21182967527089 -51 116907052;26842375259 -42 116907051;9471276864879 -51 \
    116907050;-790633872077 -48 116907048;19863203494415 -51 116907047;-160389851867 -45 11690\
    7046;-10445006368389 -51 116907045;19806389846853 -50 116907044;13504765534737 -50 1169070\
    42;-8914572449495 -51 116907041;2760042029761 -51 116907020;-730230977967 -49 116907019;18\
    422630686207 -51 116907013;-3878983860521 -49 116907012;20490437802073 -51 116907009;91527\
    12041195 -50 116907008;-622659405327 -49 116906384;19564254252957 -51 116906383;1020862198\
    605 -46 116906381;5306965441567 -51 116906380;-184991049927 -49 116906348;8419605548223 -5\
    1 116906157;-7926738131551 -50 116906156;9121685864753 -50 116906155;-1589916659367 -49 11\
    6906154;-11765762032235 -51 116906149;432368101907 -49 116906125;48736032782017 -51 116906\
    124;-1092217757233 -48 116906123;1715976639081 -49 116906122;6245071377779 -51 116906120;2\
    0106640945865 -51 116906117;2409684613937 -50 116906116;19504072286647 -50 116906032;-1217\
    8960119607 -50 116906031;-8065550196173 -51 116906029;-26827055544481 -51 116906028;106743\
    0932879 -51 116906027;-60110150504129 -51 116906026;13540936276455 -51 116906024;107941728\
    09331 -50 116906023;8713553791125 -51 116906022;-2995251241717 -51 116906021;2281829545639\
    3 -51 116906020;-3900237704567 -51 116906018;-574428661159 -48 116906017;-29310690870085 -\
    51 116898989;8723816396703 -49 116898986;-8849933155207 -51 116898981;6817174296113 -49 11\
    6898925;-8737703842013 -50 116898924;1319418480675 -47 116898922;-3719821085567 -51 116898\
    920;-26500282177085 -51 116898917;3010114420185 -50 116898915;3130130674443 -50 116898858;\
    10647713799383 -51 116898856;3542516565541 -50 116898855;-1270846423461 -50 116898853;2039\
    730221917 -50 116898851;12207697604457 -50 116898850;7961470942299 -51 116898849;-22038152\
    86593 -49 116898829;7628061747023 -51 116898828;-5982329335039 -50 116898827;358935226806\
    3 -51 116898821;-6337301471869 -50 116898819;6713073147189 -51 116898817;9509743453663 -5\
    0 116784656;-981566755439 -47 116784624;1842390145819 -51 116784623;-1348408439309 -51 116\
    784560;23844777143133 -51 116784559;454537892277 -46 116784557;897843273617 -47 116784528;\
    1968751014367 -47 116784527;-654021456057 -48 116784525;1257847666907 -50 116784524;-69315\
    36942085 -51 116784496;185006673051 -45 116784495;2578090675229 -48 116784493;-15441928933\
    823 -51 116784492;-3048872895027 -48 116784464;17647086464033 -51 116784463;-2567634623349\
    7 -51 116784461;-14617716176827 -51 116784460;726788247401 -49 116784459;-9054744697747 -5\
    0 116784458;-20444532514595 -51 116784400;-32063305121445 -50 116784399;-15454618757963 -5\
    0 116784397;-6637201284757 -50 116784396;12729075726193 -50 116784395;-99317195215 -45 116\
    784394;-23036773400315 -51 116784392;-2723293120539 -49 116784336;-143914043685 -47 116784\
    335;-7096495106907 -50 116784333;3372129854669 -49 116784332;-5661532371883 -51 116784331;\
    -4012816788537 -50 116784330;-18957784455501 -51 116784328;-5374644260925 -50 116784326;-5\
    933124022167 -51 116784304;-2871884647615 -48 116784303;-5676381197569 -50 116784301;-1962\
    5782417433 -50 116784300;10618552885839 -49 116784299;1311567844881 -51 116784298;-8554562\
    357897 -51 116784296;-3806347343277 -51 116784294;14901460721005 -50 116784293;99771649817\
    39 -50 116784272;5424251500801 -51 116784271;125764602795 -47 116784269;13828112091775 -5\
    1 116784268;3067802441633 -50 116784267;23183031444079 -51 116784266;-12548212183665 -51 1\
    16784264;-7130994565141 -51 116784262;-5994271862395 -49 116784261;10776335904559 -51 1167\
    84260;-31222178377453 -51 116784240;197510282565 -47 116784239;2604048685291 -50 116784237\
    \x3b-57997306909621 -51 116784236;-7786124650845 -51 116784235;-415667150403 -49 116784234\
    \x3b-2414622953115 -50 116784232;10440534594541 -51 116784230;-3534610477911 -48 116784229\
    \x3b8920646154069 -50 116784228;5669537896635 -49 116784227;-36524854677027 -51 116784208;\
    -229140270921 -47 116784207;11778633140297 -50 116784205;1287253361467 -47 116784204;13623\
    283593607 -51 116784203;9952865567751 -50 116784202;514497607255 -45 116784200;-9681303686\
    667 -51 116784198;-3576845248893 -50 116784197;-4569772283837 -50 116784196;-972621603011\
    3 -51 116784195;4379099415585 -51 116784194;4979219200855 -50 116784176;12641991065947 -5\
    1 116784175;-19381133569195 -51 116784173;-11209685528253 -51 116784172;-1833051480763 -4\
    8 116784171;-31572161401771 -51 116784170;52028743473533 -51 116784168;-798365374381 -48 1\
    16784166;3162188263279 -48 116784165;16573683857195 -51 116784164;-7750359249637 -50 11678\
    4163;-401216129579 -50 116784162;18329973558257 -51 116784161;1662327301729 -51 116784144;\
    -9391857624579 -50 116784143;4123611560933 -51 116784141;1773953291487 -51 116784140;63937\
    44512863 -51 116784139;12966521838207 -50 116784138;-773647504007 -49 116784136;-113760551\
    03559 -51 116784134;26601021204245 -51 116784133;-12398578422053 -51 116784132;-1675038837\
    815 -50 116784131;-5757628060089 -50 116784130;-1152516566193 -51 116784129;-638900512982\
    1 -50 116784128;8786210161447 -51 116783632;7788060213653 -50 116783600;362388296307 -51 1\
    16783599;6101449015117 -51 116783536;25846330143131 -50 116783535;-1253020074689 -49 11678\
    3533;-588336886963 -50 116783504;6570792395089 -50 116783503;25700151630353 -51 116783501;\
    6622798574377 -51 116783500;-1263343292237 -50 116783472;-14662082203879 -51 116783471;101\
    32167416807 -51 116783469;-4220607801511 -49 116783468;-2137412428349 -49 116783440;110523\
    15038135 -51 116783439;-9408644982755 -51 116783437;-12540303456081 -51 116783436;12704360\
    869491 -51 116783435;26251540277815 -51 116783434;-4218145500755 -51 116783376;37048996548\
    845 -51 116783375;-40867624446517 -51 116783373;20476514220317 -50 116783372;-105371711843\
    1 -50 116783371;51861024104333 -50 116783370;14606168724725 -49 116783368;-7554053937 -45 \
    116783312;-10581722551787 -50 116783311;-4917008176085 -50 116783309;6112286527801 -50 116\
    783308;-11159731260351 -51 116783307;11637736119051 -50 116783306;2926773408901 -49 116783\
    304;-5256174702761 -51 116783302;-5920678270415 -50 116783280;7138327409893 -50 116783279;\
    -2779432418851 -49 116783277;2522831970167 -51 116783276;660827063081 -49 116783275;131701\
    57516505 -49 116783274;-7324542588759 -50 116783272;1549543789487 -48 116783270;-833874002\
    6035 -50 116783269;-22301544864463 -51 116783248;-3372246119613 -48 116783247;-34775539610\
    085 -50 116783245;-385029591511 -48 116783244;11046224167293 -50 116783243;-3905514618919\
    1 -51 116783242;-10875857713707 -51 116783240;-1839217759759 -48 116783238;-2521773778869\
    9 -51 116783237;54057972797065 -51 116783236;4504525779021 -51 116783216;1218908212081 -4\
    9 116783215;-11440098469561 -50 116783213;-99295613946869 -51 116783212;-1333226268115 -4\
    8 116783211;-2731343992469 -50 116783210;-33202857102415 -50 116783208;-6386083468471 -51 \
    116783206;-8589384968961 -50 116783205;16486872541233 -51 116783204;48354163373557 -51 116\
    783203;-33166780136579 -51 116783184;7169510099731 -50 116783183;11505929097465 -50 116783\
    181;23327432412647 -51 116783180;211548911535 -51 116783179;923568856747 -46 116783178;287\
    5639377735 -47 116783176;6217681067983 -51 116783174;-6577483983259 -51 116783173;56170601\
    616517 -51 116783172;4094894660677 -50 116783171;-8861693486353 -51 116783170;-39675537127\
    97 -51 116783152;-221127911613 -46 116783151;-5328694060629 -51 116783149;-33398205058409 \
    -51 116783148;1601948694413 -51 116783147;-18794952645415 -50 116783146;9304120054193 -50 \
    116783144;-9148721073367 -49 116783142;-15014857869725 -50 116783141;-7801442516909 -49 11\
    6783140;12627903919461 -51 116783139;14150939307947 -49 116783138;-2674503123121 -51 11678\
    3137;2654415944963 -51 116782608;-1059163303217 -50 116782576;6642222575551 -50 116782575;\
    -5356277188835 -48 116782512;-659203472281 -48 116782511;66320554221825 -51 116782509;1386\
    3907013145 -51 116782480;-3631931397931 -49 116782479;228005774950129 -51 116782477;455512\
    81486875 -50 116782476;15666081650187 -51 116782448;300458853049 -49 116782447;19060927010\
    57 -50 116782445;-28966151054447 -51 116782444;-2715453320797 -48 116782416;7396209781333 \
    -50 116782415;-13507913364203 -51 116782413;5405591085317 -48 116782412;4776456827681 -51 \
    116782411;-16311183947647 -51 116782410;-65587280339201 -51 116782352;26382116223367 -51 1\
    16782351;24662031931167 -50 116782349;23977516903669 -50 116782348;156294008823 -51 116782\
    347;1179182284103 -48 116782346;-7617775341047 -51 116782344;-6267096045127 -51 116782288;\
    38231886418083 -51 116782287;-396721618785 -46 116782285;-14995433142235 -51 116782284;115\
    73754162015 -51 116782283;4140358435097 -50 116782282;14711542038275 -51 116782280;-860381\
    315047 -49 116782278;20556528853559 -51 116782256;985912392155 -49 116782255;-465788511898\
    57 -51 116782253;-83728855796539 -51 116782252;-3873499710179 -50 116782251;-105654060745\
    7 -48 116782250;-49993462462533 -51 116782248;-34550595034729 -51 116782246;4523200234736\
    3 -51 116782245;-7509228458415 -51 116782224;-1030540563663 -50 116782223;-1492343500877 -\
    50 116782221;34038917095531 -51 116782220;19318503881011 -51 116782219;10244419297351 -51 \
    116782218;-2274647394895 -50 116782216;-7012699562161 -50 116782214;-9612446097011 -50 116\
    782213;25051620285521 -51 116782212;-3666317936521 -49 116782192;-2313311167185 -50 116782\
    191;785489837897 -48 116782189;18988266373361 -51 116782188;-14583990911219 -50 116782187;\
    12690021780051 -51 116782186;2263791699613 -49 116782184;-46554762374375 -51 116782182;-14\
    184569810969 -50 116782181;-1537382735323 -50 116782180;11993340293277 -51 116782179;20210\
    53432703 -50 116782160;138756877457 -50 116782159;4796074251223 -51 116782157;574475723325\
    89 -51 116782156;-1555317333833 -50 116782155;-7078092382411 -50 116782154;18297191739655 \
    -51 116782152;-4304793914951 -50 116782150;-56238729672635 -51 116782149;-8887231797457 -5\
    1 116782148;5794908546457 -48 116782147;-9130356035185 -50 116782146;-42286801445179 -51 1\
    16782096;-20853226104753 -51 116782095"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1393).take 401) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows).drop 369).take 401 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 369 401 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3551).take 419) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows).drop 479).take 419 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 479 419 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 820
    (certificateNumeral% "116101014963345836225489617882551522576608166269812081637417720447470\
    8744033722470730457868705395096680132914257447270269444711771202546274903756833157412816\
    6208870077805236749867798607682065545916119645112186179234249578201672057663315595721743\
    1826267086364121628105248089813126470498417638737425874115275178")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1393).take 401)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3551).take 419) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1214000410613 -50 116782093;-1228465\
    7706593 -50 116782092;-81707179449 -49 116782091;-5631347464005 -51 116782090;-14438566769\
    1 -45 116782088;-3518436924861 -50 116782086;-23763547545283 -51 116782085;2462461895381 -\
    48 116782084;13284976859179 -50 116782083;1651872605747 -50 116782082;2556219976277 -51 11\
    6782080;-1782414698285 -49 116781584;349868042121 -49 116781552;9593564508401 -51 11678155\
    1;159812066782725 -51 116781488;30688671464031 -51 116781487;168876714800029 -51 116781485\
    \x3b82443916897297 -51 116781456;59322363550929 -51 116781455;54174245761771 -50 116781453\
    \x3b20024159021985 -49 116781452;1084239838563 -48 116781424;2671086758429 -51 116781423;5\
    0860558849249 -50 116781421;-8385603450199 -51 116781420;80856461241079 -50 116781392;9985\
    893909903 -49 116781391;23983014460361 -49 116781389;163017391671837 -51 116781388;1779770\
    8257703 -48 116781387;389957686213 -51 116781386;16954501698463 -50 116781328;-4082498342\
    9 -51 116781327;64992672043795 -50 116781325;107203972314141 -51 116781324;14474877256810\
    5 -51 116781323;74833316824881 -51 116781322;18124104799247 -50 116781320;7731619066995 -4\
    8 116781264;35742247881775 -51 116781263;96875108128383 -51 116781261;-13293276915389 -51 \
    116781260;30043212584699 -50 116781259;-40889247724897 -50 116781258;-10265751459971 -50 1\
    16781256;-50554747363689 -51 116781254;92559926545955 -51 116781232;13209493458725 -50 116\
    781231;-2423487831283 -47 116781229;-206806271198657 -51 116781228;61563247176427 -50 1167\
    81227;1020350400631 -51 116781226;-27085408054871 -49 116781224;2498414106377 -50 11678122\
    2;35601368643207 -50 116781221;41309226564359 -51 116781200;21928591863683 -49 116781199;6\
    5198220645605 -51 116781197;74101597438893 -51 116781196;64770384894951 -50 116781195;6506\
    317600349 -49 116781194;-87618677307821 -51 116781192;-2222137325499 -49 116781190;2884728\
    2960465 -51 116781189;758091623731 -51 116781188;-9129953388061 -48 116781168;602920773101\
    93 -51 116781167;-16795378126437 -51 116781165;-690422877001 -48 116781164;-1948347006391 \
    -51 116781163;-28854386489055 -50 116781162;-26777134022695 -51 116781160;-42003472439071 \
    -51 116781158;409587748507 -46 116781157;-7813512017709 -48 116781156;16070195616643 -50 1\
    16781155;-5708054932139 -51 116781136;-6902023954883 -50 116781135;144803586058281 -51 116\
    781133;16209726453847 -49 116781132;10503505476153 -51 116781131;107414818254377 -51 11678\
    1130;13406277305009 -48 116781128;8937108876691 -48 116781126;61472656657631 -51 116781125\
    \x3b-1764448243771 -50 116781124;35803660258275 -50 116781123;-3290296525021 -51 116781122\
    \x3b-3162894890171 -50 116780560;52330623375047 -51 116780528;6808916993369 -49 116780527;\
    5138678954369 -51 116780464;1829777612219 -50 116780463;10396199776055 -50 116780461;-1937\
    657981547 -50 116780432;-3032795768417 -51 116780431;12323613808769 -50 116780429;13814181\
    52789 -50 116780428;2447032268841 -51 116780400;187179419155 -49 116780399;15295487676991 \
    -51 116780397;-7477767386905 -50 116780396;5528205719037 -50 116780368;30532564811437 -50 \
    116780367;2641521001051 -50 116780365;-1255857582787 -48 116780364;7304603603119 -49 11678\
    0363;-22612221769271 -51 116780362;8963290557243 -51 116780304;2166777545347 -51 116780303\
    \x3b-21299759426371 -51 116780301;-47787033057993 -51 116780300;-508545805097 -48 11678029\
    9;25393013065811 -51 116780298;-5323534481943 -49 116780296;-279146823181 -51 116780240;-9\
    73733926279 -49 116780239;-7875173363343 -50 116780237;-9574856651933 -51 116780236;132177\
    43814427 -51 116780235;-8792551131965 -50 116780234;-31610662669955 -51 116780232;-5374644\
    260925 -50 116780230;-38270225928879 -51 116780208;-6428320832269 -51 116780207;5856358435\
    2963 -51 116780205;21055132672263 -51 116780204;35370447337111 -51 116780203;186292628477\
    9 -50 116780202;-4277963163995 -48 116780200;5096049114275 -51 116780198;18205381432645 -5\
    0 116780197;14617147569117 -51 116780176;-2343175605577 -51 116780175;-51898101786041 -51 \
    116780173;-6248105537093 -50 116780172;-24121304155513 -51 116780171;28300255692339 -51 11\
    6780170;9476901531225 -49 116780168;-14479373166793 -50 116780166;-5910392939763 -51 11678\
    0165;13794995027807 -51 116780164;-15355874431307 -51 116780144;660720345591 -51 116780143\
    \x3b-29228986207643 -51 116780141;25881734465561 -51 116780140;-16793028211545 -50 1167801\
    39;10832996520733 -50 116780138;27343486332359 -50 116780136;1742897049371 -50 116780134;-\
    2218053151943 -51 116780133;-833346192279 -49 116780132;-18532628765783 -51 116780131;7563\
    708882183 -49 116780080;35847648480987 -51 116780079;-5630536821363 -49 116780077;-1891024\
    2144779 -51 116780076;-6416537882553 -51 116780075;1392939917989 -48 116780074;-2145753659\
    2975 -51 116780072;7362358086607 -50 116780070;-6930299314601 -51 116780069;-842480298344\
    5 -50 116780068;-14654103773617 -51 116780067;-3386370754769 -50 116780065;11027236556237 \
    -50 116780048;12413362695123 -51 116780047;4779727427073 -51 116780045;3304065470295 -50 1\
    16780044;9758005526991 -50 116780043;15161874170453 -51 116780042;-7440456789669 -50 11678\
    0040;-8884138092551 -51 116780038;-7933552976565 -50 116780037;-10037713221815 -50 1167800\
    36;2111382608473 -48 116780035;6205255897359 -51 116780033;1568897545003 -50 116780032;-25\
    995159158929 -51 116779536;37243926810717 -50 116779504;-24240245291645 -51 116779503;1193\
    77412416943 -50 116779440;69115838387995 -51 116779439;-29567030499649 -51 116779437;10737\
    2070537621 -51 116779408;137351743603571 -51 116779407;19621705449719 -50 116779405;-70366\
    2736639 -48 116779404;843546015136223 -51 116779376;169131759413857 -51 116779375;91598592\
    45187 -49 116779373;-46277197447033 -51 116779372;82535592257119 -51 116779371;95174449031\
    2321 -51 116779344;267965165001243 -51 116779343;-71908581609961 -50 116779341;-1438947314\
    01013 -51 116779340;82438253567663 -49 116779339;120666765390091 -51 116779338;34768608815\
    2011 -50 116779280;266383711561867 -50 116779279;1417995690381 -47 116779277;1061235873305\
    5 -50 116779276;42834665084759 -50 116779275;-4564546917089 -49 116779274;-95626464804813 \
    -51 116779272;543207066342265 -51 116779216;-61249454356975 -51 116779215;-31310070112713 \
    -50 116779213;2850703649093 -50 116779212;6312509828739 -51 116779211;-55239409058569 -49 \
    116779210;110498823407869 -51 116779208;19539217881347 -50 116779206;92714814775707 -48 11\
    6779184;67627844058621 -51 116779183;17621216915701 -49 116779181;-7657211551 -38 11677918\
    0;45925331642759 -51 116779179;-89802673548055 -49 116779178;-270867039145235 -51 11677917\
    6;-64760916762349 -51 116779174;22636696109399 -48 116779173;-325098284211881 -51 11677915\
    2;-18271306657869 -48 116779151;-37388825567189 -51 116779149;153704652141583 -51 11677914\
    8;692943089881979 -51 116779147;441573109706311 -50 116779146;139480322907209 -51 11677914\
    4;415900423805177 -51 116779142;285772953797269 -51 116779141;41768609192431 -50 116779140\
    \x3b60144921790269 -51 116779120;83203016747095 -50 116779119;-4180292830181 -50 116779117\
    \x3b24243855298737 -50 116779116;-11098111011589 -46 116779115;20606425730091 -50 11677911\
    4;283075416678033 -51 116779112;-210127307423235 -51 116779110;-17109050648279 -51 1167791\
    09;100996163561467 -51 116779108;68271223675875 -51 116779107;471606537920445 -51 11677905\
    6;-41770011802749 -51 116779055;-16511499745899 -51 116779053;2354305450841 -49 116779052;\
    48569877654347 -51 116779051;-693536638157 -49 116779050;104732040742993 -50 116779048;149\
    3304539725 -51 116779046;38882435207029 -51 116779045;243183256891979 -51 116779044;-17068\
    6759256557 -51 116779043;-2731956492185 -51 116779041;9828318539963 -49 116778512;36098304\
    67419 -50 116778480;53760394450507 -51 116778479;2100940980427 -46 116778416;-347323385969\
    59 -51 116778415;8310381201229 -48 116778413;125759826309915 -51 116778384;30669518425761 \
    -50 116778383;91929241848627 -50 116778381;23291614663117 -49 116778380;-5833043308389 -4\
    9 116778352;1281882508947 -49 116778351;-5402129138081 -50 116778349;-12748533888345 -50 1\
    16778348;8352956638201 -51 116778320;-13847780526085 -49 116778319;-10300891872909 -50 116\
    778317;25276507967701 -51 116778316;2525746985929 -51 116778315;-19399548541243 -51 116778\
    314;21306175729 -51 116778256;58631025244815 -51 116778255;3836511805963 -47 116778253;238\
    86680526129 -51 116778252;-217195240329 -49 116778251;1247669785369 -50 116778250;29837162\
    87213 -51 116778248;-7137328846017 -48 116778192;23259123129161 -50 116778191;-27420444168\
    873 -51 116778189;-19913402325839 -51 116778188;-7318430563331 -51 116778187;805424083724\
    5 -51 116778186;1324820418943 -49 116778184;-860381315047 -49 116778182;89087616547883 -5\
    1 116778160;117233561799763 -51 116778159;29947034815859 -49 116778157;211517882819465 -5\
    1 116778156;24531700929645 -50 116778155;19664249426273 -51 116778154;8849699238575 -51 11\
    6778152;-40610611218565 -51 116778150;-3021363347909 -47 116778149;113059375593173 -51 116\
    778128;21983334111007 -50 116778127;14794090767707 -49 116778125;63963666466293 -50 116778\
    124;-2517109635397 -51 116778123;4326365370217 -47 116778122;21927844318353 -50 116778120;\
    53620074000335 -51 116778118;-5692152738973 -49 116778117;1691629624229 -50 116778116;2302\
    3231983833 -49 116778096;32878686068107 -50 116778095;65892125953731 -50 116778093;2277328\
    0021275 -48 116778092;9212536533825 -49 116778091;102286618934805 -51 116778090;6410771620\
    7509 -51 116778088;10035314498783 -51 116778086;-18848764685477 -49 116778085;-63279896716\
    611 -51 116778084;-36216488240159 -50 116778083;-40142416006743 -51 116778000;-11067280039\
    357 -49 116777999;36362059266323 -51 116777997;-263234952079 -45 116777996;-1186697286991 \
    -51 116777995;-970119560377 -48 116777994;-18024946988331 -51 116777992;6441756098059 -51 \
    116777990;5928751062971 -50 116777989;41640984494141 -51 116777988;22559945296485 -50 1167\
    77987;2163515577971 -51 116777984;14943233511557 -51 116777488;28497087949513 -49 11677745\
    6;7536728222385 -49 116777455;1309711655690877 -51 116777392;-3954701435607 -51 116777391;\
    102291183877735 -51 116777389;280725484269573 -49 116777360;664464598187017 -51 116777359;\
    -11588222663497 -51 116777357;7815818488385 -48 116777356;177693636373481 -50 116777328;20\
    681735890351 -51 116777327;3376475537553 -49 116777325;-54322375805313 -51 116777324;-2772\
    416225469 -49 116777323;913147106381557 -51 116777296;41850860689199 -48 116777295;-444013\
    12533415 -49 116777293;-377357110287455 -51 116777292;158416744543331 -51 116777291;115062\
    07434905 -50 116777290;70000394155695 -50 116777232;5669501483753 -46 116777231;5880346500\
    11 -46 116777229;-243109529808365 -51 116777228;-59934008842009 -51 116777227;-58998578458\
    9699 -51 116777226;-78537686307795 -51 116777224;37075873653931 -47 116777168;161459687414\
    337 -51 116777167;-757041008705 -47 116777165;-70978254142159 -51 116777164;1098115761763\
    9 -49 116777163;30554683181879 -49 116777162;16153202679047 -51 116777160;-73482516221997 \
    -51 116777158;392165558964843 -50 116777136;-5064805553119 -49 116777135;23778088182649 -4\
    8 116777133;-8203981032161 -49 116777132;238702282606423 -51 116777131;-6229973513771 -50 \
    116777130;-136800150054191 -50 116777128;89890930734233 -50 116777126;-38759246556287 -50 \
    116777125;257720732545371 -51 116777104;209597446693587 -50 116777103;15638846507731 -47 1\
    16777101;137809395114611 -49 116777100;75504992044883 -49 116777099;9935895385857 -45 1167\
    77098;-60522635004807 -50 116777096;647636978438021 -51 116777094;63381001603579 -51 11677\
    7093;117223867852719 -50 116777092;219167811933929 -50 116777072;523611382645821 -51 11677\
    7071;27899194154511 -48 116777069;128055058976353 -51 116777068;-25619355790271 -50 116777\
    067;244530302088557 -50 116777066;446195312292863 -51 116777064;-46085234741967 -50 116777\
    062;2918712631569 -49 116777061;285844378762385 -50 116777060;48407222122579 -48 116777059\
    \x3b417929630917 -50 116776464;317392891805 -46 116776432;644477096477 -49 116776431;16063\
    888268539 -50 116776368;-56590393549175 -51 116776367;-275156821811 -49 116776365;-5864097\
    121041 -50 116776336;4333310548147 -51 116776335;1132716818723 -50 116776333;266530297259\
    1 -48 116776332;5943479941243 -51 116776304;-9622002863785 -51 116776303;3192246310069 -5\
    0 116776301;-4010291915083 -50 116776300;10404777392705 -51 116776272;2808798740397 -51 11\
    6776271;-3295515036883 -50 116776269;9234748115191 -50 116776268;36816785246825 -51 116776\
    267;13673196063981 -50 116776266;-1167022650143 -48 116776208;-2514529774389 -51 116776207\
    \x3b11380395307321 -51 116776205;-19666063051575 -51 116776204;-11781467469085 -51 1167762\
    03;316724983199 -49 116776202;-875268743823 -47 116776200;-19962226337199 -51 116776144;11\
    00071977543 -49 116776143;-1006127413189 -48 116776141;-19901687704637 -50 116776140;-2004\
    0089571073 -51 116776139;17947510856931 -51 116776138;-15824210893693 -51 116776136;159024\
    38113517 -51 116776134;41931661227181 -51 116776112;2771837762355 -49 116776111;5900287910\
    285 -50 116776109;-364963816541 -49 116776108;-5034577297699 -51 116776107;-3761655310183 \
    -51 116776106;409972442797 -50 116776104;2076152842013 -49 116776102;-28248341719037 -51 1\
    16776101;-5735339153311 -49 116776080;903727475493 -49 116776079;8184107742505 -51 1167760\
    77;13637805652415 -50 116776076;-31247424760325 -51 116776075;-20590458564865 -50 11677607\
    4;22966621471 -51 116776072;908142631719 -51 116776070;-18517357681697 -51 116776069;25852\
    743074967 -51 116776068;-2027184301949 -51 116776016;-11123995862297 -51 116776015;-242146\
    856773 -47 116776013;3171217553709 -51 116776012;-2739711679291 -49 116776011;299779772297\
    99 -51 116776010;-4235674382477 -50 116776008;38928511281 -47 116776006;4949675441165 -50 \
    116776005;-7976984609643 -51 116776004;3898714720359 -50 116776002;-41428140274777 -51 116\
    775984;-61541911284347 -51 116775983;4822647867351 -51 116775981;-24191742554467 -51 11677\
    5980;1520765181155 -49 116775979;4184824182745 -51 116775978;-5519387965127 -49 116775976;\
    -9778303660605 -50 116775974;-22658190436015 -51 116775973;-5129744012949 -51 116775972;-7\
    946269741075 -50 116775970;-8914572449495 -51 116775969;-2596436073443 -48 116775952;22486\
    676621589 -51 116775951;-371516391369 -49 116775949;-15590820077887 -50 116775948;-2825752\
    3871201 -51 116775947;-28989800595685 -51 116775946;6991950557209 -49 116775944;-357364800\
    3343 -50 116775942;18900435100535 -50 116775941;-18823000024363 -50 116775940;-82520012471\
    61 -51 116775938;-11748209778695 -51 116775937;-3421273899881 -50 116775936;2705663194553\
    9 -51 116775440;16142395969667 -51 116775408;-2493140159371 -50 116775407;4558244734745 -4\
    9 116775344;2520794502279 -51 116775343;-6144213305659 -49 116775341;-14267630601563 -50 1\
    16775312;-10791917847333 -51 116775311;8142524563087 -49 116775309;3505188338025 -50 11677\
    5308;16404826093723 -51 116775280;5130946129387 -49 116775279;-4244288700031 -51 116775277\
    \x3b-316388936985 -51 116775276;-34514139007629 -51 116775248;-1365476812921 -50 116775247\
    \x3b-41847326778147 -51 116775245;-1850508703989 -51 116775244;6519484545877 -51 116775243\
    \x3b15867802569109 -51 116775242;-3265187727751 -49 116775184;-5763895793871 -49 116775183\
    \x3b-2464989378877 -50 116775181"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1794).take 430) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows).drop 258).take 430 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 258 430 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3970).take 396) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows).drop 386).take 396 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 386
    396 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 826
    (certificateNumeral% "694584836758223395365640035841621764784138759945374485320520468623411\
    0190706189678547948524157891927149627187484540123888310708322064323350724256632644127008\
    31161334826247266187061648200146089317008338359754513450022727504360277267031874218")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 1794).take 430)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 3970).take 396) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-634743937533 -51 116775180;958180781\
    8425 -51 116775179;92798302317 -44 116775178;21241491848503 -51 116775176;-262200206995 -5\
    0 116775120;33683310150119 -51 116775119;7698577873803 -49 116775117;-11997291731987 -51 1\
    16775116;-4599687196749 -51 116775115;14423630870467 -50 116775114;-1862981859455 -49 1167\
    75112;-9701657276163 -50 116775110;1346972111947 -48 116775088;-29111459524605 -51 1167750\
    87;-9802641223959 -49 116775085;13245735921095 -51 116775084;-7281014170355 -51 116775083;\
    13214339675415 -51 116775082;4634403778253 -50 116775080;-5199373578373 -51 116775078;7950\
    23721633 -51 116775077;-15828658072315 -51 116775056;763525942275 -47 116775055;-402386030\
    6829 -49 116775053;23741200814979 -51 116775052;-618776790157 -46 116775051;3515902907326\
    9 -51 116775050;23007731657575 -50 116775048;-1263307671383 -48 116775046;130050410091 -4\
    3 116775045;7857463840647 -51 116775044;-9380755538791 -51 116774992;11909114324369 -50 11\
    6774991;126385973825 -45 116774989;-20515647563423 -51 116774988;-1594051238101 -51 116774\
    987;-15651554087971 -50 116774986;5716781099037 -51 116774984;10794172809331 -50 116774982\
    \x3b-5988771955859 -49 116774981;-18397427717125 -51 116774980;-23685772143 -43 116774978;\
    -5328505023157 -51 116774960;-49392030059607 -51 116774959;7194920602619 -50 116774957;-38\
    538016998897 -51 116774956;11332520251393 -50 116774955;-3628031956577 -49 116774954;-6365\
    9207477 -47 116774952;-3738215866997 -49 116774950;-9744482639 -41 116774949;756915042364\
    9 -50 116774948;291280907935 -50 116774946;-574428661159 -48 116774945;4080264407623 -51 1\
    16774319;-13992958961321 -50 116774317;25581964602503 -51 116774288;18380883098929 -50 116\
    774287;5471212883937 -51 116774285;1118156709489 -50 116774284;-4135272764993 -50 11677425\
    3;-19128936527857 -51 116774252;-10115757741057 -50 116774064;-6360018254635 -51 116774063\
    \x3b10496557816853 -50 116774061;-17044783725319 -51 116774060;-2754083747771 -50 11677405\
    9;-5302498023909 -51 116774058;6885281629365 -51 116774053;51148919062359 -51 116774032;23\
    697879775807 -50 116774031;-16203516309917 -51 116774029;610391363461 -46 116774028;-79736\
    37243637 -50 116774027;37155354161037 -50 116774026;13348923626377 -51 116774024;126913542\
    59667 -50 116774021;9549974762571 -49 116774020;13693880153405 -51 116773968;334075157493\
    5 -51 116773967;-25657036358785 -51 116773965;-1354952882703 -49 116773964;-1229316490547\
    5 -50 116773963;-4144492718843 -50 116773962;-1238486193769 -50 116773960;3660825120269 -5\
    1 116773958;17732271958533 -50 116773957;5384826491503 -49 116773956;25181658480075 -51 11\
    6773954;14104384607599 -51 116773901;47815423480839 -51 116773900;-677148854375 -47 116773\
    899;1673353116725 -47 116773893;2056666634639 -51 116773892;-701223277347 -50 116773890;-1\
    688361624197 -48 116773888;-11207879702601 -50 116773295;5107570148421 -49 116773293;-2750\
    744213187 -51 116773264;-5434081895561 -50 116773263;626190218847 -51 116773261;2688316641\
    859 -48 116773260;-1853267168889 -48 116773229;141631481503 -51 116773228;-34875484659203 \
    -51 116773040;30978018529637 -51 116773039;3157135657775 -47 116773037;28444428263601 -51 \
    116773036;-19704564492093 -51 116773035;2329414384713 -49 116773034;-7334043034093 -50 116\
    773029;-41089991507731 -51 116773008;-2011659896815 -49 116773007;-2962009307267 -51 11677\
    3005;-250051870183 -49 116773004;-2174136360371 -50 116773003;45709592615779 -51 116773002\
    \x3b17199292736281 -51 116773000;6558851240185 -49 116772997;-10339803255269 -51 116772996\
    \x3b10941998574241 -50 116772944;16085896647487 -51 116772943;-1080962856187 -46 116772941\
    \x3b2856852610901 -51 116772940;1112822789509 -51 116772939;-6573739785781 -51 116772938;-\
    7522676571503 -51 116772936;40109608973 -42 116772933;1287410247867 -49 116772932;31703542\
    33715 -51 116772930;-15391652221365 -51 116772240;1838391600049 -49 116772239;444171607065\
    7 -48 116772237;315412030191 -47 116772236;-1956674055101 -48 116772204;30910818318941 -5\
    1 116772016;-19257777894907 -51 116772015;-26838213507313 -51 116772013;-12823924983001 -5\
    0 116772012;3888431424205 -50 116772011;-7666234788223 -49 116772010;2329131915125 -51 116\
    772005;-29461966900331 -51 116771984;4031811654067 -51 116771983;-1031167283621 -51 116771\
    981;45141083451347 -51 116771980;-2031984928771 -48 116771979;24966029307079 -51 116771978\
    \x3b7209469243715 -49 116771976;6185461344889 -50 116771973;4257247422195 -49 116771972;86\
    132948383 -48 116771888;-15471302803327 -50 116771887;-40400487801951 -51 116771885;-55288\
    97166445 -50 116771884;-27700324979061 -51 116771883;-194228991001 -51 116771882;372377316\
    8265 -49 116771880;-4645828400861 -50 116771878;-37204312787729 -51 116771877;112798524535\
    1 -48 116771876;15902438113517 -51 116771873;25357597427227 -50 116771855;-7110290165291 -\
    49 116771852;-28191838459695 -51 116771851;31842915479047 -51 116771845;13150237548999 -4\
    9 116771844;7145745838707 -51 116771841;4597727391741 -50 116771840;19251682710523 -50 116\
    771312;-5468232751871 -51 116771311;21722301224725 -51 116771216;-20095197794085 -51 11677\
    1215;-11469537777449 -51 116771213;-949138409999 -49 116771212;-24397841630213 -51 1167711\
    83;-22532094456835 -50 116771180;4873563549179 -48 116771179;36246591483403 -51 116770992;\
    17526012959895 -50 116770991;1761022985669 -47 116770989;-27679081620469 -51 116770988;-15\
    046014798453 -51 116770987;23417166216341 -51 116770986;4009905085571 -47 116770981;-22180\
    601559631 -50 116770960;-11428238125497 -51 116770959;5419312751673 -50 116770957;67907586\
    203711 -51 116770956;-54316899398375 -51 116770955;1757432437277 -45 116770954;43257628022\
    7 -46 116770952;100821352731 -44 116770949;7289448537715 -50 116770948;-37446302930637 -5\
    1 116770864;-105401177520169 -51 116770863;7934862563025 -49 116770861;-9974764498921 -51 \
    116770860;14435293878153 -51 116770859;962401770353 -51 116770858;-46059358449581 -51 1167\
    70856;-3457882709993 -51 116770854;7262917007173 -50 116770853;3339537775407 -51 116770852\
    \x3b-20915669212671 -51 116770849;3928400750197 -50 116768080;-1281100119999 -49 116768074\
    \x3b-2403850225299 -51 116768016;-1541972034289 -48 116768015;945367871981 -51 116768010;-\
    1270917704515 -51 116768008;295220954609 -45 116767920;-18688816629517 -51 116767919;-1695\
    2687489609 -51 116767917;10863663573415 -51 116767914;4015535757047 -48 116767912;24953796\
    87867 -49 116767909;-2069937091017 -50 116767856;-38879861792133 -51 116767855;7139023992\
    7 -49 116767853;-2540476409661 -48 116767852;21167904185991 -51 116767850;13649034619121 -\
    51 116767848;-4704138612893 -50 116767845;9477652372671 -51 116767843;6442292397773 -49 11\
    6767824;3580143648409 -51 116767823;6869279125257 -50 116767821;5405738267179 -51 11676782\
    0;-4489013312093 -49 116767818;2333382577127 -48 116767816;3542516565541 -50 116767814;363\
    5937672393 -49 116767813;23324606735133 -51 116767811;-8583535473001 -51 116767810;-208451\
    5157371 -50 116767786;-10377260546441 -51 116767784;12139570850383 -50 116767781;547128125\
    6547 -49 116767779;4155381091207 -51 116767778;7961470942299 -51 116767777;12883264708063 \
    -50 116767760;4735193146053 -50 116767759;-2934254276565 -49 116767757;10959892885095 -51 \
    116767756;-2661413255063 -50 116767755;8226664247139 -50 116767754;-540511575593 -51 11676\
    7752;24595935944975 -51 116767750;7669358908877 -49 116767749;-10166803661079 -50 11676774\
    7;6779795074631 -50 116767746;-13352838015205 -51 116767745;534664701089 -51 116765872;-14\
    35886383091 -48 116765869;5597421672187 -51 116765866;-2853359552901 -50 116765861;-138101\
    50958539 -49 116765808;-38594870364235 -51 116765807;-12660528720469 -49 116765805;-370993\
    69344089 -51 116765804;850687181963 -48 116765802;-9088039920997 -51 116765800;12270974748\
    87 -48 116765797;-4657240692055 -51 116765795;3696908070623 -50 116765770;-3562497610413 -\
    49 116765768;-20352181612521 -51 116765765;2234431135539 -50 116765763;2651558310111 -49 1\
    16765762;9708275597149 -50 116765709;36294463570741 -51 116765708;3809453782045 -51 116765\
    707;-13411819093947 -51 116765701;-10805243595189 -51 116765699;11304205748749 -51 1167656\
    98;26774561474411 -50 116719024;9509743453663 -50 116719021;26372084714541 -51 116718992;2\
    9611486730647 -51 116718991;-981566755439 -47 116718989;1842390145819 -51 116718988;-69315\
    36942085 -51 116718957;185006673051 -45 116718956;-314993762417 -44 116718925;119991561678\
    5 -51 116718924;4113704969439 -50 116718923;77007301147811 -52 116718922;19719564458583 -5\
    1 116718861;-174711421431 -47 116718860;349346677407 -46 116718859;-4185767339791 -49 1167\
    18858;21524005204925 -50 116718856;-17408816709223 -50 116718765;-9123118735733 -50 116718\
    764;25673139392901 -51 116718763;38599542747 -49 116718762;-11501644624311 -51 116718760;1\
    2122420028265 -49 116718757;4126925102685 -51 116718733;3935552037571 -50 116718732;-16616\
    46739671 -50 116718731;-7375430750781 -50 116718730;5195529076365 -51 116718728;8662807151\
    27 -51 116718725;28190119970135 -50 116718724;44274689507543 -51 116718701;-1422768776625\
    3 -50 116718700;27713139901 -44 116718699;-29170988676143 -51 116718698;18551018750529 -5\
    1 116718696;-1999833649135 -51 116718693;8300606269619 -51 116718692;64817145312033 -52 11\
    6718691;-4334490583457 -50 116718640;-1657470353219 -51 116718639;-36524854677027 -51 1167\
    18637;-229140270921 -47 116718636;13623283593607 -51 116718635;5168038578787 -50 116718634\
    \x3b23315245804123 -51 116718632;3648515204679 -50 116718629;3812095993837 -50 116718628;-\
    470170960381 -50 116718627;115465144615715 -52 116718626;4379099415585 -51 116718625;19211\
    12799675 -49 116718605;8370264158215 -48 116718604;-2097628296563 -49 116718603;-123449789\
    04541 -51 116718602;-11422511261997 -51 116718600;17501013053607 -51 116718597;36075971916\
    865 -51 116718596;-4014074693571 -49 116718595;-2313791066369 -51 116718593;2516096164312\
    9 -51 116718592;119574067235333 -52 116718000;8786210161447 -51 116717997;23846824412555 -\
    50 116717968;59421438878545 -51 116717967;7788060213653 -50 116717965;362388296307 -51 116\
    717964;-1263343292237 -50 116717933;-14662082203879 -51 116717932;-7514880070521 -50 11671\
    7901;32503290275697 -51 116717900;4628251563397 -50 116717899;32523088533843 -50 116717898\
    \x3b769529795325 -48 116717837;21575477902893 -51 116717836;1279503983171 -50 116717835;-7\
    152949009683 -50 116717834;122479849838953 -52 116717832;-18349438940997 -50 116717741;116\
    10207301979 -49 116717740;1814715521543 -51 116717739;39343418611653 -51 116717738;-756874\
    9986869 -50 116717736;94188552125047 -52 116717733;1493259208325 -48 116717709;23645428100\
    37 -51 116717708;1162350209601 -50 116717707;-3751099535219 -49 116717706;-11385679347433 \
    -51 116717704;-44857969371393 -51 116717701;69407870945263 -51 116717700;-15417330661643 -\
    51 116717677;-8123759692963 -49 116717676;1325641783975 -50 116717675;-7078239078181 -49 1\
    16717674;-10589345364253 -51 116717672;70134787119 -45 116717669;96906642287 -44 116717668\
    \x3b139330533841727 -52 116717667;4300021770541 -48 116717616;9252709001127 -49 116717615;\
    -33166780136579 -51 116717613;7169510099731 -50 116717612;211548911535 -51 116717611;-5709\
    503488199 -51 116717610;7451442627247 -51 116717608;-11329543007947 -50 116717605;18256777\
    618701 -50 116717604;-292570293717 -46 116717603;69116497150305 -51 116717602;-88616934863\
    53 -51 116717601;-3162894890171 -50 116715024;52330623375047 -51 116714992;6808916993369 -\
    49 116714991;-2379297966153 -47 116714928;-9297121755305 -50 116714927;2654415944963 -51 1\
    16714925;-1435502711509 -51 116714896;-14983944734429 -50 116714895;-1059163303217 -50 116\
    714893;6642222575551 -50 116714892;2447032268841 -51 116714864;187179419155 -49 116714863;\
    15666081650187 -51 116714861;300458853049 -49 116714860;5680142352149 -51 116714832;255004\
    00035619 -50 116714831;-1610892579655 -49 116714829;34268381786715 -51 116714828;356765397\
    38201 -51 116714827;10273626862275 -50 116714826;17539322518651 -50 116714768;119764177567\
    95 -51 116714767;-9745451602211 -49 116714765;3535950798611 -51 116714764;11461353464107 -\
    51 116714763;-12469213875801 -51 116714762;-2496596402979 -48 116714760;-6702681035099 -5\
    1 116714672;-4692352673637 -50 116714671;62693597960947 -51 116714669;4020803170199 -47 11\
    6714668;29984351414965 -51 116714667;-24558520149995 -51 116714666;-15328179073531 -50 116\
    714664;16747964626803 -50 116714661;-770972094469 -49 116714640;593405598579 -49 116714639\
    \x3b-48947331168251 -51 116714637;-6494680886577 -50 116714636;-10330273595899 -50 1167146\
    35;-21415048549169 -51 116714634;21382530066207 -51 116714632;-1387326021411 -49 116714629\
    \x3b5329257932423 -51 116714628;-12486450172173 -51 116714608;-5887362971565 -48 116714607\
    \x3b-27328107935913 -51 116714605;3410491899381 -48 116714604;-17820346070939 -50 11671460\
    3;5194717452131 -51 116714602;34364682331615 -51 116714600;34374440044249 -51 116714597;-1\
    8671731692453 -51 116714596;-19114553826183 -51 116714595;-888621462785 -49 116714544;2128\
    2708644483 -51 116714543;2021053432703 -50 116714541;138756877457 -50 116714540;-155531733\
    3833 -50 116714539;8445411106341 -51 116714538;93661286107 -51 116714536;-215065560403 -4\
    9 116714533;-6068582616485 -50 116714532;21952179840333 -50 116714531;-9130356035185 -50 1\
    16714529;2074193564189 -50 116714512;41146187575877 -51 116714511;-6338758689181 -51 11671\
    4509;10345728521047 -49 116714508;13872759565135 -51 116714507;-9545696877473 -50 11671450\
    6;33048332236465 -51 116714504;-48888262070537 -51 116714501;2034091681707 -50 116714500;3\
    4253063399811 -51 116714499;2174419920709 -48 116714497;836134033577 -51 116714496;2393218\
    133973 -49 116714000;178820369579885 -50 116713840;1084239838563 -48 116713837;-1782414698\
    285 -49 116713835;443828971703771 -51 116713808;428822550683211 -51 116713803;-75409279235\
    07 -51 116713802;26383252728749 -47 116713648;140501513206991 -50 116713645;9868668617211\
    7 -51 116713643;-217844284006423 -51 116713642;-37086650001103 -51 116713640;1470367491561\
    13 -50 116713637;-95246965975661 -51 116713616;20850709592105 -51 116713615;2501628518832\
    9 -51 116713613;287141480022757 -51 116713611;413296000900203 -51 116713610;-4251517093267\
    1 -50 116713608;241732107237563 -51 116713605;37807164077665 -50 116713604;-20772052335777\
    3 -51 116713584;-87886853916387 -50 116713579;185081296391583 -51 116713578;-1810373390348\
    3 -50 116713573;-113670659576671 -51 116713572;42895713258777 -51 116713571;3055701821601\
    1 -47 116713520;60143013307409 -51 116713519;-1518484086855 -50 116713517;-6902023954883 -\
    50 116713516;11902977644637 -51 116713515;155549163511275 -51 116713514;94905488970457 -5\
    0 116713512;56330788838747 -50 116713509;92488914468777 -50 116713508;36278702166505 -51 1\
    16713507;1575816995845 -49 116713505;152610242348903 -52 116712880;9828318539963 -49 11671\
    2877;-784225135241 -49 116712848;80654356904735 -51 116712847;3609830467419 -50 116712845;\
    53760394450507 -51 116712844;-5833043308389 -49 116712813;1281882508947 -49 116712812;1053\
    561632247 -51 116712781;-544170709923 -50 116712780;-79362520501 -48 116712779"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2224).take 272) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows).drop 176).take 272 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 176 272 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4366).take 272) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows).drop 270).take 272 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 270 272
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 544
    (certificateNumeral% "176281591677399622487912471120475518619350089120513329515678630708322\
    0586250045001396450295850827127730638252745790840635392")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2224).take 272)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4366).take 272) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7608472994437 -49 116712778;128065131\
    23749 -50 116712717;4898943734129 -49 116712716;1477068585485 -50 116712715;-1826299806507\
    9 -51 116712714;98030414494563 -52 116712712;57882758541265 -50 116712621;2748419284291 -4\
    5 116712620;22170855061121 -51 116712619;9277402175161 -50 116712618;3738146871825 -48 116\
    712616;-9921374550471 -52 116712613;-17484074877315 -51 116712589;8335573331605 -48 116712\
    588;-11169813554859 -51 116712587;23069535311363 -50 116712586;-3320849816225 -51 11671258\
    4;18965421337095 -51 116712581;16478531999535 -52 116712580;37221319308937 -51 116712557;3\
    9886490493515 -50 116712556;15358979552615 -51 116712555;11168647361537 -49 116712554;1672\
    8084235 -40 116712552;-42758876566601 -51 116712549;-94544441900147 -51 116712548;-3694477\
    6920565 -51 116712547;8677327146045 -50 116712461;12363316494451 -51 116712460;-2964087525\
    47 -49 116712459;6150015330739 -50 116712458;-3380415677061 -48 116712456;567830386963 -4\
    6 116712453;20773242606131 -50 116712452;44972362624993 -51 116712451;9414029163991 -49 11\
    6712448;83198571021203 -52 116710832;417929630917 -50 116710829;-4834143834921 -51 1167108\
    00;29420645156415 -50 116710799;317392891805 -46 116710797;644477096477 -49 116710796;5943\
    479941243 -51 116710765;-9622002863785 -51 116710764;22480900933687 -51 116710733;-3518161\
    679753 -49 116710732;601982534465 -48 116710731;87428105280869 -52 116710730;124531901258\
    5 -51 116710669;-15058870506997 -51 116710668;10625185706967 -51 116710667;4621732965455 -\
    51 116710666;39342041485907 -51 116710664;50968455367495 -51 116710573;3832984423015 -49 1\
    16710572;13656021078051 -51 116710571;1446277761029 -50 116710570;23214383640161 -51 11671\
    0568;11914848518615 -50 116710565;5187140153143 -51 116710541;3932369480537 -51 116710540;\
    -4976857953397 -50 116710539;1231783715723 -47 116710538;4991112683501 -51 116710536;16197\
    32488731 -49 116710533;52724615236803 -52 116710532;-5118479924457 -51 116710448;57716793\
    7 -40 116710447;-2027184301949 -51 116710445;-11123995862297 -51 116710444;-2739711679291 \
    -49 116710443;7549469575487 -49 116710442;-7236767856045 -49 116710440;2422673613751 -51 1\
    16710437;-36780589145175 -51 116710436;46392800466603 -52 116710434;3898714720359 -50 1167\
    10433;34375951443909 -51 116710413;22671761169735 -51 116710412;1427619250181 -50 11671041\
    1;5660252792623 -50 116710410;28771570300761 -51 116710408;20971153990951 -51 116710405;-2\
    341141356849 -48 116710404;11077462112469 -51 116710401;12372106778211 -49 116710400;-7931\
    304445613 -51 116709808;27056631945539 -51 116709805;-11704609538891 -51 116709776;-475348\
    348369 -50 116709775;16142395969667 -51 116709773;-2493140159371 -50 116709772;16404826093\
    723 -51 116709741;5130946129387 -49 116709740;-14277274031733 -50 116709709;-3922565946880\
    5 -51 116709708;7341142281581 -50 116709707;-9345191404297 -50 116709645;-1379455351329 -4\
    8 116709644;21448347840743 -51 116709643;-22689701081851 -51 116709549;-3602873979941 -48 \
    116709548;-7934644311491 -50 116709547;-2051119947011 -51 116709546;-165614183527 -46 1167\
    09544;3140196438467 -49 116709541;-3704095148163 -50 116709517;-12925741025227 -51 1167095\
    16;-2446730377923 -51 116709515;17104571203361 -51 116709514;2533645900177 -48 116709512;1\
    3186264037431 -51 116709509;3038094612773 -51 116709508;-6938527148023 -50 116709424;-1042\
    7433268405 -51 116709423;-9380755538791 -51 116709421;11909114324369 -50 116709420;-159405\
    1238101 -51 116709419;-2599491810053 -49 116709418;-8614421997331 -51 116709416;-309381868\
    04055 -51 116709413;-6519355581555 -49 116709412;4482799520437 -51 116709410;-23685772143 \
    -43 116709409;12491881093969 -49 116706736;7303103361839 -50 116706735;1118156709489 -50 1\
    16706733;37773679318597 -51 116706704;1585290617261 -48 116706703;5471212883937 -51 116706\
    701;-13992958961321 -50 116706700;-19128936527857 -51 116706669;-4135272764993 -50 1167066\
    68;-6714739953467 -50 116706640;-12387915511353 -50 116706639;-9586301360371 -49 116706637\
    \x3b13454490548645 -50 116706636;-5579688906735 -50 116706635;-7562332268607 -51 116706634\
    \x3b11363643117701 -51 116706576;-18618505675901 -51 116706575;-1660519590203 -50 11670657\
    3;-4530231518391 -49 116706572;-1427771586513 -49 116706571;-21953596725279 -51 116706570;\
    -23238529806559 -50 116706568;-10323361485843 -51 116706480;-14777321939927 -51 116706479;\
    -1401213112769 -49 116706477;-10581845144037 -51 116706476;706401289741 -48 116706475;-249\
    4639236417 -47 116706474;1364971728921 -49 116706472;515271420739 -49 116706469;-285273734\
    7815 -48 116706448;-6705662498619 -50 116706447;-1817109292961 -51 116706445;-404624617192\
    1 -51 116706444;-5118094070611 -50 116706443;280406605677 -45 116706442;41291757146099 -5\
    1 116706440;32507431752335 -50 116706437;3676394835635 -51 116706436;-35000649040599 -51 1\
    16706352;-23167322544003 -51 116706351;13693880153405 -51 116706349;3340751574935 -51 1167\
    06348;-12293164905475 -50 116706347;-157022476203 -49 116706346;-9898182197267 -51 1167063\
    44;12328665331721 -50 116706341;1769180100337 -49 116706340;25181658480075 -51 116706337;7\
    187263807307 -50 116706320;1082550957859 -50 116706319;-45838399585 -45 116706317;-2125064\
    627023 -50 116706316;-677148854375 -47 116706315;-9708059172917 -49 116706314;-54528352837\
    751 -51 116706312;14074087194519 -51 116706309;-10595648076107 -51 116706308;267132493986\
    1 -51 116706305;1930418119023 -51 116706304;1906052758813 -49 116705648;141631481503 -51 1\
    16705645;2688316641859 -48 116705643;34985266105379 -51 116705616;1567814550095 -50 116705\
    611;62744296686917 -51 116705456;-61598326166777 -51 116705453;-12210536276041 -51 1167054\
    51;2329414384713 -49 116705450;10700719858017 -50 116705448;-7334043034093 -50 116705445;-\
    1530726755697 -47 116705424;18434587329 -45 116705423;-18992670479299 -51 116705421;792239\
    1845651 -49 116705419;6121205045393 -50 116705418;8208510653463 -49 116705416;103452098307\
    7 -49 116705413;-10339803255269 -51 116705412;-28503285401593 -50 116705328;-3512655461298\
    3 -51 116705327;3528929898685 -50 116705325;16085896647487 -51 116705324;434753252089 -49 \
    116705323;5566450844163 -50 116705322;-11529924147245 -51 116705320;42065738578061 -51 116\
    705317;-6671366917453 -50 116705316;23600634827399 -51 116705313;52402564052153 -51 116704\
    656;104587833065061 -51 116704655;30057040441869 -51 116704429;-2133773263639 -48 11670442\
    8;14436393254971 -51 116704426;57917819950633 -51 116704421;81151769021657 -51 116704397;6\
    344453733109 -49 116704396;-5739943880691 -49 116704394;-8845293304793 -51 116704392;33569\
    798585445 -51 116704389;168743515028255 -52 116704388;2718327927367 -47 116704268;84994450\
    5337 -47 116704261;20202774352931 -51 116704260;54415964356999 -52 116704256;-971656312781\
    3 -50 116702640;-1281100119999 -49 116702637;9921243407119 -51 116702608;9712390757981 -5\
    1 116702607;945367871981 -51 116702605;-1270917704515 -51 116702604;8226664247139 -50 1167\
    02573;-540511575593 -51 116702572;971767141299 -46 116702541;-33544772286211 -51 116702540\
    \x3b-2784916153805 -50 116702539;9624452823605 -51 116702477;-34702516278857 -51 116702476\
    \x3b6601967448403 -51 116702475;4006198727139 -50 116702381;-19085791059427 -50 116702380;\
    1340921584679 -49 116702379;-4598475757771 -51 116702378;6279514850585 -49 116702376;18831\
    451906675 -51 116702373;4938112159933 -50 116702317;-9680762690425 -50 116702316;199741542\
    2609 -51 116702315;-714452064473 -49 116702314;7656464946707 -51 116702312;17092004951299 \
    -51 116702309;3457423532301 -51 116702307;-471371839649 -51 116702256;2639297423611 -51 11\
    6702255;6442292397773 -49 116702253;3580143648409 -51 116702252;24595935944975 -51 1167022\
    51;-14175414821837 -51 116702250;51065889345 -48 116702248;10341146309315 -49 116702245;41\
    130271317487 -51 116702243;-20260014117707 -51 116702242;-8583535473001 -51 116702241;5762\
    729856283 -49 116702221;2101417279583 -50 116702220;415114509997 -47 116702219;27088083367\
    445 -51 116702213;-1914751094605 -49 116702211;-1626580253283 -49 116702209;-562591674440\
    1 -51 116698448;-27512915583841 -50 116698384;-31121423572995 -51 116698383;-143588638309\
    1 -48 116698288;-5282079477545 -49 116698287;3080290722745 -50 116698285;5597421672187 -5\
    1 116698282;22963769181643 -51 116698280;-2853359552901 -50 116698277;-1844612310731 -47 1\
    16698224;-37099369344089 -51 116698223;-107386333237 -50 116698221;-934180848905 -48 11669\
    8220;-16158271725939 -51 116698218;-9088039920997 -51 116698216;1227097474887 -48 11669821\
    3;-4657240692055 -51 116698211;3696908070623 -50 116698154;-3562497610413 -49 116698152;-2\
    0352181612521 -51 116698149;2234431135539 -50 116698147;2651558310111 -49 116698145;870347\
    3558573 -50 116698128;8402301911759 -50 116698127;62800127411 -46 116698125;1948985974722\
    3 -51 116698124;3809453782045 -51 116698123;-13411819093947 -51 116698117;-10805243595189 \
    -51 116698115;11304205748749 -51 116698113;35981540241709 -51 116391181;94171380243321 -5\
    2 116391180;-53884702985 -45 116391177;29024205331489 -51 116391176;-5215672421087 -50 116\
    391119;-18119813960545 -51 116391112;18597096045279 -52 116391111;-1970884096803 -49 11639\
    1080;1300510723039 -49 116391078;5606837310165 -50 116391077;28397611332247 -51 116391017;\
    -8161618396861 -51 116391016;-61824803537 -46 116391014;-7385671079587 -51 116391013;-6069\
    876081351 -51 116391012;8039765850673 -49 116391011;-14708094348743 -50 116390924;15654006\
    74783 -49 116390923;2098195370459 -49 116390920;-1285816779927 -50 116390918;-500459195137\
    9 -51 116390917;-326712710985 -50 116390915;27818282672077 -52 116390913;927663836263 -46 \
    116390912;24119644663995 -50 116387312;87394974857463 -51 116387311;-2813674260837 -50 116\
    387088;4827164214597 -51 116387087;5327668653465 -50 116387085;88094364244055 -52 11638708\
    4;-14291548747463 -51 116387081;5809897320833 -49 116387080;7641011453473 -50 116387055;46\
    596358257541 -51 116387052;9577401773331 -49 116387051;4623239605567 -50 116387048;7005190\
    162093 -51 116387023;1210956044073 -51 116387016;1598910830599 -51 116387015;-630305196866\
    55 -51 116386991;19120864790045 -51 116386984;2965412013151 -51 116386983;11560658939 -42 \
    116386982;68265202352535 -52 116386981;7693009005163 -50 116386928;21398967066041 -51 1163\
    86927;-13070482495439 -50 116386921;322423037795 -48 116386920;9105615270391 -50 116386919\
    \x3b4551566634675 -50 116386918;3224301875739 -50 116386917;5499198781149 -49 116386916;47\
    204121826023 -52 116386915;44429836290795 -51 116386831;17010238980815 -50 116386828;23273\
    90669207 -49 116386827;17635752864253 -51 116386824;-10492183203283 -51 116386823;-4602871\
    283967 -50 116386822;-1637709292935 -49 116386821;-2189312711181 -51 116386819;28530004460\
    73 -50 116386817;-10393284149469 -51 116386816;12129087985469 -50 116385168;21328687718219\
    7 -52 116385167;71127429127541 -51 116385165;94412473011477 -51 116385164;6486536157831 -5\
    0 116385132;19865100079799 -51 116385037;-2220445556261 -51 116385036;8787274495241 -50 11\
    6385035;-10987824329469 -51 116385033;91975605738867 -52 116385032;-7957957246467 -50 1163\
    84975;-58869021341211 -51 116384972;193245830129 -50 116384971;1495805217923 -49 116384968\
    \x3b1166664212209 -48 116384967;44532631235055 -51 116384940;666097355805 -50 116384939;-9\
    437118869417 -50 116384936;-11505256316309 -51 116384934;39130298703 -52 116384933;2372698\
    2560073 -49 116384877;59417827452073 -50 116384876;-6868228034821 -50 116384875;5688107826\
    165 -51 116384873;22136938497273 -51 116384872;11302657926775 -49 116384870;-2621463452034\
    5 -51 116384869;32376457597627 -51 116384868;104167876156165 -52 116384867;27547953976299 \
    -51 116384780;686452023707 -48 116384779;-8566357765473 -50 116384776;3551034900983 -51 11\
    6384774;9019690161125 -51 116384773;18228832709295 -51 116384771;20721562187385 -51 116384\
    768;93876735517157 -51 116384013;148980489042555 -50 116384012;33943517836627 -51 11638400\
    9;172465953728189 -52 116384008;24816000326967 -51 116383951;116581489709 -51 116383944;33\
    525590070411 -52 116383943;18564418254143 -49 116383912;-279582658003 -46 116383910;248721\
    43349525 -50 116383909;95867932273037 -51 116383849;30443780539729 -51 116383848;-16560007\
    756979 -50 116383846;75246595484319 -51 116383845;23556472140081 -50 116383844;20872599023\
    5713 -52 116383843;83013900275793 -52 116374829;49128307329101 -51 116374825;2234366608311\
    5 -51 116374797;58274317372303 -52 116374796;870818331931 -50 116374793;4196266340973 -48 \
    116374792;-7975707244801 -50 116374736;8121321225891 -51 116374735;8384038366931 -50 11637\
    4729;-14162097580929 -51 116374728;27514591533919 -51 116374727;-40821027807009 -51 116374\
    697;-3488741271701 -48 116374696;5895181567633 -50 116374694;82516931966319 -52 116374693;\
    -17503575214437 -51 116374633;2445688695605 -50 116374632;6187813044097 -49 116374630;1150\
    7381520323 -51 116374629;35709292962995 -51 116374627;-10575490010885 -50 116374541;-13382\
    09584609 -50 116374540;181451604919 -47 116374539;2666193393255 -49 116374537;198409702664\
    1 -49 116374536;4671527456169 -51 116374534;-1195566406801 -51 116374533;7555378012409 -5\
    1 116374531;150044670507461 -52 116374529;34764314321133 -52 116374528;-2587572597167 -49 \
    116370736;-22022882838709 -50 116370735;2203711035347 -51 116370733;-11224942644747 -51 11\
    6370729;-4812354764291 -51 116370704;3716332811469 -48 116370703;26696607745143 -51 116370\
    701;11245587927775 -51 116370700;4169862146905 -50 116370697;12984335109845 -50 116370696;\
    13395052316809 -51 116370669;361817405773 -48 116370668;3190726898169 -50 116370665;142273\
    70857963 -51 116370664;1038856221669 -50 116370640;5986720630547 -49 116370639;-1268588557\
    2785 -51 116370633;-3457063479839 -51 116370632;-584254443403 -50 116370631;6382117252497 \
    -50 116370608;4577500155949 -49 116370607;-1795227023413 -47 116370601;-8972350429571 -51 \
    116370600;-8749751260811 -50 116370599;5370339339173 -51 116370598;-1813847328581 -48 1163\
    70597;-206847167489 -46 116370544;14340137710071 -50 116370543;-2478809684929 -50 11637053\
    7;-8250142364567 -50 116370536;-17166131079521 -51 116370535;11542825078661 -51 116370534;\
    3823754250685 -50 116370533;24738357160567 -51 116370531;-24757157333893 -51 116370448;-86\
    31903774101 -51 116370447;1373964786745 -47 116370445;-17275519177563 -51 116370444;806641\
    9053069 -50 116370443;5983257120717 -49 116370441;-1130832387737 -50 116370440;-4329500121\
    11 -50 116370439;-508261418161 -48 116370438;6286402387043 -51 116370437;-5110847159343 -4\
    8 116370435;-24017651640231 -51 116370433;-13122307926685 -51 116370432;91034959033979 -5\
    2 116368816;27183924803863 -50 116368784;207200625447599 -52 116368783;-212071156459 -48 1\
    16368685;14357037700973 -51 116368684;73258436516457 -52 116368681;14727793833625 -51 1163\
    68653;22449253701741 -50 116368652;28371647318699 -51 116368649;19207858454413 -50 1163686\
    48;1066457164015 -48 116368592;-14110356268381 -51 116368591;9685717988611 -51 116368585;6\
    730415517633 -51 116368584;34742203709767 -51 116368583;-1791693577323 -50 116368557;-1989\
    755876209 -51 116368556"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2496).take 361) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows).drop 448).take 361 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 448
    361 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4638).take 151) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows).drop 30).take 151 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 30 151 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "152740820898533126423566847646265805283849275584910146823687731745658\
    9195055500193886584011530302592575186957836483773350762500166813579418090633301812212308\
    9235779142827764965717523231105199571008393792602940639987516852134394314231089645998790\
    6024789")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2496).take 361)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4638).take 151) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-266925470573 -50 116368553;-11094018\
    83889 -50 116368552;546149619393 -48 116368550;45346275445837 -51 116368549;9049077647569 \
    -51 116368493;13435704982639 -51 116368492;-1260628773325 -47 116368489;-3728990284937 -5\
    0 116368488;-33442921400305 -51 116368486;3570512588993 -49 116368485;39397845049283 -51 1\
    16368483;15322922471253 -51 116368397;15305264758011 -51 116368396;-12734210996541 -50 116\
    368393;6952265846861 -51 116368392;-8603169198323 -50 116368390;12317464533103 -51 1163683\
    89;3291294921953 -50 116368387;92807068488495 -52 116368384;-6270057189029 -49 115342736;2\
    37726304095675 -52 115342733;6994039373287 -51 115342732;32787885234629 -51 115342508;1170\
    7985510775 -51 115342506;199993567811745 -52 115342501;9167727552785 -50 115342383;-268481\
    75286501 -51 115342380;-1742867048711 -51 115342378;-10339394798147 -50 115342376;11052309\
    567369 -50 115342375;-1372145305121 -47 115342374;-83702641565 -48 115342373;5519889438166\
    7 -51 115342371;90585022017767 -51 115342370;387460470389657 -52 115342369;23029198017317 \
    -51 115342348;-40108758007787 -51 115342341;76343708713863 -51 115342337;142932334517017 -\
    52 115342336;6957862632849 -51 115341712;57169727779219 -50 115341709;-5174948505155 -49 1\
    15341708;6901613811151 -51 115341484;14969561323439 -50 115341482;116350088288779 -51 1153\
    41477;-8413070222145 -48 115341359;-564065106795 -46 115341356;-6737372741075 -49 11534135\
    4;41189056201747 -50 115341352;-76096663357839 -51 115341351;-8662711161625 -50 115341350;\
    27245762247633 -51 115341349;10738819634999 -50 115341347;161266993759869 -52 115341346;10\
    3448354218629 -50 115341345;-1659724012391 -52 114818480;-467729141899 -47 114818477;-1687\
    3759784981 -50 114818448;18630609994223 -51 114818447;4777144305293 -51 114818445;51290331\
    88499 -51 114818444;114532722229 -50 114818381;13502539857855 -51 114818380;1247445990099\
    3 -50 114818378;-20895900195873 -51 114818317;-78721428039355 -51 114818316;-863751623277 \
    -50 114818314;4680354318017 -49 114818312;-31452976495673 -50 114818256;-35836331829015 -5\
    0 114818255;-21909758386261 -51 114818253;-2500479626415 -47 114818252;44064762741825 -51 \
    114818250;-2751291030937 -51 114818248;-2654485786413 -52 114818247;694719552567 -50 11481\
    8246;-8278544084265 -50 114818221;3664375314149 -51 114818220;-84546307359 -49 114818218;1\
    4958207954791 -50 114818216;43209070178005 -50 114818214;68743967661577 -52 114818213;9944\
    656121049 -51 114818189;-20405965036341 -51 114818188;490530064011 -48 114818186;-12011526\
    081701 -51 114818184;-33328157815291 -51 114818182;15518334655869 -50 114818181;2863676383\
    7645 -52 114818180;40363649626501 -50 114818157;59752642209 -48 114818156;-20435139279583 \
    -51 114818154;-35490898314235 -51 114818152;-20152453124189 -49 114818150;-35505514771299 \
    -51 114818149;-12206852543773 -51 114818148;139154215571673 -52 114818147;1916025228839 -5\
    1 114818096;15603306369111 -50 114818095;1274437597271 -47 114818093;-2704612694805 -48 11\
    4818092;-10203310939977 -51 114818090;845616645855 -50 114818088;32415596176437 -50 114818\
    087;63636502773071 -51 114818086;23218141138119 -51 114818085;22193541476383 -51 114818084\
    \x3b86814982568337 -51 114818083;-2573060044321 -50 114818082;-33412251558449 -51 11481808\
    1;39401960756353 -51 114818061;-13923347149831 -50 114818060;23820113486837 -51 114818058;\
    22792391564221 -51 114818056;21101474331135 -50 114818054;-16325384560083 -51 114818053;-2\
    9708767924143 -51 114818052;6640129546129 -48 114818051;-31824329667799 -51 114818049;5131\
    8956425757 -51 114818048;120160339362357 -52 114817456;19981492260929 -51 114817453;-31684\
    477808701 -51 114817424;41139606071813 -51 114817423;-91342910451723 -51 114817421;-205174\
    44816425 -50 114817420;-22713067813933 -49 114817357;-40989689997999 -51 114817356;1955412\
    91423201 -52 114817354;-42755221742685 -51 114817293;57546640240875 -51 114817292;-1319187\
    8933367 -50 114817290;112615558585917 -51 114817288;-9716784561919 -51 114817232;382033275\
    58317 -51 114817231;-56247343201209 -51 114817229;-25694433817901 -51 114817228;-747790288\
    5257 -50 114817226;-3558663932739 -49 114817224;-88702474544729 -52 114817223;103241524595\
    5 -49 114817222;-88638537731347 -50 114817197;-14998246538613 -50 114817196;3307289565541\
    5 -51 114817194;213718432123 -46 114817192;143944432367613 -51 114817190;5326521151597 -4\
    8 114817189;-15526174619495 -51 114817165;-52485543662181 -50 114817164;3950533592579 -47 \
    114817162;-27809465731835 -51 114817160;39225668693937 -51 114817158;-4134793783171 -51 11\
    4817157;5706575986733 -48 114817156;-22800818118797 -51 114817133;-7548504504453 -51 11481\
    7132;67662512598383 -51 114817130;-18013326703803 -51 114817128;-1538634407389 -51 1148171\
    26;-4280708539567 -49 114817125;1372791719813 -50 114817124;146903969601303 -52 114817123;\
    2229047328247 -48 114817072;-29432958360295 -51 114817071;-55357981534639 -51 114817069;-1\
    9130625214817 -51 114817068;-7769320425433 -51 114817066;19728721324251 -50 114817064;-124\
    41609670591 -51 114817063;35090935324873 -50 114817062;-93886281938975 -51 114817061;-7124\
    5693384699 -51 114817060;2350247322995 -50 114817059;-10460347588629 -51 114817058;5247624\
    517123 -50 114817057;46792103225755 -51 114814480;33820489685867 -50 114814384;-1004902987\
    1081 -51 114814383;2308518617219 -48 114814381;12340774133695 -50 114814352;-982910128373 \
    -47 114814349;-502912989143 -50 114814348;-82150621014223 -51 114814128;-55012670051447 -5\
    1 114814127;4169494104001 -51 114814125;-7008428928349 -51 114814124;-2117287828977 -51 11\
    4814122;-685804797997 -49 114814117;25438800227705 -50 114814096;943461881671 -49 11481409\
    5;14703300854013 -50 114814093;-12352193503051 -51 114814092;897124401623 -48 114814090;18\
    409224766287 -51 114814087;-26039559503253 -51 114814085;-16071124777733 -51 114814084;-11\
    53299931799 -48 114814064;-16944901991867 -50 114814063;-66851172202245 -51 114814061;-156\
    98001485465 -51 114814060;-4323546961515 -50 114814058;17340050193397 -50 114814055;-20077\
    243108829 -51 114814054;58571288125737 -51 114814053;44429258381213 -51 114814052;-1089742\
    6471011 -50 114814051;11591890327203 -50 114814000;-10846344618389 -49 114813999;495716830\
    96383 -51 114813997;-68865736821761 -51 114813996;1968325438727 -48 114813994;211695123266\
    5 -50 114813992;31138158231779 -51 114813991;52124473306025 -51 114813990;4053111964259 -4\
    9 114813989;5447182650981 -51 114813988;-37493858288063 -51 114813987;-2442127112171 -51 1\
    14813985;-20537494883015 -51 114813968;15959293018153 -51 114813965;3216905048857 -50 1148\
    13964;19974094727113 -50 114813957;1331211717419 -48 114813956;-9192249510921 -51 11481395\
    5;5484571180081 -50 114813953;4701192048171 -50 114813952;8512699289763 -49 114813456;5983\
    2419147457 -50 114813360;80546585439455 -51 114813359;30148346646981 -50 114813357;6750893\
    9828321 -50 114813328;-26178492162327 -51 114813325;-15906666517177 -51 114813324;-1922891\
    6091611 -51 114813104;75905481181735 -51 114813103;27070195922387 -50 114813101;2134880750\
    13239 -51 114813100;19096949915307 -50 114813098;84949608389227 -51 114813093;-17441864983\
    2787 -51 114813072;-38991913278523 -50 114813071;-11730028475549 -51 114813069;64817043009\
    289 -51 114813068;-201439015796243 -51 114813066;23680723075311 -51 114813063;-45116192832\
    229 -50 114813061;-6491530882511 -50 114813060;-109049854980707 -51 114813040;-30043904851\
    715 -51 114813039;298020750957 -46 114813037;169206258640863 -51 114813036;16092223892139\
    3 -51 114813034;-112912664433791 -51 114813031;-11910898452277 -50 114813030;-324712763967\
    1 -46 114813029;19533882583553 -49 114813028;27940990138049 -50 114813027;73253987203027 -\
    50 114812976;1612230739331 -47 114812975;31059912869795 -49 114812973;29827788022383 -50 1\
    14812972;-31938837693111 -50 114812970;9671597108329 -50 114812968;-125022212141653 -51 11\
    4812967;29721011962187 -49 114812966;13342790677729 -51 114812965;-9224085021639 -49 11481\
    2964;7880507816883 -48 114812963;113204115607663 -51 114812961;4512446943169 -49 114810256\
    \x3b19758135721819 -51 114810255;-2941553910743 -51 114810253;-4756350904777 -50 114810252\
    \x3b-69147538784173 -51 114810029;61236863335817 -51 114810028;8985941803241 -51 114810026\
    \x3b125843665981677 -52 114810021;-21401425089609 -51 114809997;-3792237380167 -51 1148099\
    96;-45575422076629 -50 114809994;-109968826277 -46 114809992;-1147663068663 -51 114809989;\
    13423472919589 -50 114809988;66808577330825 -51 114809904;-21906430167803 -51 114809903;54\
    256321322289 -50 114809901;-13556437209735 -50 114809900;12044636213373 -50 114809898;-233\
    83966601493 -51 114809896;28750622861745 -51 114809895;13779479426961 -51 114809894;151429\
    83016409 -49 114809893;-5907576234975 -51 114809892;8641890290923 -49 114809890;2230189823\
    3119 -50 114809889;17910088476063 -50 114809868;3642474224549 -49 114809861;-1286226871258\
    3 -51 114809860;2752343661625 -51 114809857;-1526607298691 -49 114809856;8638741104707 -5\
    0 114809232;36113982366981 -51 114809231;-5775266366757 -49 114809229;32198349897163 -51 1\
    14809228;15924680685733 -50 114809005;-53693817388809 -51 114809004;3408414844591 -51 1148\
    09002;-7514290832501 -51 114808997;5772043000187 -49 114808973;6043824903031 -48 114808972\
    \x3b63692584915997 -51 114808970;-2374289327179 -51 114808968;11065224814175 -50 114808965\
    \x3b-35376636202979 -51 114808964;121822593124573 -51 114808880;1530376049193 -51 11480887\
    9;-30911004558033 -51 114808877;46495131060071 -51 114808876;179480925207323 -51 114808874\
    \x3b20109413167647 -50 114808872;-3965925624705 -51 114808871;11956263955805 -48 114808870\
    \x3b-43996615013609 -50 114808869;-3626237365033 -49 114808868;-75041159370889 -51 1148088\
    66;107654934648527 -51 114808865;815703216035 -51 114802096;5911361707157 -49 114802093;60\
    22600620819 -50 114802064;-8765275892847 -51 114802063;-20547534034567 -50 114802061;38607\
    91400915 -49 114802060;-55869551095757 -51 114801837;4676619890183 -50 114801836;101989869\
    4881 -49 114801834;32769300227261 -51 114801829;-2233918961175 -46 114801773;-683597847956\
    23 -51 114801772;-29416391173613 -51 114801770;-1522755764579 -49 114801768;4151103106785\
    5 -51 114801765;-11566281011625 -50 114801763;-96400805494591 -51 114801712;1505873829023\
    9 -50 114801711;-13524291724661 -50 114801709;-10714478235449 -49 114801708;1442382046981 \
    -49 114801706;-8827771739221 -50 114801704;31374081713637 -51 114801703;53444210694309 -5\
    1 114801702;59721471120927 -50 114801701;2739443192611 -50 114801699;-3153758970457 -50 11\
    4801698;-3307427558707 -50 114801697;4694572970259 -50 114801677;-4913647424949 -49 114801\
    676;11414953504425 -50 114801669;-7822244876555 -50 114801667;14079824226723 -50 114801665\
    \x3b-6282677871251 -50 114801664;-21513954969051407849201 -77 114800813;-21046311629232693\
    49507 -76 114800810;3159667441887905885431 -76 114800805;5354567251052102135379 -76 114800\
    749;16123080891733 -50 114800748;-2271894013771268225863 -77 114800746;-9632337026263 -50 \
    114800744;-4033433107549488922101 -77 114800741;-3882137119337 -49 114800739;1350064924934\
    3598709775 -77 114800682;2504921898278387056849 -77 114800680;8348798352937166086187 -77 1\
    14800679;-6975503710012717142735 -77 114800677;381380008899647464773 -73 114800675;-626630\
    819575176001859 -77 114800674;-2356048756656768538667 -76 114800673;-5146790016531 -51 114\
    687504;18167965248737 -51 114687408;940440828285 -51 114687407;-27007857559857 -51 1146874\
    05;26686087709935 -51 114687376;23762603360043 -51 114687373;-27175111205679 -51 114687372\
    \x3b-27656784531825 -51 114687312;218987990417 -50 114687309;-1390692187159 -47 114687308;\
    525108829249 -50 114687306;-4094883048417 -51 114687184;852410435007 -46 114687183;-129881\
    2450855 -46 114687181;-14463787941215 -51 114687180;30246376201047 -51 114687178;-24236881\
    35555 -50 114687176;-21737076489765 -51 114687174;-39322786858919 -51 114687152;2001110775\
    3469 -50 114687149;-1041052864871 -50 114687148;13740854056357 -51 114687146;8974144098149\
    9 -51 114687142;-17989778002827 -50 114687141;28382236634597 -51 114687056;26000331651985 \
    -50 114687055;2761347263071 -50 114687053;43655038841115 -51 114687052;358335153165 -45 11\
    4687050;-4416087670551 -48 114687048;18698489324591 -51 114687046;20645607902299 -49 11468\
    7045;-24229338884541 -51 114687044;-7354127556817 -51 114687042;56148527977 -42 114687024;\
    4842055595723 -49 114687023;16182650365965 -51 114687021;-10205962564177 -51 114687020;-38\
    31262753285 -50 114687018;5544946269317 -50 114687016;-15679292960273 -51 114687014;140682\
    47629359 -50 114687013;35148826713109 -51 114687012;-3654882416833 -50 114687011;163010742\
    0233 -49 114687010;9132968238193 -49 114687009;-40196534979787 -51 114686992;-124482370199\
    49 -50 114686989;-4157079915667 -51 114686988;4970023262159 -48 114686986;-34206670168505 \
    -51 114686982;8224404124967 -50 114686981;-32657579191515 -50 114686978;16277465524237 -5\
    0 114686977;-6389005129821 -50 114686976;1223842256793 -48 114686480;5644188597777 -51 114\
    686384;15417351290459 -49 114686383;18397872112125 -51 114686381;337443671889 -44 11468635\
    2;-17602396292891 -51 114686349;16722661592813 -50 114686348;-24361554769345 -51 114686288\
    \x3b27935416037657 -51 114686285;-22233208053165 -51 114686284;60641685497235 -51 11468628\
    2;62271246390059 -51 114686160;-26927086274073 -50 114686159;30309933070035 -50 114686157;\
    25603862682313 -51 114686156;134423839083035 -51 114686154;24800367123111 -51 114686152;58\
    392754916593 -51 114686150;-4022034048643 -49 114686128;7818874792837 -51 114686125;815115\
    2870701 -51 114686124;15536623820605 -50 114686122;-3014086520281 -51 114686118;-204564194\
    62269 -51 114686117;-12084061277367 -50 114686032;15504906374297 -50 114686031;41019778917\
    421 -51 114686029;33472927018807 -51 114686028;40943815682057 -51 114686026;4263344377244\
    5 -51 114686024;7262393666457 -51 114686022;11722573738047 -49 114686021;-4154738409469 -4\
    8 114686020;-4299148827011 -51 114686018;-601530894065 -50 114686000;-36576084405975 -51 1\
    14685999;-650329344985 -51 114685997;-634733047081 -48 114685996;2820106007031 -49 1146859\
    94;9317891713573 -48 114685992;-58779470240575 -51 114685990;9554530520125 -51 114685989;-\
    55769965836897 -51 114685988;4105840392299 -51 114685987;-182303445407 -49 114685986;30116\
    356904449 -51 114685985;-9484769445545 -49 114679312;-25329083856011 -51 114679280;3120947\
    9647541 -50 114679279;24739088781753 -51 114679216;-927506959741 -50 114679215;11524687562\
    199 -51 114679213;135734657757 -42 114679184;19030907735945 -49 114679183;2205701362551 -4\
    8 114679181;11056360941457 -50 114679180;-5756153634323 -50 114679120;76208147809123 -51 1\
    14679119;-24608932740325 -50 114679117;4581479153179 -49 114679116;-10407928170811 -51 114\
    679114;5110227066519 -49 114679056;17675434084499 -51 114679055;-642666035993 -48 11467905\
    3;32703191638237 -51 114679052;-5929913245173 -50 114679050;5593263472803 -50 114679048;57\
    452066721679 -51 114678992;1431352347945 -48 114678991;5620069578897 -51 114678989;5696056\
    9969865 -51 114678988;-8769651082607 -49 114678986;-72094087335873 -51 114678984;-46792131\
    66519 -48 114678982;2110600030625 -50 114678960;-30175056949579 -51 114678959;891298501276\
    9 -49 114678957;34754574926837 -50 114678956;24700703538853 -51 114678954;-205407300103 -5\
    1 114678952;-10496330948783 -50 114678950"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2857).take 423) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows).drop 297).take 423 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 297 423
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4789).take 492) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows).drop 181).take 492 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 181 492 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 915
    (certificateNumeral% "119846208655974620769527767643328320526223540869175250135023992903322\
    9141827472092604635314662497502628394659498750065973818404344996264992570882919837072295\
    9428561083270512480058879140220117736401106174909689585884457063678045164245089623740954\
    1925537816746419396683885593924908142225070101047501229735804928")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 2857).take 423)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 4789).take 492) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "30409821659211 -50 114678949;-1659384\
    1295921 -50 114678928;2739081572629 -48 114678927;13970720231207 -50 114678925;-3922612873\
    69 -47 114678924;-6295514642869 -50 114678922;-4375521688991 -49 114678920;-512936135507 -\
    47 114678918;-2777223101721 -48 114678917;19217158969923 -51 114678916;-10536244613995 -5\
    1 114678864;42359519724561 -50 114678863;-57398208831931 -51 114678861;-40013235350757 -5\
    1 114678860;11343922059733 -51 114678858;6150539550771 -49 114678856;-35604044348175 -51 1\
    14678854;-4304408131843 -51 114678853;2683405153149 -48 114678852;5548662407443 -50 114678\
    850;-27606465500171 -51 114678832;-5001451609645 -49 114678831;39626085499777 -51 11467882\
    9;-29925045492869 -51 114678828;4628297787017 -51 114678826;33105219743397 -51 114678824;-\
    62512951685759 -51 114678822;-69451994077765 -51 114678821;-13376595602279 -50 114678820;-\
    4265393095673 -49 114678818;-22115327829097 -51 114678817;28556973455971 -50 114678800;636\
    20040206309 -51 114678799;40634448311199 -51 114678797;-7947146614053 -50 114678796;106146\
    9274301 -49 114678794;24218753834595 -51 114678792;-8488409217551 -50 114678790;1087952937\
    1055 -49 114678789;-32417643265301 -51 114678788;2095513243557 -49 114678786;6200231902520\
    3 -51 114678785;-4286327823485 -51 114678784;8609856209777 -49 114678288;9909398932883 -4\
    8 114678256;-11137694080129 -51 114678255;12975557541357 -51 114678192;47717479003841 -51 \
    114678191;26208574049533 -51 114678189;55661147211685 -50 114678160;63824977900659 -50 114\
    678159;13696641105973 -49 114678157;52974611083375 -51 114678156;30557935739935 -49 114678\
    096;-7093417161033 -51 114678095;61074878306547 -51 114678093;39275083605439 -51 114678092\
    \x3b11319689004055 -49 114678090;53345288745595 -51 114678032;-85286128620369 -51 11467803\
    1;-11228218701713 -50 114678029;9323798754217 -51 114678028;-73791186215063 -51 114678026;\
    10645596438447 -51 114678024;-2187636651071 -49 114677968;47973526277759 -50 114677967;846\
    81578394865 -51 114677965;21638191006371 -49 114677964;84123850574771 -51 114677962;970829\
    935861 -51 114677960;56553356753103 -51 114677958;43037091802243 -51 114677936;-2468002199\
    5711 -51 114677935;14569887521513 -49 114677933;-8399211825761 -48 114677932;695924161456\
    7 -50 114677930;-48091214471467 -51 114677928;-5732098949267 -49 114677926;29987984892819 \
    -51 114677925;-3146645795653 -50 114677904;33591140981901 -50 114677903;-26302222304909 -5\
    1 114677901;20559894232677 -49 114677900;-2652040592147 -51 114677898;14106438674635 -48 1\
    14677896;27820440425429 -51 114677894;2677018051179 -47 114677893;-5438091371741 -49 11467\
    7892;36279682899757 -51 114677840;61316652872929 -50 114677839;19220894242381 -50 11467783\
    7;24321251620297 -51 114677836;-26595001992363 -51 114677834;-127594823491 -48 114677832;-\
    37776882004169 -50 114677830;95909836386237 -51 114677829;-19281934991137 -50 114677828;30\
    010210264415 -50 114677826;-19640009975077 -50 114677808;-156177070346145 -51 114677807;57\
    106709007339 -51 114677805;-5583158234965 -49 114677804;-23359842159297 -50 114677802;-954\
    46487748689 -51 114677800;-15387087528021 -51 114677798;10945615160417 -50 114677797;11222\
    259598503 -48 114677796;-9921977424681 -50 114677794;23673210325051 -51 114677793;29619030\
    930965 -51 114677167;1508391858897 -51 114677165;-2448931014777 -51 114677136;445198909842\
    55 -51 114677133;-9271121377971 -51 114677132;32454476869647 -51 114676912;43386815488629 \
    -51 114676909;456992445519 -51 114676908;-9002519234749 -51 114676906;9537777175747 -51 11\
    4676901;49705936313785 -50 114676816;3210457609815 -49 114676815;945488695477 -47 11467681\
    3;-7781084017709 -51 114676812;10891300387993 -50 114676810;-3139772276643 -51 114676808;-\
    2395181355745 -50 114676806;17741979185191 -50 114676805;12549983972537 -50 114676804;4210\
    4185220755 -51 114676802;8902063989085 -49 114676749;33305107720653 -51 114676748;23395656\
    964109 -51 114676741;46611246385085 -51 114676738;-1688361624197 -48 114676736;-4856882699\
    6401 -50 114676143;-1187593804897 -47 114676141;-13900778327741 -51 114676112;-57132585123\
    899 -51 114676109;-4219981689443 -50 114676108;303342223501 -44 114675888;-52997172658713 \
    -51 114675885;1994656714285 -49 114675884;-114498323637493 -51 114675882;-26290786439551 -\
    51 114675877;23873666588511 -51 114675792;-1875285822685 -50 114675791;-31149519132795 -4\
    9 114675789;-6813832718255 -50 114675788;-77530044970945 -51 114675786;28041905695265 -51 \
    114675784;-23986904133317 -51 114675782;-97880850798269 -51 114675781;18204415582151 -51 1\
    14675780;-50710759755613 -51 114675778;23338218531211 -51 114671120;-31894199697261 -51 11\
    4671088;-1296174402607 -50 114671087;16906409622841 -51 114671024;1562272933897 -50 114671\
    023;26729561561269 -51 114671021;47029179232375 -51 114670992;16362942367607 -51 114670991\
    \x3b-65056242301019 -51 114670989;-17638330180601 -51 114670988;9153697547587 -51 11467092\
    8;72596722449891 -51 114670927;40598287772765 -50 114670925;-2237336901813 -49 114670924;-\
    1526012292549 -47 114670922;-92966271915873 -51 114670864;-53016184338157 -51 114670863;-1\
    5849986835585 -50 114670861;-8032922610475 -49 114670860;9683232436241 -50 114670858;-2070\
    2489431439 -51 114670856;-2445507833239 -51 114670800;-11465937218007 -50 114670799;333811\
    42969165 -51 114670797;-7832097479793 -50 114670796;22699522110109 -50 114670794;349629327\
    611 -50 114670792;-2957259230569 -48 114670790;-107418832709845 -51 114670768;207671681919\
    51 -50 114670767;191717869215 -48 114670765;-7448289265837 -48 114670764;5163072950155 -4\
    9 114670762;-69842966492345 -51 114670760;9429793896185 -50 114670758;21730026810949 -51 1\
    14670757;-8844105699029 -50 114670704;388421223759 -47 114670703;-14434867624841 -51 11467\
    0701;-42884657940775 -51 114670700;-2540489700619 -50 114670698;28426326020447 -51 1146706\
    96;1925197262003 -48 114670694;15276089401083 -51 114670693;12623443889387 -51 114670691;1\
    049332989979 -51 114670672;-29828472277149 -51 114670671;-1218700081015 -48 114670669;6458\
    38057529 -47 114670668;33529934617257 -51 114670666;-10888715817007 -50 114670664;57963566\
    49177 -49 114670662;7761539840029 -48 114670661;-718017257833 -47 114670659;1441859889253 \
    -50 114670658;4584519186419 -51 114670640;-26958474644705 -51 114670639;8949714870561 -50 \
    114670637;-36314150195945 -51 114670636;25776775162151 -51 114670634;-26351327495083 -50 1\
    14670632;35862184002919 -51 114670630;2590946674489 -49 114670629;-38995313837435 -51 1146\
    70627;-29932027615 -48 114670626;-8026357251039 -51 114670625;-23156633822685 -50 11467060\
    8;32695348972267 -51 114670607;-49976323172141 -51 114670605;13191165757207 -50 114670604;\
    23177941564161 -51 114670602;-3985183252879 -49 114670600;-13085847582751 -50 114670598;24\
    518456084311 -51 114670597;27474718185947 -51 114670595;-7359360526689 -49 114670594;43074\
    429162567 -51 114670593;1568897545003 -50 114670592;181479003755169 -51 114669904;16560330\
    395703 -49 114669898;160650239295019 -51 114669840;-4555119145153 -50 114669839;1939482305\
    61171 -51 114669834;-6891074920327 -49 114669832;8169300224787 -47 114669744;-109894592933\
    583 -51 114669743;42537410641353 -51 114669741;2968055021223 -47 114669738;52755777661389 \
    -50 114669736;11714735336721 -49 114669733;28668280913057 -50 114669680;20168887980943 -5\
    0 114669679;21720290964743 -49 114669677;28760685515519 -51 114669676;49872967437911 -50 1\
    14669674;-38168158570733 -51 114669672;39233246587641 -50 114669669;2966808999649 -47 1146\
    69667;-58658415858127 -49 114669648;116884470421421 -51 114669647;-28180608291713 -49 1146\
    69645;-6070242650477 -47 114669644;238844356741031 -50 114669642;-85452533730405 -51 11466\
    9640;-13296415357397 -51 114669638;270293978027621 -51 114669637;10047696919741 -48 114669\
    635;2154861447731 -49 114669634;-13357717629899 -51 114669610;-15401669073925 -48 11466960\
    8;27114977103881 -49 114669605;90042656909493 -51 114669603;-1543037742167 -47 114669602;6\
    6332338459725 -51 114669601;43831271568603 -51 114668976;-1934416596589 -51 114668973;2092\
    6307444435 -50 114668944;18951382422599 -51 114668943;2354043209567 -51 114668941;72798031\
    69963 -50 114668940;5657434266621 -49 114668720;-116536723831655 -51 114668719;-2540542152\
    8843 -50 114668717;-1711337092195 -47 114668716;3364711384319 -51 114668714;-137943868859 \
    -45 114668709;-60685122612237 -51 114668656;-96338556454029 -51 114668655;-60254564694967 \
    -51 114668653;-23460309631879 -51 114668652;-3054676869605 -49 114668650;-40258835262583 -\
    51 114668648;-21201745721821 -49 114668645;-10317008929595 -50 114668643;1109735973833 -4\
    8 114668624;-9759898184501 -49 114668623;26177115836153 -50 114668621;-41672337329041 -51 \
    114668620;19397758182571 -50 114668618;-8219066539945 -51 114668616;2110833350545 -51 1146\
    68614;1319499798817 -49 114668613;-18936415737971 -50 114668611;19242219104281 -51 1146686\
    10;58761625540187 -51 114668557;7582043266581 -51 114668556;50826774965481 -50 114668549;-\
    686116807703 -49 114668547;40972776253235 -50 114668546;4597727391741 -50 114668544;-20820\
    49217573 -51 114667696;-17017291984539 -51 114667693;13123691376247 -49 114667690;27131113\
    042979 -51 114667685;3005649623419 -50 114667632;-53407156359911 -51 114667631;-1488155282\
    481 -48 114667629;50533963676245 -51 114667628;1531187995813 -50 114667626;24732258512989 \
    -51 114667624;-529330879089 -48 114667621;-7380740451677 -51 114667619;682610063885 -45 11\
    4667594;-14725803263911 -50 114667592;6095017187209 -49 114667590;-21963197690415 -51 1146\
    67589;5701819278285 -50 114667587;6798431755015 -50 114667586;-50167767203 -49 114666928;2\
    991415752049 -51 114666927;-8562393538421 -50 114666925;138927824971 -45 114666896;-245705\
    40064837 -50 114666893;-1691391196271 -49 114666892;1635608035619 -50 114666672;9300062839\
    3409 -51 114666669;6943276235217 -49 114666668;-20869245059591 -51 114666666;-209636819655\
    05 -51 114666661;-4777654211427 -48 114666544;7241000486795 -50 114666543;-27896745340067 \
    -51 114666541;2928701474193 -49 114666540;23641752021023 -50 114666538;36614572673429 -51 \
    114666536;5218868045553 -49 114666534;6164644009469 -50 114666533;9099756570393 -50 114666\
    531;-24366122258769 -51 114666529;-1533228007211 -51 114666512;524962370791 -49 114666509;\
    -500085913177 -49 114666508;-2905537513575 -50 114666501;1388648543789 -51 114666497;22349\
    91284907 -49 114294160;102316569537079 -52 114294157;-6859232650843 -51 114294156;99971359\
    73721 -50 114293967;37531478581863 -51 114293964;-18119813960545 -51 114293960;11699854063\
    199 -52 114293959;29024205331489 -51 114293958;-6603870839097 -50 114293932;4622093053271 \
    -50 114293926;3669641002207 -51 114293925;46491406637861 -51 114293807;-3955955826237 -50 \
    114293804;-35686541088545 -51 114293800;14845397338959 -50 114293799;559604828583 -50 1142\
    93798;34899979713159 -51 114293797;-22864225811471 -51 114293795;58058827174351 -52 114293\
    794;22278132398983 -51 114293793;-1496028508555 -51 114293772;2910573960991 -50 114293766;\
    6031765064391 -51 114293765;1268546108307 -49 114293761;927663836263 -46 114293760;1340071\
    0176045 -51 114293136;51475209226055 -52 114293133;-12236637220279 -51 114293132;644263202\
    7001 -49 114292943;18990119628015 -50 114292940;7641011453473 -50 114292936;4327444821065\
    7 -50 114292935;87394974857463 -51 114292934;-6019463716849 -50 114292908;-6265713008395 -\
    48 114292902;64383629048401 -52 114292901;16522657464891 -50 114292783;20060730719957 -51 \
    114292780;50616515087821 -51 114292776;2003130622229 -50 114292775;12762987190797 -50 1142\
    92774;-29711581115519 -51 114292773;-15424055667229 -51 114292771;21049570097935 -51 11429\
    2770;80011014739921 -52 114292769;79667740914811 -52 114277808;40626261502805 -51 11427780\
    5;3764356546199 -48 114277776;81314359277565 -52 114277775;21842073146511 -50 114277773;14\
    231259133757 -51 114277772;-2250344279735 -49 114277677;2194086054477 -47 114277676;491283\
    07329101 -51 114277673;4062661651507 -51 114277645;19386098029893 -51 114277644;3340547494\
    461 -51 114277641;4196266340973 -48 114277640;-1201596935969 -48 114277584;645539054281 -4\
    8 114277583;-32285139675479 -50 114277581;8711770097831 -48 114277580;6503638986249 -49 11\
    4277577;-1618892692107 -48 114277576;1652880348307 -48 114277575;5809897320833 -49 1142775\
    74;-80417510645981 -50 114277549;-26497461658661 -51 114277548;401124351341 -45 114277545;\
    -1821570073727 -49 114277544;-35814632684849 -51 114277542;52289307719335 -52 114277541;-5\
    0512511457033 -51 114277485;-6524937052561 -49 114277484;-13807865812671 -51 114277481;119\
    4613359839 -49 114277480;7538953480579 -50 114277478;240434242671 -51 114277477;2290829478\
    5433 -50 114277475;-24025381770523 -50 114277424;-1853119852169 -51 114277423;-14077877726\
    237 -51 114277421;21196807866399 -51 114277420;-866320512167 -48 114277417;-3908990631895\
    5 -51 114277416;34037689457037 -51 114277415;-2850363976675 -51 114277414;4806415853187 -4\
    9 114277413;896799643913 -47 114277411;95062465697499 -52 114277410;-13868124387155 -51 11\
    4277409;-1273205066007 -50 114277389;31026161023113 -51 114277388;172590369737 -51 1142773\
    85;-634677230685 -50 114277384;11153640160211 -50 114277382;-49399335802983 -51 114277381;\
    -7382555160091 -51 114277379;-41803413169111 -51 114277377;13977746022195 -52 114277376;-2\
    830878000049 -51 114276784;1621925162257 -47 114276781;5088053327621 -49 114276752;9527672\
    365311 -51 114276751;22370739456805 -50 114276749;7866344316547 -51 114276748;351574149192\
    67 -51 114276653;9394622474399 -49 114276652;19141186026363 -50 114276621;43676843566693 -\
    51 114276620;193245830129 -50 114276617;9569072609611 -49 114276560;-1500686599593 -49 114\
    276559;30479703083143 -49 114276557;-17747525149893 -51 114276556;6486536157831 -50 114276\
    553;-58869021341211 -51 114276552;71127429127541 -51 114276551;94412473011477 -51 11427655\
    0;-2110608169439 -46 114276525;-43982294316631 -50 114276524;15213554641245 -51 114276521;\
    -15984009272745 -49 114276520;45753500170559 -51 114276518;-76929210631187 -51 114276517;-\
    261725470911 -46 114276461;-4207870343737 -48 114276460;19368606454491 -51 114276457;-1699\
    2752722023 -50 114276456;-50163557457757 -51 114276454;3707815438057 -50 114276453;-956415\
    4891483 -50 114276451;56271774030317 -51 114276400;70494433010427 -51 114276399;1382869813\
    6873 -51 114276397;9175538976011 -49 114276396;37978179204309 -51 114276393;8843409617747\
    3 -51 114276392;38331114838767 -50 114276391;43141707703109 -50 114276390;-73678600549261 \
    -51 114276389;4314260349793 -47 114276387;58671085749803 -51 114276386;26999337270489 -51 \
    114276385;-13532331647953 -51 114273712;-39438189155473 -51 114273711;30981756579301 -51 1\
    14273709;8229900803739 -51 114273680;17050908740047 -50 114273677;-6535747075687 -50 11427\
    3676;-8323147917975 -49 114273520;3025281720607 -50 114273519;-28690002663601 -51 11427351\
    7;2473308974037 -48 114273516;3190726898169 -50 114273513;-11224942644747 -51 114273511;56\
    67220623805 -49 114273488;40651559880855 -51 114273487;28188861931993 -50 114273485;530673\
    457617 -46 114273484;770742642589 -50 114273481;-3457063479839 -51 114273480;179280385175\
    1 -49 114273479;12984335109845 -50 114273478"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 3280).take 460) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows).drop 208).take 460 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 208 460 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 5281).take 363) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows).drop 161).take 363 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 161 363 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 823
    (certificateNumeral% "108999492104722783096958399780815687799631197918092887796717475594094\
    1432239676116080589085341864529764276683746481871841953457119887886181631068406111558567\
    7428567238455590531771363923543526290538497612196929063366889576805160956807640232306196\
    9532787705177051754828128373237618945509969978108586")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 3280).take 460)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 5281).take 363) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "18860054918609 -51 114273456;43447442\
    909149 -51 114273453;18345628657765 -51 114273452;-7013119679595 -49 114273447;-1593225568\
    6589 -51 114273446;4323465849927 -51 114273445;-2204620891099 -48 114273328;-314467411037\
    9 -51 114273327;22777339698597 -50 114273325;-3572467067621 -48 114273324;-2656334376307 -\
    50 114273321;-25051734356273 -51 114273320;5080980125075 -49 114273319;970708067543 -49 11\
    4273318;91168574396517 -51 114273317;-15958793046647 -51 114273315;9400268140279 -50 11427\
    3313;-1696686069077 -50 114273296;620138606199 -50 114273293;-16143180751387 -51 114273292\
    \x3b11533564229323 -50 114273287;-3163878060381 -50 114273286;1814554027929 -49 114273285;\
    -23852528951081 -50 114273281;-13122307926685 -51 114273280;181002677003 -48 114272688;143\
    1210348617 -51 114272687;-5747912869753 -51 114272685;16679072613439 -51 114272656;4258580\
    7480037 -51 114272653;469161722393 -47 114272652;1092804716953 -48 114272496;941764155553\
    3 -50 114272495;25960047928681 -50 114272493;1423828354343 -49 114272492;29740259666031 -5\
    1 114272464;4610538325613 -51 114272463;132759404550595 -51 114272461;-8266401352349 -51 1\
    14272460;-7578143909025 -51 114272432;-3012465727191 -51 114272429;-1465929680503 -48 1142\
    72428;1429356732661 -50 114272423;-2010172749217 -48 114272422;9667395077529 -51 114272421\
    \x3b6684990872395 -51 114272304;24192800415707 -51 114272303;2281839747531 -48 114272301;1\
    4382732387645 -50 114272300;5062791181217 -50 114272297;-7241145860663 -50 114272296;17863\
    600765021 -51 114272295;-7949904481969 -50 114272294;6660685592067 -50 114272293;-15765706\
    33471 -49 114272291;15496551359825 -50 114272289;37271788982117 -51 67107983;-135754089026\
    1 -50 67107978;1129022199255 -49 67107977;-73621840994015 -51 67107973;-2699069462303 -49 \
    67107972;1916439939535 -51 67107919;-14246774185053 -50 67107913;15323076861015 -50 671079\
    12;-4910320749665 -51 67107911;30027471678631 -51 67107908;19202777855033 -51 67107907;-59\
    862627424405 -51 67107906;-12142651830193 -51 67107855;15314750859055 -51 67107853;-232474\
    51179593 -51 67107851;-6990764223003 -51 67107844;-12548494815847 -51 67107842;-2306575456\
    889 -48 67107841;-5825282249351 -50 67107840;-3504350316263 -49 67042607;-40890789439697 -\
    51 67042606;-33410702306297 -51 67042605;-13382149477399 -50 67042602;6849560236321 -49 67\
    042601;-8755927078487 -50 67042543;-41587100119331 -50 67042541;-36289269903595 -50 670425\
    40;-16972104727373 -50 67042539;52585497770175 -51 67042537;-14158284220001 -50 67042536;-\
    72899053369911 -51 67042535;6273118719043 -51 67042447;5241035230509 -48 67042442;36444419\
    394981 -51 67042441;17901535947951 -51 67042439;31870008551109 -51 67042437;8851601971797 \
    -51 67042436;-6605046555569 -50 67042383;-99689467851345 -51 67042377;965750356125 -51 670\
    42376;-21508923933209 -51 67042375;45927534369013 -51 67042372;-43083870467557 -51 6704237\
    1;-1800262996089 -51 67042370;32280325387751 -51 67042319;-19355413549801 -51 67042317;546\
    4881895887 -49 67042315;63701979750467 -51 67042313;11110766619589 -50 67042311;-426070179\
    92929 -51 67042308;15038449677623 -51 67042306;567122964121 -49 67042305;-1038955610607 -4\
    9 67042304;-24057961810253 -49 67040687;-28400730300035 -51 67040686;-45621476513049 -51 6\
    7040685;2423261996019 -49 67040623;-95073823229533 -51 67040621;-4648559464421 -48 6704062\
    0;1830518237165 -50 67040619;-3690638943645 -47 67040399;87297865427029 -51 67040398;-1721\
    00417627839 -51 67040397;-20970362046123 -50 67040395;2078467954501 -48 67040394;-22200703\
    615013 -50 67040393;4471501890237 -49 67040389;18857666655525 -51 67040388;-723624063451 -\
    50 67040335;-22444459597343 -51 67040333;-1087912452947 -45 67040332;40201590675949 -51 67\
    040331;-404570745863 -48 67040329;45019168488771 -51 67040328;22737812802469 -51 67040327;\
    92666730665445 -51 67040324;34925757931845 -51 67040323;2663563747171 -50 67040322;-107964\
    72468559 -51 67040271;20484550867523 -50 67040269;888753353899 -49 67040267;-6345698721381\
    9 -51 67040260;21187276802471 -51 67040258;587143827085 -48 67040256;6711238219109 -50 670\
    39727;126726652604553676155 -75 67039375;-2561774297944173143326625967 -99 67039370;263644\
    978985094931738041185 -93 67039369;-193995973733372963652240929 -99 67039365;3781885714079\
    274094317223017 -96 67039364;178383576177119562121 -74 67039311;20146625860225397114627687\
    709 -99 67039305;-2406156545990553762993523881 -96 67039304;-101301710966542624213 -73 670\
    39303;-3707745072352774911745767733 -98 67039300;-18279037695251163795818874913 -100 67039\
    299;1247867748446058505799 -75 67039298;17723831731095 -51 62913967;-623444079897 -49 6291\
    3966;-5967796687003 -50 62913965;-12737499137257 -51 62913903;-37741502173785 -50 62913901\
    \x3b-36687260139635 -51 62913899;-6680412117361 -51 62913679;-2309294626047 -50 62913678;-\
    37851473547877 -50 62913677;-20371165108903 -51 62913675;-6642519545061 -51 62913674;-1344\
    7481457535 -50 62913673;-73422833207699 -51 62913669;-8333956107633 -51 62913668;-61167415\
    646611 -51 62913647;68016627572155 -51 62913645;-306783771657 -51 62913643;-1746381350704\
    1 -49 62913641;-7361492551827 -51 62913640;-30721506477653 -51 62913636;-6180451203203 -5\
    0 62913635;-2560484704045 -47 62913615;44607485541767 -51 62913613;3433417661449 -50 62913\
    611;-2092817850247 -47 62913609;-5118898745367 -50 62913608;6076916700163 -51 62913607;-22\
    480595387259 -51 62913604;39582468818663 -50 62913603;-33506150090237 -50 62913602;1867233\
    3525939 -51 62913583;93238123098237 -51 62913581;7033560436285 -50 62913579;-2268203944784\
    7 -51 62913577;-10633272564383 -50 62913576;49540393154975 -51 62913575;-3022757441651 -5\
    1 62913574;12170993352693 -48 62913572;-70512112267157 -51 62913571;61914113377023 -51 629\
    13570;-12782540731509 -50 62913569;60533495816863 -51 62913551;15418756613371 -50 62913549\
    \x3b-35366372430933 -51 62913547;-35810268791995 -50 62913540;82571644061 -51 62913539;-27\
    562269372143 -50 62913538;-607217404591 -46 62913537;-31678032103729 -51 62913536;-2081649\
    3239775 -51 62912943;-8759091013047 -50 62912942;7391601239909 -50 62912941;231113784705 -\
    49 62912879;28344374185661 -51 62912877;-10136978063761 -51 62912875;-86418896167191 -51 6\
    2912655;45077436003461 -49 62912654;-11206418630745 -50 62912653;-9460275018567 -50 629126\
    51;-63003224403595 -51 62912650;-75730579984315 -51 62912649;51878949510071 -51 62912645;6\
    5946373003071 -51 62912644;51675606942135 -51 62912623;2933226795885 -51 62912621;-3730726\
    242793 -51 62912619;107206466391 -48 62912617;45092551504149 -51 62912616;9813478353807 -4\
    8 62912612;-6102153439075 -49 62912611;-91191703910653 -51 62912591;97377757461557 -51 629\
    12589;1824750540619 -46 62912587;-150690389252441 -51 62912585;-5970444225809 -48 62912584\
    \x3b-42070508779719 -51 62912583;83787287609323 -51 62912580;-7361125155411 -51 62912579;-\
    25863880884461 -51 62912578;28705324474037 -50 62912559;261562705425 -49 62912557;-4224452\
    5400681 -51 62912555;55068604393087 -51 62912553;-22922401230773 -51 62912552;323901289212\
    15 -51 62912551;678536902423 -50 62912550;52010576943965 -51 62912548;13418014616681 -50 6\
    2912547;3858337498171 -51 62912546;13583895802617 -51 62912545;-51207405338359 -51 6284843\
    1;16510828207905 -48 62848430;79878882217109 -51 62848429;3850874884895 -50 62848367;-7207\
    365108615 -48 62848365;-3266818108267 -49 62848363;2542769584209 -51 62848303;-42111850515\
    573 -49 62848302;-14369818748433 -51 62848301;14083917690039 -51 62848299;-20967964422143 \
    -51 62848298;16312083456177 -50 62848297;-608761024231 -51 62848271;-7085432362751 -50 628\
    48269;-114923198104397 -51 62848267;11476553130937 -50 62848265;39644434557487 -51 6284826\
    4;-15472009185573 -50 62848239;1226362159687 -49 62848237;22181343313453 -51 62848235;7873\
    0571587461 -51 62848233;5040803563923 -49 62848232;-41359145869345 -51 62848231;-401263893\
    11543 -51 62848143;-252009328329 -48 62848142;95176752659409 -51 62848141;-64289122044745 \
    -51 62848139;-21979510701473 -49 62848138;-4358843180205 -47 62848137;3357860533051 -48 62\
    848136;16601314048467 -51 62848135;-24565629090479 -50 62848133;18770878351029 -51 6284813\
    2;-12876618656809 -51 62848111;-28868090481535 -51 62848109;-24311532315997 -51 62848107;-\
    63044975770715 -50 62848105;-15388549441843 -50 62848104;3231363700275 -50 62848103;-13109\
    549593239 -51 62848100;-7972596825475 -51 62848099;-13095094768303 -51 62848079;2064319339\
    747 -50 62848077;25214072987261 -51 62848075;-897465804011 -49 62848073;-11062264406785 -5\
    1 62848072;34174939030749 -51 62848071;5882797713199 -51 62848068;-29796514621821 -51 6284\
    8067;27502590356401 -51 62848066;-21239829228109 -51 62848047;-86147638940493 -51 62848045\
    \x3b3404744474415 -49 62848043;-357531820249 -49 62848041;-11528192565153 -51 62848040;443\
    21873906601 -51 62848039;23327896125917 -51 62848036;-3563786638425 -50 62848035;202267570\
    32437 -49 62848034;10940352567027 -51 62848033;10129840231245 -51 62848015;-8808259917991\
    1 -51 62848013;36870633031101 -51 62848011;371690288045 -44 62848009;15196904556171 -50 62\
    848008;14873513752883 -51 62848007;-63022942352781 -51 62848004;-95964021185747 -51 628480\
    03;-8880626364129 -50 62848002;-1685830114287 -48 62848001;-11962867818633 -50 62848000;-1\
    64101372157481 -51 62847407;23101338069893 -49 62847406;-12016740601825 -50 62847405;-5351\
    878585559 -51 62847343;-24951516284059 -51 62847341;1758940179047 -49 62847339;-1377685127\
    33903 -51 62847279;130701635347505 -51 62847278;-270891920214913 -51 62847277;-31972418143\
    065 -48 62847275;-116963701424159 -51 62847274;-40750262601609 -50 62847273;2654138136494\
    1 -51 62847247;-260984494455897 -51 62847245;-201712200698595 -51 62847243;-2856483412886\
    1 -51 62847241;733465619635 -51 62847240;873057554777 -50 62847215;-96770975498173 -50 628\
    47213;7604997623667 -49 62847211;-90100884959743 -51 62847209;-10383033045133 -50 62847208\
    \x3b-7094465836305 -51 62847207;-45929135319355 -51 62847119;17379898747957 -50 62847118;-\
    2988260439099 -46 62847117;2118341081951 -46 62847115;9526959528581 -51 62847114;103577695\
    192707 -51 62847113;-49140199940265 -51 62847112;9861941500751 -51 62847111;-568173726697 \
    -47 62847109;-1110893492351 -51 62847108;16583086748387 -51 62847087;870249773557 -51 6284\
    7085;94677090018203 -51 62847083;929758109683 -47 62847081;-9597425739691 -50 62847080;-10\
    2475569881 -48 62847079;-50921087644117 -51 62847076;-8264664162291 -49 62847075;-50473358\
    069219 -51 62847055;-14811851963765 -51 62847053;-27570901890665 -51 62847051;-27797326205\
    059 -49 62847049;-14485558979349 -51 62847048;-10393752581939 -50 62847047;-5294439562543\
    7 -51 62847044;28033285941437 -50 62847043;22541353334979 -51 62847042;-4069733378575 -49 \
    62847023;-96378775073143 -51 62847021;-15017262037673 -51 62847019;107314286695113 -51 628\
    47017;35373084738487 -51 62847016;-19637134180259 -50 62847015;-209140915098723 -51 628470\
    12;-37696957578695 -51 62847011;7411511312259 -51 62847010;21517576365955 -51 62847009;-38\
    9747437817589 -51 62846383;1642364951923 -46 62846382;75467609706107 -51 62846381;-1339040\
    1734575 -49 62846319;-78077202840171 -51 62846317;17150294139739 -51 62846315;-15263087842\
    8247 -50 62846095;160594529285623 -51 62846094;15991855019599 -49 62846093;51069806037387 \
    -49 62846091;-50604389982221 -50 62846090;-98248542535207 -51 62846089;90242121306583 -51 \
    62846085;2592937839165 -51 62846084;-6778606238563 -47 62846063;185143893791419 -51 628460\
    61;73438449228115 -51 62846059;-36906179425671 -50 62846057;632221015355 -48 62846056;5364\
    8723983359 -49 62846052;7170039704579 -49 62846051;-21432089648929 -49 62846031;-801195672\
    88703 -50 62846029;10450404053029 -51 62846027;-106941850404843 -51 62846025;182668681757 \
    -49 62846024;-11074735481255 -49 62846023;45325237348361 -51 62846020;-1605595124535 -50 6\
    2846019;33265082410537 -51 62846018;-9584272157421 -49 62845967;-61755910107757 -51 628459\
    65;-23629029187657 -51 62845963;-4768478382151 -49 62845956;-19036705240889 -50 62845955;1\
    5992208864115 -50 62845954;211659283237 -46 62845952;218765705507 -45 62845423;81257920394\
    30405006261 -77 62845359;-293983756843672005970606647587 -101 62845358;1312814985701708546\
    2797008905 -100 62845357;525646453062245868607 -75 62845295;19544361362019499088685262772\
    5 -100 62845293;-70258407231107357551 -74 62845291;-6390688653490152026269 -77 62845071;19\
    9294083964779261373095874743 -99 62845070;45726660519000192079046371875 -99 62845069;39047\
    2334803740643783875095157 -101 62845067;103458252294472673356381592645 -100 62845066;21883\
    15205484803681894711695 -101 62845065;463133612616866310349874828239 -101 62845061;-628106\
    21358618551484042879563 -101 62845060;-12741028657703227551633 -76 62845039;-2386749612284\
    62457663455968377 -100 62845037;-38438418009627316827528031779 -101 62845035;-413076487963\
    588176246758854003 -100 62845033;-5346773744851320343099 -77 62845032;-2575299642865583122\
    69700030487 -100 62845028;-4747542578818586989967 -77 62845027;47520332530264475037 -74 62\
    845007;251920579110195425142579374197 -101 62845005;126034456761804015839 -74 62845003;464\
    84149124237004113668939651 -98 62845001;290235907800532886448955379463 -101 62845000;-8225\
    54211906788354853 -75 62844999;55846750643396113206182942615 -100 62844996;-55622277445018\
    849822235641679 -99 62844995;-637170468682759224375 -75 62844994;37396311022279 -51 627827\
    67;-417252481629 -51 62782766;13951923018387 -49 62782765;-25374422170217 -51 62782762;-99\
    81850997041 -51 62782761;-11812859292687 -51 62782735;-6881149830991 -51 62782733;22800795\
    74245 -51 62782731;4330763568733 -48 62782729;-159325311797 -46 62782728;-2296449776301 -5\
    0 62782671;6418067908137 -50 62782665;-12573951347621 -50 62782664;-5052582807129 -51 6278\
    2662;-41835294693087 -50 62782607;-1007256958083 -45 62782602;142139080517 -50 62782601;16\
    125492861471 -51 62782600;-848740587983 -48 62782598;-3752200559881 -51 62782597;-40874909\
    480421 -51 62782596;6205953591019 -50 62782543;-622681306973 -45 62782541;-30816818312597 \
    -50 62782539;5432036991277 -49 62782537;-2089624288413 -51 62782536;-241017023881 -50 6278\
    2534;-28267164333699 -51 62782532;-15575853303299 -51 62782531;1912537795469 -49 62782530;\
    -2528179655319 -51 62782479;30223327013249 -51 62782477;-13863763123255 -51 62782475;-6782\
    2378139339 -51 62782473;-19343720847547 -50 62782472;1737415937919 -49 62782470;2411184909\
    3565 -50 62782468;-27664065810555 -51 62782467;-1012981163537 -46 62782466;-7521959241353 \
    -50 62782465;-38177509582431 -51 62782464;-885667882145 -51 62780847;44506886156645 -49 62\
    780846;6677888702963 -51 62780845;3814078921935 -51 62780783;-31858831497121 -50 62780781;\
    -1071895755281 -50 62780779;-13132857734249 -51 62780719;-7359657734039 -50 62780718;-1202\
    54804287809 -51 62780717;2545257484313 -50 62780715;19604748251101 -51 62780714;-441935404\
    1511 -48 62780713;-4261001323683 -48 62780687;-21920700529501 -50 62780685;-2272511222209 \
    -47 62780683;-2805794903607 -49 62780681;-21414957300589 -50 62780680;-6076343923043 -50 6\
    2780623;-85395196666591 -51 62780621;-37789662685863 -51 62780619;-6981878151671 -49 62780\
    617;8479127560543 -51 62780616;6350392172243 -50 62780614;10784667597197 -49 62780559;-103\
    077403557271 -51 62780558;-89115723051609 -50 62780557;-54064732504143 -51 62780555;322906\
    6030883 -47 62780554;-109232317483955 -50 62780553"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 3740).take 56) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows).drop 156).take 56 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 156 56 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 5644).take 456) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows).drop 12).take 456 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 12 456 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0240.rows.drop 3740).take 56)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0241.rows.drop 5644).take 456) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013
end
