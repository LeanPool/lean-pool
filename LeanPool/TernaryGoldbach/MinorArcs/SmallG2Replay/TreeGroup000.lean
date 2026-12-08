/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-41666666666666666666666666666`. -/
def branch0 : Tr ℤ :=
  (Tr.node (-41666666666666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-50000000000000000000000000000`. -/
def branch1 : Tr ℤ :=
  (Tr.node (-50000000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `31250000000000000000000000000`. -/
def branch2 : Tr ℤ :=
  (Tr.node (31250000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-55555555555555555555555555555`. -/
def branch3 : Tr ℤ :=
  (Tr.node (-55555555555555555555555555555) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `229265873015873015873015873018`. -/
def branch4 : Tr ℤ :=
  (Tr.node (229265873015873015873015873018) (Tr.node (-177083333333333333333333333334) (Tr.node
    (-93750000000000000000000000000) (Tr.node (41666666666666666666666666666) .nil .nil) (Tr.node
    (0) branch0 .nil)) (Tr.node (0) (Tr.node (-83333333333333333333333333333) .nil .nil) (Tr.node
    (0) branch1 .nil))) (Tr.node (0) (Tr.node (-125000000000000000000000000000) (Tr.node
    (-71428571428571428571428571428) .nil .nil) (Tr.node (0) branch2 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch3 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch5 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch7 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch9 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch11 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch12 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch13 : Tr ℤ :=
  (Tr.node (0) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch14 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch5 branch6) (Tr.node (0)
    branch7 branch8)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch9 branch10) (Tr.node
    (0) branch11 branch12))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node
    (0) branch13 branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11
    branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch15 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch16 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch17 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch18 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch19 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch20 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch21 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch22 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch23 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch24 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch25 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch26 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch15 branch16) (Tr.node
    (0) branch17 branch18)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch19 branch20) (Tr.node
    (0) branch21 branch22))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch19 branch20) (Tr.node
    (0) branch23 branch22)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch17 branch18) (Tr.node
    (0) branch24 branch25))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch27 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch28 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch29 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch30 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) .nil
    .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch31 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch32 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch33 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch34 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch35 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch36 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch37 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch38 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch27 branch28) (Tr.node
    (0) branch29 branch30)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch31 branch32) (Tr.node
    (0) branch33 branch34))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch31 branch32) (Tr.node
    (0) branch35 branch34)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch29 branch30) (Tr.node
    (0) branch36 branch37))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-31250000000000000000000000000`. -/
def branch39 : Tr ℤ :=
  (Tr.node (-31250000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch40 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-20833333333333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch41 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17857142857142857142857142857) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch42 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22727272727272727272727272727) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch43 : Tr ℤ :=
  (Tr.node (0) (Tr.node (20833333333333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-33333333333333333333333333333`. -/
def branch44 : Tr ℤ :=
  (Tr.node (-33333333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch45 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-26315789473684210526315789473) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch46 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-23809523809523809523809523809) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130520429862535125693020429866`. -/
def branch47 : Tr ℤ :=
  (Tr.node (130520429862535125693020429866) (Tr.node (-138392857142857142857142857144) (Tr.node
    (-72916666666666666666666666667) (Tr.node (41666666666666666666666666666) branch39 branch40)
    (Tr.node (0) branch0 branch41)) (Tr.node (0) (Tr.node (-62500000000000000000000000000) .nil
    branch42) (Tr.node (0) branch1 branch43))) (Tr.node (0) (Tr.node
    (-104166666666666666666666666667) (Tr.node (-53571428571428571428571428571) branch44 .nil)
    (Tr.node (0) branch2 branch45)) (Tr.node (0) (Tr.node (0) .nil branch46) (Tr.node (0) branch3
    branch43))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch48 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) .nil .nil) (Tr.node (0)
    (Tr.node (-6306406799827852459431406799857430824536087693982430824534) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch49 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) .nil .nil)
    (Tr.node (0) (Tr.node (14561142439431913116123642439419225146198830409356725146198) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch50 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (-7912774360142781195412774360177773980405559352927773980404) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch51 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (16844411375661375661375661375480489417989417989417989417988) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch52 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) .nil .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch53 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (-10860484544695071010860484544507101086048454469507101086046) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch54 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch55 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch56 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch57 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch58 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch48 branch49) (Tr.node
    (0) branch50 branch51)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch52 branch53) (Tr.node
    (0) branch54 branch55))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch56 branch56) (Tr.node
    (0) branch56 branch57)) (Tr.node (0) (Tr.node (0) branch56 branch56) (Tr.node (0) branch56
    branch57))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch59 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) .nil .nil) (Tr.node (0)
    (Tr.node (729219956981740994167699287257689030721529412077512181818673) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch60 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) .nil .nil)
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch61 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) .nil .nil) (Tr.node (0)
    (Tr.node (733132043169163127838433181955962903063570847064075947777735) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch62 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) .nil .nil)
    (Tr.node (0) (Tr.node (702772090416540082779818200234529153933904119232906951301819) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch63 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) .nil .nil) (Tr.node (0)
    (Tr.node (714249768036887995563300906823503908354576138069366953068739) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch64 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) .nil .nil)
    (Tr.node (0) (Tr.node (718938632898872038795984742717049079874882691790426877242800) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch65 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) .nil .nil) (Tr.node (0)
    (Tr.node (717789003575817536940822700502187188671883383161189768269767) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch66 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722237202850402516642252062668462950230200415529203247598117) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch67 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) .nil .nil) (Tr.node (0)
    (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch68 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (745139214033663699903435323851826316031066216395004113398985) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch69 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch59 branch60) (Tr.node
    (0) branch61 branch62)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch63 branch64) (Tr.node
    (0) branch65 branch66))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch63 branch64) (Tr.node
    (0) branch65 branch66)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch61 branch62) (Tr.node
    (0) branch67 branch68))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch70 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) .nil .nil) (Tr.node (0)
    (Tr.node (60797115048172378999446668611385586938124532109494515509234) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch71 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) .nil .nil)
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch72 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) .nil .nil) (Tr.node (0)
    (Tr.node (-85306385496117638974781831942568423719833494269584495148644) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch73 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) .nil
    .nil) (Tr.node (0) (Tr.node (1157704613095238095238095238089969444444444444444444444444446)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch74 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) .nil .nil) (Tr.node (0)
    (Tr.node (764395995456263313406170549018086338184928410492320266756136) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch75 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) .nil .nil)
    (Tr.node (0) (Tr.node (559542541248955722639933166236732184628237259816207184628148) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch76 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) .nil .nil) (Tr.node (0)
    (Tr.node (574444317017742769622468870569787295122727453554521223693984) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch77 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (476425677910052910052910052902286574074074074074074074074026) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch78 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) .nil .nil) (Tr.node (0)
    (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch79 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-279340691137566137566137566148704497354497354497354497354602) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch80 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch70 branch71) (Tr.node
    (0) branch72 branch73)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch74 branch75) (Tr.node
    (0) branch76 branch77))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch74 branch75) (Tr.node
    (0) branch76 branch77)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch72 branch73) (Tr.node
    (0) branch78 branch79))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-31250000000000000000000000000`. -/
def branch81 : Tr ℤ :=
  (Tr.node (-31250000000000000000000000000) (Tr.node (13888888888888888888888888888) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch82 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17857142857142857142857142857) .nil .nil) (Tr.node (0) (Tr.node
    (-13888888888888888888888888888) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch83 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-16666666666666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-37500000000000000000000000000`. -/
def branch84 : Tr ℤ :=
  (Tr.node (-37500000000000000000000000000) (Tr.node (13888888888888888888888888888) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch85 : Tr ℤ :=
  (Tr.node (0) (Tr.node (20833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-14705882352941176470588235294) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-33333333333333333333333333333`. -/
def branch86 : Tr ℤ :=
  (Tr.node (-33333333333333333333333333333) (Tr.node (-16129032258064516129032258064) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `31250000000000000000000000000`. -/
def branch87 : Tr ℤ :=
  (Tr.node (31250000000000000000000000000) (Tr.node (-18518518518518518518518518518) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch88 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-26315789473684210526315789473) .nil .nil) (Tr.node (0) (Tr.node
    (10416666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch89 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12500000000000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch90 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-23809523809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node
    (-13513513513513513513513513513) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-41666666666666666666666666667`. -/
def branch91 : Tr ℤ :=
  (Tr.node (-41666666666666666666666666667) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch92 : Tr ℤ :=
  (Tr.node (0) (Tr.node (20833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `99697134013148194712161555269`. -/
def branch93 : Tr ℤ :=
  (Tr.node (99697134013148194712161555269) (Tr.node (-101587301587301587301587301590) (Tr.node
    (-72916666666666666666666666667) (Tr.node (41666666666666666666666666666) branch39 branch40)
    (Tr.node (0) branch81 branch82)) (Tr.node (0) (Tr.node (-48611111111111111111111111112)
    branch83 branch42) (Tr.node (0) branch84 branch85))) (Tr.node (0) (Tr.node
    (-78373015873015873015873015875) (Tr.node (-41666666666666666666666666667) branch86 .nil)
    (Tr.node (0) branch87 branch88)) (Tr.node (0) (Tr.node (0) branch89 branch90) (Tr.node (0)
    branch91 branch92))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch94 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-6306406799827852459431406799857430824536087693982430824534) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch95 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (14561142439431913116123642439419225146198830409356725146198) .nil .nil) (Tr.node
    (0) (Tr.node (-3530542678209738808737887712829600824150132271796330741920) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch96 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-7912774360142781195412774360177773980405559352927773980404) .nil .nil) (Tr.node
    (0) (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch97 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (16844411375661375661375661375480489417989417989417989417988) .nil .nil) (Tr.node
    (0) (Tr.node (-3864375061818385497602515479322026175976041151313297523224) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch98 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch99 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-10860484544695071010860484544507101086048454469507101086046) .nil .nil) (Tr.node
    (0) (Tr.node (5632364680614976064225373456431195327107308198556242765432) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) .nil .nil) (Tr.node (0)
    (Tr.node (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch101 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) .nil .nil) (Tr.node (0)
    (Tr.node (6269838013006417889593570731598730367167589255066011473152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch94 branch95) (Tr.node
    (0) branch96 branch97)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch98 branch99) (Tr.node
    (0) branch100 branch101))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch57 branch102)
    (Tr.node (0) branch102 branch102)) (Tr.node (0) (Tr.node (0) branch57 branch102) (Tr.node (0)
    branch102 branch102))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch104 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (729219956981740994167699287257689030721529412077512181818673) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil .nil) (Tr.node
    (0) (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch106 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (733132043169163127838433181955962903063570847064075947777735) .nil .nil) (Tr.node
    (0) (Tr.node (721652738457327918813196124354019497866496804954655784179320) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (702772090416540082779818200234529153933904119232906951301819) .nil .nil) (Tr.node
    (0) (Tr.node (720929172277163004500460313744266788466082469280017346750769) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch108 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714249768036887995563300906823503908354576138069366953068739) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718938632898872038795984742717049079874882691790426877242800) .nil .nil) (Tr.node
    (0) (Tr.node (711789256266113230928921558683026127723869940042794124751229) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch110 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (717789003575817536940822700502187188671883383161189768269767) .nil .nil) (Tr.node
    (0) (Tr.node (732982103536692998178275489433494894691893630351481181004718) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722237202850402516642252062668462950230200415529203247598117) .nil .nil) (Tr.node
    (0) (Tr.node (709868174204653031789107605342991799716685376102972435318770) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch112 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (733132043169163127838433181955962903063570847064075947777735) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch113 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil .nil) (Tr.node
    (0) (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (745139214033663699903435323851826316031066216395004113398985) .nil .nil) (Tr.node
    (0) (Tr.node (718158775752086174339074474171698563855012292342411918351113) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch104 branch105) (Tr.node
    (0) branch106 branch107)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch108 branch109) (Tr.node
    (0) branch110 branch111))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch108 branch109) (Tr.node
    (0) branch110 branch111)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch112 branch107) (Tr.node
    (0) branch113 branch114))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch116 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (60797115048172378999446668611385586938124532109494515509234) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil .nil) (Tr.node
    (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch118 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-85306385496117638974781831942568423719833494269584495148644) .nil .nil) (Tr.node
    (0) (Tr.node (390684109152106212277196347142704270180914194490196481258984) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1157704613095238095238095238089969444444444444444444444444446) .nil .nil) (Tr.node
    (0) (Tr.node (436297445461526328026861460405759727095827288592566746839432) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch120 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (764395995456263313406170549018086338184928410492320266756136) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (559542541248955722639933166236732184628237259816207184628148) .nil .nil) (Tr.node
    (0) (Tr.node (1066951650223960704463035559631365318308491805960969064807648) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch122 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (574444317017742769622468870569787295122727453554521223693984) .nil .nil) (Tr.node
    (0) (Tr.node (-459018271800274740103756033817950491723847710271708280645796) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (476425677910052910052910052902286574074074074074074074074026) .nil .nil) (Tr.node
    (0) (Tr.node (1177384316319694499687492923291183973305432531454575812783424) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch124 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-85306385496117638974781831942568423719833494269584495148644) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch125 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil .nil) (Tr.node
    (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-279340691137566137566137566148704497354497354497354497354602) .nil .nil) (Tr.node
    (0) (Tr.node (638495215736540233939646449425244304314182975891009415681176) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch116 branch117) (Tr.node
    (0) branch118 branch119)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch120 branch121) (Tr.node
    (0) branch122 branch123))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch120 branch121) (Tr.node
    (0) branch122 branch123)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch124 branch119) (Tr.node
    (0) branch125 branch126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-23437500000000000000000000000`. -/
def branch128 : Tr ℤ :=
  (Tr.node (-23437500000000000000000000000) .nil (Tr.node (0) (Tr.node
    (8333333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-20833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-12500000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-31250000000000000000000000000`. -/
def branch130 : Tr ℤ :=
  (Tr.node (-31250000000000000000000000000) (Tr.node (13888888888888888888888888888) .nil .nil)
    (Tr.node (0) (Tr.node (8333333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-16666666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (8928571428571428571428571428) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-29166666666666666666666666667`. -/
def branch132 : Tr ℤ :=
  (Tr.node (-29166666666666666666666666667) (Tr.node (13888888888888888888888888888) .nil .nil)
    (Tr.node (0) (Tr.node (-11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-25000000000000000000000000000`. -/
def branch133 : Tr ℤ :=
  (Tr.node (-25000000000000000000000000000) (Tr.node (-16129032258064516129032258064) .nil .nil)
    (Tr.node (0) (Tr.node (7812500000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch134 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (10416666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `31250000000000000000000000000`. -/
def branch135 : Tr ℤ :=
  (Tr.node (31250000000000000000000000000) (Tr.node (-18518518518518518518518518518) .nil .nil)
    (Tr.node (0) (Tr.node (9259259259259259259259259259) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12500000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-11111111111111111111111111111) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-32407407407407407407407407408`. -/
def branch137 : Tr ℤ :=
  (Tr.node (-32407407407407407407407407408) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (20833333333333333333333333333) (Tr.node (-10204081632653061224489795918)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107060843385786138778677050355`. -/
def branch139 : Tr ℤ :=
  (Tr.node (107060843385786138778677050355) (Tr.node (-85441468253968253968253968257) (Tr.node
    (-53571428571428571428571428573) (Tr.node (41666666666666666666666666666) branch128
    branch129) (Tr.node (0) branch130 branch82)) (Tr.node (0) (Tr.node
    (-38194444444444444444444444446) branch131 branch42) (Tr.node (0) branch132 branch85)))
    (Tr.node (0) (Tr.node (-60780423280423280423280423283) (Tr.node
    (-32738095238095238095238095239) branch133 branch134) (Tr.node (0) branch135 branch88))
    (Tr.node (0) (Tr.node (0) branch136 branch90) (Tr.node (0) branch137 branch138))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch140 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (3592422471647708007107454492456303101134091679715701820296) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-6306406799827852459431406799857430824536087693982430824534)
    .nil .nil) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) .nil .nil) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (14561142439431913116123642439419225146198830409356725146198) .nil .nil) (Tr.node
    (0) (Tr.node (-3530542678209738808737887712829600824150132271796330741920) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch142 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) .nil .nil) (Tr.node (0)
    (Tr.node (3506378337914305442233421574418448929230627308839918162080) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-7912774360142781195412774360177773980405559352927773980404) .nil
    .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) .nil .nil) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) .nil
    .nil) .nil) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch144 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) .nil .nil) (Tr.node (0)
    (Tr.node (3525360311548033134970116893703125000000000000000000000000) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) .nil .nil) (Tr.node (0)
    (Tr.node (3810161505828435116656724862356278440799766779696574666814) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-10860484544695071010860484544507101086048454469507101086046) .nil
    .nil) (Tr.node (0) (Tr.node (5632364680614976064225373456431195327107308198556242765432) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-9423359987269761705851931415745067032661017623423638461230) .nil .nil) (Tr.node
    (0) (Tr.node (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) .nil .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (6269838013006417889593570731598730367167589255066011473152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node (0) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch140 branch141) (Tr.node
    (0) branch142 branch143)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch144 branch145) (Tr.node
    (0) branch146 branch147))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch148 branch148)
    (Tr.node (0) branch148 branch149)) (Tr.node (0) (Tr.node (0) branch148 branch149) (Tr.node
    (0) branch148 branch149))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch151 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) .nil .nil) (Tr.node (0)
    (Tr.node (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (729219956981740994167699287257689030721529412077512181818673) .nil
    .nil) (Tr.node (0) (Tr.node (724983712434150254267200703853849919466564563328852076002521)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) .nil .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil
    .nil) (Tr.node (0) (Tr.node (722343220630157013246944234350478217040564878193533005276914)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch153 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) .nil .nil) (Tr.node (0)
    (Tr.node (719286256184420436331892503478103102188052211010662325293405) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (733132043169163127838433181955962903063570847064075947777735) .nil
    .nil) (Tr.node (0) (Tr.node (721652738457327918813196124354019497866496804954655784179320)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) .nil .nil) (Tr.node (0)
    (Tr.node (728534927587637588744262877996533512693957752664803257011241) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (720929172277163004500460313744266788466082469280017346750769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch155 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) .nil .nil) (Tr.node (0)
    (Tr.node (713353344499894054037608481440196684177299522838619314540716) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (714249768036887995563300906823503908354576138069366953068739) .nil
    .nil) (Tr.node (0) (Tr.node (715078329603044359978886599275642640985551905101003974736699)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) .nil .nil) (Tr.node (0)
    (Tr.node (721731954950920116609129998128224027051346377209828185241702) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (718938632898872038795984742717049079874882691790426877242800) .nil
    .nil) (Tr.node (0) (Tr.node (711789256266113230928921558683026127723869940042794124751229)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch157 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) .nil .nil) (Tr.node (0)
    (Tr.node (723661876799933655745755366571369896586922054659436221887997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (717789003575817536940822700502187188671883383161189768269767) .nil
    .nil) (Tr.node (0) (Tr.node (732982103536692998178275489433494894691893630351481181004718)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) .nil .nil) (Tr.node (0)
    (Tr.node (718810872927977414761027864347677079960391723822679236496348) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (709868174204653031789107605342991799716685376102972435318770) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch159 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) .nil .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) .nil
    .nil) (Tr.node (0) (Tr.node (722343220630157013246944234350478217040564878193533005276914)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) .nil .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718158775752086174339074474171698563855012292342411918351113) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch151 branch152) (Tr.node
    (0) branch153 branch154)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch155 branch156) (Tr.node
    (0) branch157 branch158))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch155 branch156) (Tr.node
    (0) branch157 branch158)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch153 branch154) (Tr.node
    (0) branch159 branch160))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch162 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) .nil .nil) (Tr.node (0)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (60797115048172378999446668611385586938124532109494515509234) .nil
    .nil) (Tr.node (0) (Tr.node (114388347274574593742215516499347250013671483221385808340796)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) .nil .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil
    .nil) (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch164 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) .nil .nil) (Tr.node (0)
    (Tr.node (597942033295270598020409508913922577570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-85306385496117638974781831942568423719833494269584495148644) .nil
    .nil) (Tr.node (0) (Tr.node (390684109152106212277196347142704270180914194490196481258984)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) .nil .nil) (Tr.node (0)
    (Tr.node (-192708189477219846866290616355736666872308910674907894395364) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1157704613095238095238095238089969444444444444444444444444446)
    (Tr.node (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (436297445461526328026861460405759727095827288592566746839432) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch166 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) .nil .nil) (Tr.node (0)
    (Tr.node (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (764395995456263313406170549018086338184928410492320266756136) .nil
    .nil) (Tr.node (0) (Tr.node (896913590931940242519029778177722250013671483221385808340796)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) .nil .nil) (Tr.node (0)
    (Tr.node (385544484643765284620004172450569612749658002997973206015376) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (559542541248955722639933166236732184628237259816207184628148) .nil
    .nil) (Tr.node (0) (Tr.node (1066951650223960704463035559631365318308491805960969064807648)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch168 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) .nil .nil) (Tr.node (0)
    (Tr.node (199760557283567631358888967426644287273466846635484020640616) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (574444317017742769622468870569787295122727453554521223693984) .nil
    .nil) (Tr.node (0) (Tr.node (-459018271800274740103756033817950491723847710271708280645796)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) .nil .nil) (Tr.node (0)
    (Tr.node (614388347274574593742215516499347250013671483221385808340796) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1177384316319694499687492923291183973305432531454575812783424) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch170 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) .nil .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554) .nil
    .nil) (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch171 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) .nil .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-279340691137566137566137566148704497354497354497354497354602)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (638495215736540233939646449425244304314182975891009415681176) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch162 branch163) (Tr.node
    (0) branch164 branch165)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch166 branch167) (Tr.node
    (0) branch168 branch169))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch166 branch167) (Tr.node
    (0) branch168 branch169)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch164 branch165) (Tr.node
    (0) branch170 branch171))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-20833333333333333333333333333) (Tr.node (6578947368421052631578947368)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-12500000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-24305555555555555555555555556`. -/
def branch174 : Tr ℤ :=
  (Tr.node (-24305555555555555555555555556) (Tr.node (13888888888888888888888888888) (Tr.node
    (6944444444444444444444444444) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (8333333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17857142857142857142857142857) (Tr.node (-9615384615384615384615384615)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-13888888888888888888888888888) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-16666666666666666666666666666) (Tr.node (5952380952380952380952380952)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (8928571428571428571428571428) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22727272727272727272727272727) (Tr.node (-9259259259259259259259259259)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-29166666666666666666666666667`. -/
def branch178 : Tr ℤ :=
  (Tr.node (-29166666666666666666666666667) (Tr.node (13888888888888888888888888888) (Tr.node
    (6944444444444444444444444444) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (15625000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-14705882352941176470588235294) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-9090909090909090909090909090) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (10416666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `26041666666666666666666666667`. -/
def branch181 : Tr ℤ :=
  (Tr.node (26041666666666666666666666667) (Tr.node (-18518518518518518518518518518) .nil .nil)
    (Tr.node (0) (Tr.node (9259259259259259259259259259) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-19736842105263157894736842105) (Tr.node (-9803921568627450980392156862)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (10416666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-17857142857142857142857142857) (Tr.node (-5208333333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-13513513513513513513513513513) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-25462962962962962962962962964`. -/
def branch184 : Tr ℤ :=
  (Tr.node (-25462962962962962962962962964) (Tr.node (0) (Tr.node (-8771929824561403508771929824)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `81731322903401879304634294580`. -/
def branch185 : Tr ℤ :=
  (Tr.node (81731322903401879304634294580) (Tr.node (-78118473266499582289055973270) (Tr.node
    (-51835317460317460317460317462) (Tr.node (36458333333333333333333333333) branch128
    branch173) (Tr.node (0) branch174 branch175)) (Tr.node (0) (Tr.node
    (-38194444444444444444444444446) branch176 branch177) (Tr.node (0) branch178 branch179)))
    (Tr.node (0) (Tr.node (-59044312169312169312169312172) (Tr.node
    (-32738095238095238095238095239) branch133 branch180) (Tr.node (0) branch181 branch182))
    (Tr.node (0) (Tr.node (0) branch136 branch183) (Tr.node (0) branch184 branch138))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch186 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (3592422471647708007107454492456303101134091679715701820296) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-6306406799827852459431406799857430824536087693982430824534)
    (Tr.node (2382218770779712983419593397992274840775361526955882864624) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-2752845016995371534470705548375000000000000000000000000000) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3831482215915785608518389236730074044696701908992597763858) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-3530542678209738808737887712829600824150132271796330741920) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch188 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3506378337914305442233421574418448929230627308839918162080) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch189 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-2324138111424163366162576712589350398964091639803690328480) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (16844411375661375661375661375480489417989417989417989417988) (Tr.node
    (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch190 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3525360311548033134970116893703125000000000000000000000000) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (4608852328977624426873736104871700117612098703346747555936) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3810161505828435116656724862356278440799766779696574666814) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-10860484544695071010860484544507101086048454469507101086046)
    (Tr.node (-2099232223250708603503471575428693645150593204957265572020) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (5632364680614976064225373456431195327107308198556242765432) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch192 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch193 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (6269838013006417889593570731598730367167589255066011473152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch194 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch186 branch187) (Tr.node
    (0) branch188 branch189)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch190 branch191) (Tr.node
    (0) branch192 branch193))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch149 branch194)
    (Tr.node (0) branch194 branch194)) (Tr.node (0) (Tr.node (0) branch194 branch194) (Tr.node
    (0) branch194 branch194))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch196 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) .nil .nil) (Tr.node (0)
    (Tr.node (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch198 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (719286256184420436331892503478103102188052211010662325293405) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (721652738457327918813196124354019497866496804954655784179320) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch199 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (728534927587637588744262877996533512693957752664803257011241) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (720929172277163004500460313744266788466082469280017346750769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch200 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (713353344499894054037608481440196684177299522838619314540716) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (715078329603044359978886599275642640985551905101003974736699) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (721731954950920116609129998128224027051346377209828185241702) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (711789256266113230928921558683026127723869940042794124751229) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch202 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (723661876799933655745755366571369896586922054659436221887997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (732982103536692998178275489433494894691893630351481181004718) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718810872927977414761027864347677079960391723822679236496348) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (709868174204653031789107605342991799716685376102972435318770) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch204 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) .nil .nil) (Tr.node (0)
    (Tr.node (713353344499894054037608481440196684177299522838619314540716) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (715078329603044359978886599275642640985551905101003974736699) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch205 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718158775752086174339074474171698563855012292342411918351113) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch196 branch197) (Tr.node
    (0) branch198 branch199)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch200 branch201) (Tr.node
    (0) branch202 branch203))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch204 branch201) (Tr.node
    (0) branch202 branch203)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch198 branch199) (Tr.node
    (0) branch205 branch206))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch208 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) .nil .nil) (Tr.node (0)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch209 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554)
    (Tr.node (1388540659022747963526401067191239074037206009570618164278) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch210 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (597942033295270598020409508913922577570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (390684109152106212277196347142704270180914194490196481258984) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-192708189477219846866290616355736666872308910674907894395364) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1157704613095238095238095238089969444444444444444444444444446)
    (Tr.node (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (436297445461526328026861460405759727095827288592566746839432) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch212 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (896913590931940242519029778177722250013671483221385808340796) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (385544484643765284620004172450569612749658002997973206015376) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1066951650223960704463035559631365318308491805960969064807648) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch214 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (199760557283567631358888967426644287273466846635484020640616) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-459018271800274740103756033817950491723847710271708280645796) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (614388347274574593742215516499347250013671483221385808340796) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1177384316319694499687492923291183973305432531454575812783424) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch216 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) .nil .nil) (Tr.node (0)
    (Tr.node (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (896913590931940242519029778177722250013671483221385808340796) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch217 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554)
    (Tr.node (1388540659022747963526401067191239074037206009570618164278) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-279340691137566137566137566148704497354497354497354497354602)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (638495215736540233939646449425244304314182975891009415681176) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch219 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch208 branch209) (Tr.node
    (0) branch210 branch211)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch212 branch213) (Tr.node
    (0) branch214 branch215))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch216 branch213) (Tr.node
    (0) branch214 branch215)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch210 branch211) (Tr.node
    (0) branch217 branch218))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-23437500000000000000000000000`. -/
def branch220 : Tr ℤ :=
  (Tr.node (-23437500000000000000000000000) (Tr.node (0) (Tr.node (-7812500000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (8333333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch221 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-15625000000000000000000000000) (Tr.node (6578947368421052631578947368)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-12500000000000000000000000000) .nil .nil) (Tr.node
    (0) (Tr.node (5952380952380952380952380952) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch222 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-17045454545454545454545454546) (Tr.node (-9259259259259259259259259259)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-7142857142857142857142857142) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-22916666666666666666666666667`. -/
def branch223 : Tr ℤ :=
  (Tr.node (-22916666666666666666666666667) (Tr.node (13888888888888888888888888888) (Tr.node
    (6944444444444444444444444444) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch224 : Tr ℤ :=
  (Tr.node (0) (Tr.node (15625000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-14705882352941176470588235294) .nil .nil) (Tr.node (0) (Tr.node
    (-7575757575757575757575757575) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19444444444444444444444444445`. -/
def branch225 : Tr ℤ :=
  (Tr.node (-19444444444444444444444444445) (Tr.node (-16129032258064516129032258064) .nil .nil)
    (Tr.node (0) (Tr.node (7812500000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch226 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-9090909090909090909090909090) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (10416666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `26041666666666666666666666667`. -/
def branch227 : Tr ℤ :=
  (Tr.node (26041666666666666666666666667) (Tr.node (-18518518518518518518518518518) .nil .nil)
    (Tr.node (0) (Tr.node (9259259259259259259259259259) .nil .nil) (Tr.node (0) (Tr.node
    (-6666666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-19736842105263157894736842105) (Tr.node (-9803921568627450980392156862)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (10416666666666666666666666666) .nil .nil) (Tr.node
    (0) (Tr.node (6250000000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch229 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-17857142857142857142857142857) (Tr.node (-5208333333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-13513513513513513513513513513) .nil .nil) (Tr.node
    (0) (Tr.node (-7246376811594202898550724637) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-25462962962962962962962962964`. -/
def branch230 : Tr ℤ :=
  (Tr.node (-25462962962962962962962962964) (Tr.node (0) (Tr.node (-8771929824561403508771929824)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (5555555555555555555555555555) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (20833333333333333333333333333) (Tr.node (-10204081632653061224489795918)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (11904761904761904761904761904) .nil .nil) (Tr.node
    (0) (Tr.node (5681818181818181818181818181) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `73935252729614314212721376581`. -/
def branch232 : Tr ℤ :=
  (Tr.node (73935252729614314212721376581) (Tr.node (-67228321751348067137540821756) (Tr.node
    (-45585317460317460317460317462) (Tr.node (36458333333333333333333333333) branch220
    branch221) (Tr.node (0) branch174 branch175)) (Tr.node (0) (Tr.node
    (-32242063492063492063492063494) branch176 branch222) (Tr.node (0) branch223 branch224)))
    (Tr.node (0) (Tr.node (-53488756613756613756613756617) (Tr.node
    (-26785714285714285714285714287) branch225 branch226) (Tr.node (0) branch227 branch228))
    (Tr.node (0) (Tr.node (0) branch136 branch229) (Tr.node (0) branch230 branch231))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1666982411558144708125745790667122649469802548203761793200`. -/
def branch233 : Tr ℤ :=
  (Tr.node (1666982411558144708125745790667122649469802548203761793200) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch234 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3592422471647708007107454492456303101134091679715701820296) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-2752845016995371534470705548375000000000000000000000000000) .nil .nil) (Tr.node
    (0) branch233 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch235 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3831482215915785608518389236730074044696701908992597763858) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-3530542678209738808737887712829600824150132271796330741920) .nil .nil) (Tr.node
    (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1014692952826689749524137579149665417089368658628532061916`. -/
def branch236 : Tr ℤ :=
  (Tr.node (-1014692952826689749524137579149665417089368658628532061916) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch237 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3506378337914305442233421574418448929230627308839918162080) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch236 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206070319473031229133577465955150543810272634662399829150`. -/
def branch238 : Tr ℤ :=
  (Tr.node (-1206070319473031229133577465955150543810272634662399829150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-2324138111424163366162576712589350398964091639803690328480) .nil .nil) (Tr.node
    (0) branch13 .nil))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-3864375061818385497602515479322026175976041151313297523224) .nil
    .nil) (Tr.node (0) branch238 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1637037895552352848059940227280646241351316084390830492114`. -/
def branch240 : Tr ℤ :=
  (Tr.node (1637037895552352848059940227280646241351316084390830492114) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch241 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3525360311548033134970116893703125000000000000000000000000) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (4608852328977624426873736104871700117612098703346747555936) .nil .nil) (Tr.node (0)
    branch240 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1074692258617079745058507243185864107471625358827482609004`. -/
def branch242 : Tr ℤ :=
  (Tr.node (-1074692258617079745058507243185864107471625358827482609004) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1912835845455582654367091741437500000000000000000000000000`. -/
def branch243 : Tr ℤ :=
  (Tr.node (1912835845455582654367091741437500000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch244 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3810161505828435116656724862356278440799766779696574666814) .nil .nil)
    (Tr.node (0) branch242 .nil))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (5632364680614976064225373456431195327107308198556242765432) .nil .nil) (Tr.node (0)
    branch243 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1134418601586412831380295002589016825363920672111121834964`. -/
def branch245 : Tr ℤ :=
  (Tr.node (-1134418601586412831380295002589016825363920672111121834964) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) (Tr.node
    (0) branch245 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1767674177889306607066686664978788137766624894848886889040`. -/
def branch247 : Tr ℤ :=
  (Tr.node (1767674177889306607066686664978788137766624894848886889040) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1985961010195161237118381142634476159986442236400407660874`. -/
def branch248 : Tr ℤ :=
  (Tr.node (1985961010195161237118381142634476159986442236400407660874) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch249 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch247 .nil))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (6269838013006417889593570731598730367167589255066011473152) .nil .nil) (Tr.node (0)
    branch248 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch251 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0)
    .nil .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch234 branch235) (Tr.node
    (0) branch237 branch239)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch241 branch244) (Tr.node
    (0) branch246 branch249))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch250 branch251)
    (Tr.node (0) branch250 branch251)) (Tr.node (0) (Tr.node (0) branch250 branch251) (Tr.node
    (0) branch250 branch251))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720049494847044149524163331714955230976283641909069970219316`. -/
def branch253 : Tr ℤ :=
  (Tr.node (720049494847044149524163331714955230976283641909069970219316) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch254 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node
    (0) branch253 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `713802497560951519578067100980698672207764865083070716871291`. -/
def branch255 : Tr ℤ :=
  (Tr.node (713802497560951519578067100980698672207764865083070716871291) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil) (Tr.node
    (0) branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726146900683847664489679603755784019792544679780057786704914`. -/
def branch257 : Tr ℤ :=
  (Tr.node (726146900683847664489679603755784019792544679780057786704914) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch258 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (719286256184420436331892503478103102188052211010662325293405) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (721652738457327918813196124354019497866496804954655784179320) .nil .nil) (Tr.node
    (0) branch257 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `711806560950285972616751430009767779311615883088746964596561`. -/
def branch259 : Tr ℤ :=
  (Tr.node (711806560950285972616751430009767779311615883088746964596561) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722478717025729192019110493121013919817530018707873464481057`. -/
def branch260 : Tr ℤ :=
  (Tr.node (722478717025729192019110493121013919817530018707873464481057) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch261 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (728534927587637588744262877996533512693957752664803257011241) .nil .nil) (Tr.node
    (0) branch259 .nil))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (720929172277163004500460313744266788466082469280017346750769) .nil .nil) (Tr.node
    (0) branch260 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722135703688677258007290777177438430227135739682766530326438`. -/
def branch262 : Tr ℤ :=
  (Tr.node (722135703688677258007290777177438430227135739682766530326438) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch263 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (713353344499894054037608481440196684177299522838619314540716) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (715078329603044359978886599275642640985551905101003974736699) .nil .nil) (Tr.node
    (0) branch262 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717443278087642047234109030149132250774614056387637602792926`. -/
def branch264 : Tr ℤ :=
  (Tr.node (717443278087642047234109030149132250774614056387637602792926) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720096589271709897003111192691518337110763101414640381774290`. -/
def branch265 : Tr ℤ :=
  (Tr.node (720096589271709897003111192691518337110763101414640381774290) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch266 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (721731954950920116609129998128224027051346377209828185241702) .nil .nil) (Tr.node
    (0) branch264 .nil))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (711789256266113230928921558683026127723869940042794124751229) .nil .nil) (Tr.node
    (0) branch265 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719967349032357807476613813277379728375101674337966894306399`. -/
def branch267 : Tr ℤ :=
  (Tr.node (719967349032357807476613813277379728375101674337966894306399) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch268 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (723661876799933655745755366571369896586922054659436221887997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (732982103536692998178275489433494894691893630351481181004718) .nil .nil) (Tr.node
    (0) branch267 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717036152787020666494302450417919990195969624585345604052344`. -/
def branch269 : Tr ℤ :=
  (Tr.node (717036152787020666494302450417919990195969624585345604052344) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716051199558942681263511246159488154330805940197497696371276`. -/
def branch270 : Tr ℤ :=
  (Tr.node (716051199558942681263511246159488154330805940197497696371276) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch271 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718810872927977414761027864347677079960391723822679236496348) .nil .nil) (Tr.node
    (0) branch269 .nil))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (709868174204653031789107605342991799716685376102972435318770) .nil .nil) (Tr.node
    (0) branch270 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch272 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (722343220630157013246944234350478217040564878193533005276914) .nil .nil) (Tr.node
    (0) branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720578798994376509107034332439238517559636854954708872285266`. -/
def branch273 : Tr ℤ :=
  (Tr.node (720578798994376509107034332439238517559636854954708872285266) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch274 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node
    (0) branch253 .nil))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718158775752086174339074474171698563855012292342411918351113) .nil .nil) (Tr.node
    (0) branch273 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch254 branch256) (Tr.node
    (0) branch258 branch261)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch263 branch266) (Tr.node
    (0) branch268 branch271))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch263 branch266) (Tr.node
    (0) branch268 branch271)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch258 branch261) (Tr.node
    (0) branch272 branch274))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `524034135356946103328987275392642162875125948429886795793096`. -/
def branch276 : Tr ℤ :=
  (Tr.node (524034135356946103328987275392642162875125948429886795793096) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch277 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch276 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1363669825824135843141982487854317743230336037444621903113268`. -/
def branch278 : Tr ℤ :=
  (Tr.node (1363669825824135843141982487854317743230336037444621903113268) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch279 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554)
    (Tr.node (1388540659022747963526401067191239074037206009570618164278) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil
    .nil) (Tr.node (0) branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-339872505315615723775061973289183458719384586926788448890340`. -/
def branch280 : Tr ℤ :=
  (Tr.node (-339872505315615723775061973289183458719384586926788448890340) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch281 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (597942033295270598020409508913922577570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (390684109152106212277196347142704270180914194490196481258984) .nil .nil) (Tr.node
    (0) branch280 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1729718734060351142658815063461127076020658460369919890003948`. -/
def branch282 : Tr ℤ :=
  (Tr.node (1729718734060351142658815063461127076020658460369919890003948) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197144453587188653633123149770750481325574132682717141208488`. -/
def branch283 : Tr ℤ :=
  (Tr.node (197144453587188653633123149770750481325574132682717141208488) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch284 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-192708189477219846866290616355736666872308910674907894395364) .nil .nil) (Tr.node
    (0) branch282 .nil))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (436297445461526328026861460405759727095827288592566746839432) .nil .nil) (Tr.node
    (0) branch283 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `225706271003411590241762574257544670003275966791278700474684`. -/
def branch285 : Tr ℤ :=
  (Tr.node (225706271003411590241762574257544670003275966791278700474684) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch286 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (896913590931940242519029778177722250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch285 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889847880594296024672532642695820828033930638835214798745544`. -/
def branch287 : Tr ℤ :=
  (Tr.node (889847880594296024672532642695820828033930638835214798745544) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `513967444871754890761030106893662981325574132682717141208488`. -/
def branch288 : Tr ℤ :=
  (Tr.node (513967444871754890761030106893662981325574132682717141208488) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch289 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (385544484643765284620004172450569612749658002997973206015376) .nil .nil) (Tr.node
    (0) branch287 .nil))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1066951650223960704463035559631365318308491805960969064807648) .nil .nil) (Tr.node
    (0) branch288 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `519085174241474401041082903209013048305193169523845594503336`. -/
def branch290 : Tr ℤ :=
  (Tr.node (519085174241474401041082903209013048305193169523845594503336) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch291 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (199760557283567631358888967426644287273466846635484020640616) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-459018271800274740103756033817950491723847710271708280645796) .nil .nil) (Tr.node
    (0) branch290 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `960968734060351142658815063462752076020658460369919890003948`. -/
def branch292 : Tr ℤ :=
  (Tr.node (960968734060351142658815063462752076020658460369919890003948) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1039149241736221562616624501730625760086428417541942763589838`. -/
def branch293 : Tr ℤ :=
  (Tr.node (1039149241736221562616624501730625760086428417541942763589838) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch294 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (614388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch292 .nil))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1177384316319694499687492923291183973305432531454575812783424) .nil .nil) (Tr.node
    (0) branch293 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch295 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (1188086557539682539682539682524239546783625730994152046783554)
    (Tr.node (1388540659022747963526401067191239074037206009570618164278) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317620180376852159883425587242266976823151197258508547483968) .nil
    .nil) (Tr.node (0) branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `455088914565257770802146371642828903567240413861701070685212`. -/
def branch296 : Tr ℤ :=
  (Tr.node (455088914565257770802146371642828903567240413861701070685212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch276 .nil))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (638495215736540233939646449425244304314182975891009415681176) .nil .nil) (Tr.node
    (0) branch296 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch298 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch277 branch279) (Tr.node
    (0) branch281 branch284)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch286 branch289) (Tr.node
    (0) branch291 branch294))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch286 branch289) (Tr.node
    (0) branch291 branch294)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch281 branch284) (Tr.node
    (0) branch295 branch297))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-18229166666666666666666666667`. -/
def branch299 : Tr ℤ :=
  (Tr.node (-18229166666666666666666666667) (Tr.node (0) (Tr.node (-7812500000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (8333333333333333333333333333) .nil .nil) (Tr.node (0)
    (Tr.node (4629629629629629629629629629) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19097222222222222222222222223`. -/
def branch300 : Tr ℤ :=
  (Tr.node (-19097222222222222222222222223) (Tr.node (10416666666666666666666666666) (Tr.node
    (6944444444444444444444444444) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (8333333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-6578947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17857142857142857142857142857) (Tr.node (-9615384615384615384615384615)
    .nil .nil) (Tr.node (0) (Tr.node (-5952380952380952380952380952) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-13888888888888888888888888888) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-16666666666666666666666666666) (Tr.node (5952380952380952380952380952)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (8928571428571428571428571428) .nil .nil) (Tr.node (0)
    (Tr.node (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch303 : Tr ℤ :=
  (Tr.node (0) (Tr.node (15625000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (-6097560975609756097560975609) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-14705882352941176470588235294) .nil .nil) (Tr.node (0) (Tr.node
    (-7575757575757575757575757575) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19444444444444444444444444445`. -/
def branch304 : Tr ℤ :=
  (Tr.node (-19444444444444444444444444445) (Tr.node (-16129032258064516129032258064) .nil .nil)
    (Tr.node (0) (Tr.node (7812500000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-6329113924050632911392405063) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch305 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-9090909090909090909090909090) .nil .nil) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (10416666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `26041666666666666666666666667`. -/
def branch306 : Tr ℤ :=
  (Tr.node (26041666666666666666666666667) (Tr.node (-13888888888888888888888888889) .nil .nil)
    (Tr.node (0) (Tr.node (9259259259259259259259259259) .nil .nil) (Tr.node (0) (Tr.node
    (-6666666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-19736842105263157894736842105) (Tr.node (-9803921568627450980392156862)
    .nil .nil) (Tr.node (0) (Tr.node (-3472222222222222222222222222) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (10416666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (6250000000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch308 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17361111111111111111111111111) (Tr.node (-10204081632653061224489795918)
    .nil .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (11904761904761904761904761904) .nil .nil) (Tr.node (0) (Tr.node
    (5681818181818181818181818181) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `54804197146444385069908442812`. -/
def branch309 : Tr ℤ :=
  (Tr.node (54804197146444385069908442812) (Tr.node (-66070914343940659730133414349) (Tr.node
    (-40376984126984126984126984129) (Tr.node (32986111111111111111111111111) branch299
    branch221) (Tr.node (0) branch300 branch301)) (Tr.node (0) (Tr.node
    (-35714285714285714285714285716) branch302 branch222) (Tr.node (0) branch223 branch303)))
    (Tr.node (0) (Tr.node (-51752645502645502645502645506) (Tr.node
    (-26785714285714285714285714287) branch304 branch305) (Tr.node (0) branch306 branch307))
    (Tr.node (0) (Tr.node (0) branch136 branch229) (Tr.node (0) branch230 branch308))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1407244120743912478325395349410466651430679754799598084306`. -/
def branch310 : Tr ℤ :=
  (Tr.node (1407244120743912478325395349410466651430679754799598084306) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch311 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3592422471647708007107454492456303101134091679715701820296) .nil .nil) (Tr.node (0)
    branch310 .nil))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) .nil .nil) (Tr.node (0) branch13
    .nil)) (Tr.node (0) (Tr.node (-2752845016995371534470705548375000000000000000000000000000)
    .nil .nil) (Tr.node (0) branch233 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972832272758083081746333902319317681911903735399813577616`. -/
def branch312 : Tr ℤ :=
  (Tr.node (-972832272758083081746333902319317681911903735399813577616) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-791710768281035079122180031068378129877632802555228097056`. -/
def branch313 : Tr ℤ :=
  (Tr.node (-791710768281035079122180031068378129877632802555228097056) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3831482215915785608518389236730074044696701908992597763858) .nil .nil) (Tr.node (0)
    branch312 .nil))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) .nil .nil) (Tr.node (0)
    branch313 .nil)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) .nil .nil) (Tr.node (0)
    branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1502943353905727868101626935632978292016700083108162542780`. -/
def branch315 : Tr ℤ :=
  (Tr.node (1502943353905727868101626935632978292016700083108162542780) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch316 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (3506378337914305442233421574418448929230627308839918162080) .nil .nil) (Tr.node (0)
    branch315 .nil))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch236 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-927725460163889328854223419945937652695775284197686052010`. -/
def branch317 : Tr ℤ :=
  (Tr.node (-927725460163889328854223419945937652695775284197686052010) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-2324138111424163366162576712589350398964091639803690328480) .nil .nil) (Tr.node
    (0) branch13 .nil))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch317 .nil)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) .nil .nil) (Tr.node (0)
    branch238 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-918539730310463226765515981552683881266478185239672340796`. -/
def branch319 : Tr ℤ :=
  (Tr.node (-918539730310463226765515981552683881266478185239672340796) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-695992225094551658221962547769481237260659776706539377400`. -/
def branch320 : Tr ℤ :=
  (Tr.node (-695992225094551658221962547769481237260659776706539377400) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch321 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3525360311548033134970116893703125000000000000000000000000) .nil .nil)
    (Tr.node (0) branch319 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) .nil .nil) (Tr.node (0)
    branch320 .nil)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) .nil .nil) (Tr.node (0)
    branch240 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1974150425052707877907809578311154372796626695813900186980`. -/
def branch322 : Tr ℤ :=
  (Tr.node (-1974150425052707877907809578311154372796626695813900186980) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch323 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (3810161505828435116656724862356278440799766779696574666814) .nil .nil)
    (Tr.node (0) branch242 .nil))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) .nil .nil) (Tr.node (0)
    branch322 .nil)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) .nil .nil) (Tr.node (0)
    branch243 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch324 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) .nil .nil) (Tr.node (0)
    branch13 .nil))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) (Tr.node (0)
    branch245 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1466208618916443828184675626260329315056014261662847426580`. -/
def branch325 : Tr ℤ :=
  (Tr.node (1466208618916443828184675626260329315056014261662847426580) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch326 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch247 .nil))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) .nil .nil) (Tr.node (0)
    branch325 .nil)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) .nil .nil) (Tr.node (0)
    branch248 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) .nil) (Tr.node (0) (Tr.node (0)
    .nil .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch311 branch314) (Tr.node
    (0) branch316 branch318)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch321 branch323) (Tr.node
    (0) branch324 branch326))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch327 branch327)
    (Tr.node (0) branch327 branch327)) (Tr.node (0) (Tr.node (0) branch327 branch327) (Tr.node
    (0) branch327 branch327))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717938660283493073355273809375199760001554586520914601203292`. -/
def branch329 : Tr ℤ :=
  (Tr.node (717938660283493073355273809375199760001554586520914601203292) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719952515127220710251555498352417381852505330568445769367149`. -/
def branch330 : Tr ℤ :=
  (Tr.node (719952515127220710251555498352417381852505330568445769367149) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch331 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (708520537230522547341290706191657197804749403992019226887327) .nil .nil) (Tr.node
    (0) branch329 .nil))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) (Tr.node (0)
    branch330 .nil)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node (0)
    branch253 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723092962371175354880839517438865913225152483778065603784846`. -/
def branch332 : Tr ℤ :=
  (Tr.node (723092962371175354880839517438865913225152483778065603784846) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720488543391261342745821087423766001619532811048295588003532`. -/
def branch333 : Tr ℤ :=
  (Tr.node (720488543391261342745821087423766001619532811048295588003532) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch334 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) (Tr.node
    (0) branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) .nil .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716008014325214174653840810295825804943282122829622793921984`. -/
def branch335 : Tr ℤ :=
  (Tr.node (716008014325214174653840810295825804943282122829622793921984) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718761183018278500127350938589285761077348949026376885922885`. -/
def branch336 : Tr ℤ :=
  (Tr.node (718761183018278500127350938589285761077348949026376885922885) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch337 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (719286256184420436331892503478103102188052211010662325293405) .nil .nil) (Tr.node
    (0) branch335 .nil))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) .nil .nil) (Tr.node (0)
    branch336 .nil)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) .nil .nil) (Tr.node (0)
    branch257 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721257325804304585577167517048809092592480911249238595782463`. -/
def branch338 : Tr ℤ :=
  (Tr.node (721257325804304585577167517048809092592480911249238595782463) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch339 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (728534927587637588744262877996533512693957752664803257011241) .nil .nil) (Tr.node
    (0) branch259 .nil))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) (Tr.node (0)
    branch338 .nil)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) .nil .nil) (Tr.node (0)
    branch260 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721458901346496068114973383486247643355009275217631529224500`. -/
def branch340 : Tr ℤ :=
  (Tr.node (721458901346496068114973383486247643355009275217631529224500) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723845537613993197024042270839204141111764589827705028626409`. -/
def branch341 : Tr ℤ :=
  (Tr.node (723845537613993197024042270839204141111764589827705028626409) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch342 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (713353344499894054037608481440196684177299522838619314540716) .nil .nil) (Tr.node
    (0) branch340 .nil))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) (Tr.node (0)
    branch341 .nil)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) .nil .nil) (Tr.node (0)
    branch262 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715292230207446569441709734520702643222464336066419678376038`. -/
def branch343 : Tr ℤ :=
  (Tr.node (715292230207446569441709734520702643222464336066419678376038) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch344 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (721731954950920116609129998128224027051346377209828185241702) .nil .nil) (Tr.node
    (0) branch264 .nil))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) .nil .nil) (Tr.node (0)
    branch343 .nil)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) .nil .nil) (Tr.node (0)
    branch265 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718567130943146644430388440912674681489975100165869470088882`. -/
def branch345 : Tr ℤ :=
  (Tr.node (718567130943146644430388440912674681489975100165869470088882) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722284824033695831334155829604684006691384036745675131536921`. -/
def branch346 : Tr ℤ :=
  (Tr.node (722284824033695831334155829604684006691384036745675131536921) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch347 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (723661876799933655745755366571369896586922054659436221887997) .nil .nil) (Tr.node
    (0) branch345 .nil))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) .nil .nil) (Tr.node (0)
    branch346 .nil)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) .nil .nil) (Tr.node (0)
    branch267 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716050081939315100672892906112926809386280981011963889196437`. -/
def branch348 : Tr ℤ :=
  (Tr.node (716050081939315100672892906112926809386280981011963889196437) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch349 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718810872927977414761027864347677079960391723822679236496348) .nil .nil) (Tr.node
    (0) branch269 .nil))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) (Tr.node (0)
    branch348 .nil)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) .nil .nil) (Tr.node (0)
    branch270 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch350 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (714721513551923781558401291336252558646368445536141223314506) .nil .nil) (Tr.node
    (0) branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) .nil .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch351 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node
    (0) branch253 .nil))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) (Tr.node (0)
    branch329 .nil)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) .nil .nil) (Tr.node (0)
    branch273 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch352 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch331 branch334) (Tr.node
    (0) branch337 branch339)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch342 branch344) (Tr.node
    (0) branch347 branch349))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch342 branch344) (Tr.node
    (0) branch347 branch349)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch337 branch339) (Tr.node
    (0) branch350 branch351))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `829789904724910977694544808825256940780311860525450023194100`. -/
def branch353 : Tr ℤ :=
  (Tr.node (829789904724910977694544808825256940780311860525450023194100) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `502183515120261747717696474838133388244680670866040772561542`. -/
def branch354 : Tr ℤ :=
  (Tr.node (502183515120261747717696474838133388244680670866040772561542) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch355 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) (Tr.node
    (0) branch353 .nil))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) (Tr.node (0)
    branch354 .nil)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch276 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `36745553780766570016229061946037798002628102880586648965560`. -/
def branch356 : Tr ℤ :=
  (Tr.node (36745553780766570016229061946037798002628102880586648965560) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `401526739928784060725046833828373120971073301982581947043794`. -/
def branch357 : Tr ℤ :=
  (Tr.node (401526739928784060725046833828373120971073301982581947043794) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch358 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) (Tr.node
    (0) branch356 .nil))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) .nil .nil) (Tr.node (0)
    branch357 .nil)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) .nil .nil) (Tr.node (0)
    branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1125860838048692084300126516064872118222179282664829910317150`. -/
def branch359 : Tr ℤ :=
  (Tr.node (1125860838048692084300126516064872118222179282664829910317150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `700497924993719125660111768886330263828216159125439089900922`. -/
def branch360 : Tr ℤ :=
  (Tr.node (700497924993719125660111768886330263828216159125439089900922) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch361 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (597942033295270598020409508913922577570622618673908610748464) .nil .nil) (Tr.node
    (0) branch359 .nil))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) .nil .nil) (Tr.node (0)
    branch360 .nil)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) .nil .nil) (Tr.node (0)
    branch280 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `285070268144278540161108651502389827228773718790737482775374`. -/
def branch362 : Tr ℤ :=
  (Tr.node (285070268144278540161108651502389827228773718790737482775374) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch363 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-192708189477219846866290616355736666872308910674907894395364) .nil .nil) (Tr.node
    (0) branch282 .nil))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) (Tr.node (0)
    branch362 .nil)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) .nil .nil) (Tr.node (0)
    branch283 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270071575707434810902312525168643487581016357747458467822122`. -/
def branch364 : Tr ℤ :=
  (Tr.node (270071575707434810902312525168643487581016357747458467822122) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179095420064923437467488710349549482125689699504329597808878`. -/
def branch365 : Tr ℤ :=
  (Tr.node (-179095420064923437467488710349549482125689699504329597808878) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch366 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) (Tr.node
    (0) branch364 .nil))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) (Tr.node (0)
    branch365 .nil)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch285 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1269311041625851202511642768639953973281508623955858854835442`. -/
def branch367 : Tr ℤ :=
  (Tr.node (1269311041625851202511642768639953973281508623955858854835442) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch368 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (385544484643765284620004172450569612749658002997973206015376) .nil .nil) (Tr.node
    (0) branch287 .nil))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) .nil .nil) (Tr.node (0)
    branch367 .nil)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) .nil .nil) (Tr.node (0)
    branch288 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `729197762269159268935243770453296253484767795546595104448050`. -/
def branch369 : Tr ℤ :=
  (Tr.node (729197762269159268935243770453296253484767795546595104448050) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `97955311357355489296475405253230263828216159125439089900922`. -/
def branch370 : Tr ℤ :=
  (Tr.node (97955311357355489296475405253230263828216159125439089900922) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch371 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (199760557283567631358888967426644287273466846635484020640616) .nil .nil) (Tr.node
    (0) branch369 .nil))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) .nil .nil) (Tr.node (0)
    branch370 .nil)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) .nil .nil) (Tr.node (0)
    branch290 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1133851018137564579557870234051201989839362347466514656297744`. -/
def branch372 : Tr ℤ :=
  (Tr.node (1133851018137564579557870234051201989839362347466514656297744) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch373 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (614388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch292 .nil))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) .nil .nil) (Tr.node (0)
    branch372 .nil)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) .nil .nil) (Tr.node (0)
    branch293 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch374 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (995452886356446434033401663352087363982738058608738893681382) .nil .nil) (Tr.node
    (0) branch356 .nil))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) .nil .nil) (Tr.node (0)
    branch357 .nil)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) .nil .nil) (Tr.node (0)
    branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch375 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node
    (0) branch276 .nil))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) (Tr.node (0)
    branch353 .nil)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) .nil .nil) (Tr.node (0)
    branch296 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch376 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch355 branch358) (Tr.node
    (0) branch361 branch363)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch366 branch368) (Tr.node
    (0) branch371 branch373))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch366 branch368) (Tr.node
    (0) branch371 branch373)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch361 branch363) (Tr.node
    (0) branch374 branch375))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-18229166666666666666666666667`. -/
def branch377 : Tr ℤ :=
  (Tr.node (-18229166666666666666666666667) (Tr.node (0) (Tr.node (-7812500000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-5208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (8333333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (4629629629629629629629629629) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19097222222222222222222222223`. -/
def branch378 : Tr ℤ :=
  (Tr.node (-19097222222222222222222222223) (Tr.node (10416666666666666666666666666) (Tr.node
    (6944444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (4032258064516129032258064516) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (8333333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-6578947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch379 : Tr ℤ :=
  (Tr.node (0) (Tr.node (14880952380952380952380952381) (Tr.node (-9615384615384615384615384615)
    .nil .nil) (Tr.node (0) (Tr.node (-5952380952380952380952380952) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-13888888888888888888888888888) (Tr.node (-5000000000000000000000000000) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch380 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-12500000000000000000000000000) (Tr.node (5952380952380952380952380952)
    .nil .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (8928571428571428571428571428) .nil .nil) (Tr.node (0) (Tr.node
    (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-22916666666666666666666666667`. -/
def branch381 : Tr ℤ :=
  (Tr.node (-22916666666666666666666666667) (Tr.node (13888888888888888888888888888) (Tr.node
    (6944444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-11904761904761904761904761904) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (15625000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (-6097560975609756097560975609) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-14705882352941176470588235294) (Tr.node (-2976190476190476190476190476) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-7575757575757575757575757575) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19444444444444444444444444445`. -/
def branch383 : Tr ℤ :=
  (Tr.node (-19444444444444444444444444445) (Tr.node (-12096774193548387096774193548) .nil .nil)
    (Tr.node (0) (Tr.node (7812500000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-6329113924050632911392405063) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `26041666666666666666666666667`. -/
def branch384 : Tr ℤ :=
  (Tr.node (26041666666666666666666666667) (Tr.node (-13888888888888888888888888889) .nil
    (Tr.node (0) (Tr.node (-5494505494505494505494505494) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (9259259259259259259259259259) .nil .nil) (Tr.node (0) (Tr.node
    (-6666666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch385 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-15350877192982456140350877193) (Tr.node (-9803921568627450980392156862)
    .nil .nil) (Tr.node (0) (Tr.node (-3472222222222222222222222222) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (10416666666666666666666666666) (Tr.node (-5050505050505050505050505050) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (6250000000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12500000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (4385964912280701754385964912) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-11111111111111111111111111111) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-20833333333333333333333333335`. -/
def branch387 : Tr ℤ :=
  (Tr.node (-20833333333333333333333333335) (Tr.node (0) (Tr.node (-8771929824561403508771929824)
    .nil .nil) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (5555555555555555555555555555) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch388 : Tr ℤ :=
  (Tr.node (0) (Tr.node (17361111111111111111111111111) (Tr.node (-10204081632653061224489795918)
    .nil .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (8928571428571428571428571428) (Tr.node (-5154639175257731958762886597) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (5681818181818181818181818181) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `37578987334189870104175792030`. -/
def branch389 : Tr ℤ :=
  (Tr.node (37578987334189870104175792030) (Tr.node (-60848180088948340221684873643) (Tr.node
    (-40376984126984126984126984129) (Tr.node (30009920634920634920634920635) branch377
    branch221) (Tr.node (0) branch378 branch379)) (Tr.node (0) (Tr.node
    (-31084656084656084656084656087) branch380 branch222) (Tr.node (0) branch381 branch382)))
    (Tr.node (0) (Tr.node (-50342871066555277081592871070) (Tr.node
    (-29761904761904761904761904763) branch383 branch305) (Tr.node (0) branch384 branch385))
    (Tr.node (0) (Tr.node (0) branch386 branch229) (Tr.node (0) branch387 branch388))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-635090160098713146789569869605187563087015691938800861676`. -/
def branch390 : Tr ℤ :=
  (Tr.node (-635090160098713146789569869605187563087015691938800861676) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch391 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) .nil .nil) (Tr.node (0)
    branch390 .nil)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) .nil .nil) (Tr.node (0)
    branch310 .nil))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) .nil .nil) (Tr.node (0) branch13
    .nil)) (Tr.node (0) (Tr.node (-2752845016995371534470705548375000000000000000000000000000)
    .nil .nil) (Tr.node (0) branch233 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1015758731438617023129226243322334430271383610098574437632`. -/
def branch392 : Tr ℤ :=
  (Tr.node (1015758731438617023129226243322334430271383610098574437632) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-425789873341898701041757920300000000000000000000000000000`. -/
def branch393 : Tr ℤ :=
  (Tr.node (-425789873341898701041757920300000000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch394 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) .nil .nil) (Tr.node (0)
    branch392 .nil)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) .nil .nil) (Tr.node (0)
    branch312 .nil))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) .nil .nil) (Tr.node (0)
    branch313 .nil)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch393 .nil) (Tr.node (0)
    branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088113652010143608433762282602016543326620469253008329546`. -/
def branch395 : Tr ℤ :=
  (Tr.node (1088113652010143608433762282602016543326620469253008329546) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch396 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) .nil .nil) (Tr.node (0)
    branch395 .nil)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) .nil .nil) (Tr.node (0)
    branch315 .nil))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch236 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655231820145678352628612327467810151318765498070472100580`. -/
def branch397 : Tr ℤ :=
  (Tr.node (-655231820145678352628612327467810151318765498070472100580) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1460583828706775121739205842025570254010385439827738445152`. -/
def branch398 : Tr ℤ :=
  (Tr.node (-1460583828706775121739205842025570254010385439827738445152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch399 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) .nil .nil) (Tr.node (0)
    branch397 .nil)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) .nil .nil) (Tr.node (0)
    branch13 .nil))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch317 .nil)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch398 .nil) (Tr.node (0)
    branch238 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch400 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) .nil .nil) (Tr.node (0)
    branch319 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) .nil .nil) (Tr.node (0)
    branch320 .nil)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) .nil .nil) (Tr.node (0)
    branch240 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-586981409423686771219995098000942765278075762102705505924`. -/
def branch401 : Tr ℤ :=
  (Tr.node (-586981409423686771219995098000942765278075762102705505924) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-481105983683787076860871687628657078399298059990680508000`. -/
def branch402 : Tr ℤ :=
  (Tr.node (-481105983683787076860871687628657078399298059990680508000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch403 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch401 .nil)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) .nil .nil) (Tr.node (0)
    branch242 .nil))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) .nil .nil) (Tr.node (0)
    branch322 .nil)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch402 .nil) (Tr.node (0)
    branch243 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1082829372241006940772128074983330499123943976843215382144`. -/
def branch404 : Tr ℤ :=
  (Tr.node (1082829372241006940772128074983330499123943976843215382144) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch405 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch404 .nil)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) .nil .nil) (Tr.node (0)
    branch13 .nil))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) .nil .nil) (Tr.node (0)
    branch245 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1146181484642097595555904365041610962457264384711055301564`. -/
def branch406 : Tr ℤ :=
  (Tr.node (1146181484642097595555904365041610962457264384711055301564) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-574848680784980708850158496318057952468267531607827854682`. -/
def branch407 : Tr ℤ :=
  (Tr.node (-574848680784980708850158496318057952468267531607827854682) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch408 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) .nil .nil)
    (Tr.node (0) branch406 .nil)) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch247
    .nil))) (Tr.node (0) (Tr.node (17712466931216931216931216931049933862433862433862433862432)
    (Tr.node (-2393161735070187755166670332015886993864003853058897827228) .nil .nil) (Tr.node
    (0) branch325 .nil)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch407 .nil) (Tr.node (0)
    branch248 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch410 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))
    (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node (0) branch13 .nil)
    (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch411 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch391 branch394) (Tr.node
    (0) branch396 branch399)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch400 branch403) (Tr.node
    (0) branch405 branch408))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch409 branch410)
    (Tr.node (0) branch409 branch410)) (Tr.node (0) (Tr.node (0) branch409 branch410) (Tr.node
    (0) branch410 branch410))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719823818312398684546233357799827293913273220573645752041932`. -/
def branch412 : Tr ℤ :=
  (Tr.node (719823818312398684546233357799827293913273220573645752041932) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch413 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) .nil .nil) (Tr.node (0)
    branch412 .nil)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) (Tr.node (0)
    branch329 .nil))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) (Tr.node (0)
    branch330 .nil)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node (0)
    branch253 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723276395888409460879397167782697617217559508457508391587518`. -/
def branch414 : Tr ℤ :=
  (Tr.node (723276395888409460879397167782697617217559508457508391587518) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `729237402669605885620724713524380591051708323529505592633068`. -/
def branch415 : Tr ℤ :=
  (Tr.node (729237402669605885620724713524380591051708323529505592633068) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) (Tr.node (0)
    branch414 .nil)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) .nil .nil) (Tr.node (0)
    branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719290766695716877457005309452852787440514367958983262009124`. -/
def branch417 : Tr ℤ :=
  (Tr.node (719290766695716877457005309452852787440514367958983262009124) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch418 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) .nil .nil) (Tr.node (0)
    branch417 .nil)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) .nil .nil) (Tr.node (0)
    branch335 .nil))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) .nil .nil) (Tr.node (0)
    branch336 .nil)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) .nil .nil) (Tr.node (0)
    branch257 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721513201667628216934139151007384069523971250911365998889370`. -/
def branch419 : Tr ℤ :=
  (Tr.node (721513201667628216934139151007384069523971250911365998889370) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720043030766511172449567322215542674143422929091473162664830`. -/
def branch420 : Tr ℤ :=
  (Tr.node (720043030766511172449567322215542674143422929091473162664830) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) .nil .nil) (Tr.node (0)
    branch419 .nil)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) .nil .nil) (Tr.node (0)
    branch259 .nil))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) (Tr.node (0)
    branch338 .nil)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch420 .nil) (Tr.node (0)
    branch260 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715223306378256559996687849135401067863794791239406542432404`. -/
def branch422 : Tr ℤ :=
  (Tr.node (715223306378256559996687849135401067863794791239406542432404) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch423 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) .nil .nil) (Tr.node (0)
    branch422 .nil)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) .nil .nil) (Tr.node (0)
    branch340 .nil))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) (Tr.node (0)
    branch341 .nil)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) .nil .nil) (Tr.node (0)
    branch262 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726451082136657568836952305080653844990737374044290917692838`. -/
def branch424 : Tr ℤ :=
  (Tr.node (726451082136657568836952305080653844990737374044290917692838) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724638066914807080804178531746188128740150534584781974542616`. -/
def branch425 : Tr ℤ :=
  (Tr.node (724638066914807080804178531746188128740150534584781974542616) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch426 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) .nil .nil) (Tr.node (0)
    branch424 .nil)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) .nil .nil) (Tr.node (0)
    branch264 .nil))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) .nil .nil) (Tr.node (0)
    branch343 .nil)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch425 .nil) (Tr.node (0)
    branch265 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720835777000360102266645847597455203175149437216125862428128`. -/
def branch427 : Tr ℤ :=
  (Tr.node (720835777000360102266645847597455203175149437216125862428128) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch428 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) .nil .nil) (Tr.node (0)
    branch427 .nil)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) .nil .nil) (Tr.node (0)
    branch345 .nil))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) .nil .nil) (Tr.node (0)
    branch346 .nil)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) .nil .nil) (Tr.node (0)
    branch267 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716581841309002945566097372273399365708809569482062169313973`. -/
def branch429 : Tr ℤ :=
  (Tr.node (716581841309002945566097372273399365708809569482062169313973) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724430316781872771194896152671384883629198735425457613306420`. -/
def branch430 : Tr ℤ :=
  (Tr.node (724430316781872771194896152671384883629198735425457613306420) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) (Tr.node (0)
    branch429 .nil)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) .nil .nil) (Tr.node (0)
    branch269 .nil))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) (Tr.node (0)
    branch348 .nil)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch430 .nil) (Tr.node (0)
    branch270 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch432 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) (Tr.node (0)
    branch414 .nil)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) .nil .nil) (Tr.node (0)
    branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) (Tr.node (0)
    branch330 .nil)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) .nil .nil) (Tr.node (0)
    branch253 .nil))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) .nil .nil) (Tr.node (0)
    branch329 .nil)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch412 .nil) (Tr.node (0)
    branch273 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch413 branch416) (Tr.node
    (0) branch418 branch421)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch423 branch426) (Tr.node
    (0) branch428 branch431))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch423 branch426) (Tr.node
    (0) branch428 branch431)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch418 branch421) (Tr.node
    (0) branch432 branch433))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `533774137122242177786298348108684750544011650534089599243988`. -/
def branch435 : Tr ℤ :=
  (Tr.node (533774137122242177786298348108684750544011650534089599243988) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch436 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) .nil .nil) (Tr.node (0)
    branch435 .nil)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) (Tr.node (0)
    branch353 .nil))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) (Tr.node (0)
    branch354 .nil)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch276 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-96709504714026416012284364294779414228229477367655538176902`. -/
def branch437 : Tr ℤ :=
  (Tr.node (-96709504714026416012284364294779414228229477367655538176902) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1320249230910000894417597574610153770458668762920467689616440`. -/
def branch438 : Tr ℤ :=
  (Tr.node (-1320249230910000894417597574610153770458668762920467689616440) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) (Tr.node (0)
    branch437 .nil)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) .nil .nil) (Tr.node (0)
    branch356 .nil))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) .nil .nil) (Tr.node (0)
    branch357 .nil)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 .nil) (Tr.node (0)
    branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `643721916543387966749490503015718925994391653373778634663872`. -/
def branch440 : Tr ℤ :=
  (Tr.node (643721916543387966749490503015718925994391653373778634663872) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch441 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) .nil .nil) (Tr.node (0)
    branch440 .nil)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) .nil .nil) (Tr.node (0)
    branch359 .nil))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) .nil .nil) (Tr.node (0)
    branch360 .nil)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) .nil .nil) (Tr.node (0)
    branch280 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `216079276750882522164306397441060262764889407310552487977446`. -/
def branch442 : Tr ℤ :=
  (Tr.node (216079276750882522164306397441060262764889407310552487977446) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `500240705509255209933500876787300785096669519261368250307560`. -/
def branch443 : Tr ℤ :=
  (Tr.node (500240705509255209933500876787300785096669519261368250307560) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) .nil .nil) (Tr.node (0)
    branch442 .nil)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) .nil .nil) (Tr.node (0)
    branch282 .nil))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) (Tr.node (0)
    branch362 .nil)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch443 .nil) (Tr.node (0)
    branch283 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412471916543387966749490503014093925994391653373778634663872`. -/
def branch445 : Tr ℤ :=
  (Tr.node (1412471916543387966749490503014093925994391653373778634663872) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch446 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) .nil .nil) (Tr.node (0)
    branch445 .nil)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) .nil .nil) (Tr.node (0)
    branch364 .nil))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) (Tr.node (0)
    branch365 .nil)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch285 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-677677088143430172244874489820769096719778879748857815450310`. -/
def branch447 : Tr ℤ :=
  (Tr.node (-677677088143430172244874489820769096719778879748857815450310) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-404981415705038735924907400749853770458668762920467689616440`. -/
def branch448 : Tr ℤ :=
  (Tr.node (-404981415705038735924907400749853770458668762920467689616440) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) .nil .nil) (Tr.node (0)
    branch447 .nil)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) .nil .nil) (Tr.node (0)
    branch287 .nil))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) .nil .nil) (Tr.node (0)
    branch367 .nil)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch448 .nil) (Tr.node (0)
    branch288 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `354804989575104927346709869975067183617633702288112356310160`. -/
def branch450 : Tr ℤ :=
  (Tr.node (354804989575104927346709869975067183617633702288112356310160) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch451 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) .nil .nil) (Tr.node (0)
    branch450 .nil)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) .nil .nil) (Tr.node (0)
    branch369 .nil))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) .nil .nil) (Tr.node (0)
    branch370 .nil)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) .nil .nil) (Tr.node (0)
    branch290 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098792780944806097043784790824322245678830383155937981973626`. -/
def branch452 : Tr ℤ :=
  (Tr.node (1098792780944806097043784790824322245678830383155937981973626) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-355280067486256545405621062101930064629612715865599624802386`. -/
def branch453 : Tr ℤ :=
  (Tr.node (-355280067486256545405621062101930064629612715865599624802386) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch454 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) .nil .nil) (Tr.node (0)
    branch452 .nil)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch292 .nil))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) .nil .nil) (Tr.node (0)
    branch372 .nil)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch453 .nil) (Tr.node (0)
    branch293 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch455 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) (Tr.node (0)
    branch437 .nil)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) .nil .nil) (Tr.node (0)
    branch356 .nil))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) .nil .nil) (Tr.node (0)
    branch357 .nil)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 .nil) (Tr.node (0)
    branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch456 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) (Tr.node (0)
    branch354 .nil)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) .nil .nil) (Tr.node (0)
    branch276 .nil))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) .nil .nil) (Tr.node (0)
    branch353 .nil)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch435 .nil) (Tr.node (0)
    branch296 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch457 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch436 branch439) (Tr.node
    (0) branch441 branch444)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch446 branch449) (Tr.node
    (0) branch451 branch454))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch446 branch449) (Tr.node
    (0) branch451 branch454)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch441 branch444) (Tr.node
    (0) branch455 branch456))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-14322916666666666666666666667`. -/
def branch458 : Tr ℤ :=
  (Tr.node (-14322916666666666666666666667) (Tr.node (0) (Tr.node (-7812500000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-5208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (8333333333333333333333333333) (Tr.node (-4464285714285714285714285714) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-19097222222222222222222222223`. -/
def branch459 : Tr ℤ :=
  (Tr.node (-19097222222222222222222222223) (Tr.node (10416666666666666666666666666) (Tr.node
    (6944444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (4032258064516129032258064516) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (8333333333333333333333333333) (Tr.node (3787878787878787878787878787) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-6578947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch460 : Tr ℤ :=
  (Tr.node (0) (Tr.node (14880952380952380952380952381) (Tr.node (-9615384615384615384615384615)
    .nil .nil) (Tr.node (0) (Tr.node (-5952380952380952380952380952) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-10416666666666666666666666666) (Tr.node (-5000000000000000000000000000) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch461 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-12500000000000000000000000000) (Tr.node (5952380952380952380952380952)
    .nil .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (8928571428571428571428571428) (Tr.node (3378378378378378378378378378) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-13257575757575757575757575759) (Tr.node (-9259259259259259259259259259)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-7142857142857142857142857142) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-18750000000000000000000000001`. -/
def branch463 : Tr ℤ :=
  (Tr.node (-18750000000000000000000000001) (Tr.node (13888888888888888888888888888) (Tr.node
    (6944444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-11904761904761904761904761904) (Tr.node (-4716981132075471698113207547) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch464 : Tr ℤ :=
  (Tr.node (0) (Tr.node (15625000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (-6097560975609756097560975609) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-11029411764705882352941176471) (Tr.node (-2976190476190476190476190476) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-7575757575757575757575757575) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-15277777777777777777777777779`. -/
def branch465 : Tr ℤ :=
  (Tr.node (-15277777777777777777777777779) (Tr.node (-12096774193548387096774193548) .nil .nil)
    (Tr.node (0) (Tr.node (7812500000000000000000000000) (Tr.node (3968253968253968253968253968)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-6329113924050632911392405063) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch466 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-9090909090909090909090909090) .nil .nil) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (10416666666666666666666666666) (Tr.node (3968253968253968253968253968) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `26041666666666666666666666667`. -/
def branch467 : Tr ℤ :=
  (Tr.node (26041666666666666666666666667) (Tr.node (-13888888888888888888888888889) .nil
    (Tr.node (0) (Tr.node (-5494505494505494505494505494) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (9259259259259259259259259259) (Tr.node (3472222222222222222222222222) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-6666666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch468 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12500000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (4385964912280701754385964912) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-11111111111111111111111111111) (Tr.node (3906250000000000000000000000) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch469 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-13888888888888888888888888889) (Tr.node (-5208333333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-10135135135135135135135135135) (Tr.node
    (3676470588235294117647058823) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-7246376811594202898550724637) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-16865079365079365079365079367`. -/
def branch470 : Tr ℤ :=
  (Tr.node (-16865079365079365079365079367) (Tr.node (0) (Tr.node (-8771929824561403508771929824)
    .nil .nil) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (5555555555555555555555555555) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `62888761734384636558653678247`. -/
def branch471 : Tr ℤ :=
  (Tr.node (62888761734384636558653678247) (Tr.node (-50321108900112445503437214220) (Tr.node
    (-32304067460317460317460317463) (Tr.node (30009920634920634920634920635) branch458
    branch221) (Tr.node (0) branch459 branch460)) (Tr.node (0) (Tr.node
    (-26917989417989417989417989421) branch461 branch462) (Tr.node (0) branch463 branch464)))
    (Tr.node (0) (Tr.node (-42586738310422520948836738315) (Tr.node
    (-25793650793650793650793650795) branch465 branch466) (Tr.node (0) branch467 branch385))
    (Tr.node (0) (Tr.node (0) branch468 branch469) (Tr.node (0) branch470 branch388))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-601366495077413846824713963899012544315045513803218306308`. -/
def branch472 : Tr ℤ :=
  (Tr.node (-601366495077413846824713963899012544315045513803218306308) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch473 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) .nil .nil) (Tr.node (0)
    branch390 .nil)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch472 .nil) (Tr.node (0)
    branch310 .nil))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) .nil .nil) (Tr.node (0) branch13
    .nil)) (Tr.node (0) (Tr.node (-2752845016995371534470705548375000000000000000000000000000)
    branch13 .nil) (Tr.node (0) branch233 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `876760287559962656177299427645076461770937148615351381224`. -/
def branch474 : Tr ℤ :=
  (Tr.node (876760287559962656177299427645076461770937148615351381224) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch475 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) .nil .nil) (Tr.node (0)
    branch392 .nil)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch474 .nil) (Tr.node (0)
    branch312 .nil))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) .nil .nil) (Tr.node (0)
    branch313 .nil)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch393 .nil) (Tr.node (0)
    branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `859590647932718524373989443998320442026130119864707776856`. -/
def branch476 : Tr ℤ :=
  (Tr.node (859590647932718524373989443998320442026130119864707776856) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `842307387448781130419952328423564151341528352466140960764`. -/
def branch477 : Tr ℤ :=
  (Tr.node (842307387448781130419952328423564151341528352466140960764) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch478 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) .nil .nil) (Tr.node (0)
    branch395 .nil)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch476 .nil) (Tr.node (0)
    branch315 .nil))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node (0) branch477 .nil) (Tr.node (0) branch236 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-505255143622759111406834322179924022376750483310108681382`. -/
def branch479 : Tr ℤ :=
  (Tr.node (-505255143622759111406834322179924022376750483310108681382) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch480 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) .nil .nil) (Tr.node (0)
    branch397 .nil)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch479 .nil) (Tr.node (0)
    branch13 .nil))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch317 .nil)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch398 .nil) (Tr.node (0)
    branch238 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `904603425203606966892817048283375222056810423960129550176`. -/
def branch481 : Tr ℤ :=
  (Tr.node (904603425203606966892817048283375222056810423960129550176) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `901763004069761627880472471735937961390328906609300555456`. -/
def branch482 : Tr ℤ :=
  (Tr.node (901763004069761627880472471735937961390328906609300555456) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch483 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch481 .nil) (Tr.node (0)
    branch319 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) .nil .nil) (Tr.node (0)
    branch320 .nil)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch482 .nil) (Tr.node (0)
    branch240 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `832643489455131452110680099349488594452649364842694251416`. -/
def branch484 : Tr ℤ :=
  (Tr.node (832643489455131452110680099349488594452649364842694251416) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) .nil .nil)
    (Tr.node (0) branch401 .nil)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch484 .nil) (Tr.node (0)
    branch242 .nil))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) .nil .nil) (Tr.node (0)
    branch322 .nil)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch402 .nil) (Tr.node (0)
    branch243 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863591009601735399969908716757812500000000000000000000000`. -/
def branch486 : Tr ℤ :=
  (Tr.node (863591009601735399969908716757812500000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `831860660118230785268006624637565006119445355156701163682`. -/
def branch487 : Tr ℤ :=
  (Tr.node (831860660118230785268006624637565006119445355156701163682) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch488 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) .nil .nil) (Tr.node (0) branch404 .nil)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch486 .nil) (Tr.node (0)
    branch13 .nil))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) .nil .nil) (Tr.node (0)
    branch13 .nil)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch487 .nil) (Tr.node (0)
    branch245 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861597510905571253876742451870477731588441932713054541012`. -/
def branch489 : Tr ℤ :=
  (Tr.node (861597510905571253876742451870477731588441932713054541012) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) .nil .nil)
    (Tr.node (0) branch406 .nil)) (Tr.node (0) (Tr.node (0) branch489 .nil) (Tr.node (0)
    branch247 .nil))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch13 .nil) (Tr.node (0)
    branch325 .nil)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch407 .nil) (Tr.node (0)
    branch248 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch491 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))
    (Tr.node (0) (Tr.node (0) branch13 .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node
    (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node (0) branch13
    .nil) (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch492 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) branch13 .nil))
    (Tr.node (0) (Tr.node (0) branch13 .nil) (Tr.node (0) branch13 .nil))) (Tr.node (0) (Tr.node
    (0) (Tr.node (0) branch13 .nil) (Tr.node (0) branch13 .nil)) (Tr.node (0) (Tr.node (0)
    branch13 .nil) (Tr.node (0) branch13 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch493 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch473 branch475) (Tr.node
    (0) branch478 branch480)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch483 branch485) (Tr.node
    (0) branch488 branch490))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch491 branch491)
    (Tr.node (0) branch491 branch491)) (Tr.node (0) (Tr.node (0) branch491 branch491) (Tr.node
    (0) branch491 branch492))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718052099435955493674227670298336483974893793298773070117729`. -/
def branch494 : Tr ℤ :=
  (Tr.node (718052099435955493674227670298336483974893793298773070117729) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719600711885943228277981458113708670933037313931500197864261`. -/
def branch495 : Tr ℤ :=
  (Tr.node (719600711885943228277981458113708670933037313931500197864261) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch496 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) .nil .nil) (Tr.node (0)
    branch412 .nil)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 .nil) (Tr.node (0)
    branch329 .nil))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) (Tr.node (0)
    branch330 .nil)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 .nil) (Tr.node (0)
    branch253 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718266927079130689407260488941175732893192770954611304080862`. -/
def branch497 : Tr ℤ :=
  (Tr.node (718266927079130689407260488941175732893192770954611304080862) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch498 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) (Tr.node (0)
    branch414 .nil)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 .nil) (Tr.node (0)
    branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714841684150220451671768083925569265161328337830027156602454`. -/
def branch499 : Tr ℤ :=
  (Tr.node (714841684150220451671768083925569265161328337830027156602454) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724849771744799294734629818734128795893876047888812633960248`. -/
def branch500 : Tr ℤ :=
  (Tr.node (724849771744799294734629818734128795893876047888812633960248) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch501 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) .nil .nil) (Tr.node (0)
    branch417 .nil)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch499 .nil) (Tr.node (0)
    branch335 .nil))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) .nil .nil) (Tr.node (0)
    branch336 .nil)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch500 .nil) (Tr.node (0)
    branch257 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722827134271597403266745616877881289869225681596791133121483`. -/
def branch502 : Tr ℤ :=
  (Tr.node (722827134271597403266745616877881289869225681596791133121483) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch503 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) .nil .nil) (Tr.node (0)
    branch419 .nil)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch502 .nil) (Tr.node (0)
    branch259 .nil))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) .nil .nil) (Tr.node (0)
    branch338 .nil)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch420 .nil) (Tr.node (0)
    branch260 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714169160998297481512083774396764644501271619081634584388163`. -/
def branch504 : Tr ℤ :=
  (Tr.node (714169160998297481512083774396764644501271619081634584388163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722647350556293152801827709800788891180441490343907938530775`. -/
def branch505 : Tr ℤ :=
  (Tr.node (722647350556293152801827709800788891180441490343907938530775) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch506 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) .nil .nil) (Tr.node (0)
    branch422 .nil)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch504 .nil) (Tr.node (0)
    branch340 .nil))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) .nil .nil) (Tr.node (0)
    branch341 .nil)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch505 .nil) (Tr.node (0)
    branch262 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720135512361273701594816907176240629832154108467279181914324`. -/
def branch507 : Tr ℤ :=
  (Tr.node (720135512361273701594816907176240629832154108467279181914324) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) .nil .nil) (Tr.node (0)
    branch424 .nil)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch507 .nil) (Tr.node (0)
    branch264 .nil))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) .nil .nil) (Tr.node (0)
    branch343 .nil)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch425 .nil) (Tr.node (0)
    branch265 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717285114268602222188548516303213787328676641922353239564732`. -/
def branch509 : Tr ℤ :=
  (Tr.node (717285114268602222188548516303213787328676641922353239564732) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726293576120063261538632677675811311511606899446164826463138`. -/
def branch510 : Tr ℤ :=
  (Tr.node (726293576120063261538632677675811311511606899446164826463138) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch511 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) .nil .nil) (Tr.node (0)
    branch427 .nil)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch509 .nil) (Tr.node (0)
    branch345 .nil))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) .nil .nil) (Tr.node (0)
    branch346 .nil)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch510 .nil) (Tr.node (0)
    branch267 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718593052922329167117488944091056474555109541084840578295756`. -/
def branch512 : Tr ℤ :=
  (Tr.node (718593052922329167117488944091056474555109541084840578295756) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714275644409500467219201215271844685033094851499831271175929`. -/
def branch513 : Tr ℤ :=
  (Tr.node (714275644409500467219201215271844685033094851499831271175929) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch514 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) (Tr.node (0)
    branch429 .nil)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch512 .nil) (Tr.node (0)
    branch269 .nil))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch513 .nil) (Tr.node (0)
    branch348 .nil)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch430 .nil) (Tr.node (0)
    branch270 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch515 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) .nil .nil) (Tr.node (0)
    branch429 .nil)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch512 .nil) (Tr.node (0)
    branch269 .nil))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) .nil .nil) (Tr.node (0)
    branch348 .nil)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch430 .nil) (Tr.node (0)
    branch270 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch516 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) .nil .nil) (Tr.node (0)
    branch414 .nil)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 .nil) (Tr.node (0)
    branch332 .nil))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) .nil .nil) (Tr.node (0)
    branch333 .nil)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 .nil) (Tr.node (0)
    branch255 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch517 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) .nil .nil) (Tr.node (0)
    branch330 .nil)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 .nil) (Tr.node (0)
    branch253 .nil))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 .nil) (Tr.node (0)
    branch329 .nil)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch412 .nil) (Tr.node (0)
    branch273 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch496 branch498) (Tr.node
    (0) branch501 branch503)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch506 branch508) (Tr.node
    (0) branch511 branch514))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch506 branch508) (Tr.node
    (0) branch511 branch515)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch501 branch503) (Tr.node
    (0) branch516 branch517))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `969870524179807134218867359333988091853229265979607342947732`. -/
def branch519 : Tr ℤ :=
  (Tr.node (969870524179807134218867359333988091853229265979607342947732) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `646702742132845279956088426674108144967829158047386269636212`. -/
def branch520 : Tr ℤ :=
  (Tr.node (646702742132845279956088426674108144967829158047386269636212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch521 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) .nil .nil) (Tr.node (0)
    branch435 .nil)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 .nil) (Tr.node (0)
    branch353 .nil))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) .nil .nil) (Tr.node (0)
    branch354 .nil)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 .nil) (Tr.node (0)
    branch276 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `938973603392282311451310986376794586449160676787319032544114`. -/
def branch522 : Tr ℤ :=
  (Tr.node (938973603392282311451310986376794586449160676787319032544114) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch523 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) .nil .nil) (Tr.node (0)
    branch437 .nil)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 .nil) (Tr.node (0)
    branch356 .nil))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) .nil .nil) (Tr.node (0)
    branch357 .nil)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 .nil) (Tr.node (0)
    branch278 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1687138179202567441086723739518687128598439273006731201282886`. -/
def branch524 : Tr ℤ :=
  (Tr.node (1687138179202567441086723739518687128598439273006731201282886) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-435447806273348192704518003886177912498919656026478611373954`. -/
def branch525 : Tr ℤ :=
  (Tr.node (-435447806273348192704518003886177912498919656026478611373954) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch526 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) .nil .nil) (Tr.node (0)
    branch440 .nil)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch524 .nil) (Tr.node (0)
    branch359 .nil))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) .nil .nil) (Tr.node (0)
    branch360 .nil)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch525 .nil) (Tr.node (0)
    branch280 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-36087699167413764994134100611618843323771965022320308774810`. -/
def branch527 : Tr ℤ :=
  (Tr.node (-36087699167413764994134100611618843323771965022320308774810) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch528 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) .nil .nil) (Tr.node (0)
    branch442 .nil)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch527 .nil) (Tr.node (0)
    branch282 .nil))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) .nil .nil) (Tr.node (0)
    branch362 .nil)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch443 .nil) (Tr.node (0)
    branch283 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1835765795777543846376956145384508294470974116401489660641048`. -/
def branch529 : Tr ℤ :=
  (Tr.node (1835765795777543846376956145384508294470974116401489660641048) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16048537370410903519914327448502553755164640678983951667996`. -/
def branch530 : Tr ℤ :=
  (Tr.node (16048537370410903519914327448502553755164640678983951667996) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch531 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) .nil .nil) (Tr.node (0)
    branch445 .nil)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch529 .nil) (Tr.node (0)
    branch364 .nil))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) .nil .nil) (Tr.node (0)
    branch365 .nil)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch530 .nil) (Tr.node (0)
    branch285 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `537227767731534691126681065837841744572473111563725298349902`. -/
def branch532 : Tr ℤ :=
  (Tr.node (537227767731534691126681065837841744572473111563725298349902) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch533 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) .nil .nil) (Tr.node (0)
    branch447 .nil)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch532 .nil) (Tr.node (0)
    branch287 .nil))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) .nil .nil) (Tr.node (0)
    branch367 .nil)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch448 .nil) (Tr.node (0)
    branch288 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152026983276959697911809048814536773949160676787319032544114`. -/
def branch534 : Tr ℤ :=
  (Tr.node (1152026983276959697911809048814536773949160676787319032544114) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-728540094451933453917098369047728582898282522168973689460514`. -/
def branch535 : Tr ℤ :=
  (Tr.node (-728540094451933453917098369047728582898282522168973689460514) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch536 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) .nil .nil) (Tr.node (0)
    branch450 .nil)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch534 .nil) (Tr.node (0)
    branch369 .nil))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) .nil .nil) (Tr.node (0)
    branch370 .nil)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch535 .nil) (Tr.node (0)
    branch290 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `857303465528184062499023857408417187954733682999246759453588`. -/
def branch537 : Tr ℤ :=
  (Tr.node (857303465528184062499023857408417187954733682999246759453588) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1819572905132188086599819740294642853757991170741512104852512`. -/
def branch538 : Tr ℤ :=
  (Tr.node (1819572905132188086599819740294642853757991170741512104852512) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch539 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) .nil .nil) (Tr.node (0)
    branch452 .nil)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch537 .nil) (Tr.node (0)
    branch292 .nil))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch538 .nil) (Tr.node (0)
    branch372 .nil)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch453 .nil) (Tr.node (0)
    branch293 .nil))))

end TernaryGoldbach.MinorArcs.SmallG2
