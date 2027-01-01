/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock111.B0000
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block111Matrix

/-! Check gluing witnesses and assemble the verified table for block 111. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block111.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block111.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111



open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- Consecutive entries of representatives, part 0. -/
def representativesChunk0 : Array (Representative block root flagsPresent) := #[
  Representatives0000.representative0, Representatives0000.representative1,
    Representatives0000.representative2, Representatives0000.representative3,
    Representatives0000.representative4, Representatives0000.representative5,
    Representatives0000.representative6, Representatives0000.representative7,
    Representatives0000.representative8, Representatives0000.representative9,
    Representatives0000.representative10, Representatives0000.representative11,
    Representatives0000.representative12, Representatives0000.representative13,
    Representatives0000.representative14, Representatives0000.representative15,
    Representatives0000.representative16, Representatives0000.representative17,
    Representatives0000.representative18, Representatives0000.representative19,
    Representatives0000.representative20, Representatives0000.representative21,
    Representatives0000.representative22, Representatives0000.representative23,
    Representatives0000.representative24, Representatives0000.representative25,
    Representatives0000.representative26, Representatives0000.representative27,
    Representatives0000.representative28, Representatives0000.representative29,
    Representatives0000.representative30, Representatives0000.representative31,
    Representatives0032.representative32, Representatives0032.representative33,
    Representatives0032.representative34, Representatives0032.representative35,
    Representatives0032.representative36, Representatives0032.representative37,
    Representatives0032.representative38, Representatives0032.representative39,
    Representatives0032.representative40, Representatives0032.representative41,
    Representatives0032.representative42, Representatives0032.representative43,
    Representatives0032.representative44, Representatives0032.representative45,
    Representatives0032.representative46, Representatives0032.representative47,
    Representatives0032.representative48, Representatives0032.representative49,
    Representatives0032.representative50, Representatives0032.representative51,
    Representatives0032.representative52, Representatives0032.representative53,
    Representatives0032.representative54, Representatives0032.representative55,
    Representatives0032.representative56, Representatives0032.representative57,
    Representatives0032.representative58, Representatives0032.representative59,
    Representatives0032.representative60, Representatives0032.representative61,
    Representatives0032.representative62, Representatives0032.representative63,
    Representatives0064.representative64, Representatives0064.representative65,
    Representatives0064.representative66, Representatives0064.representative67,
    Representatives0064.representative68, Representatives0064.representative69,
    Representatives0064.representative70, Representatives0064.representative71,
    Representatives0064.representative72, Representatives0064.representative73,
    Representatives0064.representative74, Representatives0064.representative75,
    Representatives0064.representative76, Representatives0064.representative77,
    Representatives0064.representative78, Representatives0064.representative79,
    Representatives0064.representative80, Representatives0064.representative81,
    Representatives0064.representative82, Representatives0064.representative83,
    Representatives0064.representative84, Representatives0064.representative85,
    Representatives0064.representative86, Representatives0064.representative87,
    Representatives0064.representative88, Representatives0064.representative89,
    Representatives0064.representative90, Representatives0064.representative91,
    Representatives0064.representative92, Representatives0064.representative93,
    Representatives0064.representative94, Representatives0064.representative95,
    Representatives0096.representative96, Representatives0096.representative97,
    Representatives0096.representative98, Representatives0096.representative99,
    Representatives0096.representative100, Representatives0096.representative101,
    Representatives0096.representative102, Representatives0096.representative103,
    Representatives0096.representative104, Representatives0096.representative105,
    Representatives0096.representative106, Representatives0096.representative107,
    Representatives0096.representative108, Representatives0096.representative109,
    Representatives0096.representative110, Representatives0096.representative111,
    Representatives0096.representative112, Representatives0096.representative113,
    Representatives0096.representative114, Representatives0096.representative115,
    Representatives0096.representative116, Representatives0096.representative117,
    Representatives0096.representative118, Representatives0096.representative119,
    Representatives0096.representative120, Representatives0096.representative121,
    Representatives0096.representative122, Representatives0096.representative123,
    Representatives0096.representative124, Representatives0096.representative125,
    Representatives0096.representative126, Representatives0096.representative127,
    Representatives0128.representative128, Representatives0128.representative129,
    Representatives0128.representative130, Representatives0128.representative131,
    Representatives0128.representative132, Representatives0128.representative133,
    Representatives0128.representative134, Representatives0128.representative135,
    Representatives0128.representative136, Representatives0128.representative137,
    Representatives0128.representative138, Representatives0128.representative139,
    Representatives0128.representative140, Representatives0128.representative141,
    Representatives0128.representative142, Representatives0128.representative143,
    Representatives0128.representative144, Representatives0128.representative145,
    Representatives0128.representative146, Representatives0128.representative147,
    Representatives0128.representative148, Representatives0128.representative149,
    Representatives0128.representative150, Representatives0128.representative151,
    Representatives0128.representative152, Representatives0128.representative153,
    Representatives0128.representative154, Representatives0128.representative155,
    Representatives0128.representative156, Representatives0128.representative157,
    Representatives0128.representative158, Representatives0128.representative159,
    Representatives0160.representative160, Representatives0160.representative161,
    Representatives0160.representative162, Representatives0160.representative163,
    Representatives0160.representative164, Representatives0160.representative165,
    Representatives0160.representative166, Representatives0160.representative167,
    Representatives0160.representative168, Representatives0160.representative169,
    Representatives0160.representative170, Representatives0160.representative171,
    Representatives0160.representative172, Representatives0160.representative173,
    Representatives0160.representative174, Representatives0160.representative175,
    Representatives0160.representative176, Representatives0160.representative177,
    Representatives0160.representative178, Representatives0160.representative179,
    Representatives0160.representative180, Representatives0160.representative181,
    Representatives0160.representative182, Representatives0160.representative183,
    Representatives0160.representative184, Representatives0160.representative185,
    Representatives0160.representative186, Representatives0160.representative187,
    Representatives0160.representative188, Representatives0160.representative189,
    Representatives0160.representative190, Representatives0160.representative191,
    Representatives0192.representative192, Representatives0192.representative193,
    Representatives0192.representative194, Representatives0192.representative195,
    Representatives0192.representative196, Representatives0192.representative197,
    Representatives0192.representative198, Representatives0192.representative199,
    Representatives0192.representative200, Representatives0192.representative201,
    Representatives0192.representative202, Representatives0192.representative203,
    Representatives0192.representative204, Representatives0192.representative205,
    Representatives0192.representative206, Representatives0192.representative207,
    Representatives0192.representative208, Representatives0192.representative209,
    Representatives0192.representative210, Representatives0192.representative211,
    Representatives0192.representative212, Representatives0192.representative213,
    Representatives0192.representative214, Representatives0192.representative215,
    Representatives0192.representative216, Representatives0192.representative217,
    Representatives0192.representative218, Representatives0192.representative219,
    Representatives0192.representative220, Representatives0192.representative221,
    Representatives0192.representative222, Representatives0192.representative223,
    Representatives0224.representative224, Representatives0224.representative225,
    Representatives0224.representative226, Representatives0224.representative227,
    Representatives0224.representative228, Representatives0224.representative229,
    Representatives0224.representative230, Representatives0224.representative231,
    Representatives0224.representative232, Representatives0224.representative233,
    Representatives0224.representative234, Representatives0224.representative235,
    Representatives0224.representative236, Representatives0224.representative237,
    Representatives0224.representative238, Representatives0224.representative239,
    Representatives0224.representative240, Representatives0224.representative241,
    Representatives0224.representative242, Representatives0224.representative243,
    Representatives0224.representative244, Representatives0224.representative245,
    Representatives0224.representative246, Representatives0224.representative247,
    Representatives0224.representative248, Representatives0224.representative249,
    Representatives0224.representative250, Representatives0224.representative251,
    Representatives0224.representative252, Representatives0224.representative253,
    Representatives0224.representative254, Representatives0224.representative255,
    Representatives0256.representative256, Representatives0256.representative257,
    Representatives0256.representative258, Representatives0256.representative259,
    Representatives0256.representative260, Representatives0256.representative261,
    Representatives0256.representative262, Representatives0256.representative263,
    Representatives0256.representative264, Representatives0256.representative265,
    Representatives0256.representative266, Representatives0256.representative267,
    Representatives0256.representative268, Representatives0256.representative269,
    Representatives0256.representative270, Representatives0256.representative271,
    Representatives0256.representative272, Representatives0256.representative273,
    Representatives0256.representative274, Representatives0256.representative275,
    Representatives0256.representative276, Representatives0256.representative277,
    Representatives0256.representative278, Representatives0256.representative279,
    Representatives0256.representative280, Representatives0256.representative281,
    Representatives0256.representative282, Representatives0256.representative283,
    Representatives0256.representative284, Representatives0256.representative285,
    Representatives0256.representative286, Representatives0256.representative287,
    Representatives0288.representative288, Representatives0288.representative289,
    Representatives0288.representative290, Representatives0288.representative291,
    Representatives0288.representative292, Representatives0288.representative293,
    Representatives0288.representative294, Representatives0288.representative295,
    Representatives0288.representative296, Representatives0288.representative297,
    Representatives0288.representative298, Representatives0288.representative299,
    Representatives0288.representative300, Representatives0288.representative301,
    Representatives0288.representative302, Representatives0288.representative303,
    Representatives0288.representative304, Representatives0288.representative305,
    Representatives0288.representative306, Representatives0288.representative307,
    Representatives0288.representative308, Representatives0288.representative309,
    Representatives0288.representative310, Representatives0288.representative311,
    Representatives0288.representative312, Representatives0288.representative313,
    Representatives0288.representative314, Representatives0288.representative315,
    Representatives0288.representative316, Representatives0288.representative317,
    Representatives0288.representative318, Representatives0288.representative319,
    Representatives0320.representative320, Representatives0320.representative321,
    Representatives0320.representative322, Representatives0320.representative323,
    Representatives0320.representative324, Representatives0320.representative325,
    Representatives0320.representative326, Representatives0320.representative327,
    Representatives0320.representative328, Representatives0320.representative329,
    Representatives0320.representative330, Representatives0320.representative331,
    Representatives0320.representative332, Representatives0320.representative333,
    Representatives0320.representative334, Representatives0320.representative335,
    Representatives0320.representative336, Representatives0320.representative337,
    Representatives0320.representative338, Representatives0320.representative339,
    Representatives0320.representative340, Representatives0320.representative341,
    Representatives0320.representative342, Representatives0320.representative343,
    Representatives0320.representative344, Representatives0320.representative345,
    Representatives0320.representative346, Representatives0320.representative347,
    Representatives0320.representative348, Representatives0320.representative349,
    Representatives0320.representative350, Representatives0320.representative351,
    Representatives0352.representative352, Representatives0352.representative353,
    Representatives0352.representative354, Representatives0352.representative355,
    Representatives0352.representative356, Representatives0352.representative357,
    Representatives0352.representative358, Representatives0352.representative359,
    Representatives0352.representative360, Representatives0352.representative361,
    Representatives0352.representative362, Representatives0352.representative363,
    Representatives0352.representative364, Representatives0352.representative365,
    Representatives0352.representative366, Representatives0352.representative367,
    Representatives0352.representative368, Representatives0352.representative369,
    Representatives0352.representative370, Representatives0352.representative371,
    Representatives0352.representative372, Representatives0352.representative373,
    Representatives0352.representative374, Representatives0352.representative375,
    Representatives0352.representative376, Representatives0352.representative377,
    Representatives0352.representative378, Representatives0352.representative379,
    Representatives0352.representative380, Representatives0352.representative381
]

/-- Consecutive entries of representatives, part 1. -/
def representativesChunk1 : Array (Representative block root flagsPresent) := #[
  Representatives0352.representative382, Representatives0352.representative383,
    Representatives0384.representative384, Representatives0384.representative385,
    Representatives0384.representative386, Representatives0384.representative387,
    Representatives0384.representative388, Representatives0384.representative389,
    Representatives0384.representative390, Representatives0384.representative391,
    Representatives0384.representative392, Representatives0384.representative393,
    Representatives0384.representative394, Representatives0384.representative395,
    Representatives0384.representative396, Representatives0384.representative397,
    Representatives0384.representative398, Representatives0384.representative399,
    Representatives0384.representative400, Representatives0384.representative401,
    Representatives0384.representative402, Representatives0384.representative403,
    Representatives0384.representative404, Representatives0384.representative405,
    Representatives0384.representative406, Representatives0384.representative407,
    Representatives0384.representative408, Representatives0384.representative409,
    Representatives0384.representative410, Representatives0384.representative411,
    Representatives0384.representative412, Representatives0384.representative413,
    Representatives0384.representative414, Representatives0384.representative415,
    Representatives0416.representative416, Representatives0416.representative417,
    Representatives0416.representative418, Representatives0416.representative419,
    Representatives0416.representative420, Representatives0416.representative421,
    Representatives0416.representative422, Representatives0416.representative423,
    Representatives0416.representative424, Representatives0416.representative425,
    Representatives0416.representative426, Representatives0416.representative427,
    Representatives0416.representative428, Representatives0416.representative429,
    Representatives0416.representative430, Representatives0416.representative431,
    Representatives0416.representative432, Representatives0416.representative433,
    Representatives0416.representative434, Representatives0416.representative435,
    Representatives0416.representative436, Representatives0416.representative437,
    Representatives0416.representative438, Representatives0416.representative439,
    Representatives0416.representative440, Representatives0416.representative441,
    Representatives0416.representative442, Representatives0416.representative443,
    Representatives0416.representative444, Representatives0416.representative445,
    Representatives0416.representative446, Representatives0416.representative447,
    Representatives0448.representative448, Representatives0448.representative449,
    Representatives0448.representative450, Representatives0448.representative451,
    Representatives0448.representative452, Representatives0448.representative453,
    Representatives0448.representative454, Representatives0448.representative455,
    Representatives0448.representative456, Representatives0448.representative457,
    Representatives0448.representative458, Representatives0448.representative459,
    Representatives0448.representative460, Representatives0448.representative461,
    Representatives0448.representative462, Representatives0448.representative463,
    Representatives0448.representative464, Representatives0448.representative465,
    Representatives0448.representative466, Representatives0448.representative467,
    Representatives0448.representative468, Representatives0448.representative469,
    Representatives0448.representative470, Representatives0448.representative471,
    Representatives0448.representative472, Representatives0448.representative473,
    Representatives0448.representative474, Representatives0448.representative475,
    Representatives0448.representative476, Representatives0448.representative477,
    Representatives0448.representative478, Representatives0448.representative479,
    Representatives0480.representative480, Representatives0480.representative481,
    Representatives0480.representative482, Representatives0480.representative483,
    Representatives0480.representative484, Representatives0480.representative485,
    Representatives0480.representative486, Representatives0480.representative487,
    Representatives0480.representative488, Representatives0480.representative489,
    Representatives0480.representative490, Representatives0480.representative491,
    Representatives0480.representative492, Representatives0480.representative493,
    Representatives0480.representative494, Representatives0480.representative495,
    Representatives0480.representative496, Representatives0480.representative497,
    Representatives0480.representative498, Representatives0480.representative499,
    Representatives0480.representative500, Representatives0480.representative501,
    Representatives0480.representative502, Representatives0480.representative503,
    Representatives0480.representative504, Representatives0480.representative505,
    Representatives0480.representative506, Representatives0480.representative507,
    Representatives0480.representative508, Representatives0480.representative509,
    Representatives0480.representative510, Representatives0480.representative511,
    Representatives0512.representative512, Representatives0512.representative513,
    Representatives0512.representative514, Representatives0512.representative515,
    Representatives0512.representative516, Representatives0512.representative517,
    Representatives0512.representative518, Representatives0512.representative519,
    Representatives0512.representative520, Representatives0512.representative521,
    Representatives0512.representative522, Representatives0512.representative523,
    Representatives0512.representative524, Representatives0512.representative525,
    Representatives0512.representative526, Representatives0512.representative527,
    Representatives0512.representative528, Representatives0512.representative529,
    Representatives0512.representative530, Representatives0512.representative531,
    Representatives0512.representative532, Representatives0512.representative533,
    Representatives0512.representative534, Representatives0512.representative535,
    Representatives0512.representative536, Representatives0512.representative537,
    Representatives0512.representative538, Representatives0512.representative539,
    Representatives0512.representative540, Representatives0512.representative541,
    Representatives0512.representative542, Representatives0512.representative543,
    Representatives0544.representative544, Representatives0544.representative545,
    Representatives0544.representative546, Representatives0544.representative547,
    Representatives0544.representative548, Representatives0544.representative549,
    Representatives0544.representative550, Representatives0544.representative551,
    Representatives0544.representative552, Representatives0544.representative553,
    Representatives0544.representative554, Representatives0544.representative555,
    Representatives0544.representative556, Representatives0544.representative557,
    Representatives0544.representative558, Representatives0544.representative559,
    Representatives0544.representative560, Representatives0544.representative561,
    Representatives0544.representative562, Representatives0544.representative563,
    Representatives0544.representative564, Representatives0544.representative565,
    Representatives0544.representative566, Representatives0544.representative567,
    Representatives0544.representative568, Representatives0544.representative569,
    Representatives0544.representative570, Representatives0544.representative571,
    Representatives0544.representative572, Representatives0544.representative573,
    Representatives0544.representative574, Representatives0544.representative575,
    Representatives0576.representative576, Representatives0576.representative577,
    Representatives0576.representative578, Representatives0576.representative579,
    Representatives0576.representative580, Representatives0576.representative581,
    Representatives0576.representative582, Representatives0576.representative583,
    Representatives0576.representative584, Representatives0576.representative585,
    Representatives0576.representative586, Representatives0576.representative587,
    Representatives0576.representative588, Representatives0576.representative589,
    Representatives0576.representative590, Representatives0576.representative591,
    Representatives0576.representative592, Representatives0576.representative593,
    Representatives0576.representative594, Representatives0576.representative595,
    Representatives0576.representative596, Representatives0576.representative597,
    Representatives0576.representative598, Representatives0576.representative599,
    Representatives0576.representative600, Representatives0576.representative601,
    Representatives0576.representative602, Representatives0576.representative603,
    Representatives0576.representative604, Representatives0576.representative605,
    Representatives0576.representative606, Representatives0576.representative607,
    Representatives0608.representative608, Representatives0608.representative609,
    Representatives0608.representative610, Representatives0608.representative611,
    Representatives0608.representative612, Representatives0608.representative613,
    Representatives0608.representative614, Representatives0608.representative615,
    Representatives0608.representative616, Representatives0608.representative617,
    Representatives0608.representative618, Representatives0608.representative619,
    Representatives0608.representative620, Representatives0608.representative621,
    Representatives0608.representative622, Representatives0608.representative623,
    Representatives0608.representative624, Representatives0608.representative625,
    Representatives0608.representative626, Representatives0608.representative627,
    Representatives0608.representative628, Representatives0608.representative629,
    Representatives0608.representative630, Representatives0608.representative631,
    Representatives0608.representative632, Representatives0608.representative633,
    Representatives0608.representative634, Representatives0608.representative635,
    Representatives0608.representative636, Representatives0608.representative637,
    Representatives0608.representative638, Representatives0608.representative639,
    Representatives0640.representative640, Representatives0640.representative641,
    Representatives0640.representative642, Representatives0640.representative643,
    Representatives0640.representative644, Representatives0640.representative645,
    Representatives0640.representative646, Representatives0640.representative647,
    Representatives0640.representative648, Representatives0640.representative649,
    Representatives0640.representative650, Representatives0640.representative651,
    Representatives0640.representative652, Representatives0640.representative653,
    Representatives0640.representative654, Representatives0640.representative655,
    Representatives0640.representative656, Representatives0640.representative657,
    Representatives0640.representative658, Representatives0640.representative659,
    Representatives0640.representative660, Representatives0640.representative661,
    Representatives0640.representative662, Representatives0640.representative663,
    Representatives0640.representative664, Representatives0640.representative665,
    Representatives0640.representative666, Representatives0640.representative667,
    Representatives0640.representative668, Representatives0640.representative669,
    Representatives0640.representative670, Representatives0640.representative671,
    Representatives0672.representative672, Representatives0672.representative673,
    Representatives0672.representative674, Representatives0672.representative675,
    Representatives0672.representative676, Representatives0672.representative677,
    Representatives0672.representative678, Representatives0672.representative679,
    Representatives0672.representative680, Representatives0672.representative681,
    Representatives0672.representative682, Representatives0672.representative683,
    Representatives0672.representative684, Representatives0672.representative685,
    Representatives0672.representative686, Representatives0672.representative687,
    Representatives0672.representative688, Representatives0672.representative689,
    Representatives0672.representative690, Representatives0672.representative691,
    Representatives0672.representative692, Representatives0672.representative693,
    Representatives0672.representative694, Representatives0672.representative695,
    Representatives0672.representative696, Representatives0672.representative697,
    Representatives0672.representative698, Representatives0672.representative699,
    Representatives0672.representative700, Representatives0672.representative701,
    Representatives0672.representative702, Representatives0672.representative703,
    Representatives0704.representative704, Representatives0704.representative705,
    Representatives0704.representative706, Representatives0704.representative707,
    Representatives0704.representative708, Representatives0704.representative709,
    Representatives0704.representative710, Representatives0704.representative711,
    Representatives0704.representative712, Representatives0704.representative713,
    Representatives0704.representative714, Representatives0704.representative715,
    Representatives0704.representative716, Representatives0704.representative717,
    Representatives0704.representative718, Representatives0704.representative719,
    Representatives0704.representative720, Representatives0704.representative721,
    Representatives0704.representative722, Representatives0704.representative723,
    Representatives0704.representative724, Representatives0704.representative725,
    Representatives0704.representative726, Representatives0704.representative727,
    Representatives0704.representative728, Representatives0704.representative729,
    Representatives0704.representative730, Representatives0704.representative731,
    Representatives0704.representative732, Representatives0704.representative733,
    Representatives0704.representative734, Representatives0704.representative735,
    Representatives0736.representative736, Representatives0736.representative737,
    Representatives0736.representative738, Representatives0736.representative739,
    Representatives0736.representative740, Representatives0736.representative741,
    Representatives0736.representative742, Representatives0736.representative743,
    Representatives0736.representative744, Representatives0736.representative745,
    Representatives0736.representative746, Representatives0736.representative747,
    Representatives0736.representative748, Representatives0736.representative749,
    Representatives0736.representative750, Representatives0736.representative751,
    Representatives0736.representative752, Representatives0736.representative753,
    Representatives0736.representative754, Representatives0736.representative755,
    Representatives0736.representative756, Representatives0736.representative757,
    Representatives0736.representative758, Representatives0736.representative759,
    Representatives0736.representative760, Representatives0736.representative761,
    Representatives0736.representative762, Representatives0736.representative763
]

/-- Consecutive entries of representatives, part 2. -/
def representativesChunk2 : Array (Representative block root flagsPresent) := #[
  Representatives0736.representative764, Representatives0736.representative765,
    Representatives0736.representative766, Representatives0736.representative767,
    Representatives0768.representative768, Representatives0768.representative769,
    Representatives0768.representative770, Representatives0768.representative771,
    Representatives0768.representative772, Representatives0768.representative773,
    Representatives0768.representative774, Representatives0768.representative775,
    Representatives0768.representative776, Representatives0768.representative777,
    Representatives0768.representative778, Representatives0768.representative779,
    Representatives0768.representative780, Representatives0768.representative781,
    Representatives0768.representative782, Representatives0768.representative783,
    Representatives0768.representative784, Representatives0768.representative785,
    Representatives0768.representative786, Representatives0768.representative787,
    Representatives0768.representative788, Representatives0768.representative789,
    Representatives0768.representative790, Representatives0768.representative791,
    Representatives0768.representative792, Representatives0768.representative793,
    Representatives0768.representative794, Representatives0768.representative795,
    Representatives0768.representative796, Representatives0768.representative797,
    Representatives0768.representative798, Representatives0768.representative799,
    Representatives0800.representative800, Representatives0800.representative801,
    Representatives0800.representative802, Representatives0800.representative803,
    Representatives0800.representative804, Representatives0800.representative805,
    Representatives0800.representative806, Representatives0800.representative807,
    Representatives0800.representative808, Representatives0800.representative809,
    Representatives0800.representative810, Representatives0800.representative811,
    Representatives0800.representative812, Representatives0800.representative813,
    Representatives0800.representative814, Representatives0800.representative815,
    Representatives0800.representative816, Representatives0800.representative817,
    Representatives0800.representative818, Representatives0800.representative819,
    Representatives0800.representative820, Representatives0800.representative821,
    Representatives0800.representative822, Representatives0800.representative823,
    Representatives0800.representative824, Representatives0800.representative825,
    Representatives0800.representative826, Representatives0800.representative827,
    Representatives0800.representative828, Representatives0800.representative829,
    Representatives0800.representative830, Representatives0800.representative831,
    Representatives0832.representative832, Representatives0832.representative833,
    Representatives0832.representative834, Representatives0832.representative835,
    Representatives0832.representative836, Representatives0832.representative837,
    Representatives0832.representative838, Representatives0832.representative839,
    Representatives0832.representative840, Representatives0832.representative841,
    Representatives0832.representative842, Representatives0832.representative843,
    Representatives0832.representative844, Representatives0832.representative845,
    Representatives0832.representative846, Representatives0832.representative847,
    Representatives0832.representative848, Representatives0832.representative849,
    Representatives0832.representative850, Representatives0832.representative851,
    Representatives0832.representative852, Representatives0832.representative853,
    Representatives0832.representative854, Representatives0832.representative855,
    Representatives0832.representative856, Representatives0832.representative857,
    Representatives0832.representative858, Representatives0832.representative859,
    Representatives0832.representative860, Representatives0832.representative861,
    Representatives0832.representative862, Representatives0832.representative863,
    Representatives0864.representative864, Representatives0864.representative865,
    Representatives0864.representative866, Representatives0864.representative867,
    Representatives0864.representative868, Representatives0864.representative869,
    Representatives0864.representative870, Representatives0864.representative871,
    Representatives0864.representative872, Representatives0864.representative873,
    Representatives0864.representative874, Representatives0864.representative875,
    Representatives0864.representative876, Representatives0864.representative877,
    Representatives0864.representative878, Representatives0864.representative879,
    Representatives0864.representative880, Representatives0864.representative881,
    Representatives0864.representative882, Representatives0864.representative883,
    Representatives0864.representative884, Representatives0864.representative885,
    Representatives0864.representative886, Representatives0864.representative887,
    Representatives0864.representative888, Representatives0864.representative889,
    Representatives0864.representative890, Representatives0864.representative891,
    Representatives0864.representative892, Representatives0864.representative893,
    Representatives0864.representative894, Representatives0864.representative895,
    Representatives0896.representative896, Representatives0896.representative897,
    Representatives0896.representative898, Representatives0896.representative899,
    Representatives0896.representative900, Representatives0896.representative901,
    Representatives0896.representative902, Representatives0896.representative903,
    Representatives0896.representative904, Representatives0896.representative905,
    Representatives0896.representative906, Representatives0896.representative907,
    Representatives0896.representative908, Representatives0896.representative909,
    Representatives0896.representative910, Representatives0896.representative911,
    Representatives0896.representative912, Representatives0896.representative913,
    Representatives0896.representative914, Representatives0896.representative915,
    Representatives0896.representative916, Representatives0896.representative917,
    Representatives0896.representative918, Representatives0896.representative919,
    Representatives0896.representative920, Representatives0896.representative921,
    Representatives0896.representative922, Representatives0896.representative923,
    Representatives0896.representative924, Representatives0896.representative925,
    Representatives0896.representative926, Representatives0896.representative927,
    Representatives0928.representative928, Representatives0928.representative929,
    Representatives0928.representative930, Representatives0928.representative931,
    Representatives0928.representative932, Representatives0928.representative933,
    Representatives0928.representative934, Representatives0928.representative935,
    Representatives0928.representative936, Representatives0928.representative937,
    Representatives0928.representative938, Representatives0928.representative939,
    Representatives0928.representative940, Representatives0928.representative941,
    Representatives0928.representative942, Representatives0928.representative943,
    Representatives0928.representative944, Representatives0928.representative945,
    Representatives0928.representative946, Representatives0928.representative947,
    Representatives0928.representative948, Representatives0928.representative949,
    Representatives0928.representative950, Representatives0928.representative951,
    Representatives0928.representative952, Representatives0928.representative953,
    Representatives0928.representative954, Representatives0928.representative955,
    Representatives0928.representative956, Representatives0928.representative957,
    Representatives0928.representative958, Representatives0928.representative959,
    Representatives0960.representative960, Representatives0960.representative961,
    Representatives0960.representative962, Representatives0960.representative963,
    Representatives0960.representative964, Representatives0960.representative965,
    Representatives0960.representative966, Representatives0960.representative967,
    Representatives0960.representative968, Representatives0960.representative969,
    Representatives0960.representative970, Representatives0960.representative971,
    Representatives0960.representative972, Representatives0960.representative973,
    Representatives0960.representative974, Representatives0960.representative975,
    Representatives0960.representative976, Representatives0960.representative977,
    Representatives0960.representative978, Representatives0960.representative979,
    Representatives0960.representative980, Representatives0960.representative981,
    Representatives0960.representative982, Representatives0960.representative983,
    Representatives0960.representative984, Representatives0960.representative985,
    Representatives0960.representative986, Representatives0960.representative987,
    Representatives0960.representative988, Representatives0960.representative989,
    Representatives0960.representative990, Representatives0960.representative991,
    Representatives0992.representative992, Representatives0992.representative993,
    Representatives0992.representative994, Representatives0992.representative995,
    Representatives0992.representative996, Representatives0992.representative997,
    Representatives0992.representative998, Representatives0992.representative999,
    Representatives0992.representative1000, Representatives0992.representative1001,
    Representatives0992.representative1002, Representatives0992.representative1003,
    Representatives0992.representative1004, Representatives0992.representative1005,
    Representatives0992.representative1006, Representatives0992.representative1007,
    Representatives0992.representative1008, Representatives0992.representative1009,
    Representatives0992.representative1010, Representatives0992.representative1011,
    Representatives0992.representative1012, Representatives0992.representative1013,
    Representatives0992.representative1014, Representatives0992.representative1015,
    Representatives0992.representative1016, Representatives0992.representative1017,
    Representatives0992.representative1018, Representatives0992.representative1019,
    Representatives0992.representative1020, Representatives0992.representative1021,
    Representatives0992.representative1022, Representatives0992.representative1023,
    Representatives1024.representative1024, Representatives1024.representative1025,
    Representatives1024.representative1026, Representatives1024.representative1027,
    Representatives1024.representative1028, Representatives1024.representative1029,
    Representatives1024.representative1030, Representatives1024.representative1031,
    Representatives1024.representative1032, Representatives1024.representative1033,
    Representatives1024.representative1034, Representatives1024.representative1035,
    Representatives1024.representative1036, Representatives1024.representative1037,
    Representatives1024.representative1038, Representatives1024.representative1039,
    Representatives1024.representative1040, Representatives1024.representative1041,
    Representatives1024.representative1042, Representatives1024.representative1043,
    Representatives1024.representative1044, Representatives1024.representative1045,
    Representatives1024.representative1046, Representatives1024.representative1047,
    Representatives1024.representative1048, Representatives1024.representative1049,
    Representatives1024.representative1050, Representatives1024.representative1051,
    Representatives1024.representative1052, Representatives1024.representative1053,
    Representatives1024.representative1054, Representatives1024.representative1055,
    Representatives1056.representative1056, Representatives1056.representative1057,
    Representatives1056.representative1058, Representatives1056.representative1059,
    Representatives1056.representative1060, Representatives1056.representative1061,
    Representatives1056.representative1062, Representatives1056.representative1063,
    Representatives1056.representative1064, Representatives1056.representative1065,
    Representatives1056.representative1066, Representatives1056.representative1067,
    Representatives1056.representative1068, Representatives1056.representative1069,
    Representatives1056.representative1070, Representatives1056.representative1071,
    Representatives1056.representative1072, Representatives1056.representative1073,
    Representatives1056.representative1074, Representatives1056.representative1075,
    Representatives1056.representative1076, Representatives1056.representative1077,
    Representatives1056.representative1078, Representatives1056.representative1079,
    Representatives1056.representative1080, Representatives1056.representative1081,
    Representatives1056.representative1082, Representatives1056.representative1083,
    Representatives1056.representative1084, Representatives1056.representative1085,
    Representatives1056.representative1086, Representatives1056.representative1087,
    Representatives1088.representative1088, Representatives1088.representative1089,
    Representatives1088.representative1090, Representatives1088.representative1091,
    Representatives1088.representative1092, Representatives1088.representative1093,
    Representatives1088.representative1094, Representatives1088.representative1095,
    Representatives1088.representative1096, Representatives1088.representative1097,
    Representatives1088.representative1098, Representatives1088.representative1099,
    Representatives1088.representative1100, Representatives1088.representative1101,
    Representatives1088.representative1102, Representatives1088.representative1103,
    Representatives1088.representative1104, Representatives1088.representative1105,
    Representatives1088.representative1106, Representatives1088.representative1107,
    Representatives1088.representative1108, Representatives1088.representative1109,
    Representatives1088.representative1110, Representatives1088.representative1111,
    Representatives1088.representative1112, Representatives1088.representative1113,
    Representatives1088.representative1114, Representatives1088.representative1115,
    Representatives1088.representative1116, Representatives1088.representative1117,
    Representatives1088.representative1118, Representatives1088.representative1119,
    Representatives1120.representative1120, Representatives1120.representative1121,
    Representatives1120.representative1122, Representatives1120.representative1123,
    Representatives1120.representative1124, Representatives1120.representative1125,
    Representatives1120.representative1126, Representatives1120.representative1127,
    Representatives1120.representative1128, Representatives1120.representative1129,
    Representatives1120.representative1130, Representatives1120.representative1131,
    Representatives1120.representative1132, Representatives1120.representative1133,
    Representatives1120.representative1134, Representatives1120.representative1135,
    Representatives1120.representative1136, Representatives1120.representative1137,
    Representatives1120.representative1138, Representatives1120.representative1139,
    Representatives1120.representative1140, Representatives1120.representative1141,
    Representatives1120.representative1142, Representatives1120.representative1143,
    Representatives1120.representative1144, Representatives1120.representative1145
]

/-- Consecutive entries of representatives, part 3. -/
def representativesChunk3 : Array (Representative block root flagsPresent) := #[
  Representatives1120.representative1146, Representatives1120.representative1147,
    Representatives1120.representative1148, Representatives1120.representative1149,
    Representatives1120.representative1150, Representatives1120.representative1151,
    Representatives1152.representative1152, Representatives1152.representative1153,
    Representatives1152.representative1154, Representatives1152.representative1155,
    Representatives1152.representative1156, Representatives1152.representative1157,
    Representatives1152.representative1158, Representatives1152.representative1159,
    Representatives1152.representative1160, Representatives1152.representative1161,
    Representatives1152.representative1162, Representatives1152.representative1163,
    Representatives1152.representative1164, Representatives1152.representative1165,
    Representatives1152.representative1166, Representatives1152.representative1167
]

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  representativesChunk0 ++ representativesChunk1 ++ representativesChunk2 ++ representativesChunk3

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block111
end
end

/- EN.Certificate.ReplayFlagActions.Block111.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111



open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0000.representative0, Representatives0000.representative1,
    Representatives0000.representative2, Representatives0000.representative3,
    Representatives0000.representative4, Representatives0000.representative5,
    Representatives0000.representative6, Representatives0000.representative7,
    Representatives0000.representative8, Representatives0000.representative9,
    Representatives0000.representative10, Representatives0000.representative11,
    Representatives0000.representative12, Representatives0000.representative13,
    Representatives0000.representative14, Representatives0000.representative15,
    Representatives0000.representative16, Representatives0000.representative17,
    Representatives0000.representative18, Representatives0000.representative19,
    Representatives0000.representative20, Representatives0000.representative21,
    Representatives0000.representative22, Representatives0000.representative23,
    Representatives0000.representative24, Representatives0000.representative25,
    Representatives0000.representative26, Representatives0000.representative27,
    Representatives0000.representative28, Representatives0000.representative29,
    Representatives0000.representative30, Representatives0000.representative31]
  coordinates := #[(0, 0), (0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 12), (0, 13), (0,
    14), (0, 17), (0, 18), (0, 32), (0, 33), (0, 35), (0, 39), (0, 40), (0, 41), (0, 42), (0,
    43), (0, 44), (0, 45), (0, 50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0, 56), (0,
    57), (0, 58), (0, 59)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0032.representative32,
    Representatives0032.representative33, Representatives0032.representative34,
    Representatives0032.representative35, Representatives0032.representative36,
    Representatives0032.representative37, Representatives0032.representative38,
    Representatives0032.representative39, Representatives0032.representative40,
    Representatives0032.representative41, Representatives0032.representative42,
    Representatives0032.representative43, Representatives0032.representative44,
    Representatives0032.representative45, Representatives0032.representative46,
    Representatives0032.representative47, Representatives0032.representative48,
    Representatives0032.representative49, Representatives0032.representative50,
    Representatives0032.representative51, Representatives0032.representative52,
    Representatives0032.representative53, Representatives0032.representative54,
    Representatives0032.representative55, Representatives0032.representative56,
    Representatives0032.representative57, Representatives0032.representative58,
    Representatives0032.representative59, Representatives0032.representative60,
    Representatives0032.representative61, Representatives0032.representative62,
    Representatives0032.representative63]
  coordinates := #[(0, 60), (0, 69), (0, 70), (0, 71), (0, 72), (0, 76), (0, 77), (0, 116), (0,
    117), (0, 121), (0, 122), (0, 124), (0, 125), (0, 127), (0, 128), (0, 130), (0, 131), (0,
    142), (0, 143), (0, 145), (0, 149), (0, 150), (6, 0), (6, 1), (6, 3), (6, 5), (6, 6), (6,
    7), (6, 8), (6, 9), (6, 12), (6, 13)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0064.representative64,
    Representatives0064.representative65, Representatives0064.representative66,
    Representatives0064.representative67, Representatives0064.representative68,
    Representatives0064.representative69, Representatives0064.representative70,
    Representatives0064.representative71, Representatives0064.representative72,
    Representatives0064.representative73, Representatives0064.representative74,
    Representatives0064.representative75, Representatives0064.representative76,
    Representatives0064.representative77, Representatives0064.representative78,
    Representatives0064.representative79, Representatives0064.representative80,
    Representatives0064.representative81, Representatives0064.representative82,
    Representatives0064.representative83, Representatives0064.representative84,
    Representatives0064.representative85, Representatives0064.representative86,
    Representatives0064.representative87, Representatives0064.representative88,
    Representatives0064.representative89, Representatives0064.representative90,
    Representatives0064.representative91, Representatives0064.representative92,
    Representatives0064.representative93, Representatives0064.representative94,
    Representatives0064.representative95]
  coordinates := #[(6, 14), (6, 17), (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (6, 25), (6,
    26), (6, 29), (6, 30), (6, 31), (6, 32), (6, 33), (6, 35), (6, 36), (6, 38), (6, 39), (6,
    40), (6, 41), (6, 42), (6, 43), (6, 44), (6, 45), (6, 46), (6, 47), (6, 48), (6, 49), (6,
    50), (6, 51), (6, 52), (6, 53)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0096.representative96,
    Representatives0096.representative97, Representatives0096.representative98,
    Representatives0096.representative99, Representatives0096.representative100,
    Representatives0096.representative101, Representatives0096.representative102,
    Representatives0096.representative103, Representatives0096.representative104,
    Representatives0096.representative105, Representatives0096.representative106,
    Representatives0096.representative107, Representatives0096.representative108,
    Representatives0096.representative109, Representatives0096.representative110,
    Representatives0096.representative111, Representatives0096.representative112,
    Representatives0096.representative113, Representatives0096.representative114,
    Representatives0096.representative115, Representatives0096.representative116,
    Representatives0096.representative117, Representatives0096.representative118,
    Representatives0096.representative119, Representatives0096.representative120,
    Representatives0096.representative121, Representatives0096.representative122,
    Representatives0096.representative123, Representatives0096.representative124,
    Representatives0096.representative125, Representatives0096.representative126,
    Representatives0096.representative127]
  coordinates := #[(6, 54), (6, 55), (6, 56), (6, 57), (6, 58), (6, 59), (6, 60), (6, 61), (6,
    62), (6, 63), (6, 64), (6, 65), (6, 66), (6, 67), (6, 68), (6, 69), (6, 70), (6, 71), (6,
    72), (6, 73), (6, 74), (6, 75), (6, 76), (6, 77), (6, 116), (6, 117), (6, 119), (6, 121),
    (6, 122), (6, 124), (6, 125), (6, 127)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0128.representative128,
    Representatives0128.representative129, Representatives0128.representative130,
    Representatives0128.representative131, Representatives0128.representative132,
    Representatives0128.representative133, Representatives0128.representative134,
    Representatives0128.representative135, Representatives0128.representative136,
    Representatives0128.representative137, Representatives0128.representative138,
    Representatives0128.representative139, Representatives0128.representative140,
    Representatives0128.representative141, Representatives0128.representative142,
    Representatives0128.representative143, Representatives0128.representative144,
    Representatives0128.representative145, Representatives0128.representative146,
    Representatives0128.representative147, Representatives0128.representative148,
    Representatives0128.representative149, Representatives0128.representative150,
    Representatives0128.representative151, Representatives0128.representative152,
    Representatives0128.representative153, Representatives0128.representative154,
    Representatives0128.representative155, Representatives0128.representative156,
    Representatives0128.representative157, Representatives0128.representative158,
    Representatives0128.representative159]
  coordinates := #[(6, 128), (6, 130), (6, 131), (6, 133), (6, 134), (6, 136), (6, 138), (6,
    139), (6, 140), (6, 142), (6, 143), (6, 145), (6, 146), (6, 148), (6, 149), (6, 150), (7,
    0), (7, 1), (7, 3), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 12), (7, 13), (7, 14), (7,
    17), (7, 18), (7, 19), (7, 20), (7, 21)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0160.representative160,
    Representatives0160.representative161, Representatives0160.representative162,
    Representatives0160.representative163, Representatives0160.representative164,
    Representatives0160.representative165, Representatives0160.representative166,
    Representatives0160.representative167, Representatives0160.representative168,
    Representatives0160.representative169, Representatives0160.representative170,
    Representatives0160.representative171, Representatives0160.representative172,
    Representatives0160.representative173, Representatives0160.representative174,
    Representatives0160.representative175, Representatives0160.representative176,
    Representatives0160.representative177, Representatives0160.representative178,
    Representatives0160.representative179, Representatives0160.representative180,
    Representatives0160.representative181, Representatives0160.representative182,
    Representatives0160.representative183, Representatives0160.representative184,
    Representatives0160.representative185, Representatives0160.representative186,
    Representatives0160.representative187, Representatives0160.representative188,
    Representatives0160.representative189, Representatives0160.representative190,
    Representatives0160.representative191]
  coordinates := #[(7, 22), (7, 25), (7, 26), (7, 29), (7, 30), (7, 31), (7, 32), (7, 33), (7,
    35), (7, 36), (7, 38), (7, 39), (7, 40), (7, 41), (7, 42), (7, 43), (7, 44), (7, 45), (7,
    46), (7, 47), (7, 48), (7, 49), (7, 50), (7, 51), (7, 52), (7, 53), (7, 54), (7, 55), (7,
    56), (7, 57), (7, 58), (7, 59)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0192.representative192,
    Representatives0192.representative193, Representatives0192.representative194,
    Representatives0192.representative195, Representatives0192.representative196,
    Representatives0192.representative197, Representatives0192.representative198,
    Representatives0192.representative199, Representatives0192.representative200,
    Representatives0192.representative201, Representatives0192.representative202,
    Representatives0192.representative203, Representatives0192.representative204,
    Representatives0192.representative205, Representatives0192.representative206,
    Representatives0192.representative207, Representatives0192.representative208,
    Representatives0192.representative209, Representatives0192.representative210,
    Representatives0192.representative211, Representatives0192.representative212,
    Representatives0192.representative213, Representatives0192.representative214,
    Representatives0192.representative215, Representatives0192.representative216,
    Representatives0192.representative217, Representatives0192.representative218,
    Representatives0192.representative219, Representatives0192.representative220,
    Representatives0192.representative221, Representatives0192.representative222,
    Representatives0192.representative223]
  coordinates := #[(7, 60), (7, 61), (7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67), (7,
    68), (7, 69), (7, 70), (7, 71), (7, 72), (7, 73), (7, 74), (7, 75), (7, 76), (7, 77), (7,
    116), (7, 117), (7, 119), (7, 121), (7, 122), (7, 124), (7, 125), (7, 127), (7, 128), (7,
    130), (7, 131), (7, 133), (7, 134), (7, 136)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0224.representative224,
    Representatives0224.representative225, Representatives0224.representative226,
    Representatives0224.representative227, Representatives0224.representative228,
    Representatives0224.representative229, Representatives0224.representative230,
    Representatives0224.representative231, Representatives0224.representative232,
    Representatives0224.representative233, Representatives0224.representative234,
    Representatives0224.representative235, Representatives0224.representative236,
    Representatives0224.representative237, Representatives0224.representative238,
    Representatives0224.representative239, Representatives0224.representative240,
    Representatives0224.representative241, Representatives0224.representative242,
    Representatives0224.representative243, Representatives0224.representative244,
    Representatives0224.representative245, Representatives0224.representative246,
    Representatives0224.representative247, Representatives0224.representative248,
    Representatives0224.representative249, Representatives0224.representative250,
    Representatives0224.representative251, Representatives0224.representative252,
    Representatives0224.representative253, Representatives0224.representative254,
    Representatives0224.representative255]
  coordinates := #[(7, 138), (7, 139), (7, 140), (7, 142), (7, 143), (7, 145), (7, 146), (7,
    148), (7, 149), (7, 150), (12, 0), (12, 3), (12, 6), (12, 7), (12, 12), (12, 13), (12, 14),
    (12, 19), (12, 20), (12, 21), (12, 22), (12, 25), (12, 26), (12, 29), (12, 30), (12, 31),
    (12, 32), (12, 33), (12, 35), (12, 36), (12, 38), (12, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0256.representative256,
    Representatives0256.representative257, Representatives0256.representative258,
    Representatives0256.representative259, Representatives0256.representative260,
    Representatives0256.representative261, Representatives0256.representative262,
    Representatives0256.representative263, Representatives0256.representative264,
    Representatives0256.representative265, Representatives0256.representative266,
    Representatives0256.representative267, Representatives0256.representative268,
    Representatives0256.representative269, Representatives0256.representative270,
    Representatives0256.representative271, Representatives0256.representative272,
    Representatives0256.representative273, Representatives0256.representative274,
    Representatives0256.representative275, Representatives0256.representative276,
    Representatives0256.representative277, Representatives0256.representative278,
    Representatives0256.representative279, Representatives0256.representative280,
    Representatives0256.representative281, Representatives0256.representative282,
    Representatives0256.representative283, Representatives0256.representative284,
    Representatives0256.representative285, Representatives0256.representative286,
    Representatives0256.representative287]
  coordinates := #[(12, 61), (12, 63), (12, 64), (12, 65), (12, 66), (12, 69), (12, 71), (12,
    72), (12, 73), (12, 74), (12, 75), (12, 133), (12, 136), (12, 138), (12, 142), (12, 145),
    (12, 146), (12, 148), (13, 0), (13, 2), (13, 3), (13, 4), (13, 6), (13, 7), (13, 10), (13,
    11), (13, 12), (13, 13), (13, 14), (13, 15), (13, 16), (13, 19)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0288.representative288,
    Representatives0288.representative289, Representatives0288.representative290,
    Representatives0288.representative291, Representatives0288.representative292,
    Representatives0288.representative293, Representatives0288.representative294,
    Representatives0288.representative295, Representatives0288.representative296,
    Representatives0288.representative297, Representatives0288.representative298,
    Representatives0288.representative299, Representatives0288.representative300,
    Representatives0288.representative301, Representatives0288.representative302,
    Representatives0288.representative303, Representatives0288.representative304,
    Representatives0288.representative305, Representatives0288.representative306,
    Representatives0288.representative307, Representatives0288.representative308,
    Representatives0288.representative309, Representatives0288.representative310,
    Representatives0288.representative311, Representatives0288.representative312,
    Representatives0288.representative313, Representatives0288.representative314,
    Representatives0288.representative315, Representatives0288.representative316,
    Representatives0288.representative317, Representatives0288.representative318,
    Representatives0288.representative319]
  coordinates := #[(13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13,
    27), (13, 28), (13, 29), (13, 30), (13, 31), (13, 32), (13, 33), (13, 34), (13, 35), (13,
    36), (13, 37), (13, 38), (13, 39), (13, 61), (13, 63), (13, 64), (13, 65), (13, 66), (13,
    69), (13, 71), (13, 72), (13, 73), (13, 74), (13, 75), (13, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0320.representative320,
    Representatives0320.representative321, Representatives0320.representative322,
    Representatives0320.representative323, Representatives0320.representative324,
    Representatives0320.representative325, Representatives0320.representative326,
    Representatives0320.representative327, Representatives0320.representative328,
    Representatives0320.representative329, Representatives0320.representative330,
    Representatives0320.representative331, Representatives0320.representative332,
    Representatives0320.representative333, Representatives0320.representative334,
    Representatives0320.representative335, Representatives0320.representative336,
    Representatives0320.representative337, Representatives0320.representative338,
    Representatives0320.representative339, Representatives0320.representative340,
    Representatives0320.representative341, Representatives0320.representative342,
    Representatives0320.representative343, Representatives0320.representative344,
    Representatives0320.representative345, Representatives0320.representative346,
    Representatives0320.representative347, Representatives0320.representative348,
    Representatives0320.representative349, Representatives0320.representative350,
    Representatives0320.representative351]
  coordinates := #[(13, 79), (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87), (13,
    90), (13, 91), (13, 93), (13, 94), (13, 95), (13, 96), (13, 98), (13, 99), (13, 100), (13,
    101), (13, 102), (13, 103), (13, 104), (13, 105), (13, 106), (13, 107), (13, 108), (13,
    109), (13, 110), (13, 111), (13, 112), (13, 113), (13, 114), (13, 115), (13, 133)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0352.representative352,
    Representatives0352.representative353, Representatives0352.representative354,
    Representatives0352.representative355, Representatives0352.representative356,
    Representatives0352.representative357, Representatives0352.representative358,
    Representatives0352.representative359, Representatives0352.representative360,
    Representatives0352.representative361, Representatives0352.representative362,
    Representatives0352.representative363, Representatives0352.representative364,
    Representatives0352.representative365, Representatives0352.representative366,
    Representatives0352.representative367, Representatives0352.representative368,
    Representatives0352.representative369, Representatives0352.representative370,
    Representatives0352.representative371, Representatives0352.representative372,
    Representatives0352.representative373, Representatives0352.representative374,
    Representatives0352.representative375, Representatives0352.representative376,
    Representatives0352.representative377, Representatives0352.representative378,
    Representatives0352.representative379, Representatives0352.representative380,
    Representatives0352.representative381, Representatives0352.representative382,
    Representatives0352.representative383]
  coordinates := #[(13, 135), (13, 136), (13, 137), (13, 138), (13, 141), (13, 142), (13, 144),
    (13, 145), (13, 146), (13, 147), (13, 148), (13, 151), (14, 0), (14, 2), (14, 3), (14, 4),
    (14, 6), (14, 7), (14, 10), (14, 11), (14, 12), (14, 13), (14, 14), (14, 15), (14, 16), (14,
    19), (14, 20), (14, 21), (14, 22), (14, 23), (14, 24), (14, 25)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0384.representative384,
    Representatives0384.representative385, Representatives0384.representative386,
    Representatives0384.representative387, Representatives0384.representative388,
    Representatives0384.representative389, Representatives0384.representative390,
    Representatives0384.representative391, Representatives0384.representative392,
    Representatives0384.representative393, Representatives0384.representative394,
    Representatives0384.representative395, Representatives0384.representative396,
    Representatives0384.representative397, Representatives0384.representative398,
    Representatives0384.representative399, Representatives0384.representative400,
    Representatives0384.representative401, Representatives0384.representative402,
    Representatives0384.representative403, Representatives0384.representative404,
    Representatives0384.representative405, Representatives0384.representative406,
    Representatives0384.representative407, Representatives0384.representative408,
    Representatives0384.representative409, Representatives0384.representative410,
    Representatives0384.representative411, Representatives0384.representative412,
    Representatives0384.representative413, Representatives0384.representative414,
    Representatives0384.representative415]
  coordinates := #[(14, 26), (14, 27), (14, 28), (14, 29), (14, 30), (14, 31), (14, 32), (14,
    33), (14, 34), (14, 35), (14, 36), (14, 37), (14, 38), (14, 39), (14, 61), (14, 63), (14,
    64), (14, 65), (14, 66), (14, 69), (14, 71), (14, 72), (14, 73), (14, 74), (14, 75), (14,
    78), (14, 79), (14, 82), (14, 83), (14, 84), (14, 85), (14, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0416.representative416,
    Representatives0416.representative417, Representatives0416.representative418,
    Representatives0416.representative419, Representatives0416.representative420,
    Representatives0416.representative421, Representatives0416.representative422,
    Representatives0416.representative423, Representatives0416.representative424,
    Representatives0416.representative425, Representatives0416.representative426,
    Representatives0416.representative427, Representatives0416.representative428,
    Representatives0416.representative429, Representatives0416.representative430,
    Representatives0416.representative431, Representatives0416.representative432,
    Representatives0416.representative433, Representatives0416.representative434,
    Representatives0416.representative435, Representatives0416.representative436,
    Representatives0416.representative437, Representatives0416.representative438,
    Representatives0416.representative439, Representatives0416.representative440,
    Representatives0416.representative441, Representatives0416.representative442,
    Representatives0416.representative443, Representatives0416.representative444,
    Representatives0416.representative445, Representatives0416.representative446,
    Representatives0416.representative447]
  coordinates := #[(14, 87), (14, 90), (14, 91), (14, 93), (14, 94), (14, 95), (14, 96), (14,
    98), (14, 99), (14, 100), (14, 101), (14, 102), (14, 103), (14, 104), (14, 105), (14, 106),
    (14, 107), (14, 108), (14, 109), (14, 110), (14, 111), (14, 112), (14, 113), (14, 114), (14,
    115), (14, 133), (14, 135), (14, 136), (14, 137), (14, 138), (14, 141), (14, 142)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0448.representative448,
    Representatives0448.representative449, Representatives0448.representative450,
    Representatives0448.representative451, Representatives0448.representative452,
    Representatives0448.representative453, Representatives0448.representative454,
    Representatives0448.representative455, Representatives0448.representative456,
    Representatives0448.representative457, Representatives0448.representative458,
    Representatives0448.representative459, Representatives0448.representative460,
    Representatives0448.representative461, Representatives0448.representative462,
    Representatives0448.representative463, Representatives0448.representative464,
    Representatives0448.representative465, Representatives0448.representative466,
    Representatives0448.representative467, Representatives0448.representative468,
    Representatives0448.representative469, Representatives0448.representative470,
    Representatives0448.representative471, Representatives0448.representative472,
    Representatives0448.representative473, Representatives0448.representative474,
    Representatives0448.representative475, Representatives0448.representative476,
    Representatives0448.representative477, Representatives0448.representative478,
    Representatives0448.representative479]
  coordinates := #[(14, 144), (14, 145), (14, 146), (14, 147), (14, 148), (14, 151), (32, 0),
    (32, 1), (32, 5), (32, 6), (32, 7), (32, 8), (32, 9), (32, 12), (32, 13), (32, 14), (32,
    17), (32, 18), (32, 32), (32, 33), (32, 35), (32, 39), (32, 40), (32, 41), (32, 42), (32,
    43), (32, 44), (32, 45), (32, 50), (32, 51), (32, 52), (32, 53)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0480.representative480,
    Representatives0480.representative481, Representatives0480.representative482,
    Representatives0480.representative483, Representatives0480.representative484,
    Representatives0480.representative485, Representatives0480.representative486,
    Representatives0480.representative487, Representatives0480.representative488,
    Representatives0480.representative489, Representatives0480.representative490,
    Representatives0480.representative491, Representatives0480.representative492,
    Representatives0480.representative493, Representatives0480.representative494,
    Representatives0480.representative495, Representatives0480.representative496,
    Representatives0480.representative497, Representatives0480.representative498,
    Representatives0480.representative499, Representatives0480.representative500,
    Representatives0480.representative501, Representatives0480.representative502,
    Representatives0480.representative503, Representatives0480.representative504,
    Representatives0480.representative505, Representatives0480.representative506,
    Representatives0480.representative507, Representatives0480.representative508,
    Representatives0480.representative509, Representatives0480.representative510,
    Representatives0480.representative511]
  coordinates := #[(32, 54), (32, 55), (32, 56), (32, 57), (32, 58), (32, 59), (32, 60), (32,
    69), (32, 70), (32, 71), (32, 72), (32, 76), (32, 77), (32, 116), (32, 117), (32, 121), (32,
    122), (32, 124), (32, 125), (32, 127), (32, 128), (32, 130), (32, 131), (32, 142), (32,
    143), (32, 145), (32, 149), (32, 150), (33, 0), (33, 1), (33, 2), (33, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0512.representative512,
    Representatives0512.representative513, Representatives0512.representative514,
    Representatives0512.representative515, Representatives0512.representative516,
    Representatives0512.representative517, Representatives0512.representative518,
    Representatives0512.representative519, Representatives0512.representative520,
    Representatives0512.representative521, Representatives0512.representative522,
    Representatives0512.representative523, Representatives0512.representative524,
    Representatives0512.representative525, Representatives0512.representative526,
    Representatives0512.representative527, Representatives0512.representative528,
    Representatives0512.representative529, Representatives0512.representative530,
    Representatives0512.representative531, Representatives0512.representative532,
    Representatives0512.representative533, Representatives0512.representative534,
    Representatives0512.representative535, Representatives0512.representative536,
    Representatives0512.representative537, Representatives0512.representative538,
    Representatives0512.representative539, Representatives0512.representative540,
    Representatives0512.representative541, Representatives0512.representative542,
    Representatives0512.representative543]
  coordinates := #[(33, 4), (33, 5), (33, 6), (33, 7), (33, 8), (33, 9), (33, 10), (33, 11),
    (33, 12), (33, 13), (33, 14), (33, 15), (33, 16), (33, 17), (33, 18), (33, 19), (33, 20),
    (33, 21), (33, 22), (33, 23), (33, 24), (33, 25), (33, 26), (33, 27), (33, 28), (33, 29),
    (33, 30), (33, 31), (33, 32), (33, 33), (33, 34), (33, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0544.representative544,
    Representatives0544.representative545, Representatives0544.representative546,
    Representatives0544.representative547, Representatives0544.representative548,
    Representatives0544.representative549, Representatives0544.representative550,
    Representatives0544.representative551, Representatives0544.representative552,
    Representatives0544.representative553, Representatives0544.representative554,
    Representatives0544.representative555, Representatives0544.representative556,
    Representatives0544.representative557, Representatives0544.representative558,
    Representatives0544.representative559, Representatives0544.representative560,
    Representatives0544.representative561, Representatives0544.representative562,
    Representatives0544.representative563, Representatives0544.representative564,
    Representatives0544.representative565, Representatives0544.representative566,
    Representatives0544.representative567, Representatives0544.representative568,
    Representatives0544.representative569, Representatives0544.representative570,
    Representatives0544.representative571, Representatives0544.representative572,
    Representatives0544.representative573, Representatives0544.representative574,
    Representatives0544.representative575]
  coordinates := #[(33, 36), (33, 37), (33, 38), (33, 39), (33, 40), (33, 41), (33, 42), (33,
    43), (33, 44), (33, 45), (33, 46), (33, 47), (33, 48), (33, 49), (33, 50), (33, 51), (33,
    52), (33, 53), (33, 54), (33, 55), (33, 56), (33, 57), (33, 58), (33, 59), (33, 60), (33,
    61), (33, 62), (33, 63), (33, 64), (33, 65), (33, 66), (33, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0576.representative576,
    Representatives0576.representative577, Representatives0576.representative578,
    Representatives0576.representative579, Representatives0576.representative580,
    Representatives0576.representative581, Representatives0576.representative582,
    Representatives0576.representative583, Representatives0576.representative584,
    Representatives0576.representative585, Representatives0576.representative586,
    Representatives0576.representative587, Representatives0576.representative588,
    Representatives0576.representative589, Representatives0576.representative590,
    Representatives0576.representative591, Representatives0576.representative592,
    Representatives0576.representative593, Representatives0576.representative594,
    Representatives0576.representative595, Representatives0576.representative596,
    Representatives0576.representative597, Representatives0576.representative598,
    Representatives0576.representative599, Representatives0576.representative600,
    Representatives0576.representative601, Representatives0576.representative602,
    Representatives0576.representative603, Representatives0576.representative604,
    Representatives0576.representative605, Representatives0576.representative606,
    Representatives0576.representative607]
  coordinates := #[(33, 68), (33, 69), (33, 70), (33, 71), (33, 72), (33, 73), (33, 74), (33,
    75), (33, 76), (33, 77), (33, 78), (33, 79), (33, 80), (33, 81), (33, 82), (33, 83), (33,
    84), (33, 85), (33, 86), (33, 87), (33, 88), (33, 89), (33, 90), (33, 91), (33, 92), (33,
    93), (33, 94), (33, 95), (33, 96), (33, 97), (33, 98), (33, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0608.representative608,
    Representatives0608.representative609, Representatives0608.representative610,
    Representatives0608.representative611, Representatives0608.representative612,
    Representatives0608.representative613, Representatives0608.representative614,
    Representatives0608.representative615, Representatives0608.representative616,
    Representatives0608.representative617, Representatives0608.representative618,
    Representatives0608.representative619, Representatives0608.representative620,
    Representatives0608.representative621, Representatives0608.representative622,
    Representatives0608.representative623, Representatives0608.representative624,
    Representatives0608.representative625, Representatives0608.representative626,
    Representatives0608.representative627, Representatives0608.representative628,
    Representatives0608.representative629, Representatives0608.representative630,
    Representatives0608.representative631, Representatives0608.representative632,
    Representatives0608.representative633, Representatives0608.representative634,
    Representatives0608.representative635, Representatives0608.representative636,
    Representatives0608.representative637, Representatives0608.representative638,
    Representatives0608.representative639]
  coordinates := #[(33, 100), (33, 101), (33, 102), (33, 103), (33, 104), (33, 105), (33, 106),
    (33, 107), (33, 108), (33, 109), (33, 110), (33, 111), (33, 112), (33, 113), (33, 114), (33,
    115), (33, 116), (33, 117), (33, 118), (33, 119), (33, 120), (33, 121), (33, 122), (33,
    123), (33, 124), (33, 125), (33, 126), (33, 127), (33, 128), (33, 129), (33, 130), (33, 131)
    ]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0640.representative640,
    Representatives0640.representative641, Representatives0640.representative642,
    Representatives0640.representative643, Representatives0640.representative644,
    Representatives0640.representative645, Representatives0640.representative646,
    Representatives0640.representative647, Representatives0640.representative648,
    Representatives0640.representative649, Representatives0640.representative650,
    Representatives0640.representative651, Representatives0640.representative652,
    Representatives0640.representative653, Representatives0640.representative654,
    Representatives0640.representative655, Representatives0640.representative656,
    Representatives0640.representative657, Representatives0640.representative658,
    Representatives0640.representative659, Representatives0640.representative660,
    Representatives0640.representative661, Representatives0640.representative662,
    Representatives0640.representative663, Representatives0640.representative664,
    Representatives0640.representative665, Representatives0640.representative666,
    Representatives0640.representative667, Representatives0640.representative668,
    Representatives0640.representative669, Representatives0640.representative670,
    Representatives0640.representative671]
  coordinates := #[(33, 132), (33, 133), (33, 134), (33, 135), (33, 136), (33, 137), (33, 138),
    (33, 139), (33, 140), (33, 141), (33, 142), (33, 143), (33, 144), (33, 145), (33, 146), (33,
    147), (33, 148), (33, 149), (33, 150), (33, 151), (35, 0), (35, 1), (35, 3), (35, 5), (35,
    6), (35, 7), (35, 8), (35, 9), (35, 12), (35, 13), (35, 14), (35, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0672.representative672,
    Representatives0672.representative673, Representatives0672.representative674,
    Representatives0672.representative675, Representatives0672.representative676,
    Representatives0672.representative677, Representatives0672.representative678,
    Representatives0672.representative679, Representatives0672.representative680,
    Representatives0672.representative681, Representatives0672.representative682,
    Representatives0672.representative683, Representatives0672.representative684,
    Representatives0672.representative685, Representatives0672.representative686,
    Representatives0672.representative687, Representatives0672.representative688,
    Representatives0672.representative689, Representatives0672.representative690,
    Representatives0672.representative691, Representatives0672.representative692,
    Representatives0672.representative693, Representatives0672.representative694,
    Representatives0672.representative695, Representatives0672.representative696,
    Representatives0672.representative697, Representatives0672.representative698,
    Representatives0672.representative699, Representatives0672.representative700,
    Representatives0672.representative701, Representatives0672.representative702,
    Representatives0672.representative703]
  coordinates := #[(35, 18), (35, 19), (35, 20), (35, 21), (35, 22), (35, 25), (35, 26), (35,
    29), (35, 30), (35, 31), (35, 32), (35, 33), (35, 35), (35, 36), (35, 38), (35, 39), (35,
    40), (35, 41), (35, 42), (35, 43), (35, 44), (35, 45), (35, 46), (35, 47), (35, 48), (35,
    49), (35, 50), (35, 51), (35, 52), (35, 53), (35, 54), (35, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0704.representative704,
    Representatives0704.representative705, Representatives0704.representative706,
    Representatives0704.representative707, Representatives0704.representative708,
    Representatives0704.representative709, Representatives0704.representative710,
    Representatives0704.representative711, Representatives0704.representative712,
    Representatives0704.representative713, Representatives0704.representative714,
    Representatives0704.representative715, Representatives0704.representative716,
    Representatives0704.representative717, Representatives0704.representative718,
    Representatives0704.representative719, Representatives0704.representative720,
    Representatives0704.representative721, Representatives0704.representative722,
    Representatives0704.representative723, Representatives0704.representative724,
    Representatives0704.representative725, Representatives0704.representative726,
    Representatives0704.representative727, Representatives0704.representative728,
    Representatives0704.representative729, Representatives0704.representative730,
    Representatives0704.representative731, Representatives0704.representative732,
    Representatives0704.representative733, Representatives0704.representative734,
    Representatives0704.representative735]
  coordinates := #[(35, 56), (35, 57), (35, 58), (35, 59), (35, 60), (35, 61), (35, 62), (35,
    63), (35, 64), (35, 65), (35, 66), (35, 67), (35, 68), (35, 69), (35, 70), (35, 71), (35,
    72), (35, 73), (35, 74), (35, 75), (35, 76), (35, 77), (35, 116), (35, 117), (35, 119), (35,
    121), (35, 122), (35, 124), (35, 125), (35, 127), (35, 128), (35, 130)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0736.representative736,
    Representatives0736.representative737, Representatives0736.representative738,
    Representatives0736.representative739, Representatives0736.representative740,
    Representatives0736.representative741, Representatives0736.representative742,
    Representatives0736.representative743, Representatives0736.representative744,
    Representatives0736.representative745, Representatives0736.representative746,
    Representatives0736.representative747, Representatives0736.representative748,
    Representatives0736.representative749, Representatives0736.representative750,
    Representatives0736.representative751, Representatives0736.representative752,
    Representatives0736.representative753, Representatives0736.representative754,
    Representatives0736.representative755, Representatives0736.representative756,
    Representatives0736.representative757, Representatives0736.representative758,
    Representatives0736.representative759, Representatives0736.representative760,
    Representatives0736.representative761, Representatives0736.representative762,
    Representatives0736.representative763, Representatives0736.representative764,
    Representatives0736.representative765, Representatives0736.representative766,
    Representatives0736.representative767]
  coordinates := #[(35, 131), (35, 133), (35, 134), (35, 136), (35, 138), (35, 139), (35, 140),
    (35, 142), (35, 143), (35, 145), (35, 146), (35, 148), (35, 149), (35, 150), (39, 0), (39,
    1), (39, 5), (39, 6), (39, 7), (39, 8), (39, 9), (39, 12), (39, 13), (39, 14), (39, 17),
    (39, 18), (39, 32), (39, 33), (39, 35), (39, 39), (39, 40), (39, 41)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0768.representative768,
    Representatives0768.representative769, Representatives0768.representative770,
    Representatives0768.representative771, Representatives0768.representative772,
    Representatives0768.representative773, Representatives0768.representative774,
    Representatives0768.representative775, Representatives0768.representative776,
    Representatives0768.representative777, Representatives0768.representative778,
    Representatives0768.representative779, Representatives0768.representative780,
    Representatives0768.representative781, Representatives0768.representative782,
    Representatives0768.representative783, Representatives0768.representative784,
    Representatives0768.representative785, Representatives0768.representative786,
    Representatives0768.representative787, Representatives0768.representative788,
    Representatives0768.representative789, Representatives0768.representative790,
    Representatives0768.representative791, Representatives0768.representative792,
    Representatives0768.representative793, Representatives0768.representative794,
    Representatives0768.representative795, Representatives0768.representative796,
    Representatives0768.representative797, Representatives0768.representative798,
    Representatives0768.representative799]
  coordinates := #[(39, 42), (39, 43), (39, 44), (39, 45), (39, 50), (39, 51), (39, 52), (39,
    53), (39, 54), (39, 55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 69), (39,
    70), (39, 71), (39, 72), (39, 76), (39, 77), (39, 116), (39, 117), (39, 121), (39, 122),
    (39, 124), (39, 125), (39, 127), (39, 128), (39, 130), (39, 131), (39, 142)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0800.representative800,
    Representatives0800.representative801, Representatives0800.representative802,
    Representatives0800.representative803, Representatives0800.representative804,
    Representatives0800.representative805, Representatives0800.representative806,
    Representatives0800.representative807, Representatives0800.representative808,
    Representatives0800.representative809, Representatives0800.representative810,
    Representatives0800.representative811, Representatives0800.representative812,
    Representatives0800.representative813, Representatives0800.representative814,
    Representatives0800.representative815, Representatives0800.representative816,
    Representatives0800.representative817, Representatives0800.representative818,
    Representatives0800.representative819, Representatives0800.representative820,
    Representatives0800.representative821, Representatives0800.representative822,
    Representatives0800.representative823, Representatives0800.representative824,
    Representatives0800.representative825, Representatives0800.representative826,
    Representatives0800.representative827, Representatives0800.representative828,
    Representatives0800.representative829, Representatives0800.representative830,
    Representatives0800.representative831]
  coordinates := #[(39, 143), (39, 145), (39, 149), (39, 150), (69, 0), (69, 1), (69, 2), (69,
    5), (69, 6), (69, 7), (69, 8), (69, 9), (69, 10), (69, 11), (69, 12), (69, 13), (69, 14),
    (69, 15), (69, 16), (69, 17), (69, 18), (69, 32), (69, 33), (69, 34), (69, 35), (69, 39),
    (69, 40), (69, 41), (69, 42), (69, 43), (69, 44), (69, 45)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0832.representative832,
    Representatives0832.representative833, Representatives0832.representative834,
    Representatives0832.representative835, Representatives0832.representative836,
    Representatives0832.representative837, Representatives0832.representative838,
    Representatives0832.representative839, Representatives0832.representative840,
    Representatives0832.representative841, Representatives0832.representative842,
    Representatives0832.representative843, Representatives0832.representative844,
    Representatives0832.representative845, Representatives0832.representative846,
    Representatives0832.representative847, Representatives0832.representative848,
    Representatives0832.representative849, Representatives0832.representative850,
    Representatives0832.representative851, Representatives0832.representative852,
    Representatives0832.representative853, Representatives0832.representative854,
    Representatives0832.representative855, Representatives0832.representative856,
    Representatives0832.representative857, Representatives0832.representative858,
    Representatives0832.representative859, Representatives0832.representative860,
    Representatives0832.representative861, Representatives0832.representative862,
    Representatives0832.representative863]
  coordinates := #[(69, 50), (69, 51), (69, 52), (69, 53), (69, 54), (69, 55), (69, 56), (69,
    57), (69, 58), (69, 59), (69, 60), (69, 69), (69, 70), (69, 71), (69, 72), (69, 76), (69,
    77), (69, 78), (69, 79), (69, 80), (69, 81), (69, 82), (69, 83), (69, 88), (69, 89), (69,
    90), (69, 91), (69, 92), (69, 93), (69, 94), (69, 95), (69, 96)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0864.representative864,
    Representatives0864.representative865, Representatives0864.representative866,
    Representatives0864.representative867, Representatives0864.representative868,
    Representatives0864.representative869, Representatives0864.representative870,
    Representatives0864.representative871, Representatives0864.representative872,
    Representatives0864.representative873, Representatives0864.representative874,
    Representatives0864.representative875, Representatives0864.representative876,
    Representatives0864.representative877, Representatives0864.representative878,
    Representatives0864.representative879, Representatives0864.representative880,
    Representatives0864.representative881, Representatives0864.representative882,
    Representatives0864.representative883, Representatives0864.representative884,
    Representatives0864.representative885, Representatives0864.representative886,
    Representatives0864.representative887, Representatives0864.representative888,
    Representatives0864.representative889, Representatives0864.representative890,
    Representatives0864.representative891, Representatives0864.representative892,
    Representatives0864.representative893, Representatives0864.representative894,
    Representatives0864.representative895]
  coordinates := #[(69, 97), (69, 98), (69, 107), (69, 108), (69, 109), (69, 110), (69, 114),
    (69, 115), (69, 116), (69, 117), (69, 118), (69, 121), (69, 122), (69, 123), (69, 124), (69,
    125), (69, 126), (69, 127), (69, 128), (69, 129), (69, 130), (69, 131), (69, 132), (69,
    142), (69, 143), (69, 144), (69, 145), (69, 149), (69, 150), (69, 151), (71, 0), (71, 2)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0896.representative896,
    Representatives0896.representative897, Representatives0896.representative898,
    Representatives0896.representative899, Representatives0896.representative900,
    Representatives0896.representative901, Representatives0896.representative902,
    Representatives0896.representative903, Representatives0896.representative904,
    Representatives0896.representative905, Representatives0896.representative906,
    Representatives0896.representative907, Representatives0896.representative908,
    Representatives0896.representative909, Representatives0896.representative910,
    Representatives0896.representative911, Representatives0896.representative912,
    Representatives0896.representative913, Representatives0896.representative914,
    Representatives0896.representative915, Representatives0896.representative916,
    Representatives0896.representative917, Representatives0896.representative918,
    Representatives0896.representative919, Representatives0896.representative920,
    Representatives0896.representative921, Representatives0896.representative922,
    Representatives0896.representative923, Representatives0896.representative924,
    Representatives0896.representative925, Representatives0896.representative926,
    Representatives0896.representative927]
  coordinates := #[(71, 3), (71, 4), (71, 6), (71, 7), (71, 10), (71, 11), (71, 12), (71, 13),
    (71, 14), (71, 15), (71, 16), (71, 19), (71, 20), (71, 21), (71, 22), (71, 23), (71, 24),
    (71, 25), (71, 26), (71, 27), (71, 28), (71, 29), (71, 30), (71, 31), (71, 32), (71, 33),
    (71, 34), (71, 35), (71, 36), (71, 37), (71, 38), (71, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0928.representative928,
    Representatives0928.representative929, Representatives0928.representative930,
    Representatives0928.representative931, Representatives0928.representative932,
    Representatives0928.representative933, Representatives0928.representative934,
    Representatives0928.representative935, Representatives0928.representative936,
    Representatives0928.representative937, Representatives0928.representative938,
    Representatives0928.representative939, Representatives0928.representative940,
    Representatives0928.representative941, Representatives0928.representative942,
    Representatives0928.representative943, Representatives0928.representative944,
    Representatives0928.representative945, Representatives0928.representative946,
    Representatives0928.representative947, Representatives0928.representative948,
    Representatives0928.representative949, Representatives0928.representative950,
    Representatives0928.representative951, Representatives0928.representative952,
    Representatives0928.representative953, Representatives0928.representative954,
    Representatives0928.representative955, Representatives0928.representative956,
    Representatives0928.representative957, Representatives0928.representative958,
    Representatives0928.representative959]
  coordinates := #[(71, 61), (71, 63), (71, 64), (71, 65), (71, 66), (71, 69), (71, 71), (71,
    72), (71, 73), (71, 74), (71, 75), (71, 78), (71, 79), (71, 82), (71, 83), (71, 84), (71,
    85), (71, 86), (71, 87), (71, 90), (71, 91), (71, 93), (71, 94), (71, 95), (71, 96), (71,
    98), (71, 99), (71, 100), (71, 101), (71, 102), (71, 103), (71, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0960.representative960,
    Representatives0960.representative961, Representatives0960.representative962,
    Representatives0960.representative963, Representatives0960.representative964,
    Representatives0960.representative965, Representatives0960.representative966,
    Representatives0960.representative967, Representatives0960.representative968,
    Representatives0960.representative969, Representatives0960.representative970,
    Representatives0960.representative971, Representatives0960.representative972,
    Representatives0960.representative973, Representatives0960.representative974,
    Representatives0960.representative975, Representatives0960.representative976,
    Representatives0960.representative977, Representatives0960.representative978,
    Representatives0960.representative979, Representatives0960.representative980,
    Representatives0960.representative981, Representatives0960.representative982,
    Representatives0960.representative983, Representatives0960.representative984,
    Representatives0960.representative985, Representatives0960.representative986,
    Representatives0960.representative987, Representatives0960.representative988,
    Representatives0960.representative989, Representatives0960.representative990,
    Representatives0960.representative991]
  coordinates := #[(71, 105), (71, 106), (71, 107), (71, 108), (71, 109), (71, 110), (71, 111),
    (71, 112), (71, 113), (71, 114), (71, 115), (71, 133), (71, 135), (71, 136), (71, 137), (71,
    138), (71, 141), (71, 142), (71, 144), (71, 145), (71, 146), (71, 147), (71, 148), (71,
    151), (72, 0), (72, 2), (72, 3), (72, 4), (72, 6), (72, 7), (72, 10), (72, 11)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0992.representative992,
    Representatives0992.representative993, Representatives0992.representative994,
    Representatives0992.representative995, Representatives0992.representative996,
    Representatives0992.representative997, Representatives0992.representative998,
    Representatives0992.representative999, Representatives0992.representative1000,
    Representatives0992.representative1001, Representatives0992.representative1002,
    Representatives0992.representative1003, Representatives0992.representative1004,
    Representatives0992.representative1005, Representatives0992.representative1006,
    Representatives0992.representative1007, Representatives0992.representative1008,
    Representatives0992.representative1009, Representatives0992.representative1010,
    Representatives0992.representative1011, Representatives0992.representative1012,
    Representatives0992.representative1013, Representatives0992.representative1014,
    Representatives0992.representative1015, Representatives0992.representative1016,
    Representatives0992.representative1017, Representatives0992.representative1018,
    Representatives0992.representative1019, Representatives0992.representative1020,
    Representatives0992.representative1021, Representatives0992.representative1022,
    Representatives0992.representative1023]
  coordinates := #[(72, 12), (72, 13), (72, 14), (72, 15), (72, 16), (72, 19), (72, 20), (72,
    21), (72, 22), (72, 23), (72, 24), (72, 25), (72, 26), (72, 27), (72, 28), (72, 29), (72,
    30), (72, 31), (72, 32), (72, 33), (72, 34), (72, 35), (72, 36), (72, 37), (72, 38), (72,
    39), (72, 61), (72, 63), (72, 64), (72, 65), (72, 66), (72, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives1024.representative1024,
    Representatives1024.representative1025, Representatives1024.representative1026,
    Representatives1024.representative1027, Representatives1024.representative1028,
    Representatives1024.representative1029, Representatives1024.representative1030,
    Representatives1024.representative1031, Representatives1024.representative1032,
    Representatives1024.representative1033, Representatives1024.representative1034,
    Representatives1024.representative1035, Representatives1024.representative1036,
    Representatives1024.representative1037, Representatives1024.representative1038,
    Representatives1024.representative1039, Representatives1024.representative1040,
    Representatives1024.representative1041, Representatives1024.representative1042,
    Representatives1024.representative1043, Representatives1024.representative1044,
    Representatives1024.representative1045, Representatives1024.representative1046,
    Representatives1024.representative1047, Representatives1024.representative1048,
    Representatives1024.representative1049, Representatives1024.representative1050,
    Representatives1024.representative1051, Representatives1024.representative1052,
    Representatives1024.representative1053, Representatives1024.representative1054,
    Representatives1024.representative1055]
  coordinates := #[(72, 71), (72, 72), (72, 73), (72, 74), (72, 75), (72, 78), (72, 79), (72,
    82), (72, 83), (72, 84), (72, 85), (72, 86), (72, 87), (72, 90), (72, 91), (72, 93), (72,
    94), (72, 95), (72, 96), (72, 98), (72, 99), (72, 100), (72, 101), (72, 102), (72, 103),
    (72, 104), (72, 105), (72, 106), (72, 107), (72, 108), (72, 109), (72, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives1056.representative1056,
    Representatives1056.representative1057, Representatives1056.representative1058,
    Representatives1056.representative1059, Representatives1056.representative1060,
    Representatives1056.representative1061, Representatives1056.representative1062,
    Representatives1056.representative1063, Representatives1056.representative1064,
    Representatives1056.representative1065, Representatives1056.representative1066,
    Representatives1056.representative1067, Representatives1056.representative1068,
    Representatives1056.representative1069, Representatives1056.representative1070,
    Representatives1056.representative1071, Representatives1056.representative1072,
    Representatives1056.representative1073, Representatives1056.representative1074,
    Representatives1056.representative1075, Representatives1056.representative1076,
    Representatives1056.representative1077, Representatives1056.representative1078,
    Representatives1056.representative1079, Representatives1056.representative1080,
    Representatives1056.representative1081, Representatives1056.representative1082,
    Representatives1056.representative1083, Representatives1056.representative1084,
    Representatives1056.representative1085, Representatives1056.representative1086,
    Representatives1056.representative1087]
  coordinates := #[(72, 111), (72, 112), (72, 113), (72, 114), (72, 115), (72, 133), (72, 135),
    (72, 136), (72, 137), (72, 138), (72, 141), (72, 142), (72, 144), (72, 145), (72, 146), (72,
    147), (72, 148), (72, 151), (142, 0), (142, 1), (142, 5), (142, 6), (142, 7), (142, 8),
    (142, 9), (142, 12), (142, 13), (142, 14), (142, 17), (142, 18), (142, 32), (142, 33)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives1088.representative1088,
    Representatives1088.representative1089, Representatives1088.representative1090,
    Representatives1088.representative1091, Representatives1088.representative1092,
    Representatives1088.representative1093, Representatives1088.representative1094,
    Representatives1088.representative1095, Representatives1088.representative1096,
    Representatives1088.representative1097, Representatives1088.representative1098,
    Representatives1088.representative1099, Representatives1088.representative1100,
    Representatives1088.representative1101, Representatives1088.representative1102,
    Representatives1088.representative1103, Representatives1088.representative1104,
    Representatives1088.representative1105, Representatives1088.representative1106,
    Representatives1088.representative1107, Representatives1088.representative1108,
    Representatives1088.representative1109, Representatives1088.representative1110,
    Representatives1088.representative1111, Representatives1088.representative1112,
    Representatives1088.representative1113, Representatives1088.representative1114,
    Representatives1088.representative1115, Representatives1088.representative1116,
    Representatives1088.representative1117, Representatives1088.representative1118,
    Representatives1088.representative1119]
  coordinates := #[(142, 35), (142, 39), (142, 40), (142, 41), (142, 42), (142, 43), (142, 44),
    (142, 45), (142, 50), (142, 51), (142, 52), (142, 53), (142, 54), (142, 55), (142, 56),
    (142, 57), (142, 58), (142, 59), (142, 60), (142, 69), (142, 70), (142, 71), (142, 72),
    (142, 76), (142, 77), (142, 116), (142, 117), (142, 121), (142, 122), (142, 124), (142,
    125), (142, 127)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives1120.representative1120,
    Representatives1120.representative1121, Representatives1120.representative1122,
    Representatives1120.representative1123, Representatives1120.representative1124,
    Representatives1120.representative1125, Representatives1120.representative1126,
    Representatives1120.representative1127, Representatives1120.representative1128,
    Representatives1120.representative1129, Representatives1120.representative1130,
    Representatives1120.representative1131, Representatives1120.representative1132,
    Representatives1120.representative1133, Representatives1120.representative1134,
    Representatives1120.representative1135, Representatives1120.representative1136,
    Representatives1120.representative1137, Representatives1120.representative1138,
    Representatives1120.representative1139, Representatives1120.representative1140,
    Representatives1120.representative1141, Representatives1120.representative1142,
    Representatives1120.representative1143, Representatives1120.representative1144,
    Representatives1120.representative1145, Representatives1120.representative1146,
    Representatives1120.representative1147, Representatives1120.representative1148,
    Representatives1120.representative1149, Representatives1120.representative1150,
    Representatives1120.representative1151]
  coordinates := #[(142, 128), (142, 130), (142, 131), (142, 142), (142, 143), (142, 145), (142,
    149), (142, 150), (145, 0), (145, 3), (145, 6), (145, 7), (145, 12), (145, 13), (145, 14),
    (145, 19), (145, 20), (145, 21), (145, 22), (145, 25), (145, 26), (145, 29), (145, 30),
    (145, 31), (145, 32), (145, 33), (145, 35), (145, 36), (145, 38), (145, 39), (145, 61),
    (145, 63)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives1152.representative1152,
    Representatives1152.representative1153, Representatives1152.representative1154,
    Representatives1152.representative1155, Representatives1152.representative1156,
    Representatives1152.representative1157, Representatives1152.representative1158,
    Representatives1152.representative1159, Representatives1152.representative1160,
    Representatives1152.representative1161, Representatives1152.representative1162,
    Representatives1152.representative1163, Representatives1152.representative1164,
    Representatives1152.representative1165, Representatives1152.representative1166,
    Representatives1152.representative1167]
  coordinates := #[(145, 64), (145, 65), (145, 66), (145, 69), (145, 71), (145, 72), (145, 73),
    (145, 74), (145, 75), (145, 133), (145, 136), (145, 138), (145, 142), (145, 145), (145,
    146), (145, 148)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152]

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block111
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block111 -/
section
/- EN.Certificate.ReplayFlagActions.Block111.PackedCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111



open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "641759672770980187719639625171014575520072223977638289260291665968065\
    6002718224588705471948829256372703136411295292312370443636598136167781455021427409973334\
    0670061293802312855500337866636100716937033546761250849729325986781089055151448731987669\
    0926677233499775981048363841543989666241187240463157330921427844354228157782618157603835\
    104553093493352576521296249095171")
    ,
    (certificateNumeral% "663799662251185378196503775534049575680999367081427435607411990572110\
    0405445309869028889297916886246086433736767469412208671474327094849731163459740200067232\
    4030884101003315574953964811750990142519431566319151125339661939787833659764983306720731\
    1025776684303017121903649829026529357047703971049033548682060406388667884386178850523512\
    099124807789154925035880802484736")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (0 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (1 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (2 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (3 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (4 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (5 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (6 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (7 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (8 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (9 : Fin ((152 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((152 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 152,
    packedImage 8 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g
  · exact packedPart3 g
  · exact packedPart4 g
  · exact packedPart5 g
  · exact packedPart6 g
  · exact packedPart7 g
  · exact packedPart8 g
  · exact packedPart9 g

end EN.Certificate.ReplayFlagActions.Block111
end
end

/- EN.Certificate.ReplayFlagActions.Block111.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111


open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:1;1:00100;1:100100;2:;3:;4:;5:;6:;\
    5:1;6:1;7:;8:;9:;8:1;9:1;10:;11:;3:00100;4:00100;8:00100;9:00100;8:100100;9:100100;5:00100\
    \x3b6:00100;5:100100;6:100100;7:00100;10:00100;11:00100;12:;13:;13:1;14:;13:00100;13:10010\
    0;14:00100;15:;16:;17:;18:;19:;20:;21:;18:00100;19:00100;20:00100;21:00100;22:;23:;24:;25:\
    \x3b26:;27:;28:;29:;30:;31:;32:;25:00100;29:00100;30:00100;26:00100;27:00100;28:00100;31:0\
    0100;32:00100;33:;34:;35:;36:;34:00100;35:00100;36:00100;37:;38:;16:1;17:1;20:1;21:1;18:1;\
    19:1;20:100100;21:100100;18:100100;19:100100;22:1;23:1;24:1;25:1;27:1;26:1;28:1;30:1;29:1;\
    31:1;32:1;25:100100;30:100100;29:100100;27:100100;26:100100;28:100100;31:100100;32:100100;\
    33:1;35:1;34:1;36:1;35:100100;34:100100;36:100100;37:1;38:1;39:;40:;40:1;40:00100;40:10010\
    0;41:;42:;42:1;43:;44:;44:1;45:;46:;46:1;47:;48:;48:1;43:00100;46:00100;46:100100;44:00100\
    \x3b44:100100;45:00100;47:00100;48:00100;48:100100;49:;50:;50:1;51:;50:00100;50:100100;51:\
    00100;52:;53:;53:1"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 152) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 152, RouteRow000Check j :=
  Scan000325.checkRow (w := 152) RouteRow000 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 152) :
    let route := (RouteRow000[j.val]?).getD default
    gluing (present := flagsPresent) ((0 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow000OK j
  unfold RouteRow000Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (0 : Fin 152).val = 0 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((0 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "54:;55:;55:1;56:;56:1;57:;58:;59:;60:;61:;\
    60:1;61:1;62:;63:;64:;63:1;64:1;65:;66:;67:;68:;69:;70:;69:1;70:1;71:;72:;71:1;72:1;73:;74\
    :;75:;76:;77:;77:1;78:;79:;79:1;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94\
    :;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:;105:;106:;107:;108:;109:;110:;111:;112:;113\
    :;114:;115:;116:;117:;118:;119:;82:1;83:1;86:1;87:1;84:1;85:1;90:1;91:1;88:1;89:1;92:1;93:\
    1;94:1;95:1;97:1;96:1;98:1;100:1;99:1;101:1;102:1;103:1;105:1;104:1;107:1;106:1;108:1;109:\
    1;110:1;111:1;113:1;112:1;114:1;116:1;115:1;117:1;118:1;119:1;120:;121:;121:1;122:;122:1;1\
    23:;124:;124:1;125:;126:;126:1;127:;128:;128:1;129:;130:;130:1;131:;132:;132:1;133:;133:1;\
    134:;135:;136:;136:1;137:;138:;138:1;139:;140:;140:1;141:;142:;143:;143:1"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 152) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (6, 0 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 152, RouteRow006Check j :=
  Scan000325.checkRow (w := 152) RouteRow006 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (6, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 152) :
    let route := (RouteRow006[j.val]?).getD default
    gluing (present := flagsPresent) ((6 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow006OK j
  unfold RouteRow006Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (6 : Fin 152).val = 6 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((6 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "144:;145:;145:1;146:;146:1;147:;148:;149:;\
    150:;151:;150:1;151:1;152:;153:;154:;153:1;154:1;155:;156:;157:;158:;159:;160:;159:1;160:1\
    \x3b161:;162:;161:1;162:1;163:;164:;165:;166:;167:;167:1;168:;169:;169:1;170:;171:;172:;17\
    3:;174:;175:;176:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;188:;189:;190:;19\
    1:;192:;193:;194:;195:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;20\
    9:;172:1;173:1;176:1;177:1;174:1;175:1;180:1;181:1;178:1;179:1;182:1;183:1;184:1;185:1;187\
    :1;186:1;188:1;190:1;189:1;191:1;192:1;193:1;195:1;194:1;197:1;196:1;198:1;199:1;200:1;201\
    :1;203:1;202:1;204:1;206:1;205:1;207:1;208:1;209:1;210:;211:;211:1;212:;212:1;213:;214:;21\
    4:1;215:;216:;216:1;217:;218:;218:1;219:;220:;220:1;221:;222:;222:1;223:;223:1;224:;225:;2\
    26:;226:1;227:;228:;228:1;229:;230:;230:1;231:;232:;233:;233:1"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 152) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (7, 0 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 152, RouteRow007Check j :=
  Scan000325.checkRow (w := 152) RouteRow007 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (7, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 152) :
    let route := (RouteRow007[j.val]?).getD default
    gluing (present := flagsPresent) ((7 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow007OK j
  unfold RouteRow007Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (7 : Fin 152).val = 7 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((7 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "234:;234:0010;234:10010;235:;235:1;235:0010;23\
    6:;237:;236:0010;237:0010;236:10010;237:10010;238:;239:;240:;239:1;240:1;239:0010;240:0010;241\
    :;242:;243:;244:;243:1;244:1;245:;246:;245:1;246:1;247:;248:;249:;250:;251:;251:1;252:;253:;25\
    3:1;254:;255:;243:01000;244:01000;241:0010;242:0010;243:0010;244:0010;245:01000;246:01000;248:\
    0010;249:0010;245:0010;246:0010;247:0010;251:01000;250:0010;251:0010;252:0010;253:01000;255:00\
    10;253:0010;254:0010;256:;256:01000;257:;258:;259:;260:;259:01000;260:01000;261:;261:01000;262\
    :;263:;264:;265:;266:;265:01000;266:01000;243:101000;244:101000;243:10010;244:10010;241:10010;\
    242:10010;248:10010;249:10010;245:101000;246:101000;245:10010;246:10010;247:10010;251:101000;2\
    51:10010;250:10010;252:10010;255:10010;253:101000;253:10010;254:10010;256:1;257:1;256:101000;2\
    59:1;258:1;260:1;259:101000;260:101000;261:1;262:1;261:101000;263:1;265:1;264:1;266:1;265:1010\
    00;266:101000;257:0010;256:0010;256:10010;259:0010;259:10010;258:0010;260:0010;260:10010;262:0\
    010;261:0010;261:10010;263:0010;265:0010;265:10010;264:0010;266:0010;266:10010;267:;267:0010;2\
    67:10010;268:;268:1;269:;268:0010;269:0010;269:10010;270:;270:0010;270:10010;271:;272:;272:1;2\
    73:;272:0010;273:0010;273:10010"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 152) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (12, 0 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 152, RouteRow012Check j :=
  Scan000325.checkRow (w := 152) RouteRow012 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (12, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 152) :
    let route := (RouteRow012[j.val]?).getD default
    gluing (present := flagsPresent) ((12 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow012OK j
  unfold RouteRow012Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (12 : Fin 152).val = 12 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((12 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block111
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111


open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "274:;274:01000;275:;276:;277:;277:01000;27\
    8:;279:;278:01000;279:01000;280:;281:;282:;283:;284:;285:;286:;285:01000;286:01000;287:;28\
    8:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301:;302:;303:;304:;305:;30\
    6:;307:;289:01000;290:01000;287:01000;288:01000;291:01000;292:01000;293:01000;294:01000;29\
    8:01000;299:01000;295:01000;296:01000;297:01000;301:01000;300:01000;302:01000;303:01000;30\
    4:01000;307:01000;305:01000;306:01000;308:;308:01000;309:;310:;311:;312:;311:01000;312:010\
    00;313:;313:01000;314:;315:;316:;317:;318:;317:01000;318:01000;319:;320:;319:01000;320:010\
    00;321:;322:;323:;324:;325:;326:;325:01000;326:01000;327:;328:;328:01000;329:;330:;331:;33\
    2:;332:01000;333:;334:;335:;336:;337:;338:;339:;340:;341:;342:;343:;344:;345:;346:;347:;34\
    8:;349:;350:;335:01000;334:01000;336:01000;337:01000;340:01000;338:01000;339:01000;341:010\
    00;343:01000;342:01000;344:01000;345:01000;346:01000;349:01000;347:01000;348:01000;350:010\
    00;351:;351:01000;352:;353:;354:;355:;354:01000;355:01000;356:;357:;357:01000;358:;359:;36\
    0:;361:;362:;361:01000;362:01000;363:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 152) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (13, 0 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 152, RouteRow013Check j :=
  Scan000325.checkRow (w := 152) RouteRow013 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (13, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 152) :
    let route := (RouteRow013[j.val]?).getD default
    gluing (present := flagsPresent) ((13 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow013OK j
  unfold RouteRow013Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (13 : Fin 152).val = 13 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((13 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "364:;364:01000;365:;366:;367:;367:01000;36\
    8:;369:;368:01000;369:01000;370:;371:;372:;373:;374:;375:;376:;375:01000;376:01000;377:;37\
    8:;379:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;394:;395:;39\
    6:;397:;379:01000;380:01000;377:01000;378:01000;381:01000;382:01000;383:01000;384:01000;38\
    8:01000;389:01000;385:01000;386:01000;387:01000;391:01000;390:01000;392:01000;393:01000;39\
    4:01000;397:01000;395:01000;396:01000;398:;398:01000;399:;400:;401:;402:;401:01000;402:010\
    00;403:;403:01000;404:;405:;406:;407:;408:;407:01000;408:01000;409:;410:;409:01000;410:010\
    00;411:;412:;413:;414:;415:;416:;415:01000;416:01000;417:;418:;418:01000;419:;420:;421:;42\
    2:;422:01000;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;433:;434:;435:;436:;437:;43\
    8:;439:;440:;425:01000;424:01000;426:01000;427:01000;430:01000;428:01000;429:01000;431:010\
    00;433:01000;432:01000;434:01000;435:01000;436:01000;439:01000;437:01000;438:01000;440:010\
    00;441:;441:01000;442:;443:;444:;445:;444:01000;445:01000;446:;447:;447:01000;448:;449:;45\
    0:;451:;452:;451:01000;452:01000;453:"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 152) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (14, 0 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 152, RouteRow014Check j :=
  Scan000325.checkRow (w := 152) RouteRow014 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (14, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 152) :
    let route := (RouteRow014[j.val]?).getD default
    gluing (present := flagsPresent) ((14 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow014OK j
  unfold RouteRow014Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (14 : Fin 152).val = 14 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((14 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "454:;455:;455:1;455:00100;455:100100;456:;\
    457:;458:;459:;460:;459:1;460:1;461:;462:;463:;462:1;463:1;464:;465:;457:00100;458:00100;4\
    62:00100;463:00100;462:100100;463:100100;459:00100;460:00100;459:100100;460:100100;461:001\
    00;464:00100;465:00100;466:;467:;467:1;468:;467:00100;467:100100;468:00100;469:;470:;471:;\
    472:;473:;474:;475:;472:00100;473:00100;474:00100;475:00100;476:;477:;478:;479:;480:;481:;\
    482:;483:;484:;485:;486:;479:00100;483:00100;484:00100;480:00100;481:00100;482:00100;485:0\
    0100;486:00100;487:;488:;489:;490:;488:00100;489:00100;490:00100;491:;492:;470:1;471:1;474\
    :1;475:1;472:1;473:1;474:100100;475:100100;472:100100;473:100100;476:1;477:1;478:1;479:1;4\
    81:1;480:1;482:1;484:1;483:1;485:1;486:1;479:100100;484:100100;483:100100;481:100100;480:1\
    00100;482:100100;485:100100;486:100100;487:1;489:1;488:1;490:1;489:100100;488:100100;490:1\
    00100;491:1;492:1;493:;494:;494:1;494:00100;494:100100;495:;496:;496:1;497:;498:;498:1;499\
    :;500:;500:1;501:;502:;502:1;497:00100;500:00100;500:100100;498:00100;498:100100;499:00100\
    \x3b501:00100;502:00100;502:100100;503:;504:;504:1;505:;504:00100;504:100100;505:00100;506\
    :;507:;507:1"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 152) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (32, 0 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 152, RouteRow032Check j :=
  Scan000325.checkRow (w := 152) RouteRow032 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (32, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 152) :
    let route := (RouteRow032[j.val]?).getD default
    gluing (present := flagsPresent) ((32 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow032OK j
  unfold RouteRow032Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (32 : Fin 152).val = 32 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((32 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "508:;509:;510:;511:;512:;513:;514:;515:;51\
    6:;517:;518:;519:;520:;521:;522:;523:;524:;525:;526:;527:;528:;529:;530:;531:;532:;533:;53\
    4:;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;549:;550:;551:;55\
    2:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;567:;568:;569:;57\
    0:;571:;572:;573:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;58\
    8:;589:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;602:;603:;604:;605:;60\
    6:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;619:;620:;621:;622:;623:;62\
    4:;625:;626:;627:;628:;629:;630:;631:;632:;633:;634:;635:;636:;637:;638:;639:;640:;641:;64\
    2:;643:;644:;645:;646:;647:;648:;649:;650:;651:;652:;653:;654:;655:;656:;657:;658:;659:"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 152) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (33, 0 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 152, RouteRow033Check j :=
  Scan000325.checkRow (w := 152) RouteRow033 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (33, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 152) :
    let route := (RouteRow033[j.val]?).getD default
    gluing (present := flagsPresent) ((33 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow033OK j
  unfold RouteRow033Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (33 : Fin 152).val = 33 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((33 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block111
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111


open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "660:;661:;661:1;662:;662:1;663:;664:;665:;\
    666:;667:;666:1;667:1;668:;669:;670:;669:1;670:1;671:;672:;673:;674:;675:;676:;675:1;676:1\
    \x3b677:;678:;677:1;678:1;679:;680:;681:;682:;683:;683:1;684:;685:;685:1;686:;687:;688:;68\
    9:;690:;691:;692:;693:;694:;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;70\
    7:;708:;709:;710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;724:;72\
    5:;688:1;689:1;692:1;693:1;690:1;691:1;696:1;697:1;694:1;695:1;698:1;699:1;700:1;701:1;703\
    :1;702:1;704:1;706:1;705:1;707:1;708:1;709:1;711:1;710:1;713:1;712:1;714:1;715:1;716:1;717\
    :1;719:1;718:1;720:1;722:1;721:1;723:1;724:1;725:1;726:;727:;727:1;728:;728:1;729:;730:;73\
    0:1;731:;732:;732:1;733:;734:;734:1;735:;736:;736:1;737:;738:;738:1;739:;739:1;740:;741:;7\
    42:;742:1;743:;744:;744:1;745:;746:;746:1;747:;748:;749:;749:1"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 152) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (35, 0 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 152, RouteRow035Check j :=
  Scan000325.checkRow (w := 152) RouteRow035 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (35, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 152) :
    let route := (RouteRow035[j.val]?).getD default
    gluing (present := flagsPresent) ((35 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow035OK j
  unfold RouteRow035Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (35 : Fin 152).val = 35 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((35 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "750:;751:;751:1;751:00100;751:100100;752:;\
    753:;754:;755:;756:;755:1;756:1;757:;758:;759:;758:1;759:1;760:;761:;753:00100;754:00100;7\
    58:00100;759:00100;758:100100;759:100100;755:00100;756:00100;755:100100;756:100100;757:001\
    00;760:00100;761:00100;762:;763:;763:1;764:;763:00100;763:100100;764:00100;765:;766:;767:;\
    768:;769:;770:;771:;768:00100;769:00100;770:00100;771:00100;772:;773:;774:;775:;776:;777:;\
    778:;779:;780:;781:;782:;775:00100;779:00100;780:00100;776:00100;777:00100;778:00100;781:0\
    0100;782:00100;783:;784:;785:;786:;784:00100;785:00100;786:00100;787:;788:;766:1;767:1;770\
    :1;771:1;768:1;769:1;770:100100;771:100100;768:100100;769:100100;772:1;773:1;774:1;775:1;7\
    77:1;776:1;778:1;780:1;779:1;781:1;782:1;775:100100;780:100100;779:100100;777:100100;776:1\
    00100;778:100100;781:100100;782:100100;783:1;785:1;784:1;786:1;785:100100;784:100100;786:1\
    00100;787:1;788:1;789:;790:;790:1;790:00100;790:100100;791:;792:;792:1;793:;794:;794:1;795\
    :;796:;796:1;797:;798:;798:1;793:00100;796:00100;796:100100;794:00100;794:100100;795:00100\
    \x3b797:00100;798:00100;798:100100;799:;800:;800:1;801:;800:00100;800:100100;801:00100;802\
    :;803:;803:1"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 152) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (39, 0 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 152, RouteRow039Check j :=
  Scan000325.checkRow (w := 152) RouteRow039 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (39, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 152) :
    let route := (RouteRow039[j.val]?).getD default
    gluing (present := flagsPresent) ((39 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow039OK j
  unfold RouteRow039Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (39 : Fin 152).val = 39 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((39 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "804:;805:;806:;805:00100;806:00100;807:;80\
    8:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;820:;808:00100;809:00100;815:001\
    00;816:00100;817:00100;818:00100;810:00100;811:00100;812:00100;813:00100;814:00100;819:001\
    00;820:00100;821:;822:;823:;824:;822:00100;823:00100;824:00100;825:;826:;827:;828:;829:;83\
    0:;831:;828:00100;829:00100;830:00100;831:00100;832:;833:;834:;835:;836:;837:;838:;839:;84\
    0:;841:;842:;835:00100;839:00100;840:00100;836:00100;837:00100;838:00100;841:00100;842:001\
    00;843:;844:;845:;846:;844:00100;845:00100;846:00100;847:;848:;849:;850:;851:;852:;853:;85\
    4:;851:00100;852:00100;853:00100;854:00100;855:;856:;857:;858:;859:;860:;861:;862:;863:;86\
    4:;865:;858:00100;862:00100;863:00100;859:00100;860:00100;861:00100;864:00100;865:00100;86\
    6:;867:;868:;869:;867:00100;868:00100;869:00100;870:;871:;872:;873:;874:;873:00100;874:001\
    00;875:;876:;877:;878:;879:;880:;881:;882:;883:;884:;885:;886:;878:00100;882:00100;883:001\
    00;879:00100;880:00100;881:00100;884:00100;885:00100;886:00100;887:;888:;889:;890:;888:001\
    00;889:00100;890:00100;891:;892:;893:"

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 152) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (69, 0 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 152, RouteRow069Check j :=
  Scan000325.checkRow (w := 152) RouteRow069 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (69, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow069Valid (j : Fin 152) :
    let route := (RouteRow069[j.val]?).getD default
    gluing (present := flagsPresent) ((69 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow069OK j
  unfold RouteRow069Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (69 : Fin 152).val = 69 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((69 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 2) := doubleRoutes% "894:;894:01000;895:;896:;897:;897:01000;89\
    8:;899:;898:01000;899:01000;900:;901:;902:;903:;904:;905:;906:;905:01000;906:01000;907:;90\
    8:;909:;910:;911:;912:;913:;914:;915:;916:;917:;918:;919:;920:;921:;922:;923:;924:;925:;92\
    6:;927:;909:01000;910:01000;907:01000;908:01000;911:01000;912:01000;913:01000;914:01000;91\
    8:01000;919:01000;915:01000;916:01000;917:01000;921:01000;920:01000;922:01000;923:01000;92\
    4:01000;927:01000;925:01000;926:01000;928:;928:01000;929:;930:;931:;932:;931:01000;932:010\
    00;933:;933:01000;934:;935:;936:;937:;938:;937:01000;938:01000;939:;940:;939:01000;940:010\
    00;941:;942:;943:;944:;945:;946:;945:01000;946:01000;947:;948:;948:01000;949:;950:;951:;95\
    2:;952:01000;953:;954:;955:;956:;957:;958:;959:;960:;961:;962:;963:;964:;965:;966:;967:;96\
    8:;969:;970:;955:01000;954:01000;956:01000;957:01000;960:01000;958:01000;959:01000;961:010\
    00;963:01000;962:01000;964:01000;965:01000;966:01000;969:01000;967:01000;968:01000;970:010\
    00;971:;971:01000;972:;973:;974:;975:;974:01000;975:01000;976:;977:;977:01000;978:;979:;98\
    0:;981:;982:;981:01000;982:01000;983:"

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 152) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (71, 0 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 152, RouteRow071Check j :=
  Scan000325.checkRow (w := 152) RouteRow071 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (71, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow071Valid (j : Fin 152) :
    let route := (RouteRow071[j.val]?).getD default
    gluing (present := flagsPresent) ((71 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow071OK j
  unfold RouteRow071Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (71 : Fin 152).val = 71 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((71 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block111
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111


open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 2) := doubleRoutes% "984:;984:01000;985:;986:;987:;987:01000;98\
    8:;989:;988:01000;989:01000;990:;991:;992:;993:;994:;995:;996:;995:01000;996:01000;997:;99\
    8:;999:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013\
    :;1014:;1015:;1016:;1017:;999:01000;1000:01000;997:01000;998:01000;1001:01000;1002:01000;1\
    003:01000;1004:01000;1008:01000;1009:01000;1005:01000;1006:01000;1007:01000;1011:01000;101\
    0:01000;1012:01000;1013:01000;1014:01000;1017:01000;1015:01000;1016:01000;1018:;1018:01000\
    \x3b1019:;1020:;1021:;1022:;1021:01000;1022:01000;1023:;1023:01000;1024:;1025:;1026:;1027:\
    \x3b1028:;1027:01000;1028:01000;1029:;1030:;1029:01000;1030:01000;1031:;1032:;1033:;1034:;\
    1035:;1036:;1035:01000;1036:01000;1037:;1038:;1038:01000;1039:;1040:;1041:;1042:;1042:0100\
    0;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;1056:;1057\
    :;1058:;1059:;1060:;1045:01000;1044:01000;1046:01000;1047:01000;1050:01000;1048:01000;1049\
    :01000;1051:01000;1053:01000;1052:01000;1054:01000;1055:01000;1056:01000;1059:01000;1057:0\
    1000;1058:01000;1060:01000;1061:;1061:01000;1062:;1063:;1064:;1065:;1064:01000;1065:01000;\
    1066:;1067:;1067:01000;1068:;1069:;1070:;1071:;1072:;1071:01000;1072:01000;1073:"

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 152) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (72, 0 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 152, RouteRow072Check j :=
  Scan000325.checkRow (w := 152) RouteRow072 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (72, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow072Valid (j : Fin 152) :
    let route := (RouteRow072[j.val]?).getD default
    gluing (present := flagsPresent) ((72 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow072OK j
  unfold RouteRow072Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (72 : Fin 152).val = 72 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((72 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 142. -/
def RouteRow142 : Array (Route 2) := doubleRoutes% "1074:;1075:;1075:1;1075:00100;1075:100100;\
    1076:;1077:;1078:;1079:;1080:;1079:1;1080:1;1081:;1082:;1083:;1082:1;1083:1;1084:;1085:;10\
    77:00100;1078:00100;1082:00100;1083:00100;1082:100100;1083:100100;1079:00100;1080:00100;10\
    79:100100;1080:100100;1081:00100;1084:00100;1085:00100;1086:;1087:;1087:1;1088:;1087:00100\
    \x3b1087:100100;1088:00100;1089:;1090:;1091:;1092:;1093:;1094:;1095:;1092:00100;1093:00100\
    \x3b1094:00100;1095:00100;1096:;1097:;1098:;1099:;1100:;1101:;1102:;1103:;1104:;1105:;1106\
    :;1099:00100;1103:00100;1104:00100;1100:00100;1101:00100;1102:00100;1105:00100;1106:00100;\
    1107:;1108:;1109:;1110:;1108:00100;1109:00100;1110:00100;1111:;1112:;1090:1;1091:1;1094:1;\
    1095:1;1092:1;1093:1;1094:100100;1095:100100;1092:100100;1093:100100;1096:1;1097:1;1098:1;\
    1099:1;1101:1;1100:1;1102:1;1104:1;1103:1;1105:1;1106:1;1099:100100;1104:100100;1103:10010\
    0;1101:100100;1100:100100;1102:100100;1105:100100;1106:100100;1107:1;1109:1;1108:1;1110:1;\
    1109:100100;1108:100100;1110:100100;1111:1;1112:1;1113:;1114:;1114:1;1114:00100;1114:10010\
    0;1115:;1116:;1116:1;1117:;1118:;1118:1;1119:;1120:;1120:1;1121:;1122:;1122:1;1117:00100;1\
    120:00100;1120:100100;1118:00100;1118:100100;1119:00100;1121:00100;1122:00100;1122:100100;\
    1123:;1124:;1124:1;1125:;1124:00100;1124:100100;1125:00100;1126:;1127:;1127:1"

/-- The route validity condition for a column of row 142. -/
abbrev RouteRow142Check (j : Fin 152) : Prop :=
  let route := (RouteRow142[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (142, 0 + j.val) = true

theorem RouteRow142OK : ∀ j : Fin 152, RouteRow142Check j :=
  Scan000325.checkRow (w := 152) RouteRow142 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (142, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow142Valid (j : Fin 152) :
    let route := (RouteRow142[j.val]?).getD default
    gluing (present := flagsPresent) ((142 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow142OK j
  unfold RouteRow142Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (142 : Fin 152).val = 142 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((142 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "1128:;1128:0010;1128:10010;1129:;1129:1;1129:0\
    010;1130:;1131:;1130:0010;1131:0010;1130:10010;1131:10010;1132:;1133:;1134:;1133:1;1134:1;1133\
    :0010;1134:0010;1135:;1136:;1137:;1138:;1137:1;1138:1;1139:;1140:;1139:1;1140:1;1141:;1142:;11\
    43:;1144:;1145:;1145:1;1146:;1147:;1147:1;1148:;1149:;1137:01000;1138:01000;1135:0010;1136:001\
    0;1137:0010;1138:0010;1139:01000;1140:01000;1142:0010;1143:0010;1139:0010;1140:0010;1141:0010;\
    1145:01000;1144:0010;1145:0010;1146:0010;1147:01000;1149:0010;1147:0010;1148:0010;1150:;1150:0\
    1000;1151:;1152:;1153:;1154:;1153:01000;1154:01000;1155:;1155:01000;1156:;1157:;1158:;1159:;11\
    60:;1159:01000;1160:01000;1137:101000;1138:101000;1137:10010;1138:10010;1135:10010;1136:10010;\
    1142:10010;1143:10010;1139:101000;1140:101000;1139:10010;1140:10010;1141:10010;1145:101000;114\
    5:10010;1144:10010;1146:10010;1149:10010;1147:101000;1147:10010;1148:10010;1150:1;1151:1;1150:\
    101000;1153:1;1152:1;1154:1;1153:101000;1154:101000;1155:1;1156:1;1155:101000;1157:1;1159:1;11\
    58:1;1160:1;1159:101000;1160:101000;1151:0010;1150:0010;1150:10010;1153:0010;1153:10010;1152:0\
    010;1154:0010;1154:10010;1156:0010;1155:0010;1155:10010;1157:0010;1159:0010;1159:10010;1158:00\
    10;1160:0010;1160:10010;1161:;1161:0010;1161:10010;1162:;1162:1;1163:;1162:0010;1163:0010;1163\
    :10010;1164:;1164:0010;1164:10010;1165:;1166:;1166:1;1167:;1166:0010;1167:0010;1167:10010"

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 152) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (145, 0 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 152, RouteRow145Check j :=
  Scan000325.checkRow (w := 152) RouteRow145 (fun j route =>
    packedRouteOK 152 8 32 packedImages representativePages fallbackCoordinates route
    (145, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow145Valid (j : Fin 152) :
    let route := (RouteRow145[j.val]?).getD default
    gluing (present := flagsPresent) ((145 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow145OK j
  unfold RouteRow145Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  have baseValue : (145 : Fin 152).val = 145 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 8 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32 representativePages
    fallbackRepresentative _
    ((145 : Fin 152).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block111
end
end
end
end

/- EN.Certificate.ReplayFlagActions.Block111.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block111



open EN.Certificate.ReplayGluingRows.Block111 VerifiedFlagAction

/-- The base positions and action digits for all row routes. -/
def firstRoutes : Array (Fin 15 × List (Fin 2)) := #[(0, []), (0, [1, 0]), (0, [0]), (0, [0, 0,
    0]), (0, [0, 1, 0]), (0, [0, 0]), (1, []), (2, []), (1, [0, 0, 1, 0]), (2, [0, 0, 1, 0]),
    (1, [1, 0, 0, 1, 0]), (2, [1, 0, 0, 1, 0]), (3, []), (4, []), (5, []), (4, [1]), (5, [1]),
    (4, [0, 0, 1, 0]), (5, [0, 0, 1, 0]), (1, [0, 0, 1, 0, 0]), (2, [0, 0, 1, 0, 0]), (4, [1, 0,
    1, 0]), (5, [1, 0, 1, 0]), (4, [0, 1, 0]), (5, [0, 1, 0]), (1, [0, 0, 0]), (2, [0, 0, 0]),
    (1, [0, 1, 0]), (2, [0, 1, 0]), (3, [0, 0, 0]), (4, [0, 0, 0]), (5, [0, 0, 0]), (6, []), (7,
    []), (7, [1]), (8, []), (7, [0, 0, 1, 0, 0]), (7, [1, 0, 0, 1, 0, 0]), (8, [0, 0, 1, 0, 0]),
    (9, []), (4, [1, 0]), (5, [1, 0]), (1, [1, 0]), (2, [1, 0]), (4, [0, 0]), (5, [0, 0]), (1, [
    0, 1, 0, 0]), (2, [0, 1, 0, 0]), (4, [0, 0, 1]), (5, [0, 0, 1]), (1, [0, 0]), (2, [0, 0]),
    (3, [0, 0]), (7, [0, 1, 0, 0, 0]), (6, [1, 0]), (7, [0, 0, 1, 0]), (8, [0, 0, 1, 0]), (7, [
    1, 0]), (9, [1, 0]), (7, [1, 0, 1]), (8, [1, 0]), (7, [1, 0, 1, 0]), (7, [0, 1, 0, 0, 1]),
    (9, [0, 0, 0]), (6, [0, 0, 0]), (7, [0, 0, 0]), (8, [0, 0, 0]), (7, [0, 1, 0, 0]), (8, [0,
    1, 0, 0]), (10, []), (10, [1, 0]), (11, []), (12, []), (10, [1, 0, 1, 0]), (11, [1, 0, 1, 0
    ]), (12, [1, 0, 1, 0]), (11, [1, 0]), (12, [1, 0]), (4, [0]), (5, [0]), (4, [0, 1]), (5, [0,
    1]), (1, [0]), (2, [0]), (4, [1, 0, 0, 1]), (5, [1, 0, 0, 1]), (1, [1, 0, 1, 0, 0]), (2, [1,
    0, 1, 0, 0]), (1, [1, 0, 0]), (2, [1, 0, 0]), (3, [0]), (7, [1, 0, 1, 0, 0, 0]), (7, [1, 0,
    0, 1, 0]), (6, [0]), (8, [1, 0, 0, 1, 0]), (9, [0]), (7, [0]), (7, [0, 1]), (8, [0]), (7, [
    0, 1, 0]), (9, [0, 1, 0]), (7, [0, 0, 1, 0, 0, 0]), (7, [1, 0, 0, 0]), (6, [0, 1, 0]), (8, [
    0, 1, 0]), (7, [1, 0, 1, 0, 0]), (8, [1, 0, 1, 0, 0]), (10, [1]), (11, [1]), (10, [0]), (12,
    [1]), (11, [0, 1, 0]), (10, [0, 1, 0]), (12, [0, 1, 0]), (11, [0]), (12, [0]), (9, [0, 0]),
    (7, [0, 0]), (7, [1, 0, 0]), (7, [0, 0, 1]), (7, [1, 0, 0, 1]), (6, [0, 0]), (8, [0, 0]),
    (8, [1, 0, 0]), (11, [0, 0, 1, 0]), (10, [1, 0, 1]), (10, [0, 1]), (12, [0, 0, 1, 0]), (11,
    [0, 0]), (11, [0, 1]), (10, [0, 0]), (12, [0, 0]), (12, [0, 1]), (11, [0, 0, 0]), (11, [0,
    0, 1]), (11, [1, 0, 0, 1]), (10, [0, 0, 0]), (10, [1, 0, 0, 0]), (12, [0, 0, 0]), (10, [0,
    0, 1]), (12, [0, 0, 1]), (12, [1, 0, 0, 1]), (13, []), (13, [1, 0]), (13, [0]), (14, []),
    (13, [0, 0, 0]), (13, [0, 1, 0]), (14, [0, 0, 0]), (13, [0, 0]), (14, [0, 0]), (14, [0])]

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 152) : Fin 15 × List (Fin 2) :=
  firstRoutes[i.val]!

/-- The base flag positions from which row routes begin. -/
def bases : Fin 15 → Fin 152 := ![0, 6, 7, 12, 13, 14, 32, 33, 35, 39, 69, 71, 72, 142, 145]

/-- The validity condition for the first step of the route at this flag. -/
abbrev firstOK (i : Fin 152) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (bases (firstRoute i).1).val

theorem firstPart0 : ∀ i : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (0 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart1 : ∀ i : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (1 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart2 : ∀ i : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (2 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart3 : ∀ i : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (3 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart4 : ∀ i : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (4 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart5 : ∀ i : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (5 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart6 : ∀ i : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (6 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart7 : ∀ i : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (7 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart8 : ∀ i : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (8 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart9 : ∀ i : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16))),
    firstOK (indexFromSlice (9 : Fin ((152 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel

theorem firstAll : ∀ i : Fin 152, firstOK i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstPart0
  · exact firstPart1
  · exact firstPart2
  · exact firstPart3
  · exact firstPart4
  · exact firstPart5
  · exact firstPart6
  · exact firstPart7
  · exact firstPart8
  · exact firstPart9

/-- The cell routes for the selected base flag positions. -/
def routeRows : Fin 15 → Array (Route 2) := ![RouteRow000, RouteRow006, RouteRow007,
    RouteRow012, RouteRow013, RouteRow014, RouteRow032, RouteRow033, RouteRow035, RouteRow039,
    RouteRow069, RouteRow071, RouteRow072, RouteRow142, RouteRow145]

/-- The output serialization keys for a flag-pair cell on a base row. -/
def rowKeys (a : Fin 15) (j : Fin 152) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative
    ((routeRows a)[j.val]?.getD default)).keys

theorem rowKeys_eq (a : Fin 15) (j : Fin 152) :
    gluing (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (rowKeys a j) := by
  fin_cases a
  · exact RouteRow000Valid j
  · exact RouteRow006Valid j
  · exact RouteRow007Valid j
  · exact RouteRow012Valid j
  · exact RouteRow013Valid j
  · exact RouteRow014Valid j
  · exact RouteRow032Valid j
  · exact RouteRow033Valid j
  · exact RouteRow035Valid j
  · exact RouteRow039Valid j
  · exact RouteRow069Valid j
  · exact RouteRow071Valid j
  · exact RouteRow072Valid j
  · exact RouteRow142Valid j
  · exact RouteRow145Valid j

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 152) : List PatternKey :=
  rowKeys (firstRoute i).1 (sizedRun flagsSize actions (firstRoute i).2 j j).2

private theorem gluingOfSizedRow {certificate : CertificateBlock} {r : TypeKey}
    {present : ∀ i : Fin certificate.flags.size, (decodeFlag r certificate.flags[i.val]).isSome}
    {size n : ℕ} (sizeEq : certificate.flags.size = size)
    (action : Fin n → VerifiedFlagAction certificate r present)
    (moves : List (Fin n)) (i a : Fin size)
    (first : (sizedRun sizeEq action moves i i).1 = a) (lookup : Fin size → List PatternKey)
    (row : ∀ k, gluing (present := present) (a.cast sizeEq.symm, k.cast sizeEq.symm) =
      some (lookup k)) (j : Fin size) :
    gluing (present := present) (i.cast sizeEq.symm, j.cast sizeEq.symm) =
      some (lookup (sizedRun sizeEq action moves j j).2) := by
  subst size
  exact gluing_of_row action moves i a first lookup row j

theorem keys_eq (i j : Fin 152) (_h : i ≤ j) :
    gluing (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm) =
      some (keys i j) :=
  gluingOfSizedRow flagsSize actions (firstRoute i).2 i (bases (firstRoute i).1)
    (Fin.ext (firstAll i)) (rowKeys (firstRoute i).1) (rowKeys_eq (firstRoute i).1) j

end EN.Certificate.ReplayFlagActions.Block111
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block111 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block111


open EN.Certificate.ReplayFlagActions.Block111 (flagsSize)


/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block111.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block111.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block111.keys (i.cast flagsSize) (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block111.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block111.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block111.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block111.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block111.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block111.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block111
end
end
end
