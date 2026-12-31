/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.PackedCoordinates
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages00000To02016
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages02048To04064
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages04096To06112
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages06144To08160
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages08192To10208
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages10240To12256
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages12288To14304
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages14336To16352
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages16384To18400
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages18432To20448
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages20480To22496
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages22528To24544
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.Pages24576To24832

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
344. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block344.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block344



open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction

/-- Consecutive representative batches, part 0. -/
def representativesChunk0 : Array (Array (Representative block root flagsPresent)) := #[
  Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart,
    Representatives0192.representativesPart, Representatives0224.representativesPart,
    Representatives0256.representativesPart, Representatives0288.representativesPart,
    Representatives0320.representativesPart, Representatives0352.representativesPart,
    Representatives0384.representativesPart, Representatives0416.representativesPart,
    Representatives0448.representativesPart, Representatives0480.representativesPart,
    Representatives0512.representativesPart, Representatives0544.representativesPart,
    Representatives0576.representativesPart, Representatives0608.representativesPart,
    Representatives0640.representativesPart, Representatives0672.representativesPart,
    Representatives0704.representativesPart, Representatives0736.representativesPart,
    Representatives0768.representativesPart, Representatives0800.representativesPart,
    Representatives0832.representativesPart, Representatives0864.representativesPart,
    Representatives0896.representativesPart, Representatives0928.representativesPart,
    Representatives0960.representativesPart, Representatives0992.representativesPart,
    Representatives1024.representativesPart, Representatives1056.representativesPart,
    Representatives1088.representativesPart, Representatives1120.representativesPart,
    Representatives1152.representativesPart, Representatives1184.representativesPart,
    Representatives1216.representativesPart, Representatives1248.representativesPart,
    Representatives1280.representativesPart, Representatives1312.representativesPart,
    Representatives1344.representativesPart, Representatives1376.representativesPart,
    Representatives1408.representativesPart, Representatives1440.representativesPart,
    Representatives1472.representativesPart, Representatives1504.representativesPart,
    Representatives1536.representativesPart, Representatives1568.representativesPart,
    Representatives1600.representativesPart, Representatives1632.representativesPart,
    Representatives1664.representativesPart, Representatives1696.representativesPart,
    Representatives1728.representativesPart, Representatives1760.representativesPart,
    Representatives1792.representativesPart, Representatives1824.representativesPart,
    Representatives1856.representativesPart, Representatives1888.representativesPart,
    Representatives1920.representativesPart, Representatives1952.representativesPart,
    Representatives1984.representativesPart, Representatives2016.representativesPart,
    Representatives2048.representativesPart, Representatives2080.representativesPart,
    Representatives2112.representativesPart, Representatives2144.representativesPart,
    Representatives2176.representativesPart, Representatives2208.representativesPart,
    Representatives2240.representativesPart, Representatives2272.representativesPart,
    Representatives2304.representativesPart, Representatives2336.representativesPart,
    Representatives2368.representativesPart, Representatives2400.representativesPart,
    Representatives2432.representativesPart, Representatives2464.representativesPart,
    Representatives2496.representativesPart, Representatives2528.representativesPart,
    Representatives2560.representativesPart, Representatives2592.representativesPart,
    Representatives2624.representativesPart, Representatives2656.representativesPart,
    Representatives2688.representativesPart, Representatives2720.representativesPart,
    Representatives2752.representativesPart, Representatives2784.representativesPart,
    Representatives2816.representativesPart, Representatives2848.representativesPart,
    Representatives2880.representativesPart, Representatives2912.representativesPart,
    Representatives2944.representativesPart, Representatives2976.representativesPart,
    Representatives3008.representativesPart, Representatives3040.representativesPart,
    Representatives3072.representativesPart, Representatives3104.representativesPart,
    Representatives3136.representativesPart, Representatives3168.representativesPart,
    Representatives3200.representativesPart, Representatives3232.representativesPart,
    Representatives3264.representativesPart, Representatives3296.representativesPart,
    Representatives3328.representativesPart, Representatives3360.representativesPart,
    Representatives3392.representativesPart, Representatives3424.representativesPart,
    Representatives3456.representativesPart, Representatives3488.representativesPart,
    Representatives3520.representativesPart, Representatives3552.representativesPart,
    Representatives3584.representativesPart, Representatives3616.representativesPart,
    Representatives3648.representativesPart, Representatives3680.representativesPart,
    Representatives3712.representativesPart, Representatives3744.representativesPart,
    Representatives3776.representativesPart, Representatives3808.representativesPart,
    Representatives3840.representativesPart, Representatives3872.representativesPart,
    Representatives3904.representativesPart, Representatives3936.representativesPart,
    Representatives3968.representativesPart, Representatives4000.representativesPart,
    Representatives4032.representativesPart, Representatives4064.representativesPart,
    Representatives4096.representativesPart, Representatives4128.representativesPart,
    Representatives4160.representativesPart, Representatives4192.representativesPart,
    Representatives4224.representativesPart, Representatives4256.representativesPart,
    Representatives4288.representativesPart, Representatives4320.representativesPart,
    Representatives4352.representativesPart, Representatives4384.representativesPart,
    Representatives4416.representativesPart, Representatives4448.representativesPart,
    Representatives4480.representativesPart, Representatives4512.representativesPart,
    Representatives4544.representativesPart, Representatives4576.representativesPart,
    Representatives4608.representativesPart, Representatives4640.representativesPart,
    Representatives4672.representativesPart, Representatives4704.representativesPart,
    Representatives4736.representativesPart, Representatives4768.representativesPart,
    Representatives4800.representativesPart, Representatives4832.representativesPart,
    Representatives4864.representativesPart, Representatives4896.representativesPart,
    Representatives4928.representativesPart, Representatives4960.representativesPart,
    Representatives4992.representativesPart, Representatives5024.representativesPart,
    Representatives5056.representativesPart, Representatives5088.representativesPart,
    Representatives5120.representativesPart, Representatives5152.representativesPart,
    Representatives5184.representativesPart, Representatives5216.representativesPart,
    Representatives5248.representativesPart, Representatives5280.representativesPart,
    Representatives5312.representativesPart, Representatives5344.representativesPart,
    Representatives5376.representativesPart, Representatives5408.representativesPart,
    Representatives5440.representativesPart, Representatives5472.representativesPart,
    Representatives5504.representativesPart, Representatives5536.representativesPart,
    Representatives5568.representativesPart, Representatives5600.representativesPart,
    Representatives5632.representativesPart, Representatives5664.representativesPart,
    Representatives5696.representativesPart, Representatives5728.representativesPart,
    Representatives5760.representativesPart, Representatives5792.representativesPart,
    Representatives5824.representativesPart, Representatives5856.representativesPart,
    Representatives5888.representativesPart, Representatives5920.representativesPart,
    Representatives5952.representativesPart, Representatives5984.representativesPart,
    Representatives6016.representativesPart, Representatives6048.representativesPart,
    Representatives6080.representativesPart, Representatives6112.representativesPart,
    Representatives6144.representativesPart, Representatives6176.representativesPart,
    Representatives6208.representativesPart, Representatives6240.representativesPart,
    Representatives6272.representativesPart, Representatives6304.representativesPart,
    Representatives6336.representativesPart, Representatives6368.representativesPart,
    Representatives6400.representativesPart, Representatives6432.representativesPart,
    Representatives6464.representativesPart, Representatives6496.representativesPart,
    Representatives6528.representativesPart, Representatives6560.representativesPart,
    Representatives6592.representativesPart, Representatives6624.representativesPart,
    Representatives6656.representativesPart, Representatives6688.representativesPart,
    Representatives6720.representativesPart, Representatives6752.representativesPart,
    Representatives6784.representativesPart, Representatives6816.representativesPart,
    Representatives6848.representativesPart, Representatives6880.representativesPart,
    Representatives6912.representativesPart, Representatives6944.representativesPart,
    Representatives6976.representativesPart, Representatives7008.representativesPart,
    Representatives7040.representativesPart, Representatives7072.representativesPart,
    Representatives7104.representativesPart, Representatives7136.representativesPart,
    Representatives7168.representativesPart, Representatives7200.representativesPart,
    Representatives7232.representativesPart, Representatives7264.representativesPart,
    Representatives7296.representativesPart, Representatives7328.representativesPart,
    Representatives7360.representativesPart, Representatives7392.representativesPart,
    Representatives7424.representativesPart, Representatives7456.representativesPart,
    Representatives7488.representativesPart, Representatives7520.representativesPart,
    Representatives7552.representativesPart, Representatives7584.representativesPart,
    Representatives7616.representativesPart, Representatives7648.representativesPart,
    Representatives7680.representativesPart, Representatives7712.representativesPart,
    Representatives7744.representativesPart, Representatives7776.representativesPart,
    Representatives7808.representativesPart, Representatives7840.representativesPart,
    Representatives7872.representativesPart, Representatives7904.representativesPart,
    Representatives7936.representativesPart, Representatives7968.representativesPart,
    Representatives8000.representativesPart, Representatives8032.representativesPart,
    Representatives8064.representativesPart, Representatives8096.representativesPart,
    Representatives8128.representativesPart, Representatives8160.representativesPart,
    Representatives8192.representativesPart, Representatives8224.representativesPart,
    Representatives8256.representativesPart, Representatives8288.representativesPart,
    Representatives8320.representativesPart, Representatives8352.representativesPart,
    Representatives8384.representativesPart, Representatives8416.representativesPart,
    Representatives8448.representativesPart, Representatives8480.representativesPart,
    Representatives8512.representativesPart, Representatives8544.representativesPart,
    Representatives8576.representativesPart, Representatives8608.representativesPart,
    Representatives8640.representativesPart, Representatives8672.representativesPart,
    Representatives8704.representativesPart, Representatives8736.representativesPart,
    Representatives8768.representativesPart, Representatives8800.representativesPart,
    Representatives8832.representativesPart, Representatives8864.representativesPart,
    Representatives8896.representativesPart, Representatives8928.representativesPart,
    Representatives8960.representativesPart, Representatives8992.representativesPart,
    Representatives9024.representativesPart, Representatives9056.representativesPart,
    Representatives9088.representativesPart, Representatives9120.representativesPart,
    Representatives9152.representativesPart, Representatives9184.representativesPart,
    Representatives9216.representativesPart, Representatives9248.representativesPart,
    Representatives9280.representativesPart, Representatives9312.representativesPart,
    Representatives9344.representativesPart, Representatives9376.representativesPart,
    Representatives9408.representativesPart, Representatives9440.representativesPart,
    Representatives9472.representativesPart, Representatives9504.representativesPart,
    Representatives9536.representativesPart, Representatives9568.representativesPart,
    Representatives9600.representativesPart, Representatives9632.representativesPart,
    Representatives9664.representativesPart, Representatives9696.representativesPart,
    Representatives9728.representativesPart, Representatives9760.representativesPart,
    Representatives9792.representativesPart, Representatives9824.representativesPart,
    Representatives9856.representativesPart, Representatives9888.representativesPart,
    Representatives9920.representativesPart, Representatives9952.representativesPart,
    Representatives9984.representativesPart, Representatives10016.representativesPart,
    Representatives10048.representativesPart, Representatives10080.representativesPart,
    Representatives10112.representativesPart, Representatives10144.representativesPart,
    Representatives10176.representativesPart, Representatives10208.representativesPart,
    Representatives10240.representativesPart, Representatives10272.representativesPart,
    Representatives10304.representativesPart, Representatives10336.representativesPart,
    Representatives10368.representativesPart, Representatives10400.representativesPart,
    Representatives10432.representativesPart, Representatives10464.representativesPart,
    Representatives10496.representativesPart, Representatives10528.representativesPart,
    Representatives10560.representativesPart, Representatives10592.representativesPart,
    Representatives10624.representativesPart, Representatives10656.representativesPart,
    Representatives10688.representativesPart, Representatives10720.representativesPart,
    Representatives10752.representativesPart, Representatives10784.representativesPart,
    Representatives10816.representativesPart, Representatives10848.representativesPart,
    Representatives10880.representativesPart, Representatives10912.representativesPart,
    Representatives10944.representativesPart, Representatives10976.representativesPart,
    Representatives11008.representativesPart, Representatives11040.representativesPart,
    Representatives11072.representativesPart, Representatives11104.representativesPart,
    Representatives11136.representativesPart, Representatives11168.representativesPart,
    Representatives11200.representativesPart, Representatives11232.representativesPart,
    Representatives11264.representativesPart, Representatives11296.representativesPart,
    Representatives11328.representativesPart, Representatives11360.representativesPart,
    Representatives11392.representativesPart, Representatives11424.representativesPart,
    Representatives11456.representativesPart, Representatives11488.representativesPart,
    Representatives11520.representativesPart, Representatives11552.representativesPart,
    Representatives11584.representativesPart, Representatives11616.representativesPart,
    Representatives11648.representativesPart, Representatives11680.representativesPart,
    Representatives11712.representativesPart, Representatives11744.representativesPart,
    Representatives11776.representativesPart, Representatives11808.representativesPart,
    Representatives11840.representativesPart, Representatives11872.representativesPart,
    Representatives11904.representativesPart, Representatives11936.representativesPart,
    Representatives11968.representativesPart, Representatives12000.representativesPart,
    Representatives12032.representativesPart, Representatives12064.representativesPart,
    Representatives12096.representativesPart, Representatives12128.representativesPart,
    Representatives12160.representativesPart, Representatives12192.representativesPart
]

/-- Consecutive representative batches, part 1. -/
def representativesChunk1 : Array (Array (Representative block root flagsPresent)) := #[
  Representatives12224.representativesPart, Representatives12256.representativesPart,
    Representatives12288.representativesPart, Representatives12320.representativesPart,
    Representatives12352.representativesPart, Representatives12384.representativesPart,
    Representatives12416.representativesPart, Representatives12448.representativesPart,
    Representatives12480.representativesPart, Representatives12512.representativesPart,
    Representatives12544.representativesPart, Representatives12576.representativesPart,
    Representatives12608.representativesPart, Representatives12640.representativesPart,
    Representatives12672.representativesPart, Representatives12704.representativesPart,
    Representatives12736.representativesPart, Representatives12768.representativesPart,
    Representatives12800.representativesPart, Representatives12832.representativesPart,
    Representatives12864.representativesPart, Representatives12896.representativesPart,
    Representatives12928.representativesPart, Representatives12960.representativesPart,
    Representatives12992.representativesPart, Representatives13024.representativesPart,
    Representatives13056.representativesPart, Representatives13088.representativesPart,
    Representatives13120.representativesPart, Representatives13152.representativesPart,
    Representatives13184.representativesPart, Representatives13216.representativesPart,
    Representatives13248.representativesPart, Representatives13280.representativesPart,
    Representatives13312.representativesPart, Representatives13344.representativesPart,
    Representatives13376.representativesPart, Representatives13408.representativesPart,
    Representatives13440.representativesPart, Representatives13472.representativesPart,
    Representatives13504.representativesPart, Representatives13536.representativesPart,
    Representatives13568.representativesPart, Representatives13600.representativesPart,
    Representatives13632.representativesPart, Representatives13664.representativesPart,
    Representatives13696.representativesPart, Representatives13728.representativesPart,
    Representatives13760.representativesPart, Representatives13792.representativesPart,
    Representatives13824.representativesPart, Representatives13856.representativesPart,
    Representatives13888.representativesPart, Representatives13920.representativesPart,
    Representatives13952.representativesPart, Representatives13984.representativesPart,
    Representatives14016.representativesPart, Representatives14048.representativesPart,
    Representatives14080.representativesPart, Representatives14112.representativesPart,
    Representatives14144.representativesPart, Representatives14176.representativesPart,
    Representatives14208.representativesPart, Representatives14240.representativesPart,
    Representatives14272.representativesPart, Representatives14304.representativesPart,
    Representatives14336.representativesPart, Representatives14368.representativesPart,
    Representatives14400.representativesPart, Representatives14432.representativesPart,
    Representatives14464.representativesPart, Representatives14496.representativesPart,
    Representatives14528.representativesPart, Representatives14560.representativesPart,
    Representatives14592.representativesPart, Representatives14624.representativesPart,
    Representatives14656.representativesPart, Representatives14688.representativesPart,
    Representatives14720.representativesPart, Representatives14752.representativesPart,
    Representatives14784.representativesPart, Representatives14816.representativesPart,
    Representatives14848.representativesPart, Representatives14880.representativesPart,
    Representatives14912.representativesPart, Representatives14944.representativesPart,
    Representatives14976.representativesPart, Representatives15008.representativesPart,
    Representatives15040.representativesPart, Representatives15072.representativesPart,
    Representatives15104.representativesPart, Representatives15136.representativesPart,
    Representatives15168.representativesPart, Representatives15200.representativesPart,
    Representatives15232.representativesPart, Representatives15264.representativesPart,
    Representatives15296.representativesPart, Representatives15328.representativesPart,
    Representatives15360.representativesPart, Representatives15392.representativesPart,
    Representatives15424.representativesPart, Representatives15456.representativesPart,
    Representatives15488.representativesPart, Representatives15520.representativesPart,
    Representatives15552.representativesPart, Representatives15584.representativesPart,
    Representatives15616.representativesPart, Representatives15648.representativesPart,
    Representatives15680.representativesPart, Representatives15712.representativesPart,
    Representatives15744.representativesPart, Representatives15776.representativesPart,
    Representatives15808.representativesPart, Representatives15840.representativesPart,
    Representatives15872.representativesPart, Representatives15904.representativesPart,
    Representatives15936.representativesPart, Representatives15968.representativesPart,
    Representatives16000.representativesPart, Representatives16032.representativesPart,
    Representatives16064.representativesPart, Representatives16096.representativesPart,
    Representatives16128.representativesPart, Representatives16160.representativesPart,
    Representatives16192.representativesPart, Representatives16224.representativesPart,
    Representatives16256.representativesPart, Representatives16288.representativesPart,
    Representatives16320.representativesPart, Representatives16352.representativesPart,
    Representatives16384.representativesPart, Representatives16416.representativesPart,
    Representatives16448.representativesPart, Representatives16480.representativesPart,
    Representatives16512.representativesPart, Representatives16544.representativesPart,
    Representatives16576.representativesPart, Representatives16608.representativesPart,
    Representatives16640.representativesPart, Representatives16672.representativesPart,
    Representatives16704.representativesPart, Representatives16736.representativesPart,
    Representatives16768.representativesPart, Representatives16800.representativesPart,
    Representatives16832.representativesPart, Representatives16864.representativesPart,
    Representatives16896.representativesPart, Representatives16928.representativesPart,
    Representatives16960.representativesPart, Representatives16992.representativesPart,
    Representatives17024.representativesPart, Representatives17056.representativesPart,
    Representatives17088.representativesPart, Representatives17120.representativesPart,
    Representatives17152.representativesPart, Representatives17184.representativesPart,
    Representatives17216.representativesPart, Representatives17248.representativesPart,
    Representatives17280.representativesPart, Representatives17312.representativesPart,
    Representatives17344.representativesPart, Representatives17376.representativesPart,
    Representatives17408.representativesPart, Representatives17440.representativesPart,
    Representatives17472.representativesPart, Representatives17504.representativesPart,
    Representatives17536.representativesPart, Representatives17568.representativesPart,
    Representatives17600.representativesPart, Representatives17632.representativesPart,
    Representatives17664.representativesPart, Representatives17696.representativesPart,
    Representatives17728.representativesPart, Representatives17760.representativesPart,
    Representatives17792.representativesPart, Representatives17824.representativesPart,
    Representatives17856.representativesPart, Representatives17888.representativesPart,
    Representatives17920.representativesPart, Representatives17952.representativesPart,
    Representatives17984.representativesPart, Representatives18016.representativesPart,
    Representatives18048.representativesPart, Representatives18080.representativesPart,
    Representatives18112.representativesPart, Representatives18144.representativesPart,
    Representatives18176.representativesPart, Representatives18208.representativesPart,
    Representatives18240.representativesPart, Representatives18272.representativesPart,
    Representatives18304.representativesPart, Representatives18336.representativesPart,
    Representatives18368.representativesPart, Representatives18400.representativesPart,
    Representatives18432.representativesPart, Representatives18464.representativesPart,
    Representatives18496.representativesPart, Representatives18528.representativesPart,
    Representatives18560.representativesPart, Representatives18592.representativesPart,
    Representatives18624.representativesPart, Representatives18656.representativesPart,
    Representatives18688.representativesPart, Representatives18720.representativesPart,
    Representatives18752.representativesPart, Representatives18784.representativesPart,
    Representatives18816.representativesPart, Representatives18848.representativesPart,
    Representatives18880.representativesPart, Representatives18912.representativesPart,
    Representatives18944.representativesPart, Representatives18976.representativesPart,
    Representatives19008.representativesPart, Representatives19040.representativesPart,
    Representatives19072.representativesPart, Representatives19104.representativesPart,
    Representatives19136.representativesPart, Representatives19168.representativesPart,
    Representatives19200.representativesPart, Representatives19232.representativesPart,
    Representatives19264.representativesPart, Representatives19296.representativesPart,
    Representatives19328.representativesPart, Representatives19360.representativesPart,
    Representatives19392.representativesPart, Representatives19424.representativesPart,
    Representatives19456.representativesPart, Representatives19488.representativesPart,
    Representatives19520.representativesPart, Representatives19552.representativesPart,
    Representatives19584.representativesPart, Representatives19616.representativesPart,
    Representatives19648.representativesPart, Representatives19680.representativesPart,
    Representatives19712.representativesPart, Representatives19744.representativesPart,
    Representatives19776.representativesPart, Representatives19808.representativesPart,
    Representatives19840.representativesPart, Representatives19872.representativesPart,
    Representatives19904.representativesPart, Representatives19936.representativesPart,
    Representatives19968.representativesPart, Representatives20000.representativesPart,
    Representatives20032.representativesPart, Representatives20064.representativesPart,
    Representatives20096.representativesPart, Representatives20128.representativesPart,
    Representatives20160.representativesPart, Representatives20192.representativesPart,
    Representatives20224.representativesPart, Representatives20256.representativesPart,
    Representatives20288.representativesPart, Representatives20320.representativesPart,
    Representatives20352.representativesPart, Representatives20384.representativesPart,
    Representatives20416.representativesPart, Representatives20448.representativesPart,
    Representatives20480.representativesPart, Representatives20512.representativesPart,
    Representatives20544.representativesPart, Representatives20576.representativesPart,
    Representatives20608.representativesPart, Representatives20640.representativesPart,
    Representatives20672.representativesPart, Representatives20704.representativesPart,
    Representatives20736.representativesPart, Representatives20768.representativesPart,
    Representatives20800.representativesPart, Representatives20832.representativesPart,
    Representatives20864.representativesPart, Representatives20896.representativesPart,
    Representatives20928.representativesPart, Representatives20960.representativesPart,
    Representatives20992.representativesPart, Representatives21024.representativesPart,
    Representatives21056.representativesPart, Representatives21088.representativesPart,
    Representatives21120.representativesPart, Representatives21152.representativesPart,
    Representatives21184.representativesPart, Representatives21216.representativesPart,
    Representatives21248.representativesPart, Representatives21280.representativesPart,
    Representatives21312.representativesPart, Representatives21344.representativesPart,
    Representatives21376.representativesPart, Representatives21408.representativesPart,
    Representatives21440.representativesPart, Representatives21472.representativesPart,
    Representatives21504.representativesPart, Representatives21536.representativesPart,
    Representatives21568.representativesPart, Representatives21600.representativesPart,
    Representatives21632.representativesPart, Representatives21664.representativesPart,
    Representatives21696.representativesPart, Representatives21728.representativesPart,
    Representatives21760.representativesPart, Representatives21792.representativesPart,
    Representatives21824.representativesPart, Representatives21856.representativesPart,
    Representatives21888.representativesPart, Representatives21920.representativesPart,
    Representatives21952.representativesPart, Representatives21984.representativesPart,
    Representatives22016.representativesPart, Representatives22048.representativesPart,
    Representatives22080.representativesPart, Representatives22112.representativesPart,
    Representatives22144.representativesPart, Representatives22176.representativesPart,
    Representatives22208.representativesPart, Representatives22240.representativesPart,
    Representatives22272.representativesPart, Representatives22304.representativesPart,
    Representatives22336.representativesPart, Representatives22368.representativesPart,
    Representatives22400.representativesPart, Representatives22432.representativesPart,
    Representatives22464.representativesPart, Representatives22496.representativesPart,
    Representatives22528.representativesPart, Representatives22560.representativesPart,
    Representatives22592.representativesPart, Representatives22624.representativesPart,
    Representatives22656.representativesPart, Representatives22688.representativesPart,
    Representatives22720.representativesPart, Representatives22752.representativesPart,
    Representatives22784.representativesPart, Representatives22816.representativesPart,
    Representatives22848.representativesPart, Representatives22880.representativesPart,
    Representatives22912.representativesPart, Representatives22944.representativesPart,
    Representatives22976.representativesPart, Representatives23008.representativesPart,
    Representatives23040.representativesPart, Representatives23072.representativesPart,
    Representatives23104.representativesPart, Representatives23136.representativesPart,
    Representatives23168.representativesPart, Representatives23200.representativesPart,
    Representatives23232.representativesPart, Representatives23264.representativesPart,
    Representatives23296.representativesPart, Representatives23328.representativesPart,
    Representatives23360.representativesPart, Representatives23392.representativesPart,
    Representatives23424.representativesPart, Representatives23456.representativesPart,
    Representatives23488.representativesPart, Representatives23520.representativesPart,
    Representatives23552.representativesPart, Representatives23584.representativesPart,
    Representatives23616.representativesPart, Representatives23648.representativesPart,
    Representatives23680.representativesPart, Representatives23712.representativesPart,
    Representatives23744.representativesPart, Representatives23776.representativesPart,
    Representatives23808.representativesPart, Representatives23840.representativesPart,
    Representatives23872.representativesPart, Representatives23904.representativesPart,
    Representatives23936.representativesPart, Representatives23968.representativesPart,
    Representatives24000.representativesPart, Representatives24032.representativesPart,
    Representatives24064.representativesPart, Representatives24096.representativesPart,
    Representatives24128.representativesPart, Representatives24160.representativesPart,
    Representatives24192.representativesPart, Representatives24224.representativesPart,
    Representatives24256.representativesPart, Representatives24288.representativesPart,
    Representatives24320.representativesPart, Representatives24352.representativesPart,
    Representatives24384.representativesPart, Representatives24416.representativesPart
]

/-- Consecutive representative batches, part 2. -/
def representativesChunk2 : Array (Array (Representative block root flagsPresent)) := #[
  Representatives24448.representativesPart, Representatives24480.representativesPart,
    Representatives24512.representativesPart, Representatives24544.representativesPart,
    Representatives24576.representativesPart, Representatives24608.representativesPart,
    Representatives24640.representativesPart, Representatives24672.representativesPart,
    Representatives24704.representativesPart, Representatives24736.representativesPart,
    Representatives24768.representativesPart, Representatives24800.representativesPart,
    Representatives24832.representativesPart
]

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (representativesChunk0 ++ representativesChunk1 ++ representativesChunk2).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block344
end
end

/- EN.Certificate.ReplayFlagActions.Block344.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block344



open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction


/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[pagesFrom0000, pagesFrom2048, pagesFrom4096, pagesFrom6144, pagesFrom8192, pagesFrom10240,
    pagesFrom12288, pagesFrom14336, pagesFrom16384, pagesFrom18432, pagesFrom20480, pagesFrom22528,
    pagesFrom24576].flatten

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


private theorem numericPage_partition :
    #[numericFrom0000, numericFrom2048, numericFrom4096, numericFrom6144, numericFrom8192,
        numericFrom10240, numericFrom12288, numericFrom14336, numericFrom16384, numericFrom18432,
        numericFrom20480, numericFrom22528, numericFrom24576].flatten = numericPages := by
  checked_rfl

theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  symm
  rw [representativePages, Array.map_flatten]
  simp only [List.map_toArray, List.map_cons, List.map_nil,
    coordinatesFrom0000, coordinatesFrom2048, coordinatesFrom4096, coordinatesFrom6144,
    coordinatesFrom8192, coordinatesFrom10240, coordinatesFrom12288, coordinatesFrom14336,
    coordinatesFrom16384, coordinatesFrom18432, coordinatesFrom20480, coordinatesFrom22528,
    coordinatesFrom24576]
  exact numericPage_partition

end EN.Certificate.ReplayFlagActions.Block344
end
end
