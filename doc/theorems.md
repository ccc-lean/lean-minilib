# minilib 定理總覽

> 本檔由 `scripts/gen_theorems.py` 從原始碼自動產生，**請勿手改**；
> 改了定理或 docstring 後執行 `python3 scripts/gen_theorems.py`。
> CI 會檢查本檔是否與原始碼同步。

每個名字都可用 `#print axioms Minilib.<名稱>` 稽核公理依賴；
各層公理見 [`axioms.md`](axioms.md)。**粗體**＝docstring 標為招牌的結果。

## 模組索引

| # | 模組 | 宣告數 |
|---|---|---|
| 1 | [`Minilib.Logic`](../Minilib/Logic.lean) | 23 |
| 2 | [`Minilib.NumberTheory`](../Minilib/NumberTheory.lean) | 49 |
| 3 | [`Minilib.WilsonIff`](../Minilib/WilsonIff.lean) | 2 |
| 4 | [`Minilib.Fibonacci`](../Minilib/Fibonacci.lean) | 5 |
| 5 | [`Minilib.Nicomachus`](../Minilib/Nicomachus.lean) | 5 |
| 6 | [`Minilib.Binet`](../Minilib/Binet.lean) | 9 |
| 7 | [`Minilib.GoldenRatio`](../Minilib/GoldenRatio.lean) | 7 |
| 8 | [`Minilib.FermatNumbers`](../Minilib/FermatNumbers.lean) | 6 |
| 9 | [`Minilib.FibGcd`](../Minilib/FibGcd.lean) | 3 |
| 10 | [`Minilib.FibSums`](../Minilib/FibSums.lean) | 3 |
| 11 | [`Minilib.RationalRoot`](../Minilib/RationalRoot.lean) | 5 |
| 12 | [`Minilib.Mersenne`](../Minilib/Mersenne.lean) | 5 |
| 13 | [`Minilib.Perfect`](../Minilib/Perfect.lean) | 14 |
| 14 | [`Minilib.Set`](../Minilib/Set.lean) | 65 |
| 15 | [`Minilib.SigmaAlgebra`](../Minilib/SigmaAlgebra.lean) | 13 |
| 16 | [`Minilib.Function`](../Minilib/Function.lean) | 17 |
| 17 | [`Minilib.SetTheory`](../Minilib/SetTheory.lean) | 26 |
| 18 | [`Minilib.Zorn`](../Minilib/Zorn.lean) | 19 |
| 19 | [`Minilib.Finite`](../Minilib/Finite.lean) | 4 |
| 20 | [`Minilib.TwoSquares`](../Minilib/TwoSquares.lean) | 11 |
| 21 | [`Minilib.QuadResidue`](../Minilib/QuadResidue.lean) | 5 |
| 22 | [`Minilib.SqrtOneMod`](../Minilib/SqrtOneMod.lean) | 2 |
| 23 | [`Minilib.PrimeThree`](../Minilib/PrimeThree.lean) | 2 |
| 24 | [`Minilib.MobiusInversion`](../Minilib/MobiusInversion.lean) | 48 |
| 25 | [`Minilib.PrimitiveRoot`](../Minilib/PrimitiveRoot.lean) | 28 |
| 26 | [`Minilib.QuadReciprocityPrep`](../Minilib/QuadReciprocityPrep.lean) | 56 |
| 27 | [`Minilib.QuadReciprocity`](../Minilib/QuadReciprocity.lean) | 15 |
| 28 | [`Minilib.FourSquares`](../Minilib/FourSquares.lean) | 24 |
| 29 | [`Minilib.BertrandPrep`](../Minilib/BertrandPrep.lean) | 46 |
| 30 | [`Minilib.Bertrand`](../Minilib/Bertrand.lean) | 11 |
| 31 | [`Minilib.PiIrrational`](../Minilib/PiIrrational.lean) | 74 |
| 32 | [`Minilib.HarmonicPythag`](../Minilib/HarmonicPythag.lean) | 28 |
| 33 | [`Minilib.Algebra`](../Minilib/Algebra.lean) | 87 |
| 34 | [`Minilib.Grind`](../Minilib/Grind.lean) | 13 |
| 35 | [`Minilib.GroupHom`](../Minilib/GroupHom.lean) | 11 |
| 36 | [`Minilib.RingHom`](../Minilib/RingHom.lean) | 16 |
| 37 | [`Minilib.QuotRing`](../Minilib/QuotRing.lean) | 50 |
| 38 | [`Minilib.GaussInt`](../Minilib/GaussInt.lean) | 46 |
| 39 | [`Minilib.FieldExt`](../Minilib/FieldExt.lean) | 38 |
| 40 | [`Minilib.ConstructiblePrep`](../Minilib/ConstructiblePrep.lean) | 28 |
| 41 | [`Minilib.Constructible`](../Minilib/Constructible.lean) | 42 |
| 42 | [`Minilib.FiniteGroup`](../Minilib/FiniteGroup.lean) | 11 |
| 43 | [`Minilib.GroupOrder`](../Minilib/GroupOrder.lean) | 12 |
| 44 | [`Minilib.QuotGroup`](../Minilib/QuotGroup.lean) | 16 |
| 45 | [`Minilib.GroupAction`](../Minilib/GroupAction.lean) | 35 |
| 46 | [`Minilib.Cauchy`](../Minilib/Cauchy.lean) | 48 |
| 47 | [`Minilib.SylowPrep`](../Minilib/SylowPrep.lean) | 11 |
| 48 | [`Minilib.Sylow`](../Minilib/Sylow.lean) | 19 |
| 49 | [`Minilib.SymGroup`](../Minilib/SymGroup.lean) | 76 |
| 50 | [`Minilib.Polynomial`](../Minilib/Polynomial.lean) | 21 |
| 51 | [`Minilib.PowerSeries`](../Minilib/PowerSeries.lean) | 48 |
| 52 | [`Minilib.Binomial`](../Minilib/Binomial.lean) | 29 |
| 53 | [`Minilib.ChooseIdent`](../Minilib/ChooseIdent.lean) | 7 |
| 54 | [`Minilib.Vandermonde`](../Minilib/Vandermonde.lean) | 4 |
| 55 | [`Minilib.CentralBinom`](../Minilib/CentralBinom.lean) | 3 |
| 56 | [`Minilib.BinomUnimodal`](../Minilib/BinomUnimodal.lean) | 5 |
| 57 | [`Minilib.Catalan`](../Minilib/Catalan.lean) | 4 |
| 58 | [`Minilib.Graph`](../Minilib/Graph.lean) | 29 |
| 59 | [`Minilib.HallRamsey`](../Minilib/HallRamsey.lean) | 32 |
| 60 | [`Minilib.Matrix`](../Minilib/Matrix.lean) | 64 |
| 61 | [`Minilib.Det`](../Minilib/Det.lean) | 43 |
| 62 | [`Minilib.DetMul`](../Minilib/DetMul.lean) | 24 |
| 63 | [`Minilib.Adjugate`](../Minilib/Adjugate.lean) | 14 |
| 64 | [`Minilib.Transpose`](../Minilib/Transpose.lean) | 20 |
| 65 | [`Minilib.CayleyHamilton`](../Minilib/CayleyHamilton.lean) | 20 |
| 66 | [`Minilib.CharPoly`](../Minilib/CharPoly.lean) | 16 |
| 67 | [`Minilib.GaussElim`](../Minilib/GaussElim.lean) | 67 |
| 68 | [`Minilib.CramerVandermonde`](../Minilib/CramerVandermonde.lean) | 18 |
| 69 | [`Minilib.GramSchmidt`](../Minilib/GramSchmidt.lean) | 59 |
| 70 | [`Minilib.SpectralPrep`](../Minilib/SpectralPrep.lean) | 24 |
| 71 | [`Minilib.Spectral`](../Minilib/Spectral.lean) | 7 |
| 72 | [`Minilib.Order`](../Minilib/Order.lean) | 100 |
| 73 | [`Minilib.Real`](../Minilib/Real.lean) | 27 |
| 74 | [`Minilib.Limits`](../Minilib/Limits.lean) | 53 |
| 75 | [`Minilib.RealAnalysis`](../Minilib/RealAnalysis.lean) | 26 |
| 76 | [`Minilib.InverseFun`](../Minilib/InverseFun.lean) | 1 |
| 77 | [`Minilib.Sqrt`](../Minilib/Sqrt.lean) | 27 |
| 78 | [`Minilib.SqrtIrrational`](../Minilib/SqrtIrrational.lean) | 2 |
| 79 | [`Minilib.Convex`](../Minilib/Convex.lean) | 5 |
| 80 | [`Minilib.Sequence`](../Minilib/Sequence.lean) | 26 |
| 81 | [`Minilib.UniformLimit`](../Minilib/UniformLimit.lean) | 3 |
| 82 | [`Minilib.ArzelaAscoli`](../Minilib/ArzelaAscoli.lean) | 27 |
| 83 | [`Minilib.TermwiseSeries`](../Minilib/TermwiseSeries.lean) | 15 |
| 84 | [`Minilib.Series`](../Minilib/Series.lean) | 52 |
| 85 | [`Minilib.InvSquares`](../Minilib/InvSquares.lean) | 4 |
| 86 | [`Minilib.QMAM`](../Minilib/QMAM.lean) | 2 |
| 87 | [`Minilib.AMHM`](../Minilib/AMHM.lean) | 3 |
| 88 | [`Minilib.ChebyshevSum`](../Minilib/ChebyshevSum.lean) | 2 |
| 89 | [`Minilib.Cesaro`](../Minilib/Cesaro.lean) | 3 |
| 90 | [`Minilib.JensenN`](../Minilib/JensenN.lean) | 5 |
| 91 | [`Minilib.Topology`](../Minilib/Topology.lean) | 13 |
| 92 | [`Minilib.GenTopology`](../Minilib/GenTopology.lean) | 19 |
| 93 | [`Minilib.CompactInterval`](../Minilib/CompactInterval.lean) | 3 |
| 94 | [`Minilib.Connected`](../Minilib/Connected.lean) | 4 |
| 95 | [`Minilib.ProdTop`](../Minilib/ProdTop.lean) | 9 |
| 96 | [`Minilib.MetricCompact`](../Minilib/MetricCompact.lean) | 9 |
| 97 | [`Minilib.UrysohnMetric`](../Minilib/UrysohnMetric.lean) | 12 |
| 98 | [`Minilib.FundamentalGroupPrep`](../Minilib/FundamentalGroupPrep.lean) | 18 |
| 99 | [`Minilib.FundamentalGroup`](../Minilib/FundamentalGroup.lean) | 54 |
| 100 | [`Minilib.NormedSpace`](../Minilib/NormedSpace.lean) | 23 |
| 101 | [`Minilib.InnerProduct`](../Minilib/InnerProduct.lean) | 13 |
| 102 | [`Minilib.BestApprox`](../Minilib/BestApprox.lean) | 5 |
| 103 | [`Minilib.BanachFixed`](../Minilib/BanachFixed.lean) | 5 |
| 104 | [`Minilib.BanachSeries`](../Minilib/BanachSeries.lean) | 4 |
| 105 | [`Minilib.BoundedOps`](../Minilib/BoundedOps.lean) | 14 |
| 106 | [`Minilib.Baire`](../Minilib/Baire.lean) | 10 |
| 107 | [`Minilib.UniformBound`](../Minilib/UniformBound.lean) | 3 |
| 108 | [`Minilib.OpenMapping`](../Minilib/OpenMapping.lean) | 24 |
| 109 | [`Minilib.Hilbert`](../Minilib/Hilbert.lean) | 15 |
| 110 | [`Minilib.Riesz`](../Minilib/Riesz.lean) | 7 |
| 111 | [`Minilib.Parseval`](../Minilib/Parseval.lean) | 7 |
| 112 | [`Minilib.Contraction`](../Minilib/Contraction.lean) | 7 |
| 113 | [`Minilib.PicardLindelof`](../Minilib/PicardLindelof.lean) | 28 |
| 114 | [`Minilib.Gronwall`](../Minilib/Gronwall.lean) | 11 |
| 115 | [`Minilib.LinearODE`](../Minilib/LinearODE.lean) | 28 |
| 116 | [`Minilib.EIrrational`](../Minilib/EIrrational.lean) | 11 |
| 117 | [`Minilib.VectorNorm`](../Minilib/VectorNorm.lean) | 8 |
| 118 | [`Minilib.Exp`](../Minilib/Exp.lean) | 20 |
| 119 | [`Minilib.TaylorN`](../Minilib/TaylorN.lean) | 8 |
| 120 | [`Minilib.Log`](../Minilib/Log.lean) | 13 |
| 121 | [`Minilib.Trig`](../Minilib/Trig.lean) | 20 |
| 122 | [`Minilib.Integral`](../Minilib/Integral.lean) | 47 |
| 123 | [`Minilib.Measure`](../Minilib/Measure.lean) | 10 |
| 124 | [`Minilib.MeasureCont`](../Minilib/MeasureCont.lean) | 13 |
| 125 | [`Minilib.LebesgueInt`](../Minilib/LebesgueInt.lean) | 30 |
| 126 | [`Minilib.MCT`](../Minilib/MCT.lean) | 5 |
| 127 | [`Minilib.LayerCount`](../Minilib/LayerCount.lean) | 8 |
| 128 | [`Minilib.LebesgueAdd`](../Minilib/LebesgueAdd.lean) | 30 |
| 129 | [`Minilib.MeasClosure`](../Minilib/MeasClosure.lean) | 15 |
| 130 | [`Minilib.DCT`](../Minilib/DCT.lean) | 3 |
| 131 | [`Minilib.LIntStep`](../Minilib/LIntStep.lean) | 11 |
| 132 | [`Minilib.LebRiemann`](../Minilib/LebRiemann.lean) | 30 |
| 133 | [`Minilib.BorelCantelli`](../Minilib/BorelCantelli.lean) | 4 |
| 134 | [`Minilib.MeasureExamples`](../Minilib/MeasureExamples.lean) | 7 |
| 135 | [`Minilib.OuterMeasure`](../Minilib/OuterMeasure.lean) | 4 |
| 136 | [`Minilib.Caratheodory`](../Minilib/Caratheodory.lean) | 10 |
| 137 | [`Minilib.CaraTheorem`](../Minilib/CaraTheorem.lean) | 13 |
| 138 | [`Minilib.DoubleSeries`](../Minilib/DoubleSeries.lean) | 13 |
| 139 | [`Minilib.LebesgueOuter`](../Minilib/LebesgueOuter.lean) | 17 |
| 140 | [`Minilib.HeineBorelCover`](../Minilib/HeineBorelCover.lean) | 1 |
| 141 | [`Minilib.IntervalLength`](../Minilib/IntervalLength.lean) | 7 |
| 142 | [`Minilib.LebesgueMeasure`](../Minilib/LebesgueMeasure.lean) | 10 |
| 143 | [`Minilib.BernoulliProc`](../Minilib/BernoulliProc.lean) | 13 |
| 144 | [`Minilib.BernoulliMoments`](../Minilib/BernoulliMoments.lean) | 19 |
| 145 | [`Minilib.RandomWalk`](../Minilib/RandomWalk.lean) | 7 |
| 146 | [`Minilib.WalkMartingale`](../Minilib/WalkMartingale.lean) | 7 |
| 147 | [`Minilib.BernoulliMarkov`](../Minilib/BernoulliMarkov.lean) | 11 |
| 148 | [`Minilib.StrongLLN`](../Minilib/StrongLLN.lean) | 4 |
| 149 | [`Minilib.CondExp`](../Minilib/CondExp.lean) | 36 |
| 150 | [`Minilib.OptStop`](../Minilib/OptStop.lean) | 19 |
| 151 | [`Minilib.DoobMarkov`](../Minilib/DoobMarkov.lean) | 31 |
| 152 | [`Minilib.FTC`](../Minilib/FTC.lean) | 7 |
| 153 | [`Minilib.Substitution`](../Minilib/Substitution.lean) | 7 |
| 154 | [`Minilib.IntegralMVT`](../Minilib/IntegralMVT.lean) | 2 |
| 155 | [`Minilib.Leibniz`](../Minilib/Leibniz.lean) | 32 |
| 156 | [`Minilib.IntegralCS`](../Minilib/IntegralCS.lean) | 6 |
| 157 | [`Minilib.LogIntegral`](../Minilib/LogIntegral.lean) | 2 |
| 158 | [`Minilib.ExpLogIntegral`](../Minilib/ExpLogIntegral.lean) | 3 |
| 159 | [`Minilib.SinSqIntegral`](../Minilib/SinSqIntegral.lean) | 4 |
| 160 | [`Minilib.IntegralAbs`](../Minilib/IntegralAbs.lean) | 2 |
| 161 | [`Minilib.IntegralTest`](../Minilib/IntegralTest.lean) | 3 |
| 162 | [`Minilib.LatticeRiemann`](../Minilib/LatticeRiemann.lean) | 13 |
| 163 | [`Minilib.SinPowIntegral`](../Minilib/SinPowIntegral.lean) | 6 |
| 164 | [`Minilib.FourierOrtho`](../Minilib/FourierOrtho.lean) | 22 |
| 165 | [`Minilib.FourierBessel`](../Minilib/FourierBessel.lean) | 12 |
| 166 | [`Minilib.RiemannLebesgue`](../Minilib/RiemannLebesgue.lean) | 5 |
| 167 | [`Minilib.Basel`](../Minilib/Basel.lean) | 24 |
| 168 | [`Minilib.FejerKernel`](../Minilib/FejerKernel.lean) | 9 |
| 169 | [`Minilib.WallisPrep`](../Minilib/WallisPrep.lean) | 11 |
| 170 | [`Minilib.Wallis`](../Minilib/Wallis.lean) | 6 |
| 171 | [`Minilib.Fubini`](../Minilib/Fubini.lean) | 20 |
| 172 | [`Minilib.EVT2`](../Minilib/EVT2.lean) | 7 |
| 173 | [`Minilib.PolyCalculus`](../Minilib/PolyCalculus.lean) | 19 |
| 174 | [`Minilib.Geometry`](../Minilib/Geometry.lean) | 65 |
| 175 | [`Minilib.PlaneCurve`](../Minilib/PlaneCurve.lean) | 13 |
| 176 | [`Minilib.CurveRigid`](../Minilib/CurveRigid.lean) | 7 |
| 177 | [`Minilib.CurveFundamental`](../Minilib/CurveFundamental.lean) | 18 |
| 178 | [`Minilib.Hyperbolic`](../Minilib/Hyperbolic.lean) | 10 |
| 179 | [`Minilib.Mobius`](../Minilib/Mobius.lean) | 14 |
| 180 | [`Minilib.HyperbolicDist`](../Minilib/HyperbolicDist.lean) | 50 |
| 181 | [`Minilib.HyperbolicTriangle`](../Minilib/HyperbolicTriangle.lean) | 30 |
| 182 | [`Minilib.VectorCalculus`](../Minilib/VectorCalculus.lean) | 31 |
| 183 | [`Minilib.FDeriv`](../Minilib/FDeriv.lean) | 29 |
| 184 | [`Minilib.LineIntegral`](../Minilib/LineIntegral.lean) | 7 |
| 185 | [`Minilib.Green`](../Minilib/Green.lean) | 8 |
| 186 | [`Minilib.CauchyRect`](../Minilib/CauchyRect.lean) | 3 |
| 187 | [`Minilib.Prob`](../Minilib/Prob.lean) | 24 |
| 188 | [`Minilib.Stats`](../Minilib/Stats.lean) | 23 |
| 189 | [`Minilib.DiscreteProb`](../Minilib/DiscreteProb.lean) | 45 |
| 190 | [`Minilib.Weierstrass`](../Minilib/Weierstrass.lean) | 5 |
| 191 | [`Minilib.Complex`](../Minilib/Complex.lean) | 79 |
| 192 | [`Minilib.ComplexDeriv`](../Minilib/ComplexDeriv.lean) | 7 |
| 193 | [`Minilib.ComplexRules`](../Minilib/ComplexRules.lean) | 11 |
| 194 | [`Minilib.CExpDeriv`](../Minilib/CExpDeriv.lean) | 16 |
| 195 | [`Minilib.PathIntegral`](../Minilib/PathIntegral.lean) | 18 |
| 196 | [`Minilib.SegIntAlg`](../Minilib/SegIntAlg.lean) | 21 |
| 197 | [`Minilib.GoursatPrep`](../Minilib/GoursatPrep.lean) | 34 |
| 198 | [`Minilib.Goursat`](../Minilib/Goursat.lean) | 9 |
| 199 | [`Minilib.GoursatVertex`](../Minilib/GoursatVertex.lean) | 27 |
| 200 | [`Minilib.CPrimitive`](../Minilib/CPrimitive.lean) | 6 |
| 201 | [`Minilib.CircleInt`](../Minilib/CircleInt.lean) | 24 |
| 202 | [`Minilib.CMeanValue`](../Minilib/CMeanValue.lean) | 10 |
| 203 | [`Minilib.Liouville`](../Minilib/Liouville.lean) | 22 |
| 204 | [`Minilib.MaxModulus`](../Minilib/MaxModulus.lean) | 5 |
| 205 | [`Minilib.CExp`](../Minilib/CExp.lean) | 22 |
| 206 | [`Minilib.Pi`](../Minilib/Pi.lean) | 24 |
| 207 | [`Minilib.Polar`](../Minilib/Polar.lean) | 4 |
| 208 | [`Minilib.RootsOfUnity`](../Minilib/RootsOfUnity.lean) | 6 |
| 209 | [`Minilib.RootsSum`](../Minilib/RootsSum.lean) | 3 |
| 210 | [`Minilib.TrigIneq`](../Minilib/TrigIneq.lean) | 8 |
| 211 | [`Minilib.PiBounds`](../Minilib/PiBounds.lean) | 9 |
| 212 | [`Minilib.SinLimit`](../Minilib/SinLimit.lean) | 2 |
| 213 | [`Minilib.Jordan`](../Minilib/Jordan.lean) | 2 |
| 214 | [`Minilib.ExpIneq`](../Minilib/ExpIneq.lean) | 3 |
| 215 | [`Minilib.AMGM`](../Minilib/AMGM.lean) | 6 |
| 216 | [`Minilib.WeightedAMGM`](../Minilib/WeightedAMGM.lean) | 1 |
| 217 | [`Minilib.ExpGrowth`](../Minilib/ExpGrowth.lean) | 4 |
| 218 | [`Minilib.ExpPowBound`](../Minilib/ExpPowBound.lean) | 4 |
| 219 | [`Minilib.ELimit`](../Minilib/ELimit.lean) | 3 |
| 220 | [`Minilib.LogGrowth`](../Minilib/LogGrowth.lean) | 1 |
| 221 | [`Minilib.EulerGamma`](../Minilib/EulerGamma.lean) | 5 |
| 222 | [`Minilib.LogBounds`](../Minilib/LogBounds.lean) | 5 |
| 223 | [`Minilib.StirlingSeq`](../Minilib/StirlingSeq.lean) | 5 |
| 224 | [`Minilib.Stirling`](../Minilib/Stirling.lean) | 10 |
| 225 | [`Minilib.LogTaylor`](../Minilib/LogTaylor.lean) | 4 |
| 226 | [`Minilib.BinomLog`](../Minilib/BinomLog.lean) | 4 |
| 227 | [`Minilib.LocalLimit`](../Minilib/LocalLimit.lean) | 11 |
| 228 | [`Minilib.CLTPrep`](../Minilib/CLTPrep.lean) | 10 |
| 229 | [`Minilib.CLT`](../Minilib/CLT.lean) | 12 |
| 230 | [`Minilib.EBounds`](../Minilib/EBounds.lean) | 2 |
| 231 | [`Minilib.FactUpper`](../Minilib/FactUpper.lean) | 3 |
| 232 | [`Minilib.ExpLimit`](../Minilib/ExpLimit.lean) | 3 |
| 233 | [`Minilib.Rpow`](../Minilib/Rpow.lean) | 12 |
| 234 | [`Minilib.Young`](../Minilib/Young.lean) | 2 |
| 235 | [`Minilib.Holder`](../Minilib/Holder.lean) | 3 |
| 236 | [`Minilib.PolyEst`](../Minilib/PolyEst.lean) | 18 |
| 237 | [`Minilib.FTA`](../Minilib/FTA.lean) | 14 |
| 238 | [`Minilib.Eigen`](../Minilib/Eigen.lean) | 6 |

統計：定理 3361、定義 640、類別 13、結構 16、實例 80、公理 4。

---

## 1. Minilib.Logic

### 經典公理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `em` | **公理** | 排中律：每個命題非真即假。 |
| `by_contra` | 定理 | 反證法。 |
| `dne` | 定理 | 雙重否定消去。 |
| `not_not` | 定理 | `¬¬p ↔ p`。 |

### 蘊含

| 名稱 | 種類 | 說明 |
|---|---|---|
| `imp_refl` | 定理 |  |
| `imp_trans` | 定理 |  |

### 合取與析取

| 名稱 | 種類 | 說明 |
|---|---|---|
| `and_comm` | 定理 |  |
| `and_assoc` | 定理 |  |
| `or_comm` | 定理 |  |
| `or_assoc` | 定理 |  |

### 德摩根律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `demorgan_or` | 定理 | 德摩根律（析取版），直覺主義可證。 |
| `demorgan_and` | 定理 | 德摩根律（合取版），需排中律。 |

### 否定與蘊含

| 名稱 | 種類 | 說明 |
|---|---|---|
| `contraposition` | 定理 | 逆否命題。 |
| `not_imp` | 定理 | 否定蘊含的分解，需排中律。 |
| `not_false_iff_true` | 定理 | 非假即真。 |

### 全稱與存在量詞

| 名稱 | 種類 | 說明 |
|---|---|---|
| `forall_and_distrib` | 定理 | 全稱對合取分配。 |
| `and_or_distrib_left` | 定理 | 合取對析取的分配。 |
| `or_and_distrib_left` | 定理 | 析取對合取的分配。 |
| `exists_or_distrib` | 定理 | 存在量詞對析取分配。 |
| `not_forall` | 定理 | `¬∀` 與 `∃¬` 的等價，需排中律。 |

### Peano 公理（由內建 `Nat` 實現）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `succ_ne_zero` | 定理 | Peano 第三公理：後繼不為零。 |
| `peano_induction` | 定理 | Peano 歸納公理。 |
| **`russell`** | 定理 | **Russell 悖論**（一般的「理髮師」形式）：對任何關係 `r`， 不存在 `s` 使得「`x` 與 `s` 有關係 ⇔ `x` 與自己沒有關係」對所有 `x` 成立。 取 `x = s` 即得 `r s s ⇔ ¬ r s s`。不需要排中律。 |

---

## 2. Minilib.NumberTheory

### 質數有無限多個

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.Prime`** | 定義 | **質數**：`p ≥ 2`，且只有 `1` 與 `p` 兩個因數。 |
| `NumberTheory.fact` | 定義 | 階乘 `n! = 1·2·⋯·n`。 |
| `NumberTheory.fact_pos` | 定理 |  |
| `NumberTheory.dvd_fact` | 定理 | `1 ≤ m ≤ n` ⇒ `m ∣ n!`。 |
| **`NumberTheory.exists_prime_dvd`** | 定理 | **每個 `n ≥ 2` 都有質因數**（強歸納：`n` 不是質數就取一個真因數）。 |
| **`NumberTheory.exists_prime_gt`** | 定理 | **質數有無限多個**（Euclid）：對每個 `n` 都有比 `n` 大的質數。 取 `n! + 1` 的質因數 `p`；若 `p ≤ n` 則 `p ∣ n!`，於是 `p ∣ 1`，矛盾。 |

### Euclid 引理與 √p 的無理性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prime_two` | 定理 | `2` 是質數。 |
| **`NumberTheory.euclid_lemma`** | 定理 | **Euclid 引理**：質數 `p` 整除 `ab` ⇒ `p ∣ a` 或 `p ∣ b`。 `gcd(p, a)` 整除 `p`，只能是 `1`（互質，用 core 的 `Coprime.dvd_of_dvd_mul_left`）或 `p`。 |
| **`NumberTheory.no_sqrt_prime`** | 定理 | **`x² = p·y²` 沒有 `y ≠ 0` 的自然數解**（`p` 質數；無窮遞降）： 由 Euclid 引理 `p ∣ x`，寫成 `x = pk`，得 `y² = p·k²` 是更小的解。 |
| **`NumberTheory.no_sqrt_two`** | 定理 | **`p² = 2q²` 沒有 `q ≠ 0` 的自然數解**（`no_sqrt_prime` 取 `p = 2`）。 |

### 費馬小定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.choose_absorb` | 定理 | 吸收恆等式：`(k+1)·C(n+1, k+1) = (n+1)·C(n, k)`。 |
| **`NumberTheory.prime_dvd_choose`** | 定理 | `p` 質數、`0 < k < p` ⇒ **`p ∣ C(p, k)`**（吸收恆等式＋Euclid 引理）。 |
| `NumberTheory.intCommRing` | 實例 | 整數是本庫意義下的交換環（欄位用 Lean core 的 `Int` 引理填入）。 |
| `NumberTheory.npow_int` | 定理 | 本庫的冪就是 core 的 `^`。 |
| `NumberTheory.nsmul_int` | 定理 | `nsmul m x = m·x`。 |
| `NumberTheory.npow_one_left` | 定理 | `1ⁿ = 1`。 |
| `NumberTheory.dvd_sumRange` | 定理 | 每項都被 `d` 整除 ⇒ 有限和被 `d` 整除。 |
| `NumberTheory.add_one_pow_prime` | 定理 | `(x + 1)ᵖ = xᵖ + 1 + M`，其中 `p ∣ M`（`p` 質數；二項式定理的中間項）。 |
| **`NumberTheory.fermat_little`** | 定理 | **費馬小定理**：`p` 質數 ⇒ `p ∣ aᵖ − a`（對每個自然數 `a`）。 對 `a` 歸納：`(a+1)ᵖ − (a+1) = M + (aᵖ − a)`，`M` 是二項式展開的中間項。 |

### 算術基本定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prodL` | 定義 | 串列的乘積。 |
| `NumberTheory.prodL_perm` | 定理 | 排列不改變乘積。 |
| **`NumberTheory.exists_prime_factorization`** | 定理 | **存在性**：每個 `n ≥ 1` 都是一串質數的乘積。 |
| `NumberTheory.prime_mem_of_dvd_prodL` | 定理 | 質數整除質數串列的乘積 ⇒ 它出現在串列中。 |
| **`NumberTheory.prime_factorization_unique`** | 定理 | **唯一性**：兩串質數乘積相同 ⇒ 只差排列順序。 |

### Bézout 恆等式與中國剩餘定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.bezout`** | 定理 | **Bézout 恆等式**：存在整數 `x, y` 使 `x·a + y·b = gcd(a, b)`（輾轉相除法，對 `a` 強歸納）。 |
| **`NumberTheory.crt`** | 定理 | **中國剩餘定理**（兩個模數）：`gcd(m, n) = 1` ⇒ 對任意整數 `a, b`， 存在 `x` 使 `m ∣ x − a` 且 `n ∣ x − b`。取 `x = a·v·n + b·u·m`（`u·m + v·n = 1`）。 |

### Wilson 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.fermat_mod` | 定理 | 費馬小定理（模形式）：`p ∤ x` ⇒ `xᵖ⁻¹ ≡ 1 (mod p)`。 |
| `NumberTheory.prodSel` | 定義 | 由布林謂詞選出的乘積：`∏_{k < n, s k} k`。 |
| `NumberTheory.prodSel_congr` | 定理 | 兩個謂詞在 `[0, n)` 上一致 ⇒ 乘積相同。 |
| `NumberTheory.eraseSel` | 定義 | 從謂詞拿掉 `a`。 |
| `NumberTheory.prodSel_erase` | 定理 | `a` 被選中且 `a < n` ⇒ 乘積可以把 `a` 提出來。 |
| **`NumberTheory.prodSel_pairing`** | 定理 | **兩兩配對**：`s ⊆ [0, N)` 在「模 `p` 反元素」`inv` 下封閉、沒有不動點 ⇒ `∏ s ≡ 1 (mod p)`。 對 `N` 歸納：若最大可能元素 `N − 1` 被選中，就連同它的反元素一起拿掉。 |
| `NumberTheory.invMod` | 定義 | 模 `p` 反元素（由費馬小定理）：`x⁻¹ = xᵖ⁻² mod p`。 |
| `NumberTheory.mul_invMod` | 定理 | `1 ≤ x < p` ⇒ `x · x⁻¹ ≡ 1 (mod p)`。 |
| `NumberTheory.invMod_spec` | 定理 | `2 ≤ x ≤ p − 2` ⇒ 反元素也在 `[2, p − 2]`、不等於自己、且反元素的反元素是自己。 |
| `NumberTheory.fact_eq_prodSel` | 定理 | `n! = ∏_{1 ≤ k ≤ n} k`。 |
| **`NumberTheory.wilson`** | 定理 | **Wilson 定理**：`p` 質數 ⇒ `p ∣ (p − 1)! + 1`，即 `(p − 1)! ≡ −1 (mod p)`。 `(p − 1)! = 1 · (p − 1) · ∏_{2 ≤ x ≤ p−2} x`，後者的元素與其模反元素兩兩配對，乘積 `≡ 1`。 |

### Euler 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.coprimeList` | 定義 | 小於 `n` 且與 `n` 互質的數（由小到大）。 |
| **`NumberTheory.totient`** | 定義 | **Euler φ 函數**：`φ(n) = #{k < n \| gcd(k, n) = 1}`。 |
| `NumberTheory.mem_coprimeList` | 定理 |  |
| `NumberTheory.exists_inv_mod` | 定理 | 模 `n` 的反元素（Bézout）：`gcd(a, n) = 1`、`n ≥ 2` ⇒ 有 `b` 使 `a·b ≡ 1 (mod n)`。 |
| `NumberTheory.coprime_prodL` | 定理 | 互質數的乘積仍與 `n` 互質。 |
| `NumberTheory.prodL_map_mul_mod` | 定理 | 每項乘 `a` 再取模：`∏ (a·k mod n) ≡ a^\|l\| ∏ k (mod n)`。 |
| `NumberTheory.perm_coprimeList` | 定理 | 乘 `a`（與 `n` 互質）再取模是 `coprimeList n` 的一個排列。 |
| **`NumberTheory.euler`** | 定理 | **Euler 定理**：`gcd(a, n) = 1` ⇒ `a^φ(n) ≡ 1 (mod n)`。 `k ↦ a·k mod n` 是與 `n` 互質的剩餘的排列，所以 `∏ k ≡ a^φ(n) ∏ k`；`∏ k` 與 `n` 互質，可以消去。 |
| `NumberTheory.euler_mod` | 定理 | 模的形式：`n ≥ 2`、`gcd(a, n) = 1` ⇒ `a^φ(n) mod n = 1`。 |
| `NumberTheory.length_filter_ne_zero` | 定理 | `[0, m)` 中非零的數有 `m − 1` 個。 |
| **`NumberTheory.totient_prime`** | 定理 | **`φ(p) = p − 1`**（`p` 質數）：`0 < k < p` 都與 `p` 互質。 |
| `NumberTheory.fermat_of_euler` | 定理 | 費馬小定理是 Euler 定理的特例：`p ∤ a` ⇒ `p ∣ a^{p−1} − 1`。 |

---

## 3. Minilib.WilsonIff

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.prime_of_wilson`** | 定理 | **Wilson 定理的逆**。 |
| **`NumberTheory.wilson_iff`** | 定理 | **`n` 是質數 ⇔ `n ∣ (n − 1)! + 1`**（`n ≥ 2`）。 |

---

## 4. Minilib.Fibonacci

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.fib` | 定義 | Fibonacci 數。 |
| `NumberTheory.fib_add_two` | 定理 |  |
| **`NumberTheory.cassini`** | 定理 | **Cassini 恆等式** `F(n)F(n+2) − F(n+1)² = (−1)ⁿ⁺¹`。 |
| **`NumberTheory.fib_coprime`** | 定理 | **相鄰兩項互質**。 |
| **`NumberTheory.fib_add`** | 定理 | **加法公式** `F(m + n + 1) = F(m + 1)F(n + 1) + F(m)F(n)`。 |

---

## 5. Minilib.Nicomachus

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.triSum` | 定義 | `1 + 2 + ⋯ + n`。 |
| `NumberTheory.cubeSum` | 定義 | `1³ + 2³ + ⋯ + n³`。 |
| `NumberTheory.two_mul_triSum` | 定理 |  |
| `NumberTheory.four_mul_cubeSum` | 定理 |  |
| **`NumberTheory.nicomachus`** | 定理 | **Nicomachus 定理** `Σ k³ = (Σ k)²`。 |

---

## 6. Minilib.Binet

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real.sqrt5` | 定義 | `√5`。 |
| `Real.sqrt5_sq` | 定理 |  |
| `Real.phi` | 定義 | 黃金比 `φ = (1 + √5)/2`。 |
| `Real.psi` | 定義 | `ψ = (1 − √5)/2`。 |
| `Real.two_inv` | 定理 |  |
| `Real.phi_sq` | 定理 |  |
| `Real.phi_sub_psi` | 定理 |  |
| `Real.natCast_fib_add_two` | 定理 |  |
| **`Real.binet`** | 定理 | **Binet 公式** `√5·Fₙ = φⁿ − ψⁿ`。 |

---

## 7. Minilib.GoldenRatio

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real.sqrt5_bounds` | 定理 |  |
| `Real.sqrt5_pos` | 定理 |  |
| **`Real.fib_sub_phi`** | 定理 | **`Fₙ₊₁ − φ·Fₙ = ψⁿ`**。 |
| `Real.abs_psi_lt_one` | 定理 |  |
| `Real.abs_npow'` | 定理 |  |
| `Real.fib_succ_pos` | 定理 |  |
| **`Real.tendsTo_fib_ratio`** | 定理 | **`Fₙ₊₂ / Fₙ₊₁ → φ`**。 |

---

## 8. Minilib.FermatNumbers

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.fermat` | 定義 | Fermat 數 `2^(2ⁿ) + 1`。 |
| `NumberTheory.prodF` | 定義 | `F₀F₁⋯Fₙ₋₁`。 |
| **`NumberTheory.prodF_add_two`** | 定理 | **`F₀⋯Fₙ₋₁ + 2 = Fₙ`**。 |
| `NumberTheory.fermat_dvd_prodF` | 定理 |  |
| `NumberTheory.fermat_odd` | 定理 |  |
| **`NumberTheory.fermat_coprime`** | 定理 | **Fermat 數兩兩互質**。 |

---

## 9. Minilib.FibGcd

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.gcd_fib_add` | 定理 | `gcd(Fₖ₊ₙ, Fₙ) = gcd(Fₖ, Fₙ)`。 |
| `NumberTheory.gcd_fib_mod` | 定理 | `gcd(Fₙ, Fₘ) = gcd(F_{n mod m}, Fₘ)`。 |
| **`NumberTheory.fib_gcd`** | 定理 | **`gcd(Fₘ, Fₙ) = F_{gcd(m, n)}`**。 |

---

## 10. Minilib.FibSums

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.sum_fib`** | 定理 | **`Σ_{k<n} Fₖ + 1 = Fₙ₊₁`**。 |
| **`NumberTheory.sum_fib_sq`** | 定理 | **`Σ_{k ≤ n} Fₖ² = Fₙ·Fₙ₊₁`**。 |
| **`NumberTheory.fib_odd`** | 定理 | **`F₂ₙ₊₁ = Fₙ² + Fₙ₊₁²`**。 |

---

## 11. Minilib.RationalRoot

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.sumZ` | 定義 | 整數的和 `f 0 + ⋯ + f (n − 1)`。 |
| `NumberTheory.sumZ_shift` | 定理 |  |
| `NumberTheory.dvd_sumZ` | 定理 |  |
| `NumberTheory.int_dvd_of_dvd_mul` | 定理 | `gcd(p, b) = 1`、`p ∣ a·b` ⇒ `p ∣ a`。 |
| **`NumberTheory.rational_root`** | 定理 | **有理根定理**：`Σ_{i≤n} aᵢ pⁱ qⁿ⁻ⁱ = 0`、`gcd(p, q) = 1` ⇒ `p ∣ a₀` 且 `q ∣ aₙ`。 |

---

## 12. Minilib.Mersenne

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.sub_one_dvd_pow_sub_one` | 定理 |  |
| **`NumberTheory.prime_of_mersenne`** | 定理 | **`2ⁿ − 1` 是質數 ⇒ `n` 是質數**。 |
| `NumberTheory.add_one_dvd_pow_odd_int` | 定理 |  |
| `NumberTheory.add_one_dvd_pow_odd` | 定理 |  |
| **`NumberTheory.fermat_prime_odd_factor`** | 定理 | **`n ≥ 1`、`2ⁿ + 1` 是質數 ⇒ `n` 沒有大於 1 的奇因數**（`n` 是 2 的冪）。 |

---

## 13. Minilib.Perfect

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.divisors` | 定義 | `n` 的所有因數（`n ≥ 1` 時）。 |
| **`NumberTheory.sigma`** | 定義 | **因數和** `σ(n)`。 |
| `NumberTheory.mem_divisors` | 定理 |  |
| `NumberTheory.nodup_divisors` | 定理 |  |
| `NumberTheory.dvd_two_pow` | 定理 | `d ∣ 2ᵏ` ⇒ `d = 2ⁱ`（`i ≤ k`）。 |
| `NumberTheory.dvd_two_pow_mul` | 定理 | `q` 為奇質數、`d ∣ 2ᵏq` ⇒ `d = 2ⁱ` 或 `d = 2ⁱq`（`i ≤ k`）。 |
| `NumberTheory.divList` | 定義 | 明列的因數串列 `[2⁰, …, 2ᵏ, 2⁰q, …, 2ᵏq]`。 |
| `NumberTheory.two_pow_inj` | 定理 |  |
| `NumberTheory.nodup_divList` | 定理 |  |
| `NumberTheory.mem_divList` | 定理 |  |
| `NumberTheory.sum_two_pow` | 定理 |  |
| `NumberTheory.sum_two_pow_mul` | 定理 |  |
| **`NumberTheory.sigma_two_pow_mul`** | 定理 | **`σ(2ᵏq) + (1 + q) = 2ᵏ⁺¹(1 + q)`**，即 `σ(2ᵏq) = (2ᵏ⁺¹ − 1)(1 + q)`（`q` 奇質數）。 |
| **`NumberTheory.euclid_perfect`** | 定理 | **Euclid**：`2ᵏ⁺¹ − 1` 是質數 ⇒ `N = 2ᵏ(2ᵏ⁺¹ − 1)` 是完全數，`σ(N) = 2N`。 |

---

## 14. Minilib.Set

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set` | 定義 | 集合＝謂詞。 |
| `—` | 實例 | 屬於集合＝謂詞成立。 |
| `—` | 實例 | 子集。 |
| `Set.empty` | 定義 | 空集。 |
| `Set.univ` | 定義 | 全集。 |
| `Set.union` | 定義 | 聯集。 |
| `Set.inter` | 定義 | 交集。 |
| `Set.compl` | 定義 | 補集。 |
| `Set.diff` | 定義 | 差集。 |
| `Set.singleton` | 定義 | 單元集。 |
| `Set.image` | 定義 | 映像。 |
| `Set.preimage` | 定義 | 原像。 |
| `—` | 實例 | `∪` 運算。 |
| `—` | 實例 | `∩` 運算。 |
| `—` | 實例 | `\` 運算。 |
| `—` | 實例 | `∅` 記號。 |

### 外延性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.ext` | 定理 | 集合外延性：逐點等價則相等。 |
| `Set.mem_union` | 定理 |  |
| `Set.mem_inter` | 定理 |  |
| `Set.mem_compl` | 定理 |  |
| `Set.mem_diff` | 定理 |  |
| `Set.mem_singleton` | 定理 |  |
| `Set.mem_image` | 定理 |  |
| `Set.diff_subset` | 定理 | 差集包含於原集合。 |
| `Set.image_mono` | 定理 | 映像對子集單調。 |
| `Set.mem_preimage` | 定理 |  |
| `Set.not_mem_empty` | 定理 |  |
| `Set.mem_univ` | 定理 |  |

### 子集

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.subset_refl` | 定理 |  |
| `Set.subset_trans` | 定理 |  |
| `Set.subset_antisymm` | 定理 |  |
| `Set.subset_union_left` | 定理 |  |
| `Set.subset_union_right` | 定理 |  |
| `Set.inter_subset_left` | 定理 |  |
| `Set.inter_subset_right` | 定理 |  |

### 冪等律、單位律、吸收律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.inter_self` | 定理 | 冪等律（交）。 |
| `Set.union_self` | 定理 | 冪等律（聯）。 |
| `Set.inter_univ` | 定理 | 單位律（交全集）。 |
| `Set.inter_empty` | 定理 | 單位律（交空集）。 |
| `Set.union_empty` | 定理 | 單位律（聯空集）。 |
| `Set.diff_self` | 定理 | 自差為空。 |
| `Set.union_inter_self` | 定理 | 吸收律（聯交）。 |
| `Set.inter_union_self` | 定理 | 吸收律（交聯）。 |

### 交換律與結合律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.inter_comm` | 定理 |  |
| `Set.union_comm` | 定理 |  |
| `Set.inter_assoc` | 定理 |  |
| `Set.union_assoc` | 定理 |  |

### 分配律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.inter_distrib_left` | 定理 |  |
| `Set.union_distrib_left` | 定理 |  |
| `Set.inter_distrib_right` | 定理 | 分配律（右版本，由左版本與交換律導出）。 |
| `Set.union_distrib_right` | 定理 | 分配律（右版本，由左版本與交換律導出）。 |

### 補集與德摩根律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.compl_inter` | 定理 |  |
| `Set.compl_union` | 定理 |  |
| `Set.union_compl` | 定理 | 排中律的集合形式：`s ∪ sᶜ = univ`（依賴 `em`）。 |
| `Set.eq_union_diff` | 定理 | 子集的差集分解：`s ⊆ t` 時 `t` 可拆成 `s` 與 `t \ s`（依賴 `em`）。 |
| `Set.union_diff_self` | 定理 | 差集只補上不在 `s` 的部分（無條件成立，依賴 `em`）。 |
| `Set.inter_compl_self` | 定理 | `s ∩ sᶜ = ∅`。 |
| `Set.compl_compl` | 定理 | 雙重補集回到原集合（依賴 `em`）。 |
| `Set.compl_empty` | 定理 | 空集的補集是全集。 |
| `Set.compl_univ` | 定理 | 全集的補集是空集。 |

### 映像與原像

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.image_union` | 定理 |  |
| `Set.preimage_union` | 定理 |  |
| `Set.preimage_inter` | 定理 |  |
| `Set.preimage_compl` | 定理 |  |
| `Set.preimage_mono` | 定理 | 原像對子集單調。 |

---

## 15. Minilib.SigmaAlgebra

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.iUnion` | 定義 | 可數聯集 `⋃ₙ Aₙ`。 |
| `MeasureTheory.iInter` | 定義 | 可數交集 `⋂ₙ Aₙ`。 |
| `MeasureTheory.mem_iUnion` | 定理 |  |
| `MeasureTheory.mem_iInter` | 定理 |  |
| `MeasureTheory.subset_iUnion` | 定理 |  |
| **`MeasureTheory.SigmaAlgebra`** | 結構 | **σ-代數**。 |
| `MeasureTheory.SigmaAlgebra.empty_meas` | 定理 |  |
| `MeasureTheory.SigmaAlgebra.union_meas` | 定理 | 兩個集合的聯集（取 `A₀ = s`，其餘 `= t`）。 |
| `MeasureTheory.SigmaAlgebra.compl_compl_eq` | 定理 |  |
| `MeasureTheory.SigmaAlgebra.inter_meas` | 定理 |  |
| `MeasureTheory.SigmaAlgebra.diff_meas` | 定理 |  |
| `MeasureTheory.SigmaAlgebra.iInter_meas` | 定理 |  |
| `MeasureTheory.SigmaAlgebra.top` | 定義 | 最大的 σ-代數：所有集合都可測。 |

---

## 16. Minilib.Function

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Fn.Bijective`** | 定義 | **雙射**：既單射又滿射。 |

### 恆等與合成

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Fn.injective_id` | 定理 |  |
| `Fn.surjective_id` | 定理 |  |
| `Fn.bijective_id` | 定理 |  |
| `Fn.injective_comp` | 定理 | 單射的合成是單射。 |
| `Fn.surjective_comp` | 定理 | 滿射的合成是滿射。 |
| `Fn.bijective_comp` | 定理 | 雙射的合成是雙射。 |
| `Fn.injective_of_comp` | 定理 | `g ∘ f` 單射 ⇒ `f` 單射。 |
| `Fn.surjective_of_comp` | 定理 | `g ∘ f` 滿射 ⇒ `g` 滿射。 |

### 反函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Fn.injective_of_leftInverse` | 定理 | 有左反函數（`g (f x) = x`）⇒ 單射。 |
| `Fn.surjective_of_rightInverse` | 定理 | 有右反函數（`f (g y) = y`）⇒ 滿射。 |
| **`Fn.bijective_iff_has_inverse`** | 定理 | **雙射 ⇔ 有雙邊反函數**（`⇒` 用選擇：對每個 `y` 取一個原像）。 |
| `Fn.inverse_unique` | 定理 | 反函數唯一：兩個雙邊反函數相等。 |

### 與集合的關係

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Fn.preimage_image_of_injective` | 定理 | 單射 ⇒ `f⁻¹(f(s)) = s`。 |
| `Fn.image_preimage_of_surjective` | 定理 | 滿射 ⇒ `f(f⁻¹(t)) = t`。 |
| `Fn.image_inter_of_injective` | 定理 | 單射 ⇒ `f(s ∩ t) = f(s) ∩ f(t)`。 |

### Cantor 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Fn.cantor`** | 定理 | **Cantor 定理**：沒有從 `α` 到 `Set α` 的滿射（對角論證：`{x \| x ∉ f x}` 不在值域中）。 |

---

## 17. Minilib.SetTheory

### Knaster–Tarski 不動點定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SetTheory.Monotone` | 定義 | `F` 單調：`s ⊆ t ⇒ F s ⊆ F t`。 |
| `SetTheory.lfp` | 定義 | 最小不動點：所有滿足 `F s ⊆ s` 的集合之交。 |
| `SetTheory.lfp_le` | 定理 | `lfp` 包含於任何前不動點：`F s ⊆ s ⇒ lfp F ⊆ s`。 |
| `SetTheory.lfp_prefixed` | 定理 | `F (lfp F) ⊆ lfp F`。 |
| **`SetTheory.lfp_fixed`** | 定理 | **Knaster–Tarski**：單調映射的 `lfp` 是不動點。 |
| **`SetTheory.lfp_least`** | 定理 | `lfp` 是**最小**的不動點：任何不動點都包含它。 |

### Schröder–Bernstein 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SetTheory.compl_subset_compl` | 定理 | 補集反序：`s ⊆ t ⇒ tᶜ ⊆ sᶜ`。 |
| `SetTheory.sbMap` | 定義 | Schröder–Bernstein 用的單調映射 `F(S) = (g((f S)ᶜ))ᶜ`。 |
| `SetTheory.sbMap_mono` | 定理 |  |
| **`SetTheory.schroeder_bernstein`** | 定理 | **Schröder–Bernstein 定理**：`f : α → β`、`g : β → α` 都是單射 ⇒ 存在雙射 `α → β`。 取 `sbMap` 的最小不動點 `S`：在 `S` 上用 `f`，在 `Sᶜ = g((f S)ᶜ)` 上用 `g⁻¹`。 |

### 可數性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SetTheory.Countable` | 定義 | 可數：存在到 `ℕ` 的單射。 |
| `SetTheory.tri` | 定義 | 三角數 `T d = 0 + 1 + ⋯ + d`（遞迴定義，免除法）。 |
| `SetTheory.tri_add_lt` | 定理 | `s < t` ⇒ `T s + s < T t`：對角線 `s` 上的編號都小於下一條對角線。 |
| **`SetTheory.pair`** | 定義 | **Cantor 配對**：`(a, b) ↦ T(a + b) + b`（沿對角線編號）。 |
| `SetTheory.unpair` | 定義 | 配對的逆：沿對角線走 `n` 步。 |
| `SetTheory.pair_unpair` | 定理 | `pair (unpair n) = n`。 |
| `SetTheory.pair_injective` | 定理 | 配對是單射：對角線編號區間互不重疊。 |
| **`SetTheory.pair_bijective`** | 定理 | **`ℕ × ℕ` 與 `ℕ` 一一對應**（Cantor 配對是雙射）。 |
| `SetTheory.zigzag` | 定義 | `ℤ → ℕ` 的「之字形」編號：`0, −1, 1, −2, 2, …` ↦ `0, 1, 2, 3, 4, …`。 |
| **`SetTheory.zigzag_bijective`** | 定理 | **`ℤ` 與 `ℕ` 一一對應**。 |
| `SetTheory.countable_nat` | 定理 |  |
| `SetTheory.countable_int` | 定理 |  |
| **`SetTheory.countable_prod`** | 定理 | **可數集的乘積可數**。 |
| `SetTheory.CountableSet` | 定義 | 集合 `s` 可數：在 `s` 上有到 `ℕ` 的單射。 |
| **`SetTheory.countable_iUnion`** | 定理 | **可數個可數集的併仍可數**（用選擇公理挑出每個集合的單射與每點所屬的集合）。 |
| **`SetTheory.not_countable_set_nat`** | 定理 | **`ℕ` 的子集全體不可數**（由 Cantor 定理）：沒有 `Set ℕ → ℕ` 的單射。 |

---

## 18. Minilib.Zorn

### 鏈、上界、上確界、極大元素

| 名稱 | 種類 | 說明 |
|---|---|---|
| `IsChain` | 定義 | 鏈：兩兩可比的集合。 |
| `IsUB` | 定義 | `u` 是 `C` 的上界。 |
| `IsSup` | 定義 | `s` 是 `C` 的上確界（最小上界）。 |
| `IsMaximal` | 定義 | `m` 是極大元素：沒有比它嚴格更大的元素。 |
| `isChain_empty` | 定理 | 空集是鏈。 |

### Bourbaki–Witt 不動點定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`bourbaki_witt`** | 定理 | **Bourbaki–Witt 不動點定理**：偏序上每條鏈都有上確界時， 膨脹映射 `f`（處處 `x ≤ f x`）必有不動點。 |

### 鏈的集合：聯集是上確界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ChainSet` | 定義 | `α` 的所有鏈（子型別）。 |
| `chainLe` | 定義 | 鏈之間的序：包含。 |
| `chainUnion_isSup` | 定理 | 鏈的族的聯集仍是鏈，且是該族在包含序下的上確界。 |

### Zorn 引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`zorn`** | 定理 | **Zorn 引理**：偏序中每條鏈都有上界，則存在極大元素。 |
| **`hausdorff_maximal_chain`** | 定理 | **Hausdorff 極大鏈原理**：每個偏序都有極大鏈（不需任何上界假設）。 |
| **`zorn_above`** | 定理 | **Zorn 引理（加強版）**：每條鏈都有上界時， 任一元素 `a` 之上都有極大元素。 |

### 良序定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `IsWellOrder` | 定義 | 良序：全序，且每個非空子集都有最小元素。 |
| `PartialWO` | 結構 | 部分良序：某個子集上的良序（關係只在該子集內成立）。 |
| `PartialWO.le` | 定義 | 部分良序之間的序：尾端擴張（舊集合是新集合的初始段，關係不變）。 |
| `partialWO_chain_ub` | 定理 | 部分良序的鏈有上界：承載集合取聯集，關係取聯集。 |
| **`well_ordering`** | 定理 | **良序定理**：每個型別都有一個良序。 |

### 超限歸納

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`transfinite_induction`** | 定理 | **超限歸納**：良基關係 `r` 上的歸納原理—— 若每個 `x` 的性質可由所有 `y < x` 的性質推出，則性質處處成立。 |
| `IsWellOrder.minimal` | 定理 | 良序的最小元素原理：良序下每個非空集合有最小元素 （`IsWellOrder` 的第四分量，單獨列出方便引用）。 |

---

## 19. Minilib.Finite

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`pigeonhole_nat`** | 定理 | **鴿籠原理**（`Nat` 版）：`f` 把 `[0, n)` 單射地送進 `[0, m)`，則 `n ≤ m`。 |
| **`Fin.le_of_injective`** | 定理 | **鴿籠原理**（`Fin` 版）：`Fin n → Fin m` 單射 ⇒ `n ≤ m`。 |
| `Fin.not_injective_succ` | 定理 | 沒有 `Fin (n + 1) → Fin n` 的單射：`n + 1` 隻鴿子放不進 `n` 個籠子而不撞。 |
| **`pigeonhole`** | 定理 | **鴿籠原理**（碰撞形式）：`m < n` 時，`Fin n → Fin m` 必有兩個不同的點撞在一起。 |

---

## 20. Minilib.TwoSquares

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prodN` | 定義 | `Π_{i<k} g i`（自然數）。 |
| `NumberTheory.fact_add` | 定理 | `(n + k)! = n! · Π_{i<k} (n + 1 + i)`。 |
| `NumberTheory.prodN_desc` | 定理 | `Π_{i<j} (n − i) · (n − j)! = n!`（`j ≤ n`）。 |
| `NumberTheory.prod_congr_neg` | 定理 | `Π_{i<j} (2m + 1 + i) ≡ (−1)ʲ Π_{i<j} (2m − i)`（模 `4m + 1`）：每個因數 `2m + 1 + i ≡ −(2m − i)`。 |
| `NumberTheory.neg_one_pow_even` | 定理 |  |
| **`NumberTheory.sq_eq_neg_one`** | 定理 | **`−1` 是模 `p` 的平方**：`p = 4m + 1` 質數 ⇒ `p ∣ ((2m)!)² + 1`。 |

### Thue 引理與二平方和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.exists_sqrt_nat` | 定理 | 整數平方根：`s² ≤ n < (s + 1)²`。 |
| `NumberTheory.dvd_sub_of_mod_eq` | 定理 | 模相等 ⇒ 差被整除（整數）。 |
| `NumberTheory.eq_of_dvd_lt_two_mul` | 定理 | `p ∣ n`、`0 < n < 2p` ⇒ `n = p`。 |
| `NumberTheory.two_sq_alg` | 定理 | 代數恆等式：`A + yB ≡ 0`、`x + y ≡ 0`、`x² + 1 ≡ 0` ⇒ `A² + B² ≡ 0`。 |
| **`NumberTheory.two_squares`** | 定理 | **Fermat 二平方和定理**：質數 `p ≡ 1 (mod 4)` ⇒ `p = a² + b²`。 |

---

## 21. Minilib.QuadResidue

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.pow_pred_mod` | 定理 | `(p − 1)ᵐ mod p`：偶次為 1，奇次為 `p − 1`。 |
| `NumberTheory.odd_of_prime` | 定理 | 奇質數。 |
| **`NumberTheory.mod_four_of_dvd_sq_add_one`** | 定理 | **奇質數 `p ∣ x² + 1` ⇒ `p ≡ 1 (mod 4)`**。 |
| **`NumberTheory.neg_one_sq_iff`** | 定理 | **`−1` 是模 `p` 的平方 ⇔ `p ≡ 1 (mod 4)`**（奇質數 `p`）。 |
| **`NumberTheory.exists_prime_mod_four_one`** | 定理 | **`4k + 1` 型質數有無限多個**。 |

---

## 22. Minilib.SqrtOneMod

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.sq_eq_one_mod`** | 定理 | **`x² ≡ 1 (mod p)` ⇒ `x ≡ ±1 (mod p)`**。 |
| **`NumberTheory.pow_half_mod`** | 定理 | **`a^((p−1)/2) ≡ ±1 (mod p)`**（`p` 奇質數、`p ∤ a`）。 |

---

## 23. Minilib.PrimeThree

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.mod_four_of_factors` | 定理 | 質因數全是 `4k + 1` 型 ⇒ 本身是 `4k + 1` 型。 |
| **`NumberTheory.exists_prime_mod_four_three`** | 定理 | **`4k + 3` 型質數有無限多個**。 |

---

## 24. Minilib.MobiusInversion

### 串列小引理（排列、重索引、分割）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.perm_sum` | 定理 | 排列不改變串列的和（交換律與結合律的加法）。 |
| `NumberTheory.nodup_map_injOn` | 定理 | 在串列上單射的映射保持無重複。 |
| `NumberTheory.perm_map_of_bijection` | 定理 | 雙射重索引：`g` 把無重複串列 `l` 雙射到無重複串列 `l'`，則 `map g l` 是 `l'` 的排列。 |
| `NumberTheory.sum_map_filter_partition` | 定理 | 和的分割：依布林謂詞把串列分成兩半，整數和是兩半之和。 |
| `NumberTheory.mul_sum_map` | 定理 | 常數倍分配進串列和。 |
| `NumberTheory.sum_map_bind` | 定理 | `bind` 的和：先展開再求和，等於逐項求和再總和。 |
| `NumberTheory.sum_map_eq_single` | 定理 | 無重複串列的和若只有一項可能非零，和就是該項。 |

### 除數和

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.divSum`** | 定義 | **除數和** `Σ_{d∣n} f(d)`（整數值）。 |
| `NumberTheory.divSum_congr` | 定理 | 除數和的逐項同餘。 |

### 最小質因數與 Möbius 函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.leastFacAux` | 定義 | 試除法輔助：由 `d` 起往上找 `n` 的因數（`fuel` 步內）。 |
| **`NumberTheory.leastFac`** | 定義 | **最小質因數**（`n ≥ 2` 時是質數且整除 `n`，見 `leastFac_spec`）。 |
| `NumberTheory.prime_of_minimal` | 定理 | 最小因數是質數：`d ∣ n` 且 `n` 沒有比 `d` 小的 ≥2 因數，則 `d` 是質數。 |
| `NumberTheory.leastFacAux_spec` | 定理 | 試除法的正確性：回傳值是質數、整除 `n`，且不大於 `n` 的任何 ≥2 因數。 |
| **`NumberTheory.leastFac_spec`** | 定理 | **`leastFac n` 是質數、整除 `n`，且是最小的 ≥2 因數**（`n ≥ 2`）。 |
| `NumberTheory.mobiusAux` | 定義 | Möbius 函數的燃料遞迴：剝掉最小質因數，重複出現則為 0，否則變號。 |
| **`NumberTheory.mobius`** | 定義 | **Möbius 函數** `μ`：`μ(1) = 1`；`n` 有平方質因數時 `μ(n) = 0`； 否則 `μ(n) = (-1)^(相異質因數個數)`（由遞迴 `mobius_eq` 刻劃）。 |
| `NumberTheory.mobiusAux_indep` | 定理 | 燃料夠多時 `mobiusAux` 與燃料無關。 |
| **`NumberTheory.mobius_eq`** | 定理 | **`μ` 的遞迴刻劃**（`n ≥ 2`，`p = leastFac n`）： `p² ∣ n` ⇒ `μ(n) = 0`，否則 `μ(n) = -μ(n/p)`。 |
| `NumberTheory.mobius_zero` | 定理 | `μ(0) = 0`。 |
| **`NumberTheory.mobius_one`** | 定理 | **`μ(1) = 1`**。 |
| **`NumberTheory.mobius_prime`** | 定理 | **`μ(p) = -1`**（`p` 質數）。 |
| **`NumberTheory.mobius_mul_prime`** | 定理 | **`μ(pe)` 的遞迴**（`p` 質數）：`p ∣ e` ⇒ `μ(pe) = 0`，否則 `μ(pe) = -μ(e)`。 對 `e` 強歸納：`pe` 的最小質因數 `q` 若不是 `p`，就先剝 `q` 再用歸納假設。 |
| `NumberTheory.sum_map_natCast` | 定理 | 自然數串列和的 cast。 |
| `NumberTheory.sum_map_zero` | 定理 | 全零項的和為零。 |
| `NumberTheory.sum_map_neg` | 定理 | 逐項取負的和是和的負。 |
| `NumberTheory.sum_map_reindex` | 定理 | 重索引求和：`g` 把 `l` 排列到 `l'`，且 `f x = h (g x)`，則兩邊的和相等。 |
| **`NumberTheory.divSum_mobius`** | 定理 | **`Σ_{d∣n} μ(d) = [n = 1]`**。`n ≥ 2` 時取質因數 `p ∣ n`， 依 `p ∣ d` 與否分割除數和，兩半互為負數。 |

### 除數對與 Möbius 反演

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.nodup_flatMap` | 定理 | `flatMap` 保持無重複（各纖維無重複且兩兩不交）。 |
| `NumberTheory.divPairs` | 定義 | 除數對 `(d, e)`：`d ∣ n` 且 `e ∣ n/d`。 |
| `NumberTheory.mem_divPairs` | 定理 | 除數對的成員刻劃。 |
| `NumberTheory.nodup_divPairs` | 定理 | 除數對串列無重複。 |
| `NumberTheory.pairSum` | 定義 | 除數對上的和 `Σ_{d∣n} Σ_{e∣n/d} F(d, e)`。 |
| `NumberTheory.pairSum_eq` | 定理 | 除數對和等於逐層除數和。 |
| `NumberTheory.mem_divPairs_swap` | 定理 | 除數對交換：`(d, e) ∈ divPairs n ⇒ (e, d) ∈ divPairs n`。 |
| `NumberTheory.pairSum_swap` | 定理 | 除數對和的交換律：`Σ_{d∣n} Σ_{e∣n/d} F(d,e) = Σ_{e∣n} Σ_{d∣n/e} F(d,e)`。 |
| `NumberTheory.pairSum_mobius` | 定理 | 關鍵計算：`Σ_{d∣n} Σ_{e∣n/d} μ(d)·f(e) = f(n)`（交換後用 `divSum_mobius`）。 |
| **`NumberTheory.mobius_inversion`** | 定理 | **Möbius 反演**：`Σ_{d∣n} μ(d)·(Σ_{e∣n/d} f(e)) = f(n)`。 |
| **`NumberTheory.mobius_inversion'`** | 定理 | **Möbius 反演（反方向）**：`g(n) = Σ_{d∣n} μ(d)·f(n/d)` ⇒ `Σ_{d∣n} g(d) = f(n)`。 |

### φ 的乘法性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prodList` | 定義 | 串列的笛卡兒積。 |
| `NumberTheory.mem_prodList` | 定理 | 笛卡兒積的成員刻劃。 |
| `NumberTheory.length_prodList` | 定理 | 笛卡兒積的長度是長度的乘積。 |
| `NumberTheory.nodup_prodList` | 定理 | 笛卡兒積保持無重複。 |
| `NumberTheory.nodup_coprimeList` | 定理 | `coprimeList n` 無重複。 |
| **`NumberTheory.totient_mul`** | 定理 | **`φ` 的乘法性**：`gcd(m, n) = 1` ⇒ `φ(mn) = φ(m)·φ(n)`。 `k ↦ (k mod m, k mod n)` 是中國剩餘定理給出的雙射。 |

### `Σ_{d∣n} φ(d) = n`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.length_filter_partition` | 定理 | 長度的分割：依布林謂詞分成兩半。 |
| `NumberTheory.length_eq_sum_filter` | 定理 | 纖維計數：依 `f` 的值分類，串列長度是各纖維長度之和。 |
| **`NumberTheory.sum_totient_divisors`** | 定理 | **`Σ_{d∣n} φ(d) = n`**（`n ≥ 1`）：把 `[0, n)` 依 `gcd(k, n)` 分類， `gcd(k, n) = g` 的 `k` 有 `φ(n/g)` 個。 |
| **`NumberTheory.totient_eq_divSum_mobius`** | 定理 | **`φ(n) = Σ_{d∣n} μ(d)·(n/d)`**（由 `sum_totient_divisors` 與 Möbius 反演）。 |

---

## 25. Minilib.PrimitiveRoot

### 乘法階

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.exists_least_nat` | 定理 | 自然數上的最小元：有 `P n` ⇒ 有最小的 `d` 使 `P d`。 |
| `NumberTheory.exists_ordMod` | 定理 | 階的存在性（最小元形式）：若有正指數使 `a^d ≡ 1`，則有最小的這種 `d`。 |
| `NumberTheory.ordMod` | 定義 | `a` 模 `p` 的乘法階：最小的 `d > 0` 使 `a^d % p = 1`（不存在時任意）。 |
| `NumberTheory.ordMod_exists` | 定理 | `p ∤ a` 時階存在（費馬小定理給 `a^(p-1) ≡ 1`）。 |
| `NumberTheory.ordMod_spec` | 定理 |  |
| `NumberTheory.ordMod_pos` | 定理 | 階為正。 |
| **`NumberTheory.pow_ordMod`** | 定理 | **`a^(ordMod p a) ≡ 1 (mod p)`**。 |
| `NumberTheory.ordMod_min` | 定理 | 階是最小的：更小的正指數都不給 `1`。 |
| `NumberTheory.pow_mod_of_pow_eq_one` | 定理 | 若 `a^d ≡ 1 (mod p)`，則 `a^(dq + r) ≡ a^r (mod p)`。 |
| **`NumberTheory.ordMod_dvd_of_pow_eq_one`** | 定理 | **階整除任何使 `a^n ≡ 1` 的指數**。 |
| **`NumberTheory.ordMod_dvd_pred`** | 定理 | **階整除 `p - 1`**。 |
| `NumberTheory.mul_mod_cancel_left` | 定理 | 模 `p` 乘法消去律（`a` 與 `p` 互質時）。 |
| `NumberTheory.prime_dvd_pow` | 定理 | 質數整除冪 ⇒ 整除底數。 |
| `NumberTheory.gcd_prime_eq_one` | 定理 | 與質數互質：`p ∤ a` ⇒ `gcd(a, p) = 1`。 |

### `x^d - 1` 模 `p` 的根數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prime_dvd_mul_int` | 定理 | 質數整除整數乘積 ⇒ 整除某一因子（Euclid 引理的整數版）。 |
| **`NumberTheory.card_roots_mod_le`** | 定理 | **整係數多項式模質數的根數上界**：首項係數不被 `p` 整除的 `n` 次 多項式在 `[0, p)` 中至多 `n` 個根（因式定理逐一除去 `x - r`）。 |
| `NumberTheory.eval_replicate_zero_append_one` | 定理 | `eval (0…0 1) r = r^n`（係數串列 `replicate n 0 ++ [1]`）。 |
| `NumberTheory.eval_x_pow_sub_one` | 定理 | 多項式 `x^d - 1` 的係數串列求值。 |
| **`NumberTheory.card_roots_pow_eq_one_le`** | 定理 | **`x^d ≡ 1 (mod p)` 在 `[0, p)` 中至多 `d` 個解**（`d ≥ 1`）。 |

### 計數：`ψ(d) ≤ φ(d)`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.units` | 定義 | 模 `p` 的非零剩餘 `[1, p)`。 |
| `NumberTheory.mem_units` | 定理 |  |
| `NumberTheory.psi` | 定義 | `ψ(d)`：模 `p` 階恰為 `d` 的剩餘個數。 |
| `NumberTheory.exists_pow_mod_of_pow_eq_one` | 定理 | 若 `g` 的階為 `d`，則 `x^d ≡ 1 (mod p)` 的每個非零剩餘解都是 `g` 的冪： `g^0, …, g^(d-1)` 已是 `d` 個相異的根，而根至多 `d` 個。 |
| **`NumberTheory.psi_le_totient`** | 定理 | **`ψ(d) ≤ φ(d)`**：階為 `d` 的元素若存在，恰是某個 `g` 的冪 `g^i`（`i < d`、`gcd(i, d) = 1`）——因為 `x^d ≡ 1` 至多 `d` 個根， 而 `g^0, …, g^(d-1)` 已是 `d` 個相異的根。 |

### 原根存在

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.totient_pos` | 定理 | `φ(n) ≥ 1`（`n ≥ 1`）。 |
| `NumberTheory.sum_map_le` | 定理 | 逐項 `≤` ⇒ 和 `≤`。 |
| `NumberTheory.sum_map_lt` | 定理 | 逐項 `≤` 且一項 `<` ⇒ 和 `<`。 |
| **`NumberTheory.primitive_root_exists`** | 定理 | **原根存在**：質數 `p` ⇒ 存在 `g < p` 使 `g` 模 `p` 的階恰為 `p - 1` （模 `p` 乘法群是循環群）。計數論證：`Σ_{d∣p-1} ψ(d) = p - 1 = Σ_{d∣p-1} φ(d)` 且每項 `ψ(d) ≤ φ(d)`、`φ(p - 1) ≥ 1`， 故 `ψ(p - 1) > 0`。 |

---

## 26. Minilib.QuadReciprocityPrep

### 有限和/積（`sumTo`/`prodTo`）與排列不變性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.sumTo` | 定義 | `sumTo f n = f 0 + f 1 + ⋯ + f (n − 1)`。 |
| `NumberTheory.prodTo` | 定義 | `prodTo f n = f 0 · f 1 · ⋯ · f (n − 1)`。 |
| `NumberTheory.prodToZ` | 定義 | 整數版乘積 `prodToZ f n = f 0 · ⋯ · f (n − 1)`。 |
| `NumberTheory.sumTo_congr` | 定理 |  |
| `NumberTheory.prodTo_congr` | 定理 |  |
| `NumberTheory.prodToZ_congr` | 定理 |  |
| `NumberTheory.sumTo_add` | 定理 |  |
| `NumberTheory.sumTo_const` | 定理 |  |
| `NumberTheory.mul_sumTo` | 定理 |  |
| `NumberTheory.prodTo_mul` | 定理 |  |
| `NumberTheory.prodTo_const` | 定理 |  |
| `NumberTheory.sumTo_sumTo_comm` | 定理 | 雙重和交換次序。 |
| `NumberTheory.sumTo_eq_list_sum` | 定理 |  |
| `NumberTheory.prodTo_eq_list_prod` | 定理 |  |
| `NumberTheory.prodToZ_eq_list_prod` | 定理 |  |
| `NumberTheory.perm_sum_eq` | 定理 |  |
| `NumberTheory.perm_prod_eq` | 定理 |  |
| `NumberTheory.perm_prodZ_eq` | 定理 |  |
| `NumberTheory.nodup_map_inj_on` | 定理 | 單射映射保持 `Nodup`。 |
| `NumberTheory.perm_of_nodup_subset_length` | 定理 | 無重複、等長、包含 ⇒ 排列。 |
| **`NumberTheory.perm_map_range`** | 定理 | **單射自映射的和/積不變**：`f` 把 `[0, n)` 單射地映入自身 ⇒ `Σ f = Σ id`、`Π f = Π id`（整數版乘積亦然）。 |
| `NumberTheory.sumTo_perm` | 定理 |  |
| `NumberTheory.prodTo_perm` | 定理 |  |
| `NumberTheory.sumTo_indicator_lt` | 定理 | 指示函數和：`Σ_{k<n} [k < t] = min t n`。 |
| `NumberTheory.sumTo_indicator_ge` | 定理 | 指示函數和：`Σ_{k<n} [t ≤ k] = n − t`。 |

### Euler 判準與 Legendre 符號

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.euler_criterion`** | 定理 | **Euler 判準**：奇質數 `p` 時 `a^{(p−1)/2} mod p ∈ {0, 1, p−1}`， 且為 `0` 若且唯若 `p ∣ a`。 |
| **`NumberTheory.legendre`** | 定義 | **Legendre 符號** `(a/p)`（Euler 判準形式）：`p ∣ a` 時 `0`， `a^{(p−1)/2} ≡ 1 (mod p)` 時 `1`，否則 `−1`。 |
| `NumberTheory.legendre_eq_zero` | 定理 |  |
| `NumberTheory.legendre_of_dvd` | 定理 |  |
| `NumberTheory.legendre_eq_one` | 定理 |  |
| `NumberTheory.legendre_eq_neg_one` | 定理 |  |
| `NumberTheory.legendre_mod` | 定理 | Legendre 符號只依賴 `a mod p`。 |
| `NumberTheory.legendre_one` | 定理 | `(1/p) = 1`（`p ≥ 2`）。 |
| `NumberTheory.dvd_mul_right_int` | 定理 | `m ∣ a` ⇒ `m ∣ a * b`（整數）。 |
| `NumberTheory.eq_zero_of_dvd_small` | 定理 | 小整數被大質數整除 ⇒ 為零。 |
| `NumberTheory.legendre_congr` | 定理 | Euler 判準的同餘形式：`a^{(p−1)/2} ≡ (a/p) (mod p)`。 |
| **`NumberTheory.legendre_mul`** | 定理 | **Legendre 符號的乘法性**：`(ab/p) = (a/p)(b/p)`（奇質數 `p`）。 |
| `NumberTheory.legendre_sq` | 定理 | `p ∤ a ⇒ (a²/p) = 1`。 |

### Gauss 引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.foldRes` | 定義 | 摺疊剩餘：`k·a mod p` 摺到 `[0, (p−1)/2]`（大於一半時取 `p − r`）。 |
| `NumberTheory.signZ` | 定義 | 摺疊的符號：剩餘 ≤ `(p−1)/2` 時 `1`，否則 `−1`。 |
| `NumberTheory.gaussMu` | 定義 | Gauss 引理的 `μ`：`a, 2a, …, ma`（`m = (p−1)/2`）的最小正剩餘中 大於 `m` 的個數。 |
| `NumberTheory.prodToZ_mul` | 定理 |  |
| `NumberTheory.prodToZ_const` | 定理 |  |
| `NumberTheory.prodToZ_natCast` | 定理 |  |
| `NumberTheory.prodToZ_congr_mod` | 定理 | 逐項同餘 ⇒ 乘積同餘（整數）。 |
| `NumberTheory.prodToZ_neg_one_pow` | 定理 | `∏ (−1)^{eₖ} = (−1)^{Σ eₖ}`。 |
| `NumberTheory.neg_one_pow_cases` | 定理 |  |
| `NumberTheory.prodTo_not_dvd` | 定理 | 質數不整除乘積（每因子都不被整除時）。 |
| `NumberTheory.mul_mod_ne_zero` | 定理 | `1 ≤ k ≤ (p−1)/2`、`p ∤ a` ⇒ `(k·a) mod p ≠ 0`。 |
| `NumberTheory.foldRes_bounds` | 定理 | 摺疊剩餘落在 `[1, (p−1)/2]`。 |
| `NumberTheory.foldRes_congr` | 定理 | `k·a ≡ sign · foldRes (mod p)`。 |
| `NumberTheory.foldRes_inj` | 定理 | 摺疊剩餘在 `k = 1, …, m` 上單射。 |
| **`NumberTheory.foldRes_perm`** | 定理 | **摺疊剩餘是 `1, …, m` 的排列**。 |
| `NumberTheory.foldRes_prod` | 定理 | 摺疊剩餘的乘積 = `1 · 2 · ⋯ · m`。 |
| `NumberTheory.foldRes_sum` | 定理 | 摺疊剩餘的和 = `1 + 2 + ⋯ + m`。 |
| **`NumberTheory.gauss_lemma`** | 定理 | **Gauss 引理**：奇質數 `p`、`p ∤ a` ⇒ `(a/p) = (−1)^μ`， `μ = gaussMu p a` 為 `a, 2a, …, ma` 剩餘大於 `m = (p−1)/2` 的個數。 |

---

## 27. Minilib.QuadReciprocity

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.neg_one_pow_eq_of_mod` | 定理 | `(−1)^a = (−1)^b` 若 `a ≡ b (mod 2)`。 |
| `NumberTheory.neg_one_pow_of_even` | 定理 |  |
| `NumberTheory.neg_one_pow_of_odd` | 定理 |  |

### Eisenstein 引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.gaussMu_parity`** | 定理 | **Eisenstein 引理**：奇質數 `p`、`a` 奇數、`p ∤ a` 時 `μ ≡ Σ_{k=1}^{m} ⌊ka/p⌋ (mod 2)`，`m = (p−1)/2`，`μ = gaussMu p a`。 |

### 格點計數與二次互反律

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.eisensteinSum` | 定義 | Eisenstein 和 `Σ_{k=1}^{m} ⌊kq/p⌋`，`m = (p−1)/2`。 |
| `NumberTheory.not_dvd_of_prime_ne` | 定理 | 相異質數互不整除。 |
| `NumberTheory.div_eq_count` | 定理 | `⌊kq/p⌋` 是矩形中滿足 `pj < kq` 的 `j` 的個數（`1 ≤ k ≤ m`）。 |
| **`NumberTheory.lattice_count`** | 定理 | **格點計數**：`Σ_{k=1}^{m} ⌊kq/p⌋ + Σ_{j=1}^{n} ⌊jp/q⌋ = m·n`。 |
| **`NumberTheory.quadratic_reciprocity`** | 定理 | **二次互反律**：相異奇質數 `p, q`， `(p/q)·(q/p) = (−1)^{((p−1)/2)·((q−1)/2)}`。 |

### 補充定律

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.legendre_neg_one`** | 定理 | **第一補充定律**：`(−1/p) = (−1)^{(p−1)/2}`（以 `legendre p (p−1)` 表述）。 |
| `NumberTheory.legendre_neg_one_eq_one_iff` | 定理 | `(−1/p) = 1 ⇔ p ≡ 1 (mod 4)`。 |
| `NumberTheory.gaussMu_two` | 定理 | Gauss 引理中 `a = 2` 的 `μ = m − ⌊m/2⌋`，`m = (p−1)/2`。 |
| `NumberTheory.parity_mu_two` | 定理 | 奇偶性：`(m − ⌊m/2⌋) ≡ m(m+1)/2 (mod 2)`（依 `m mod 4` 分案）。 |
| **`NumberTheory.legendre_two`** | 定理 | **第二補充定律**：`(2/p) = (−1)^{(p²−1)/8}`（奇質數 `p`）。 |
| `NumberTheory.legendre_two_eq_one_iff` | 定理 | `(2/p) = 1 ⇔ p ≡ ±1 (mod 8)`。 |

---

## 28. Minilib.FourSquares

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.IsSumFourSquares` | 定義 | `n` 是四個自然數平方的和。 |
| `NumberTheory.IsSumFourSquaresInt` | 定義 | `n` 是四個整數平方的和（下降法的內部形式）。 |
| `NumberTheory.sq_nonneg_int` | 定理 | 整數平方非負。 |
| `NumberTheory.dvd_add_int` | 定理 | 整除對加法封閉（整數）。 |
| `NumberTheory.dvd_sub_int` | 定理 | 整除對減法封閉（整數）。 |
| `NumberTheory.dvd_mul_left_int` | 定理 | `m ∣ a` ⇒ `m ∣ b * a`（整數）。 |
| **`NumberTheory.euler_four_sq`** | 定理 | **Euler 四平方恆等式**：兩個四平方和的乘積是四平方和。 |
| `NumberTheory.IsSumFourSquaresInt.mul` | 定理 | 四平方和對乘法封閉（整數版）。 |
| `NumberTheory.IsSumFourSquaresInt.toNat` | 定理 | 整數版轉自然數版（取絕對值）。 |
| `NumberTheory.exists_residue` | 定理 | 最小殘差：模 `m` 的每個整數都有代表元 `y` 使 `\|2y\| ≤ m`。 |
| `NumberTheory.four_mul_sq_le` | 定理 | `\|2y\| ≤ m` ⇒ `4y² ≤ m²`。 |

### 質數的倍數：鴿籠原理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.eq_of_sq_mod_eq` | 定理 | `0 ≤ x, y`、`x + y < p`、`x² ≡ y² (mod p)`（`p` 質數）⇒ `x = y`： `p ∣ (y − x)(y + x)`，兩個因數都小於 `p`。 |
| `NumberTheory.multiple_of_cross` | 定理 | 碰撞的交叉情形：`x² ≡ −1 − y² (mod p)`、`x, y ≤ (p−1)/2` ⇒ 某個 `0 < m < p` 使 `m·p` 是四平方和。 |
| **`NumberTheory.exists_multiple_prime`** | 定理 | **質數有小倍數是四平方和**：`p` 質數 ⇒ 存在 `0 < m < p` 使 `m·p` 是四平方和。奇質數用鴿籠原理：`x²` 與 `−1 − y²`（`x, y ≤ (p−1)/2`） 共 `p + 1` 個值放進 `p` 個餘數必碰撞，同側碰撞被平方餘數相異排除。 |

### 下降法

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.exists_odd_mul` | 定理 | `2y = ±m` 且 `x ≡ y (mod m)` ⇒ `2x = m·(奇數)`。 |
| `NumberTheory.four_sq_of_r_eq_m` | 定理 | 下降的 `r = m` 情形：殘差平方和恰為 `m²` 時每個 `\|2yᵢ\| = m`， 於是 `2xᵢ = m·uᵢ`（`uᵢ` 奇數）、`m·Σuᵢ² = 4p`，故 `m ∣ 4`； `m = 4` 時 `Σuᵢ² = p`，`m = 2` 時把奇數兩兩配對取半和與半差。 |
| `NumberTheory.dvd_neg_int` | 定理 | `m ∣ a` ⇒ `m ∣ −a`（整數）。 |
| `NumberTheory.dvd_euler_components` | 定理 | Euler 恆等式的四個分量都被 `m` 整除：`yᵢ ≡ xᵢ (mod m)` 且 `m ∣ Σxᵢ²` 時，每個分量模 `m` 都化成 0。 |
| `NumberTheory.dvd_prime_of_residues_zero` | 定理 | 下降的 `r = 0` 情形不可能（除非 `m ∣ p`）：殘差全為 0 時每個 `m ∣ xᵢ`， 於是 `p = m·Σkᵢ²`。 |
| **`NumberTheory.descent_step`** | 定理 | **下降一步**：`1 < m < p`、`m·p` 是四平方和 ⇒ `p` 是四平方和， 或某個更小的 `0 < r < m` 使 `r·p` 是四平方和。 |
| **`NumberTheory.prime_of_multiple`** | 定理 | **下降法**：`0 < m < p`、`m·p` 是四平方和 ⇒ `p` 是四平方和 （對 `m` 強歸納，每步用 `descent_step` 把倍數變小）。 |
| **`NumberTheory.prime_four_squares_int`** | 定理 | **質數是四平方和**（整數版）。 |
| **`NumberTheory.prime_four_squares`** | 定理 | **質數是四平方和**：質數 `p` 可寫成四個自然數平方的和。 |
| **`NumberTheory.four_squares`** | 定理 | **Lagrange 四平方和定理**：每個自然數都是四個平方數的和。 |

---

## 29. Minilib.BertrandPrep

### 質數的可計算判定

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.primeB` | 定義 | 質數的可計算判定：檢查 `[0, p)` 中每個因數只能是 `1` 或 `p`。 |
| **`NumberTheory.primeB_iff`** | 定理 | **`primeB` 與 `Prime` 等價**。 |
| `NumberTheory.prime_of_primeB` | 定理 | 質數判定為真 ⇒ 質數。 |
| `NumberTheory.primeB_of_prime` | 定理 | 質數 ⇒ 質數判定為真。 |
| `NumberTheory.primeB_even_ge_four` | 定理 | 偶數 `≥ 4` 不是質數。 |

### 有限乘積 `genProd`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.genProd` | 定義 | 有限乘積 `f 0 · f 1 · ⋯ · f (n-1)`。 |
| `NumberTheory.genProd_congr` | 定理 |  |
| `NumberTheory.genProd_pos` | 定理 |  |
| `NumberTheory.genProd_le` | 定理 |  |
| `NumberTheory.genProd_split` | 定理 | 乘積在 `a` 處拆開：`∏_{k<a+b} = ∏_{k<a} · ∏_{k<b} f (a+k)`。 |
| `NumberTheory.genProd_le_of_le` | 定理 | 因子皆 `≥ 1` 時，乘積隨範圍擴大而單調。 |
| `NumberTheory.genProd_eq_one` | 定理 |  |

### 質數乘積 `primorial`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.primeFactor` | 定義 | 質數因子：`k` 是質數時取 `k`，否則取 `1`。 |
| `NumberTheory.primeFactor_pos` | 定理 |  |
| `NumberTheory.primeFactor_of_prime` | 定理 |  |
| **`NumberTheory.primorial`** | 定義 | **`primorial n = ∏_{p ≤ n} p`**。 |
| `NumberTheory.primorial_pos` | 定理 |  |
| `NumberTheory.fact_succ` | 定理 |  |
| `NumberTheory.prime_le_of_dvd_fact` | 定理 | 質數整除階乘 ⇒ 質數不超過階乘的參數。 |
| `NumberTheory.choose_mul_fact` | 定理 | 階乘與二項式係數：`C(m,k) · k! · (m-k)! = m!`。 |
| `NumberTheory.choose_pos` | 定理 | `k ≤ m` 時 `C(m,k) > 0`。 |

### `primorial n < 4ⁿ`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prime_dvd_choose_odd` | 定理 | 區間 `(t+1, 2t+1]` 的質數整除 `C(2t+1, t)`。 |
| `NumberTheory.prime_dvd_genProd` | 定理 | 質數整除有限乘積 ⇒ 整除某個因子。 |
| `NumberTheory.genProd_interval_prime_dvd` | 定理 | 區間 `(a, N)` 內相異質數的乘積整除 `M`（若每個這種質數都整除 `M`）。 |
| `NumberTheory.sumN_pair_le` | 定理 | 兩個相異項之和不超過總和。 |
| **`NumberTheory.choose_odd_le`** | 定理 | **`C(2t+1, t) ≤ 4ᵗ`**（與對稱項一起不超過 `2²ᵗ⁺¹`）。 |
| **`NumberTheory.primorial_lt_four_pow`** | 定理 | **`∏_{p ≤ n} p < 4ⁿ`**（`n ≥ 1`，Erdős）。 |

### `p` 進賦值 `vp`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.exists_vp_spec` | 定理 | 最大指數存在：`pᵃ ∣ k` 且 `pᵃ⁺¹ ∤ k`。 |
| **`NumberTheory.vp`** | 定義 | **`vp p k`**：`p` 在 `k` 中的指數（`k = 0` 或 `p < 2` 時為 `0`）。 |
| `NumberTheory.vp_spec` | 定理 | `vp` 的規格：`p ^ vp p k ∣ k` 且 `p ^ (vp p k + 1) ∤ k`。 |
| `NumberTheory.le_vp_of_pow_dvd` | 定理 | `pᵃ ∣ k` ⇒ `a ≤ vp p k`。 |
| `NumberTheory.vp_one` | 定理 | `vp p 1 = 0`。 |
| **`NumberTheory.vp_mul`** | 定理 | **`vp` 對乘法可加**（`p` 質數）。 |

### Legendre 公式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.sumN_mono` | 定理 |  |
| `NumberTheory.sumN_comm` | 定理 |  |
| `NumberTheory.sumN_indicator_lt` | 定理 |  |
| `NumberTheory.vp_eq_sum_indicator` | 定理 | `vp p k` 是滿足 `pⁱ⁺¹ ∣ k` 的 `i` 的個數（範圍夠大時）。 |
| `NumberTheory.div_succ_indicator` | 定理 | 除法遞增：`(m+1)/q = m/q + [q ∣ m+1]`。 |
| `NumberTheory.sumN_dvd_indicator` | 定理 | 倍數計數：`#{k < m : q ∣ k+1} = m / q`。 |
| **`NumberTheory.vp_fact_sum`** | 定理 | **Legendre 公式**：`vp p (m!) = Σ_{i<M} ⌊m / pⁱ⁺¹⌋`（`m ≤ M`）。 |

### 中央二項式係數的賦值界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.vp_choose_eq` | 定理 | `vp p C(2n,n) + 2·Σ⌊n/pⁱ⁺¹⌋ = Σ⌊2n/pⁱ⁺¹⌋`。 |
| `NumberTheory.div_two_mul_le` | 定理 | `⌊2n/q⌋ ≤ 2⌊n/q⌋ + 1`。 |
| **`NumberTheory.vp_choose_pow_le`** | 定理 | **`p ^ vp p C(2n,n) ≤ 2n`**。 |
| `NumberTheory.sumN_split_first` | 定理 |  |
| `NumberTheory.vp_choose_le_one` | 定理 | `p² > 2n` ⇒ `vp p C(2n,n) ≤ 1`。 |
| `NumberTheory.vp_choose_eq_zero` | 定理 | `2n/3 < p ≤ n`（`n ≥ 5`）⇒ `vp p C(2n,n) = 0`。 |

---

## 30. Minilib.Bertrand

### 質因數分解依質數分組

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.prodL_eq_pow_count_mul_filter` | 定理 | 把串列中所有 `p` 提出：`prodL L = p^{count} · prodL (L \ {p})`。 |
| `NumberTheory.count_filter_of_ne` | 定理 |  |
| **`NumberTheory.prodL_count_genProd`** | 定理 | **分組**：元素皆 `< N` 的串列乘積 `= ∏_{p<N} p^{count p L}`。 |
| `NumberTheory.prodL_dvd_of_mem` | 定理 | 串列元素整除串列乘積。 |

### 小質數個數的配對界

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.genProd_primeB_le_pow`** | 定理 | **`∏_{k≤s} [k 質數 ? c : 1] ≤ c^{s/2+1}`**（`c ≥ 1`）： 相鄰兩數中至少一個是偶數 `≥ 4`（`s ≥ 4` 時），故不是質數。 |

### 解析界（`n ≥ 200`）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.succ_le_two_pow_div_four` | 定理 | `s ≥ 20` ⇒ `s + 1 ≤ 2^{s/4}`（四步歸納）。 |
| **`NumberTheory.analytic_bound`** | 定理 | **解析界**：`n ≥ 200` ⇒ `(2n+1)(2n)^{√(2n)/2+1} < 4^{n-2n/3}`。 |

### 組裝：無質數假設下的中央係數上界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.shifted_interval_le_primorial` | 定理 | 平移後的區間質數乘積不超過 `primorial m`（`s ≤ m`）。 |
| `NumberTheory.factor_le` | 定理 | 逐質因數界：`C(2n,n)` 的質因數分解中，小質數（`≤ √(2n)`）的冪 `≤ 2n`、中質數（`≤ 2n/3`）至多一次方、大質數不出現。 |
| **`NumberTheory.choose_le_of_no_prime`** | 定理 | **上界**：`n ≥ 200` 且 `(n, 2n]` 無質數 ⇒ `C(2n,n) ≤ (2n)^{√(2n)/2+1} · primorial (2n/3)`。 |

### Bertrand 假設

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.bertrand`** | 定理 | **`n ≥ 1` ⇒ 存在質數 `n < p ≤ 2n`**（Bertrand 假設，Erdős 證明）。 |

---

## 31. Minilib.PiIrrational

### 整數值

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.IsInt` | 定義 | 實數是整數值：等於某個自然數或其負數。 |
| `PiIrrational.isInt_natCast` | 定理 |  |
| `PiIrrational.isInt_zero` | 定理 |  |
| `PiIrrational.isInt_neg` | 定理 |  |
| `PiIrrational.natCast_sub` | 定理 | `natCast (m − n) = natCast m − natCast n`（`n ≤ m`）。 |
| `PiIrrational.isInt_add` | 定理 |  |
| `PiIrrational.isInt_mul` | 定理 |  |
| `PiIrrational.isInt_not_mem` | 定理 | 整數值落在 `(0, 1)` 之外：`0 < x < 1` 且整數值 ⇒ 矛盾。 |

### 多項式係數與形式導數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.coeff` | 定義 | 第 `k` 個係數（超出長度為 `0`）。 |
| `PiIrrational.coeff_nil` | 定理 |  |
| `PiIrrational.coeff_cons_zero` | 定理 |  |
| `PiIrrational.coeff_cons_succ` | 定理 |  |
| `PiIrrational.coeff_add` | 定理 |  |
| `PiIrrational.coeff_smul` | 定理 |  |
| `PiIrrational.coeff_derivPoly` | 定理 | 形式導數的係數：`[xʲ]p′ = (j+1)·[xʲ⁺¹]p`。 |
| `PiIrrational.dpow` | 定義 | 迭代形式導數 `p⁽ᵏ⁾`。 |
| `PiIrrational.eval_zero_eq_coeff_zero` | 定理 |  |
| **`PiIrrational.eval_dpow_zero`** | 定理 | **`p⁽ᵏ⁾(0) = k!·[xᵏ]p`**。 |
| `PiIrrational.ppow` | 定義 | 多項式的冪（`ppow p n = pⁿ`）。 |
| `PiIrrational.eval_ppow` | 定理 |  |
| `PiIrrational.IntCoeff` | 定義 | 係數皆為整數值的多項式。 |
| `PiIrrational.intCoeff_add` | 定理 |  |
| `PiIrrational.intCoeff_smul_int` | 定理 |  |
| `PiIrrational.intCoeff_cons` | 定理 |  |
| `PiIrrational.intCoeff_mul` | 定理 |  |
| `PiIrrational.intCoeff_ppow` | 定理 |  |

### 迭代導數的線性與交錯和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.deriv_unique'` | 定理 |  |
| `PiIrrational.eval_derivPoly_eq_of_eval_eq` | 定理 | 函數相等的多項式，形式導數的函數也相等。 |
| `PiIrrational.eval_dpow_eq_of_eval_eq` | 定理 |  |
| `PiIrrational.eval_derivPoly_add` | 定理 |  |
| **`PiIrrational.eval_dpow_add`** | 定理 | **`dpow` 對多項式加法線性**（函數意義）。 |
| `PiIrrational.eval_derivPoly_smul` | 定理 |  |
| **`PiIrrational.eval_dpow_smul`** | 定理 | **`dpow` 對純量乘線性**（函數意義）。 |
| `PiIrrational.dpow_succ_derivPoly` | 定理 |  |
| `PiIrrational.dpow_add` | 定理 | `dpow (a + b) = dpow a ∘ dpow b`。 |
| `PiIrrational.altDeriv` | 定義 | 交錯和 `F = f − f″ + f⁽⁴⁾ − … + (−1)ᵐf⁽²ᵐ⁾`（遞迴：`Fₘ₊₁ = f − Fₘ″`）。 |
| **`PiIrrational.eval_altDeriv_add`** | 定理 | **`F + F″ = f + (−1)ᵐf⁽²ᵐ⁺²⁾`**；`f` 次數 `≤ 2m` 時右端第二項為零。 |
| `PiIrrational.isInt_eval_dpow_altDeriv` | 定理 | `f` 的各階導數在 `t` 整數值 ⇒ `F` 的各階導數在 `t` 整數值。 |

### 高階導數消失

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.coeff_eq_zero_of_length_le` | 定理 |  |
| `PiIrrational.eval_eq_zero_of_coeff` | 定理 |  |
| `PiIrrational.coeff_dpow_eq_zero` | 定理 |  |
| `PiIrrational.eval_dpow_eq_zero_of_coeff` | 定理 | 係數在 `N` 之後全為零 ⇒ `N` 階以上導數恆為零。 |
| `PiIrrational.length_add_le` | 定理 |  |
| `PiIrrational.length_smul` | 定理 |  |
| `PiIrrational.length_mul_le` | 定理 | `length (p·q) ≤ length p + length q − 1`（`q` 非空）。 |
| `PiIrrational.length_ppow_linear` | 定理 |  |

### Niven 多項式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.nivenPoly` | 定義 | `f(x) = xⁿ(a − bx)ⁿ / n!`（係數串列形式：前 `n` 個係數為 `0`）。 |
| `PiIrrational.eval_replicate_append` | 定理 |  |
| **`PiIrrational.eval_nivenPoly`** | 定理 | **`f(x) = (1/n!)·xⁿ(a − bx)ⁿ`**。 |
| `PiIrrational.coeff_replicate_append_lt` | 定理 |  |
| `PiIrrational.coeff_replicate_append_add` | 定理 |  |
| `PiIrrational.intCoeff_linear` | 定理 |  |
| `PiIrrational.intCoeff_nivenBase` | 定理 |  |
| `PiIrrational.fact_dvd_fact_of_le` | 定理 |  |
| **`PiIrrational.isInt_eval_dpow_niven_zero`** | 定理 | **`f` 的各階導數在 `0` 是整數值**。 |
| `PiIrrational.length_nivenPoly` | 定理 |  |
| `PiIrrational.npow_mul` | 定理 |  |
| `PiIrrational.eval_nivenPoly_symm` | 定理 | 對稱性：`bπ = a` 時 `f(π − x) = f(x)`。 |
| `PiIrrational.eval_dpow_niven_reflect` | 定理 | 反射公式：`f⁽ᵏ⁾(π − x) = (−1)ᵏf⁽ᵏ⁾(x)`。 |
| `PiIrrational.isInt_npow_neg_one` | 定理 |  |
| **`PiIrrational.isInt_eval_dpow_niven_pi`** | 定理 | **`f` 的各階導數在 `π` 是整數值**（由反射公式與 `0` 處的整數值）。 |

### 積分是整數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`PiIrrational.integral_niven_isInt`** | 定理 | **Niven 積分是整數值**：`∫₀^π f·sin = F(π) + F(0)`。 |

### 積分的上下界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PiIrrational.npow_le_npow'` | 定理 |  |
| `PiIrrational.npow_pos'` | 定理 |  |
| `PiIrrational.niven_integrand_nonneg` | 定理 | 被積函數在 `[0, π]` 非負。 |
| `PiIrrational.continuousOn_niven_integrand` | 定理 |  |
| **`PiIrrational.integral_niven_pos`** | 定理 | **積分為正**：被積函數非負且在 `π/2` 為正。 |
| `PiIrrational.inv_mul'` | 定理 |  |
| `PiIrrational.expTerm_eq` | 定理 |  |
| **`PiIrrational.integral_niven_le`** | 定理 | **積分上界**：`∫₀^π f·sin ≤ π·(πa)ⁿ/n!`。 |
| `PiIrrational.one_le_npow_two` | 定理 |  |
| `PiIrrational.natCast_le_npow_two` | 定理 |  |
| `PiIrrational.exists_pi_mul_expTerm_lt_one` | 定理 | `n` 夠大時 `π·(πa)ⁿ/n! < 1`（且 `n ≥ 1`）。 |

### 主定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`PiIrrational.pi_irrational`** | 定理 | **`π` 是無理數**：對任何自然數 `p` 與 `q ≥ 1`，`q·π ≠ p`。 |

---

## 32. Minilib.HarmonicPythag

### 調和數不是整數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.harmonic`** | 定義 | **調和數** `Hₙ = 1 + 1/2 + ⋯ + 1/n`（有理數）。 |
| `NumberTheory.sumToN` | 定義 | 有限和 `Σ_{k < n} f k`。 |
| `NumberTheory.sumTo_mod_two` | 定理 |  |
| `NumberTheory.sumTo_eq_zero` | 定理 |  |
| `NumberTheory.sumTo_indicator` | 定理 | 指標函數的和：`a < n` 時 `Σ_{k < n} [k = a] = 1`。 |
| `NumberTheory.oddProd` | 定義 | `≤ n` 的奇數之積。 |
| `NumberTheory.oddProd_odd` | 定理 | 奇數之積是奇數。 |
| `NumberTheory.dvd_oddProd` | 定理 | 奇數 `u ≤ n` 整除 `oddProd n`。 |
| `NumberTheory.exists_odd_factor` | 定理 | 每個正整數都是 2 的冪乘上一個奇數。 |
| `NumberTheory.harmDenom` | 定義 | 調和數的公分母 `Dₙ = 2^(log₂ n) · oddProd n`。 |
| `NumberTheory.pow_log2_le` | 定理 |  |
| `NumberTheory.lt_pow_succ_log2` | 定理 |  |
| `NumberTheory.dvd_harmDenom` | 定理 | `1 ≤ k ≤ n` ⇒ `k ∣ Dₙ`（`Dₙ` 是 `1, …, n` 的公倍數）。 |
| `NumberTheory.harmDenom_div_mod_two` | 定理 | `Dₙ / k` 的奇偶性：只有 `k = 2^(log₂ n)` 那一項是奇數。 |
| `NumberTheory.harmDenom_mul_harmonic` | 定理 | `Dₙ · Hₙ = Σ_{k=1}^n Dₙ/k`（整數和）。 |
| **`NumberTheory.harmonic_not_integer`** | 定理 | **`Hₙ`（`n ≥ 2`）不是整數**。 |

### 畢氏三元數分類

| 名稱 | 種類 | 說明 |
|---|---|---|
| `NumberTheory.sq_mod_two` | 定理 | 平方模 2 等於自身模 2。 |
| `NumberTheory.sq_mod_four` | 定理 | 平方模 4 只能是 0 或 1（寫成存在形式）。 |
| `NumberTheory.gcd_eq_one_of_prime_not_dvd` | 定理 | 若沒有質數同時整除 `x` 與 `y`，則 `gcd(x, y) = 1`。 |
| `NumberTheory.dvd_mul_of_dvd_left'` | 定理 |  |
| `NumberTheory.prime_dvd_of_dvd_sq` | 定理 | 質數整除平方 ⇒ 整除底數。 |
| **`NumberTheory.isSquare_of_coprime_mul`** | 定理 | **互質兩數之積為平方 ⇒ 第一個是平方**（對 `u` 強歸納： 質因數 `p ∣ u` 必出現偶數次）。 |
| **`NumberTheory.IsPrimitivePythag`** | 定義 | **本原畢氏三元數**（`a` 奇股、`b` 偶股、`gcd(a, b) = 1`）。 |
| **`NumberTheory.exists_params_of_primitive`** | 定理 | **本原畢氏三元數必有參數表示**：`a = m² − n²`、`b = 2mn`、 `c = m² + n²`，其中 `m > n ≥ 1`、`gcd(m, n) = 1`、`m` 與 `n` 奇偶相異。 證明：`((c+a)/2)·((c−a)/2) = (b/2)²`，兩因子互質故皆為平方。 |
| **`NumberTheory.primitive_of_params`** | 定理 | **參數表示給出本原畢氏三元數**（直接驗證）。 |
| **`NumberTheory.primitive_pythag_iff`** | 定理 | **本原畢氏三元數分類**（兩方向合併）。 |
| `NumberTheory.dvd_of_sq_dvd_sq` | 定理 | `d² ∣ c²` ⇒ `d ∣ c`（對 `d` 強歸納，質因數下降）。 |
| **`NumberTheory.pythag_classification`** | 定理 | **一般畢氏三元數分類**：每個正整數解 `a² + b² = c²` 都是本原解的 `d` 倍（兩股至多交換），即 `{a, b} = {d(m² − n²), d(2mn)}`、`c = d(m² + n²)`， 其中 `m > n ≥ 1`、`gcd(m, n) = 1`、`m` 與 `n` 奇偶相異。 |

---

## 33. Minilib.Algebra

### 自然數冪

| 名稱 | 種類 | 說明 |
|---|---|---|
| `npow` | 定義 | 自然數冪：給定乘法與單位元即可定義（適用所有乘法結構）。 |
| `npow_zero` | 定理 |  |
| `npow_succ` | 定理 |  |

### 么半群

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Monoid` | 類別 |  |
| `—` | 實例 | 么半群給出 `One` 實例（供 `npow` 使用）。 |
| `Monoid.pow_add` | 定理 | 冪與加法相容：`a^(m+n) = a^m · a^n`。 |
| `Monoid.npow_one` | 定理 | `a^1 = a`。 |
| `Monoid.one_unique` | 定理 |  |

### 群

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Group` | 類別 |  |
| `Group.mul_left_cancel` | 定理 | 左消去律。 |
| `Group.mul_right_inv` | 定理 | 右反元素存在（由左反元素導出）。 |
| `Group.mul_right_cancel` | 定理 | 右消去律。 |
| `Group.inv_unique` | 定理 | 反元素唯一性：`b * a = 1` 且 `a * c = 1` 則 `b = c`。 |
| `Group.inv_inv` | 定理 | 反元素的反元素。 |
| `Group.one_inv` | 定理 | 單位元的反元素。 |

### 環

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Ring` | 類別 |  |
| `—` | 實例 | 減法。 |
| `Ring.sub_eq_add_neg` | 定理 |  |
| `Ring.zero_add` | 定理 |  |
| `Ring.add_right_neg` | 定理 |  |
| `Ring.add_left_cancel` | 定理 |  |
| `Ring.add_right_cancel` | 定理 |  |
| `Ring.neg_unique` | 定理 |  |
| `Ring.neg_neg` | 定理 |  |
| `Ring.neg_zero` | 定理 |  |
| `Ring.mul_zero` | 定理 |  |
| `Ring.zero_mul` | 定理 |  |
| `Ring.neg_mul` | 定理 |  |
| `Ring.mul_neg` | 定理 |  |
| `Ring.neg_add` | 定理 |  |
| `Ring.sub_zero` | 定理 |  |
| `Ring.add_sub_cancel` | 定理 | `(a + b) - b = a`。 |
| `Ring.sub_add_cancel` | 定理 |  |
| `Ring.neg_sub` | 定理 |  |
| `Ring.sub_add_sub_cancel` | 定理 |  |
| `Ring.sub_sub_sub_cancel_right` | 定理 |  |
| `Ring.sub_swap` | 定理 |  |
| `Ring.sub_eq_zero` | 定理 |  |
| `Ring.eq_sub_of_add_eq` | 定理 |  |
| `Ring.sq` | 定義 | 平方。 |
| `Ring.sq_neg` | 定理 |  |
| `Ring.sq_add` | 定理 | 平方展開（一般環形式，不使用字面值 2）。 |
| `Ring.sq_sub` | 定理 | 平方差展開。 |
| `Ring.mul_sub` | 定理 |  |
| `Ring.sub_mul` | 定理 | `(a - b) * c = a * c - b * c`。 |
| `Ring.sub_self` | 定理 |  |

### 交換環

| 名稱 | 種類 | 說明 |
|---|---|---|
| `CommRing` | 類別 |  |
| `CommRing.mul_left_comm` | 定理 | 乘法左交換（由交換律與結合律導出）。 |
| `CommRing.sub_add_distrib` | 定理 | 減去和的分配：`a - (b + c) = (a - b) - c`。 |
| `CommRing.sub_self_add` | 定理 | 減去自身加上某數的差。 |
| `CommRing.sub_add_right` | 定理 | 和減去某數。 |
| `CommRing.sub_mul_self` | 定理 | 「兩半合一」時，減去一半等於另一半。 |
| `CommRing.sq_mul` | 定理 |  |
| `CommRing.add_add_neg_add` | 定理 | `(a + b) + (a + -b) = a + a`（配對消去）。 |
| `CommRing.add_add_right` | 定理 | `(p + d) + (q + d) = (p + q) + (d + d)`。 |
| `CommRing.add_add_left` | 定理 | `(a + x) + (a + y) = (a + a) + (x + y)`。 |
| `CommRing.pair_neg_pair` | 定理 | `(x + x) + ((-x) + (-x)) = 0`。 |
| `CommRing.add_add_swap` | 定理 | 四項交換：`(a + b) + (c + d) = (a + c) + (b + d)`。 |
| `CommRing.add_sub_add` | 定理 | `(a + b) - (c + d) = (a - c) + (b - d)`。 |
| `CommRing.npow_two` | 定理 | `a² = a^2`。 |
| `CommRing.sub_sub_self` | 定理 | 減去自身的差再減去。 |
| `CommRing.mul_sub_mul_add` | 定理 | 平方差：`(a - b) * (a + b) = a² - b²`。 |
| `CommRing.add_left_comm` | 定理 | 加法左交換（`ring_ac` 用）。 |
| `Ring.eq_of_eq_add_cancel` | 定理 | `ring_ac_cancel` 用：右邊補上 `t + -t`。 |
| `Ring.eq_of_add_cancel_eq` | 定理 | `ring_ac_cancel_left` 用：左邊補上 `t + -t`。 |

### 域

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Field` | 類別 |  |
| `Field.inv_mul_cancel` | 定理 |  |
| `Field.inv_ne_zero` | 定理 |  |
| `Field.mul_left_cancel` | 定理 |  |
| `Field.mul_eq_zero` | 定理 |  |
| `Field.sq_eq_zero` | 定理 |  |
| `Field.inv_inv` | 定理 |  |
| `—` | 實例 | 除法。 |
| `Field.div_eq_mul_inv` | 定理 |  |
| `Field.div_self` | 定理 |  |
| `Field.div_add_distrib` | 定理 |  |
| `Field.div_mul_div_cancel` | 定理 | 差商相消：`(a / b) * (b / c) = a / c`（`b ≠ 0`）。 |
| `Field.mul_div_mul` | 定理 | `a * b / c = a / c * b`。 |
| `Field.mul_div_assoc` | 定理 | `a * b / c = a * (b / c)`。 |
| `Field.div_eq_div_of_mul_eq` | 定理 | 交叉相乘：`a·d = c·b`（`b, d ≠ 0`）⇒ `a/b = c/d`。 |
| `Field.inv_eq_of_mul_eq_one` | 定理 | `a·b = 1` ⇒ `a⁻¹ = b`。 |
| `Field.div_eq_inv_div` | 定理 | `x/y = (y/x)⁻¹`（`x, y ≠ 0`）。 |

### 二次方程（任意域）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Field.eq_or_eq_neg_of_mul_self_eq` | 定理 | `y² = s²` ⇒ `y = s ∨ y = −s`（域沒有零因子）。 |
| `Field.complete_square` | 定理 | 配方（`t` 代表 `2`）：`t²a(ax² + bx + c) = (tax + b)² − (b² − t²ac)`。 |
| **`Field.quadratic_eq_zero_iff`** | 定理 | **二次方程求根公式（任意域）**：`t = 1 + 1 ≠ 0`、`a ≠ 0`，且 `s² = b² − t²ac`（判別式）時， `ax² + bx + c = 0 ⇔ x = (−b + s)/(ta) ∨ x = (−b − s)/(ta)`。 `t` 是「2」：實數上取字面值 `2`，其他域取 `1 + 1`。 |
| **`Field.vieta`** | 定理 | **Vieta 公式**（任意域，`t = 1 + 1` 代表 2）：兩根 `r = (−b + d)/(ta)`、`s = (−b − d)/(ta)` （`d² = b² − t²ac`）滿足 `a(r + s) = −b`、`a·rs = c`。 |
| **`Field.quadratic_factor`** | 定理 | **二次式的因式分解**：`ax² + bx + c = a(x − r)(x − s)`（`r, s` 如 `vieta`）。 |

---

## 34. Minilib.Grind

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GrindBridge.natCastR` | 定義 | 自然數嵌入（橋接用）：`0 ↦ 0`、`n + 1 ↦ natCastR n + 1`。 |
| `GrindBridge.intCastR` | 定義 | 整數嵌入（橋接用）。 |
| `GrindBridge.ofNatR` | 定義 | 字面值：`0`、`1` 給本庫既有的 `0`、`1`（定義上一致），其餘給 `natCastR`。 |
| `GrindBridge.ofNatR_eq` | 定理 |  |
| `GrindBridge.natCastR_add` | 定理 |  |
| `GrindBridge.intCastR_neg` | 定理 |  |
| **`—`** | 實例 | **交換環的橋接**。必須是 `@[reducible]`：`grind` 只在 reducible 透明度下比對實例。 |
| **`—`** | 實例 | **線性序的橋接**。 |
| `—` | 實例 | 本庫的 `<` 是 `≤ ∧ ≠`，與 core 的 `a ≤ b ∧ ¬ b ≤ a` 等價。 |
| **`—`** | 實例 | **有序環的橋接**：加法保序、`0 < 1`、乘正數保持嚴格序。 |

### 示範：橋接之後 `grind` 能證的式子

| 名稱 | 種類 | 說明 |
|---|---|---|
| `grind_demo_ring` | 定理 | 交換環：含減法與消去的恆等式（`ring_ac` 不會消去 `c * a` 與 `-(a * c)`）。 |
| `grind_demo_subst` | 定理 | 交換環：由假設代入。 |
| `grind_demo_linear` | 定理 | 有序域：線性不等式（`linarith` 型）。 |

---

## 35. Minilib.GroupHom

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupHom.IsHom` | 定義 | 群同態：`f(ab) = f(a)f(b)`。 |
| **`GroupHom.hom_one`** | 定理 | **同態保單位元**：`f(1) = 1`。 |
| **`GroupHom.hom_inv`** | 定理 | **同態保反元素**：`f(a⁻¹) = f(a)⁻¹`。 |
| `GroupHom.isHom_comp` | 定理 | 同態的合成是同態。 |

### 子群、核與像

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupHom.IsSubgroup` | 定義 | 子群：含單位元、對乘法與反元素封閉。 |
| `GroupHom.ker` | 定義 | 核：被送到單位元的元素。 |
| `GroupHom.range` | 定義 | 像。 |
| **`GroupHom.ker_isSubgroup`** | 定理 | **核是子群**。 |
| **`GroupHom.range_isSubgroup`** | 定理 | **像是子群**。 |
| **`GroupHom.injective_iff_ker`** | 定理 | **同態是單射 ⇔ 核只有單位元**。 |
| **`GroupHom.isSubgroup_inter`** | 定理 | **子群的交集是子群**。 |

---

## 36. Minilib.RingHom

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.IsRingHom` | 定義 | 環同態：保加法、乘法與 `1`。 |
| **`RingHom.hom_zero`** | 定理 | **環同態保 `0`**。 |
| **`RingHom.hom_neg`** | 定理 | **環同態保負元**：`f(−a) = −f(a)`。 |
| `RingHom.hom_sub` | 定理 | 環同態保減法。 |
| `RingHom.isRingHom_comp` | 定理 | 環同態的合成是環同態。 |
| `RingHom.ker` | 定義 | 核：被送到 `0` 的元素。 |
| **`RingHom.injective_iff_ker`** | 定理 | **環同態是單射 ⇔ 核只有 `0`**。 |

### 理想（交換環）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.IsIdeal` | 定義 | 理想：含 `0`、對加法封閉、吸收乘法。 |
| `RingHom.ideal_neg` | 定理 | 理想對負元封閉：`−a = (−1)·a`。 |
| **`RingHom.ker_isIdeal`** | 定理 | **核是理想**。 |
| `RingHom.span` | 定義 | 主理想 `(a) = {r·a}`。 |
| **`RingHom.span_isIdeal`** | 定理 | **主理想是理想**，且含 `a`。 |
| `RingHom.ideal_eq_univ` | 定理 | 含 `1` 的理想是整個環。 |
| **`RingHom.isIdeal_inter`** | 定理 | **理想的交集是理想**。 |

### 域的理想與同態

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RingHom.field_ideal`** | 定理 | **域只有平凡理想**：理想含非零元素 ⇒ 是整個域。 |
| **`RingHom.field_hom_injective`** | 定理 | **從域出發的環同態必是單射**：`f a = 0`、`a ≠ 0` ⇒ `1 = f(a·a⁻¹) = 0`，矛盾。 |

---

## 37. Minilib.QuotRing

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.ideal_sub` | 定理 | 理想對減法封閉。 |
| `RingHom.IsProper` | 類別 | 真理想假設（`1 ∉ I`），做成類別以便商環的 `CommRing` 實例自動找到。 |

### 陪集等價關係與商環

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.cosetRel` | 定義 | 陪集等價關係 `a ~ b ⇔ a − b ∈ I`。 |
| **`RingHom.QR`** | 定義 | **商環** `A/I`：陪集的集合（`Quotient`），環結構見 `qrCommRing`。 |
| `RingHom.add_wd` | 定理 | 加法良定義：`a ~ a'`、`b ~ b'` ⇒ `a + b ~ a' + b'`。 |
| `RingHom.mul_wd` | 定理 | 乘法良定義：`a ~ a'`、`b ~ b'` ⇒ `ab ~ a'b'` （`ab − a'b' = a(b − b') + (a − a')b'`，兩項都被理想吸收）。 |
| `RingHom.neg_wd` | 定理 | 負元良定義：`a ~ a'` ⇒ `−a ~ −a'`。 |
| `RingHom.qrAdd` | 實例 |  |
| `RingHom.qrMul` | 實例 |  |
| `RingHom.qrZero` | 實例 |  |
| `RingHom.qrOne` | 實例 |  |
| `RingHom.qrNeg` | 實例 |  |
| **`RingHom.qrCommRing`** | 實例 | **商環的交換環結構**（需要真理想 `1 ∉ I`，否則 `0 = 1`， 與本庫 `Ring` 的 `zero_ne_one` 衝突）。用法： `haveI : IsProper I := ⟨hproper⟩` 之後實例自動生效。 |

### 投影 `A → A/I`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.proj` | 定義 | 投影 `π : A → A/I`，`π a = [a]`。 |
| `RingHom.proj_add` | 定理 |  |
| `RingHom.proj_mul` | 定理 |  |
| `RingHom.proj_one` | 定理 |  |
| `RingHom.proj_zero` | 定理 |  |
| `RingHom.proj_neg` | 定理 |  |
| **`RingHom.proj_isRingHom`** | 定理 | **投影是環同態**（真理想時商環有 `CommRing` 實例）。 |
| **`RingHom.proj_surjective`** | 定理 | **投影是滿射**：每個陪集都有代表元。 |
| `RingHom.proj_eq_iff` | 定理 | 兩元素投影相同 ⇔ `a − b ∈ I`（陪集等價關係的刻劃）。 |
| **`RingHom.ker_proj`** | 定理 | **`ker π = I`**：`π a = 0 ⇔ a ∈ I`。 |

### 第一同構定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.ker_one_not_mem` | 定理 | 環同態的核是真理想：`f 1 = 1 ≠ 0`，所以 `1 ∉ ker f`。 |
| `RingHom.range` | 定義 | 像：`range f = {f a}`。 |
| `RingHom.induced` | 定義 | 誘導映射 `A/ker f → B`，`[a] ↦ f a`；良定義是因為 `a − b ∈ ker f ⇒ f a = f b`。 |
| `RingHom.induced_proj` | 定理 | 誘導映射與投影的合成是原同態：`induced hf (π a) = f a`。 |
| **`RingHom.first_iso`** | 定理 | **第一同構定理**：誘導映射 `A/ker f → B` 是單射環同態， 其像恰為 `range f`（即 `A/ker f ≅ range f`）。 真理想假設由 `ker_one_not_mem hf` 以 `IsProper` 形式提供。 |

### 中國剩餘定理（環版）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RingHom.prodAdd` | 實例 |  |
| `RingHom.prodMul` | 實例 |  |
| `RingHom.prodZero` | 實例 |  |
| `RingHom.prodOne` | 實例 |  |
| `RingHom.prodNeg` | 實例 |  |
| `RingHom.prod_add_fst` | 定理 |  |
| `RingHom.prod_add_snd` | 定理 |  |
| `RingHom.prod_mul_fst` | 定理 |  |
| `RingHom.prod_mul_snd` | 定理 |  |
| `RingHom.prod_zero_fst` | 定理 |  |
| `RingHom.prod_zero_snd` | 定理 |  |
| `RingHom.prod_one_fst` | 定理 |  |
| `RingHom.prod_one_snd` | 定理 |  |
| `RingHom.prod_neg_fst` | 定理 |  |
| `RingHom.prod_neg_snd` | 定理 |  |
| `RingHom.prodCommRing` | 實例 | 乘積環的交換環結構（逐分量運算）。 |
| **`RingHom.Comaximal`** | 定義 | 兩個理想**互素**（comaximal）：存在 `e ∈ I`、`f ∈ J` 使 `e + f = 1` （即 `1 ∈ I + J`）。 |
| `RingHom.crtMap` | 定義 | 對角映射 `A/(I ∩ J) → A/I × A/J`，`[a] ↦ ([a], [a])`。 |
| `RingHom.crtMap_proj` | 定理 | 對角映射在投影上的值。 |
| **`RingHom.crt_ring`** | 定理 | **中國剩餘定理（環版）**：`I`、`J` 互素 ⇒ 對角映射 `A/(I ∩ J) → A/I × A/J` 是雙射環同態（即 `A/(I ∩ J) ≅ A/I × A/J`）。 滿射的關鍵：`e ∈ I`、`f ∈ J`、`e + f = 1` 時 `x = af + be` 滿足 `x ≡ a (mod I)`、`x ≡ b (mod J)`。 |
| **`RingHom.crt_int`** | 定理 | **中國剩餘定理（整數版）**：`gcd(m, n) = 1` ⇒ `ℤ/((m) ∩ (n)) ≅ ℤ/(m) × ℤ/(n)`，其中 `(m)` 是主理想 `span (m : ℤ)`。 互素性由 Bézout 恆等式 `u·m + v·n = 1` 給出。 |
| **`RingHom.crt_ring_isRingHom`** | 定理 | **中國剩餘定理（環同態版）**：真理想時對角映射是環同態， 且雙射（`crt_ring` 的同態等式包裝成 `IsRingHom`）。 |

---

## 38. Minilib.GaussInt

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GaussInt`** | 結構 | **Gaussian 整數** `re + im·i`。 |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `GaussInt.add_re` | 定理 |  |
| `GaussInt.add_im` | 定理 |  |
| `GaussInt.mul_re` | 定理 |  |
| `GaussInt.mul_im` | 定理 |  |
| `GaussInt.neg_re` | 定理 |  |
| `GaussInt.neg_im` | 定理 |  |
| `GaussInt.zero_re` | 定理 |  |
| `GaussInt.zero_im` | 定理 |  |
| `GaussInt.one_re` | 定理 |  |
| `GaussInt.one_im` | 定理 |  |
| `GaussInt.ext'` | 定理 | 兩 Gaussian 整數相等 ⇔ 實部、虛部分別相等。 |
| `GaussInt.i` | 定義 | 虛數單位 `i`。 |
| `GaussInt.i_re` | 定理 |  |
| `GaussInt.i_im` | 定理 |  |
| `GaussInt.i_mul_i` | 定理 | `i² = −1`。 |
| **`—`** | 實例 | **Gaussian 整數是交換環**。 |
| `GaussInt.sub_re` | 定理 |  |
| `GaussInt.sub_im` | 定理 |  |
| `GaussInt.sq_nonneg_int` | 定理 | 整數平方非負。 |
| `GaussInt.sq_pos_int` | 定理 | 非零整數平方為正。 |
| `GaussInt.conj` | 定義 | 共軛：`conj (a + bi) = a − bi`。 |
| `GaussInt.conj_re` | 定理 |  |
| `GaussInt.conj_im` | 定理 |  |
| `GaussInt.normSq` | 定義 | 範數平方（整數版）：`re² + im²`。 |
| **`GaussInt.norm`** | 定義 | **範數** `N(z) = re² + im²`（自然數）。 |
| `GaussInt.normSq_nonneg` | 定理 |  |
| `GaussInt.normSq_eq_zero` | 定理 | `normSq z = 0 ⇔ z = 0`。 |
| `GaussInt.norm_eq_zero` | 定理 | `norm z = 0 ⇔ z = 0`。 |
| `GaussInt.norm_pos` | 定理 | 非零元範數為正。 |
| `GaussInt.mul_conj` | 定理 | `z · conj z = N(z)`（看成 Gaussian 整數 `⟨normSq z, 0⟩`）。 |
| **`GaussInt.norm_mul`** | 定理 | **範數乘法性**：`N(z·w) = N(z)·N(w)`。 |
| `GaussInt.norm_conj` | 定理 |  |
| `GaussInt.norm_one` | 定理 |  |
| `GaussInt.norm_i` | 定理 |  |

### 歐幾里得除法

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussInt.exists_min_norm` | 定理 | 非空集合有範數最小的元素（對範數強歸納，即自然數良序）。 |
| `GaussInt.normSq_le_of_norm_le` | 定理 | 範數比較的整數版：`norm a ≤ norm b ⇒ normSq a ≤ normSq b`。 |
| **`GaussInt.euclidean_div`** | 定理 | **歐幾里得除法**：`w ≠ 0` ⇒ 存在 `q, r` 使 `z = q·w + r` 且 `r = 0` 或 `norm r < norm w`。 |

### 每個理想都是主理想、最大公因數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GaussInt.ideal_principal`** | 定理 | **每個理想都是主理想**（`ℤ[i]` 是 PID）： 取理想中範數最小的非零元 `d`，歐幾里得除法顯示每個元素都是 `d` 的倍數。 |
| `—` | 實例 |  |
| **`GaussInt.exists_gcd`** | 定理 | **最大公因數存在**：存在 `d` 整除 `a`、`b`， 且任何公因數都整除 `d`（`a, b` 生成的理想的主生成元）。 |

---

## 39. Minilib.FieldExt

### 子域

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FieldExt.Subfield`** | 結構 | **子域**：域 `L` 的子集，含 `0`、`1`，對加、負、乘與非零元取逆封閉。 |
| `—` | 實例 |  |
| `FieldExt.Subfield.sub_mem` | 定理 | 子域對減法封閉。 |
| **`FieldExt.Subfield.top`** | 定義 | **全體 `L` 是自己的子域**（塔的頂端）。 |
| `FieldExt.Subfield.Elem` | 定義 | 子域的元素型別 `{x // x ∈ F}`。 |
| **`—`** | 實例 | **子域的元素型別是域**（運算逐點繼承自 `L`）。 這讓 `GaussElim` 的方程組理論可以直接用在子域係數上。 |

### 線性組合、獨立、張成、基底

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FieldExt.combo` | 定義 | 線性組合 `Σᵢ cᵢeᵢ`。 |
| **`FieldExt.LinIndep`** | 定義 | **線性獨立**：子域係數的組合為零 ⇒ 係數全為零。 |
| **`FieldExt.Spans`** | 定義 | **張成**：`S` 中每個元素都是子域係數的組合。 |
| **`FieldExt.Basis`** | 結構 | **`S` 在 `F` 上的基底**：`n` 個元素、獨立、張成 `S`。 |
| **`FieldExt.HasDegree`** | 定義 | **`[S : F] = n`**：存在 `n` 元基底（有限擴張的次數敘述）。 |
| `FieldExt.spans_univ_pos` | 定理 | 張成全集的族非空（`1 ≠ 0` 必須被張成）。 |
| `FieldExt.combo_one` | 定理 | 單元族的組合就是那一項。 |
| **`FieldExt.basis_one`** | 定義 | **子域在自己之上的基底是 `{1}`**，次數為 1 （取 `F = Subfield.top` 即 `[L : L] = 1`）。 |

### 維度不變性（計數論證）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FieldExt.sumFin_val` | 定理 | 子域元素型別上的有限和，取 `val` 後是 `L` 上的有限和。 |
| `FieldExt.echelon_le_length` | 定理 | 階梯形的主元數不超過列數。 |
| `FieldExt.rowOp_length` | 定理 | 列運算保持列數。 |
| `FieldExt.rowEquiv_length` | 定理 | 列運算的傳遞閉包保持列數。 |
| **`FieldExt.rank_le_length`** | 定理 | **秩不超過方程個數**（`GaussElim.rank_le` 只給不超過未知數個數）。 |
| **`FieldExt.indep_le_of_spans`** | 定理 | **維度不變性的核心（Steinitz 計數形式）**： 獨立族的元素個數不超過張成族的元素個數。 若獨立族較大，把它逐個用張成族展開，係數矩陣給出方程數少於 未知數的齊次方程組（係數在子域上），由秩–零化度有非零解， 即獨立族的非平凡線性關係，矛盾。 |
| **`FieldExt.basis_card_unique`** | 定理 | **基底元素個數唯一**。 |
| **`FieldExt.degree_unique`** | 定理 | **次數唯一**：`HasDegree F S n` 與 `HasDegree F S m` ⇒ `n = m`。 |
| **`FieldExt.degree`** | 定義 | **次數** `[S : F]`：有有限基底時取其元素個數（由唯一性良定義）， 否則為 0。 |
| `FieldExt.degree_spec` | 定理 | 有 `n` 元基底時 `degree F S = n`。 |

### 塔律：乘積基底

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FieldExt.sumFin_mem` | 定理 | 子域元素之和仍在子域中。 |
| **`FieldExt.spans_product`** | 定理 | **乘積族張成**：`e` 張成 `K`（在 `F` 上）、`f` 張成 `L`（在 `K` 上） ⇒ `{eᵢfⱼ}` 張成 `L`（在 `F` 上）。組合以二重和呈現。 |
| **`FieldExt.indep_product`** | 定理 | **乘積族獨立**：`e` 在 `F` 上獨立（且 `eᵢ ∈ K`）、`f` 在 `K` 上獨立、 `F ⊆ K` ⇒ `{eᵢfⱼ}` 在 `F` 上獨立。 先按 `j` 分組，`fⱼ` 的係數 `Σᵢ cᵢⱼeᵢ ∈ K`，由 `f` 獨立得其為零， 再由 `e` 獨立得每個 `cᵢⱼ = 0`。 |

### 指標重排：`Fin (n * m)` 與二重和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FieldExt.sumFin_add_split` | 定理 | 有限和的切分（以自然數指標呈現，避開 `Fin` 強制轉換）。 |
| **`FieldExt.sumFin_mul_split`** | 定理 | **二重和 = `Fin (n * m)` 上的和**（列優先：指標 `i * m + j`）。 |
| `FieldExt.mul_add_lt` | 定理 | 指標界限：`i * m + j < n * m`（`i < n`、`j < m`）。 |
| `FieldExt.div_mul_add_mod_lt` | 定理 | 指標界限：`(k / m) * m + k % m < n * m`（等於 `k`）。 |
| `FieldExt.prodVec` | 定義 | 乘積族以 `Fin (n * m)` 指標呈現：`k ↦ e_{k/m} * f_{k%m}`。 |
| `FieldExt.mul_add_div_eq` | 定理 | `(i * m + j) / m = i`（`j < m`）。 |
| `FieldExt.mul_add_mod_eq` | 定理 | `(i * m + j) % m = j`（`j < m`）。 |
| `FieldExt.combo_prodVec` | 定理 | 乘積族的組合 = 二重和（係數同樣以 `k ↦ (k/m, k%m)` 重排）。 |
| **`FieldExt.basis_product`** | 定義 | **乘積基底**：`e` 是 `K/F` 的基底、`f` 是 `L/K` 的基底 ⇒ `prodVec e f` 是 `L/F` 的基底（`n * m` 個元素）。 |
| **`FieldExt.tower_law`** | 定理 | **塔律**：`F ⊆ K`，`[K : F] = n`、`[L : K] = m` ⇒ `[L : F] = n * m`。 |
| **`FieldExt.degree_tower`** | 定理 | **塔律（次數形式）**：`[L : F] = [K : F] * [L : K]`。 |

---

## 40. Minilib.ConstructiblePrep

### 有理數子域 `ℚ ⊆ ℝ`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Constructible.natCast_ne_zero` | 定理 | `natCast n ≠ 0`（`n ≠ 0`）。 |
| **`Constructible.ratCarrier`** | 定義 | **有理數的載體**：`x·b = a` 或 `x·b = -a`（`a b : Nat`、`b ≠ 0`）。 |
| `Constructible.ratCarrier_add` | 定理 | `x·b = ±a` 形式的加法封閉（符號分案，混合符號時比較分子大小）。 |
| **`Constructible.ratSubfield`** | 定義 | **有理數子域 `ℚ ⊆ ℝ`**。 |
| `Constructible.natCast_mem_rat` | 定理 | 自然數嵌入在 `ℚ` 中。 |
| `Constructible.two_mem_rat` | 定理 | 整數字面值在 `ℚ` 中（`0, 1, 2, 3` 等由 `natCast` 呈現者）。 |
| `Constructible.three_mem_rat` | 定理 | `3 ∈ ℚ`。 |
| **`Constructible.exists_lowest`** | 定理 | **最低項表示**：有理數可寫成互質的 `p/q`（`x·q = ±\|p\|`，符號由 `p` 決定）。 供有理根定理（`NumberTheory.rational_root`）使用。 |

### 廣義塔律：三個子域 `F ⊆ K ⊆ G`

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Constructible.spans_product_gen`** | 定理 | **乘積族張成（廣義）**：`e` 張成 `K`（在 `F` 上）、`f` 張成 `G`（在 `K` 上） ⇒ `{eᵢfⱼ}` 張成 `G`（在 `F` 上）。 |
| `Constructible.spans_carrier_pos` | 定理 | 張成子域載體的族非空（`1` 必須被張成）。 |
| **`Constructible.basis_product_gen`** | 定義 | **乘積基底（廣義）**：`e` 是 `K/F` 的基底、`f` 是 `G/K` 的基底 ⇒ `prodVec e f` 是 `G/F` 的基底（`n * m` 個元素）。 |
| **`Constructible.tower_law_gen`** | 定理 | **廣義塔律**：`F ⊆ K ⊆ G`，`[K:F] = n`、`[G:K] = m` ⇒ `[G:F] = n * m`。 |

### 二次擴張 `F(√x)`

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Constructible.quadExt`** | 定義 | **二次擴張** `F(√x)`（`x ∈ F`、`0 ≤ x`）：載體 `{a + b√x \| a b ∈ F}`。 |
| `Constructible.subset_quadExt` | 定理 | `F ⊆ F(√x)`。 |
| `Constructible.sqrt_mem_quadExt` | 定理 | `√x ∈ F(√x)`。 |
| **`Constructible.quadExt_mono`** | 定理 | **二次擴張單調性**：`F ⊆ G` ⇒ `F(√x) ⊆ G(√x)`（載體層面）。 |
| **`Constructible.quadExt_degree`** | 定理 | **二次擴張的次數為 1 或 2**：`√x ∈ F` 時次數 1，否則 `{1, √x}` 為基底。 |

### 基底抽取：張成族中抽出基底

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Constructible.snoc` | 定義 | 在族尾端附加一個元素。 |
| `Constructible.snoc_castSucc` | 定理 | `snoc` 在前 `m` 個指標上就是 `f`。 |
| `Constructible.snoc_last` | 定理 | `snoc` 在最後一個指標上是 `z`。 |
| `Constructible.combo_snoc` | 定理 | `snoc` 族的組合分解。 |
| `Constructible.combo_add` | 定理 | 組合對係數加法線性。 |
| `Constructible.combo_mul_left` | 定理 | 組合對係數純量乘法線性。 |
| `Constructible.combo_last_split` | 定理 | 組合按最後一項拆分。 |
| `Constructible.combo_pad_zero` | 定理 | 係數補零嵌入：前 `n` 個係數給定、最後一個為 0。 |
| `Constructible.pad_zero_mem` | 定理 | 補零係數仍在子域中。 |
| **`Constructible.snoc_indep`** | 定理 | **附加獨立性**：`z` 不在 `f` 的張成中且 `f` 獨立 ⇒ `snoc f z` 獨立。 |
| **`Constructible.exists_basis_of_spans`** | 定理 | **基底抽取**：任意族 `e` 的張成空間有基底 `f`， 且 `f` 的元素都在 `e` 的張成空間中。 對 `e` 的元素個數歸納：新元素已在舊基底張成中則不加， 否則附加之（附加後仍獨立）。 |

---

## 41. Minilib.Constructible

### 可作圖體與可作圖數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Constructible.Constructible`** | 定義 | **可作圖數**：屬於某個可作圖體的實數。 |
| `Constructible.rat_subset_constructibleField` | 定理 | 可作圖體包含 `ℚ`。 |
| **`Constructible.constructibleField_degree`** | 定理 | **可作圖體在 `ℚ` 上的次數是 2 的冪**。 |
| **`Constructible.exists_common_constructibleField`** | 定理 | **共同擴張**：兩個可作圖體都含在某個可作圖體中 （把第二個塔的 adjoining 步驟在第一個體上重做）。 |
| `Constructible.constructible_rat` | 定理 | 有理數可作圖。 |
| **`Constructible.constructible_sqrt`** | 定理 | **可作圖數的平方根可作圖**（非負時）。 |
| `Constructible.constructible_add` | 定理 | 可作圖數對加法封閉。 |
| `Constructible.constructible_mul` | 定理 | 可作圖數對乘法封閉。 |
| `Constructible.constructible_neg` | 定理 | 可作圖數對取負封閉。 |
| `Constructible.constructible_inv` | 定理 | 可作圖數對取逆封閉（非零時）。 |
| **`Constructible.constructible_degree_pow_two`** | 定理 | **可作圖數落在某個次數為 2 的冪的體中**。 |

### 三次擴張：`{1, α, α²}` 獨立與 `ℚ(α)`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Constructible.cubicVec` | 定義 | 三次族 `{1, α, α²}`。 |
| `Constructible.combo_cubicVec` | 定理 | 三次族的組合展開。 |
| **`Constructible.cubic_indep`** | 定理 | **三次獨立性**：`α³ = sα + t`（`s t ∈ ℚ`）且 `x³ - sx - t` 無有理根 ⇒ `{1, α, α²}` 在 `ℚ` 上線性獨立。 若 `a + bα + cα² = 0`、`c ≠ 0`，則 `α² = pα + q`（`p q ∈ ℚ`）， 代入 `α³` 得 `(p² + q - s)α + (pq - t) = 0`，故 `α ∈ ℚ` 或 `-p` 是有理根，皆矛盾。 |
| `Constructible.cubicCarrier` | 定義 | `ℚ(α)` 的載體：`{a + bα + cα² \| a b c ∈ ℚ}`。 |
| `Constructible.cubicVec_spans` | 定理 | `{1, α, α²}` 張成 `ℚ(α)` 載體（定義上）。 |
| `Constructible.combo_four` | 定理 | 四元族組合展開（逆元論證用）。 |
| `Constructible.cubicFour` | 定義 | 四元族 `{1, y, yα, yα²}`（逆元論證用）。 |
| `Constructible.cubicFour_apply` | 定理 | 四元族的取值。 |
| `Constructible.fin_four_cases` | 定理 | `Fin 4` 指標分案。 |
| **`Constructible.cubicFour_indep`** | 定理 | **四元族獨立性**：`y ≠ 0` 且 `1 ∉ span_ℚ{y, yα, yα²}` ⇒ `{1, y, yα, yα²}` 在 `ℚ` 上獨立。 |
| **`Constructible.cubicCarrier_inv_mem`** | 定理 | **`ℚ(α)` 對取逆封閉**：`y = a + bα + cα² ≠ 0` 時 `y⁻¹` 仍在載體中。 論證：若 `1 ∉ span_ℚ{y, yα, yα²}`，則 `{1, y, yα, yα²}` 在 `ℚ` 上 獨立（`cubicFour_indep`），但四者都在被 `{1, α, α²}` 張成的載體中， 與維度不變性（`indep_le_of_spans`：4 ≤ 3）矛盾。 故 `1 = uy + vyα + wyα²`，`y⁻¹ = u + vα + wα²`。 |
| **`Constructible.cubicExt`** | 定義 | **`ℚ(α)` 子域**（`α³ = sα + t`、`s t ∈ ℚ`、無有理根時）。 |
| `Constructible.rat_subset_cubicExt` | 定理 | `ℚ ⊆ ℚ(α)`。 |
| `Constructible.alpha_mem_cubicExt` | 定理 | `α ∈ ℚ(α)`。 |
| **`Constructible.cubicExt_degree_three`** | 定理 | **`[ℚ(α) : ℚ] = 3`**，基底 `{1, α, α²}`。 |
| `Constructible.pow_two_mod_three` | 定理 | `2^m ≡ 1` 或 `2 (mod 3)`，特別地 3 不整除 `2^m`。 |
| **`Constructible.not_constructible_of_cubic`** | 定理 | **三次判準：滿足無有理根三次方程的數不可作圖**。 若 `α` 可作圖，落在次數 `2^m` 的體 `F` 中；`ℚ(α) ⊆ F` 且 `[ℚ(α):ℚ] = 3`，由基底抽取 `[F:ℚ(α)]` 有限，塔律給 `2^m = 3k`， 但 3 不整除 2 的冪，矛盾。 |

### 有理根排除：`x³ - 2` 與 `x³ - 3x - 1` 無有理根

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Constructible.exists_lowest_sign` | 定理 | 最低項表示的符號形式。 |
| **`Constructible.no_rat_cube_two`** | 定理 | **`x³ = 2` 無有理根**（有理根定理：分子整除 2、分母整除 1）。 |
| **`Constructible.no_rat_trisect`** | 定理 | **`x³ = 3x + 1` 無有理根**（有理根定理：分子整除 1、分母整除 1）。 |

### 倍立方不可能

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Constructible.exists_cbrt2` | 定理 | `∛2` 存在（IVT 用在 `x ↦ x³`、`[0, 2]`）。 |
| **`Constructible.cbrt2`** | 定義 | **2 的立方根**。 |
| `Constructible.cbrt2_nonneg` | 定理 | `∛2 ≥ 0`。 |
| **`Constructible.cbrt2_cube`** | 定理 | **`(∛2)³ = 2`**。 |
| `Constructible.cbrt2_pos` | 定理 | `∛2 > 0`。 |
| **`Constructible.not_constructible_cbrt2`** | 定理 | **倍立方不可能：`∛2` 不可作圖**。 |

### 三等分角不可能

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Constructible.cos_triple`** | 定理 | **三倍角公式**：`cos 3x = 4cos³x - 3cos x`。 |
| **`Constructible.two_mul_cos_pi_div_three`** | 定理 | **`cos(π/3) = 1/2`**（以 `2cos(π/3) = 1` 呈現）： `φ = π/3` 滿足 `cos 3φ = cos π = -1`，即 `(cos φ + 1)(2cos φ - 1)² = 0`； `φ < π/2` 故 `cos φ > 0`，只能 `2cos φ = 1`。 |
| **`Constructible.constructible_cos_pi_div_three`** | 定理 | **`cos(π/3)` 可作圖**（它等於 `1/2`）。 |
| `Constructible.two_mul_cos_pi_div_nine_cube` | 定理 | `2cos(π/9)` 滿足 `u³ = 3u + 1`（三倍角 + `cos(π/3) = 1/2`）。 |
| **`Constructible.not_constructible_cos_pi_div_nine`** | 定理 | **三等分角不可能：`cos(π/9)`（20°）不可作圖**， 雖然 `cos(π/3)`（60°）可作圖。 |

---

## 42. Minilib.FiniteGroup

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FiniteGroup.IsEnum` | 定義 | `elems` 列舉了整個群：不重複、含所有元素。 |
| `FiniteGroup.card` | 定義 | 子集 `P` 的元素個數。 |
| `FiniteGroup.perm_mul_left` | 定理 | 左乘重排整個群。 |
| **`FiniteGroup.card_translate`** | 定理 | **平移不改變大小**：`\|{x \| P(a⁻¹x)}\| = \|P\|`。 |
| `FiniteGroup.coset` | 定義 | 陪集 `aH = {x \| a⁻¹x ∈ H}`。 |
| **`FiniteGroup.card_coset`** | 定理 | **每個陪集與 `H` 一樣大**。 |
| `FiniteGroup.card_split` | 定理 | 計數的拆分：`\|S\| = \|S ∩ T\| + \|S \ T\|`。 |
| `FiniteGroup.exists_of_card_pos` | 定理 | 計數為正 ⇒ 有元素。 |
| `FiniteGroup.inv_inv_mul` | 定理 | `(x⁻¹y)⁻¹ = y⁻¹x`。 |
| **`FiniteGroup.lagrange`** | 定理 | **Lagrange 定理**：有限群 `G` 的子群 `H` 的大小整除 `\|G\|`。 |
| **`FiniteGroup.subgroup_of_prime`** | 定理 | **質數階群的子群只有兩種**：`\|H\| = 1` 或 `\|H\| = p`。 |

---

## 43. Minilib.GroupOrder

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FiniteGroup.one_npow` | 定理 |  |
| `FiniteGroup.pow_mul'` | 定理 |  |
| `FiniteGroup.exists_least` | 定理 | 自然數上的最小元：有 `P n` ⇒ 有最小的 `d` 使 `P d`。 |
| `FiniteGroup.pow_sub_eq_one` | 定理 | `aⁱ = aʲ`（`i < j`）⇒ `a^{j − i} = 1`。 |
| **`FiniteGroup.exists_pow_eq_one`** | 定理 | **有正的 `k` 使 `aᵏ = 1`**（鴿籠原理）。 |
| **`FiniteGroup.exists_order`** | 定理 | **階**：最小的正 `d` 使 `aᵈ = 1`。 |
| `FiniteGroup.pow_mod` | 定理 |  |
| `FiniteGroup.powers` | 定義 | `{aᵏ \| k < d}`。 |
| `FiniteGroup.isSubgroup_powers` | 定理 | 階為 `d` ⇒ `{aᵏ \| k < d}` 是子群。 |
| `FiniteGroup.card_powers` | 定理 | 階為 `d` ⇒ `a⁰, …, a^{d−1}` 兩兩不同，所以子群恰有 `d` 個元素。 |
| **`FiniteGroup.pow_card_eq_one`** | 定理 | **`a^\|G\| = 1`**：階 `d` 整除 `\|G\|`（Lagrange）。 |
| **`FiniteGroup.cyclic_of_prime`** | 定理 | **質數階群是循環群**：`a ≠ 1` ⇒ 每個元素都是 `a` 的冪。 |

---

## 44. Minilib.QuotGroup

### 正規子群與陪集等價關係

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupHom.inv_mul_rev` | 定理 | 反元素的乘法公式：`(ab)⁻¹ = b⁻¹a⁻¹`。 |
| **`GroupHom.IsNormal`** | 定義 | **正規子群**：子群，且對共軛封閉（`n ∈ N ⇒ g n g⁻¹ ∈ N`）。 |
| `GroupHom.cosetRel` | 定義 | 陪集等價關係 `a ~ b ⇔ a⁻¹b ∈ N`（左陪集相同）。正規性在此只用到 子群性質；乘法的良定義才需要共軛封閉。 |
| **`GroupHom.QG`** | 定義 | **商群** `G/N`：陪集的集合（`Quotient`），群結構見 `qgGroup`。 |
| `GroupHom.mul_wd` | 定理 | 乘法良定義：`a ~ a'`、`b ~ b'` ⇒ `ab ~ a'b'`。 關鍵一步是共軛封閉：`b⁻¹(a⁻¹a')b ∈ N`。 |
| `GroupHom.inv_wd` | 定理 | 反元素良定義：`a ~ a'` ⇒ `a⁻¹ ~ a'⁻¹`（同樣用到共軛封閉）。 |
| **`GroupHom.qgGroup`** | 實例 | **商群的群結構**：陪集乘法 `[a][b] = [ab]`、單位元 `[1]`、 反元素 `[a]⁻¹ = [a⁻¹]`；良定義由 `mul_wd`、`inv_wd` 保證。 |

### 投影 `G → G/N`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupHom.proj` | 定義 | 投影 `π : G → G/N`，`π a = [a]`。 |
| **`GroupHom.proj_hom`** | 定理 | **投影是同態**：`π(ab) = π(a)π(b)`。 |
| **`GroupHom.proj_surjective`** | 定理 | **投影是滿射**：每個陪集都有代表元。 |
| `GroupHom.proj_eq_iff` | 定理 | 兩元素投影相同 ⇔ `a⁻¹b ∈ N`（陪集等價關係的刻劃）。 |
| **`GroupHom.ker_proj`** | 定理 | **`ker π = N`**：`π a = 1 ⇔ a ∈ N`。 |

### 核的正規性與第一同構定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GroupHom.ker_normal`** | 定理 | **核是正規子群**：`f n = 1 ⇒ f(g n g⁻¹) = 1`。 |
| `GroupHom.induced` | 定義 | 誘導映射 `G/ker f → H`，`[a] ↦ f a`；良定義是因為 `a⁻¹b ∈ ker f ⇒ f a = f b`。 |
| `GroupHom.induced_proj` | 定理 | 誘導映射與投影的合成是原同態：`induced hf (π a) = f a`。 |
| **`GroupHom.first_iso`** | 定理 | **第一同構定理**：誘導映射 `G/ker f → H` 是單射同態， 其像恰為 `range f`（即 `G/ker f ≅ range f`）。 |

---

## 45. Minilib.GroupAction

### 群作用、軌道、穩定子、不動點

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupAction.IsAction` | 定義 | 群作用：單位元不動、乘法對應合成。 |
| `GroupAction.orbit` | 定義 | `x` 的軌道：`{act g x \| g ∈ G}`。 |
| `GroupAction.stabilizer` | 定義 | `x` 的穩定子：`{g \| act g x = x}`。 |
| `GroupAction.fixed` | 定義 | `g` 的不動點集：`{x \| act g x = x}`。 |
| `GroupAction.act_inv_apply` | 定理 | `act g⁻¹` 是 `act g` 的左逆。 |
| `GroupAction.act_apply_inv` | 定理 | `act g⁻¹` 是 `act g` 的右逆。 |
| `GroupAction.mem_orbit_self` | 定理 | 每點都在自己的軌道中。 |
| **`GroupAction.orbit_eq_of_mem`** | 定理 | **軌道相同或不交**：`y` 在 `x` 的軌道中 ⇒ 兩條軌道相等。 |
| **`GroupAction.stabilizer_isSubgroup`** | 定理 | **穩定子是子群**。 |
| `GroupAction.mem_fixed_one` | 定理 | 單位元的不動點是全部的點。 |

### 計數：`count` 與 `sumOver`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupAction.count` | 定義 | 串列中滿足謂詞 `P` 的元素個數（在群上即 `FiniteGroup.card`）。 |
| `GroupAction.sumOver` | 定義 | 沿串列求和。 |
| `GroupAction.IsEnumOf` | 定義 | 串列列舉了整個型別：不重複、含所有元素（`FiniteGroup.IsEnum` 的一般版）。 |
| `GroupAction.count_eq_card` | 定理 | `count` 在群上就是 `FiniteGroup.card`。 |
| `GroupAction.count_congr` | 定理 |  |
| `GroupAction.count_eq_zero` | 定理 |  |
| `GroupAction.count_pos_of_mem` | 定理 |  |
| `GroupAction.count_singleton` | 定理 | 列舉串列中單元集的計數是 1。 |
| `GroupAction.sumOver_cons` | 定理 |  |
| `GroupAction.sumOver_congr` | 定理 |  |
| `GroupAction.sumOver_add` | 定理 |  |
| `GroupAction.sumOver_eq_zero` | 定理 |  |
| **`GroupAction.sumOver_swap`** | 定理 | **雙重求和交換**。 |
| `GroupAction.sumOver_const` | 定理 |  |
| `GroupAction.count_eq_sumOver` | 定理 | 計數是示性函數的和。 |
| `GroupAction.sumOver_indicator_const` | 定理 | 在 `P` 上取常數 `c`、其餘為 0 的和是 `\|P\| · c`。 |
| **`GroupAction.double_count`** | 定理 | **雙重計數**：數滿足 `Q a b` 的 `(a, b)` 對，兩種數法相同。 |
| `GroupAction.sumOver_unique_indicator` | 定理 | 示性函數在唯一滿足的代表元處取值：和就是該常數。 |

### 軌道–穩定子定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupAction.fiber_eq_stabilizer` | 定理 | 纖維 `{g \| act g x = y}`（`y` 在軌道中）是穩定子的陪集， 所以大小等於穩定子。 |
| **`GroupAction.orbit_stabilizer`** | 定理 | **軌道–穩定子定理**：`\|軌道 x\| · \|穩定子 x\| = \|G\|`。 |
| `GroupAction.stabilizer_count_eq_of_mem_orbit` | 定理 | 同一軌道中各點的穩定子一樣大（由軌道–穩定子定理消去軌道大小）。 |

### Burnside 引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GroupAction.IsReps` | 定義 | 代表元串列：不重複，且每點恰在一個代表元的軌道中。 其長度就是軌道數。 |
| **`GroupAction.exists_reps`** | 定理 | **代表元串列存在**（對列舉串列歸納：新點不在已有軌道中就加入）。 |
| **`GroupAction.burnside`** | 定理 | **Burnside 引理**：`\|G\| · 軌道數 = Σ_g \|Fix(g)\|` （乘法形式，避免除法；軌道數是代表元串列的長度）。 |
| **`GroupAction.burnside_exists`** | 定理 | **Burnside 引理（存在形式）**：有自然數 `k`（軌道數）使 `\|G\| · k = Σ_g \|Fix(g)\|`。 |

---

## 46. Minilib.Cauchy

### 循環群 `Cₚ` 與迭代

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Cauchy.Cyc` | 定義 | 循環群 `Cₚ` 的元素（`Fin p` 的同義詞，運算是模 `p` 加法）。 |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `Cauchy.isEnum_cyc` | 定理 | `Cₚ` 的列舉：`0, 1, …, p − 1`。 |
| `Cauchy.iter` | 定義 | 函數迭代：`iter f n x = f (f (… (f x)))`（`n` 次）。 |
| `Cauchy.iter_zero` | 定理 |  |
| `Cauchy.iter_succ` | 定理 |  |
| `Cauchy.iter_add` | 定理 |  |
| `Cauchy.iter_mod` | 定理 | `iter f p = id` ⇒ `iter f (k % p) = iter f k`。 |

### 元組的列舉與乘積計數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Cauchy.prodList` | 定義 | 串列的乘積（左到右）。 |
| `Cauchy.prodList_nil` | 定理 |  |
| `Cauchy.prodList_cons` | 定理 |  |
| `Cauchy.prodList_append` | 定理 | 乘積的串接公式：`prod (l₁ ++ l₂) = prod l₁ · prod l₂`。 |
| `Cauchy.npow_comm` | 定理 | 同底冪交換：`a · aⁿ = aⁿ · a`。 |
| `Cauchy.prodList_replicate` | 定理 | `prod (replicate n a) = aⁿ`。 |
| `Cauchy.tuples` | 定義 | 長度為 `n` 的元組（分量取自 `elems`）的列舉。 |
| `Cauchy.mem_tuples` | 定理 |  |
| `Cauchy.length_of_mem_tuples` | 定理 |  |
| `Cauchy.nodup_tuples` | 定理 |  |
| **`Cauchy.count_tuples_prod`** | 定理 | **乘積計數**：長度 `n + 1`、乘積為 `g` 的元組恰有 `\|G\|ⁿ` 個 （前 `n` 個分量任意、最後一個被決定）。 |

### 循環移位與元組集合 `X`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Cauchy.rot` | 定義 | 循環移位：首元素移到最後。 |
| `Cauchy.rot_cons` | 定理 |  |
| `Cauchy.rot_length` | 定理 |  |
| `Cauchy.prodList_rot` | 定理 | 乘積為 `1` 的元組，移位後乘積仍為 `1`。 |
| `Cauchy.iter_rot_length` | 定理 | 移位 `l.length` 次回到原元組。 |
| `Cauchy.eq_replicate_of_append_singleton` | 定理 | `t ++ [a] = a :: t` ⇒ `t` 全是 `a`。 |
| **`Cauchy.eq_replicate_of_rot_eq`** | 定理 | **移位不動的非空元組是常數元組**。 |
| `Cauchy.replicate_append_singleton` | 定理 |  |
| `Cauchy.rot_replicate` | 定理 | 常數元組移位不動。 |
| `Cauchy.Tuples` | 定義 | 乘積為 `1` 的 `p` 元組的型別。 |
| `Cauchy.rotT` | 定義 | 元組上的循環移位。 |
| `Cauchy.actT` | 定義 | `Cₚ` 以循環移位作用在元組上。 |
| `Cauchy.iter_rotT_val` | 定理 |  |
| `Cauchy.iter_rotT_p` | 定理 |  |
| **`Cauchy.isAction_actT`** | 定理 | **移位作用是群作用**。 |
| `Cauchy.elemsT` | 定義 | 元組型別的列舉（由 `tuples` 篩選乘積為 `1` 者）。 |
| `Cauchy.nodup_pmap` | 定理 | `pmap` 保持不重複（若函數在串列上單射）。 |
| `Cauchy.isEnum_elemsT` | 定理 |  |
| **`Cauchy.length_elemsT`** | 定理 | **`\|X\| = \|G\|^(p−1)`**。 |

### 軌道計數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Cauchy.count_cons` | 定理 | 計數的 cons 公式。 |
| `Cauchy.count_le_one` | 定理 | 計數至多 1：滿足 `P` 的元素全等於 `a`（串列不重複）。 |
| `Cauchy.eq_of_count_eq_one` | 定理 | 計數恰 1 且兩元素都滿足 ⇒ 兩元素相等。 |
| `Cauchy.count_eq_one_of_unique` | 定理 | 唯一滿足者的計數是 1。 |
| **`Cauchy.length_eq_sum_orbit`** | 定理 | **軌道分割計數**：`\|X\| = Σ_{代表元} \|軌道\|`。 |
| `Cauchy.sumOver_one_or` | 定理 | 和的拆分：每項是 `1` 或 `p` ⇒ 和 `= #{項 = 1} + p·(總數 − #{項 = 1})`。 |
| **`Cauchy.order_dvd_of_pow_eq_one`** | 定理 | **階整除**：`aᵏ = 1` ⇒ `a` 的階整除 `k`。 |
| **`FiniteGroup.cauchy`** | 定理 | **Cauchy 定理**：有限群的階被質數 `p` 整除 ⇒ 有階恰為 `p` 的元素 （McKay 證明：乘積為 `1` 的 `p` 元組上循環移位的軌道計數）。 |

---

## 47. Minilib.SylowPrep

### 子串列的列舉與計數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Sylow.sublists` | 定義 | `l` 的全部子串列（子序列），遞迴定義。 |
| `Sylow.mem_sublists_iff` | 定理 | `s` 是子串列 ⇔ `s` 是 `l` 的子序列。 |
| `Sylow.length_filter_map_cons` | 定理 | 映射後再過濾長度：`a :: s` 長度為 `m + 1` ⇔ `s` 長度為 `m`。 |
| **`Sylow.length_filter_sublists`** | 定理 | **長度為 `m` 的子串列恰有 `C(\|l\|, m)` 個**（Pascal 遞迴）。 |
| **`Sylow.filter_mem_eq_of_sublist`** | 定理 | **子串列由其元素集合決定**：`e` 不重複、`s <+ e` ⇒ `e.filter (· ∈ s) = s`。 |

### 二項式係數與質數冪

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Sylow.pow_dvd_of_not_dvd_mul`** | 定理 | `p` 質數、`p ∤ u`、`p^k ∣ u·v` ⇒ **`p^k ∣ v`**（逐次用 Euclid 引理）。 |
| **`Sylow.prime_dvd_choose_pow`** | 定理 | **`p` 質數、`0 < j < p^a` ⇒ `p ∣ C(p^a, j)`**。 |
| `Sylow.dvd_sumN` | 定理 | 和的每一項被 `p` 整除 ⇒ 和被 `p` 整除。 |
| **`Sylow.not_dvd_choose_pred`** | 定理 | **`p ∤ C(p^a·t − 1, p^a − 1)`**（`t ≥ 1`）：對 `t` 歸納， Vandermonde 展開的中間項都被 `p` 整除。 |
| **`Sylow.choose_pow_mul_eq`** | 定理 | **`C(p^a·t, p^a) = t · C(p^a·t − 1, p^a − 1)`**（`t ≥ 1`，吸收恆等式）。 |
| `Sylow.exists_pow_mul_not_dvd` | 定理 | 每個正整數可寫成 `p^v · t` 且 `p ∤ t`（抽出 `p` 的最高冪）。 |

---

## 48. Minilib.Sylow

### 計數小工具

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Sylow.nodup_map_on` | 定理 | 在串列上單射的映射保持不重複。 |
| `Sylow.count_le_of_inj` | 定理 | 單射計數：`f` 把 `P` 單射地送進 `Q` ⇒ `\|P\| ≤ \|Q\|`。 |
| `Sylow.dvd_sumOver` | 定理 | 和的每一項被 `p` 整除 ⇒ 和被 `p` 整除（串列版）。 |

### 大小為 `m` 的子集

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Sylow.subsetsOf` | 定義 | 大小為 `m` 的子集的列舉：長度 `m` 的子串列的元素謂詞。 |
| `Sylow.nodup_sublists` | 定理 | 不重複串列的子串列列舉不重複。 |
| `Sylow.nodup_subsetsOf` | 定理 | `subsetsOf` 不重複：子串列由其元素謂詞決定。 |
| **`Sylow.length_subsetsOf`** | 定理 | **大小為 `m` 的子集恰有 `C(\|G\|, m)` 個**。 |
| `Sylow.mem_subsetsOf` | 定理 | `S` 在列舉中 ⇔ `\|S\| = m`。 |

### 左乘作用在子集上

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Sylow.actSub` | 定義 | 左乘作用：`g·S = {g·x \| x ∈ S}`。 |
| `Sylow.isAction_actSub` | 定理 | 左乘是群作用。 |
| `Sylow.card_actSub` | 定理 | 左乘不改變子集大小。 |
| `Sylow.Subsets` | 定義 | 大小為 `m` 的子集（子型別）。 |
| `Sylow.actSub'` | 定義 | 左乘作用在子型別上（大小不變，故留在子型別中）。 |
| `Sylow.isAction_actSub'` | 定理 | 子型別上的作用是群作用。 |
| `Sylow.isEnumOf_subsets` | 定理 | 子型別的列舉：`subsetsOf` 的 `attach`。 |
| **`Sylow.sum_orbit_count`** | 定理 | **軌道大小之和 = 點的總數**（代表元分割）。 |
| **`Sylow.stabilizer_card_le`** | 定理 | **穩定子不比子集大**：`h ↦ h·s₀`（`s₀ ∈ S`）是單射。 |

### Sylow 第一定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Sylow.sylow_first`** | 定理 | **Sylow 第一定理**（Wielandt）：`p` 質數、`p^a ∣ \|G\|` ⇒ 存在大小恰為 `p^a` 的子群。 |
| **`Sylow.sylow_maximal`** | 定理 | **Sylow `p`-子群存在**：有 `b` 與子群 `H`，`\|H\| = p^b` 且 `p^(b+1) ∤ \|G\|`。 |

---

## 49. Minilib.SymGroup

### 整數的交換環結構（供置換矩陣的行列式使用）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `—` | 實例 | `Int` 是交換環（欄位皆由核心的整數算術直接證明）。 |

### 置換與對稱群

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.Perm` | 結構 | `Fin n` 的置換：雙射，連同反函數一起打包。 |
| `—` | 實例 |  |
| `SymGroup.Perm.ext` | 定理 | 置換由其作用決定。 |
| `SymGroup.Perm.injective` | 定理 | 置換是單射。 |
| `SymGroup.Perm.surjective` | 定理 | 置換是滿射。 |
| `SymGroup.mulPerm` | 定義 | 合成：`(σ * τ) i = σ (τ i)`（先 `τ` 後 `σ`）。 |
| `—` | 實例 |  |
| `SymGroup.mul_apply` | 定理 |  |
| `SymGroup.onePerm` | 定義 | 恆等置換。 |
| `SymGroup.onePerm_apply` | 定理 |  |
| `SymGroup.invPerm` | 定義 | 反置換。 |
| `SymGroup.invPerm_apply` | 定理 |  |
| **`—`** | 實例 | **對稱群** `Sₙ` 的群結構：乘法是合成，單位元是恆等置換， 反元素是反置換。 |
| `—` | 實例 |  |
| `SymGroup.one_apply` | 定理 |  |
| `SymGroup.inv_apply` | 定理 |  |
| `SymGroup.apply_inv_apply` | 定理 | `σ (σ⁻¹ i) = i`。 |
| `SymGroup.inv_apply_apply` | 定理 | `σ⁻¹ (σ i) = i`。 |

### 對換

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.swapFun` | 定義 | 交換 `a`、`b` 的函數，其餘不動。 |
| `SymGroup.swapFun_apply_left` | 定理 |  |
| `SymGroup.swapFun_apply_right` | 定理 |  |
| `SymGroup.swapFun_apply_of_ne` | 定理 |  |
| `SymGroup.swapFun_apply_right'` | 定理 | `swapFun a b b = a`（無條件版：`a = b` 時也成立）。 |
| `SymGroup.swapFun_involutive` | 定理 | 交換兩次回到原點。 |
| **`SymGroup.swap`** | 定義 | **對換** `(a b)`：交換 `a`、`b` 的置換。 |
| `SymGroup.swap_apply_left` | 定理 |  |
| `SymGroup.swap_apply_right` | 定理 |  |
| `SymGroup.swap_apply_of_ne` | 定理 |  |
| `SymGroup.swap_apply_right'` | 定理 | `swap a b b = a`（無條件版）。 |
| `SymGroup.swap_self` | 定理 | `(a a)` 是恆等置換。 |
| `SymGroup.swap_comm` | 定理 | `(a b) = (b a)`。 |
| `SymGroup.swap_mul_self` | 定理 | 對換的平方是單位元。 |
| `SymGroup.inv_swap` | 定理 | 對換的反元素是自己。 |
| `SymGroup.IsTransposition` | 定義 | 是對換：等於某個 `(a b)`，`a ≠ b`。 |

### 每個置換都是對換的乘積

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.prodList` | 定義 | 串列中置換的乘積（左邊的因子最後作用）。 |
| `SymGroup.prodList_nil` | 定理 |  |
| `SymGroup.prodList_cons` | 定理 |  |
| `SymGroup.prodList_append` | 定理 | 乘積與串接相容。 |
| `SymGroup.support` | 定義 | 被 `σ` 移動的點數。 |
| `SymGroup.countP_le_of_subset` | 定理 | 子集計數的單調性。 |
| `SymGroup.countP_lt_of_subset` | 定理 | 真子集計數嚴格變小：`b` 被 `q` 數到但不被 `p` 數到， 且 `p` 數到的 `q` 都數到，則 `countP p < countP q`。 |
| **`SymGroup.exists_prod_transpositions`** | 定理 | **每個置換都是對換的乘積**。 對被移動的點數做強歸納：若 `σ a = b ≠ a`，則 `τ = σ ∘ (a b)` 固定 `b`，且 `τ` 移動的點都是 `σ` 移動的點（`x = a` 時 `σ` 本來 就移動 `a`；`x = b` 時 `τ` 不移動；其餘 `τ x = σ x`）， 所以 `τ` 移動的點嚴格更少；由歸納假設 `τ` 是對換的乘積， 而 `σ = τ ∘ (a b)`。 |

### 符號：置換矩陣的行列式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.permMatrix` | 定義 | 置換矩陣：`(permMatrix σ) i j = [i = σ j]`（第 `j` 行在第 `σ j` 列是 `1`）。 |
| **`SymGroup.permMatrix_mul`** | 定理 | **置換矩陣把合成送到矩陣乘法**： `permMatrix (σ τ) = permMatrix σ · permMatrix τ`。 |
| `SymGroup.permMatrix_one` | 定理 | 恆等置換的置換矩陣是單位矩陣。 |
| `SymGroup.permMatrix_inv` | 定理 | 反置換的置換矩陣是轉置：`permMatrix σ⁻¹ = (permMatrix σ)ᵀ`。 |
| **`SymGroup.sign`** | 定義 | **符號**：置換矩陣的行列式。 |
| **`SymGroup.sign_one`** | 定理 | **`sign 1 = 1`**。 |
| **`SymGroup.sign_mul`** | 定理 | **符號是乘法性的**：`sign (σ τ) = sign σ · sign τ` （置換矩陣的乘法性 + 行列式乘法性 `det_mul`）。 |
| **`SymGroup.sign_inv`** | 定理 | **`sign σ⁻¹ = sign σ`**（轉置不改變行列式）。 |
| `SymGroup.sign_mul_self` | 定理 | `sign σ · sign σ = 1`。 |
| **`SymGroup.sign_eq_one_or_neg_one`** | 定理 | **符號是 `±1`**：`sign σ = 1 ∨ sign σ = -1`。 |
| `SymGroup.permMatrix_swap` | 定理 | 對換的置換矩陣是單位矩陣交換第 `a`、`b` 列。 |
| **`SymGroup.sign_swap`** | 定理 | **對換的符號是 `-1`**（`a ≠ b`）：置換矩陣是單位矩陣交換兩列， 行列式變號（`det_swapRows`）。 |
| `SymGroup.sign_prodList_transpositions` | 定理 | 對換乘積的符號是 `(-1)^(對換個數)`。 |

### 輪換

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.cycleFrom` | 定義 | 從 `a` 出發的輪換尾巴：`cycleFrom a [b, c, d] = (a b)(b c)(c d)`， 把 `a ↦ b ↦ c ↦ d ↦ a`。 |
| **`SymGroup.cycleOf`** | 定義 | **輪換** `cycleOf [a₀, a₁, …, aₖ₋₁]`：`a₀ ↦ a₁ ↦ ⋯ ↦ aₖ₋₁ ↦ a₀`， 是 `k − 1` 個對換的乘積 `(a₀ a₁)(a₁ a₂)⋯(aₖ₋₂ aₖ₋₁)`。 |
| `SymGroup.cycleFrom_apply_of_not_mem` | 定理 | 輪換尾巴固定不在串列中的點。 |
| `SymGroup.cycleOf_apply_head` | 定理 | 輪換把第一個元素送到第二個（元素互異時）。 |
| `SymGroup.sign_cycleFrom` | 定理 | 輪換尾巴的符號：`sign (cycleFrom a l) = (-1)^\|l\|`（元素互異時）。 |
| **`SymGroup.sign_cycleOf`** | 定理 | **長度 `k` 的輪換符號是 `(-1)^(k-1)`**（元素互異、`k ≥ 1`）。 |

### 符號同態與交錯群

| 名稱 | 種類 | 說明 |
|---|---|---|
| `SymGroup.Sign1` | 定義 | 二元群 `{±1}`（乘法）。 |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| **`SymGroup.signHom`** | 定義 | **符號同態** `signHom : Sₙ → {±1}`。 |
| **`SymGroup.signHom_hom`** | 定理 | **符號是群同態**：`signHom (σ τ) = signHom σ · signHom τ`。 |
| **`SymGroup.altGroup`** | 定義 | **交錯群** `Aₙ`：符號同態的核（偶置換）。 |
| **`SymGroup.altGroup_normal`** | 定理 | **交錯群是正規子群**（核的正規性 `ker_normal`）。 |
| `SymGroup.mem_altGroup_iff` | 定理 | 交錯群的元素恰是符號為 `1` 的置換。 |
| `SymGroup.IsEven` | 定義 | 偶置換：符號為 `1`。 |
| `SymGroup.IsOdd` | 定義 | 奇置換：符號為 `-1`。 |
| `SymGroup.even_or_odd` | 定理 | 每個置換不是偶就是奇。 |
| `SymGroup.swap_isOdd` | 定理 | 對換是奇置換。 |
| `SymGroup.signHom_surjective` | 定理 | `n ≥ 2` 時符號同態是滿射（對換送到 `-1`）。 |

---

## 50. Minilib.Polynomial

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Poly` | 定義 | 多項式：係數串列，低次在前。 |
| `Poly.eval` | 定義 | 求值（Horner）：`eval (a :: p) x = a + x · eval p x`。 |
| `Poly.eval_nil` | 定理 |  |
| `Poly.eval_cons` | 定理 |  |
| `Poly.C` | 定義 | 常數多項式。 |
| `Poly.X` | 定義 | 不定元 `X`。 |
| `Poly.natDegree` | 定義 | 形式次數（長度 − 1；不做尾端 0 正規化，故為真次數的上界）。 |
| `Poly.eval_C` | 定理 |  |
| `Poly.eval_X` | 定理 |  |

### 加法、純量乘、乘法

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Poly.add` | 定義 | 逐項相加（短的補 0）。 |
| `Poly.smul` | 定義 | 純量乘。 |
| `Poly.mul` | 定義 | 乘法：`(a + x·p) · q = a·q + x·(p·q)`。 |
| `Poly.eval_add` | 定理 |  |
| `Poly.eval_smul` | 定理 |  |
| **`Poly.eval_mul`** | 定理 | **求值保乘法**：`(p·q)(x) = p(x)·q(x)`。 |

### 因式定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Poly.divLin` | 定義 | 綜合除法：`p` 除以 `x − a` 的商。 |
| `Poly.length_divLin` | 定理 | 商的長度少一：次數降一。 |
| **`Poly.eval_eq_divLin`** | 定理 | **因式定理（餘式形式）**：`p(x) = (x − a)·q(x) + p(a)`。 |
| **`Poly.factor_of_root`** | 定理 | **因式定理**：`p(a) = 0` 則 `x − a` 整除 `p`。 |

### 根的個數（域上）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Poly.divLin_append` | 定理 | 綜合除法保留首項係數：`divLin (q ++ [k]) a = q' ++ [k]`，且 `q'` 短一項。 |
| **`Poly.card_roots_le`** | 定理 | **根的個數**：域上 `p = q ++ [k]`（`k ≠ 0`，次數 `n = q.length`） 的相異根至多 `n` 個。用因式定理逐一除去 `x − r`。 |

---

## 51. Minilib.PowerSeries

### 有限和的補充

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.sumRange_zero'` | 定理 |  |
| `Binomial.sumRange_mul` | 定理 |  |
| `Binomial.sumRange_comm` | 定理 | 交換求和順序。 |
| `Binomial.sumRange_ite_eq` | 定理 | 指示和：`Σ_{j<n} [j = a] g j = [a < n] g a`。 |
| `Binomial.sumRange_extend` | 定理 | 第 `n` 項以後都是 0 ⇒ 延長求和範圍不變。 |

### 形式冪級數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`PS`** | 定義 | **形式冪級數**（係數序列）：`f = Σ fₖ tᵏ`。多項式是只有有限項非零的特例。 |
| `PS.ext` | 定理 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `PS.conv` | 定義 | 卷積：`(fg)ₖ = Σ_{i, j ≤ k, i + j = k} fᵢ gⱼ`（用指示函數寫成方形雙重和，方便交換順序）。 |
| `—` | 實例 |  |
| `PS.zero_apply` | 定理 |  |
| `PS.one_apply` | 定理 |  |
| `PS.add_apply` | 定理 |  |
| `PS.neg_apply` | 定理 |  |
| `PS.mul_apply` | 定理 |  |
| `PS.conv_eq` | 定理 | 求和範圍可以放大到任何 `K ≥ k`。 |
| `PS.sumRange_collapse` | 定理 | 兩個指示條件合併成一個：`Σₘ [m + l = k][i + j = m] X = [i + j + l = k] X`。 |
| `PS.sumRange_sumRange_zero` | 定理 |  |
| `PS.conv_conv_left` | 定理 | `((fg)h)ₖ = Σ_{i+j+l=k} fᵢ gⱼ hₗ`。 |
| `PS.conv_conv_right` | 定理 | `(f(gh))ₖ = Σ_{i+j+l=k} fᵢ gⱼ hₗ`。 |
| `PS.mul_assoc'` | 定理 |  |
| `PS.mul_comm'` | 定理 |  |
| `PS.one_mul'` | 定理 |  |
| `PS.left_distrib'` | 定理 |  |
| **`PS.commRing`** | 實例 | **形式冪級數環**（任意交換環 `R` 上）。 |

### 單項式、常數、`t`，與次數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PS.mono` | 定義 | 單項式 `a·tᵈ`。 |
| `PS.C` | 定義 | 常數 `a`。 |
| `PS.T` | 定義 | 變數 `t`。 |
| **`PS.mono_mul_apply`** | 定理 | **乘以單項式就是平移**：`(a tᵈ · f)ₖ = a·f_{k−d}`（`k ≥ d`），否則為 0。 |
| `PS.C_mul_apply` | 定理 |  |
| `PS.T_mul_apply` | 定理 |  |
| `PS.C_apply` | 定理 |  |
| `PS.C_add` | 定理 |  |
| `PS.C_neg` | 定理 |  |
| `PS.C_mul` | 定理 |  |
| `PS.C_one` | 定理 |  |
| `PS.C_zero` | 定理 |  |
| `PS.DegLe` | 定義 | 次數 `≤ d`：`d` 次以上的係數都是 0。 |
| `PS.DegLe.mono` | 定理 |  |
| `PS.DegLe.add` | 定理 |  |
| `PS.DegLe.neg` | 定理 |  |
| `PS.DegLe.zero` | 定理 |  |
| `PS.DegLe.C` | 定理 |  |
| `PS.DegLe.T` | 定理 |  |
| **`PS.DegLe.mul`** | 定理 | **次數相加**：`deg(fg) ≤ deg f + deg g`。 |

---

## 52. Minilib.Binomial

### 二項式係數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.choose` | 定義 | 二項式係數（Pascal 三角形）。 |
| `Binomial.choose_zero_right` | 定理 |  |
| `Binomial.choose_succ_succ` | 定理 |  |
| `Binomial.choose_eq_zero_of_lt` | 定理 | `k > n` ⇒ `C(n, k) = 0`。 |
| `Binomial.choose_self` | 定理 |  |
| **`Binomial.choose_symm`** | 定理 | **對稱性** `C(n, k) = C(n, n − k)`（`k ≤ n`）。 |

### 自然數倍 `nsmul`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.nsmul` | 定義 | `nsmul m x = x + ⋯ + x`（`m` 個）。 |
| `Binomial.nsmul_zero` | 定理 |  |
| `Binomial.nsmul_one` | 定理 |  |
| `Binomial.nsmul_add` | 定理 |  |
| `Binomial.mul_nsmul` | 定理 |  |

### 有限和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.sumRange` | 定義 | `sumRange f n = f 0 + f 1 + ⋯ + f (n − 1)`。 |
| `Binomial.sumRange_succ` | 定理 |  |
| `Binomial.sumRange_shift` | 定理 | 首項拆出：`Σ_{k<n+1} f k = f 0 + Σ_{k<n} f (k+1)`。 |
| `Binomial.sumRange_add` | 定理 |  |
| `Binomial.mul_sumRange` | 定理 |  |
| `Binomial.sumRange_congr` | 定理 |  |
| **`Binomial.geom_sum`** | 定理 | **等比數列求和**（無除法形式，任意交換環）：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ`。 |

### 二項式定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.mul_npow` | 定理 | `x · xⁿ = xⁿ⁺¹`。 |
| `Binomial.term` | 定義 | 第 `k` 項 `C(n, k)·aᵏ·bⁿ⁻ᵏ`。 |
| **`Binomial.binomial`** | 定理 | **二項式定理**：`(a + b)ⁿ = Σ_{k=0}^{n} C(n, k)·aᵏ·bⁿ⁻ᵏ`。 |
| `Binomial.one_npow` | 定理 | `1ⁿ = 1`。 |
| **`Binomial.sum_choose`** | 定理 | **二項式係數和**：`Σ_{k=0}^{n} C(n, k) = 2ⁿ`（在任意交換環中，`2 = 1 + 1`）。 |

### 吸收恆等式與平均

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Binomial.succ_mul_choose`** | 定理 | **吸收恆等式**：`(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`。 |
| `Binomial.nsmul_eq_mul` | 定理 | `m·x = (m·1)·x`。 |
| `Binomial.nsmul_mul` | 定理 | `(ab)·x = a·(b·x)`。 |
| **`Binomial.sum_nsmul_term`** | 定理 | **二項式的「平均」恆等式**：`Σ k·C(n+1, k)·aᵏ·bⁿ⁺¹⁻ᵏ = (n+1)·a·(a + b)ⁿ`。 |
| `Binomial.succ_succ_mul_choose` | 定理 | 二階吸收恆等式：`(k + 2)(k + 1)·C(n + 2, k + 2) = (n + 2)(n + 1)·C(n, k)`。 |
| **`Binomial.sum_nsmul2_term`** | 定理 | **二項式的二階階乘動差**：`Σ k(k − 1)·C(n+2, k)·aᵏ·bⁿ⁺²⁻ᵏ = (n+2)(n+1)·a²·(a + b)ⁿ`。 |

---

## 53. Minilib.ChooseIdent

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.sumN` | 定義 | 自然數的和 `f 0 + ⋯ + f (n − 1)`。 |
| **`Binomial.hockey_stick`** | 定理 | **曲棍球棒恆等式** `Σ_{i ≤ n} C(i, k) = C(n + 1, k + 1)`。 |
| `Binomial.sumN_choose_succ` | 定理 |  |
| **`Binomial.sum_choose_nat`** | 定理 | **`Σ_{k ≤ n} C(n, k) = 2ⁿ`**。 |
| `Binomial.sumN_shift` | 定理 |  |
| `Binomial.sumN_mul` | 定理 |  |
| **`Binomial.sum_mul_choose`** | 定理 | **`Σ_{k ≤ n+1} k·C(n + 1, k) = (n + 1)·2ⁿ`**。 |

---

## 54. Minilib.Vandermonde

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.sumN_add` | 定理 |  |
| `Binomial.sumN_congr` | 定理 |  |
| `Binomial.sumN_zero` | 定理 |  |
| **`Binomial.vandermonde`** | 定理 | **Vandermonde 恆等式**。 |

---

## 55. Minilib.CentralBinom

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Binomial.sum_choose_sq`** | 定理 | **`Σ_{k≤n} C(n, k)² = C(2n, n)`**。 |
| `Binomial.le_sumN` | 定理 |  |
| **`Binomial.central_le_four_pow`** | 定理 | **`C(2n, n) ≤ 4ⁿ`**。 |

---

## 56. Minilib.BinomUnimodal

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.choose_le_succ` | 定理 |  |
| `Binomial.choose_le_central_aux` | 定理 |  |
| **`Binomial.choose_le_central`** | 定理 | **中央係數最大**：`C(2n, k) ≤ C(2n, n)`。 |
| `Binomial.sumN_le_mul` | 定理 |  |
| **`Binomial.four_pow_le_central`** | 定理 | **`4ⁿ ≤ (2n + 1)·C(2n, n)`**。 |

---

## 57. Minilib.Catalan

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Binomial.succ_mul_choose_succ` | 定理 | `(n + 1)·C(2n, n + 1) = n·C(2n, n)`。 |
| `Binomial.catalan` | 定義 | Catalan 數 `Cₙ = C(2n, n) − C(2n, n + 1)`。 |
| **`Binomial.catalan_mul`** | 定理 | **`(n + 1)·Cₙ = C(2n, n)`**。 |
| **`Binomial.succ_dvd_central`** | 定理 | **`(n + 1) ∣ C(2n, n)`**。 |

---

## 58. Minilib.Graph

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Graph` | 結構 | 有限簡單圖：頂點串列與邊串列，邊以 `u < v` 正規形儲存、不重複、無自環。 |
| `Graph.canon` | 定義 | 邊的正規形：較小的端點在前。 |
| `Graph.Adj` | 定義 | 正規形的首端點不超過次端點。 -/ theorem canon_fst_le (e : Nat × Nat) : (canon e).1 ≤ (canon e).2 := by unfold canon; omega /-- 已是正規形的邊，正規化不變。 -/ theorem canon_eq_of_lt {e : Nat × Nat} (h : e.1 < e.2) : canon e = e := by unfold canon; rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)] /-- 正規化與端點順序無關。 -/ theorem canon_swap (a b : Nat) : canon (b, a) = canon (a, b) := by unfold canon; rw [Nat.min_comm, Nat.max_comm] /-- 相異端點的正規形首小於次。 -/ theorem canon_ne_of_ne {e : Nat × Nat} (h : e.1 ≠ e.2) : (canon e).1 < (canon e).2 := by unfold canon; omega /-- 相鄰：`{u, v}` 是圖的一條邊。 |
| `Graph.countInc` | 定義 | 相鄰是對稱的。 -/ theorem adj_symm {G : Graph} {u v : Nat} (h : G.Adj u v) : G.Adj v u := h.symm theorem adj_ne {G : Graph} {u v : Nat} (h : G.Adj u v) : u ≠ v := by cases h with \| inl h => have := G.edge_lt _ h; omega \| inr h => have := G.edge_lt _ h; omega /-- 相鄰頂點都在頂點串列中。 -/ theorem adj_mem {G : Graph} {u v : Nat} (h : G.Adj u v) : u ∈ G.verts ∧ v ∈ G.verts := by cases h with \| inl h => exact G.edge_mem _ h \| inr h => exact ⟨(G.edge_mem _ h).2, (G.edge_mem _ h).1⟩ /-- 相鄰頂點的正規形邊在邊串列中。 -/ theorem canon_mem_of_adj {G : Graph} {u v : Nat} (h : G.Adj u v) : canon (u, v) ∈ G.edges := by cases h with \| inl h => rwa [canon_eq_of_lt (G.edge_lt _ h)] \| inr h => have hlt := G.edge_lt _ h; rw [canon_swap, canon_eq_of_lt hlt]; exact h /-- 正規形邊在邊串列中 ⇒ 相鄰。 -/ theorem adj_of_canon_mem {G : Graph} {u v : Nat} (h : canon (u, v) ∈ G.edges) : G.Adj u v := by have hlt := G.edge_lt _ h; unfold canon at h hlt by_cases huv : u ≤ v · rw [Nat.min_eq_left huv, Nat.max_eq_right huv] at h; exact Or.inl h · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at h exact Or.inr h /-- 邊串列中與 `v` 相關聯的邊數。 |
| `Graph.deg` | 定義 | 頂點的度數。 |
| **`Graph.handshake`** | 定理 | 空邊串列的關聯數為零。 -/ theorem countInc_nil (v : Nat) : countInc [] v = 0 := rfl theorem countInc_cons (e : Nat × Nat) (L : List (Nat × Nat)) (v : Nat) : countInc (e :: L) v = countInc L v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by unfold countInc by_cases h : e.1 = v ∨ e.2 = v <;> simp [h] /-- 正規化不改變關聯數。 -/ theorem countInc_map_canon (L : List (Nat × Nat)) (v : Nat) : countInc (L.map canon) v = countInc L v := by induction L with \| nil => rfl \| cons e L ih => rw [List.map_cons, countInc_cons, countInc_cons, ih] congr 1 by_cases h : e.1 = v ∨ e.2 = v · have : (canon e).1 = v ∨ (canon e).2 = v := by unfold canon cases h with \| inl h => omega \| inr h => omega simp [h, this] · have : ¬ ((canon e).1 = v ∨ (canon e).2 = v) := by unfold canon; omega simp [h, this] /-- 串列和對逐點加法的分配。 -/ private theorem sum_map_add (verts : List Nat) (f g : Nat → Nat) : (verts.map fun v => f v + g v).sum = (verts.map f).sum + (verts.map g).sum := by induction verts with \| nil => rfl \| cons v verts ih => simp [ih]; omega /-- 逐點為零則和為零。 -/ private theorem sum_map_zero {l : List Nat} {f : Nat → Nat} (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by induction l with \| nil => rfl \| cons y ys ih => simp only [List.map_cons, List.sum_cons]; rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))] /-- nodup 串列上單點指示函數的和為一。 -/ private theorem sum_ind_single (verts : List Nat) (hnd : verts.Nodup) {a : Nat} (ha : a ∈ verts) : (verts.map fun v => if a = v then 1 else 0).sum = 1 := by induction verts with \| nil => cases ha \| cons v verts ih => rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons] by_cases hv : v = a · subst hv; have h0 : (verts.map fun x => if v = x then 1 else 0).sum = 0 := by exact sum_map_zero (fun x hx => ite_eq_right (fun h : v = x => hnd.1 (h.symm.subst hx))) simp [h0] · have ha' : a ∈ verts := by cases List.mem_cons.mp ha with \| inl h => exact absurd h.symm hv \| inr h => exact h have hne : ¬ a = v := fun h => hv h.symm; simp [hne, ih hnd.2 ha'] /-- 兩相異點指示函數的和為二。 -/ private theorem sum_indicator (verts : List Nat) (hnd : verts.Nodup) {a b : Nat} (ha : a ∈ verts) (hb : b ∈ verts) (hab : a ≠ b) : (verts.map fun v => if a = v ∨ b = v then 1 else 0).sum = 2 := by have hmap : verts.map (fun v => if a = v ∨ b = v then 1 else 0) = verts.map fun v => (if a = v then 1 else 0) + (if b = v then 1 else 0) := by apply List.map_congr_left; intro v _ by_cases h1 : a = v · have h2 : ¬ b = v := fun h => hab (h1.trans h.symm); simp [h1, h2] · by_cases h2 : b = v <;> simp [h1, h2] rw [hmap, sum_map_add, sum_ind_single verts hnd ha, sum_ind_single verts hnd hb] /-- 握手定理的歸納核心。 -/ private theorem handshake_aux (verts : List Nat) (hnd : verts.Nodup) : ∀ edges : List (Nat × Nat), (∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts ∧ e.1 ≠ e.2) → (verts.map (countInc edges)).sum = 2 * edges.length := by intro edges induction edges with \| nil => intro _; simp [sum_map_zero (l := verts) (f := countInc ([] : List (Nat × Nat))) (fun v _ => rfl)] \| cons e edges ih => intro h; have he := h e List.mem_cons_self have hrest : ∀ e' ∈ edges, e'.1 ∈ verts ∧ e'.2 ∈ verts ∧ e'.1 ≠ e'.2 := fun e' he' => h e' (List.mem_cons_of_mem _ he') have hmap : verts.map (countInc (e :: edges)) = verts.map fun v => countInc edges v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by apply List.map_congr_left; intro v _; rw [countInc_cons] rw [hmap, sum_map_add, ih hrest, sum_indicator verts hnd he.1 he.2.1 he.2.2]; simp [List.length_cons]; omega /-- **握手定理**：所有頂點的度數和等於邊數的兩倍。 |
| `Graph.AdjOf` | 定義 | 邊串列上的相鄰關係（不要求是某圖的邊集）。 |
| `Graph.Connected` | 定義 | 邊串列擴大時可達性保持。 -/ theorem reach_mono {edges edges' : List (Nat × Nat)} (hsub : edges ⊆ edges') {u v : Nat} (h : Reach edges u v) : Reach edges' u v := by induction h with \| refl => exact Reach.refl _ \| step _ hadj ih => refine Reach.step ih ?_ cases hadj with \| inl h => exact Or.inl (hsub h) \| inr h => exact Or.inr (hsub h) /-- 可達性是傳遞的。 -/ theorem reach_trans {edges : List (Nat × Nat)} {u v w : Nat} (h1 : Reach edges u v) (h2 : Reach edges v w) : Reach edges u w := by induction h2 with \| refl => exact h1 \| step _ hadj ih => exact Reach.step ih hadj /-- 可達性是對稱的。 -/ theorem reach_symm {edges : List (Nat × Nat)} {u v : Nat} (h : Reach edges u v) : Reach edges v u := by induction h with \| refl => exact Reach.refl _ \| step _ hadj ih => exact reach_trans (Reach.step (Reach.refl _) hadj.symm) ih /-- 相鄰 ⇒ 可達。 -/ theorem reach_adj {edges : List (Nat × Nat)} {u v : Nat} (h : AdjOf edges u v) : Reach edges u v := Reach.step (Reach.refl u) h /-- 連通：非空，且任意兩頂點可達。 |
| `Graph.Acyclic` | 定義 | 無環：每條邊的兩端在拿掉該邊後不可達（即沒有包含該邊的環）。 |
| `Graph.Chain` | 定義 | 跡的相鄰條件：相鄰兩邊首尾相接。 |
| `Graph.IsTrail` | 定義 | 鏈的尾巴仍是鏈。 -/ theorem chain_cons {e : Nat × Nat} {L : List (Nat × Nat)} (h : Chain (e :: L)) : Chain L := by cases L with \| nil => trivial \| cons f rest => exact h.2 /-- 鏈的前兩邊首尾相接。 -/ theorem chain_head {e f : Nat × Nat} {L : List (Nat × Nat)} (h : Chain (e :: f :: L)) : e.2 = f.1 := h.1 /-- 跡：首尾相接的定向邊串列，每條邊的正規形都在圖中，起點為 `s`。 |
| `Graph.trailVerts` | 定義 | 跡經過的頂點（起點加上每條邊的終點）。 |
| `Graph.endOf` | 定義 | 跡的終點。 |
| `Graph.reach_to_mem_trail` | 定理 | 空跡的終點是起點。 -/ theorem endOf_nil (s : Nat) : endOf s [] = s := rfl theorem endOf_cons (s : Nat) (e : Nat × Nat) (L : List (Nat × Nat)) : endOf s (e :: L) = endOf e.2 L := by cases L with \| nil => rfl \| cons f rest => unfold endOf; rw [List.getLast?_cons_cons] cases h : (f :: rest).getLast? with \| none => simp at h \| some a => rfl /-- 正規形邊在串列中 ⇒ 相對於該串列相鄰。 -/ theorem adjOf_of_canon_mem {l : List (Nat × Nat)} {a b : Nat} (h : canon (a, b) ∈ l) : AdjOf l a b := by unfold canon at h by_cases hab : a ≤ b · rw [Nat.min_eq_left hab, Nat.max_eq_right hab] at h; exact Or.inl h · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at h exact Or.inr h /-- 正規形邊在圖中 ⇒ 兩端都是頂點。 -/ theorem mem_verts_of_canon_mem {G : Graph} {e : Nat × Nat} (h : canon e ∈ G.edges) : e.1 ∈ G.verts ∧ e.2 ∈ G.verts := by have hm := G.edge_mem _ h; unfold canon at hm by_cases hle : e.1 ≤ e.2 · rw [Nat.min_eq_left hle, Nat.max_eq_right hle] at hm; exact hm · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at hm exact ⟨hm.2, hm.1⟩ /-- 跡的起點可達終點。 -/ theorem reach_of_trail {G : Graph} {s : Nat} {L : List (Nat × Nat)} (h : IsTrail G s L) : Reach G.edges s (endOf s L) := by induction L generalizing s with \| nil => exact Reach.refl _ \| cons e rest ih => have he : canon e ∈ G.edges := h.2.1 e List.mem_cons_self; have hs : e.1 = s := h.2.2 e rfl have htrail : IsTrail G e.2 rest := ⟨chain_cons h.1, fun f hf => h.2.1 f (List.mem_cons_of_mem _ hf), fun f hf => by cases rest with \| nil => cases hf \| cons g rest' => simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; exact (chain_head h.1).symm⟩ rw [endOf_cons]; exact reach_trans (reach_adj (hs ▸ adjOf_of_canon_mem he)) (ih htrail) /-- 沿跡可達經過的每個頂點（避開一條不在跡中的邊）。 |
| `Graph.exists_max_le` | 定理 | 有界的自然數集合有最大元（古典邏輯）。 |
| `Graph.exists_maximal` | 定理 | 長度有界的非空述詞有最長的見證。 |
| `Graph.neighbor_unique_of_deg_one` | 定理 | 鏈中非首邊的首端點是前一邊的次端點。 -/ private theorem tail_fst_mem_map_snd : ∀ {L : List (Nat × Nat)}, Chain L → ∀ {f : Nat × Nat}, f ∈ L.tail → f.1 ∈ L.map Prod.snd := by intro L induction L with \| nil => intro _ f hf; cases hf \| cons e rest ih => intro hchain f hf cases rest with \| nil => cases hf \| cons g rest' => simp only [List.tail_cons, List.mem_cons] at hf cases hf with \| inl hf => subst hf; simp only [List.map_cons, List.mem_cons]; exact Or.inl (chain_head hchain).symm \| inr hf => have := ih (chain_cons hchain) hf; simp only [List.map_cons, List.mem_cons] at this ⊢; exact Or.inr this /-- 度數為 1 的頂點鄰居唯一。 |
| `Graph.exists_leaf` | 定理 | 連通無環、至少兩頂點的圖有葉子（度數 1 的頂點）： 取最長的無重複頂點跡，其起點的鄰居只能是跡的第二個頂點。 |
| `Graph.reach_erase_leaf` | 定理 | 可達相異頂點 ⇒ 有相關聯的邊。 -/ private theorem exists_incident_of_reach {l : List (Nat × Nat)} {u w : Nat} (h : Reach l u w) (hne : u ≠ w) : ∃ e ∈ l, e.1 = w ∨ e.2 = w := by cases h with \| refl => exact absurd rfl hne \| step _ hadj => cases hadj with \| inl h => exact ⟨_, h, Or.inr rfl⟩ \| inr h => exact ⟨_, h, Or.inl rfl⟩ /-- 拿掉葉子的唯一邊後，其餘頂點間的可達性不變。 |
| **`Graph.tree_edges`** | 定理 | **樹的邊數**：連通且無環的圖滿足 `\|E\| + 1 = \|V\|`。 |
| `Graph.countInc_trail_parity` | 定理 | 跡的尾巴仍是跡。 -/ theorem isTrail_cons_inv {G : Graph} {s : Nat} {e : Nat × Nat} {L : List (Nat × Nat)} (h : IsTrail G s (e :: L)) : e.1 = s ∧ IsTrail G e.2 L := ⟨h.2.2 e rfl, chain_cons h.1, fun f hf => h.2.1 f (List.mem_cons_of_mem _ hf), fun f hf => by cases L with \| nil => cases hf \| cons g rest => simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; exact (chain_head h.1).symm⟩ /-- 兩鏈拼接（接縫相接）仍是鏈。 -/ theorem chain_append {L M : List (Nat × Nat)} (hL : Chain L) (hM : Chain M) (hj : ∀ e f, L.getLast? = some e → M.head? = some f → e.2 = f.1) : Chain (L ++ M) := by induction L with \| nil => simpa using hM \| cons e rest ih => cases rest with \| nil => cases M with \| nil => trivial \| cons f M' => exact ⟨hj e f rfl rfl, hM⟩ \| cons g rest' => refine ⟨chain_head hL, ih (chain_cons hL) (fun a b ha hb => hj a b ?_ hb)⟩; rw [List.getLast?_cons_cons]; exact ha /-- 兩跡拼接仍是跡。 -/ theorem isTrail_append {G : Graph} {s : Nat} {L M : List (Nat × Nat)} (hL : IsTrail G s L) (hM : IsTrail G (endOf s L) M) : IsTrail G s (L ++ M) := by refine ⟨chain_append hL.1 hM.1 (fun e f he hf => ?_), fun g hg => by cases List.mem_append.mp hg with \| inl hg => exact hL.2.1 g hg \| inr hg => exact hM.2.1 g hg, fun g hg => by cases L with \| nil => simp only [List.nil_append] at hg ⊢; have := hM.2.2 g hg; rwa [endOf_nil] at this \| cons e rest => simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hg; subst hg; exact hL.2.2 e rfl⟩ have hhead : f.1 = endOf s L := hM.2.2 f hf; rw [hhead]; unfold endOf; rw [he] rfl /-- 拼接跡的終點由後段決定。 -/ theorem endOf_append {s t : Nat} {L M : List (Nat × Nat)} (hM : M ≠ []) : endOf s (L ++ M) = endOf t M := by unfold endOf; rw [List.getLast?_append] cases h : M.getLast? with \| none => rw [List.getLast?_eq_none_iff] at h; exact absurd h hM \| some e => rfl /-- 跡中與 `v` 相關聯的邊數奇偶性：內部頂點貢獻偶數，端點各貢獻 1。 |
| `Graph.exists_closed_trail` | 定理 | nodup 子串列的關聯數不超過原串列。 -/ theorem countInc_le_of_nodup_subset {l₁ l₂ : List (Nat × Nat)} (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) (v : Nat) : countInc l₁ v ≤ countInc l₂ v := (List.filter_sublist.nodup hnd).length_le_of_subset (fun e he => by rw [List.mem_filter] at he ⊢; exact ⟨hsub he.1, he.2⟩) /-- 排列不改變關聯數。 -/ theorem countInc_eq_of_perm {l₁ l₂ : List (Nat × Nat)} (h : l₁.Perm l₂) (v : Nat) : countInc l₁ v = countInc l₂ v := List.Perm.length_eq (List.Perm.filter _ h) /-- 相關聯的邊使關聯數為正。 -/ theorem countInc_pos_of_mem {l : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ l) {v : Nat} (hinc : e.1 = v ∨ e.2 = v) : 0 < countInc l v := List.length_pos_of_mem (by rw [List.mem_filter]; exact ⟨he, by simp [hinc]⟩) /-- 跡的終點在跡頂點串列中。 -/ theorem endOf_mem_trailVerts (s : Nat) : ∀ L : List (Nat × Nat), endOf s L ∈ trailVerts s L := by intro L induction L generalizing s with \| nil => simp [endOf, trailVerts] \| cons e rest ih => rw [endOf_cons]; have h := ih (s := e.2); simp only [trailVerts, List.map_cons, List.mem_cons] at h ⊢; exact Or.inr h /-- 跡頂點都是圖的頂點。 -/ theorem trailVerts_subset_verts {G : Graph} {s : Nat} {L : List (Nat × Nat)} (h : IsTrail G s L) (hs : s ∈ G.verts) : trailVerts s L ⊆ G.verts := by intro z hz; simp only [trailVerts, List.mem_cons] at hz cases hz with \| inl hz => rwa [hz] \| inr hz => rw [List.mem_map] at hz; obtain ⟨f, hf, rfl⟩ := hz; exact (mem_verts_of_canon_mem (h.2.1 f hf)).2 /-- 單邊跡。 -/ theorem isTrail_single {G : Graph} {s w : Nat} (h : G.Adj s w) : IsTrail G s [(s, w)] := ⟨trivial, fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact G.canon_mem_of_adj h, fun f hf => by simp at hf; subst hf; rfl⟩ /-- 相關聯的邊給出相鄰頂點。 -/ theorem adj_of_incident {G : Graph} {e : Nat × Nat} (he : e ∈ G.edges) {s : Nat} (hinc : e.1 = s ∨ e.2 = s) : G.Adj s (if e.1 = s then e.2 else e.1) := by cases hinc with \| inl h1 => simp only [h1, ite_true]; have he' : (e.1, e.2) ∈ G.edges := he; rw [h1] at he'; exact Or.inl he' \| inr h2 => have hne : e.1 ≠ s := by have := G.edge_lt _ he; omega simp only [hne, ite_false]; have he' : (e.1, e.2) ∈ G.edges := he; rw [h2] at he'; exact Or.inr he' /-- 全偶度圖中，從 `s` 出發的最長跡必是閉跡（Hierholzer 的關鍵一步）。 |
| `Graph.IsEulerCircuit` | 定義 | Euler 迴路：閉跡，且每條邊恰好用一次。 |
| **`Graph.euler_even`** | 定理 | **Euler 迴路 ⇒ 度數全偶**（逆方向）。 |
| **`Graph.euler_connected`** | 定理 | **Euler 迴路 ⇒ 有邊的頂點彼此可達**（逆方向的連通性）。 |
| `Graph.exists_unused_incident` | 定理 | nodup 子串列同長 ⇒ 排列。 -/ private theorem perm_of_nodup_subset_length {l₁ l₂ : List (Nat × Nat)} (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) (hlen : l₁.length = l₂.length) : l₁.Perm l₂ := by induction l₁ generalizing l₂ with \| nil => cases l₂ with \| nil => exact List.Perm.nil \| cons a rest => simp at hlen \| cons a rest ih => rw [List.nodup_cons] at hnd; have ha : a ∈ l₂ := hsub List.mem_cons_self; have hperm := List.perm_cons_erase ha have hsub' : rest ⊆ l₂.erase a := fun x hx => (List.mem_erase_of_ne (a := x) (b := a) (fun h => hnd.1 (h ▸ hx))).mpr (hsub (List.mem_cons_of_mem _ hx)) have hlen' : rest.length = (l₂.erase a).length := by rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at hlen; have := List.length_pos_of_mem ha; omega exact (List.Perm.cons a (ih hnd.2 hsub' hlen')).trans hperm.symm /-- 關聯數對 filter 分割的加法性。 -/ private theorem countInc_filter_partition (l : List (Nat × Nat)) (q : Nat × Nat → Bool) (v : Nat) : countInc l v = countInc (l.filter q) v + countInc (l.filter fun e => !q e) v := by induction l with \| nil => rfl \| cons e rest ih => rw [countInc_cons, ih] by_cases hq : q e = true <;> simp [hq, countInc_cons] <;> omega /-- 鏈的兩段與接縫。 -/ private theorem chain_append_inv {L M : List (Nat × Nat)} (h : Chain (L ++ M)) : Chain L ∧ Chain M ∧ ∀ e f, L.getLast? = some e → M.head? = some f → e.2 = f.1 := by induction L with \| nil => exact ⟨trivial, by simpa using h, fun e f he => by cases he⟩ \| cons e rest ih => cases rest with \| nil => cases M with \| nil => exact ⟨trivial, trivial, fun a b ha hb => by cases hb⟩ \| cons f M' => exact ⟨trivial, h.2, fun a b ha hb => by simp at ha hb; subst ha; subst hb; exact h.1⟩ \| cons g rest' => obtain ⟨h1, h2, h3⟩ := ih (chain_cons h); refine ⟨⟨chain_head h, h1⟩, h2, fun a b ha hb => h3 a b ?_ hb⟩; rwa [List.getLast?_cons_cons] at ha /-- 未用邊的相關聯頂點可取在閉跡上（沿可達路徑走，首次離開跡的邊即是）。 |
| `Graph.countInc_filter_even` | 定理 | 拿掉閉跡用過的邊後，剩餘邊串列的關聯數仍全偶。 |
| `Graph.exists_maximal_closed_trail` | 定理 | 全偶度且有邊的圖存在最長的閉跡。 |
| **`Graph.euler_of_even_connected`** | 定理 | **Euler 迴路判準（充分性）**：連通且度數全偶 ⇒ 存在 Euler 迴路。 取最長的閉跡；若有未用邊，剩餘圖仍全偶度，其閉跡拼接進去得到更長的閉跡，矛盾。 |

---

## 59. Minilib.HallRamsey

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`length_eq_of_nodup_mem`** | 定理 | **無重複且元素相同 ⇒ 長度相同**（有限集合基數良定義）。 |
| **`length_lt_of_nodup_subset`** | 定理 | **真子集基數嚴格較小**：無重複的 `l ⊆ m` 且 `m` 有元素不在 `l` 中 ⇒ `\|l\| < \|m\|`。 |
| **`nodup_append_of_disjoint`** | 定理 | **不交的無重複串列接起來仍無重複**。 |
| **`nodup_map_on`** | 定理 | **在串列上單射的函數保持無重複性**。 |
| **`length_filter_add`** | 定理 | **filter 兩半長度相加**：`(filter p l).length + (filter (¬p) l).length = l.length`。 |
| `insertNew` | 定義 | 把 `x` 插入串列（已存在則不變）：去重聯集的基本步驟。 |
| `mem_insertNew` | 定理 | `insertNew` 的成員刻畫。 |
| `nodup_insertNew` | 定理 | `insertNew` 保持無重複性。 |
| `mem_foldr_insertNew` | 定理 | 逐一 `insertNew` 的成員刻畫。 |
| `nodup_foldr_insertNew` | 定理 | 逐一 `insertNew` 保持無重複性。 |
| **`unionOf`** | 定義 | **集合族的聯集**（去重後以 `List Nat` 表示）。 |
| `mem_unionOf` | 定理 | 聯集的成員刻畫：`x ∈ ⋃_{i∈I} A i ↔ ∃ i ∈ I, x ∈ A i`。 |
| `nodup_unionOf` | 定理 | 聯集無重複。 |
| **`cardUnion`** | 定義 | **聯集的基數**。 |
| **`cardUnion_filter_not_mem`** | 定理 | **刪去一個子族的聯集**：把 `⋃_{J} A` 從每個 `A i` 中刪去後， `L` 的聯集基數加上 `\|⋃_{J} A\|` 等於 `\|⋃_{J∪L} A\|`。 |
| **`cardUnion_le_filter_ne_add_one`** | 定理 | **從每個集合刪去一個元素，聯集基數至多減一**。 |
| `HallCond` | 定義 | Hall 條件：每個子族的聯集基數不小於子族大小。 |
| **`hall_tight_case`** | 定理 | **Hall 證明的緊子族情形**：存在非空真緊子族 `J` （`\|⋃_J A\| = \|J\|`）時，`J` 與其餘索引分別用歸納假設， 其餘集合先刪去 `⋃_J A` 以保證代表相異。 |
| **`hall_slack_case`** | 定理 | **Hall 證明的無緊子族情形**：每個非空真子族都有餘裕時， 取 `x ∈ A a`，從其餘集合刪去 `x` 後用歸納假設。 |
| **`hall_aux`** | 定理 | **Hall 婚配定理**（對 `\|I\|` 歸納的輔助形式）： Hall 條件成立 ⇒ 存在相異代表系。 |
| **`hall`** | 定理 | **Hall 婚配定理**：有限集合族 `A`（索引串列 `I`）滿足 Hall 條件 （每個子族 `J` 有 `\|J\| ≤ \|⋃_{i∈J} A i\|`）⇒ 存在相異代表系： 單射選擇函數 `f` 使每個 `f i ∈ A i`。 |
| **`hall_necessary`** | 定理 | **Hall 條件的必要性**：相異代表系存在 ⇒ Hall 條件成立。 |
| **`hall_fin`** | 定理 | **Hall 定理（`Fin n` 版）**：`n` 個有限集合滿足 Hall 條件 ⇒ 存在單射選擇函數 `f : Fin n → Nat`，`f i ∈ A i`。 |
| `MonoTriangle` | 定義 | 單色三角形：三個相異頂點，兩兩邊同色（`true` 紅、`false` 藍）。 |
| `decidableMonoTriangle` | 實例 | 單色三角形是可判定的（供 `K₅` 有限檢查）。 |
| `exists_three_of_length_ge` | 定理 | 無重複串列長度 ≥ 3 ⇒ 有三個相異元素。 |
| **`exists_mono_of_same_color`** | 定理 | **鴿籠步驟**：若 `x y z` 與 0 號頂點的邊同色，則 `{0, x, y, z}` 中必有單色三角形。 |
| **`ramsey33_upper`** | 定理 | **Ramsey 上界 `R(3,3) ≤ 6`**：`K₆` 的任一紅藍邊著色 （甚至不要求對稱）都含單色三角形。 |
| **`cycleColor`** | 定義 | **`K₅` 的 5-循環著色**：循環相鄰（差 `±1 mod 5`）為紅， 其餘（差 `±2 mod 5`，亦成 5-循環）為藍。 |
| `cycleColor_symm` | 定理 | 5-循環著色在 `K₅` 上對稱。 |
| **`cycleColor_no_mono`** | 定理 | **`K₅` 5-循環著色無單色三角形**（有限檢查）。 |
| **`ramsey33`** | 定理 | **Ramsey 數 `R(3,3) = 6`**：`K₆` 任一紅藍著色含單色三角形， 而 `K₅` 有對稱著色不含單色三角形。 |

---

## 60. Minilib.Matrix

### 對 `Fin n` 的有限和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.sumFin` | 定義 | `Σ_{i : Fin n} f i`。 |
| `Matrix.sumFin_add` | 定理 |  |
| `Matrix.mul_sumFin` | 定理 |  |
| `Matrix.sumFin_mul` | 定理 |  |
| `Matrix.sumFin_congr` | 定理 |  |
| `Matrix.sumFin_zero` | 定理 |  |
| **`Matrix.sumFin_comm`** | 定理 | **交換求和順序**：`Σᵢ Σⱼ f i j = Σⱼ Σᵢ f i j`。 |
| **`Matrix.sumFin_ite`** | 定理 | **指示和**：`Σ_k (if i = k then x k else 0) = x i`。 |

### 矩陣與其運算

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.Mat` | 定義 | `n×n` 矩陣：`A i j` 是第 `i` 列第 `j` 行。 |
| `Matrix.ext` | 定理 | 外延性：所有元素相等則矩陣相等。 |
| `Matrix.add` | 定義 | 加法。 |
| `Matrix.mul` | 定義 | 乘法：`(AB)ᵢⱼ = Σₖ Aᵢₖ Bₖⱼ`。 |
| `Matrix.one` | 定義 | 單位矩陣。 |
| `Matrix.smul` | 定義 | 純量倍。 |
| `Matrix.transpose` | 定義 | 轉置。 |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `Matrix.add_apply` | 定理 |  |
| `Matrix.mul_apply` | 定理 |  |

### 矩陣代數的定律

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.mul_assoc`** | 定理 | **乘法結合律** `(AB)C = A(BC)`（關鍵是交換求和順序）。 |
| `Matrix.mul_add` | 定理 | 左分配律 `A(B + C) = AB + AC`。 |
| `Matrix.add_mul` | 定理 | 右分配律 `(A + B)C = AC + BC`。 |
| `Matrix.add_comm` | 定理 | 加法交換律。 |
| **`Matrix.one_mul`** | 定理 | **`IA = A`**。 |
| **`Matrix.mul_one`** | 定理 | **`AI = A`**。 |
| `Matrix.transpose_transpose` | 定理 | 轉置兩次回到原矩陣。 |
| **`Matrix.transpose_mul`** | 定理 | **`(AB)ᵀ = BᵀAᵀ`**。 |
| `Matrix.smul_mul` | 定理 | 純量倍與乘法交換：`(cA)B = c(AB)`。 |
| `Matrix.mul_smul` | 定理 | 純量倍與乘法交換：`A(cB) = c(AB)`。 |
| `Matrix.smul_smul` | 定理 | `c(dA) = (cd)A`。 |
| `Matrix.one_smul` | 定理 | `1·A = A`。 |

### 跡

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.trace` | 定義 | 跡：對角線元素和。 |
| `Matrix.trace_add` | 定理 |  |
| `Matrix.trace_smul` | 定理 |  |
| `Matrix.trace_transpose` | 定理 |  |
| **`Matrix.trace_mul_comm`** | 定理 | **`tr(AB) = tr(BA)`**（交換求和順序）。 |

### 小維度行列式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.sumFin_two` | 定理 |  |
| `Matrix.sumFin_three` | 定理 |  |
| `Matrix.fin2_cases` | 定理 |  |
| `Matrix.det2` | 定義 | 2×2 行列式 `ad − bc`。 |
| **`Matrix.det2_mul`** | 定理 | **2×2 行列式乘法性**：`det(AB) = det A · det B`。 |
| `Matrix.det2_one` | 定理 | `det I = 1`。 |
| `Matrix.adj2` | 定義 | 2×2 伴隨矩陣 `[[d, −b], [−c, a]]`。 |
| **`Matrix.mul_adj2`** | 定理 | **伴隨矩陣公式**：`A · adj(A) = det(A) · I`。 |
| **`Matrix.cayley_hamilton2`** | 定理 | **2×2 Cayley–Hamilton 定理**：`A² + det(A)·I = tr(A)·A`（即 `A² − tr(A)A + det(A)I = 0`）。 |
| `Matrix.det3` | 定義 | 3×3 行列式（Sarrus 公式）。 |
| **`Matrix.det3_transpose`** | 定理 | **`det Aᵀ = det A`**（3×3）。 |
| `Matrix.det2_transpose` | 定理 | `det Aᵀ = det A`（2×2）。 |

### 3×3 行列式的乘法性：多線性＋交錯性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.detRows` | 定義 | 以三個列向量 `u, v, w` 表示的 3×3 行列式（`det3 A = detRows (A 0) (A 1) (A 2)`）。 |
| `Matrix.det3_eq_detRows` | 定理 |  |
| `Matrix.lc3` | 定義 | 三個列向量的線性組合 `a·x + b·y + c·z`。 |
| **`Matrix.detRows_lc_left`** | 定理 | **多線性**（第一列）：把三個 2×2 子式當成常數，只剩一次式。 |
| **`Matrix.detRows_self_left`** | 定理 | **交錯性**：兩列相同 ⇒ 行列式為 0。 |
| `Matrix.detRows_self_right` | 定理 |  |
| `Matrix.detRows_self_outer` | 定理 |  |
| `Matrix.detRows_swap_left` | 定理 | 交換兩列變號。 |
| `Matrix.detRows_swap_right` | 定理 |  |
| **`Matrix.detRows_lc_mid`** | 定理 | **多線性**（第二列）：交換到第一列再換回來。 |
| **`Matrix.detRows_lc_right`** | 定理 | **多線性**（第三列）。 |
| `Matrix.mul_row` | 定理 | `AB` 的第 `i` 列是 `B` 各列以 `A` 的第 `i` 列為係數的線性組合。 |
| **`Matrix.det3_mul`** | 定理 | **3×3 行列式乘法性**：`det(AB) = det A · det B`。 v1.2 起直接展開（約 288 項）交給 `grind`；結構化的證法（多線性展開成 27 項、 兩列相同的 21 項為 0）見上方的 `detRows` 引理，一般 `n` 的版本見 `Det`。 |
| **`Matrix.mul_inv2`** | 定理 | **2×2 反矩陣**（域上）：`det A ≠ 0` ⇒ `A · (det A)⁻¹·adj(A) = I`。 |
| `Matrix.cramer2` | 定理 | 2×2 Cramer：`ax + by = e`、`cx + dy = f`、`D = ad − bc ≠ 0` ⇒ `x = (ed − bf)/D`、`y = (af − ec)/D` 是解。 |
| `Matrix.cramer2_unique` | 定理 | 解唯一：`ax + by = e`、`cx + dy = f` ⇒ `x·D = ed − bf`、`y·D = af − ec`。 |

---

## 61. Minilib.Det

### 由第一項拆開的和與積

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.sumFin_succ` | 定理 | 由第一項拆開：`Σ_{j : Fin (n+1)} f j = f 0 + Σ_{j : Fin n} f (j + 1)`。 |
| `Matrix.prodFin` | 定義 | `Π_{i : Fin n} f i`（由第一項遞迴）。 |

### 定義

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.skip` | 定義 | 跳過第 `j` 行的編號：`k < j` 時是 `k`，否則是 `k + 1`（Mathlib 的 `Fin.succAbove`）。 |
| `Matrix.minor` | 定義 | 刪去第 0 列與第 `j` 行的子式。 |
| **`Matrix.det`** | 定義 | **行列式**：沿第一列 Laplace 展開。 |
| `Matrix.updateRow` | 定義 | 把第 `r` 列換成 `u`。 |

### 每一列都線性

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.det_update_row`** | 定理 | **行列式對每一列線性**：`det(…, c·u + v, …) = c·det(…, u, …) + det(…, v, …)`。 |
| **`Matrix.det_zero_row`** | 定理 | **有一列為零 ⇒ 行列式為零**。 |

### 三角矩陣

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.det_lower_triangular`** | 定理 | **下三角矩陣的行列式是對角線的乘積**。 |
| `Matrix.prodFin_one` | 定理 |  |
| **`Matrix.det_one`** | 定理 | **`det I = 1`**。 |

### 與小維度公式一致

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.npow_neg_one_zero` | 定理 |  |
| `Matrix.npow_neg_one_one` | 定理 |  |
| `Matrix.npow_neg_one_two` | 定理 |  |
| `Matrix.det_two` | 定理 |  |

### 第一行為零、上三角、列的縮放

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.det_first_col_zero`** | 定理 | **第一行（第 0 行）全為零 ⇒ 行列式為零**。 |
| **`Matrix.det_upper_triangular`** | 定理 | **上三角矩陣的行列式是對角線的乘積**。 |
| **`Matrix.det_scale_row`** | 定理 | **某一列乘上 `c`，行列式也乘上 `c`**。 |
| `Matrix.det_three` | 定理 |  |

### 交錯性的準備：符號、跳號、和的配對

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.npow_neg_one_succ` | 定理 |  |
| `Matrix.npow_neg_one_add` | 定理 |  |
| `Matrix.skip_val` | 定理 |  |
| `Matrix.skip_ne` | 定理 |  |
| `Matrix.unskip` | 定義 | `skip` 的反函數（`l ≠ j` 時）：`l < j` 時是 `l`，否則是 `l − 1`。 |
| `Matrix.unskip_val` | 定理 |  |
| `Matrix.unskip_skip` | 定理 |  |
| `Matrix.skip_skip_unskip` | 定理 | 刪去兩行的順序無關：`skip j ∘ skip (unskip j l) = skip l ∘ skip (unskip l j)`（`j ≠ l`）。 |
| `Matrix.sumFin_skip` | 定理 | `Σ_l G l = G j + Σ_k G (skip j k)`。 |
| **`Matrix.sumFin_sumFin_antisymm`** | 定理 | **配對消去**：`F` 反對稱且對角線為零 ⇒ `Σⱼ Σₗ F j l = 0`（不需要 `2 ≠ 0`）。 |

### 前兩列相同 ⇒ 行列式為零

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.minor_minor_unskip` | 定理 | 連刪兩行（兩種順序）得到同一個子式。 |
| `Matrix.sign_unskip` | 定理 | 兩次展開的符號反對稱：`(−1)^{j + j'} = −(−1)^{l + l'}`（`j' = unskip j l`、`l' = unskip l j`）。 |
| **`Matrix.det_eq_zero_of_row01`** | 定理 | **前兩列相同 ⇒ 行列式為零**：沿第 0、1 列展開兩次成雙重和 `Σⱼ Σₗ F j l`， 其中 `F j l = ±A₀ⱼ A₀ₗ·det(刪去第 0、1 列與第 j、l 行)`；`F` 反對稱，配對消去。 |

### 交換兩列

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.swapRows` | 定義 | 交換第 `p`、`q` 列。 |
| `Matrix.updateRow_comm` | 定理 |  |
| `Matrix.det_update_row_add` | 定理 | 某列換成兩向量之和，行列式相加（`det_update_row` 取 `c = 1`）。 |
| **`Matrix.det_swapRows_of_alt`** | 定理 | **交錯 ⇒ 交換兩列變號**（只用多線性）：`0 = D(u+v, u+v) = D(u,v) + D(v,u)`。 |
| `Matrix.minor_rows_eq` | 定理 | 第 `i + 1`、`j + 1` 列相同 ⇒ 每個子式的第 `i`、`j` 列相同。 |
| `Matrix.minor_swapRows` | 定理 | 交換第 `p + 1`、`q + 1` 列，子式也交換第 `p`、`q` 列。 |
| `Matrix.neg_sumFin` | 定理 |  |
| `Matrix.det_swapRows_succ` | 定理 | 交換第 `p + 1`、`q + 1` 列（第 0 列不動）：若較小的行列式交錯，則變號。 |

### 交錯性

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.det_eq_zero_of_rows_eq`** | 定理 | **兩列相同 ⇒ 行列式為零**（一般 `n`，任意交換環）。 對 `n` 歸納：兩列都不是第 0 列時，每個子式都有兩列相同； 其中一列是第 0 列時，先把另一列換到第 1 列（變號），再用 `det_eq_zero_of_row01`。 |
| **`Matrix.det_swapRows`** | 定理 | **交換兩列，行列式變號**。 |
| **`Matrix.det_add_mul_row`** | 定理 | **把某列的 `c` 倍加到另一列，行列式不變**（列運算）。 |

---

## 62. Minilib.DetMul

### 多線性、交錯的函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.Multilinear` | 定義 | `D` 對每一列都線性。 |
| `Matrix.Alternating` | 定義 | `D` 交錯：兩列相同就是 0。 |
| `Matrix.updateRow_self` | 定理 |  |
| `Matrix.updateRow_same` | 定理 |  |
| `Matrix.updateRow_ne` | 定理 |  |
| `Matrix.Multilinear.add` | 定理 |  |
| `Matrix.Multilinear.zero` | 定理 |  |
| `Matrix.Multilinear.smul` | 定理 |  |
| `Matrix.Multilinear.sum` | 定理 | 某列是 `Σⱼ cⱼ uⱼ` ⇒ `D` 是 `Σⱼ cⱼ D(…uⱼ…)`。 |
| `Matrix.Multilinear.add_mul_row` | 定理 | 列運算：把第 `q` 列的 `c` 倍加到第 `p` 列，`D` 不變。 |
| `Matrix.Multilinear.swap` | 定理 | 交錯 ⇒ 交換兩列變號。 |

### 展開第 0 列、清掉一行

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.row_eq_sum` | 定理 | 列向量依標準基底展開：`v = Σⱼ vⱼ eⱼ`。 |
| `Matrix.Multilinear.clear_rows` | 定理 | 把第 0 列的倍數加到其餘各列（係數 `a i`，`a 0 = 0`），`D` 不變。 |

### 子式的嵌回與置換矩陣

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.skip_unskip` | 定理 |  |
| `Matrix.liftRow` | 定義 | 把長度 `n + 1` 的列向量嵌回長度 `n + 2`：第 `j` 個分量填 0。 |
| `Matrix.consRow` | 定義 | 第 0 列是 `e`、其餘各列是 `N i` 的矩陣。 |
| `Matrix.consRow_updateRow` | 定理 |  |
| `Matrix.multilinear_lift` | 定理 | `G N = D(eⱼ; 嵌回的 N)` 仍是多線性、交錯的。 |
| `Matrix.alternating_lift` | 定理 |  |
| `Matrix.moveRow` | 定義 | 置換矩陣：第 0 列是 `eⱼ`，第 `i + 1` 列是 `e_{skip j i}`（把第 `j` 列移到最上面）。 |
| **`Matrix.Multilinear.moveRow_eq`** | 定理 | **`D(moveRow j) = (−1)ʲ D(I)`**：`moveRow (k + 1)` 交換第 0、`k + 1` 列就是 `moveRow k`。 |

### 唯一性與乘法性

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.eq_det_mul_one`** | 定理 | **多線性交錯函數由 `D(I)` 決定**：`D A = det A · D(I)`。對 `n` 歸納：把第 0 列依標準基底展開， 第 0 列為 `eⱼ` 時用列運算清掉第 `j` 行，剩下的是子式 `M₀ⱼ` 的多線性交錯函數（歸納假設）， 其值在 `I` 處是 `D(moveRow j) = (−1)ʲ D(I)`。 |
| `Matrix.mul_row_eq` | 定理 | 列向量乘矩陣：`(vB)ₖ = Σₗ vₗ Bₗₖ`。 |
| **`Matrix.det_mul`** | 定理 | **行列式乘法性** `det(AB) = det A · det B`（一般 `n`，任意交換環）。 `A ↦ det(AB)` 對 `A` 的列多線性且交錯，所以等於 `det A · det(IB)`。 |

---

## 63. Minilib.Adjugate

### 把一列移到最上面

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.rowsUp` | 定義 | 第 `i` 列移到最上面，其餘列依原順序排在後面。 |
| `Matrix.moveRow_eq_rowsUp` | 定理 |  |
| **`Matrix.Multilinear.rowsUp_eq`** | 定理 | **`D(rowsUp i A) = (−1)ⁱ D(A)`**：`rowsUp (k + 1) A` 交換第 0、`k + 1` 列就是 `rowsUp k A`。 |
| `Matrix.npow_neg_one_mul_self` | 定理 |  |

### 沿任意一列展開

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.minorRC` | 定義 | 刪去第 `i` 列與第 `j` 行的子式。 |
| `Matrix.det_multilinear` | 定理 |  |
| `Matrix.det_alternating` | 定理 |  |
| `Matrix.det_updateRow_one` | 定理 | 第 `i` 列是 `eⱼ` 時：`det = (−1)^{i+j} det(Mᵢⱼ)`。 |
| **`Matrix.det_laplace_row`** | 定理 | **沿第 `i` 列的 Laplace 展開**：`det A = Σⱼ (−1)^{i+j} Aᵢⱼ det(Mᵢⱼ)`。 |

### 伴隨矩陣

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.adj`** | 定義 | **伴隨矩陣**：`adj A i j = (−1)^{i+j} det(Mⱼᵢ)`（餘因子矩陣的轉置）。 |
| **`Matrix.mul_adj`** | 定理 | **`A · adj A = det A · I`**。 |

### 域上的反矩陣

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.mul_inv`** | 定理 | **`det A ≠ 0` ⇒ 右反矩陣**：`A · ((det A)⁻¹ adj A) = I`。 |
| `Matrix.det_mul_eq_one` | 定理 | 有右反矩陣 ⇒ `det A · det B = 1`，所以 `det A ≠ 0`（任意交換環上 `det A` 是單位）。 |
| **`Matrix.exists_right_inv_iff`** | 定理 | **可逆 ⇔ 行列式非零**（域上，右反矩陣的形式）。 |

---

## 64. Minilib.Transpose

### 行的運算

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.updateCol` | 定義 | 把第 `c` 行換成 `u`。 |
| `Matrix.swapCols` | 定義 | 交換第 `p`、`q` 行。 |
| `Matrix.minor_updateCol_same` | 定理 |  |
| `Matrix.minor_updateCol` | 定理 |  |
| **`Matrix.det_updateCol`** | 定理 | **行列式對每一行線性**（沿第 0 列展開，對 `n` 歸納）。 |
| `Matrix.sumFin_split2` | 定理 | 拆出兩項：`Σ t = t p + t q + Σ（其餘）`。 |
| `Matrix.skip_skip_ne` | 定理 |  |
| `Matrix.unskip_adj` | 定理 | 刪去 `k ∉ {p, p + 1}` 之後，相鄰的兩行仍相鄰。 |
| **`Matrix.det_eq_zero_of_adj_cols`** | 定理 | **相鄰兩行相同 ⇒ 行列式為零**（對 `n` 歸納；第 `p`、`p + 1` 兩項相消）。 |
| **`Matrix.det_swapCols_adj`** | 定理 | **交換相鄰兩行，行列式變號**。 |
| `Matrix.det_eq_zero_of_cols_lt` | 定理 | 兩行相同（`q = p + d + 1`）⇒ 0：把第 `q` 行與左邊相鄰的行交換，`d` 減一。 |
| **`Matrix.det_eq_zero_of_cols_eq`** | 定理 | **兩行相同 ⇒ 行列式為零**。 |

### 轉置不變

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.transpose_updateRow` | 定理 |  |
| `Matrix.transpose_one` | 定理 |  |
| **`Matrix.det_transpose`** | 定理 | **`det Aᵀ = det A`**：`A ↦ det Aᵀ` 對 `A` 的列（`Aᵀ` 的行）多線性且交錯，由唯一性等於 `det A · det Iᵀ`。 |
| **`Matrix.det_swapCols`** | 定理 | **交換兩行，行列式變號**（任意兩行）。 |

### 沿行展開與 `adj A · A`

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Matrix.det_laplace_col`** | 定理 | **沿第 `j` 行的 Laplace 展開**：`det A = Σᵢ (−1)^{i+j} Aᵢⱼ det(Mᵢⱼ)`。 |
| `Matrix.adj_transpose` | 定理 |  |
| **`Matrix.adj_mul`** | 定理 | **`adj A · A = det A · I`**（取轉置化成 `Aᵀ · adj Aᵀ`）。 |
| **`Matrix.mul_eq_one_comm`** | 定理 | 域上：**右反矩陣也是左反矩陣**（`AB = I ⇒ BA = I`）。 |

---

## 65. Minilib.CayleyHamilton

### 矩陣環（非交換）與冪

| 名稱 | 種類 | 說明 |
|---|---|---|
| `—` | 實例 | 零矩陣。 |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `Matrix.matRing` | 實例 | `(n + 1)×(n + 1)` 矩陣構成（非交換）環。 |
| `Matrix.rsum` | 定義 | 環上的有限和（`Binomial.sumRange` 需要交換環）。 |
| **`Matrix.telescope`** | 定理 | **伸縮和**：`Bp k = A·B k + c k`、`Bp 0 = 0`、`Bp (k + 1) = B k` ⇒ `Σ_{k ≤ N} Aᵏ c k + A^{N+1} B N = 0`。 |

### 特徵多項式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.charMat` | 定義 | 特徵矩陣 `tI − A`（係數在冪級數環 `PS R`）。 |
| **`Matrix.charPoly`** | 定義 | **特徵多項式** `χ_A(t) = det(tI − A)`；`charPoly A k` 是 `tᵏ` 的係數。 |
| `Matrix.PS_sumFin_apply` | 定理 | 係數取在 `sumFin` 裡面。 |
| `Matrix.charMat_mul_apply` | 定理 | `((tI − A)ᵢₗ · P)ₖ = [i = l] P_{k−1} − Aᵢₗ Pₖ`。 |
| `Matrix.adjCoeff` | 定義 | 伴隨矩陣 `adj(tI − A)` 的第 `k` 個係數矩陣 `B_k`。 |
| **`Matrix.adjCoeff_rec`** | 定理 | **逐係數比較** `(tI − A)·adj(tI − A) = χ·I`：`B_{k−1} = A·B_k + c_k I`（`B_{−1} = 0`）。 |

### 次數上界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.degLe_sumFin` | 定理 |  |
| `Matrix.degLe_sign` | 定理 |  |
| `Matrix.degLe_det` | 定理 | 各元素次數 `≤ 1` ⇒ `m×m` 行列式次數 `≤ m`。 |
| `Matrix.degLe_charMat` | 定理 |  |
| `Matrix.degLe_charPoly` | 定理 | 特徵多項式的次數 `≤ n`。 |
| `Matrix.adjCoeff_eq_zero` | 定理 | `adj(tI − A)` 的次數 `≤ n`（`(n + 1)×(n + 1)`），所以 `k > n` 時 `B_k = 0`。 |

### Cayley–Hamilton

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.aeval` | 定義 | 以 `c` 為係數的多項式在矩陣 `A` 的值 `Σ_{k<N} c_k Aᵏ`。 |
| **`Matrix.cayley_hamilton`** | 定理 | **Cayley–Hamilton 定理**：`χ_A(A) = 0`（一般 `n`，任意交換環）。 `χ_A` 的次數 `≤ n + 1`，所以 `aeval (charPoly A) A (n + 2)` 就是整個 `χ_A(A)`。 |

---

## 66. Minilib.CharPoly

| 名稱 | 種類 | 說明 |
|---|---|---|
| `PS.npow_add_R` | 定理 |  |
| `PS.sumRange_neg_R` | 定理 |  |
| `PS.ev` | 定義 | 截斷求值 `ev N f x = Σ_{k<N} f_k xᵏ`。 |
| `PS.ev_add` | 定理 |  |
| `PS.ev_neg` | 定理 |  |
| `PS.ev_C` | 定理 |  |
| `PS.ev_T` | 定理 |  |
| **`PS.ev_mul`** | 定理 | **求值是乘法的**（次數和 `< N`）。 |
| `PS.ev_zero` | 定理 |  |
| `Matrix.ev_sumFin` | 定理 |  |
| `Matrix.ev_sign` | 定理 |  |
| **`Matrix.ev_det`** | 定理 | **求值與行列式交換**（元素次數 `≤ 1`、`m < N`）。 |
| `Matrix.ev_charMat` | 定理 |  |
| **`Matrix.ev_charPoly`** | 定理 | **`χ_A(λ) = det(λI − A)`**。 |

### 首一

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.degLe_det_row` | 定理 | 元素次數 `≤ 1`、某一列次數 `≤ 0` ⇒ 行列式次數 `≤ m − 1`。 |
| **`Matrix.charPoly_monic`** | 定理 | **特徵多項式是首一的**：`tⁿ` 的係數為 1。 |

---

## 67. Minilib.GaussElim

### 向量、列、方程組

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussElim.vadd` | 定義 | 逐點加法。 |
| `GaussElim.vsmul` | 定義 | 逐點純量倍。 |
| `GaussElim.vzero` | 定義 | 零向量。 |
| `GaussElim.dot` | 定義 | 內積 `Σⱼ aⱼ xⱼ`（用 `Matrix.sumFin`）。 |
| `GaussElim.Row` | 定義 | 一列方程：係數向量與右端項。 |
| `GaussElim.Sys` | 定義 | 矩形方程組：列的串列（列數任意，未知數 `n` 個）。 |
| `GaussElim.Sol` | 定義 | `x` 是方程組的解：每列 `dot a x = b`。 |
| `GaussElim.HomSol` | 定義 | `x` 是齊次解：每列 `dot a x = 0`。 |

### `sumFin` 的首項分解與 `dot` 的線性

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GaussElim.sumFin_head`** | 定理 | **首項分解**：`Σ_{i : Fin (n+1)} f i = f 0 + Σ_{i : Fin n} f (i+1)`。 |
| `GaussElim.vtail` | 定義 | 向量尾部：去掉第 0 個分量。 |
| `GaussElim.consVec` | 定義 | 向量頭部接尾部（core 沒有 `Fin.cons`，自行定義）。 |
| `GaussElim.consVec_zero` | 定理 |  |
| `GaussElim.consVec_succ` | 定理 |  |
| `GaussElim.consVec_ext` | 定理 | 向量由頭部與尾部決定。 |
| `GaussElim.consVec_self` | 定理 | `x = consVec (x 0) (vtail x)`。 |
| **`GaussElim.dot_cons`** | 定理 | **`dot` 的首項分解**：`dot a x = a₀x₀ + dot (tail a) (tail x)`。 |
| `GaussElim.dot_vadd` | 定理 | `dot` 對右邊參數可加。 |
| `GaussElim.dot_vsmul` | 定理 | `dot` 對右邊參數齊次。 |
| `GaussElim.dot_vzero` | 定理 |  |

### 列的運算

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussElim.rowScale` | 定義 | 列乘純量（係數與右端同乘）。 |
| `GaussElim.rowAddMul` | 定義 | 列 `s` 加上列 `r` 的 `c` 倍。 |
| `GaussElim.dot_rowScale` | 定理 |  |
| `GaussElim.dot_rowAddMul` | 定理 |  |

### 列運算與解集合的保持

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussElim.RowEquiv.trans` | 定理 |  |
| `GaussElim.RowEquiv.of_op` | 定理 |  |
| `GaussElim.RowOp.preserves` | 定理 | 列運算保持「每列 `dot a x = g row`」型方程的成立 （`g` 對列運算線性時；`g = Prod.snd` 給出 `Sol`，`g = 0` 給出 `HomSol`）。 |
| **`GaussElim.RowOp.sol_iff`** | 定理 | **列運算保持解集合**。 |
| **`GaussElim.RowOp.homSol_iff`** | 定理 | **列運算保持齊次解集合**。 |
| **`GaussElim.RowEquiv.sol_iff`** | 定理 | **列運算序列保持解集合**。 |
| **`GaussElim.RowEquiv.homSol_iff`** | 定理 | **列運算序列保持齊次解集合**。 |
| `GaussElim.RowOp.cons` | 定理 | 列運算在前面多加一列仍是列運算序列。 |
| `GaussElim.RowEquiv.cons` | 定理 | 列運算序列在前面多加一列仍成立。 |

### 尾部與提升：欄的遞迴

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussElim.tailRow` | 定義 | 列的尾部：去掉第 0 欄係數。 |
| `GaussElim.liftRow` | 定義 | 列的提升：第 0 欄補 0。 |
| `GaussElim.tailSys` | 定義 | 方程組的尾部。 |
| `GaussElim.liftSys` | 定義 | 方程組的提升（每列第 0 欄補 0）。 |
| `GaussElim.tailRow_liftRow` | 定理 |  |
| `GaussElim.liftRow_tailRow` | 定理 |  |
| `GaussElim.tailSys_liftSys` | 定理 |  |
| `GaussElim.liftSys_tailSys` | 定理 |  |
| `GaussElim.liftRow_rowScale` | 定理 |  |
| `GaussElim.liftRow_rowAddMul` | 定理 |  |
| `GaussElim.RowEquiv.lift` | 定理 | 列運算序列可提升到多一欄（第 0 欄全為 0）。 |

### 階梯形與其存在

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GaussElim.echelon_exists`** | 定理 | **階梯形存在（Gauss 消去）**：任何方程組都可經列運算化為階梯形， 主元數不超過未知數個數。對欄數歸納：找主元、歸一化、消去其餘列的 該欄、對尾部遞迴；無主元則該欄是自由變數，直接遞迴。 |

### 自由變數參數化

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GaussElim.vtail_consVec` | 定理 |  |
| `GaussElim.vadd_consVec` | 定理 |  |
| `GaussElim.vsmul_consVec` | 定理 |  |
| `GaussElim.vsub` | 定義 | 逐點減法。 |
| `GaussElim.dot_vsub` | 定理 |  |
| `GaussElim.homSol_tail` | 定理 | 齊次解限制到尾部（第 0 欄全為 0 時）。 |
| `GaussElim.homSol_of_tail` | 定理 | 尾部齊次解提升回來（第 0 欄全為 0 時，頭部任意）。 |
| `GaussElim.sol_tail` | 定理 | 解限制到尾部（第 0 欄全為 0 時）。 |
| `GaussElim.sol_of_tail` | 定理 | 尾部的解提升回來（第 0 欄全為 0 時，頭部任意）。 |
| `GaussElim.sol_iff_of_param` | 定理 | 有特解時，通解 = 特解 + 齊次解參數化。 |
| `GaussElim.Param` | 定義 | 自由變數參數化打包：`k` 個自由變數、`k + r = n`、 單射線性參數化 `φ` 的像恰為齊次解；無矛盾列時另有特解與通解。 |
| `GaussElim.param_zero` | 定理 | 參數化基底：無未知數時自由變數個數為 0。 |
| `GaussElim.param_skip` | 定理 | 參數化跳欄步：第 0 欄全為 0 時，它是自由變數。 |
| `GaussElim.param_pivot` | 定理 | 參數化主元步：主元欄由其餘變數決定，自由變數個數不變。 |
| **`GaussElim.echelon_param`** | 定理 | **階梯形的自由變數參數化**：主元數 `r` 的階梯形有 `k` 個自由變數， `k + r = n`，齊次解恰為單射線性參數化 `φ` 的像； 無矛盾列時另有特解，通解 = 特解 + `φ` 的像。 對階梯形推導歸納：跳過的欄是自由變數，主元欄由其餘變數決定。 |

### 主定理：消去、秩、秩–零化度

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`GaussElim.gauss_elimination`** | 定理 | **Gauss 消去主定理**：任何方程組都可經列運算化為階梯形 `sys'` （主元數 `r`）；齊次解是 `k = n - r` 個自由變數的單射線性參數化； 有解 ⇔ 階梯形無矛盾列；有解時通解 = 特解 + 齊次解參數化。 |
| **`GaussElim.rank`** | 定義 | **秩**：取定一個階梯形的主元數。 注意：本模組不證明秩與階梯形的選法無關（見檔頭說明）。 |
| `GaussElim.rank_spec` | 定理 | 秩的階梯形：存在主元數恰為 `rank sys` 的階梯形，且 `rank sys ≤ n`。 |
| **`GaussElim.rank_le`** | 定理 | **秩不超過未知數個數**。 |
| **`GaussElim.rank_nullity`** | 定理 | **秩–零化度定理（自由變數參數化形式）**： 存在 `k` 與單射線性參數化 `φ : (Fin k → F) → (Fin n → F)`， 使 **`k + rank sys = n`**，且齊次解恰為 `φ` 的像。 即自由變數個數（零化度）加秩等於未知數個數。 |
| `GaussElim.phi_zero` | 定理 | 線性參數化把零送到零。 |
| **`GaussElim.homSol_eq_zero_of_rank_eq`** | 定理 | **秩等於未知數個數 ⇒ 齊次解只有零**。 |
| **`GaussElim.sol_unique_of_rank_eq`** | 定理 | **秩等於未知數個數 ⇒ 解若存在必唯一**。 |

---

## 68. Minilib.CramerVandermonde

### 矩陣乘向量

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.matVec` | 定義 | 矩陣乘向量：`(A x)ᵢ = Σⱼ Aᵢⱼ xⱼ`。 |
| **`Matrix.matVec_mul`** | 定理 | **`A (B x) = (A B) x`**（交換求和順序）。 |
| `Matrix.matVec_one` | 定理 | `I x = x`。 |

### Cramer 法則

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.replaceCol` | 定義 | 把 `A` 的第 `j` 行換成 `b`（Cramer 法則的 `Aⱼ`）。 |
| **`Matrix.det_replaceCol_adj`** | 定理 | **`det(Aⱼ) = Σᵢ (adj A)ⱼᵢ bᵢ`**：沿第 `j` 行的 Laplace 展開， 餘因子正是伴隨矩陣的第 `j` 列。 |
| `Matrix.matVec_inv_adj` | 定理 | Cramer 解的第 `j` 個分量就是 `det(Aⱼ)/det A`： `((det A)⁻¹ adj A · b)ⱼ = det(Aⱼ) · (det A)⁻¹`。 |
| `Matrix.cramer_solution` | 定理 | `(det A)⁻¹ adj A · b` 是 `A x = b` 的解。 |
| **`Matrix.cramer`** | 定理 | **Cramer 法則**：域上 `det A ≠ 0` ⇒ `A x = b` 有唯一解， 且解的第 `j` 個分量是 `det(Aⱼ) / det A`。 |
| **`Matrix.cramer_formula`** | 定理 | **Cramer 公式**：任何解 `x` 都滿足 `xⱼ = det(Aⱼ) / det A`。 |
| `Matrix.det_mul_solution` | 定理 | 解的乘法形式：`det A · xⱼ = det(Aⱼ)`（任意交換環上也成立的敘述方式）。 |

### Vandermonde 行列式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.vandermonde` | 定義 | Vandermonde 矩陣：第 `i` 列是 `1, xᵢ, xᵢ², …, xᵢ^{n−1}`。 |
| `Matrix.vandProd` | 定義 | `Π_{i<j} (xⱼ − xᵢ)`，依較小的指標分組遞迴： 先提出 `Π_{j>0} (xⱼ − x₀)`，再對 `x₁, …, xₙ` 遞迴。 |
| `Matrix.vandTransform` | 定義 | 變換矩陣 `T`：上三角、對角線全 1、`T_{j−1,j} = −x₀`（其餘為 0）。 右乘它相當於每行減去 `x₀` 倍的前一行。 |
| `Matrix.det_vandTransform` | 定理 | `det T = 1`：上三角且對角線全 1。 |
| `Matrix.vandermonde_mul_transform` | 定理 | `V·T` 的元素：第 0 行全 1；第 `j + 1` 行是 `xᵢʲ (xᵢ − x₀)`。 |
| `Matrix.diagMat` | 定義 | 對角矩陣 `diag(d)`。 |
| `Matrix.det_diagMat` | 定理 | `det (diag d) = Πᵢ dᵢ`。 |
| **`Matrix.det_vandermonde`** | 定理 | **Vandermonde 行列式**：`det (xᵢʲ) = Π_{i<j} (xⱼ − xᵢ)`。 |

---

## 69. Minilib.GramSchmidt

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.Vec` | 定義 | `ℝⁿ` 的向量。 |

### 內積的基本性質（`GaussElim.dot` 在實數上的補充）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.dot_comm` | 定理 | 內積對稱。 |
| `GramSchmidt.dot_add_left` | 定理 | 內積對左邊參數可加。 |
| `GramSchmidt.dot_smul_left` | 定理 | 內積對左邊參數齊次。 |
| `GramSchmidt.dot_sub_left` | 定理 | 內積對左邊參數可減。 |
| `GramSchmidt.dot_zero_left` | 定理 | 與零向量的內積為零（左）。 |
| `GramSchmidt.sumFin_nonneg` | 定理 | `sumFin` 的非負性：每項非負 ⇒ 和非負。 |
| **`GramSchmidt.dot_self_nonneg`** | 定理 | **範數平方非負**：`⟨v, v⟩ ≥ 0`。 |
| `GramSchmidt.sumFin_eq_zero` | 定理 | `sumFin` 為零且每項非負 ⇒ 每項為零。 |
| **`GramSchmidt.eq_zero_of_dot_self_eq_zero`** | 定理 | **內積正定**：`⟨v, v⟩ = 0 ⇒ v = 0`。 |

### 範數與單位化

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.normSq` | 定義 | 範數平方 `‖v‖² = ⟨v, v⟩`。 |
| `GramSchmidt.norm` | 定義 | 範數 `‖v‖ = √⟨v, v⟩`。 |
| `GramSchmidt.norm_nonneg` | 定理 | 範數非負。 |
| **`GramSchmidt.norm_mul_self`** | 定理 | **`‖v‖² = ⟨v, v⟩`**。 |
| `GramSchmidt.norm_pos` | 定理 | 非零向量的範數為正。 |
| `GramSchmidt.normalize` | 定義 | 單位化：`v / ‖v‖`（`v = 0` 時為零向量，見 `normalize_zero`）。 |
| `GramSchmidt.normalize_zero` | 定理 | 零向量的單位化是零向量。 |
| **`GramSchmidt.smul_normalize`** | 定理 | **`v = ‖v‖ • normalize v`**（`v ≠ 0`）。 |
| **`GramSchmidt.dot_normalize_self`** | 定理 | **非零向量的單位化是單位向量**：`⟨v̂, v̂⟩ = 1`。 |

### 標準基與展開

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.stdBasis` | 定義 | 標準基向量 `eᵢ`（第 `i` 個分量為 1，其餘為 0）。 |
| **`GramSchmidt.dot_stdBasis`** | 定理 | **標準基是標準正交的**：`⟨eᵢ, eⱼ⟩ = δᵢⱼ`。 |
| **`GramSchmidt.dot_stdBasis_right`** | 定理 | **座標就是內積**：`⟨x, eᵢ⟩ = xᵢ`。 |
| `GramSchmidt.sumVec` | 定義 | 向量族的有限和 `Σ_{i : Fin n} f i`（逐分量）。 |
| **`GramSchmidt.expand_stdBasis`** | 定理 | **每個向量都是標準基的展開**：`x = Σᵢ ⟨x, eᵢ⟩ eᵢ`。 |
| **`GramSchmidt.dot_self_eq_sum_sq`** | 定理 | **Parseval（標準基）**：`⟨x, x⟩ = Σᵢ xᵢ²`。 |

### 有限線性組合與張成空間

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.comb` | 定義 | 有限線性組合 `Σ_{i<k} cᵢ eᵢ`。 |
| `GramSchmidt.InSpan` | 定義 | `x` 在 `e₀, …, e_{k-1}` 張成的空間中。 |
| `GramSchmidt.dot_comb_left` | 定理 | `⟨Σ cᵢeᵢ, w⟩ = Σ cᵢ⟨eᵢ, w⟩`。 |
| `GramSchmidt.comb_add_coeff` | 定理 | 係數相加的線性組合是線性組合的和。 |
| `GramSchmidt.comb_smul_coeff` | 定理 | 係數同乘純量的線性組合。 |
| `GramSchmidt.comb_ext_coeff` | 定理 | 係數在 `k` 以內相同 ⇒ 線性組合相同。 |
| `GramSchmidt.comb_congr` | 定理 | 係數與向量在 `k` 以內都相同 ⇒ 線性組合相同。 |
| `GramSchmidt.comb_zero_coeff` | 定理 | 係數全為零的線性組合是零向量。 |
| `GramSchmidt.mem_span_zero` | 定理 | 零向量在任何張成空間中。 |
| `GramSchmidt.mem_span_add` | 定理 | 張成空間對加法封閉。 |
| `GramSchmidt.mem_span_smul` | 定理 | 張成空間對純量倍封閉。 |
| `GramSchmidt.mem_span_sub` | 定理 | 張成空間對減法封閉。 |
| `GramSchmidt.mem_span_mono` | 定理 | 張成空間單調：`k ≤ m` 時 `span{e₀,…,e_{k-1}} ⊆ span{e₀,…,e_{m-1}}`。 |
| `GramSchmidt.mem_span_self` | 定理 | 每個 `eᵢ`（`i < k`）都在 `span{e₀,…,e_{k-1}}` 中。 |
| `GramSchmidt.comb_mem_span` | 定理 | 線性組合的每一項（`j < k`）都在某張成空間中 ⇒ 組合也在其中。 |

### 標準正交族的座標

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.Orthonormal` | 定義 | 標準正交族：`⟨eᵢ, eⱼ⟩ = δᵢⱼ`。 |
| **`GramSchmidt.coord_eq_dot`** | 定理 | **座標就是內積**：標準正交族的線性組合 `x = Σ_{i<k} cᵢeᵢ`（`i < k`） 滿足 `cᵢ = ⟨x, eᵢ⟩`。 |
| **`GramSchmidt.expand_of_mem_span`** | 定理 | **張成空間中的展開**：標準正交族張成空間中的向量 `x = Σ_{i<k} ⟨x, eᵢ⟩ eᵢ`。 |

### Gram–Schmidt 過程

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.gsAux` | 定義 | Gram–Schmidt 的輔助遞迴：`gsAux v k i` 是處理完前 `k` 個向量後 第 `i` 個輸出（`i ≥ k` 時尚未定義，值為零或舊值）。 |
| **`GramSchmidt.gs`** | 定義 | **Gram–Schmidt 輸出** `gs v k`：`v k` 減去在先前輸出上的投影後單位化。 |
| `GramSchmidt.gsResidual` | 定義 | Gram–Schmidt 殘差：`v k` 減去在先前輸出上的投影（未單位化）。 |
| `GramSchmidt.gsAux_apply_of_lt` | 定理 | 處理完前 `k` 個後，第 `i < k` 個輸出就是 `gs v i`（之後不再改變）。 |
| **`GramSchmidt.gs_eq_normalize_residual`** | 定理 | **`gs v k` 是殘差的單位化**。 |
| `GramSchmidt.gs_eq_zero_of_residual_eq_zero` | 定理 | 殘差為零時輸出為零向量（線性相依處）。 |
| **`GramSchmidt.gs_unit`** | 定理 | **殘差非零時輸出是單位向量**。 |
| `GramSchmidt.gs_invariant` | 定理 | Gram–Schmidt 不變量：前 `k` 個輸出每個不是零向量就是單位向量， 且兩兩正交。 |
| **`GramSchmidt.gs_orth`** | 定理 | **Gram–Schmidt 輸出兩兩正交**：`i ≠ j ⇒ ⟨gs v i, gs v j⟩ = 0`。 |
| `GramSchmidt.gs_zero_or_unit` | 定理 | 每個輸出不是零向量就是單位向量。 |

### 張成空間的保持

| 名稱 | 種類 | 說明 |
|---|---|---|
| `GramSchmidt.gs_mem_span_aux` | 定理 | 前 `k` 個輸出都在 `span{v₀, …, v_{k-1}}` 中。 |
| **`GramSchmidt.gs_mem_span`** | 定理 | **`gs v k ∈ span{v₀, …, v_k}`**（輸出在輸入張成的空間中）。 |
| **`GramSchmidt.mem_span_gs`** | 定理 | **`v k ∈ span{gs v 0, …, gs v k}`**（輸入在輸出張成的空間中）。 |
| **`GramSchmidt.span_gs_iff`** | 定理 | **張成空間保持**：`span{v₀, …, v_{k-1}} = span{gs v 0, …, gs v (k-1)}`。 |
| **`GramSchmidt.gs_orthonormal_of_residual_ne`** | 定理 | 殘差全非零（線性獨立）時，**Gram–Schmidt 輸出是標準正交族**。 |
| `GramSchmidt.expand_gs` | 定理 | 線性獨立時，`span{v₀, …, v_{k-1}}` 中的向量以內積為座標展開： `x = Σ_{i<k} ⟨x, gs v i⟩ (gs v i)`。 |

---

## 70. Minilib.SpectralPrep

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Spectral.mulVec` | 定義 | 矩陣乘向量：`(A x)ᵢ = Σⱼ Aᵢⱼ xⱼ`。 |
| `Spectral.quad` | 定義 | 二次型（Rayleigh 商的分子）：`⟨x, Ax⟩`。 |
| `Spectral.Symm` | 定義 | 對稱矩陣。 |
| `Spectral.mulVec_vadd` | 定理 | `mulVec` 對向量可加。 |
| `Spectral.mulVec_vsmul` | 定理 | `mulVec` 對向量齊次。 |
| `Spectral.mulVec_vzero` | 定理 | `mulVec` 把零向量送到零向量。 |
| **`Spectral.dot_mulVec_symm`** | 定理 | **對稱矩陣自伴**：`⟨x, Ay⟩ = ⟨y, Ax⟩`。 |

### 數列極限的補充：乘積與子數列

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Spectral.seq_mul`** | 定理 | **收斂數列的乘積收斂**。 |
| `Spectral.seq_comp_strictMono` | 定理 | 子數列保持收斂（`φ` 嚴格遞增）。 |
| `Spectral.subseqIdx` | 定義 | 子數列指標的遞迴挑選：`next k N` 在 `N` 之後挑第 `k` 項。 |
| **`Spectral.exists_subseq_tendsTo`** | 定理 | **有界實數列有收斂子數列**（Bolzano–Weierstrass 的子數列形式， 由聚點形式逐項挑選指標）。 |
| `Spectral.seq_sumFin` | 定理 | 有限和的極限：逐項收斂 ⇒ 和收斂。 |
| **`Spectral.seq_dot`** | 定理 | **內積的連續性**（逐座標收斂形式）。 |
| **`Spectral.seq_quad`** | 定理 | **二次型的連續性**（逐座標收斂形式）。 |
| `Spectral.strictMono_lt` | 定理 | 嚴格遞增指標的單調性：`a < b ⇒ φ a < φ b`。 |
| **`Spectral.vec_seqCompact`** | 定理 | **`ℝⁿ` 的序列緊緻**：座標有界的向量序列有逐座標收斂的子數列 （對維度歸納的對角論證）。 |

### 界：單位向量的座標與二次型

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Spectral.abs_sumFin_le` | 定理 | `sumFin` 的三角不等式。 |
| `Spectral.sumFin_le_sumFin` | 定理 | `sumFin` 的逐項單調性。 |
| `Spectral.term_le_sumFin` | 定理 | 非負項的和不小於每一項。 |
| **`Spectral.coord_abs_le_one`** | 定理 | **單位向量的每個座標絕對值 `≤ 1`**。 |
| `Spectral.mul_le_of_le_one` | 定理 | 輔助：`0 ≤ a ≤ 1`、`0 ≤ b ≤ S` ⇒ `a * b ≤ S`。 |
| **`Spectral.quad_abs_le`** | 定理 | **單位向量上二次型的界**：`\|⟨x, Ax⟩\| ≤ Σᵢⱼ \|Aᵢⱼ\|`。 |

### 正交補中的單位向量與 Rayleigh 商最大值

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Spectral.exists_unit_orth`** | 定理 | **`m < n` 時存在與 `f 0, …, f (m-1)` 都正交的單位向量** （齊次方程組的自由變數個數 `≥ 1`，經秩–零化度）。 |
| **`Spectral.rayleigh_max`** | 定理 | **Rayleigh 商最大值存在**：在單位球面與 `f 0, …, f (m-1)` 的 正交補的交集上，`⟨x, Ax⟩` 取得最大值（`m < n` 保證集合非空； 序列緊緻 + 二次型連續性）。 |

---

## 71. Minilib.Spectral

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Spectral.quad_vsmul` | 定理 | 二次型的齊次性：`⟨cx, A(cx)⟩ = c²⟨x, Ax⟩`。 |
| `Spectral.quad_vadd_vsmul` | 定理 | 沿 `u + t·w` 的二次型展開（`A` 對稱）。 |
| `Spectral.dot_vadd_vsmul_self` | 定理 | 沿 `u + t·w` 的範數平方展開（`u` 單位、`w ⊥ u`）。 |
| **`Spectral.eq_zero_of_forall_le`** | 定理 | **變分引理**：`∀ t, 2tc ≤ t²K` 迫使 `c = 0` （取 `t = c/(\|K\|+1)`）。 |
| **`Spectral.exists_eigenvector_orth`** | 定理 | **最大值點是特徵向量**：在已選特徵向量 `f 0, …, f (m-1)` （`m < n`）的正交補中，存在單位特徵向量且與它們都正交。 |
| **`Spectral.exists_orthonormal_eigenfamily`** | 定理 | **貪婪歸納**：`m ≤ n` 時存在 `m` 個兩兩正交的單位特徵向量。 |
| **`Spectral.spectral_theorem`** | 定理 | **譜定理**：實對稱矩陣有標準正交特徵基—— 存在 `e : Fin n → Vec n` 與特徵值 `lam`，使 `e` 標準正交且 每個 `e k` 是特徵值 `lam k` 的特徵向量。 |

---

## 72. Minilib.Order

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField` | 類別 | 線性有序域：域加上線性序與兩條相容性公理。 |
| `—` | 實例 | 嚴格序。 |
| `LinearOrderedField.le_of_lt` | 定理 |  |
| `LinearOrderedField.lt_irrefl` | 定理 |  |
| `LinearOrderedField.zero_lt_one` | 定理 | `0 < 1`。 |
| `LinearOrderedField.add_le_add_right` | 定理 | 左加法保序的右版本。 |
| `LinearOrderedField.neg_nonneg` | 定理 | 非正數的相反數非負。 |
| `LinearOrderedField.mul_le_mul_right` | 定理 | 右乘法保序（由左乘法保序與交換律）。 |
| `LinearOrderedField.mul_nonneg` | 定理 | 非負數相乘非負。 |
| `LinearOrderedField.npow_nonneg` | 定理 | 非負數的冪非負。 |
| `LinearOrderedField.mul_pos` | 定理 | 正數相乘為正。 |
| `LinearOrderedField.add_nonneg` | 定理 | 非負數相加非負。 |
| `LinearOrderedField.le_add_of_nonneg_right` | 定理 | 右加非負數不改變大小。 |
| `LinearOrderedField.le_add_of_nonneg_left` | 定理 | 左加非負數不改變大小。 |
| `LinearOrderedField.add_le_add` | 定理 | 雙邊保序加法。 |
| `LinearOrderedField.add_eq_zero_of_nonneg` | 定理 | 非負數和為零則兩數皆為零。 |
| `LinearOrderedField.sub_le_self` | 定理 | 減去非負數不超過原數。 |
| `LinearOrderedField.sub_nonneg` | 定理 | 被減數不小於減數，則差非負。 |
| `LinearOrderedField.lt_of_lt_of_le` | 定理 | 嚴格小於與 ≤ 的傳遞。 |
| `LinearOrderedField.lt_of_le_of_lt` | 定理 |  |
| `LinearOrderedField.add_lt_add_right` | 定理 |  |
| `LinearOrderedField.mul_right_cancel` | 定理 | 右乘消去（非零乘數）。 |
| `LinearOrderedField.mul_lt_mul_right` | 定理 | 右乘保持嚴格序（正乘數）。 |
| `LinearOrderedField.sub_pos` | 定理 | 被減數較大則差為正。 |
| `LinearOrderedField.lt_add_one` | 定理 |  |
| `LinearOrderedField.inv_pos` | 定理 | 正數的倒數為正。 |
| `LinearOrderedField.inv_le_inv` | 定理 | 倒數反序。 |
| `LinearOrderedField.eq_zero_of_add_self` | 定理 | 兩倍為零則為零（有序域版）。 |
| `LinearOrderedField.inv_half_add_half` | 定理 | The sum of two halves equals one（有序域專屬：特徵不為 2）。 |
| `LinearOrderedField.sq_nonneg` | 定理 | 平方非負。 |

### 上確界的刻劃

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.sub_lt_self` | 定理 | 減去正數嚴格變小。 |

### 序輔助引理（√2 前置）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.add_lt_add_left` | 定理 | 嚴格加法保序（左版本）。 |
| `LinearOrderedField.add_lt_add_of_lt_of_le` | 定理 | 嚴格與非嚴格不等式相加。 |
| `LinearOrderedField.sq_le_self` | 定理 | 平方不超過自身（對 `0 ≤ a ≤ 1`）。 |
| `LinearOrderedField.le_of_not_lt` | 定理 | 由 `¬ a < b` 得 `b ≤ a`。 |
| `LinearOrderedField.lt_of_sub_lt_sub` | 定理 | 由 `a − b < a − c` 得 `c < b`。 |
| `LinearOrderedField.inv_one` | 定理 | 單位元的倒數。 |
| `LinearOrderedField.div_mul_cancel` | 定理 | 除以非零元素再乘回。 |
| `LinearOrderedField.div_pos` | 定理 | 兩正數相除為正。 |

### 嚴格序搬移

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.lt_trans` | 定理 | 嚴格序的傳遞。 |
| `LinearOrderedField.le_of_add_le_add_right` | 定理 | 由右加法的不等式還原。 |

### 絕對值

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.abs` | 定義 | 絕對值（以 `ite` 定義，非可計算）。 |
| `LinearOrderedField.neg_le_neg` | 定理 | 相反數反序。 |
| `LinearOrderedField.neg_nonpos` | 定理 | 非負數的相反數非正。 |
| `LinearOrderedField.abs_of_nonneg` | 定理 | 非負時的絕對值。 |
| `LinearOrderedField.abs_of_nonpos` | 定理 | 非正時的絕對值。 |
| `LinearOrderedField.abs_neg` | 定理 | `\|−x\| = \|x\|`。 |
| `LinearOrderedField.abs_sub_of_le` | 定理 | 若 `x ≤ y`，則 `\|x − y\| = y − x`。 |
| `LinearOrderedField.abs_nonneg` | 定理 | 絕對值非負。 |
| `LinearOrderedField.le_abs_self` | 定理 | `x ≤ \|x\|`。 |
| `LinearOrderedField.neg_le_abs_self` | 定理 | `-x ≤ \|x\|`。 |
| **`LinearOrderedField.abs_le`** | 定理 | **樞紐引理**：`\|x\| ≤ y ↔ -y ≤ x ∧ x ≤ y`。 |
| `LinearOrderedField.abs_triangle` | 定理 | 三角不等式。 |
| `LinearOrderedField.mul_nonpos_left` | 定理 | 非正乘非負為非正。 |
| `LinearOrderedField.mul_nonpos_right` | 定理 | 非負乘非正為非正。 |
| `LinearOrderedField.mul_nonneg_of_nonpos` | 定理 | 非正乘非正為非負。 |
| `LinearOrderedField.neg_pos_of_neg` | 定理 | 負數的相反數為正。 |
| `LinearOrderedField.neg_neg_of_pos` | 定理 | 正數的相反數為負。 |
| `LinearOrderedField.mul_pos_of_neg` | 定理 | 負乘負為正。 |
| `LinearOrderedField.abs_mul` | 定理 | 絕對值與乘法相容。 |
| `LinearOrderedField.mul_lt_mul_left` | 定理 | 左側嚴格乘單調。 |

### `min` 與 ε/2

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.min` | 定義 | 兩數的較小者。 |
| `LinearOrderedField.min_le_left` | 定理 | `min a b ≤ a`。 |
| `LinearOrderedField.min_le_right` | 定理 | `min a b ≤ b`。 |
| `LinearOrderedField.lt_min` | 定理 | 小於兩數則小於其較小者。 |
| `LinearOrderedField.max` | 定義 | 兩數的較大者。 |
| `LinearOrderedField.le_max_left` | 定理 | `a ≤ max a b`。 |
| `LinearOrderedField.le_max_right` | 定理 | `b ≤ max a b`。 |
| `LinearOrderedField.max_lt` | 定理 | 兩數皆小於 `c` 則其較大者小於 `c`。 |
| `LinearOrderedField.lt_of_not_ge` | 定理 | `¬ a ≤ b` ⇒ `b < a`。 |
| `LinearOrderedField.max_le` | 定理 | `a ≤ c`、`b ≤ c` ⇒ `max a b ≤ c`。 |
| `LinearOrderedField.max_eq_left` | 定理 | `b ≤ a` ⇒ `max a b = a`。 |
| `LinearOrderedField.max_eq_right` | 定理 | `a ≤ b` ⇒ `max a b = b`。 |
| `LinearOrderedField.one_add_one_pos` | 定理 | `0 < 1 + 1`。 |
| `LinearOrderedField.half` | 定義 | 一半（`ε * inv (1+1)`，避免字面值 `2`）。 |
| `LinearOrderedField.half_pos` | 定理 | 一半為正。 |
| `LinearOrderedField.half_add` | 定理 | 兩半相加為原數。 |
| `LinearOrderedField.inv_two_lt_one` | 定理 | `inv (1+1) < 1`。 |
| `LinearOrderedField.half_lt_self` | 定理 | 一半嚴格小於原數。 |

### 區間鄰近（`RealAnalysis` 的延拓論證用）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.lt_add_of_pos` | 定理 | 加正數嚴格變大。 |
| `LinearOrderedField.abs_sub_self_lt` | 定理 | `\|a − a\| < δ`（`δ > 0`）。 |
| `LinearOrderedField.abs_sub_lt_of_mem` | 定理 | 落在 `(s − h, s + h]` 且 `h < δ`，則 `\|y − s\| < δ`。 |
| `LinearOrderedField.abs_sub_lt_of_lt` | 定理 | 落在開區間 `(s − δ, s + δ)` ⇒ `\|y − s\| < δ`。 |
| `LinearOrderedField.lt_of_abs_sub_lt_lo` | 定理 | `\|y − L\| < ε` ⇒ `L − ε < y`。 |
| `LinearOrderedField.lt_of_abs_sub_lt_hi` | 定理 | `\|y − L\| < ε` ⇒ `y < L + ε`。 |
| `LinearOrderedField.abs_pos_of_ne` | 定理 | `x ≠ 0` ⇒ `0 < \|x\|`。 |
| `LinearOrderedField.abs_inv` | 定理 | `\|x⁻¹\| = \|x\|⁻¹`（`x ≠ 0`）。 |
| `LinearOrderedField.inv_sub_inv` | 定理 | `x⁻¹ − y⁻¹ = −(x − y)·(x⁻¹ y⁻¹)`（`x, y ≠ 0`）。 |
| `LinearOrderedField.lt_of_add_lt_add_left` | 定理 | `a + b < a + c` ⇒ `b < c`。 |
| `LinearOrderedField.neg_lt_neg` | 定理 | 嚴格反序：`u < v` ⇒ `−v < −u`。 |
| `LinearOrderedField.abs_sub_le_right` | 定理 | `a ≤ t ≤ x` ⇒ `\|t − a\| ≤ \|x − a\|`。 |
| `LinearOrderedField.abs_sub_le_left` | 定理 | `x ≤ t ≤ a` ⇒ `\|t − a\| ≤ \|x − a\|`。 |
| `LinearOrderedField.abs_sub_lt_right` | 定理 | `a ≤ t < x` ⇒ `\|t − a\| < \|x − a\|`。 |
| `LinearOrderedField.abs_sub_lt_left` | 定理 | `x < t ≤ a` ⇒ `\|t − a\| < \|x − a\|`。 |
| **`LinearOrderedField.abs_abs_sub_le`** | 定理 | **反向三角不等式**：`\|\|a\| − \|b\|\| ≤ \|a − b\|`。 |
| `LinearOrderedField.add_pos` | 定理 | 正數相加為正。 |
| `LinearOrderedField.lt_of_sub_pos` | 定理 | `0 < b − a` ⇒ `a < b`（`sub_pos` 的反方向）。 |
| `LinearOrderedField.le_of_sub_nonneg'` | 定理 | `0 ≤ b − a` ⇒ `a ≤ b`。 |
| `LinearOrderedField.le_of_eq` | 定理 | `a = b` ⇒ `a ≤ b`。 |
| `LinearOrderedField.lt_of_neg_sub_pos` | 定理 | `0 < −(x − y)` ⇒ `x < y`。 |

---

## 73. Minilib.Real

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real` | **公理** | 實數型別（公理化）。 |
| `instLinearOrderedFieldReal` | **公理** | 實數的有序域結構（公理）。 |

### 自然數嵌入

| 名稱 | 種類 | 說明 |
|---|---|---|
| `natCast` | 定義 | 自然數嵌入實數（遞迴定義，零新公理）。 |
| `—` | 實例 | 所有 `≥ 2` 的自然數字面值（`0`、`1` 由 `Zero`/`One` 實例提供）： `(n : Real)` 就是 `natCast n`，例如 `4 * a * c` 可直接書寫。 |
| `completeness` | **公理** | Dedekind 完備性：非空且有上界的實數子集必有最小上界。 |

### 嵌入的基本性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real.natCast_nonneg` | 定理 | 嵌入非負。 |
| `Real.natCast_pos` | 定理 | 嵌入正實數。 |
| `Real.natCast_add` | 定理 | 嵌入與加法相容。 |
| `Real.natCast_mul` | 定理 | 嵌入與乘法相容。 |
| `Real.natCast_le_natCast` | 定理 | 嵌入保持 ≤。 |
| `Real.natCast_lt_natCast` | 定理 | 嵌入保持 <。 |
| `Real.natCast_inj` | 定理 | 嵌入單射。 |
| `Real.natCast_one` | 定理 | `natCast 1 = 1`。 |
| `Real.inv_natCast_pair` | 定理 | 兩半之和為一（`natCast` 形式，供幾何中點使用）。 |
| **`Real.archimedean`** | 定理 | **Archimedean 性質**：每個實數嚴格小於某個自然數的嵌入 （完備性公理的第一次兌現）。 |
| **`Real.exists_lt_of_sup`** | 定理 | **上確界刻劃**：若 `L` 是非空有上界集合 `s` 的最小上界，則對任意 `ε > 0` 存在 `x ∈ s` 使 `L − ε < x`（ε-δ 時代的地基）。 |

### √2 的存在性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real.two_eq` | 定理 | `2 = 1 + 1`。 |
| `Real.four_eq` | 定理 | `4 = 2 · 2`（字面值與乘法接軌的例子）。 |
| `Real.two_pos` | 定理 | `0 < 2`。 |
| `Real.mul_two` | 定理 | `a * 2 = a + a`。 |
| `Real.two_lt_two_mul_two` | 定理 | `2 < 2 * 2`。 |
| `Real.two_lt_sq_of_le` | 定理 | `2 ≤ y` 則 `2 < y²`。 |
| `Real.sqrtTwoSet` | 定義 | 集合 `{y \| 0 ≤ y ∧ y² < 2}`。 |
| `Real.sqrt2_not_lt` | 定理 | √2 第一步：`L = sup S` 時 `L² < 2` 不可能——取 `δ = (2 − L²)/5`， 則 `(L + δ)² < 2`，`L + δ ∈ S` 與 `L` 為上界矛盾。 |
| `Real.sqrt2_not_gt` | 定理 | √2 第二步：`L = sup S` 時 `L² > 2` 不可能——取 `η = (L² − 2)/(2L)`， 由 sup 刻劃得 `x ∈ S` 且 `L − η < x`，推出 `x² > 2` 矛盾。 |
| **`Real.sqrt2_exists`** | 定理 | **√2 的存在性**：存在實數 `L` 使 `L² = 2`（完備性第二次兌現）。 |
| **`Real.bernoulli`** | 定理 | **Bernoulli 不等式**：`x ≥ −1` ⇒ `(1 + x)ⁿ ≥ 1 + n·x`。 |

---

## 74. Minilib.Limits

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`DistSpace`** | 類別 | **帶距離的空間**：一個取值在線性有序域 `F` 的距離函數。 極限與連續的定理只用到「`dist x a < δ`」這個形狀，**不需要任何距離公理** （對稱、三角不等式都用不到；唯一性另以 `NotIsolated` 處理）， 所以類別只有一個欄位、不帶公理，實例也不會把額外的公理帶進定理。 |

### 距離空間

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.instDistSpaceSelf` | 實例 | 有序域本身是距離空間：`dist x y = \|x − y\|`。 |
| `LinearOrderedField.dist_eq_abs` | 定理 |  |

### 極限（第 1 步）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.TendsTo` | 定義 | ε-δ 極限：`f x → L` 當 `x → a`。 |
| `LinearOrderedField.lim_const` | 定理 | 常函數的極限。 |
| `LinearOrderedField.lim_add` | 定理 | 極限對加法封閉（ε/2 與 `min`）。 |
| `LinearOrderedField.lim_neg` | 定理 | 極限對取負封閉。 |
| `LinearOrderedField.lim_mul` | 定理 | 極限對乘法封閉（局部有界＋兩個 ε/2）。 |
| `LinearOrderedField.lim_id` | 定理 | 恆等函數的極限。 |
| `LinearOrderedField.lim_sub` | 定理 | 極限對減法封閉。 |
| `LinearOrderedField.lim_sub_id` | 定理 | `x → a` 時 `x - a → 0`。 |
| `LinearOrderedField.tendsTo_comp` | 定理 | 極限合成：若 `h` 在 `b` 的值恰為 `L`，則 `h ∘ f → L`。 |
| `LinearOrderedField.tendsTo_congr` | 定理 | 極限的函數替換（在 `a` 之外相等）。 |
| **`LinearOrderedField.tendsTo_eventually_pos`** | 定理 | **正極限的最終正性**：若 `f → L > 0`，則在 `a` 附近 `f > 0`。 |
| `LinearOrderedField.NotIsolated` | 定義 | `a` 不是孤立點：任意近處都有異於 `a` 的點（極限唯一性需要）。 |
| `LinearOrderedField.notIsolated_self` | 定理 | 有序域中沒有孤立點（取 `a + δ/2`）。 |
| `LinearOrderedField.tendsTo_congr_near` | 定理 | 只在 `a` 附近相等就能替換函數。 |
| **`LinearOrderedField.lim_inv`** | 定理 | **倒數的極限**：`g → L ≠ 0` ⇒ `1/g → 1/L`。 在 `a` 附近 `\|g\| > \|L\|/2`，於是 `\|1/g − 1/L\| = \|g − L\|/(\|g\|\|L\|) ≤ \|g − L\|·(\|L\|/2)⁻¹\|L\|⁻¹`。 |
| `LinearOrderedField.lim_lt_lim_false_of` | 定理 | 若 `L < M`，則 `f` 不可能同時趨近 `L` 與 `M`（`a` 非孤立點）。 |
| `LinearOrderedField.lim_lt_lim_false` | 定理 | 一維版本（有序域上自動非孤立）。 |
| **`LinearOrderedField.lim_unique_of`** | 定理 | **極限唯一**（`a` 非孤立點）。 |
| `LinearOrderedField.lim_unique` | 定理 | 極限唯一（一維）。 |
| **`LinearOrderedField.tendsTo_squeeze`** | 定理 | **夾擠定理**：`f ≤ g ≤ h`（在 `a` 之外），`f → L` 且 `h → L` ⇒ `g → L`。 |

### 導數（第 2 步）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.HasDerivAt` | 定義 | `f` 在 `a` 的導數為 `f'`（差商的 ε-δ 極限）。 |
| `LinearOrderedField.deriv_eq_of` | 定理 | 導數值可改寫成相等的式子。 |
| `LinearOrderedField.deriv_const` | 定理 | 常函數導數為零。 |
| `LinearOrderedField.deriv_id` | 定理 | 恆等函數導數為一。 |
| `LinearOrderedField.deriv_add` | 定理 | 導數對加法封閉。 |
| `LinearOrderedField.deriv_continuous` | 定理 | 可微 ⇒ 連續。 |
| `LinearOrderedField.deriv_mul` | 定理 | 導數的乘法法則。 |
| `LinearOrderedField.deriv_neg` | 定理 | 導數對取負封閉。 |
| `LinearOrderedField.deriv_sub` | 定理 | 導數對減法封閉。 |
| `LinearOrderedField.deriv_const_mul` | 定理 | 常數倍法則。 |
| `LinearOrderedField.deriv_comp` | 定理 | 鏈式法則：`(g ∘ f)' = g'(f a) · f'(a)`。 |
| **`LinearOrderedField.deriv_inv`** | 定理 | **倒數的導數**：`(1/f)' = −f'/f²`（`f(a) ≠ 0`）。 |
| **`LinearOrderedField.deriv_div`** | 定理 | **商的求導法則**：`(f/g)' = (f'g − fg')/g²`（`g(a) ≠ 0`）。 |
| **`LinearOrderedField.fermat`** | 定理 | **Fermat 引理**：內點取得局部極大且可微，則導數為零。 |
| `LinearOrderedField.local_max_of_global` | 定理 | 全域上界在內點成為局部上界。 |

### 連續性（第 5 步）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.ContinuousAt` | 定義 | 函數在 `a` 連續。 |
| `LinearOrderedField.ContinuousOn` | 定義 | 函數在閉區間 `[a, b]` 上連續。 |
| `LinearOrderedField.continuousAt_const` | 定理 | 常函數連續。 |
| `LinearOrderedField.continuousAt_id` | 定理 | 恆等函數連續。 |
| `LinearOrderedField.continuousAt_add` | 定理 | 連續對加法封閉。 |
| `LinearOrderedField.continuousAt_neg` | 定理 | 連續對取負封閉。 |
| `LinearOrderedField.continuousAt_sub` | 定理 | 連續對減法封閉。 |
| `LinearOrderedField.continuousAt_mul` | 定理 | 連續對乘法封閉。 |
| `LinearOrderedField.continuousAt_const_mul` | 定理 | 連續的常數倍。 |
| `LinearOrderedField.continuousAt_comp` | 定理 | 連續的合成。 |
| `LinearOrderedField.continuousAt_local_bound` | 定理 | 連續點的局部上界。 |
| **`LinearOrderedField.continuousAt_gap`** | 定理 | **局部正間隙**：若 `f x < M` 且 `f` 在 `x` 連續，則在 `x` 附近 `f` 被某個嚴格小於 `M` 的常數 `C` 控制。 |
| `LinearOrderedField.continuousAt_of_deriv` | 定理 | 可微 ⇒ 連續。 |
| **`LinearOrderedField.deriv_inverse_local`** | 定理 | **反函數的導數**（局部版）：在 `f a` 附近 `f(g y) = y`、`g(f a) = a`、`g` 在 `f a` 連續、 `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。 差商 `(g y − a)/(y − f a)` 等於 `f` 的差商在 `g y` 處的倒數；由 `f(g y) = y` 可知 `y ≠ f a ⇒ g y ≠ a`，所以不必另設單射。只在 `f a` 附近成立即可（例如 `log` 只定義在正數上）。 |
| **`LinearOrderedField.deriv_inverse`** | 定理 | **反函數的導數**：`g` 是 `f` 的右反函數（`f(g y) = y`）、`g(f a) = a`、`g` 在 `f a` 連續、 `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。 |

---

## 75. Minilib.RealAnalysis

### 中間值定理（Real，第 6 步）

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.interval_induction`** | 定理 | **區間歸納原理**：若 `P a` 成立，而且對 `[a,b]` 中每個 `s` 都有 `δ > 0`， 使得「`P` 在 `s` 左側 `(s − δ, s]` 某點成立 ⇒ `P` 在 `[s, s + δ)`（不超過 `b`）都成立」， 則 `P b` 成立。 證明：取 `{x ∈ [a,b] \| P x}` 的上確界 `s`，由上確界刻劃在 `(s − δ, s]` 找到 `P` 成立的點， 往右延拓得矛盾，除非 `s = b`。 `bound_extend`（有界延拓）與 `heine_cantor`（均勻連續）都由此推出。 |
| **`RealAnalysis.bound_extend`** | 定理 | **有界延拓原理**：若 `[a,b]` 的每一點附近都有「好」的上界， 而且好上界對 `max` 封閉，則整個 `[a,b]` 有一個好上界。 以 `P x =`「`[a, x]` 上有好上界」套用 `interval_induction`。 `continuousOn_bddAbove`（好 = 任意）與 `EVT`（好 = 小於 sup）共用此論證。 |
| **`RealAnalysis.continuousOn_bddAbove`** | 定理 | **連續 ⇒ 有界**：在閉區間 `[a,b]` 上連續的實函數有上界。 |
| **`RealAnalysis.EVT`** | 定理 | **極值定理（上確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最大值。 取值域的上確界 `M`；若 `M` 不可達，則每點附近都有小於 `M` 的上界， 由 `bound_extend` 得整體上界 `C < M`，與 `M` 為最小上界矛盾。 |
| **`RealAnalysis.EVT_min`** | 定理 | **極值定理（下確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最小值。 |
| **`RealAnalysis.rolle`** | 定理 | **Rolle 定理**：`g` 在 `[a,b]` 連續、在 `(a,b)` 可微且 `g a = g b`， 則存在內點 `c` 使 `g' c = 0`。 |
| **`RealAnalysis.MVT`** | 定理 | **均值定理（MVT）**：`f` 在 `[a,b]` 連續、在 `(a,b)` 可微，則存在內點 `c` 使 `f' c = (f b − f a)/(b − a)`。 |

### 均值定理的推論

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.continuousOn_sub` | 定理 | `ContinuousOn` 限制到子區間。 |
| `RealAnalysis.mvt_sub` | 定理 | 均值定理的乘法形式（在子區間 `[x, y] ⊆ [a, b]` 上）：`f y − f x = f'(c)·(y − x)`。 |
| **`RealAnalysis.monotone_of_deriv_nonneg`** | 定理 | **導數非負 ⇒ 遞增**。 |
| **`RealAnalysis.strictMono_of_deriv_pos`** | 定理 | **導數為正 ⇒ 嚴格遞增**。 |
| **`RealAnalysis.const_of_deriv_zero`** | 定理 | **導數為零 ⇒ 常數**。 |

### Cauchy 均值定理與 L'Hôpital 法則

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.cauchy_mvt`** | 定理 | **Cauchy 均值定理**：`(f b − f a)·g'(c) = (g b − g a)·f'(c)`，`c ∈ (a, b)`。 對 `h = (f b − f a)·g − (g b − g a)·f` 用 Rolle 定理。 |
| `RealAnalysis.lhopital_right` | 定理 | L'Hôpital 的一側（`a < x`）：存在 `c ∈ (a, x)` 使 `g x ≠ 0` 且 `f x / g x = f'(c) / g'(c)`。 |
| `RealAnalysis.lhopital_left` | 定理 | L'Hôpital 的另一側（`x < a`）。 |
| **`RealAnalysis.lhopital`** | 定理 | **L'Hôpital 法則（0/0 型）**：`f(a) = g(a) = 0`，`f, g` 在 `a` 附近可微， `g'` 在 `a` 以外不為零，且 `f'/g' → L` ⇒ `f/g → L`。 （本版本要求 `f, g` 在 `a` 點也可微，比教科書版本稍強。） |

### 二階 Taylor 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.taylor2`** | 定理 | **二階 Taylor 定理（Lagrange 餘項）**：`f`、`f'` 在 `[a, x]` 上可微 ⇒ 存在 `ξ ∈ (a, x)` 使 `2·(f(x) − f(a) − f'(a)(x − a)) = f''(ξ)·(x − a)²`。 對 `g(t) = f(x) − f(t) − f'(t)(x − t) − M(x − t)²`（`M` 使 `g(a) = 0`）用 Rolle 定理： `g'(t) = (x − t)(2M − f''(t))`。 |

### 冪函數的導數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.deriv_npow`** | 定理 | **`(xⁿ)' = n·xⁿ⁻¹`**（`n = 0` 時右邊為 `0`）。 |
| **`RealAnalysis.IVT`** | 定理 | **中間值定理**：`f` 在 `[a,b]` 連續、`f a ≤ c ≤ f b`，則存在 `x ∈ [a,b]` 使 `f x = c`。 |

### Darboux 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.lt_right_of_deriv_neg` | 定理 | 差商在 `a` 右側為負 ⇒ 右側某點的函數值比 `f a` 小（`f'(a) < 0` 的局部意義）。 |
| `RealAnalysis.lt_left_of_deriv_pos` | 定理 | 對稱版本：`g'(b) > 0` ⇒ `b` 左側某點的函數值比 `g b` 小。 |
| **`RealAnalysis.darboux`** | 定理 | **Darboux 定理**：導函數具有中間值性質（即使不連續）。 `f` 在 `[a, b]` 上可微、`f'(a) < c < f'(b)` ⇒ 存在 `x ∈ (a, b)` 使 `f'(x) = c`。 `g(x) = f(x) − cx` 的最小值不在端點，再用 Fermat 引理。 |

### 一維不動點定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.fixed_point`** | 定理 | **一維不動點定理**（Brouwer 的一維版）：連續的 `f : [a, b] → [a, b]` 必有不動點。 對 `h(x) = x − f(x)` 用中間值定理：`h(a) ≤ 0 ≤ h(b)`。 |

### Heine–Cantor：閉區間上連續 ⇒ 均勻連續

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.UniformContinuousOn`** | 定義 | 在 `[a,b]` 上**均勻連續**：同一個 `δ` 對區間內所有點都有效。 |
| `RealAnalysis.near_pair` | 定理 | 輔助：`x` 在 `(s − d, s]`、`y, z ≤ t < s + d`、`z ≥ x`、`\|y − z\| < d` ⇒ `y`、`z` 都落在 `(s − 2d, s + 2d)`。 |
| **`RealAnalysis.heine_cantor`** | 定理 | **Heine–Cantor 定理**：在閉區間 `[a,b]` 上連續的實函數均勻連續。 以 `P x =`「`[a, x]` 上存在共同的 `δ`」套用 `interval_induction`： 在 `s` 附近用連續性的 `δ₀`（誤差 `ε/2`），把共同的 `δ` 往右延拓。 |

---

## 76. Minilib.InverseFun

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.inverse_function`** | 定理 | **實數的反函數定理**。 |

---

## 77. Minilib.Sqrt

### 非負數的平方比較（泛型有序域）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.mul_self_le_mul_self` | 定理 | `0 ≤ x ≤ y ⇒ x² ≤ y²`。 |
| `LinearOrderedField.le_of_mul_self_le` | 定理 | `0 ≤ y` 且 `x² ≤ y²` ⇒ `x ≤ y`。 |
| `LinearOrderedField.eq_of_mul_self_eq` | 定理 | 非負數平方相等則相等。 |
| `LinearOrderedField.mul_mul_self` | 定理 | `(xy)² = x²y²`。 |
| **`LinearOrderedField.lagrange`** | 定理 | **二維 Lagrange 恆等式**：`(a²+b²)(c²+d²) = (ac+bd)² + (ad−bc)²`。 |
| `LinearOrderedField.cauchy_schwarz_sq` | 定理 | `(ac+bd)² ≤ (a²+b²)(c²+d²)`（Cauchy–Schwarz 的平方形式）。 |

### 平方根

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Real.exists_sqrt`** | 定理 | **平方根存在**：`0 ≤ a ⇒ ∃ r ≥ 0, r² = a`（IVT 用在 `x ↦ x²`、`[0, a+1]`）。 |
| `Real.sqrt` | 定義 | 平方根（`a < 0` 時為 `0`）。 |
| `Real.sqrt_nonneg` | 定理 |  |
| `Real.mul_self_sqrt` | 定理 | `√a · √a = a`（`a ≥ 0`）。 |
| **`Real.sqrt_eq_of`** | 定理 | **唯一性**：非負的 `r` 滿足 `r² = a` 就是 `√a`。 |
| `Real.sqrt_mul_self` | 定理 | `√(x²) = x`（`x ≥ 0`）。 |
| `Real.sqrt_mul_self_eq_abs` | 定理 | `√(x²) = \|x\|`。 |
| `Real.sqrt_zero` | 定理 |  |
| `Real.sqrt_one` | 定理 |  |
| `Real.sqrt_mul` | 定理 | `√(ab) = √a · √b`（`a, b ≥ 0`）。 |
| `Real.sqrt_le_sqrt` | 定理 | 平方根保序。 |
| `Real.eq_zero_of_sqrt_eq_zero` | 定理 | `√a = 0 ⇒ a = 0`（`a ≥ 0`）。 |
| `Real.mul_self_sqrt_two` | 定理 | √2 的平方是 2（`sqrt2_exists` 的另一條路）。 |

### Cauchy–Schwarz 與 Minkowski（二維）

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Real.cauchy_schwarz`** | 定理 | **Cauchy–Schwarz**：`ac + bd ≤ √(a²+b²) · √(c²+d²)`。 |
| **`Real.sqrt_add_le`** | 定理 | **Minkowski（三角）不等式**： `√((a+c)² + (b+d)²) ≤ √(a²+b²) + √(c²+d²)`。 |

### 二次方程

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Real.complete_square` | 定理 | 配方：`4a(ax² + bx + c) = (2ax + b)² − (b² − 4ac)`。 |
| **`Real.quadratic_formula`** | 定理 | **二次方程求根公式**：`a ≠ 0`、`D = b² − 4ac ≥ 0` 時， `ax² + bx + c = 0 ⇔ x = (−b + √D)/(2a) ∨ x = (−b − √D)/(2a)`。 由任意域的 `Field.quadratic_eq_zero_iff` 取 `s = √D` 得到。 |

### √2 是無理數、算幾不等式

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Real.sqrt_prime_irrational`** | 定理 | **√p 是無理數**（`p` 質數）：對任何自然數 `x, y`（`y ≠ 0`），`x/y ≠ √p`。 |
| **`Real.sqrt_two_irrational`** | 定理 | **√2 是無理數**：對任何自然數 `p, q`（`q ≠ 0`），`p/q ≠ √2`。 |
| `Real.le_of_sub_nonneg` | 定理 | `0 ≤ a − b` ⇒ `b ≤ a`。 |
| **`Real.am_gm`** | 定理 | **算幾不等式**：`a, b ≥ 0` ⇒ `2√(ab) ≤ a + b`（由 `(√a − √b)² ≥ 0`）。 |

---

## 78. Minilib.SqrtIrrational

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`NumberTheory.sq_of_mul_self_eq`** | 定理 | **`x² = n·y²`（`y ≠ 0`）⇒ `n` 是完全平方**。 |
| **`Real.sqrt_irrational`** | 定理 | **`x/y = √n` ⇒ `n` 是完全平方**（即非平方數的平方根是無理數）。 |

---

## 79. Minilib.Convex

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.ConvexOn`** | 定義 | 在 `[a, b]` 上**凸**（兩點 Jensen 不等式）。 |
| `RealAnalysis.mvt_between'` | 定理 | 均值定理（保留 `c` 在子區間 `(x, y)` 內的資訊）。 |
| **`RealAnalysis.convex_of_deriv_mono`** | 定理 | **導數遞增 ⇒ 凸**：設 `z = t·x + (1 − t)·y`，在 `[x, z]`、`[z, y]` 各用一次均值定理得 `c₁ < z < c₂`， 於是 `t·f(x) + (1 − t)·f(y) − f(z) = t(1 − t)(y − x)(f'(c₂) − f'(c₁)) ≥ 0`。 |
| **`RealAnalysis.convex_of_deriv2_nonneg`** | 定理 | **二階導數非負 ⇒ 凸**：`f'' ≥ 0` 使 `f'` 遞增，再用 `convex_of_deriv_mono`。 |
| **`RealAnalysis.jensen_midpoint`** | 定理 | **Jensen（中點形式）**：凸函數滿足 `f((x + y)/2) ≤ (f(x) + f(y))/2`。 |

---

## 80. Minilib.Sequence

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.SeqTendsTo` | 定義 | 數列 `u` 收斂到 `L`：`∀ ε > 0, ∃ N, ∀ n ≥ N, \|uₙ − L\| < ε`。 |
| `LinearOrderedField.seq_const` | 定理 |  |
| `LinearOrderedField.seq_add` | 定理 | 和的極限。 |
| `LinearOrderedField.seq_neg` | 定理 | 負的極限。 |
| `LinearOrderedField.seq_lt_false` | 定理 | 輔助：`L < M` 時不可能同時收斂到 `L` 與 `M`。 |
| **`LinearOrderedField.seq_unique`** | 定理 | **數列極限唯一**。 |
| `LinearOrderedField.seq_const_mul` | 定理 | 常數倍的極限：`uₙ → L` ⇒ `c·uₙ → c·L`。 |
| `LinearOrderedField.seq_shift` | 定理 | 平移：`uₙ → L` ⇒ `uₙ₊₁ → L`。 |
| **`LinearOrderedField.seq_squeeze`** | 定理 | **夾擠定理（數列）**：`uₙ ≤ vₙ ≤ wₙ`，`uₙ → L` 且 `wₙ → L` ⇒ `vₙ → L`。 |
| `LinearOrderedField.mono_le` | 定理 | 遞增數列：逐項遞增 ⇒ 整體遞增。 |

### 數列與函數極限的橋

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`LinearOrderedField.tendsTo_seq`** | 定理 | **數列刻劃（函數極限 ⇒ 數列極限）**：`f x → L`（`x → a`）， `uₙ → a` 且 `uₙ ≠ a`，則 `f(uₙ) → L`。 |
| **`LinearOrderedField.continuousAt_seq`** | 定理 | **連續 ⇒ 保持數列收斂**：`f` 在 `a` 連續、`uₙ → a`，則 `f(uₙ) → f(a)` （不需 `uₙ ≠ a`：`uₙ = a` 的項誤差為零）。 |

### Cauchy 數列

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`LinearOrderedField.IsCauchy`** | 定義 | **Cauchy 數列**：`∀ ε > 0, ∃ N, ∀ m, n ≥ N, \|uₘ − uₙ\| < ε`。 |
| **`LinearOrderedField.cauchy_of_tendsTo`** | 定理 | **收斂 ⇒ Cauchy**。 |
| `LinearOrderedField.runMax` | 定義 | 前 `n + 1` 項絕對值的最大值。 |
| `LinearOrderedField.le_runMax` | 定理 |  |
| **`LinearOrderedField.cauchy_bounded`** | 定理 | **Cauchy ⇒ 有界**：取 `ε = 1` 的 `N`，界為 `max(前 N 項, \|u_N\| + 1)`。 |
| **`RealAnalysis.seq_inv_nat`** | 定理 | **`1/(n+1) → 0`**（Archimedean 性質）。 |
| **`RealAnalysis.monotone_convergence`** | 定理 | **單調收斂定理**：遞增且有上界的實數列收斂（極限為上確界，且是一個上界）。 |
| **`RealAnalysis.antitone_convergence`** | 定理 | **單調收斂定理（遞減版）**：遞減且有下界的實數列收斂。 |
| **`RealAnalysis.continuousAt_of_seq`** | 定理 | **連續的數列刻劃（反方向）**：若每個收斂到 `a` 的數列 `uₙ` 都使 `f(uₙ) → f(a)`， 則 `f` 在 `a` 連續。反證：不連續時對每個 `n` 取 `\|xₙ − a\| < 1/(n+1)` 而 `\|f(xₙ) − f(a)\| ≥ ε` 的點（`Classical.choose`），得到矛盾。 |
| **`RealAnalysis.continuousAt_iff_seq`** | 定理 | **連續的數列刻劃**：`f` 在 `a` 連續 ⇔ 每個 `uₙ → a` 都有 `f(uₙ) → f(a)`。 |

### Bolzano–Weierstrass 與 Cauchy 判準

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.limsup_exists`** | 定理 | **上極限的兩個性質**：有界數列有 `L` 使得 （a）對每個 `ε`，有無限多項 `> L − ε`；（b）對每個 `ε`，從某項起都 `< L + ε`。 `L` 取 `{x \| 有無限多項 ≥ x}` 的上確界。 |
| **`RealAnalysis.bolzano_weierstrass`** | 定理 | **Bolzano–Weierstrass（聚點形式）**：有界數列有聚點—— 對每個 `ε > 0` 與 `N`，都有 `n ≥ N` 使 `\|uₙ − L\| < ε`。 |
| **`RealAnalysis.tendsTo_of_cauchy`** | 定理 | **Cauchy ⇒ 收斂**（實數的完備性）：Cauchy 數列有界，取其聚點 `L`，再用 Cauchy 性質收斂到 `L`。 |
| **`RealAnalysis.cauchy_iff`** | 定理 | **Cauchy 判準**：實數列收斂 ⇔ 是 Cauchy 數列。 |

---

## 81. Minilib.UniformLimit

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearOrderedField.UnifConv` | 定義 | `Fₙ → f` 一致收斂（在整個定義域上）。 |
| **`LinearOrderedField.continuousAt_of_unif`** | 定理 | **一致收斂的極限在 `x` 連續**。 |
| `LinearOrderedField.continuousOn_of_unif` | 定理 | 區間版：每個 `Fₙ` 在 `[a, b]` 上連續 ⇒ `f` 也是。 |

---

## 82. Minilib.ArzelaAscoli

### 子列指標

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ArzelaAscoli.StrictInc` | 定義 | 子列指標：逐步嚴格遞增的 `φ : Nat → Nat`。 |
| `ArzelaAscoli.strictInc_id` | 定理 | 恆等指標是子列指標。 |
| **`ArzelaAscoli.StrictInc.le_of_le`** | 定理 | **子列指標單調**：`m ≤ n ⇒ φ m ≤ φ n`。 |
| **`ArzelaAscoli.StrictInc.lt_of_lt`** | 定理 | **子列指標嚴格單調**：`m < n ⇒ φ m < φ n`。 |
| **`ArzelaAscoli.StrictInc.le_apply`** | 定理 | **子列指標不小於恆等**：`n ≤ φ n`。 |
| `ArzelaAscoli.StrictInc.comp` | 定理 | 子列指標的複合仍是子列指標。 |
| **`ArzelaAscoli.seqTendsTo_comp_inc`** | 定理 | **收斂數列的子列收斂到同一極限**。 |

### 從聚點抽收斂子列

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ArzelaAscoli.subseqOf` | 定義 | 依「下一步」函數遞迴造子列指標：`φ 0 = next 0 0`， `φ (n+1) = next (n+1) (φ n)`。 |
| **`ArzelaAscoli.exists_subseq_tendsTo_of_bounded`** | 定理 | **有界數列有收斂子列**（Bolzano–Weierstrass 的子列形式）： 由聚點 `L` 逐項挑 `\|u (φ n) − L\| < 1/(n+1)` 且 `φ` 嚴格遞增。 |
| **`ArzelaAscoli.exists_subseq_tendsTo_list`** | 定理 | **有限個點上同時收斂的子列**：`F` 在點表 `pts` 的每點逐點有界， 則有子列在每點都收斂（對點表歸納，逐點用 BW 抽子列再複合）。 |

### 有限 δ-網

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`ArzelaAscoli.exists_natCast_le_lt`** | 定理 | **取整**：`0 ≤ y` 時有自然數 `k` 使 `k ≤ y < k + 1`。 |
| **`ArzelaAscoli.exists_net`** | 定理 | **`[a, b]` 的有限 `δ`-網**：有限點表，點都在 `[a, b]` 內， 且 `[a, b]` 中每點與某網點距離 `< δ`。 |

### 等度連續與一致收斂（區間版）

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`ArzelaAscoli.EquicontinuousOn`** | 定義 | **一致等度連續**：`δ` 與 `n` 及點都無關。 |
| **`ArzelaAscoli.PointwiseBoundedOn`** | 定義 | **逐點有界**：每點 `x ∈ [a, b]` 處數列 `F n x` 有界（界可依賴 `x`）。 |
| **`ArzelaAscoli.UnifConvOn`** | 定義 | **在 `[a, b]` 上一致收斂**。 |
| `ArzelaAscoli.clamp` | 定義 | 把 `x` 夾進 `[a, b]`（極限函數的延拓用）。 |
| **`ArzelaAscoli.clamp_mem`** | 定理 | **clamp 的值落在 `[a, b]`**。 |
| **`ArzelaAscoli.clamp_eq_of_mem`** | 定理 | **區間內的點 clamp 後不變**。 |
| **`ArzelaAscoli.abs_clamp_sub_le`** | 定理 | **clamp 不放大到區間內點的距離**：`x₀ ∈ [a, b]` 時 `\|clamp y − x₀\| ≤ \|y − x₀\|`。 |

### 巢狀子列與對角線

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ArzelaAscoli.netPts` | 定義 | 第 `m` 層的 `1/(m+1)`-網（由 `exists_net` 選定）。 |
| **`ArzelaAscoli.netPts_spec`** | 定理 | **`netPts` 是 `1/(m+1)`-網**。 |
| `ArzelaAscoli.nestedSubseq` | 定義 | 巢狀子列：第 `m+1` 層是第 `m` 層再複合 `step` 選出的子列。 |
| **`ArzelaAscoli.nestedSubseq_inc`** | 定理 | **巢狀子列每層都是子列指標**（若 `step` 選出的都是）。 |
| **`ArzelaAscoli.nestedSubseq_factor`** | 定理 | **深層是淺層的子列**：`m ≤ k` 時 `Φ k = Φ m ∘ θ`，`θ` 為子列指標。 |
| **`ArzelaAscoli.exists_N_cauchy_list`** | 定理 | **有限點表上一致 Cauchy 的門檻**：在每點收斂 ⇒ 有共同的 `N` 使所有網點處 `i, j ≥ N` 時函數值差 `< ε`。 |
| **`ArzelaAscoli.exists_unifCauchy_subseq`** | 定理 | **一致 Cauchy 子列存在**（Arzelà–Ascoli 的核心）： 等度連續 + 逐點有界 ⇒ 有子列在 `[a, b]` 上一致 Cauchy。 |
| **`ArzelaAscoli.arzela_ascoli`** | 定理 | **Arzelà–Ascoli 定理**：`[a, b]` 上一致等度連續且逐點有界的函數列 有子列在 `[a, b]` 上一致收斂，極限函數在 `[a, b]` 上連續 （以 clamp 延拓到全直線）。 |

---

## 83. Minilib.TermwiseSeries

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.abs_sub_swapR` | 定理 |  |
| `RealAnalysis.UnifOnI` | 定義 | 在 `[a, b]` 上一致收斂。 |
| `RealAnalysis.tail_bound` | 定理 |  |
| **`RealAnalysis.mtest`** | 定理 | **Weierstrass M 判別法**。 |
| `RealAnalysis.continuousAt_of_unifOn` | 定理 | 連續函數的一致極限在內點連續。 |
| **`RealAnalysis.integral_unif`** | 定理 | **逐項積分**：一致收斂 ⇒ `∫ Fₙ → ∫ f`。 |
| `RealAnalysis.hasDerivAt_local` | 定理 | 局部相等的函數有相同的導數。 |
| `RealAnalysis.unifOn_restrict` | 定理 |  |
| **`RealAnalysis.deriv_of_unif`** | 定理 | **逐項微分**。 |

### 冪級數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.cont_poly` | 定理 |  |
| `RealAnalysis.abs_pow_le` | 定理 |  |
| **`RealAnalysis.power_series`** | 定理 | **冪級數**：`Σ \|aₙ\| Rⁿ < ∞` ⇒ `Σ aₙxⁿ` 在 `[−R, R]` 上一致收斂，且在 `(−R, R)` 連續。 |
| `RealAnalysis.deriv_poly` | 定理 |  |
| `RealAnalysis.cont_dpoly` | 定理 |  |
| **`RealAnalysis.power_deriv`** | 定理 | **冪級數可以逐項微分**：再加 `Σ n\|aₙ\|Rⁿ⁻¹ < ∞`。 |

---

## 84. Minilib.Series

### 數列的兩個序性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.lim_le_of_le` | 定理 | 數列每項 `≤ T` 且收斂到 `S` ⇒ `S ≤ T`。 |
| `Series.le_lim_of_mono` | 定理 | 遞增數列收斂到 `L` ⇒ 每項 `≤ L`。 |

### 部分和與級數和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.partialSum` | 定義 | 前 `n` 項和 `u₀ + ⋯ + uₙ₋₁`。 |
| `Series.HasSum` | 定義 | 級數 `Σ uₙ` 的和是 `S`：部分和收斂到 `S`。 |
| `Series.hasSum_unique` | 定理 | 級數和唯一。 |
| `Series.partialSum_mono` | 定理 | 非負項 ⇒ 部分和遞增。 |
| `Series.partialSum_congr` | 定理 | 逐項相等 ⇒ 部分和相等。 |
| `Series.partialSum_sub` | 定理 | 部分和對減法線性。 |
| **`Series.hasSum_of_nonneg_bdd`** | 定理 | **非負且部分和有界 ⇒ 收斂**（單調收斂定理）。 |
| **`Series.hasSum_of_le`** | 定理 | **比較判別法**：`0 ≤ uₙ ≤ vₙ` 且 `Σ vₙ = T` ⇒ `Σ uₙ` 收斂，和 `≤ T`。 |
| **`Series.hasSum_of_abs`** | 定理 | **絕對收斂 ⇒ 收斂**：`Σ \|uₙ\|` 收斂 ⇒ `Σ uₙ` 收斂。 拆成正部 `max uₙ 0` 與負部 `max (−uₙ) 0`，兩者都被 `\|uₙ\|` 控制。 |
| **`Series.hasSum_of_ratio_half`** | 定理 | **比值判別法（1/2 版）**：非負項，且從第 `N` 項起 `2·uₙ₊₁ ≤ uₙ` ⇒ 收斂。 不變量：`Sₙ + 2uₙ` 從 `N` 起遞減，所以部分和以 `S_N + 2u_N` 為上界。 |
| **`Series.hasSum_of_ratio_le`** | 定理 | **比值判別法**（一般比值 `r < 1`）：非負項，且從第 `N` 項起 `uₙ₊₁ ≤ r·uₙ` ⇒ 收斂。 令 `c = 1 − r > 0`，不變量 `c·Sₙ + uₙ` 從 `N` 起遞減，所以部分和有界。 |
| **`Series.ratio_test`** | 定理 | **比值判別法（極限形式）**：正項，且 `uₙ₊₁/uₙ → L < 1` ⇒ `Σ uₙ` 收斂。 取 `r = L + (1 − L)/2`，從某項起比值 `< r`，再用 `hasSum_of_ratio_le`。 |
| **`Series.ratio_test_abs`** | 定理 | **比值判別法（絕對值、極限形式）**：`aₙ ≠ 0` 且 `\|aₙ₊₁\|/\|aₙ\| → L < 1` ⇒ `Σ aₙ` 收斂（絕對收斂）。 |
| **`Series.gauss_sum`** | 定理 | **等差數列求和（Gauss）**：`2·(0 + 1 + ⋯ + n) = n(n + 1)`。 |
| **`Series.sum_odd`** | 定理 | **奇數和**：`1 + 3 + ⋯ + (2n − 1) = n²`。 |
| `Series.six_eq` | 定理 | `6 = 1 + 1 + 1 + 1 + 1 + 1`。 |
| `Series.sum_sq_step` | 定理 | 平方和的歸納步：`(x + 2)(2(x + 1) + 1) = x(2x + 1) + 6(x + 1)`。 |
| **`Series.sum_sq`** | 定理 | **平方和**：`6·(0² + 1² + ⋯ + n²) = n(n + 1)(2n + 1)`。 |

### n 維 Cauchy–Schwarz

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.partialSum_add` | 定理 |  |
| `Series.partialSum_const_mul` | 定理 |  |
| `Series.partialSum_nonneg` | 定理 |  |
| `Series.partialSum_zero` | 定理 |  |
| `Series.eq_zero_of_partialSum_eq_zero` | 定理 | 非負項的和為零 ⇒ 前 `n` 項都是零。 |
| `Series.partialSum_congr_lt` | 定理 | 只有前 `n` 項相等也足以讓部分和相等。 |
| **`Series.cauchy_schwarz_sum`** | 定理 | **n 維 Cauchy–Schwarz**：`(Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)`。 判別式法：`Σ(aᵢt + bᵢ)² = At² + 2Bt + C ≥ 0`，取 `t = −B/A`。 |

### 交錯級數判別法

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.npow_neg_one_even` | 定理 | `(−1)²ⁿ = 1`。 |
| `Series.npow_neg_one_odd` | 定理 | `(−1)²ⁿ⁺¹ = −1`。 |
| **`Series.alternating_series`** | 定理 | **交錯級數判別法（Leibniz）**：`aₙ ≥ 0` 遞減且 `aₙ → 0` ⇒ `Σ (−1)ⁿ aₙ` 收斂。 偶數項部分和遞增、奇數項部分和遞減且夾住前者，兩者收斂到同一極限。 |

### 指數函數 `exp`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.expTerm` | 定義 | `exp` 的第 `n` 項 `xⁿ/n!`（遞迴：`t₀ = 1`，`tₙ₊₁ = tₙ · x/(n+1)`）。 |
| `Series.natCast_succ_pos` | 定理 |  |
| `Series.expTerm_nonneg` | 定理 | `x ≥ 0` ⇒ 每項非負。 |
| `Series.abs_expTerm` | 定理 | `\|xⁿ/n!\| = \|x\|ⁿ/n!`。 |
| `Series.expTerm_ratio` | 定理 | 比值條件：`y ≥ 0` 時，從某項起 `2·tₙ₊₁ ≤ tₙ`。 |
| **`Series.exp_summable`** | 定理 | **指數級數收斂**（對所有實數 `x`）：比值判別法＋絕對收斂。 |
| **`Series.exp`** | 定義 | **指數函數** `exp x = Σ xⁿ/n!`。 |
| `Series.hasSum_exp` | 定理 |  |
| **`Series.exp_zero`** | 定理 | **`exp 0 = 1`**：除第一項外都是 0。 |
| `Series.partialSum_expTerm_two` | 定理 | 前兩項：`1 + x`。 |
| **`Series.one_add_le_exp`** | 定理 | **`x ≥ 0` ⇒ `1 + x ≤ exp x`**。 |
| `Series.one_le_exp` | 定理 | `x ≥ 0` ⇒ `exp x ≥ 1 > 0`。 |

### 幾何級數與調和級數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.abs_npow` | 定理 | `\|xⁿ\| = \|x\|ⁿ`。 |
| `Series.npow_tendsto_zero` | 定理 | `0 ≤ s < 1` ⇒ `sⁿ → 0`：遞減有界收斂到 `L`，且 `L = s·L`，所以 `L = 0`。 |
| `Series.partialSum_geom` | 定理 | 有限幾何和：`(Σ_{k<n} rᵏ)·(1 − r) = 1 − rⁿ`。 |
| **`Series.hasSum_geom`** | 定理 | **幾何級數**：`\|r\| < 1` ⇒ `Σ rⁿ = 1/(1 − r)`。 |
| `Series.partialSum_split` | 定理 | 部分和拆段：`S(n + m) = S(n) + Σ_{i<m} u(n + i)`。 |
| `Series.le_partialSum` | 定理 | 每項 `≥ c` ⇒ 前 `m` 項和 `≥ m·c`。 |
| `Series.harm` | 定義 | 調和級數的項 `1/(k + 1)`。 |
| `Series.harm_double` | 定理 | `H(2n) ≥ H(n) + 1/2`（`n ≥ 1`）：後半段的 `n` 項都 `≥ 1/(2n)`。 |
| `Series.harm_pow_two` | 定理 | `H(2ᵏ) ≥ 1 + k/2`。 |
| **`Series.harmonic_diverges`** | 定理 | **調和級數發散**：`Σ 1/(k + 1)` 不收斂。 |

---

## 85. Minilib.InvSquares

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.invSq` | 定義 | `1/(k + 1)²`。 |
| `Series.invSq_nonneg` | 定理 |  |
| `Series.partialSum_invSq_le` | 定理 |  |
| **`Series.invSq_summable`** | 定理 | **`Σ 1/(k + 1)²` 收斂，且和 `≤ 2`**。 |

---

## 86. Minilib.QMAM

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.partialSum_sq_dev` | 定理 |  |
| **`Series.sq_sum_le`** | 定理 | **`(Σ aₖ)² ≤ n·Σ aₖ²`**。 |

---

## 87. Minilib.AMHM

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.add_inv_ge_two` | 定理 |  |
| `Series.cross_sum_ge` | 定理 |  |
| **`Series.am_hm`** | 定理 | **`n² ≤ (Σ aₖ)(Σ 1/aₖ)`**。 |

---

## 88. Minilib.ChebyshevSum

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.partialSum_cross` | 定理 |  |
| **`Series.chebyshev_sum`** | 定理 | **Chebyshev 和不等式** `(Σ aₖ)(Σ bₖ) ≤ n·Σ aₖbₖ`（`a`、`b` 同向遞增）。 |

---

## 89. Minilib.Cesaro

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.partialSum_const` | 定理 |  |
| `Series.abs_partialSum_tail` | 定理 | 尾段估計：`m ≥ N` 且 `k ≥ N` 時 `\|dₖ\| ≤ δ` ⇒ `\|Σ_{k<m} dₖ\| ≤ Σ_{k<N} \|dₖ\| + m·δ`。 |
| **`Series.cesaro`** | 定理 | **Cesàro 平均** `aₙ → L` ⇒ `(Σ_{k ≤ n} aₖ)/(n + 1) → L`。 |

---

## 90. Minilib.JensenN

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.convex_two` | 定理 | 凸函數的兩點形式（任意順序、`t ∈ [0, 1]`）。 |
| `RealAnalysis.wsum_bounds` | 定理 |  |
| `RealAnalysis.partialSum_pos` | 定理 |  |
| **`RealAnalysis.jensen_n`** | 定理 | **`n` 點 Jensen 不等式** `W·f(Σ wₖpₖ / W) ≤ Σ wₖ f(pₖ)`。 |
| **`RealAnalysis.jensen_n_one`** | 定理 | **Jensen（權重和為 1）** `f(Σ wₖpₖ) ≤ Σ wₖ f(pₖ)`。 |

---

## 91. Minilib.Topology

### 開集

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Topology.IsOpen` | 定義 | 開集：每點 `x ∈ U` 都有 `δ > 0` 使 `dist y x < δ ⇒ y ∈ U`。 |
| `Topology.isOpen_univ` | 定理 |  |
| `Topology.isOpen_empty` | 定理 |  |
| `Topology.isOpen_inter` | 定理 | 兩個開集的交是開集（取較小的半徑）。 |
| `Topology.isOpen_iUnion` | 定理 | 任意多個開集的併是開集。 |
| **`Topology.isOpen_ball`** | 定理 | **開球是開集**：`{z \| \|z − c\| < r}`。 |

### 閉集

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Topology.IsClosed` | 定義 | 閉集：補集是開集。 |

### 連續 ⇔ 開集的原像是開集

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Topology.continuous_iff_isOpen_preimage`** | 定理 | **連續 ⇔ 開集的原像是開集**。 |

### 實數：閉集、Heine–Borel、緊集上的最大值

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Topology.isClosed_Icc` | 定理 | 閉區間 `[a, b]` 是閉集。 |
| **`Topology.mem_of_tendsTo`** | 定理 | **閉集包含其中數列的極限**。 |
| **`Topology.heine_borel`** | 定理 | **Heine–Borel（數列版）**：有界閉集中的數列有聚點，且聚點在集合內。 |
| `Topology.lt_of_continuousAt` | 定理 | 連續點附近：`\|y − L\| < δ ⇒ f y < f L + ε`（含 `y = L`）。 |
| **`Topology.exists_max`** | 定理 | **緊集上的最大值定理**：有界閉集 `S` 非空、`f` 在 `S` 上連續 ⇒ `f` 在 `S` 上取到最大值。 |

---

## 92. Minilib.GenTopology

| 名稱 | 種類 | 說明 |
|---|---|---|
| `TopSp.sUnion` | 定義 | 集合族的聯集 `⋃₀ S`。 |
| **`TopSp.TopSpace`** | 結構 | **拓樸空間**。 |
| `TopSp.TopSpace.open_empty` | 定理 |  |
| `TopSp.TopSpace.open_union` | 定理 |  |
| `TopSp.TopSpace.IsClosed` | 定義 | 閉集：補集是開集。 |
| `TopSp.TopSpace.lUnion` | 定義 | 串列中有限多個集合的聯集。 |
| **`TopSp.TopSpace.IsCompact`** | 定義 | **緊緻**：每個開覆蓋都有有限子覆蓋。 |
| **`TopSp.TopSpace.IsHausdorff`** | 定義 | **Hausdorff**：相異兩點可用不交開集分開。 |
| **`TopSp.Continuous`** | 定義 | **連續**：開集的原像是開集。 |
| `TopSp.continuous_comp` | 定理 |  |
| `TopSp.continuous_id` | 定理 |  |
| `TopSp.mem_lUnion` | 定理 |  |
| **`TopSp.compact_image`** | 定理 | **緊緻集的連續像是緊緻**。 |
| **`TopSp.compact_of_closed_subset`** | 定理 | **緊緻集的閉子集是緊緻**。 |
| `TopSp.lInter` | 定義 | 串列中開集的交集（空串列為全集）。 |
| `TopSp.open_lInter` | 定理 |  |
| `TopSp.mem_lInter` | 定理 |  |
| **`TopSp.closed_of_compact`** | 定理 | **Hausdorff 空間中的緊緻集是閉集**。 |
| **`TopSp.metricTop`** | 定義 | **度量拓樸**：帶距離的空間（`Topology.IsOpen`）是拓樸空間。 |

---

## 93. Minilib.CompactInterval

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.compact_Icc`** | 定理 | **`[a, b]` 是緊緻的**。 |
| **`TopSp.subspace`** | 定義 | **子空間拓樸**：`A` 上的開集是某個開集與 `A` 的交（以 `Subtype` 表示）。 |
| `TopSp.continuous_val` | 定理 | 子集包含映射連續。 |

---

## 94. Minilib.Connected

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.IsConnected`** | 定義 | **連通**。 |
| **`TopSp.connected_image`** | 定理 | **連通集的連續像是連通的**。 |
| `TopSp.interval_in_U` | 定理 | `a ∈ U` 時的情形。 |
| **`TopSp.connected_Icc`** | 定理 | **`[a, b]` 是連通的**。 |

---

## 95. Minilib.ProdTop

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.prodTop`** | 定義 | **乘積拓樸**。 |
| `TopSp.continuous_fst` | 定理 |  |
| `TopSp.continuous_snd` | 定理 |  |
| **`TopSp.continuous_pair`** | 定理 | **乘積的泛性質**。 |
| **`TopSp.quotTop`** | 定義 | **商拓樸**。 |
| `TopSp.continuous_quot` | 定理 |  |
| **`TopSp.quot_universal`** | 定理 | **商拓樸的泛性質**：`g` 連續 ⇔ `g ∘ q` 連續。 |
| **`TopSp.PathConnected`** | 定義 | **道路連通**：任兩點都有連續路徑 `[0, 1] → K` 連接。 |
| **`TopSp.path_connected_connected`** | 定理 | **道路連通 ⇒ 連通**。 |

---

## 96. Minilib.MetricCompact

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.MetricSp`** | 類別 | **度量空間**。 |
| `TopSp.MetricSp.d_nonneg` | 定理 |  |
| `TopSp.MetricSp.Conv` | 定義 | 收斂。 |
| `TopSp.MetricSp.CauchyM` | 定義 | Cauchy。 |
| **`TopSp.MetricSp.SeqCompact`** | 定義 | **序列緊緻**。 |
| **`TopSp.MetricSp.TotBdd`** | 定義 | **完全有界**：對每個 `ε`，`K` 被有限多個 `ε`-球覆蓋（球心在 `K` 中）。 |
| `TopSp.MetricSp.phi_ge` | 定理 |  |
| **`TopSp.MetricSp.seqCompact_totBdd`** | 定理 | **序列緊緻 ⇒ 完全有界**。 |
| **`TopSp.MetricSp.seqCompact_complete`** | 定理 | **序列緊緻 ⇒ 完備**。 |

---

## 97. Minilib.UrysohnMetric

| 名稱 | 種類 | 說明 |
|---|---|---|
| `TopSp.MetricSp.ClosedM` | 定義 | 序列閉。 |
| `TopSp.MetricSp.ContM` | 定義 | 連續（到 `ℝ`）。 |
| `TopSp.MetricSp.distSet_ex` | 定理 |  |
| `TopSp.MetricSp.distSet` | 定義 | 到集合的距離。 |
| `TopSp.MetricSp.distSet_le` | 定理 |  |
| `TopSp.MetricSp.distSet_nonneg` | 定理 |  |
| `TopSp.MetricSp.distSet_approx` | 定理 |  |
| **`TopSp.MetricSp.distSet_lip`** | 定理 | **1-Lipschitz**：`d(x, A) ≤ d(x, y) + d(y, A)`。 |
| `TopSp.MetricSp.abs_distSet_sub` | 定理 |  |
| `TopSp.MetricSp.mem_of_distSet_zero` | 定理 | 閉集上 `d(x, A) = 0` ⇒ `x ∈ A`。 |
| `TopSp.MetricSp.quot_bound` | 定理 | 商的估計：`Q/2 ≤ P`、`\|aQ − bP\| ≤ 3tQ`、`6t < εQ` ⇒ `\|a/P − b/Q\| < ε`。 |
| **`TopSp.MetricSp.urysohn`** | 定理 | **Urysohn 引理**（度量空間）。 |

---

## 98. Minilib.FundamentalGroupPrep

### 連續性工具

| 名稱 | 種類 | 說明 |
|---|---|---|
| `TopSp.continuous_const` | 定理 | 常函數連續。 |
| `TopSp.continuous_prod_real` | 定理 | 實值函數在乘積上連續的 ε-δ 判準（盒子鄰域）。 |
| `TopSp.eps_delta_of_continuous_prod_real` | 定理 | 連續蘊含逐點 ε-δ（乘積定義域、實值）。 |
| `TopSp.continuous_prod_real_of_lip` | 定理 | Lipschitz 型估計蘊含連續（乘積定義域、實值）。 |
| `TopSp.continuous_affine` | 定理 | 仿射函數 `(s, t) ↦ a * s + b * t + c` 連續。 |
| `TopSp.abs_min_sub_le` | 定理 | `min` 的 Lipschitz 估計。 |
| `TopSp.continuous_min_prod` | 定理 | 兩個連續實值函數的 `min` 連續（乘積定義域）。 |
| `TopSp.mul_le_mul_of_nonneg` | 定理 | 非負情形的乘積單調性。 |
| `TopSp.continuous_mul_prod` | 定理 | 兩個連續實值函數的乘積連續（乘積定義域）。 |
| `TopSp.continuous_add_prod` | 定理 | 兩個連續實值函數的和連續（乘積定義域）。 |
| `TopSp.continuous_affine_one` | 定理 | 一元仿射函數 `t ↦ a * t + b` 連續。 |
| `TopSp.isOpen_lt` | 定理 | `{t \| t < c}` 是開集。 |
| `TopSp.isOpen_gt` | 定理 | `{t \| c < t}` 是開集。 |
| **`TopSp.continuous_paste_one`** | 定理 | **貼合引理（一元）**：在 `c` 兩側分別連續且在 `c` 相接，則整體連續。 |
| **`TopSp.continuous_paste_snd`** | 定理 | **貼合引理（乘積、第二座標）**：在 `t = c` 兩側分別連續且相接，則整體連續。 |
| **`TopSp.continuous_paste_fst`** | 定理 | **貼合引理（乘積、第一座標）**：由第二座標版經交換座標得到。 |
| `TopSp.continuous_sub_const` | 定理 | `t ↦ t - a` 連續。 |
| `TopSp.continuous_const_sub` | 定理 | `t ↦ a - t` 連續。 |

---

## 99. Minilib.FundamentalGroup

### Moore 道路

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.Path`** | 結構 | **Moore 道路**：長度 `length ≥ 0`，`t ≤ 0` 停在起點 `x`，`t ≥ length` 停在終點 `y`。 |
| `TopSp.Path.constPath` | 定義 | 常值道路（長度 0）。 |
| **`TopSp.Path.concat`** | 定義 | **串接**：先走 `p`（長度 `p.length`），再走 `q`；總長度相加。 |
| **`TopSp.Path.reverse`** | 定義 | **反向道路**：沿 `p` 倒著走。 |
| **`TopSp.Path.delay`** | 定義 | **延遲**：先在起點等 `a ≥ 0`，再走 `p`。 |
| `TopSp.Path.concat_assoc` | 定理 | 串接結合律（逐點相等，Moore 道路的優點）。 |
| `TopSp.Path.const_concat` | 定理 | 左單位元：常值道路串接 `p` 等於 `p`（逐點相等）。 |
| `TopSp.Path.concat_const` | 定理 | 右單位元：`p` 串接常值道路等於 `p`（逐點相等）。 |
| `TopSp.Path.reverse_reverse` | 定理 | 反向的反向是原道路。 |

### 同倫

| 名稱 | 種類 | 說明 |
|---|---|---|
| `TopSp.clamp01` | 定義 | 把參數夾進 `[0, 1]`。 |
| `TopSp.clamp01_nonneg` | 定理 |  |
| `TopSp.clamp01_le_one` | 定理 |  |
| `TopSp.clamp01_of_mem` | 定理 |  |
| `TopSp.clamp01_zero` | 定理 |  |
| `TopSp.clamp01_one` | 定理 |  |
| `TopSp.abs_max_sub_le` | 定理 | `max` 的 Lipschitz 估計。 |
| `TopSp.continuous_max_prod` | 定理 | 兩個連續實值函數的 `max` 連續（乘積定義域）。 |
| `TopSp.continuous_neg_prod` | 定理 | 連續實值函數取負連續（乘積定義域）。 |
| `TopSp.continuous_fst_real` | 定理 | 第一座標（實值）連續。 |
| `TopSp.continuous_snd_real` | 定理 | 第二座標（實值）連續。 |
| `TopSp.continuous_const_real` | 定理 | 常值實值函數連續（乘積定義域）。 |
| `TopSp.continuous_clamp01_fst` | 定理 | `(s, t) ↦ clamp01 s` 連續。 |
| `TopSp.continuous_homotopy_comp` | 定理 | 同倫與連續參數函數合成仍連續。 |
| **`TopSp.PathHomotopic`** | 定義 | **道路同倫**（固定端點）：`H 0 = p`、`H 1 = q`，且每個 `H s` 都是 從 `x` 到 `y` 的 Moore 道路（共同長度上界 `L`）。 |
| `TopSp.PathHomotopic.refl` | 定理 | 同倫自反。 |
| `TopSp.PathHomotopic.symm` | 定理 | 同倫對稱。 |
| `TopSp.PathHomotopic.trans` | 定理 | 同倫傳遞（在 `s = 1/2` 貼合）。 |
| **`TopSp.delay_homotopic`** | 定理 | **等待時間不影響同倫類**：`p` 與延遲版同倫。 |
| `TopSp.concat_congr_right` | 定理 | 串接對第二個因子同倫相容。 |
| `TopSp.concat_congr_left` | 定理 | 串接對第一個因子同倫相容（經延遲把貼合點對齊）。 |
| **`TopSp.concat_congr`** | 定理 | **串接與同倫相容**。 |
| **`TopSp.concat_reverse_homotopic`** | 定理 | **逆元同倫**：`p` 串接反向道路同倫於常值道路（走一半再折返）。 |
| `TopSp.reverse_congr` | 定理 | 反向與同倫相容。 |

### 基本群

| 名稱 | 種類 | 說明 |
|---|---|---|
| `TopSp.loopSetoid` | 實例 | 迴路上的同倫等價關係。 |
| **`TopSp.FundamentalGroup`** | 定義 | **基本群** `π₁(T, x)`：基點 `x` 處迴路的同倫類。 |
| `TopSp.FundamentalGroup.mk` | 定義 | 迴路的同倫類。 |
| `TopSp.FundamentalGroup.mk_eq_of_homotopic` | 定理 | 同倫的迴路給出相同的基本群元素。 |
| `TopSp.FundamentalGroup.mul` | 定義 | 基本群的乘法（串接）。 |
| `TopSp.FundamentalGroup.one` | 定義 | 基本群的單位元（常值迴路）。 |
| `TopSp.FundamentalGroup.inv` | 定義 | 基本群的逆元（反向迴路）。 |
| `TopSp.FundamentalGroup.mk_mul` | 定理 |  |
| `TopSp.FundamentalGroup.mk_inv` | 定理 |  |
| **`TopSp.FundamentalGroup.group`** | 實例 | **基本群是群**。 |
| `TopSp.FundamentalGroup.mul_right_inv'` | 定理 | 右逆元律（由左逆元律導出，亦可直接由逆元同倫得到）。 |

### 可縮空間與誘導同態

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`TopSp.Contractible`** | 定義 | **可縮**：存在把整個空間連續收縮到基點 `x` 的同倫（基點不動）。 |
| `TopSp.loop_homotopic_const_of_contractible` | 定理 | 可縮空間中每個迴路都同倫於常值迴路。 |
| **`TopSp.fundamentalGroup_trivial_of_contractible`** | 定理 | **可縮空間的基本群平凡**。 |
| **`TopSp.contractible_real`** | 定理 | **實直線可縮**（直線同倫）。 |
| **`TopSp.fundamentalGroup_real_trivial`** | 定理 | **`π₁(ℝ)` 平凡**。 |
| `TopSp.mapPath` | 定義 | 連續映射把道路送到道路。 |
| `TopSp.mapPath_homotopic` | 定理 | 連續映射保持同倫。 |
| **`TopSp.mapFundamentalGroup`** | 定義 | **誘導同態**：連續映射（保基點）誘導基本群之間的映射。 |
| `TopSp.mapFundamentalGroup_one` | 定理 | 誘導映射保單位元。 |
| `TopSp.mapFundamentalGroup_mul` | 定理 | 誘導映射保乘法（故為群同態）。 |

---

## 100. Minilib.NormedSpace

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Functional.NormedVS`** | 類別 | **實賦範向量空間**。 |
| `Functional.NormedVS.sub` | 定義 | `u − v`。 |
| `Functional.NormedVS.smul_zero_eq` | 定理 |  |
| `Functional.NormedVS.neg_eq_smul` | 定理 |  |
| `Functional.NormedVS.norm_neg` | 定理 |  |
| `Functional.NormedVS.neg_add'` | 定理 |  |
| `Functional.NormedVS.neg_neg'` | 定理 |  |
| `Functional.NormedVS.norm_sub_comm` | 定理 |  |
| `Functional.NormedVS.norm_sub_le` | 定理 | 三角不等式（差的形式）：`‖u − w‖ ≤ ‖u − v‖ + ‖v − w‖`。 |
| **`Functional.NormedVS.abs_norm_sub_le`** | 定理 | **反三角不等式** `\|‖u‖ − ‖v‖\| ≤ ‖u − v‖`。 |
| `Functional.NormedVS.Tendsto` | 定義 | 數列收斂 `uₙ → L`。 |
| `Functional.NormedVS.Cauchy` | 定義 | Cauchy 數列。 |
| **`Functional.NormedVS.Complete`** | 定義 | **完備**（Banach 空間）：每個 Cauchy 數列都收斂。 |
| `Functional.NormedVS.sub_self'` | 定理 |  |
| `Functional.NormedVS.eq_of_norm_sub_zero` | 定理 |  |
| **`Functional.NormedVS.tendsto_unique`** | 定理 | **極限唯一**。 |
| **`Functional.NormedVS.cauchy_of_tendsto`** | 定理 | **收斂 ⇒ Cauchy**。 |
| **`Functional.NormedVS.BoundedLinear`** | 結構 | **有界線性算子**：線性且 `‖Tv‖ ≤ C‖v‖`。 |
| `Functional.NormedVS.BoundedLinear.map_sub` | 定理 |  |
| **`Functional.NormedVS.BoundedLinear.lipschitz`** | 定理 | **有界 ⇒ Lipschitz**：`‖Tu − Tv‖ ≤ C‖u − v‖`。 |
| **`Functional.NormedVS.BoundedLinear.comp`** | 定理 | **合成**：界相乘。 |
| **`Functional.realNormed`** | 實例 | **`ℝ` 是賦範向量空間**（`\|·\|`）。 |
| **`Functional.real_complete`** | 定理 | **`ℝ` 是 Banach 空間**。 |

---

## 101. Minilib.InnerProduct

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Functional.InnerVS`** | 類別 | **實內積空間**。 |
| `Functional.InnerVS.inner_add_right` | 定理 |  |
| `Functional.InnerVS.inner_smul_right` | 定理 |  |
| `Functional.InnerVS.inner_expand` | 定理 | `‖u + t v‖² = ‖u‖² + 2t⟨u,v⟩ + t²‖v‖²`。 |
| **`Functional.InnerVS.cauchy_schwarz`** | 定理 | **Cauchy–Schwarz** `⟨u,v⟩² ≤ ⟨u,u⟩⟨v,v⟩`。 |
| **`Functional.InnerVS.parallelogram`** | 定理 | **平行四邊形律**（`u − v` 寫成 `u + (−1)v`）。 |
| **`Functional.InnerVS.pythagoras`** | 定理 | **Pythagoras**：`⟨u,v⟩ = 0` ⇒ `‖u+v‖² = ‖u‖² + ‖v‖²`。 |
| `Functional.InnerVS.lsum` | 定義 | 有限線性組合 `Σ_{i<n} cᵢ eᵢ`。 |
| `Functional.InnerVS.inner_zero_left` | 定理 |  |
| `Functional.InnerVS.inner_lsum_left` | 定理 | `⟨Σ cᵢ eᵢ, w⟩ = Σ cᵢ ⟨eᵢ, w⟩`。 |
| `Functional.InnerVS.kronecker_sum` | 定理 |  |
| **`Functional.InnerVS.bessel`** | 定理 | **Bessel 不等式**：標準正交族 `Σ_{i<n} ⟨u, eᵢ⟩² ≤ ‖u‖²`。 |
| **`Functional.realInner`** | 實例 | **`ℝ` 是內積空間**（`⟨a, b⟩ = ab`）。 |

---

## 102. Minilib.BestApprox

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.InnerVS.inner_e_lsum` | 定理 | `⟨eᵢ, Σ dⱼeⱼ⟩ = dᵢ`（`i < n`）。 |
| `Functional.InnerVS.inner_lsum_lsum` | 定理 | `⟨Σ cᵢeᵢ, Σ dᵢeᵢ⟩ = Σ cᵢdᵢ`。 |
| **`Functional.InnerVS.dist_sq_expand`** | 定理 | **`‖u − Σ cᵢeᵢ‖² = ‖u‖² − Σ aᵢ² + Σ (cᵢ − aᵢ)²`**。 |
| **`Functional.InnerVS.best_approx`** | 定理 | **最佳逼近**：投影 `Pu = Σ⟨u, eᵢ⟩eᵢ` 是 `span{eᵢ}` 中離 `u` 最近的點。 |
| **`Functional.InnerVS.proj_orth`** | 定理 | **正交分解**：`u − Pu` 與每個 `eⱼ`（`j < n`）正交。 |

---

## 103. Minilib.BanachFixed

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.NormedVS.iter` | 定義 | 迭代 `Tⁿ x₀`。 |
| `Functional.NormedVS.dist_step` | 定理 |  |
| `Functional.NormedVS.dist_far` | 定理 |  |
| `Functional.NormedVS.norm_zero'` | 定理 |  |
| **`Functional.NormedVS.banach_fixed_point`** | 定理 | **Banach 不動點定理**：完備空間上的壓縮映射有唯一不動點，且迭代收斂到它。 |

---

## 104. Minilib.BanachSeries

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.NormedVS.vsum` | 定義 | 部分和 `u₀ + ⋯ + uₙ₋₁`。 |
| `Functional.NormedVS.sub_add_right` | 定理 |  |
| `Functional.NormedVS.norm_vsum_tail` | 定理 | `‖Σ_{n≤i<n+j} uᵢ‖ ≤ Σ_{n≤i<n+j} ‖uᵢ‖`。 |
| **`Functional.NormedVS.abs_convergent`** | 定理 | **絕對收斂 ⇒ 收斂**（Banach 空間）。 |

---

## 105. Minilib.BoundedOps

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.norm_zero''` | 定理 |  |
| `Functional.sub_add_cancel'` | 定理 |  |
| `Functional.tendsto_add` | 定理 |  |
| `Functional.smul_sub'` | 定理 |  |
| `Functional.tendsto_smul` | 定理 |  |
| `Functional.norm_le_of_tendsto` | 定理 | 範數的極限：`‖Tₙv − Tₘv‖ ≤ a` 對大 `m`、`Tₘv → L` ⇒ `‖Tₙv − L‖ ≤ a`。 |
| **`Functional.bl_complete`** | 定理 | **有界線性算子空間的完備性**。 |

### 算子範數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.IsBound` | 定義 | `C` 是 `T` 的界。 |
| `Functional.opNorm_ex` | 定理 |  |
| **`Functional.opNorm`** | 定義 | **算子範數** `‖T‖ = inf{C ≥ 0 : ‖Tu‖ ≤ C‖u‖}`。 |
| `Functional.opNorm_le` | 定理 |  |
| `Functional.opNorm_nonneg` | 定理 |  |
| **`Functional.bound_opNorm`** | 定理 | **`‖Tu‖ ≤ ‖T‖·‖u‖`**。 |
| **`Functional.opNorm_add`** | 定理 | **`‖S + T‖ ≤ ‖S‖ + ‖T‖`**。 |

---

## 106. Minilib.Baire

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.SeqClosed` | 定義 | 序列閉。 |
| `Functional.HasBall` | 定義 | `F` 含一個開球。 |
| `Functional.inv_succ_pos` | 定理 |  |
| `Functional.inv_succ_small` | 定理 |  |
| `Functional.open_compl` | 定理 | 閉集的補集是開的。 |
| `Functional.avoid_ball` | 定理 | 一步：在 `B(c, r)` 中取一個避開 `F` 的閉球。 |
| `Functional.pow2R` | 定義 | `2ᵏ`。 |
| `Functional.pow2R_ge` | 定理 |  |
| `Functional.baireSeq` | 定義 | 套疊球的序列。 |
| **`Functional.baire`** | 定理 | **Baire 範疇定理**。 |

---

## 107. Minilib.UniformBound

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.add_sub_cancel''` | 定理 |  |
| `Functional.level_closed` | 定理 | `Fₙ` 是閉集。 |
| **`Functional.uniform_boundedness`** | 定理 | **一致有界原理**。 |

---

## 108. Minilib.OpenMapping

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.Approx` | 定義 | `w` 可被 `T(B̄(0, n))` 任意逼近。 |
| `Functional.half_pos'` | 定理 |  |
| `Functional.half_add'` | 定理 |  |
| `Functional.sub_sub_sub'` | 定理 |  |
| `Functional.approx_closed` | 定理 |  |
| `Functional.norm_sub_zero'` | 定理 |  |
| `Functional.lin_zero` | 定理 |  |
| `Functional.addAssoc'` | 實例 |  |
| `Functional.addComm'` | 實例 |  |
| `Functional.sub4` | 定理 |  |
| `Functional.norm_sub_le'` | 定理 |  |
| `Functional.approx_center` | 定理 | 平移：`B(c, r) ⊆ A_N` ⇒ `B(0, r) ⊆ A_{2N}`。 |
| `Functional.smul_sub''` | 定理 |  |
| `Functional.approx_all` | 定理 | 伸縮：每個 `y` 都能以 `‖v‖ ≤ K‖y‖` 的 `Tv` 任意逼近。 |
| `Functional.partialSum_le_on'` | 定理 |  |
| `Functional.partialSum_cmul'` | 定理 |  |
| `Functional.pow2R_pos` | 定理 |  |
| `Functional.inv_pow2R_succ` | 定理 |  |
| `Functional.geom_inv2` | 定理 |  |
| `Functional.norm_vsum_le` | 定理 |  |
| `Functional.add_sub_assoc'` | 定理 |  |
| `Functional.sub_sub_self'` | 定理 |  |
| **`Functional.open_mapping`** | 定理 | **開映射定理**（定量形式）。 |
| **`Functional.bounded_inverse`** | 定理 | **有界逆定理**：有界線性雙射的逆有界。 |

---

## 109. Minilib.Hilbert

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Functional.HilbertVS`** | 類別 | **內積空間**（以賦範空間為底）。 |
| `Functional.HilbertVS.inner_add_right` | 定理 |  |
| `Functional.HilbertVS.inner_smul_right` | 定理 |  |
| `Functional.HilbertVS.inner_neg_left` | 定理 |  |
| `Functional.HilbertVS.inner_sub_left` | 定理 |  |
| `Functional.HilbertVS.inner_sub_right` | 定理 |  |
| **`Functional.HilbertVS.parallelogram`** | 定理 | **平行四邊形律**。 |
| `Functional.hAssoc` | 實例 |  |
| `Functional.hComm` | 實例 |  |
| `Functional.two_smul'` | 定理 |  |
| `Functional.add_sub_sub` | 定理 |  |
| `Functional.norm_sub_sub_swap` | 定理 |  |
| `Functional.norm_two_smul` | 定理 |  |
| `Functional.sq_le_sq'` | 定理 | 平方比較：`0 ≤ a < b` ⇒ `a² ≤ b²`。 |
| **`Functional.closest_point`** | 定理 | **閉凸集的最近點**。 |

---

## 110. Minilib.Riesz

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.Subsp` | 結構 | 閉線性子空間。 |
| `Functional.sub_add_smul` | 定理 |  |
| `Functional.inner_sub_smul` | 定理 |  |
| **`Functional.proj_orth'`** | 定理 | **最近點 ⇒ 正交**。 |
| **`Functional.projection`** | 定理 | **正交投影存在**。 |
| `Functional.inner_zero_right'` | 定理 |  |
| **`Functional.riesz`** | 定理 | **Riesz 表示定理**。 |

---

## 111. Minilib.Parseval

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Functional.psumV` | 定義 | 部分和 `Σ_{i<n} cᵢeᵢ`。 |
| `Functional.inner_psumV_right` | 定理 |  |
| `Functional.kron_sum` | 定理 | `Σ_{j<n} cⱼ δᵢⱼ = cᵢ`（`i < n`）。 |
| `Functional.partialSum_congr'` | 定理 |  |
| **`Functional.dist_sq_partial`** | 定理 | **`‖u − Sₙ‖² = ‖u‖² − Σ cᵢ²`**。 |
| **`Functional.bessel_h`** | 定理 | **Bessel 不等式**。 |
| **`Functional.parseval_iff`** | 定理 | **Parseval**：展開收斂 ⇔ `Σ ⟨u, eᵢ⟩² = ‖u‖²`。 |

---

## 112. Minilib.Contraction

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Contraction.iter` | 定義 | 迭代 `u₀ = x₀`、`uₙ₊₁ = f(uₙ)`。 |
| `Contraction.npow_add` | 定理 | `xᵐ⁺ⁿ = xᵐ·xⁿ`（實數）。 |
| `Contraction.iter_step` | 定理 | 相鄰兩項的差：`\|uₙ₊₁ − uₙ\| ≤ kⁿ·\|u₁ − u₀\|`。 |
| `Contraction.iter_dist` | 定理 | `\|uₙ₊ⱼ − uₙ\| ≤ kⁿ·d·(1 + k + ⋯ + kʲ⁻¹)`。 |
| `Contraction.partialSum_geom_le` | 定理 | `1 + k + ⋯ + kʲ⁻¹ ≤ 1/(1 − k)`。 |
| **`Contraction.contraction_fixed`** | 定理 | **壓縮映射定理（存在性）**：從任意 `x₀` 出發的迭代收斂到某個 `L`，且 `f(L) = L`。 |
| **`Contraction.contraction_unique`** | 定理 | **壓縮映射定理（唯一性）**：不動點至多一個。 |

---

## 113. Minilib.PicardLindelof

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Picard.clamp` | 定義 | 把 `t` 夾進 `[a, b]`（區間外取端點），使迭代函數在全直線有定義且連續。 |
| `Picard.clamp_mem` | 定理 | clamp 落在區間內。 |
| `Picard.clamp_of_mem` | 定理 | 區間內的點 clamp 後不變。 |
| **`Picard.clamp_lip`** | 定理 | **clamp 是 1-Lipschitz**。 |
| **`Picard.pic`** | 定義 | **Picard 迭代**：`pic 0 ≡ y₀`，`pic (n+1) t = y₀ + ∫ₐ^{clamp t} f(s, pic n s) ds`。 |
| **`Picard.IsSolution`** | 定義 | **解**：在 `[a, b]` 連續、滿足初值與積分方程。 |
| `Picard.abs_integral_le` | 定理 | 積分的基本估計：`\|g\| ≤ K` ⇒ `\|∫ₓʸ g\| ≤ K(y − x)`。 |
| `Picard.abs_integral_le_integral` | 定理 | 積分估計（函數版）：`\|g\| ≤ φ` ⇒ `\|∫ₐᵗ g\| ≤ ∫ₐᵗ φ`。 |
| **`Picard.cont_integrand`** | 定理 | **被積函數連續**：`y` 處處連續、`f` 對 `t` 處處連續、對 `y` Lipschitz ⇒ `s ↦ f(s, y(s))` 處處連續。 |
| `Picard.contOn_of_cont` | 定理 | 處處連續 ⇒ 區間上連續。 |
| **`Picard.bdd_abs`** | 定理 | **連續函數在閉區間上有界**（絕對值版）。 |
| **`Picard.integral_lip`** | 定理 | **積分函數 Lipschitz**：`\|∫ₐᵗ g − ∫ₐˢ g\| ≤ K\|t − s\|`（`s, t ∈ [a, b]`）。 |
| **`Picard.pic_cont`** | 定理 | **每個 Picard 迭代處處連續**。 |
| `Picard.expTerm_zero_succ` | 定理 | `expTerm 0 (n+1) = 0`。 |
| **`Picard.integral_expTerm_le`** | 定理 | **關鍵估計**：`\|g(s)\| ≤ K·L·expTerm (L(s−a)) n` ⇒ `\|∫ₐᵗ g\| ≤ K·expTerm (L(t−a)) (n+1)`（FTC 第二部分）。 |
| **`Picard.pic_diff_le`** | 定理 | **階乘衰減估計**：`\|pic (n+1) t − pic n t\| ≤ M(b−a)·(L(t−a))ⁿ/n!`。 |
| `Picard.pic_dist_le` | 定理 | 迭代距離以指數級數尾巴控制：`\|pic (n+d) t − pic n t\| ≤ C·(Sₙ₊_d − Sₙ)`。 |
| **`Picard.pic_cauchy`** | 定理 | **迭代逐點 Cauchy**（在 `[a, b]` 上一致地由級數尾巴控制）。 |
| `Picard.pic_clamp` | 定理 | 迭代只依賴 clamp 後的值。 |
| **`Picard.pic_tail_le`** | 定理 | **尾巴界**：極限與第 `n` 個迭代之差 ≤ `C·(exp(L(b−a)) − Sₙ)`。 |
| **`Picard.cont_of_pic_tail`** | 定理 | **一致收斂 ⇒ 極限連續**（由尾巴界，ε/3 論證）。 |
| **`Picard.integral_eq_of_pic_tail`** | 定理 | **極限滿足積分方程**：`y t = y₀ + ∫ₐᵗ f(s, y(s)) ds`。 |
| **`Picard.exists_solution`** | 定理 | **Picard–Lindelöf 存在性**：全域 Lipschitz 右端 ⇒ `[a, b]` 上有解， 且解是 Picard 迭代的一致極限。 |
| `Picard.expTerm_tends_zero` | 定理 | 指數級數的通項趨於 0：`expTerm c n → 0`。 |
| **`Picard.solution_unique`** | 定理 | **唯一性**：兩解在 `[a, b]` 上相等（差滿足階乘估計，∀n）。 |
| `Picard.deriv_congr_local` | 定理 | 導數是局部性質（局部相等 ⇒ 導數相同）。 |
| **`Picard.solution_deriv`** | 定理 | **解滿足 ODE**：`(a, b)` 內 `y'(x) = f(x, y(x))`（FTC 第一部分）。 |
| **`Picard.picard_lindelof`** | 定理 | **Picard–Lindelöf 定理**：`y' = f(t, y)`、`y(a) = y₀` 在 `[a, b]` 上 **存在唯一解**，且解是 Picard 迭代的逐點（一致）極限、`(a, b)` 內滿足 ODE。 |

---

## 114. Minilib.Gronwall

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Gronwall.contOn_sub` | 定理 | 連續函數在子區間上連續（`ContinuousOn` 的限制）。 |
| `Gronwall.contOn_of_cont` | 定理 | 處處連續 ⇒ 任一區間上 `ContinuousOn`。 |
| **`Gronwall.integral_self`** | 定理 | **退化區間積分為零**：`∫ₐᵃ u = 0`（由區間可加性消去）。 |
| **`Gronwall.deriv_integral`** | 定理 | **積分上限函數的導數**：`u` 處處連續、`a ≤ t ≤ b` ⇒ `(∫_{a-1}^t u)' = u(t)`（下限平移使 `t` 落在開區間內，用 FTC 第一部分）。 |
| `Gronwall.continuousAt_abs_of_cont` | 定理 | `\|w\|` 處處連續（`w` 處處連續時）。 |
| **`Gronwall.gronwall_integral`** | 定理 | **Grönwall 不等式（積分型）**：`u` 處處連續、`0 ≤ L`，且 `u(t) ≤ A + L·∫ₐᵗ u(s) ds` 於 `[a, b]`，則 `u(t) ≤ A·exp(L(t−a))`。 |
| **`Gronwall.gronwall_differential`** | 定理 | **Grönwall 不等式（微分型）**：`u` 處處可微、`u'(t) ≤ L·u(t)` 於 `[a, b]`、 `0 ≤ L`，則 `u(t) ≤ u(a)·exp(L(t−a))`。 |
| `Gronwall.abs_sub_le_integral` | 定理 | ODE 解的差滿足 Grönwall 前提：`\|y(t) − z(t)\| ≤ \|y(a) − z(a)\| + L·∫ₐᵗ \|y − z\|`（右端對 `y` 全域 Lipschitz、解滿足積分方程）。 |
| **`Gronwall.ode_continuous_dependence`** | 定理 | **對初值的連續依賴（定量版）**：右端對 `y` 全域 Lipschitz（常數 `L ≥ 0`） 的 ODE 兩解滿足 `\|y(t) − z(t)\| ≤ \|y(a) − z(a)\|·exp(L(t−a))` 於 `[a, b]`。 |
| **`Gronwall.ode_unique_of_lipschitz`** | 定理 | **解的唯一性**：同初值 ⇒ 兩解在 `[a, b]` 上相等（Grönwall 推論）。 |
| **`Gronwall.ode_continuous_dependence_eps`** | 定理 | **對初值的連續依賴（`ε`–`δ` 版）**：任給 `ε > 0`，初值差小於 `ε·exp(−L(b−a))` 時，兩解在整個 `[a, b]` 上差小於 `ε`。 |

---

## 115. Minilib.LinearODE

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearODE.IsSol` | 定義 | `y` 是 `y'' + p·y' + q·y = 0` 的解，`y'` 為其導函數。 |
| `LinearODE.sol_zero` | 定理 | 零函數是解。 |
| `LinearODE.sol_add` | 定理 | 解對加法封閉。 |
| `LinearODE.sol_const_mul` | 定理 | 解對常數倍封閉。 |
| `LinearODE.sol_sub` | 定理 | 解對減法封閉。 |

### 唯一性：能量法

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearODE.energy_bound` | 定理 | 能量 `E = w² + w'²` 的導數界：`E' ≤ K·E`，`K = 1 + \|q\| + 2\|p\|`。 |
| `LinearODE.sol_eq_zero_nonneg` | 定理 | 初值為零的解在 `t ≥ 0` 處為零（能量 + Grönwall 微分型）。 |
| **`LinearODE.sol_unique`** | 定理 | **唯一性**：初值 `(y 0, y' 0)` 決定整個解。 `t < 0` 由反射 `ŵ(s) = w(−s)`（滿足 `p ↦ −p` 的方程）化約。 |

### 基本解

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearODE.deriv_exp_mul` | 定理 | `(exp (r t))' = r·exp (r t)`。 |
| `LinearODE.deriv_cos_mul` | 定理 | `(cos (b t))' = −b·sin (b t)`。 |
| `LinearODE.deriv_sin_mul` | 定理 | `(sin (b t))' = b·cos (b t)`。 |
| **`LinearODE.exp_sol`** | 定理 | **指數解**：`r` 是特徵方程 `r² + p r + q = 0` 的根 ⇒ `exp (r t)` 是解。 |
| **`LinearODE.texp_sol`** | 定理 | **重根解**：`r` 是重根（`2r + p = 0` 且滿足特徵方程）⇒ `t·exp (r t)` 是解。 |
| **`LinearODE.ecos_sol`** | 定理 | **振盪解（cos）**：`2a + p = 0`、`a² + b² = q`（共軛複根 `a ± b i`） ⇒ `exp (a t)·cos (b t)` 是解。 |
| **`LinearODE.esin_sol`** | 定理 | **振盪解（sin）**：同上，`exp (a t)·sin (b t)` 是解。 |

### 通解形式與存在性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `LinearODE.exists_sol_exp_exp` | 定理 | 相異實根：任意初值有 `A·exp (r t) + B·exp (s t)` 形式的解實現。 |
| **`LinearODE.sol_form_exp_exp`** | 定理 | **通解（相異實根）**：每個解都是 `A·exp (r t) + B·exp (s t)`。 |
| `LinearODE.exists_sol_texp` | 定理 | 重根：任意初值有 `(A + B t)·exp (r t)` 形式的解實現。 |
| **`LinearODE.sol_form_texp`** | 定理 | **通解（重根）**：每個解都是 `(A + B t)·exp (r t)`。 |
| `LinearODE.exists_sol_ecos_esin` | 定理 | 共軛複根：任意初值有 `exp (a t)·(A·cos (b t) + B·sin (b t))` 形式的解實現。 |
| **`LinearODE.sol_form_ecos_esin`** | 定理 | **通解（共軛複根）**：每個解都是 `exp (a t)·(A·cos (b t) + B·sin (b t))`。 |
| `LinearODE.disc_roots` | 定理 | 判別式根公式：`d² = p² − 4q` ⇒ `(−p ± d)/2` 滿足特徵方程。 |
| `LinearODE.disc_zero_root` | 定理 | 重根公式：`p² − 4q = 0` ⇒ `r = −p/2` 滿足特徵方程且 `2r + p = 0`。 |
| `LinearODE.disc_neg_roots` | 定理 | 共軛複根公式：`d² = −(p² − 4q)` ⇒ `a = −p/2`、`b = d/2` 滿足 `2a + p = 0`、`a² + b² = q`。 |
| **`LinearODE.sol_form_disc_pos`** | 定理 | **判別式 `D > 0`**：存在相異實根 `r ≠ s`，通解為 `A·exp (r t) + B·exp (s t)`。 |
| **`LinearODE.sol_form_disc_zero`** | 定理 | **判別式 `D = 0`**：通解為 `(A + B t)·exp (r t)`，`r = −p/2`。 |
| **`LinearODE.sol_form_disc_neg`** | 定理 | **判別式 `D < 0`**：通解為 `exp (a t)·(A·cos (b t) + B·sin (b t))`， `a = −p/2`、`b > 0`。 |
| **`LinearODE.exists_sol_of_init`** | 定理 | **存在性**：任意初值 `(y0, y1)` 都有解實現。 與 `sol_unique` 合起來：解空間由初值雙射到 `ℝ²`，是二維的。 |

---

## 116. Minilib.EIrrational

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.e` | 定義 | `e = exp 1`。 |
| `Series.fact_succ'` | 定理 |  |
| `Series.fact_dvd_fact` | 定理 |  |
| `Series.fact_mul_expTerm` | 定理 | `n! · (1/n!) = 1`。 |
| `Series.fact_mul_partialSum` | 定理 | `N! · Σ_{k < n} 1/k!`（`n ≤ N + 1`）是自然數。 |
| `Series.expTerm_one_pos` | 定理 |  |
| `Series.two_mul_expTerm_le` | 定理 | 相鄰項的比 `≤ 1/2`（`k ≥ 1`）：`2·t_{k+1} ≤ t_k`。 |
| `Series.tail_partialSum_le` | 定理 | 尾項的部分和 `≤ 2 t_{K}`（`K ≥ 1`）。 |
| **`Series.tail_bounds`** | 定理 | **尾項估計**：`t_{N+1} ≤ e − Σ_{k ≤ N} 1/k! ≤ 2 t_{N+1}`。 |
| `Series.natCast_sub_not_mem` | 定理 | 兩個自然數的差不可能落在 `(0, 1)`。 |
| **`Series.e_irrational`** | 定理 | **`e` 是無理數**：對任何自然數 `p`、`q ≥ 1`，`q·e ≠ p`。 |

---

## 117. Minilib.VectorNorm

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.dotN` | 定義 | 內積 `a·b = Σ_{k<n} aₖ bₖ`。 |
| `Series.normN` | 定義 | 範數 `‖a‖ = √(a·a)`。 |
| `Series.dotN_self_nonneg` | 定理 |  |
| `Series.normN_nonneg` | 定理 |  |
| `Series.normN_mul_self` | 定理 |  |
| **`Series.abs_dot_le`** | 定理 | **Cauchy–Schwarz**（範數形式）：`\|a·b\| ≤ ‖a‖‖b‖`。 |
| **`Series.norm_add_le`** | 定理 | **三角不等式** `‖a + b‖ ≤ ‖a‖ + ‖b‖`。 |
| `Series.dist_triangle_n` | 定理 | 距離 `d(a, b) = ‖a − b‖` 的三角不等式。 |

---

## 118. Minilib.Exp

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Exp.deriv_expTerm` | 定理 | 每一項的導數：`(xⁿ⁺¹/(n+1)!)' = xⁿ/n!`。 |
| `Exp.deriv_partialSum_expTerm` | 定理 | 部分和的導數：`(Σ_{k<n+1} xᵏ/k!)' = Σ_{k<n} xᵏ/k!`。 |

### 部分和的一致界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Exp.expTerm_mono` | 定理 | `0 ≤ a ≤ b` ⇒ `aⁿ/n! ≤ bⁿ/n!`。 |
| `Exp.abs_partialSum_le` | 定理 | 部分和的三角不等式。 |
| `Exp.partialSum_le` | 定理 | 逐項 `≤` ⇒ 部分和 `≤`。 |
| `Exp.abs_partialSum_expTerm_le` | 定理 | `\|c\| ≤ B` ⇒ `\|Σ_{k<n} cᵏ/k!\| ≤ exp B`（與 `n` 無關的界）。 |

### Taylor 估計

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Exp.taylor_partialSum` | 定理 | 對部分和用二階 Taylor 定理（沿 `t ↦ x + t·h`，`t ∈ [0, 1]`）： `\|2(Pₙ₊₂(x + h) − Pₙ₊₂(x) − Pₙ₊₁(x)·h)\| ≤ exp(\|x\| + 1)·h²`（`\|h\| ≤ 1`）。 |

### `exp' = exp`

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Exp.deriv_of_quadratic_bound`** | 定理 | **二次誤差 ⇒ 可微**：`\|f(x + h) − f(x) − L·h\| ≤ C·h²`（`\|h\| ≤ 1`）⇒ `f'(x) = L`。 |
| `Exp.exp_quadratic_bound` | 定理 | `exp` 的二次估計：`\|exp(x + h) − exp x − exp x·h\| ≤ exp(\|x\| + 1)·h²`（`\|h\| ≤ 1`）。 |
| **`Exp.deriv_exp`** | 定理 | **`exp' = exp`**。 |

### 加法公式與 ODE 唯一性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Exp.eq_of_deriv_zero` | 定理 | 處處導數為零 ⇒ 常數（全域版）。 |
| `Exp.deriv_exp_mul` | 定理 | 鏈式法則的特例：`(exp(k·x))' = k·exp(k·x)`。 |
| **`Exp.ode_unique`** | 定理 | **ODE 唯一性**：`f' = k·f` ⇒ `f(x) = f(0)·exp(k·x)`。 `g(x) = f(x)·exp(−k·x)` 的導數是 `k·f·e + f·(−k·e) = 0`，所以 `g` 是常數。 |
| `Exp.exp_neg_mul_exp` | 定理 | `exp(−x)·exp(x) = 1`。 |
| `Exp.exp_ne_zero` | 定理 | `exp x ≠ 0`。 |
| **`Exp.exp_pos`** | 定理 | **`exp x > 0`**：`exp x = exp(x/2)²` 且不為零。 |
| **`Exp.exp_add`** | 定理 | **加法公式** `exp(x + y) = exp x · exp y`。 `f(t) = exp(t + y)` 滿足 `f' = f`，由 ODE 唯一性 `f(x)·exp(−x) = f(0) = exp y`。 |
| `Exp.exp_neg` | 定理 | `exp(−x) = 1/exp x`。 |
| **`Exp.exp_lt_exp`** | 定理 | **`exp` 嚴格遞增**。 |
| **`Exp.ode_solution`** | 定理 | **`f' = k·f` 的解恰好是 `C·exp(k·x)`**。 |

---

## 119. Minilib.TaylorN

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Exp.expTerm_pos` | 定理 |  |
| `Exp.expTerm_zero_succ` | 定理 |  |
| `Exp.deriv_expTerm_sub` | 定理 | `t ↦ (x − t)^{k+1}/(k + 1)!` 的導數是 `−(x − t)ᵏ/k!`。 |
| `Exp.taylorSum` | 定義 | Taylor 和 `S(t) = Σ_{k < n+1} f⁽ᵏ⁾(t)·(x − t)ᵏ/k!`。 |
| **`Exp.deriv_taylorSum`** | 定理 | **伸縮**：`S'(t) = f⁽ⁿ⁺¹⁾(t)·(x − t)ⁿ/n!`。 |
| `Exp.taylorSum_self` | 定理 | 在 `t = x` 時 Taylor 和就是 `f(x)`。 |
| **`Exp.taylor`** | 定理 | **`n` 階 Taylor 定理**（Lagrange 餘項）。 |
| `Exp.exp_taylor` | 定理 | 範例：`e^x − Σ_{k ≤ n} xᵏ/k! = e^ξ·xⁿ⁺¹/(n + 1)!`（`0 < ξ < x`）。 |

---

## 120. Minilib.Log

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.exp_injective` | 定理 | `exp` 是單射。 |
| `Log.exp_le_exp` | 定理 | `exp` 遞增（非嚴格）。 |
| `Log.exp_continuousOn` | 定理 | `exp` 處處連續。 |
| **`Log.exists_exp_eq`** | 定理 | **每個正數都是 `exp` 的值**：`y ≥ 1` 時在 `[0, y]` 上用 IVT（`exp y ≥ 1 + y ≥ y`）； `y < 1` 時對 `1/y` 求原像再取負號。 |
| **`Log.log`** | 定義 | **自然對數**：`y > 0` 時是 `exp x = y` 的唯一解；`y ≤ 0` 時定義為 `0`。 |
| `Log.exp_log` | 定理 | `exp (log y) = y`（`y > 0`）。 |
| `Log.log_exp` | 定理 | `log (exp x) = x`。 |
| `Log.log_one` | 定理 |  |
| **`Log.log_mul`** | 定理 | **`log(xy) = log x + log y`**。 |
| `Log.log_inv` | 定理 | `log(1/y) = −log y`。 |
| **`Log.log_lt_log`** | 定理 | **`log` 嚴格遞增**。 |
| `Log.log_continuousAt` | 定理 | `log` 在正數處連續：`exp(v − ε) < y < exp(v + ε)` ⇒ `\|log y − v\| < ε`。 |
| **`Log.deriv_log`** | 定理 | **`log' = 1/x`**（`x > 0`）：`exp` 的局部反函數求導。 |

---

## 121. Minilib.Trig

### 級數和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.psum` | 定義 | 級數和（收斂時取極限，否則為 `0`）。 |
| `Trig.hasSum_psum` | 定理 |  |
| `Trig.summable_coef` | 定理 | `\|aₙ\| ≤ 1` ⇒ `Σ aₙ xⁿ/n!` 收斂（被 `Σ \|x\|ⁿ/n! = exp \|x\|` 控制，絕對收斂）。 |
| `Trig.abs_partialSum_coef_le` | 定理 | 係數版的部分和界：`\|aₙ\| ≤ 1`、`\|c\| ≤ B` ⇒ `\|Σ_{k<n} aₖ cᵏ/k!\| ≤ exp B`。 |
| `Trig.deriv_partialSum_coef` | 定理 | 部分和的導數：`(Σ_{k<n+1} aₖ xᵏ/k!)' = Σ_{k<n} aₖ₊₁ xᵏ/k!`。 |

### 逐項微分

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.taylor_partialSum_coef` | 定理 | 係數版 Taylor 估計（`\|h\| ≤ 1`）。 |
| **`Trig.deriv_psum`** | 定理 | **逐項微分**：`\|aₙ\| ≤ 1` ⇒ `(Σ aₙ xⁿ/n!)' = Σ aₙ₊₁ xⁿ/n!`。 |
| `Trig.psum_zero` | 定理 | 在 `0` 的值：`Σ aₙ 0ⁿ/n! = a₀`。 |
| `Trig.psum_neg` | 定理 | 級數和對負號線性：`Σ (−uₙ) = −Σ uₙ`（`Σ uₙ` 收斂時）。 |

### `sin` 與 `cos`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.cs` | 定義 | 係數 `(sin, cos)`：`(0, 1), (1, 0), (0, −1), (−1, 0), …`。 |
| `Trig.cs_bound` | 定理 |  |
| **`Trig.sin`** | 定義 | **正弦** `sin x = x − x³/3! + x⁵/5! − ⋯`。 |
| **`Trig.cos`** | 定義 | **餘弦** `cos x = 1 − x²/2! + x⁴/4! − ⋯`。 |
| `Trig.sin_zero` | 定理 |  |
| `Trig.cos_zero` | 定理 |  |
| **`Trig.deriv_sin`** | 定理 | **`sin' = cos`**。 |
| **`Trig.deriv_cos`** | 定理 | **`cos' = −sin`**。 |
| **`Trig.sin_sq_add_cos_sq`** | 定理 | **`sin² x + cos² x = 1`**：導數 `2 sin cos − 2 cos sin = 0`，且在 `0` 的值為 `1`。 |
| `Trig.eq_zero_of_sq_add_sq` | 定理 | 兩數平方和為零 ⇒ 兩者皆零。 |
| **`Trig.sin_add_cos_add`** | 定理 | **加法公式**：`sin(x + y) = sin x cos y + cos x sin y`、`cos(x + y) = cos x cos y − sin x sin y`。 令 `F`、`G` 為兩式的差，則 `F' = G`、`G' = −F`，`F² + G²` 導數為零且在 `0` 為零。 |

---

## 122. Minilib.Integral

### 分割與 Riemann 和

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.rsum` | 定義 | 左端點 Riemann 和：從 `a` 出發依序走過 `ps`。 |
| `Integral.lastPt` | 定義 | 分割的終點。 |
| `Integral.Fine` | 定義 | 每段長度 `< δ`。 |
| `Integral.lastPt_mem` | 定理 |  |
| `Integral.le_lastPt` | 定理 | 遞增分割的每一點都 `≤` 終點。 |
| `Integral.lastPt_append` | 定理 |  |
| `Integral.rsum_append` | 定理 |  |
| **`Integral.rsum_local`** | 定理 | **局部估計**：分割點上 `\|f − c\| ≤ ε` ⇒ `\|S − c·(b − a)\| ≤ ε·(b − a)`。 |
| **`Integral.rsum_refine`** | 定理 | **加細估計**：`f` 在 `[lo, hi]` 上「距離 `< δ` ⇒ 函數值差 `≤ ε`」，`ps` 每段 `< δ`， 遞增串列 `zs` 含 `ps` 的所有點、終點相同 ⇒ `\|S(zs) − S(ps)\| ≤ ε·(b − a)`。 |
| **`Integral.rsum_close`** | 定理 | **兩個細分割的 Riemann 和很接近**：`ps`、`qs` 都是 `[a, b]` 上每段 `< δ` 的分割 ⇒ `\|S(ps) − S(qs)\| ≤ 2ε·(b − a)`。共同加細取 `mergeSort (ps ++ qs)`。 |

### Riemann 和的代數性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.rsum_add` | 定理 |  |
| `Integral.rsum_const_mul` | 定理 |  |
| `Integral.rsum_const` | 定理 | 常函數：`Σ c·Δxᵢ = c·(b − a)`。 |
| `Integral.rsum_mono` | 定理 | 分割點上 `f ≤ g` ⇒ `S(f) ≤ S(g)`。 |
| `Integral.rsum_concat` | 定理 | 接起兩個分割：`S([a, b] ++ [b, c]) = S([a, b]) + S([b, c])`。 |
| `Integral.lastPt_concat` | 定理 |  |
| `Integral.pairwise_concat` | 定理 |  |
| `Integral.fine_concat` | 定理 |  |

### 等分分割

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.unifPts` | 定義 | 等分點 `a + h, a + 2h, …, a + n·h`。 |
| `Integral.unif_lastPt` | 定理 |  |
| `Integral.unif_ge` | 定理 |  |
| `Integral.unif_sorted` | 定理 |  |
| `Integral.unif_fine` | 定理 |  |
| `Integral.natCast_succ_pos` | 定理 |  |
| `Integral.step` | 定義 | `[a, b]` 的 `n + 1` 等分：步長 `(b − a)/(n + 1)`。 |
| `Integral.unif` | 定義 |  |
| `Integral.step_nonneg` | 定理 |  |
| `Integral.unif_last` | 定理 |  |
| `Integral.unif_sorted'` | 定理 |  |
| `Integral.step_small` | 定理 | 步長趨近於 0：`∀ δ > 0, ∃ N, ∀ n ≥ N, step < δ`。 |

### 積分的定義

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.R` | 定義 | 等分 Riemann 和。 |
| **`Integral.integral`** | 定義 | **Riemann 積分** `∫ₐᵇ f`：等分 Riemann 和的極限（連續時存在，見 `R_tendsTo`）。 |
| `Integral.close_of_cont` | 定理 | 一致連續 ⇒ 給定 `ε`，有 `δ` 使「每段 `< δ` 的分割」的和兩兩相差 `≤ 2ε(b − a)`。 |
| `Integral.eq_zero_of_abs_le` | 定理 | `\|x\| ≤ ε·K` 對所有 `ε > 0` 成立 ⇒ `x = 0`。 |
| **`Integral.R_cauchy`** | 定理 | **連續 ⇒ 等分 Riemann 和收斂**（Cauchy 判準）。 |
| `Integral.R_tendsTo` | 定理 | 連續 ⇒ 等分 Riemann 和收斂到積分。 |
| `Integral.integral_eq_of_tendsTo` | 定理 | 等分 Riemann 和收斂到 `L` ⇒ 積分就是 `L`。 |
| `Integral.seq_shift'` | 定理 | 平移 `N` 項：`uₙ → L` ⇒ `uₙ₊N → L`。 |
| `Integral.abs_le_of_tendsTo` | 定理 | 數列每項 `\|uₙ\| ≤ K` 且 `uₙ → L` ⇒ `\|L\| ≤ K`。 |
| `Integral.unif_bounds` | 定理 | 等分分割的點都在 `[a, b]` 內。 |
| **`Integral.integral_approx`** | 定理 | **任何夠細的分割，其 Riemann 和都接近積分**。 |

### 積分的性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Integral.integral_const`** | 定理 | **常數的積分** `∫ₐᵇ c = c·(b − a)`。 |
| **`Integral.integral_add`** | 定理 | **線性**：`∫ (f + g) = ∫ f + ∫ g`。 |
| **`Integral.integral_const_mul`** | 定理 | **線性**：`∫ c·f = c·∫ f`。 |
| **`Integral.integral_mono`** | 定理 | **單調**：`[a, b]` 上 `f ≤ g` ⇒ `∫ f ≤ ∫ g`。 |
| `Integral.integral_bounds` | 定理 | 估計：`[a, b]` 上 `m ≤ f ≤ M` ⇒ `m(b − a) ≤ ∫ f ≤ M(b − a)`。 |
| **`Integral.integral_add_interval`** | 定理 | **對區間可加**：`∫ₐᶜ f = ∫ₐᵇ f + ∫ᵦᶜ f`（`a ≤ b ≤ c`）。 `[a, b]` 與 `[b, c]` 的等分分割接起來是 `[a, c]` 的細分割，用 `integral_approx`。 |

---

## 123. Minilib.Measure

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.Pairwise` | 定義 | 集合列兩兩不交。 |
| **`MeasureTheory.FiniteMeasure`** | 結構 | **有限測度**（實數值）。 |
| `MeasureTheory.FiniteMeasure.pairSeq` | 定義 | 兩個集合接上空集的集合列 `s, t, ∅, ∅, …`。 |
| `MeasureTheory.FiniteMeasure.eventually_const_hasSum` | 定理 |  |
| **`MeasureTheory.FiniteMeasure.add_disjoint`** | 定理 | **有限可加**：`A ∩ B = ∅` ⇒ `μ(A ∪ B) = μA + μB`。 |
| `MeasureTheory.FiniteMeasure.union_diff_eq` | 定理 |  |
| **`MeasureTheory.FiniteMeasure.measure_diff`** | 定理 | **`A ⊆ B` ⇒ `μ(B \\ A) = μB − μA`**。 |
| **`MeasureTheory.FiniteMeasure.mono`** | 定理 | **單調**。 |
| `MeasureTheory.FiniteMeasure.le_univ` | 定理 |  |
| **`MeasureTheory.FiniteMeasure.union_le`** | 定理 | **次可加** `μ(A ∪ B) ≤ μA + μB`。 |

---

## 124. Minilib.MeasureCont

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.disjointed` | 定義 | 把遞增列切成兩兩不交的「新增部分」。 |
| `MeasureTheory.mono_of_succ` | 定理 |  |
| `MeasureTheory.disjointed_subset` | 定理 |  |
| `MeasureTheory.pairwise_disjointed` | 定理 |  |
| `MeasureTheory.iUnion_disjointed` | 定理 |  |
| `MeasureTheory.FiniteMeasure.disjointed_meas` | 定理 |  |
| `MeasureTheory.FiniteMeasure.partialSum_disjointed` | 定理 |  |
| **`MeasureTheory.FiniteMeasure.tendsTo_mono`** | 定理 | **由下連續**：遞增列 `μ(Aₙ) → μ(⋃ Aₙ)`。 |
| `MeasureTheory.FiniteMeasure.compl_iInter` | 定理 |  |
| `MeasureTheory.FiniteMeasure.measure_compl` | 定理 |  |
| **`MeasureTheory.FiniteMeasure.tendsTo_anti`** | 定理 | **由上連續**：遞減列 `μ(Aₙ) → μ(⋂ Aₙ)`。 |
| `MeasureTheory.FiniteMeasure.accum` | 定義 | 前 `n + 1` 個集合的聯集。 |
| **`MeasureTheory.FiniteMeasure.iUnion_le`** | 定理 | **可數次可加**：`Σ μ(Aₙ) = S` ⇒ `μ(⋃ Aₙ) ≤ S`。 |

---

## 125. Minilib.LebesgueInt

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.Measurable` | 定義 | 可測函數：每個 `{f > c}` 可測。 |
| `MeasureTheory.above` | 定義 | 上水平集。 |
| `MeasureTheory.p2` | 定義 | `2ⁿ`（實數）。 |
| `MeasureTheory.p2_pos` | 定理 |  |
| `MeasureTheory.dy` | 定義 | 刻度 `2⁻ⁿ`。 |
| `MeasureTheory.dy_pos` | 定理 |  |
| `MeasureTheory.dy_succ` | 定理 |  |
| `MeasureTheory.dy_p2` | 定理 |  |
| **`MeasureTheory.L`** | 定義 | **分層和**。 |
| `MeasureTheory.above_anti` | 定理 |  |
| `MeasureTheory.above_meas` | 定理 |  |
| `MeasureTheory.partialSum_nonneg` | 定理 |  |
| `MeasureTheory.partialSum_le` | 定理 |  |
| `MeasureTheory.partialSum_add_len` | 定理 |  |
| `MeasureTheory.partialSum_pairs` | 定理 |  |
| `MeasureTheory.sumC` | 定理 |  |
| `MeasureTheory.L_nonneg` | 定理 |  |
| **`MeasureTheory.L_mono_n`** | 定理 | **`L n f ≤ L (n + 1) f`**。 |
| **`MeasureTheory.L_mono_f`** | 定理 | **`f ≤ g` ⇒ `L n f ≤ L n g`**。 |
| **`MeasureTheory.HasLInt`** | 定義 | **Lebesgue 積分**（非負可測函數）：`∫ f dμ = I`。 |
| `MeasureTheory.L_mono_le` | 定理 |  |
| `MeasureTheory.hasLInt_of_bdd` | 定理 | 有上界 ⇒ 積分存在。 |
| `MeasureTheory.L_le_int` | 定理 |  |

### 刻度趨於 0

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.natCast_pow2` | 定理 |  |
| `MeasureTheory.pow2_le_pow4` | 定理 |  |
| `MeasureTheory.one_le_pow2` | 定理 |  |
| `MeasureTheory.partialSum_const` | 定理 |  |
| `MeasureTheory.partialSum_zero'` | 定理 |  |
| `MeasureTheory.succ_le_pow2` | 定理 |  |
| `MeasureTheory.dy_tendsTo` | 定理 |  |

---

## 126. Minilib.MCT

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.hasLInt_unique` | 定理 |  |
| **`MeasureTheory.hasLInt_mono`** | 定理 | **積分的單調性**。 |
| `MeasureTheory.partialSum_tendsTo` | 定理 | 有限和的極限。 |
| `MeasureTheory.above_iUnion` | 定理 |  |
| **`MeasureTheory.mct`** | 定理 | **單調收斂定理**。 |

---

## 127. Minilib.LayerCount

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.cnt` | 定義 | 計數函數。 |
| `MeasureTheory.gtS` | 定義 | `{cnt > j}`。 |
| `MeasureTheory.eqS` | 定義 | `{cnt = j}`。 |
| `MeasureTheory.cnt_le` | 定理 |  |
| `MeasureTheory.gtS_meas` | 定理 |  |
| `MeasureTheory.eqS_meas` | 定理 |  |
| `MeasureTheory.partition_sum` | 定理 | `Σ_{j<J} μ(B ∩ {cnt = j}) = μ(B ∩ {cnt < J})`。 |
| **`MeasureTheory.layer_count`** | 定理 | **分層計數恆等式**。 |

---

## 128. Minilib.LebesgueAdd

### 層級計數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.lev` | 定義 | `#{k < K : (k + 1)t < v}`。 |
| `MeasureTheory.lev_le` | 定理 |  |
| `MeasureTheory.natCast_lt_of` | 定理 |  |
| `MeasureTheory.lev_spec` | 定理 | 層級計數的兩個性質（`t > 0`）。 |
| `MeasureTheory.cnt_above` | 定理 | 計數函數就是層級計數。 |
| `MeasureTheory.cnt_add_len` | 定理 |  |

### 數值輔助

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.natCast_one'` | 定理 |  |
| `MeasureTheory.natCast_four_pow` | 定理 |  |
| `MeasureTheory.four_dy` | 定理 |  |
| `MeasureTheory.partialSum_cmul` | 定理 |  |
| `MeasureTheory.partialSum_le_on` | 定理 |  |
| **`MeasureTheory.markov_L`** | 定理 | **Markov 型**：`2ⁿ·μ{f > 2ⁿ} ≤ Lₙ f`。 |
| `MeasureTheory.pair_le` | 定理 | 一層拆成兩個半層。 |
| `MeasureTheory.L_double` | 定理 | `2⁻ⁿ Σ_{k<2·4ⁿ} μ{h > (k+1)2⁻ⁿ} ≤ Lₙ₊₁ h`。 |
| **`MeasureTheory.L_tail`** | 定理 | **尾項**：`2ⁿ⁺¹ μ{h > 2ⁿ⁺¹} ≤ 2(Lₙ₊₁ h − Lₙ h)`。 |

### 加法性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.famA` | 定義 | 集合族 `({f > (k+1)2⁻ⁿ})_{k<4ⁿ} ++ ({g > (k+1)2⁻ⁿ})_{k<4ⁿ}`。 |
| `MeasureTheory.cnt_congr'` | 定理 |  |
| `MeasureTheory.famA_meas` | 定理 |  |
| `MeasureTheory.famA_cnt` | 定理 |  |
| `MeasureTheory.famA_sum` | 定理 |  |
| `MeasureTheory.L_eq` | 定理 |  |
| `MeasureTheory.lev_lower` | 定理 | `v ≥ 0` ⇒ `lev·t ≤ v`，且 `lev ≥ 1` 時嚴格。 |
| **`MeasureTheory.add_upper`** | 定理 | **上界**：`Lₙ f + Lₙ g ≤ Lₙ₊₁(f + g)`。 |
| `MeasureTheory.lt_of_mul_lt` | 定理 |  |
| **`MeasureTheory.add_lower`** | 定理 | **下界**。 |
| `MeasureTheory.p2_ge_one` | 定理 |  |
| `MeasureTheory.dy_le_one` | 定理 |  |
| `MeasureTheory.seq_shift` | 定理 |  |
| `MeasureTheory.lim_le_lim` | 定理 |  |
| **`MeasureTheory.hasLInt_add`** | 定理 | **Lebesgue 積分的加法性**。 |

---

## 129. Minilib.MeasClosure

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.qd` | 定義 | 二進位格點 `k·2⁻ⁿ − n`。 |
| `MeasureTheory.least_nat` | 定理 |  |
| **`MeasureTheory.dense_q`** | 定理 | **格點稠密**。 |
| **`MeasureTheory.meas_add`** | 定理 | **和可測**。 |
| `MeasureTheory.meas_ge` | 定理 | `{f ≥ d}` 可測。 |
| `MeasureTheory.meas_neg` | 定理 |  |
| `MeasureTheory.meas_sub` | 定理 |  |
| `MeasureTheory.meas_const` | 定理 |  |
| `MeasureTheory.meas_smul` | 定理 |  |
| `MeasureTheory.meas_max` | 定理 |  |
| `MeasureTheory.meas_abs` | 定理 |  |
| `MeasureTheory.supSeq` | 定義 | 有上界數列的上確界。 |
| `MeasureTheory.supSeq_spec` | 定理 |  |
| `MeasureTheory.lt_supSeq` | 定理 | `sup > c` ⇔ 某一項 `> c`。 |
| **`MeasureTheory.meas_sup`** | 定理 | **可數上確界可測**。 |

---

## 130. Minilib.DCT

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.lim_nonneg` | 定理 |  |
| `MeasureTheory.hasLInt_dom` | 定理 | 被可積函數控制 ⇒ 可積。 |
| **`MeasureTheory.dct`** | 定理 | **控制收斂定理**（非負版）。 |

---

## 131. Minilib.LIntStep

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.indC` | 定義 | `c·1_A`。 |
| `MeasureTheory.indC_nonneg` | 定理 |  |
| `MeasureTheory.above_indC` | 定理 |  |
| `MeasureTheory.meas_indC` | 定理 |  |
| `MeasureTheory.L_indC_partial` | 定理 | 分層和的封閉形式。 |
| **`MeasureTheory.hasLInt_indC`** | 定理 | **`∫ c·1_A dμ = c·μ(A)`**。 |

### 階梯函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.stepF` | 定義 | 階梯函數 `Σ_{k<N} c_k·1_{I_k}`。 |
| `MeasureTheory.stepF_nonneg` | 定理 |  |
| `MeasureTheory.meas_stepF` | 定理 |  |
| `MeasureTheory.hasLInt_zero` | 定理 |  |
| **`MeasureTheory.hasLInt_step`** | 定理 | **階梯函數的積分**。 |

---

## 132. Minilib.LebRiemann

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.res` | 定義 | `f·1_{(0,1]}`。 |
| `MeasureTheory.dI` | 定義 | 二進位區間 `(k2⁻ⁿ, (k+1)2⁻ⁿ]`。 |
| `MeasureTheory.dI_meas` | 定理 |  |
| `MeasureTheory.dy_succ_eq` | 定理 |  |
| `MeasureTheory.pow2_dy` | 定理 |  |
| `MeasureTheory.dI_cover` | 定理 | `(0, 1]` 中的點落在某個 `Iⱼ`（`j < 2ⁿ`）。 |
| `MeasureTheory.dI_disj` | 定理 |  |
| `MeasureTheory.dI_sub` | 定理 |  |
| `MeasureTheory.partialSum_single` | 定理 | 有限和中只有一項非零。 |
| `MeasureTheory.partialSum_zero_of` | 定理 |  |
| `MeasureTheory.partialSum_zero_on` | 定理 |  |
| `MeasureTheory.partialSum_ge_term` | 定理 |  |
| **`MeasureTheory.meas_res`** | 定理 | **`res f` 可測**。 |
| `MeasureTheory.riemann_split` | 定理 | Riemann 積分沿二進位區間分解。 |
| `MeasureTheory.lebesgue_dI` | 定理 |  |
| `MeasureTheory.sum_dy` | 定理 |  |
| `MeasureTheory.cl` | 定義 | 下、上階梯係數。 |
| `MeasureTheory.cu` | 定義 |  |
| `MeasureTheory.lsum` | 定義 | 左端點 Riemann 和。 |
| `MeasureTheory.cl_nonneg` | 定理 |  |
| `MeasureTheory.cu_nonneg` | 定理 |  |
| `MeasureTheory.grid_pt` | 定理 | 刻度內的端點。 |
| `MeasureTheory.Near` | 定義 | 「每個小區間上變動 `< ε`」。 |
| `MeasureTheory.exists_near` | 定理 |  |
| `MeasureTheory.lower_pt` | 定理 |  |
| `MeasureTheory.upper_pt` | 定理 |  |
| `MeasureTheory.lower_sum` | 定理 |  |
| `MeasureTheory.upper_sum` | 定理 |  |
| `MeasureTheory.riemann_bounds` | 定理 |  |
| **`MeasureTheory.lebesgue_eq_riemann`** | 定理 | **Lebesgue 積分 = Riemann 積分**。 |

---

## 133. Minilib.BorelCantelli

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.limsupSet` | 定義 | `limsup Aₙ = ⋂ₙ ⋃ₖ A_{n+k}`。 |
| `MeasureTheory.mem_limsupSet` | 定理 |  |
| `MeasureTheory.hasSum_tail` | 定理 | 尾部級數 `Σ_k u_{n+k} = S − Σ_{k<n} uₖ`。 |
| **`MeasureTheory.FiniteMeasure.borel_cantelli`** | 定理 | **Borel–Cantelli 第一引理**。 |

---

## 134. Minilib.MeasureExamples

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.partialSum_indicator` | 定理 | 指標序列的部分和：`Σ_{i<n} [i = k] = [k < n]`。 |
| **`MeasureTheory.dirac`** | 定義 | **Dirac 測度** `δₓ`。 |
| `MeasureTheory.FiniteMeasure.add` | 定義 | 兩個測度的和。 |
| `MeasureTheory.FiniteMeasure.smul` | 定義 | 非負倍數 `c·μ`。 |
| **`MeasureTheory.FiniteMeasure.IsProb`** | 定義 | **機率測度**：`μ(univ) = 1`。 |
| `MeasureTheory.FiniteMeasure.prob_compl` | 定理 | `P(Aᶜ) = 1 − P(A)`。 |
| `MeasureTheory.dirac_isProb` | 定理 |  |

---

## 135. Minilib.OuterMeasure

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`MeasureTheory.OuterMeasure`** | 結構 | **外測度**。 |
| `MeasureTheory.OuterMeasure.nonneg` | 定理 |  |
| **`MeasureTheory.OuterMeasure.union_le`** | 定理 | **有限次可加** `μ*(s ∪ t) ≤ μ*(s) + μ*(t)`。 |
| `MeasureTheory.FiniteMeasure.toOuter` | 定義 | 定義在所有集合上的有限測度就是外測度。 |

---

## 136. Minilib.Caratheodory

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`MeasureTheory.OuterMeasure.IsCara`** | 定義 | **Carathéodory 可測**。 |
| `MeasureTheory.OuterMeasure.inter_union_diff` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_of_le` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_empty` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_compl` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_univ` | 定理 |  |
| **`MeasureTheory.OuterMeasure.isCara_union`** | 定理 | **聯集**可測。 |
| `MeasureTheory.OuterMeasure.isCara_inter` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_diff` | 定理 |  |
| **`MeasureTheory.OuterMeasure.add_inter`** | 定理 | **在可測集上可加**：`s₁` 可測、`s₁ ∩ s₂ = ∅` ⇒ `μ*(t ∩ (s₁ ∪ s₂)) = μ*(t ∩ s₁) + μ*(t ∩ s₂)`。 |

---

## 137. Minilib.CaraTheorem

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.finU` | 定義 | 前 `n` 個集合的聯集 `A₀ ∪ ⋯ ∪ Aₙ₋₁`。 |
| `MeasureTheory.mem_finU` | 定理 |  |
| `MeasureTheory.mem_finU_of_lt` | 定理 |  |
| `MeasureTheory.finU_subset_iUnion` | 定理 |  |
| `MeasureTheory.OuterMeasure.isCara_finU` | 定理 |  |
| `MeasureTheory.OuterMeasure.measure_inter_finU` | 定理 |  |
| `MeasureTheory.OuterMeasure.inter_iUnion` | 定理 |  |
| `MeasureTheory.OuterMeasure.cara_key` | 定理 | 關鍵估計。 |
| `MeasureTheory.OuterMeasure.isCara_iUnion_pairwise` | 定理 | 兩兩不交的可測列，聯集可測。 |
| **`MeasureTheory.OuterMeasure.isCara_iUnion`** | 定理 | **可數聯集可測**。 |
| **`MeasureTheory.OuterMeasure.cara_countable_add`** | 定理 | **可數可加**。 |
| **`MeasureTheory.OuterMeasure.caraSigma`** | 定義 | **Carathéodory 的 σ-代數**。 |
| **`MeasureTheory.OuterMeasure.toMeasure`** | 定義 | **Carathéodory 定理**：外測度限制在可測集上是測度。 |

---

## 138. Minilib.DoubleSeries

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Series.tri` | 定義 | `tri d = 0 + 1 + ⋯ + (d − 1) + d` 的前一項：`tri (d + 1) = tri d + (d + 1)`。 |
| `Series.le_tri` | 定理 |  |
| `Series.step` | 定義 | 沿對角線的下一個格點。 |
| **`Series.enum`** | 定義 | **對角線列舉** `ℕ → ℕ × ℕ`。 |
| `Series.enum_diag` | 定理 |  |
| **`Series.enum_surj`** | 定理 | **每一對都被列到**。 |
| `Series.partialSum_congr'` | 定理 |  |
| `Series.diag` | 定義 | 第 `d` 條對角線的和 `Σ_{i≤d} u_{i, d−i}`。 |
| `Series.partialSum_enum_tri` | 定理 |  |
| `Series.diag_sum_eq` | 定理 | 三角形 = 「按列」的和：`Σ_{d<D} diag d = Σ_{i<D} Σ_{j<D−i} uᵢⱼ`。 |
| `Series.partialSum_le_termwise` | 定理 |  |
| `Series.partialSum_le_of_le_index` | 定理 |  |
| **`Series.hasSum_enum_le`** | 定理 | **非負二重級數**：列舉後的級數收斂，和 `≤ Σᵢ Σⱼ uᵢⱼ`。 |

---

## 139. Minilib.LebesgueOuter

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`MeasureTheory.exists_glb`** | 定理 | **下確界存在**：非空、有下界的實數集合有最大下界。 |
| `MeasureTheory.Covers` | 定義 | 開區間列覆蓋 `A ∩ [0, 1]`。 |
| `MeasureTheory.coverSums` | 定義 | 所有覆蓋的總長。 |
| `MeasureTheory.hasSum_nonneg` | 定理 |  |
| `MeasureTheory.coverSums_nonneg` | 定理 |  |
| `MeasureTheory.coverSums_nonempty` | 定理 |  |
| **`MeasureTheory.lebOuter`** | 定義 | **Lebesgue 外測度** `λ*(A) = inf Σ (bₙ − aₙ)`。 |
| `MeasureTheory.lebOuter_spec` | 定理 |  |
| `MeasureTheory.lebOuter_nonneg` | 定理 |  |
| `MeasureTheory.lebOuter_le` | 定理 |  |
| `MeasureTheory.exists_cover_lt` | 定理 | 存在總長 `< λ*(A) + ε` 的覆蓋。 |
| `MeasureTheory.lebOuter_empty` | 定理 |  |
| `MeasureTheory.lebOuter_mono` | 定理 |  |
| `MeasureTheory.npow_pos''` | 定理 |  |
| `MeasureTheory.exists_pos_weights` | 定理 | 正的權重 `wₙ`，`Σ wₙ = ε`。 |
| **`MeasureTheory.lebOuter_iUnion_le`** | 定理 | **可數次可加**。 |
| **`MeasureTheory.lebOuterMeasure`** | 定義 | **Lebesgue 外測度**。 |

---

## 140. Minilib.HeineBorelCover

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`RealAnalysis.finite_subcover`** | 定理 | **Heine–Borel（開覆蓋版）**。 |

---

## 141. Minilib.IntervalLength

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.removeAt` | 定義 | 拿掉第 `k` 項。 |
| `MeasureTheory.partialSum_removeAt` | 定理 |  |
| **`MeasureTheory.finite_cover_length`** | 定理 | **有限覆蓋的總長 `≥` 區間長度**。 |
| `MeasureTheory.le_of_forall_pos_le` | 定理 |  |
| `MeasureTheory.Icc` | 定義 | 閉區間 `[p, q]`。 |
| `MeasureTheory.single_cover` | 定理 | 單一區間 `(c, d)` 的覆蓋。 |
| **`MeasureTheory.lebOuter_Icc`** | 定理 | **`λ*([p, q]) = q − p`**（`0 ≤ p ≤ q ≤ 1`）。 |

---

## 142. Minilib.LebesgueMeasure

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.Iic` | 定義 | 半直線 `(−∞, c]`。 |
| `MeasureTheory.split_length` | 定理 | 一個區間依 `c` 切成兩段，總長至多多 `δ`。 |
| `MeasureTheory.le_of_forall_pos_le2` | 定理 |  |
| `MeasureTheory.exists_hasSum_le` | 定理 | 非負級數的部分和有界 ⇒ 收斂，且和不超過界。 |
| **`MeasureTheory.isCara_Iic`** | 定理 | **半直線 `(−∞, c]` 是 Carathéodory 可測的**。 |
| `MeasureTheory.Ioc` | 定義 | 半開區間 `(p, q]`。 |
| `MeasureTheory.isCara_Ioc` | 定理 |  |
| **`MeasureTheory.lebesgue`** | 定義 | **Lebesgue 測度**（定義在 Carathéodory 可測集上）。 |
| **`MeasureTheory.lebesgue_Ioc`** | 定理 | **`λ((p, q]) = q − p`**。 |
| **`MeasureTheory.lebesgue_isProb`** | 定理 | **Lebesgue 測度是機率測度**：`λ(ℝ) = λ([0, 1]) = 1`。 |

---

## 143. Minilib.BernoulliProc

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.Determined` | 定義 | `E` 只由 `A₀, …, Aₙ₋₁` 決定。 |
| **`MeasureTheory.BernoulliProc`** | 結構 | **Bernoulli 過程**。 |
| `MeasureTheory.BernoulliProc.cnt` | 定義 | 前 `n` 次的成功數。 |
| `MeasureTheory.BernoulliProc.cnt_congr` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev` | 定義 | 事件 `{Sₙ = k}`。 |
| `MeasureTheory.BernoulliProc.Sev_determined` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev_zero_zero` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev_zero_succ` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev_succ_zero` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev_succ_succ` | 定理 |  |
| `MeasureTheory.BernoulliProc.Sev_meas` | 定理 |  |
| `MeasureTheory.BernoulliProc.indep_diff` | 定理 | 與 `Aₙ` 的補集也獨立：`P(E \\ Aₙ) = P(E)(1 − p)`。 |
| **`MeasureTheory.BernoulliProc.prob_Sev`** | 定理 | **二項分布** `P(Sₙ = k) = C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ`。 |

---

## 144. Minilib.BernoulliMoments

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.P` | 定義 | `P(Sₙ = k)`。 |
| `MeasureTheory.BernoulliProc.P_succ_zero` | 定理 |  |
| `MeasureTheory.BernoulliProc.P_succ_succ` | 定理 |  |
| `MeasureTheory.BernoulliProc.P_gt` | 定理 |  |
| **`MeasureTheory.BernoulliProc.E`** | 定義 | **離散期望** `E g(Sₙ)`。 |
| `MeasureTheory.BernoulliProc.partialSum_shift` | 定理 |  |
| **`MeasureTheory.BernoulliProc.E_succ`** | 定理 | **遞迴** `E (n+1) g = E n ((1 − p) g + p g(· + 1))`。 |
| `MeasureTheory.BernoulliProc.E_add` | 定理 |  |
| `MeasureTheory.BernoulliProc.E_smul` | 定理 |  |
| `MeasureTheory.BernoulliProc.E_congr` | 定理 |  |
| `MeasureTheory.BernoulliProc.E_one` | 定理 | `E 1 = 1`（機率總和為 1）。 |
| `MeasureTheory.BernoulliProc.E_const` | 定理 |  |
| **`MeasureTheory.BernoulliProc.E_dev`** | 定理 | **均值**：`E(Sₙ − np) = 0`。 |
| **`MeasureTheory.BernoulliProc.E_dev_sq`** | 定理 | **變異數** `E(Sₙ − np)² = np(1 − p)`。 |
| `MeasureTheory.BernoulliProc.p_nonneg` | 定理 |  |
| `MeasureTheory.BernoulliProc.p_le_one` | 定理 |  |
| `MeasureTheory.BernoulliProc.dev` | 定義 | 偏差 `k − np`。 |
| **`MeasureTheory.BernoulliProc.E_dev4_succ`** | 定理 | **四階中心動差的遞迴**。 |
| **`MeasureTheory.BernoulliProc.E_dev4_le`** | 定理 | **`E(Sₙ − np)⁴ ≤ 3n²`**。 |

---

## 145. Minilib.RandomWalk

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.X` | 定義 | 第 `k` 步 `Xₖ = ±1`。 |
| `MeasureTheory.BernoulliProc.S` | 定義 | 隨機漫步 `Sₙ = Σ_{k<n} Xₖ`。 |
| `MeasureTheory.BernoulliProc.X_sq` | 定理 |  |
| `MeasureTheory.BernoulliProc.S_eq` | 定理 |  |
| **`MeasureTheory.BernoulliProc.discrete_ito`** | 定理 | **離散 Itô 公式** `2 Σ_{k<n} Sₖ Xₖ = Sₙ² − n`。 |
| **`MeasureTheory.BernoulliProc.martingale_increment`** | 定理 | **鞅性質**（`p = 1/2`）：增量在過去的每個事件上平均為 0。 |
| **`MeasureTheory.BernoulliProc.E_S_sq`** | 定理 | **`E Sₙ² = n`**（`p = 1/2`），以成功數的分布計算。 |

---

## 146. Minilib.WalkMartingale

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.determined_inter` | 定理 |  |
| `MeasureTheory.BernoulliProc.incr` | 定義 | 在 `E` 上對 `g(cnt n)·Xₙ` 的「積分」（有限和）。 |
| **`MeasureTheory.BernoulliProc.transform_martingale`** | 定理 | **鞅變換是鞅**（`p = 1/2`）。 |
| `MeasureTheory.BernoulliProc.S_of_cnt` | 定理 | `Sₙ` 由成功數決定。 |
| **`MeasureTheory.BernoulliProc.M_step`** | 定理 | **逐路徑**：`(Sₙ₊₁² − (n + 1)) − (Sₙ² − n) = 2 Sₙ Xₙ`。 |
| **`MeasureTheory.BernoulliProc.sq_martingale`** | 定理 | **`Sₙ² − n` 是鞅**（`p = 1/2`）：在任何由前 `n` 步決定的事件 `E` 上， 增量 `2 Sₙ Xₙ` 的平均（依 `Sₙ = 2k − n` 分格求和）為 0。 |
| **`MeasureTheory.BernoulliProc.ito_sum_martingale`** | 定理 | **離散 Itô 和 `Σ Sₖ Xₖ` 是鞅**（`p = 1/2`）。 |

---

## 147. Minilib.BernoulliMarkov

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.cnt_le` | 定理 |  |
| `MeasureTheory.BernoulliProc.Ev` | 定義 | 由成功數決定的事件 `{c(Sₙ)}`。 |
| `MeasureTheory.BernoulliProc.EvBelow` | 定義 | 只看 `Sₙ < K` 的部分。 |
| `MeasureTheory.BernoulliProc.EvBelow_succ` | 定理 |  |
| `MeasureTheory.BernoulliProc.EvBelow_meas` | 定理 |  |
| `MeasureTheory.BernoulliProc.prob_EvBelow` | 定理 |  |
| `MeasureTheory.BernoulliProc.Ev_eq` | 定理 |  |
| **`MeasureTheory.BernoulliProc.prob_Ev`** | 定理 | **`P(c(Sₙ)) = Σ_{k≤n} [c k] P(Sₙ = k)`**。 |
| `MeasureTheory.BernoulliProc.Ev_meas` | 定理 |  |
| `MeasureTheory.BernoulliProc.E_mono` | 定理 |  |
| **`MeasureTheory.BernoulliProc.markov4`** | 定理 | **四階 Markov 不等式** `t⁴·P(\|Sₙ − np\| ≥ t) ≤ 3n²`（`t ≥ 0`）。 |

---

## 148. Minilib.StrongLLN

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.Bad` | 定義 | 壞事件 `{\|S_{n+1} − (n+1)p\| ≥ (n+1)/(j+1)}`。 |
| `MeasureTheory.BernoulliProc.prob_Bad_le` | 定理 | `P(Bad j n) ≤ 3(j+1)⁴/(n+1)²`。 |
| `MeasureTheory.BernoulliProc.bad_summable` | 定理 | 對固定的 `j`，`Σₙ P(Bad j n)` 收斂。 |
| **`MeasureTheory.BernoulliProc.strong_lln`** | 定理 | **強大數法則**（Bernoulli）：存在零測集 `N`，`x ∉ N` ⇒ `Sₙ(x)/n → p`。 |

---

## 149. Minilib.CondExp

### 有限加權期望與分割

| 名稱 | 種類 | 說明 |
|---|---|---|
| `wExpect` | 定義 | 加權期望 `E[X] = Σ_{x∈xs} w x · X x`。 |
| `cellProb` | 定義 | 第 `k` 格的總權重 `Σ_{c x = k} w x`。 |
| `cellNum` | 定義 | 第 `k` 格上 `w·X` 的總和 `Σ_{c x = k} w x · X x`。 |
| **`condExp`** | 定義 | **條件期望**：`X` 在 `x` 所在格上的加權平均（格權重為 0 時為 0）。 |
| `listSum_map_congr` | 定理 | 逐點相等的函數，列表總和相等（任意樣本型別）。 |
| `condExp_of_cell_eq` | 定理 | 條件期望只依賴所在格：同格的點取值相同（即對分割可測）。 |
| `condExp_congr` | 定理 | 在 `xs` 上逐點相等，則條件期望相等。 |
| `listSum_map_mul_right'` | 定理 | 總和右乘常數（任意樣本型別）。 |
| `listSum_map_neg` | 定理 | 總和取負（任意樣本型別）。 |
| `listSum_map_zero` | 定理 | 全零項的列表總和為零。 |

### 分組求和引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `sumRange_point_eq` | 定理 | 單點和：`Σ_{k<n} [j = k]·v = [j < n]·v`。 |
| `sumRange_point` | 定理 | 單點和：`Σ_{k<n} [j = k]·v = v`（`j < n`）。 |
| `sumRange_zero` | 定理 | 全零的有限和為零。 |
| **`sumRange_cellNum`** | 定理 | **分組求和**：各格的 `cellNum` 加總就是全期望 `Σ_{k<n} Σ_{c x = k} w x X x = E[X]`（標籤都在 `n` 之內）。 |
| **`wExpect_cell_const`** | 定理 | **分組求和（格上常數函數）**：`E[F ∘ c] = Σ_{k<n} F k · P(第 k 格)`。 |

### 全期望公式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `cellNum_eq_zero_of_cellProb_eq_zero` | 定理 | 格權重為零（權重非負）⇒ 該格的 `cellNum` 也為零。 |
| **`expect_condExp`** | 定理 | **全期望公式**：`E[E[X\|c]] = E[X]`。 |

### 線性性與提出已知因子

| 名稱 | 種類 | 說明 |
|---|---|---|
| `cellNum_add` | 定理 | `cellNum` 對 `X` 可加。 |
| **`condExp_add`** | 定理 | **條件期望的線性性（加法）**。 |
| `cellNum_smul` | 定理 | `cellNum` 對 `X` 齊次。 |
| **`condExp_smul`** | 定理 | **條件期望的線性性（常數倍）**。 |
| `condExp_const` | 定理 | 常數的條件期望是常數本身（格權重非零處）。 |
| **`condExp_pull_out`** | 定理 | **提出已知因子**：`Y` 在每格上是常數（`Y y = h (c y)`）時， `E[Y·X\|c] = Y · E[X\|c]`。 |

### 條件機率

| 名稱 | 種類 | 說明 |
|---|---|---|
| `indicator` | 定義 | 事件的指標函數 `1_A`。 |
| **`condProb`** | 定義 | **條件機率** `P(A \| c = c x)`：`x` 所在格中 `A` 的權重比例。 |
| **`condExp_indicator`** | 定理 | **指標函數的條件期望 = 條件機率**。 |
| `condProb_eq` | 定理 | 條件機率的分子是「同格且屬於 `A`」的權重和。 |

### 塔性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`tower`** | 定理 | **塔性質**：粗分割 `c` 由細分割 `d` 決定（`c y = φ (d y)`）時， `E[E[X\|c]\|d] = E[X\|c]`（在細格權重非零處）。 |
| **`listSum_mul_cell_const`** | 定理 | **分組求和（一般形式）**：`Σ_x G x · F (d x) = Σ_{j<m} F j · Σ_{d x = j} G x`。 |
| **`tower_coarse`** | 定理 | **塔性質（粗化方向）**：粗分割 `c` 由細分割 `d` 決定時， `E[E[Y\|d]\|c] = E[Y\|c]`（無條件成立）。 |

### 鞅

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`IsMartingale`** | 定義 | **鞅**（對分割濾過 `cₙ`，標籤界 `bnd n`）： `Xₙ` 對 `cₙ` 可測（適應），且 `E[Xₙ₊₁\|cₙ] = Xₙ`（在權重非零的點上）。 |
| `wExpect_congr_support` | 定理 | 在支撐上逐點相等 ⇒ 期望相等。 |
| **`martingale_expect_const`** | 定理 | **鞅的期望恆定**：`E[Xₙ] = E[X₀]`。 |
| **`martingale_increment_expect`** | 定理 | **鞅增量的期望為零**：`E[Xₙ₊₁ − Xₙ] = 0`。 |
| `cellProb_pos_of_mem` | 定理 | 支撐點所在格的權重為正。 |
| **`doob_martingale`** | 定理 | **Doob 鞅**：巢狀分割 `cₙ = φₙ ∘ cₙ₊₁`（粗化）時， `Xₙ = E[Y\|cₙ]` 是鞅。 |

---

## 150. Minilib.OptStop

### 濾過與停時

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`IsFiltration`** | 定義 | **濾過巢狀**：`m ≤ n` 時粗分割 `cₘ` 由細分割 `cₙ` 決定 （存在 `φ` 使 `cₘ = φ ∘ cₙ`，在 `xs` 上）。 |
| **`IsStoppingTime`** | 定義 | **停時**：每個 `{τ ≤ n}` 都是 `cₙ` 格的聯集—— 同格的兩點對「`τ ≤ n` 是否成立」意見一致。 |
| **`stopped`** | 定義 | **停止過程** `X_{τ∧n}`。 |
| **`stoppedValue`** | 定義 | **停止值** `X_τ`。 |
| `isStoppingTime_const` | 定理 | 常數停時是停時。 |

### 格上常數函數的表示與條件期望

| 名稱 | 種類 | 說明 |
|---|---|---|
| `exists_label_of_cell_const` | 定理 | 在 `xs` 上同格取值相同 ⇒ 存在標籤函數 `h` 使 `Y = h ∘ c`（在 `xs` 上）。 |
| **`condExp_adapted`** | 定理 | **適應函數的條件期望是自己**：`Y` 在格上常數時 `E[Y\|c] = Y` （在支撐點上）。 |
| `condExp_sub` | 定理 | 條件期望的差：`E[Y − Z\|c] = E[Y\|c] − E[Z\|c]`。 |

### 停止過程是鞅

| 名稱 | 種類 | 說明 |
|---|---|---|
| `min_stop_eq_of_cell_eq` | 定理 | 同 `cₙ` 格的兩點，`τ∧n` 相同（濾過巢狀＋停時）。 |
| **`stopped_cell_const`** | 定理 | **停止過程適應**：`X_{τ∧n}` 在 `cₙ` 格上常數。 |
| **`stopped_succ`** | 定理 | **停止一步的分解**（逐路徑）： `X_{τ∧(n+1)} = X_{τ∧n} + 1_{τ>n}·(Xₙ₊₁ − Xₙ)`。 |
| **`stopped_martingale`** | 定理 | **停止鞅仍是鞅**：`X` 是鞅、濾過巢狀、`τ` 是停時 ⇒ `X_{τ∧n}` 是鞅。 |

### 選擇停止定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`optional_stopping`** | 定理 | **選擇停止定理（有界停時）**：`τ ≤ N` 時 `E[X_τ] = E[X₀]`。 |
| `stopped_expect_const` | 定理 | 停止過程的期望恆定：`E[X_{τ∧n}] = E[X₀]`（不需 `τ` 有界）。 |

### 賭徒破產

| 名稱 | 種類 | 說明 |
|---|---|---|
| `prob` | 定義 | 事件的機率（加權）：`P(A) = E[1_A]`。 |
| `wExpect_add` | 定理 | 期望的線性性（加法）。 |
| `wExpect_smul` | 定理 | 期望的線性性（常數倍）。 |
| **`gamblers_ruin`** | 定理 | **賭徒破產（雙邊界）**：機率模型（總權重 1）中鞅由常數 `s` 出發， 有界停時 `τ` 處落在 `{lo, hi}` 上（`lo ≠ hi`），則 **`P(X_τ = hi) = (s − lo)/(hi − lo)`**。 |
| **`gamblers_ruin_symmetric`** | 定理 | **賭徒破產（對稱邊界）**：由 0 出發、邊界 `−a` 與 `b`（`a, b > 0`）， 先到 `b` 的機率是 **`a/(a+b)`**。 |

---

## 151. Minilib.DoobMarkov

### 期望的單調性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `listSum_map_le` | 定理 | 列表總和的單調性（逐項 `≤`）。 |
| **`wExpect_mono`** | 定理 | **期望的單調性**：權重非負、逐點 `Y ≤ Z`（在 `xs` 上） ⇒ `E[Y] ≤ E[Z]`。 |
| **`posPart`** | 定義 | **正部** `(t)⁺ = max(t, 0)`。 |
| `le_posPart` | 定理 |  |
| `posPart_nonneg` | 定理 |  |
| `posPart_le_abs` | 定理 |  |

### 首次擊中時間是停時

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`hitTime`** | 定義 | **首次擊中時間**：最小的 `k ≤ N` 使 `λ ≤ Xₖ(x)`，不存在時為 `N` （對 `N` 遞迴定義：`N+1` 時先看 `N` 之前是否已擊中）。 |
| `hitTime_le` | 定理 |  |
| `le_hitTime_value` | 定理 | 擊中存在時，`τ` 處真的擊中：`λ ≤ X_τ`。 |
| `hitTime_eq_of_not` | 定理 | 擊中不存在時，`τ = N`。 |
| `hitTime_le_of_hit` | 定理 | `n` 之前已擊中（`n ≤ N`）⇒ `τ ≤ n`。 |
| `hitTime_le_iff` | 定理 | `τ ≤ n`（`n < N`）⇔ `n` 之前已擊中。 |
| `adapted_eq_of_cell_eq` | 定理 | 適應＋巢狀：同 `cₙ` 格的兩點，`k ≤ n` 時 `Xₖ` 取值相同。 |
| **`hitTime_isStoppingTime`** | 定理 | **首次擊中時間是停時**。 |

### Doob 極大不等式

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`doob_maximal`** | 定理 | **Doob 極大不等式**（有限模型鞅）：濾過巢狀時 **`λ·P(∃ k ≤ N, λ ≤ Xₖ) ≤ E[(X_N)⁺]`**。 |
| **`doob_maximal_abs`** | 定理 | **Doob 極大不等式（絕對值形式）**： **`λ·P(∃ k ≤ N, λ ≤ Xₖ) ≤ E\|X_N\|`**。 |

### 2 狀態 Markov 鏈

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`markov2Step`** | 定義 | **一步轉移**：分布 `p` 經轉移矩陣 `[[1−a, a], [b, 1−b]]` （列向量約定 `p ↦ p·P`）。 |
| **`markov2Dist`** | 定義 | **分布迭代** `pₙ`：`p₀ = p`，`pₙ₊₁ = markov2Step a b pₙ`。 |
| **`markov2Stationary`** | 定義 | **穩態分布** `π = (b/(a+b), a/(a+b))`。 |
| `markov2Step_sum` | 定理 |  |
| `markov2Dist_sum` | 定理 | 迭代保持分量和。 |
| `markov2Dist_nonneg` | 定理 | `a, b ∈ [0, 1]` 時迭代保持分量非負。 |
| `markov2Stationary_sum` | 定理 | 穩態分布的分量和為 1（`a + b ≠ 0`）。 |
| `markov2Stationary_nonneg` | 定理 | `a, b ≥ 0`、`a + b > 0` 時穩態分布分量非負。 |
| **`markov2Step_stationary`** | 定理 | **穩態分布是不動點**：`markov2Step a b π = π`（`a + b ≠ 0`）。 |
| **`markov2Dist_explicit`** | 定理 | **顯式公式**：`p₀` 分量和為 1、`a + b ≠ 0` 時 **`pₙ = π + (1−a−b)ⁿ·(p₀ − π)`**（逐分量）。 |
| **`markov2Dist_error_fst`** | 定理 | **誤差的幾何衰減**（第一分量）： `\|pₙ,₁ − π₁\| = \|1−a−b\|ⁿ·\|p₀,₁ − π₁\|`。 |
| **`markov2Dist_error_snd`** | 定理 | **誤差的幾何衰減**（第二分量）。 |
| `npow_tendsto_zero_of_abs_lt` | 定理 | `\|r\| < 1` ⇒ `rⁿ → 0`（幾何衰減）。 |
| **`markov2Dist_tendsTo_fst`** | 定理 | **收斂到穩態**（第一分量）：`\|1−a−b\| < 1` 時 `pₙ,₁ → b/(a+b)`。 |
| **`markov2Dist_tendsTo_snd`** | 定理 | **收斂到穩態**（第二分量）：`\|1−a−b\| < 1` 時 `pₙ,₂ → a/(a+b)`。 |

---

## 152. Minilib.FTC

### 第二部分

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.rsum_mvt` | 定理 | 沿分割累加 MVT：`\|F(終點) − F(起點) − S(f)\| ≤ ε·(終點 − 起點)`。 |
| **`FTC.ftc2`** | 定理 | **微積分基本定理（第二部分）**：`∫ₐᵇ f = F(b) − F(a)`。 |

### 第一部分

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.abs_sub_comm'` | 定理 |  |
| `FTC.deriv_of_little_o` | 定理 | 線性誤差 ⇒ 可微：`\|F(y) − F(x) − L(y − x)\| ≤ ε\|y − x\|`（`y` 夠近）⇒ `F'(x) = L`。 |
| `FTC.integral_near` | 定理 | `[x, y]` 上 `\|f − c\| ≤ ε` ⇒ `\|∫ₓʸ f − c(y − x)\| ≤ ε(y − x)`。 |
| **`FTC.ftc1`** | 定理 | **微積分基本定理（第一部分）**：`f` 在 `[a, b]` 連續、`a < x < b` ⇒ `(∫ₐˣ f)' = f(x)`。 |

### 分部積分

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FTC.integral_by_parts`** | 定理 | **分部積分**：`∫ₐᵇ u·v' = u(b)v(b) − u(a)v(a) − ∫ₐᵇ u'·v`。 |

---

## 153. Minilib.Substitution

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FTC.integral_comp_mul_deriv`** | 定理 | **變數變換（反導數形式）**：`∫ₐᵇ f(g x)·g'(x) dx = F(g b) − F(g a)`。 |
| **`FTC.integral_subst`** | 定理 | **變數變換公式**：`∫ₐᵇ f(g x) g'(x) dx = ∫_{g a}^{g b} f(u) du`。 |
| `FTC.deriv_neg_cos` | 定理 |  |
| **`FTC.integral_sin_pi`** | 定理 | **`∫₀^π sin = 2`**。 |
| **`FTC.integral_cos_halfPi`** | 定理 | **`∫₀^{π/2} cos = 1`**。 |
| **`FTC.integral_sin_two_pi`** | 定理 | **`∫₀^{2π} sin = 0`**。 |
| `FTC.integral_two_mul_exp_sq` | 定理 | 變數變換的例子：`∫₀ˣ 2t·e^{t²} dt = e^{x²} − 1`（`u = t²`）。 |

---

## 154. Minilib.IntegralMVT

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FTC.integral_mvt`** | 定理 | **積分均值定理**。 |
| **`FTC.integral_npow`** | 定理 | **`∫ₐᵇ xⁿ = (bⁿ⁺¹ − aⁿ⁺¹)/(n + 1)`**。 |

---

## 155. Minilib.Leibniz

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.qpi` | 定義 | `π/4`。 |
| `Trig.two_inv` | 定理 |  |
| `Trig.qpi_pos` | 定理 |  |
| `Trig.qpi_add` | 定理 |  |
| `Trig.qpi_lt` | 定理 |  |
| `Trig.cos_qpi_pos` | 定理 |  |
| `Trig.sin_qpi` | 定理 | `sin(π/4) = cos(π/4)`。 |
| `Trig.tanR` | 定義 | `tan = sin/cos`。 |
| `Trig.tan_qpi` | 定理 |  |
| `Trig.tan_zero` | 定理 |  |
| **`Trig.deriv_tan`** | 定理 | **`(tan x)' = 1/cos² x`**。 |
| `Trig.atanD` | 定義 | `1/(1 + u²)`。 |
| `Trig.one_add_sq_pos` | 定理 |  |
| `Trig.atanD_cont` | 定理 |  |
| `Trig.atanD_le_one` | 定理 |  |
| `Trig.atanD_nonneg` | 定理 |  |
| `Trig.atanD_tan` | 定理 | `1/(1 + tan²) · 1/cos² = 1`。 |
| **`Trig.integral_subst_local`** | 定理 | **局部的變數變換**。 |
| **`Trig.integral_arctan_one`** | 定理 | **`∫₀¹ dt/(1 + t²) = π/4`**。 |

### Leibniz 級數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.npow_neg_sq` | 定理 |  |
| `Trig.npow_one_real` | 定理 |  |
| `Trig.npow_zero_succ` | 定理 |  |
| `Trig.cont_npow` | 定理 |  |
| `Trig.cont_neg_sq_pow` | 定理 |  |
| `Trig.integral_neg_sq_pow` | 定理 | `∫₀¹ (−t²)ᵏ dt = (−1)ᵏ/(2k + 1)`。 |
| `Trig.integral_partialSum` | 定理 | 有限和的積分。 |
| `Trig.cont_partialSum` | 定理 |  |
| `Trig.abs_npow_neg_one` | 定理 |  |
| `Trig.npow_add_real` | 定理 |  |
| `Trig.npow_even_nonneg` | 定理 |  |
| **`Trig.leibniz_error`** | 定理 | **Leibniz 級數的誤差**：`\|π/4 − Σ_{k<n} (−1)ᵏ/(2k + 1)\| ≤ 1/(2n + 1)`。 |
| **`Trig.leibniz`** | 定理 | **Leibniz 級數**：`Σ (−1)ᵏ/(2k + 1) → π/4`。 |

---

## 156. Minilib.IntegralCS

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.continuousOn_mul` | 定理 |  |
| `Integral.continuousOn_const_mul` | 定理 |  |
| `Integral.continuousOn_add` | 定理 |  |
| `Integral.quad_nonneg` | 定理 | `∫ (s f + t g)² ≥ 0`，展開成 `A`、`B`、`C` 的二次式。 |
| `Integral.nonneg_of_pos_mul` | 定理 |  |
| **`Integral.integral_cauchy_schwarz`** | 定理 | **積分的 Cauchy–Schwarz 不等式** `(∫ fg)² ≤ ∫ f² · ∫ g²`。 |

---

## 157. Minilib.LogIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.continuousOn_inv` | 定理 |  |
| **`FTC.integral_inv_eq_log`** | 定理 | **`∫₁ˣ 1/t dt = log x`**。 |

---

## 158. Minilib.ExpLogIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FTC.integral_exp`** | 定理 | **`∫ₐᵇ eˣ dx = eᵇ − eᵃ`**。 |
| `FTC.deriv_xlogx` | 定理 | `(t log t − t)' = log t`（`t > 0`）。 |
| **`FTC.integral_log`** | 定理 | **`∫₁ˣ log t dt = x log x − x + 1`**。 |

---

## 159. Minilib.SinSqIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`FTC.sin_double`** | 定理 | **`sin 2x = 2 sin x cos x`**。 |
| **`FTC.cos_double`** | 定理 | **`cos 2x = 1 − 2 sin² x`**。 |
| `FTC.deriv_sin_sq_anti` | 定理 | `(2t − sin 2t)' = 4 sin² t`。 |
| **`FTC.integral_sin_sq`** | 定理 | **`∫₀^π sin² = π/2`**（寫成 `2∫₀^π sin² = π`）。 |

---

## 160. Minilib.IntegralAbs

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.continuousOn_abs` | 定理 |  |
| **`Integral.abs_integral_le`** | 定理 | **`\|∫ₐᵇ f\| ≤ ∫ₐᵇ \|f\|`**。 |

---

## 161. Minilib.IntegralTest

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.integral_self` | 定理 |  |
| **`Integral.integral_test`** | 定理 | **積分判別法的不等式** `Σ_{k<n} f(k+1) ≤ ∫₀ⁿ f ≤ Σ_{k<n} f(k)`。 |
| **`Integral.integral_test_summable`** | 定理 | **積分判別法（收斂方向）**：`f ≥ 0` 非增、`∫₀ⁿ f ≤ B` ⇒ `Σ f(k + 1)` 收斂。 |

---

## 162. Minilib.LatticeRiemann

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.continuousOn_of_all` | 定理 |  |
| `Integral.lat` | 定義 | 格點 `c + (k₀ + i)h`。 |
| `Integral.lat_succ` | 定理 |  |
| `Integral.lat_mono` | 定理 |  |
| **`Integral.telescope_integral`** | 定理 | **伸縮**：`∫_{y₀}^{y_m} f = Σ_{i<m} ∫_{yᵢ}^{yᵢ₊₁} f`。 |
| `Integral.integral_near_const` | 定理 | 在 `[y, y + ℓ]` 上 `\|f − f(y)\| < η` ⇒ `\|∫_y^{y+ℓ} f − ℓ f(y)\| ≤ ℓη`。 |
| `Integral.partialSum_two_sided` | 定理 | 每項 `\|tᵢ\| ≤ B` ⇒ `\|Σ_{i<n} tᵢ\| ≤ nB`（兩側形式）。 |
| `Integral.exists_small` | 定理 |  |
| `Integral.key_alg` | 定理 |  |
| `Integral.abs_two_sided` | 定理 |  |
| `Integral.bound_end` | 定理 | 端點積分的界。 |
| `Integral.final_combine` | 定理 |  |
| **`Integral.lattice_riemann`** | 定理 | **格點 Riemann 和收斂到積分**（對位移一致）。 |

---

## 163. Minilib.SinPowIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.deriv_sin_pow` | 定理 | `(sinᵏ)' = k·sinᵏ⁻¹·cos`。 |
| `FTC.continuousOn_sin_pow` | 定理 |  |
| **`FTC.sin_pow_reduction`** | 定理 | **`(n + 2)·Iₙ₊₂ = (n + 1)·Iₙ`**。 |
| `FTC.sin_pow_zero` | 定理 |  |
| `FTC.sin_pow_one` | 定理 |  |
| `FTC.sin_pow_two_three` | 定理 | `2·I₂ = π`、`3·I₃ = 4`（`I₁ = 2`）。 |

---

## 164. Minilib.FourierOrtho

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.sin_nat_two_pi` | 定理 |  |
| `FTC.deriv_sin_mul` | 定理 |  |
| `FTC.deriv_cos_mul` | 定理 |  |
| `FTC.cont_cos_mul` | 定理 |  |
| `FTC.cont_sin_mul` | 定理 |  |
| `FTC.two_pi_nonneg` | 定理 |  |
| **`FTC.integral_cos_nat`** | 定理 | **`∫₀^{2π} cos(kx) = 0`**（`k ≥ 1`）。 |
| **`FTC.integral_sin_nat`** | 定理 | **`∫₀^{2π} sin(kx) = 0`**（任意 `k`）。 |
| `FTC.natCast_sub''` | 定理 |  |
| `FTC.integral_lin2` | 定理 | `∫ (αf + βg) = α∫f + β∫g`。 |
| `FTC.prod_to_sum` | 定理 | 積化和差：`cos(a−b) ± cos(a+b)`、`sin(a+b) + sin(a−b)`。 |
| `FTC.ndist` | 定義 | `\|m − n\|`。 |
| `FTC.ndist_pos` | 定理 |  |
| `FTC.ndist_self` | 定理 |  |
| `FTC.cos_ndist` | 定理 |  |
| `FTC.sin_ndist` | 定理 |  |
| `FTC.natCast_add_mul` | 定理 |  |
| **`FTC.integral_sin_sin`** | 定理 | **`∫₀^{2π} sin(mx) sin(nx) = 0`**（`m ≠ n`）。 |
| `FTC.half_mul` | 定理 |  |
| **`FTC.integral_cos_cos`** | 定理 | **`∫₀^{2π} cos(mx) cos(nx) = 0`**（`m ≠ n`）。 |
| **`FTC.integral_sin_cos`** | 定理 | **`∫₀^{2π} sin(mx) cos(nx) = 0`**（任意 `m, n`）。 |
| **`FTC.integral_sin_sq_nat`** | 定理 | **`∫₀^{2π} sin²(nx) = π`**（`n ≥ 1`）。 |

---

## 165. Minilib.FourierBessel

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.CFun` | 定義 | 處處連續的實函數。 |
| `FTC.CFun.ext` | 定理 |  |
| `FTC.cfun_on` | 定理 |  |
| **`FTC.cfunInner`** | 實例 | **連續函數構成內積空間**（`⟨f, g⟩ = ∫₀^{2π} fg`）。 |
| **`FTC.integral_cos_sq_nat`** | 定理 | **`∫₀^{2π} cos²(nx) = π`**（`n ≥ 1`）。 |
| `FTC.sqrt_pi_pos` | 定理 |  |
| `FTC.trigShape` | 定義 | 三角基底的「形狀」：偶數下標 `sin((m+1)x)`、奇數下標 `cos((m+1)x)`。 |
| `FTC.trigShape_cont` | 定理 |  |
| `FTC.trigBasis` | 定義 | 標準正交的三角函數系 `eₖ = trigShape k / √π`。 |
| `FTC.integral_shape` | 定理 | 形狀的正交關係：`∫ trigShape i · trigShape j = π·[i = j]`。 |
| **`FTC.trigBasis_orth`** | 定理 | **三角函數系是標準正交的**。 |
| **`FTC.fourier_bessel`** | 定理 | **Fourier 係數的 Bessel 不等式**：`Σ_{k<n} ⟨f, eₖ⟩² ≤ ∫₀^{2π} f²`。 |

---

## 166. Minilib.RiemannLebesgue

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.abs_mul_cos_le` | 定理 | `\|u · cos θ\| ≤ \|u\|`。 |
| `FTC.deriv_v` | 定理 | `v(x) = −cos(λx)/λ` 的導數是 `sin(λx)`。 |
| `FTC.rl_lin` | 定理 | 收尾的線性估計。 |
| **`FTC.rl_bound`** | 定理 | **Riemann–Lebesgue 估計**：`λ · \|∫ₐᵇ f sin(λx)\| ≤ \|f(a)\| + \|f(b)\| + ∫ₐᵇ \|f'\|`。 |
| **`FTC.riemann_lebesgue`** | 定理 | **Riemann–Lebesgue 引理**：`λ → ∞` 時 `∫ₐᵇ f(x) sin(λx) dx → 0`。 |

---

## 167. Minilib.Basel

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.deriv_cos_pow` | 定理 |  |
| `FTC.cont_cos_pow` | 定理 |  |
| `FTC.II` | 定義 | `Iₙ = ∫₀ʰ cos²ⁿ`。 |
| `FTC.JJ` | 定義 | `Jₙ = ∫₀ʰ x² cos²ⁿ`。 |
| `FTC.npow_zero_s` | 定理 |  |
| `FTC.cos_pow_succ` | 定理 |  |
| `FTC.halfPi_nonneg` | 定理 |  |
| `FTC.cS` | 定理 |  |
| `FTC.cC` | 定理 |  |
| **`FTC.I_succ`** | 定理 | **`(2n + 2)Iₙ₊₁ = (2n + 1)Iₙ`**。 |
| `FTC.KK` | 定義 | `K = ∫₀ʰ sin x · cos²ⁿ⁺¹ x · x dx`。 |
| `FTC.cK` | 定理 |  |
| `FTC.cJ` | 定理 |  |
| `FTC.I_K` | 定理 | 第一次分部積分：`Iₙ₊₁ = (2n + 2)·K`。 |
| `FTC.K_J` | 定理 | 第二次分部積分：`2K = (2n + 1)Jₙ − (2n + 2)Jₙ₊₁`。 |
| `FTC.II_zero` | 定理 |  |
| `FTC.II_pos` | 定理 |  |
| `FTC.aa` | 定義 | `aₙ = Jₙ/Iₙ`。 |
| **`FTC.tele`** | 定理 | **伸縮**：`1/(n+1)² = 2(aₙ − aₙ₊₁)`。 |
| `FTC.partial_eq` | 定理 |  |
| `FTC.npow_even` | 定理 |  |
| `FTC.aa_zero` | 定理 |  |
| `FTC.aa_bound` | 定理 |  |
| **`FTC.basel`** | 定理 | **Basel 問題**：`Σ_{k≥1} 1/k² = π²/6`。 |

---

## 168. Minilib.FejerKernel

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.hf` | 定義 | `½`。 |
| `FTC.hf_add` | 定理 |  |
| `FTC.dirichlet` | 定義 | Dirichlet 核 `½ + Σ_{k=1}^{n} cos kx`。 |
| `FTC.sin_sub_sin` | 定理 | `sin(a + b) − sin(a − b) = 2 cos a sin b`。 |
| `FTC.cos_sub_cos` | 定理 | `cos(a − b) − cos(a + b) = 2 sin a sin b`。 |
| **`FTC.dirichlet_closed`** | 定理 | **Dirichlet 核的閉式**。 |
| **`FTC.fejer_closed`** | 定理 | **Fejér 核的閉式**：`(2 sin(x/2))²·Σ_{n<N} Dₙ(x) = 1 − cos Nx`。 |
| **`FTC.fejer_nonneg`** | 定理 | **Fejér 核非負**。 |
| **`FTC.integral_dirichlet`** | 定理 | **`∫₀^{2π} Dₙ = π`**。 |

---

## 169. Minilib.WallisPrep

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.sinI` | 定義 | `Iₙ = ∫₀^π sinⁿ`。 |
| **`FTC.sinI_succ_le`** | 定理 | **`Iₙ₊₁ ≤ Iₙ`**。 |
| `FTC.wP` | 定義 | `Π_{j<k} (2j+1)/(2j+2)`。 |
| `FTC.wQ` | 定義 | `Π_{j<k} (2j+2)/(2j+3)`。 |
| `FTC.two_k_pos` | 定理 |  |
| `FTC.wP_pos` | 定理 |  |
| `FTC.wQ_pos` | 定理 |  |
| `FTC.solve_lin` | 定理 | 由 `d·X = e·Y` 與 `d·(1/d) = 1` 解出 `X`。 |
| `FTC.natCast_two_mul` | 定理 |  |
| **`FTC.sinI_even`** | 定理 | **`I₂ₖ = π·wP k`**。 |
| **`FTC.sinI_odd`** | 定理 | **`I₂ₖ₊₁ = 2·wQ k`**。 |

---

## 170. Minilib.Wallis

| 名稱 | 種類 | 說明 |
|---|---|---|
| `FTC.wallis` | 定義 | Wallis 部分乘積 `Π_{j<k} (2j+2)² / ((2j+1)(2j+3))`。 |
| `FTC.inv_cancel_pos` | 定理 |  |
| `FTC.wQ_eq` | 定理 |  |
| `FTC.le_of_mul_le_mul_pos` | 定理 |  |
| `FTC.wallis_bounds` | 定理 | `π·(2k+1)/(2k+2) ≤ 2·wallis k ≤ π`。 |
| **`FTC.tendsTo_wallis`** | 定理 | **Wallis 乘積** `2·Π_{j<k} (2j+2)²/((2j+1)(2j+3)) → π`。 |

---

## 171. Minilib.Fubini

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.UnifOn` | 定義 | `f` 在 `[a, b]` 上一致連續（給出一致連續模）。 |
| `Integral.R_cauchy'` | 定理 | 有一致連續模 ⇒ 等分 Riemann 和是 Cauchy 數列。 |
| `Integral.R_tendsTo'` | 定理 |  |
| `Integral.R_approx` | 定理 | 步長 `< δ`（`δ` 是 `ε` 的一致連續模）⇒ `\|R f a b n − ∫ₐᵇ f\| ≤ 2ε(b − a)`。 |
| `Integral.rsum_unifPts` | 定理 | 等分點上的 Riemann 和寫成有限和。 |
| `Integral.R_eq_sum` | 定理 |  |
| `Integral.step_mul` | 定理 | `(n + 1)·step = b − a`。 |
| `Integral.abs_sum_le` | 定理 | 有限和的估計：`\|uᵢ\| ≤ B`、`h ≥ 0` ⇒ `\|Σ_{i<N} uᵢ h\| ≤ B·(N h)`。 |
| `Integral.sumRange_neg'` | 定理 |  |
| `Integral.unif_pt_mem` | 定理 | 等分點 `a + i·h`（`i ≤ n + 1`）都在 `[a, b]` 內。 |
| `Integral.abs_R_sub_le` | 定理 | 點點相差 `≤ ε` ⇒ 等分 Riemann 和相差 `≤ ε(b − a)`。 |
| `Integral.abs_sub_swap` | 定理 |  |
| `Integral.abs_chain` | 定理 | 四段估計串起來。 |

### 矩形上的一致連續與 Fubini

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.UnifOn2` | 定義 | `f` 在矩形 `[a, b] × [c, d]` 上一致連續。 |
| `Integral.UnifOn2.swap` | 定理 |  |
| `Integral.UnifOn2.slice` | 定理 | 固定 `x`，對 `y` 一致連續（同一個模）。 |
| `Integral.UnifOn2.unifOn` | 定理 |  |
| `Integral.UnifOn2.integral_unifOn` | 定理 | 對 `y` 積分之後關於 `x` 一致連續。 |
| `Integral.R_R_comm` | 定理 | 雙重 Riemann 和可以交換求和順序。 |
| **`Integral.fubini`** | 定理 | **Fubini 定理**：`f` 在矩形上一致連續 ⇒ `∫ₐᵇ ∫_cᵈ f dy dx = ∫_cᵈ ∫ₐᵇ f dx dy`。 |

---

## 172. Minilib.EVT2

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.clamp` | 定義 | 把 `x` 夾進 `[a, b]`。 |
| `Integral.clamp_mem` | 定理 |  |
| `Integral.clamp_eq` | 定理 |  |
| `Integral.abs_clamp_sub` | 定理 |  |
| `Integral.continuousAt_clamp` | 定理 | 有一致連續模 ⇒ 與 `clamp` 合成後處處連續。 |
| **`Integral.EVT_min'`** | 定理 | **極值定理**（一致連續模版本）：`f` 在 `[a, b]` 上取得最小值。 |
| **`Integral.exists_min_rect`** | 定理 | **矩形上的極值定理**：`g` 在 `[a, b] × [c, d]` 上一致連續 ⇒ 取得最小值。 |

---

## 173. Minilib.PolyCalculus

### 連續與導數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Poly.continuousAt_eval`** | 定理 | **多項式處處連續**。 |
| `Poly.derivPoly` | 定義 | 形式導數：`(c + x·q)' = q + x·q'`。 |
| **`Poly.deriv_eval`** | 定理 | **多項式可微**，導數就是形式導數的值。 |

### 無窮遠行為

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Poly.mul_le_of_le_div` | 定理 | 除以正數再乘回：`x ≤ B/m ⇒ x·m ≤ B`（`m > 0`）。 |
| `Poly.le_mul_of_div_le` | 定理 | `B/m ≤ x ⇒ B ≤ x·m`（`m > 0`）。 |
| `Poly.mul_le_mul_of_nonpos` | 定理 | 乘以非正數反序：`x ≤ 0, a ≤ b ⇒ x·b ≤ x·a`。 |
| `Poly.PosAtTop` | 定義 | `x → +∞` 時最終 `≥` 某正數。 |
| `Poly.PosAtBot` | 定義 | `x → −∞` 時最終 `≥` 某正數。 |
| `Poly.NegAtBot` | 定義 | `x → −∞` 時最終 `≤` 某負數。 |
| `Poly.const_pos` | 定理 | 正常數兩端都為正。 |
| `Poly.step_atTop` | 定理 | Horner 一步保持 `+∞` 端為正：`g` 最終為正 ⇒ `c + x·g` 最終 `≥ 1`。 |
| `Poly.step_pos_atBot` | 定理 | Horner 一步在 `−∞` 端翻號：`g` 最終為正 ⇒ `c + x·g` 最終 `≤ −1`。 |
| `Poly.step_neg_atBot` | 定理 | Horner 一步在 `−∞` 端翻號：`g` 最終為負 ⇒ `c + x·g` 最終 `≥ 1`。 |
| **`Poly.pos_atTop`** | 定理 | **首項係數為正 ⇒ `x → +∞` 時最終為正**。 |
| **`Poly.atBot_parity`** | 定理 | **`x → −∞` 時的符號由次數奇偶決定**（首項係數為正）。 |
| `Poly.smul_append` | 定理 | `smul` 保持「首項」形式。 |
| `Poly.length_smul` | 定理 |  |
| `RealAnalysis.odd_degree_root_pos` | 定理 | 首項係數為正的奇次實多項式有實根。 |
| **`RealAnalysis.odd_degree_root`** | 定理 | **奇次實多項式必有實根**：`p = q ++ [k]`、`k ≠ 0`、次數 `q.length` 為奇數。 |

---

## 174. Minilib.Geometry

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point` | 定義 | 平面上的點。 |
| `Point.distSq` | 定義 | 兩點距離的平方。 |
| `Point.subP` | 定義 | 向量（以點表示）：`p - q`。 |
| `Point.dot` | 定義 | 內積。 |
| `Point.cross` | 定義 | 外積（二維純量行列式）。 |
| `Point.collinear` | 定義 | 三點共線：`(q - p) × (r - p) = 0`。 |
| `Point.zero` | 定義 | 原點向量。 |
| `Point.distSq_self` | 定理 | 距離平方的自反性：`distSq p p = 0`。 |
| `Point.distSq_comm` | 定理 | 距離平方的對稱性。 |
| `Point.cross_zero_left` | 定理 | 零向量與任何向量的外積為零。 |
| `Point.cross_zero_right` | 定理 | 零向量在右側的外積亦為零。 |
| `Point.cross_self` | 定理 | 向量與自己的外積為零。 |
| `Point.distSq_eq_zero_iff` | 定理 | 距離平方為零當且僅當兩點相同。 |
| `Point.collinear_left` | 定理 | 共線的退化情形：`(p, q, p)`。 |
| `Point.collinear_self` | 定理 | 退化共線：`(p, p, q)`。 |
| `Point.collinear_right` | 定理 |  |
| `Point.dot_comm` | 定理 | 內積交換。 |
| `Point.dot_zero_left` | 定理 | 零向量的內積為零（左側）。 |
| `Point.dot_zero_right` | 定理 | 零向量的內積為零（右側）。 |
| `Point.dot_neg_right` | 定理 | 與相反向量（右側）的內積為原內積的相反數。 |
| `Point.distSq_eq_dot_self` | 定理 | 距離平方即差向量與自己的內積（定義展開即是，畢氏定理前置）。 |
| `Point.distSq_nonneg` | 定理 | 距離平方非負。 |
| `Point.subP_self` | 定理 | 向量與自己的差為零向量。 |
| `Point.subP_zero_left` | 定理 | 減去零向量不變。 |
| `Point.cross_neg_left` | 定理 | 與相反向量（左側）的外積為原外積的相反數。 |
| `Point.cross_neg_right` | 定理 | 與相反向量（右側）的外積為原外積的相反數。 |
| `Point.pneg` | 定義 | 相反向量。 |
| `—` | 實例 | 向量加法（逐分量）。 |
| `Point.dot_add_left` | 定理 | 內積對左加法分配。 |
| `Point.dot_add_right` | 定理 | 內積對右加法分配。 |
| `Point.dot_pneg_left` | 定理 |  |
| `Point.dot_pneg_right` | 定理 |  |
| `Point.dot_pneg_both` | 定理 |  |
| `Point.dot_add_pneg_self` | 定理 | 垂直分解的核心引理：`u ⊥ w` 時 `dot (u + pneg w) (u + pneg w) = dot u u + dot w w`。 |
| `Point.pythagoras` | 定理 | 畢氏定理：兩向量垂直則距離平方相加。 |
| `Point.dot_add_self` | 定理 | 展開式：`\|u+w\|² = \|u\|² + 2(u·w) + \|w\|²`（不使用字面值 2）。 |
| `Point.dot_sub_self` | 定理 | 展開式：`\|u−w\|² = \|u\|² − 2(u·w) + \|w\|²`（不使用字面值 2）。 |
| `Point.parallelogram` | 定理 | 平行四邊形定律：`\|u+w\|² + \|u−w\|² = 2\|u\|² + 2\|w\|²`。 |
| `Point.sq_sub_sub` | 定理 | 一維的餘弦定理恆等式：`(x − z)² = (x − y)² + (z − y)² − 2(x − y)(z − y)`。 |
| **`Point.law_of_cosines`** | 定理 | **餘弦定理（向量形式）**：`\|p − r\|² = \|p − q\|² + \|r − q\|² − 2 (p − q)·(r − q)`。 `(p − q)·(r − q) = 0` 時就是畢氏定理。 |
| **`Point.pythagoras_converse`** | 定理 | **逆畢氏定理**：距離平方相加則兩向量垂直。 |
| `Point.scale` | 定義 | 純量乘法（逐分量）。 |
| `Point.dot_scale_left` | 定理 | 內積對左純量。 |
| `Point.dot_scale_right` | 定理 | 內積對右純量。 |
| `Point.cross_comm` | 定理 | 外積交換＝反對稱。 |
| `Point.cross_scale_left` | 定理 | 外積對左純量。 |
| `Point.cross_scale_right` | 定理 | 外積對右純量。 |
| `Point.subP_scale` | 定理 | 差向量的純量。 |
| `Point.distSq_scale` | 定理 | 距離平方的純量公式：`distSq (c·p) (c·q) = c²·distSq p q`。 |
| `Point.collinear_scale` | 定理 | 縮放不破壞共線性。 |

### 中點

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.midpoint` | 定義 | 中點。 |
| `Point.subP_midpoint_left` | 定理 | 中點與起點的差向量是半個差向量。 |

### 距離（開方）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.apollonius_coord` | 定理 | 一維中線恆等式：`m = k(a + b)`、`k + k = 1` ⇒ `(x − a)² + (x − b)² = 2(x − m)² + 2(a − m)²`。 |
| **`Point.apollonius`** | 定理 | **中線長公式（Apollonius）**：`M` 是 `AB` 的中點 ⇒ `\|PA\|² + \|PB\|² = 2\|PM\|² + 2\|AM\|²`。 |
| `Point.dist` | 定義 | 兩點距離 `√distSq`。 |
| `Point.dist_nonneg` | 定理 |  |
| `Point.mul_self_dist` | 定理 | `dist² = distSq`。 |
| `Point.dist_self` | 定理 |  |
| `Point.dist_comm` | 定理 |  |
| `Point.dist_eq_zero_iff` | 定理 |  |
| **`Point.dist_triangle`** | 定理 | **三角不等式**：`dist p r ≤ dist p q + dist q r`。 |
| **`Point.thales`** | 定理 | **Thales 定理**：`M` 是 `AB` 的中點、`\|CM\| = \|AM\|`（`C` 在以 `AB` 為直徑的圓上）⇒ `(A − C)·(B − C) = 0`（直徑所對的圓周角是直角）。 由中線長公式得 `\|CA\|² + \|CB\|² = \|AB\|²`，再用逆畢氏定理。 |

### 外心

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.sq_shift` | 定理 | 一維展開：`(a + p − b)² + (b − a)·2p = p² + (b − a)²`。 |
| `Point.equidist_of_dot` | 定理 | 若 `2 (B − A)·P = \|B − A\|²`，則 `O = A + P` 到 `A`、`B` 等距。 |
| **`Point.circumcenter_exists`** | 定理 | **三角形外心存在**：三點不共線 ⇒ 有一點到三頂點等距。 |

---

## 175. Minilib.PlaneCurve

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Curve.curvNum` | 定義 | 曲率的分子 `x'y'' − y'x''`。 |
| `Curve.speedSq` | 定義 | 速度平方 `x'² + y'²`。 |
| `Curve.speed` | 定義 | 速率 `\|γ'\|`。 |
| **`Curve.curvature`** | 定義 | **曲率** `κ = (x'y'' − y'x'')/\|γ'\|³`。 |
| `Curve.arcLength` | 定義 | 弧長 `∫ₐᵇ \|γ'\|`。 |
| `Curve.circle_deriv` | 定理 | 圓 `(r cos t, r sin t)` 的一、二階導數：`x' = −r sin`、`y' = r cos`、`x'' = −r cos`、`y'' = −r sin`。 |
| `Curve.circle_speedSq` | 定理 |  |
| `Curve.circle_curvNum` | 定理 |  |
| `Curve.circle_speed` | 定理 |  |
| **`Curve.circle_curvature`** | 定理 | **圓的曲率是 `1/r`**。 |
| **`Curve.circle_arcLength`** | 定理 | **圓的弧長** `∫₀^θ \|γ'\| = rθ`。 |
| **`Curve.line_curvNum`** | 定理 | **直線** `(a + ut, b + vt)` 的曲率為 0。 |
| **`Curve.graph_curvNum`** | 定理 | **函數圖形** `(t, f(t))` 的曲率分子是 `f''`。 |

---

## 176. Minilib.CurveRigid

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Curve.rotX` | 定義 | 旋轉後的向量場 `(cu − sv, su + cv)`。 |
| `Curve.rotY` | 定義 |  |
| `Curve.curvNum_rot` | 定理 | 旋轉保持曲率分子。 |
| `Curve.speedSq_rot` | 定理 | 旋轉保持速率。 |
| **`Curve.curvature_rot`** | 定理 | **曲率在剛體運動下不變**（平移不改變導數，旋轉見上）。 |
| `Curve.deriv_rigid` | 定理 | 剛體運動後的曲線 `(cx − sy + p, sx + cy + q)` 的導數就是旋轉後的導數。 |
| **`Curve.graph_curvature`** | 定理 | **函數圖形的曲率** `κ = f''/(1 + f'²)^{3/2}`。 |

---

## 177. Minilib.CurveFundamental

### 帶號積分：連續函數的全域原函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Curve.signedIntegral`** | 定義 | **帶號積分** `∫₀ˢ f`：`s ≥ 0` 時為 `∫₀ˢ f`，`s < 0` 時為 `−∫ₛ⁰ f`。 |
| `Curve.deriv_congr` | 定理 | 導數是局部性質：兩函數在 `a` 附近相等，導數相同。 |
| `Curve.deriv_signedIntegral_aux` | 定理 | 帶號積分求導的輔助版：任取 `a < 0`、`a ≤ s − 1`， 在 `s` 附近帶號積分等於 `∫ₐˢ f − ∫ₐ⁰ f`，再用 FTC 第一定理。 |
| **`Curve.deriv_signedIntegral`** | 定理 | **帶號積分是原函數**：`f` 處處連續 ⇒ `(∫₀ˢ f)' = f(s)`（所有 `s`，含負的）。 |
| `Curve.signedIntegral_zero` | 定理 | 帶號積分在 0 處為 0。 |

### 存在性：由曲率積分出曲線

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Curve.angleOf` | 定義 | 切角 `θ(s) = θ₀ + ∫₀ˢ κ`。 |
| **`Curve.deriv_angleOf`** | 定理 | **切角的導數是曲率** `θ' = κ`。 |
| `Curve.curveX` | 定義 | 由曲率造出的曲線的 x 分量 `x₀ + ∫₀ˢ cos θ`。 |
| `Curve.curveY` | 定義 | 由曲率造出的曲線的 y 分量 `y₀ + ∫₀ˢ sin θ`。 |
| `Curve.continuous_cos_angleOf` | 定理 | `cos θ`、`sin θ` 處處連續（θ 可微、cos/sin 可微）。 |
| `Curve.continuous_sin_angleOf` | 定理 | `sin θ` 處處連續。 |
| **`Curve.deriv_curve`** | 定理 | **曲線的一階導數是單位切向量** `(cos θ, sin θ)`。 |
| **`Curve.deriv_curve'`** | 定理 | **曲線的二階導數** `(−κ sin θ, κ cos θ)`。 |
| **`Curve.exists_curve_of_curvature`** | 定理 | **存在性**：任一處處連續的 `κ` 都是某條單位速率曲線的曲率， 且可指定起點與初始切角。 |

### 唯一性：同曲率單位速率曲線只差剛體運動

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Curve.curvNum_of_curvature` | 定理 | 單位速率時曲率分子就是曲率。 |
| **`Curve.frenet`** | 定理 | **Frenet 方程**：單位速率曲線的加速度是 `κ` 倍法向量， `x'' = −κy'`、`y'' = κx'`。由 `x'² + y'² = 1` 微分得 `x'x'' + y'y'' = 0`， 與曲率分子 `x'y'' − y'x'' = κ` 聯立解出。 |
| **`Curve.curve_unique_up_to_rigid`** | 定理 | **唯一性**：兩條單位速率、同曲率 `κ` 的曲線只差旋轉加平移。 兩切向量的內積 `u` 與外積 `v` 由 Frenet 方程知導數為零，故為常數 `c, s`（`c² + s² = 1`），且第二條的切向量處處是第一條的旋轉； 再積分回位置。 |
| **`Curve.plane_curve_fundamental`** | 定理 | **平面曲線基本定理**（存在 + 唯一）：處處連續的 `κ` 恰是一條 單位速率曲線的曲率，且任何兩條這樣的曲線只差剛體運動。 |

---

## 178. Minilib.Hyperbolic

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Hyperbolic.dsq` | 定義 | `\|z − w\|²`。 |
| `Hyperbolic.Invariant` | 定義 | `Δ` 在變換 `T` 下不變（交叉相乘形式）。 |
| `Hyperbolic.translate` | 定義 | 平移 `z ↦ z + b`。 |
| `Hyperbolic.dilate` | 定義 | 伸縮 `z ↦ az`。 |
| `Hyperbolic.invert` | 定義 | 反演 `z ↦ −1/z = (−x, y)/(x² + y²)`。 |
| `Hyperbolic.translate_invariant` | 定理 |  |
| `Hyperbolic.dilate_invariant` | 定理 |  |
| `Hyperbolic.dilate_upper` | 定理 |  |
| `Hyperbolic.invert_upper` | 定理 |  |
| **`Hyperbolic.invert_invariant`** | 定理 | **反演保持 `Δ`**：`\|1/z − 1/w\|² = \|z − w\|²/(\|z\|²\|w\|²)`、`Im(−1/z) = Im z/\|z\|²`。 |

---

## 179. Minilib.Mobius

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Hyperbolic.Upper` | 定義 | 保持上半平面。 |
| **`Hyperbolic.invariant_comp`** | 定理 | **不變變換的合成仍不變**。 |
| `Hyperbolic.upper_comp` | 定理 |  |
| `Hyperbolic.translate_upper` | 定理 |  |
| **`Hyperbolic.mobius`** | 定義 | **Möbius 變換**（實係數，`ad − bc = 1`）。 |
| `Hyperbolic.cancel_pos` | 定理 |  |
| `Hyperbolic.sq_pos_of_mul` | 定理 |  |
| `Hyperbolic.dilate_upper'` | 定理 |  |
| `Hyperbolic.scale_pos` | 定理 | `c = 0` 時的伸縮係數 `a/d > 0`。 |
| `Hyperbolic.cc_pos` | 定理 |  |
| **`Hyperbolic.mobius_upper`** | 定理 | **Möbius 變換保持上半平面**。 |
| **`Hyperbolic.mobius_invariant`** | 定理 | **Möbius 變換保持雙曲不變量**。 |
| `Hyperbolic.inv_mul_inv'` | 定理 |  |
| **`Hyperbolic.mobius_im`** | 定理 | **虛部公式** `Im M(z) = Im z / \|cz + d\|²`（`c ≠ 0`）。 |

---

## 180. Minilib.HyperbolicDist

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Hyperbolic.cosh` | 定義 | 雙曲餘弦 `cosh x = (eˣ + e⁻ˣ)/2`。 |
| `Hyperbolic.sinh` | 定義 | 雙曲正弦 `sinh x = (eˣ − e⁻ˣ)/2`。 |
| `Hyperbolic.two_inv_two` | 定理 |  |
| `Hyperbolic.cosh_zero` | 定理 |  |
| `Hyperbolic.sinh_zero` | 定理 |  |
| **`Hyperbolic.cosh_sq_sub_sinh_sq`** | 定理 | **`cosh² − sinh² = 1`**。 |
| **`Hyperbolic.cosh_add`** | 定理 | **加法公式** `cosh (x + y) = cosh x cosh y + sinh x sinh y`。 |
| `Hyperbolic.cosh_nonneg` | 定理 |  |
| `Hyperbolic.sinh_nonneg_of_nonneg` | 定理 | `x ≥ 0 ⇒ sinh x ≥ 0`。 |
| **`Hyperbolic.cosh_mono`** | 定理 | **`cosh` 在 `[0, ∞)` 上單調**：`0 ≤ x ≤ y ⇒ cosh x ≤ cosh y`。 |
| `Hyperbolic.le_of_cosh_le` | 定理 | `cosh` 在 `[0, ∞)` 上是單射的順序版：`cosh x ≤ cosh y ⇒ x ≤ y`（`x, y ≥ 0`）。 |
| `Hyperbolic.one_le_cosh` | 定理 |  |
| `Hyperbolic.arcosh` | 定義 | 反雙曲餘弦 `arcosh t = log (t + √(t² − 1))`（`t ≥ 1` 時有意義）。 |
| `Hyperbolic.arcosh_nonneg` | 定理 |  |
| **`Hyperbolic.cosh_arcosh`** | 定理 | **`cosh (arcosh t) = t`**（`t ≥ 1`）。 |
| **`Hyperbolic.sinh_arcosh`** | 定理 | **`sinh (arcosh t) = √(t² − 1)`**（`t ≥ 1`）。 |
| `Hyperbolic.arcosh_one` | 定理 |  |
| `Hyperbolic.arcosh_cosh` | 定理 | `arcosh (cosh x) = x`（`x ≥ 0`）。 |
| `Hyperbolic.coshDist` | 定義 | `cosh (hdist z w) = 1 + \|z − w\|²/(2 Im z · Im w)` 的右邊。 |
| **`Hyperbolic.hdist`** | 定義 | **雙曲距離公式**：`hdist z w = arcosh (1 + \|z − w\|²/(2 Im z · Im w))`。 |
| `Hyperbolic.sinhDist` | 定義 | `sinh (hdist z w)`，即 `√(coshDist² − 1)`。 |
| `Hyperbolic.dsq_nonneg` | 定理 |  |
| `Hyperbolic.dsq_comm` | 定理 |  |
| `Hyperbolic.dsq_self` | 定理 |  |
| `Hyperbolic.dsq_pos_of_ne` | 定理 |  |
| `Hyperbolic.one_le_coshDist` | 定理 |  |
| `Hyperbolic.coshDist_comm` | 定理 |  |
| `Hyperbolic.coshDist_self` | 定理 |  |
| `Hyperbolic.one_lt_coshDist` | 定理 | `z ≠ w ⇒ coshDist z w > 1`（上半平面內）。 |
| **`Hyperbolic.cosh_hdist`** | 定理 | **距離公式的 `cosh` 形式**：`cosh (hdist z w) = 1 + \|z−w\|²/(2 Im z Im w)`。 |
| `Hyperbolic.sinh_hdist` | 定理 |  |
| `Hyperbolic.hdist_nonneg` | 定理 |  |
| `Hyperbolic.hdist_comm` | 定理 |  |
| `Hyperbolic.hdist_self` | 定理 |  |
| **`Hyperbolic.hdist_eq_zero_iff`** | 定理 | **`hdist z w = 0 ↔ z = w`**（上半平面內）。 |
| `Hyperbolic.sinhDist_nonneg` | 定理 |  |
| `Hyperbolic.sinhDist_sq` | 定理 |  |
| `Hyperbolic.sinhDist_comm` | 定理 |  |
| **`Hyperbolic.hdist_invariant`** | 定理 | **保持 `Δ` 且保持上半平面的變換是等距**。 |
| **`Hyperbolic.hdist_mobius`** | 定理 | **Möbius 變換是等距**（`ad − bc = 1`）。 |
| `Hyperbolic.cosh_neg` | 定理 |  |
| **`Hyperbolic.hdist_vertical`** | 定理 | **垂直線上的距離公式**：`hdist (x, y) (x, y') = \|log y' − log y\|`。 |
| `Hyperbolic.lift` | 定義 | hyperboloid lift：上半平面點映到 Minkowski 空間的單位雙曲面。 |
| `Hyperbolic.mink` | 定義 | Minkowski 內積 `p₀q₀ − p₁q₁ − p₂q₂`。 |
| **`Hyperbolic.mink_lift`** | 定理 | **lift 把 `coshDist` 變成 Minkowski 內積**。 |
| `Hyperbolic.mink_lift_self` | 定理 |  |
| `Hyperbolic.mink_nonpos_of_perp` | 定理 | 與單位類時向量 `q` Minkowski 正交的向量是類空的：`mink u u ≤ 0`。 |
| **`Hyperbolic.mink_sq_le`** | 定理 | **反 Cauchy–Schwarz**：`q^⊥` 上 `(mink u v)² ≤ mink u u · mink v v`。 |
| **`Hyperbolic.mink_triangle`** | 定理 | **Minkowski 三角不等式（cosh 形式）**：單位類時向量 `mink p r ≤ mink p q · mink q r + √((mink p q)²−1) √((mink q r)²−1)`。 |
| **`Hyperbolic.hdist_triangle`** | 定理 | **雙曲距離的三角不等式**：`hdist z w ≤ hdist z u + hdist u w`。 |

---

## 181. Minilib.HyperbolicTriangle

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Hyperbolic.dir` | 定義 | 測地線 `p q` 在 `p` 處的切方向（半圓與垂直線的統一公式，指向 `q`）。 |
| `Hyperbolic.dot2` | 定義 |  |
| `Hyperbolic.cross2` | 定義 |  |
| `Hyperbolic.normSq2` | 定義 |  |
| `Hyperbolic.dir_ne_zero` | 定理 |  |
| `Hyperbolic.normSq2_pos` | 定理 |  |
| `Hyperbolic.exists_cos_eq` | 定理 | `[0, π]` 上 `cos` 取遍 `[-1, 1]`（IVT）。 |
| `Hyperbolic.arccos` | 定義 | 反餘弦：`[-1, 1]` 上取 `[0, π]` 中的原像（區間外為 `0`）。 |
| `Hyperbolic.arccos_spec` | 定理 |  |
| `Hyperbolic.sin_pos_of_lt_pi` | 定理 | `(0, π)` 上 `sin > 0`。 |
| **`Hyperbolic.cos_strictAnti`** | 定理 | **`cos` 在 `[0, π]` 上嚴格遞減**。 |
| `Hyperbolic.angleAt` | 定義 | 頂點 `p` 處的雙曲角：測地線 `pq`、`pr` 切方向的夾角（模型共形）。 |
| `Hyperbolic.dot2_sq_le` | 定理 |  |
| `Hyperbolic.angleAt_spec` | 定理 |  |
| `Hyperbolic.sinhDist_pos_of_ne` | 定理 |  |
| `Hyperbolic.normSq2_dir` | 定理 | `\|dir A B\|² = \|A − B\|² · \|A − B̄\|²`（`B̄` 為共軛反射）。 |
| **`Hyperbolic.sqrt_normSq2_dir`** | 定理 | **`\|dir A B\| = 2 Im A · Im B · sinh (hdist A B)`**。 |
| **`Hyperbolic.dot2_dir`** | 定理 | **切方向內積恆等式**（餘弦定律的分子）。 |
| **`Hyperbolic.cos_angleAt`** | 定理 | **雙曲餘弦定律**： `cos A = (cosh b cosh c − cosh a)/(sinh b sinh c)`（`a = BC, b = CA, c = AB`）。 |
| `Hyperbolic.heronS` | 定義 | Heron 量 `S = √(1 + 2 cosh a cosh b cosh c − cosh²a − cosh²b − cosh²c)`。 |
| `Hyperbolic.heronS_nonneg` | 定理 |  |
| **`Hyperbolic.sin_angleAt`** | 定理 | **正弦定律（Heron 形式）**：`sin A = S/(sinh b sinh c)`。 |
| `Hyperbolic.angleAt_pos_of_cross` | 定理 | 非退化（切方向不平行）⇒ 頂角嚴格介於 `0, π`，且 `S > 0`。 |
| `Hyperbolic.cos_pi_sub` | 定理 |  |
| `Hyperbolic.lt_of_cos_lt` | 定理 | `cos` 嚴格遞減的逆否形式：`[0, π]` 內 `cos y < cos x ⇒ x < y`。 |
| `Hyperbolic.heronS_sq_of_pos` | 定理 |  |
| `Hyperbolic.sin_add_angles_pos` | 定理 | `sin (α + β) > 0`（`S = heronS A B C > 0` 時）：分子化簡為 `S·(cosh c − 1)(cosh a + cosh b)` 除以正的分母。 |
| `Hyperbolic.cos_add_angles_add_cos_pos` | 定理 | `cos (α + β) + cos γ > 0`（`S = heronS A B C > 0` 時）：分子化簡為 `(cosh c − 1)·S²` 除以正的分母。 |
| **`Hyperbolic.angle_sum_lt_pi`** | 定理 | **雙曲三角形角和 `< π`**：非退化三角形三內角和嚴格小於 `π`（虧格為正）。 |
| **`Hyperbolic.defect_pos`** | 定理 | **虧格為正**：`π − (A + B + C) > 0`。 |

---

## 182. Minilib.VectorCalculus

### 平面曲線

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.HasCurveDeriv` | 定義 | 曲線 `γ` 在 `t` 的速度向量為 `v`：兩個分量各自可微。 |
| `Point.curve_const` | 定理 | 常數曲線速度為零。 |
| `Point.curve_line` | 定理 | 直線 `s ↦ p + s·v` 的速度是 `v`。 |
| `Point.curve_add` | 定理 | 速度對加法線性。 |
| `Point.curve_scale` | 定理 | 速度對常數縮放線性。 |
| **`Point.curve_dot`** | 定理 | **內積的乘積法則**：`(γ·η)' = γ'·η + γ·η'`。 |
| `Point.deriv_unique` | 定理 | 導數唯一。 |
| **`Point.tangent_perp_radius`** | 定理 | **圓上的切向量垂直於半徑**：若 `\|γ(s)\|²` 恆為常數，則 `γ(t) · γ'(t) = 0`。 |

### 偏導數、梯度、散度、旋度

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.HasPartialX` | 定義 | 對 `x` 的偏導數：固定 `y = p.2`。 |
| `Point.HasPartialY` | 定義 | 對 `y` 的偏導數：固定 `x = p.1`。 |
| `Point.HasGrad` | 定義 | 梯度 `∇f(p) = (∂f/∂x, ∂f/∂y)`。 |
| `Point.HasDiv` | 定義 | 散度 `div F = ∂F₁/∂x + ∂F₂/∂y`。 |
| `Point.HasCurl` | 定義 | 二維旋度（純量）`curl F = ∂F₂/∂x − ∂F₁/∂y`。 |
| `Point.grad_fst` | 定理 | 座標函數 `x` 的梯度是 `(1, 0)`。 |
| `Point.grad_snd` | 定理 | 座標函數 `y` 的梯度是 `(0, 1)`。 |
| `Point.grad_add` | 定理 | 梯度對加法線性。 |
| `Point.grad_mul` | 定理 | 梯度的乘積法則：`∇(fg) = g·∇f + f·∇g`。 |
| `Point.grad_xy` | 定理 | 例：`∇(xy) = (y, x)`。 |
| `Point.div_id` | 定理 | 例：恆等場 `F(q) = q` 的散度是 `2`。 |
| `Point.curl_rot` | 定理 | 例：旋轉場 `F(x, y) = (−y, x)` 的旋度是 `2`。 |

### Schwarz 定理（混合偏導可交換）

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.mvt_mul` | 定理 | 均值定理的乘法形式：`g(b) − g(a) = g'(c)·(b − a)`。 |
| `Point.abs_sub_le_of_mem` | 定理 | `c ≤ x ≤ c + h ⇒ \|x − c\| ≤ h`。 |

### 方框距離：讓 `Point → Real` 使用泛型極限

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.boxDist` | 定義 | 方框距離 `max(\|Δx\|, \|Δy\|)`（不需開方；與歐氏距離 `dist` 定義同樣的鄰域）。 |
| `Point.boxDist_lt` | 定理 | 兩個座標差都 `< δ` ⇒ 方框距離 `< δ`。 |
| `Point.instDistSpaceBox` | 實例 | 平面以方框距離作為 `DistSpace`，因此 `Limits` 的極限與連續直接適用於 `Point → Real`。 |
| `Point.secondDiff` | 定義 | 二階差分 `Δ(h) = f(x+h, y+h) − f(x+h, y) − (f(x, y+h) − f(x, y))`。 |
| `Point.secondDiff_xy` | 定理 | 先對 `x` 再對 `y` 用兩次均值定理：`Δ(h) = f_xy(ξ, η)·h·h`。 |
| `Point.secondDiff_yx` | 定理 | 先對 `y` 再對 `x`：`Δ(h) = f_yx(ξ, η)·h·h`。 |
| `Point.eq_of_abs_sub_lt` | 定理 | 任意小則相等：`∀ ε > 0, \|a − b\| < ε ⇒ a = b`。 |
| **`Point.schwarz`** | 定理 | **Schwarz 定理**：若 `f_x, f_y, f_xy, f_yx` 在 `p` 的方框鄰域內存在， 且 `f_xy`、`f_yx` 在 `p` 連續，則 `f_xy(p) = f_yx(p)`。 |
| **`Point.curl_grad`** | 定理 | **梯度場的旋度為零**：`F = ∇f` 且混合偏導滿足 Schwarz 定理的條件，則 `curl F = 0`。 |

---

## 183. Minilib.FDeriv

### 一維輔助：導數 ⇔ 線性誤差界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.abs_div_le` | 定理 | `\|A\| ≤ c·\|t\|`、`t ≠ 0` ⇒ `\|A / t\| ≤ c`。 |
| `Point.div_sub_eq` | 定理 | 差商與線性誤差的換算：`(A/t) − d = (A − d·t)/t`。 |
| **`Point.hasDerivAt_of_bound`** | 定理 | **線性誤差界 ⇒ 導數**：`\|φ x − φ a − d(x − a)\| ≤ ε\|x − a\|` ⇒ `φ'(a) = d`。 |
| **`Point.bound_of_hasDerivAt`** | 定理 | **導數 ⇒ 線性誤差界**（`x = a` 時兩邊都是 0）。 |
| **`Point.mvt_between`** | 定理 | **均值定理（不限大小順序）**：`g(y) − g(x) = g'(c)(y − x)`，`c` 在 `x` 與 `y` 之間。 |

### 全微分的定義與基本性質

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.boxDist_nonneg` | 定理 | 方框距離非負。 |
| `Point.abs_dot_le` | 定理 | 線性部分的估計：`\|g·(q − p)\| ≤ (\|g₁\| + \|g₂\|)·boxDist q p`。 |
| **`Point.HasFDerivAt`** | 定義 | **全微分**：`f` 在 `p` 可微，梯度為 `g`。 |
| `Point.boxDist_x` | 定理 | 只動 `x` 時方框距離就是 `\|x − p₁\|`。 |
| `Point.boxDist_y` | 定理 | 只動 `y` 時方框距離就是 `\|y − p₂\|`。 |
| `Point.fderiv_partialX` | 定理 | 全微分 ⇒ 對 `x` 的偏導數是 `g₁`。 |
| `Point.fderiv_partialY` | 定理 | 全微分 ⇒ 對 `y` 的偏導數是 `g₂`。 |
| **`Point.fderiv_grad`** | 定理 | **全微分 ⇒ 梯度存在且就是 `g`**。 |
| **`Point.fderiv_continuousAt`** | 定理 | **全微分 ⇒ 連續**。 |

### 線性法則

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.fderiv_const` | 定理 | 常數函數的全微分是 `0`。 |
| `Point.fderiv_fst` | 定理 | 座標函數 `x` 的全微分是 `(1, 0)`。 |
| `Point.fderiv_snd` | 定理 | 座標函數 `y` 的全微分是 `(0, 1)`。 |
| `Point.fderiv_add` | 定理 | 全微分對加法線性。 |
| `Point.fderiv_const_mul` | 定理 | 全微分對常數倍線性。 |

### C¹ 判準：偏導連續 ⇒ 全微分

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.continuousAt_le` | 定理 | 連續的 `≤` 版本（含 `q = p`）。 |
| `Point.abs_sub_self_lt'` | 定理 | `\|0\| < r`（`r > 0`），方框估計的常用片段。 |
| **`Point.fderiv_of_continuous_partials`** | 定理 | **C¹ 判準**：`f_x`、`f_y` 在 `p` 的鄰域存在且在 `p` 連續 ⇒ `f` 在 `p` 全微分，梯度 `(f_x(p), f_y(p))`。 證明：`f(q) − f(p)` 拆成先沿 `x`、再沿 `y` 的兩段，各用一次均值定理。 |
| `Point.continuousAt_fst` | 定理 | 座標函數 `x` 連續（方框距離下）。 |
| `Point.continuousAt_snd` | 定理 | 座標函數 `y` 連續（方框距離下）。 |
| `Point.fderiv_xy` | 定理 | 例（C¹ 判準的用法）：`xy` 的全微分是 `(y, x)`。 |

### 曲線上的鏈式法則

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Point.lip_of_hasDerivAt` | 定理 | 一維：導數存在 ⇒ 局部 Lipschitz：`\|φ s − φ t\| ≤ (\|d\| + 1)·\|s − t\|`。 |
| `Point.curve_lip` | 定理 | 曲線局部 Lipschitz：`boxDist (γ s) (γ t) ≤ B·\|s − t\|`，`B = \|v₁\| + \|v₂\| + 2`。 |
| `Point.curve_lin` | 定理 | 曲線的線性近似：`\|g·(γ s − γ t) − (g·v)(s − t)\| ≤ (\|g₁\| + \|g₂\|)·η·\|s − t\|`。 |
| **`Point.fderiv_comp_curve`** | 定理 | **曲線上的鏈式法則**：`f` 在 `γ(t)` 全微分、`γ` 在 `t` 可微 ⇒ `(f ∘ γ)'(t) = ∇f(γ(t)) · γ'(t)`。 |

---

## 184. Minilib.LineIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Point.lineIntegral`** | 定義 | **線積分** `∫_γ F · dr = ∫ₐᵇ F(γ(t)) · γ'(t) dt`。 |
| `Point.lineIntegral_add` | 定理 | 線積分對向量場相加。 |
| `Point.lineIntegral_scale` | 定理 | 線積分對向量場的常數倍。 |
| **`Point.line_integral_grad`** | 定理 | **梯度定理**：`φ` 在曲線上每點全微分、梯度為 `F`，`γ` 的速度為 `γ'`，被積函數連續 ⇒ `∫_γ F · dr = φ(γ(b)) − φ(γ(a))`。 |
| **`Point.line_integral_grad_closed`** | 定理 | **保守場的環路積分為零**：閉曲線 `γ(a) = γ(b)` 上 `∮ ∇φ · dr = 0`。 |
| **`Point.line_integral_grad_indep`** | 定理 | **與路徑無關**：兩條端點相同的曲線上，保守場的線積分相等。 |
| `Point.line_integral_xy` | 定理 | 範例：`F(x, y) = (y, x) = ∇(xy)`，沿任何（可微）曲線的線積分等於 `x y` 在端點的差。 |

---

## 185. Minilib.Green

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.R_congr` | 定理 | 等分 Riemann 和只用到 `[a, b]` 上的值。 |
| **`Integral.integral_congr`** | 定理 | **積分只看 `[a, b]` 上的值**。 |
| `Integral.R_sub` | 定理 |  |
| `Integral.integral_sub'` | 定理 | 一致連續模版本的線性：`∫ (f − g) = ∫ f − ∫ g`。 |
| **`Integral.ftc2'`** | 定理 | 一致連續模版本的**微積分基本定理**（第二部分）。 |

### Green 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Integral.green_rect`** | 定理 | **矩形上的 Green 定理**：`∬ (Qₓ − P_y) = ∮ P dx + Q dy`（邊界按對邊分組）。 |
| `Integral.unifOn2_const` | 定理 |  |
| `Integral.green_area` | 定理 | 範例：`Q = x`、`P = 0`（`Qₓ = 1`、`P_y = 0`）給出矩形面積 `∬ 1 = (b − a)(d − c)`。 |

---

## 186. Minilib.CauchyRect

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.rectBoundary` | 定義 | 矩形邊界上 `∮ P dx + Q dy`（Green 定理的形式）。 |
| `Integral.double_zero` | 定理 |  |
| **`Integral.cauchy_rect`** | 定理 | **矩形上的 Cauchy 定理**：`∮ f dz` 的實部與虛部都是 0。 |

---

## 187. Minilib.Prob

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Set.Disjoint` | 定義 | 兩集合不相交。 |
| `ProbSpace` | 類別 | 有限可加機率空間。 |
| `ProbSpace.p_add_compl` | 定理 | 全集分解：`P s + P sᶜ = 1`。 |
| `ProbSpace.p_compl` | 定理 | 補集公式：`P sᶜ = 1 − P s`。 |
| `ProbSpace.p_le_one` | 定理 | 機率不超過一。 |
| `ProbSpace.p_mono` | 定理 | 單調性：子事件的機率不超過父事件。 |
| `ProbSpace.p_union` | 定理 | 容斥公式：`P (s ∪ t) = P s + P t − P (s ∩ t)`。 |
| **`ProbSpace.p_union_le`** | 定理 | **Boole 不等式（聯集上界）**：`P(s ∪ t) ≤ P s + P t`。 |
| `ProbSpace.p_compl_union` | 定理 | 補集的容斥形式。 |
| `ProbSpace.p_inter_le_left` | 定理 | 交集機率不超過左事件。 |
| `ProbSpace.p_inter_le_right` | 定理 | 交集機率不超過右事件。 |
| `ProbSpace.p_diff_le` | 定理 | 差集機率不超過被減事件。 |

### 條件機率與 Bayes 定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ProbSpace.p_cond` | 定義 | 條件機率 `P(s \| t) = P (s ∩ t) / P t`（`P t ≠ 0` 時才有意義）。 |
| `ProbSpace.p_cond_le_one` | 定理 | 條件機率不超過一。 |
| `ProbSpace.p_cond_self` | 定理 | 自身條件機率為一。 |
| `ProbSpace.bayes` | 定理 | Bayes 定理：`P(s \| t) = P(t \| s) · P(s) / P(t)`。 |
| `ProbSpace.p_total` | 定理 | 全機率公式（二分割）：`t₁ ∪ t₂ = univ` 且不相交時 `P s = P (s ∩ t₁) + P (s ∩ t₂)`。 |
| `ProbSpace.p_cond_add` | 定理 | 條件機率的可加性：`s₁ ∩ s₂ = ∅` 時 `P(s₁∪s₂ \| t) = P(s₁\|t) + P(s₂\|t)`。 |
| `ProbSpace.p_diff` | 定理 | 差集公式：`P (s \ t) = P s − P (s ∩ t)`。 |

### 獨立性

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ProbSpace.Independent` | 定義 | 兩事件獨立：`P (s ∩ t) = P s · P t`。 |
| `ProbSpace.independent_symm` | 定理 | 獨立性對稱。 |
| `ProbSpace.independent_compl_left` | 定理 | 與補集事件獨立（左側）。 |
| `ProbSpace.independent_compl_right` | 定理 | 與補集事件獨立（右側）。 |
| `ProbSpace.independent_iff_cond` | 定理 | 獨立性與條件機率的等價。 |

---

## 188. Minilib.Stats

### 有限統計

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Stats.list_length_pos` | 定理 | 非空列表長度為正。 |
| `Stats.listSum` | 定義 | 列表的總和。 |
| `Stats.listSum_append` | 定理 | 總和對串接可拆。 |
| `Stats.listSum_nonneg` | 定理 | 全非負的列表，總和非負。 |
| `Stats.listSum_map_id` | 定理 | 恆等映射不變總和。 |
| `Stats.listSum_congr` | 定理 | 逐點相等的函數，總和相等。 |
| `Stats.listSum_add_map` | 定理 | 總和對逐點加法分配。 |
| `Stats.listSum_map_mul_right` | 定理 | 逐點右乘常數的總和。 |
| `Stats.listSum_map_mul_neg_left` | 定理 | 逐點左乘取負的總和。 |
| `Stats.listSum_map_mul_neg_right` | 定理 | 逐點右乘取負的總和。 |
| `Stats.listSum_mono` | 定理 |  |
| `Stats.listSum_eq_zero` | 定理 | 全非負且總和為零，則每項為零。 |
| `Stats.mean` | 定義 | 平均數（總和除以長度；空列表定為 0）。 |
| `Stats.mean_nonneg` | 定理 | 非負資料的平均數非負。 |
| `Stats.mean_mono` | 定理 | 逐點不超過則平均數不超過（非空）。 |
| `Stats.variance` | 定義 | 變異數：偏差平方的平均。 |
| `Stats.listSum_map_const` | 定理 | 常數列表的總和＝長度 × 常數。 |
| `Stats.mean_map_const` | 定理 | 非空常數列表的平均數就是該常數。 |
| `Stats.variance_nonneg` | 定理 | 變異數非負。 |
| `Stats.mean_congr` | 定理 | 逐點相等的函數，平均數相等。 |
| `Stats.mean_add_map` | 定理 | 平均數對逐點加法分配（非空）。 |
| `Stats.mean_neg_map` | 定理 | 逐點取負的平均數為平均數取負。 |
| `Stats.variance_eq` | 定理 | 變異數的計算公式：`variance xs = mean (map sq xs) − mean xs²` （即 E[X²] − E[X]²）。 |

---

## 189. Minilib.DiscreteProb

### 均勻分佈：`ProbSpace` 公理的具體模型

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Stats.setFilter` | 定義 | 依集合過濾列表（用古典可判定性，故 `noncomputable`）。 |
| `Stats.setFilter_cons` | 定理 |  |
| `Stats.setFilter_empty` | 定理 | 過濾空集：什麼都留不下。 |
| `Stats.length_setFilter_univ` | 定理 | 過濾全集：原列表不變。 |
| `Stats.length_setFilter_union` | 定理 | 過濾不相交聯集：計數可加。 |
| `Stats.uniform` | 定義 | 非空列表上的均勻分佈：`P s = #{x ∈ xs \| s x} / xs.length`。 |
| `Stats.uniform_empty` | 定理 |  |
| `Stats.uniform_full` | 定理 |  |
| `Stats.setFilter_ne_nil_of_mem` | 定理 | 支撐引理：`s` 命中列表中的元素，則過濾結果非空。 |
| `Stats.uniform_pos` | 定理 | 均勻分佈：事件命中樣本點則機率嚴格為正。 |
| **`Stats.uniformProbSpace`** | 定義 | **`ProbSpace` 公理的具體模型**：非空列表上的均勻分佈。 這證明五條公理至少是相對一致的。 |

### n-ary 全機率公式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `ProbSpace.PairwiseDisjoint` | 定義 | 事件列表兩兩不相交。 |
| `ProbSpace.mem_foldr_union` | 定理 | 屬於列表聯集則屬於列表中某個集合。 |
| **`ProbSpace.p_total_list`** | 定理 | **n-ary 全機率公式**（相對形式）：事件列表兩兩不相交時， 交集的機率等於機率的列表總和。 |
| **`ProbSpace.p_total_list_univ`** | 定理 | **n-ary 全機率公式**：事件列表兩兩不相交且聯集為全集時， `P s = Σ P (s ∩ tᵢ)`。 |

### 期望值與 Markov 不等式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Stats.listSum_filter_le` | 定理 | 逐點不超過則過濾後的總和不超過全部總和（需非負）。 |
| `Stats.mem_setFilter_iff` | 定理 | 過濾列表中的元素都滿足條件且屬於原列表。 |
| `Stats.listSum_ge_mul_const` | 定理 | 列表元素皆 ≥ c 時，總和 ≥ 長度 × c。 |
| `Stats.le_div_iff_mul_le` | 定理 | 除法轉乘法：`a ≤ b / c ↔ a · c ≤ b`（`c > 0`）。 |
| `Stats.expectation` | 定義 | 期望值：均勻模型上隨機變數的平均。 |
| `Stats.listSum_map_add` | 定理 | 和的總和（任意樣本型別）。 |
| `Stats.listSum_map_const_mul` | 定理 | 常數倍的總和（任意樣本型別）。 |
| **`Stats.expectation_add`** | 定理 | **期望值的線性性（加法）**：`E[f + g] = E[f] + E[g]`。 |
| **`Stats.expectation_const_mul`** | 定理 | **期望值的線性性（常數倍）**：`E[c·f] = c·E[f]`。 |
| **`Stats.markov`** | 定理 | **Markov 不等式**（均勻模型）：非負隨機變數超過門檻 `c` 的 樣本點比例不超過 `E[f] / c`。 |

### 平均數平移與 Chebyshev

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Stats.mean_add_const` | 定理 | 平均數平移不變性：`mean (map (·+c) xs) = mean xs + c`。 |
| **`Stats.chebyshev`** | 定理 | **Chebyshev 不等式**（平方形式）：`c > 0` 時，偏離平均平方超過 `c` 的樣本點比例不超過 `variance xs / c`。 |
| `Stats.mean_map_mul` | 定理 | 平均數的常數倍：`mean(k·f(x)) = k·mean(f(x))`。 |
| `Stats.mean_const_mul` | 定理 | `mean(c·x) = c·mean(x)`。 |
| **`Stats.variance_add_const`** | 定理 | **變異數平移不變**：`Var(X + c) = Var(X)`。 |
| **`Stats.variance_const_mul`** | 定理 | **變異數的縮放**：`Var(cX) = c²·Var(X)`。 |

### 二項分布

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Stats.binomPmf`** | 定義 | **二項分布** `B(n, p)` 的機率質量：`P(X = k) = C(n, k)·pᵏ·(1 − p)ⁿ⁻ᵏ`。 |
| `Stats.natCast_eq_nsmul` | 定理 | `natCast m = m·1`。 |
| `Stats.binomPmf_nonneg` | 定理 | `0 ≤ p ≤ 1` ⇒ 每個機率非負。 |
| `Stats.binomPmf_sum` | 定理 | 機率總和為 1：`Σ_k C(n, k)·pᵏ·(1 − p)ⁿ⁻ᵏ = (p + (1 − p))ⁿ = 1`（二項式定理）。 |
| **`Stats.binom_mean`** | 定理 | **二項分布的期望值** `E[X] = Σ_k k·P(X = k) = np`。 |
| `Stats.natCast_sq_eq` | 定理 | `k(k − 1) + k = k²`（嵌入實數）。 |
| **`Stats.binom_fact2`** | 定理 | **二項分布的二階階乘動差** `E[X(X − 1)] = n(n − 1)p²`。 |
| **`Stats.binom_var`** | 定理 | **二項分布的變異數** `Var X = Σ (k − np)²·P(X = k) = np(1 − p)`。 |
| `Stats.sumRange_le` | 定理 | 逐項 `≤` ⇒ 有限和 `≤`。 |
| `Stats.sumRange_nonneg` | 定理 |  |
| **`Stats.binom_chebyshev`** | 定理 | **二項分布的 Chebyshev 不等式**：`c² · P(\|X − np\| ≥ c) ≤ np(1 − p)`。 |
| `Stats.devProb` | 定義 | `n` 次試驗中「`\|X − np\| ≥ nε`」的機率（即 `\|X/n − p\| ≥ ε`）。 |
| **`Stats.weak_lln`** | 定理 | **弱大數法則（Bernoulli）**：`n·ε²·P(\|X/n − p\| ≥ ε) ≤ p(1 − p)`。 |
| **`Stats.weak_lln_tendsTo`** | 定理 | **弱大數法則（極限形式）**：`P(\|X/n − p\| ≥ ε) → 0`。 |

---

## 190. Minilib.Weierstrass

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Stats.bernstein` | 定義 | Bernstein 多項式。 |
| `Stats.sumRange_le_on` | 定理 |  |
| `Stats.abs_sumRange_le` | 定理 |  |
| `Stats.bern_var` | 定理 | `Σ (k/n − x)² pₖ = x(1 − x)/n`。 |
| **`Stats.weierstrass`** | 定理 | **Weierstrass 逼近定理**。 |

---

## 191. Minilib.Complex

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex` | 結構 | 複數：實部與虛部。 |
| `Complex.ext` | 定理 | 外延性：實部虛部皆等則相等。 |

### 運算

| 名稱 | 種類 | 說明 |
|---|---|---|
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `—` | 實例 |  |
| `Complex.zero_re` | 定理 |  |
| `Complex.zero_im` | 定理 |  |
| `Complex.one_re` | 定理 |  |
| `Complex.one_im` | 定理 |  |
| `Complex.add_re` | 定理 |  |
| `Complex.add_im` | 定理 |  |
| `Complex.neg_re` | 定理 |  |
| `Complex.neg_im` | 定理 |  |
| `Complex.mul_re` | 定理 |  |
| `Complex.mul_im` | 定理 |  |
| `Complex.normSq` | 定義 | 模平方 `\|z\|² = re² + im²`。 |
| `Complex.inv` | 定義 | 倒數：`z⁻¹ = conj z / \|z\|²`（`z = 0` 時給出 `0`）。 |
| `Complex.normSq_nonneg` | 定理 |  |
| `Complex.normSq_eq_zero` | 定理 | `\|z\|² = 0 ↔ z = 0`。 |
| `Complex.normSq_ne_zero` | 定理 |  |

### 域結構

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`—`** | 實例 | **複數是域**：環公理逐分量化為實數恆等式，以 `grind` 證明。 |
| `Complex.inv_re` | 定理 |  |
| `Complex.inv_im` | 定理 |  |

### 實數嵌入與虛數單位

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.ofReal` | 定義 | 實數嵌入 `r ↦ r + 0i`。 |
| `Complex.I` | 定義 | 虛數單位 `i`。 |
| `Complex.ofReal_re` | 定理 |  |
| `Complex.ofReal_im` | 定理 |  |
| `Complex.I_re` | 定理 |  |
| `Complex.I_im` | 定理 |  |
| `Complex.ofReal_zero` | 定理 |  |
| `Complex.ofReal_one` | 定理 |  |
| `Complex.ofReal_inj` | 定理 |  |
| `Complex.ofReal_add` | 定理 |  |
| `Complex.ofReal_neg` | 定理 |  |
| `Complex.ofReal_mul` | 定理 |  |
| **`Complex.I_mul_I`** | 定理 | **`i² = −1`**。 |
| `Complex.I_ne_zero` | 定理 |  |
| `Complex.re_add_im` | 定理 | 標準形：`z = re + im · i`。 |

### 共軛

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.conj` | 定義 | 共軛 `conj (a + bi) = a − bi`。 |
| `Complex.conj_re` | 定理 |  |
| `Complex.conj_im` | 定理 |  |
| `Complex.conj_conj` | 定理 | 共軛是對合：`conj (conj z) = z`。 |
| `Complex.conj_add` | 定理 |  |
| `Complex.conj_neg` | 定理 |  |
| `Complex.conj_mul` | 定理 | 共軛保乘法。 |
| `Complex.conj_ofReal` | 定理 |  |
| `Complex.conj_I` | 定理 |  |
| `Complex.conj_eq_self` | 定理 | 共軛不動 ⇔ 是實數。 |

### 模平方

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Complex.mul_conj`** | 定理 | **`z · conj z = \|z\|²`**。 |
| `Complex.normSq_conj` | 定理 |  |
| `Complex.normSq_ofReal` | 定理 |  |
| `Complex.normSq_I` | 定理 |  |
| **`Complex.normSq_mul`** | 定理 | **模平方乘法性**：`\|zw\|² = \|z\|²\|w\|²`（Brahmagupta–Fibonacci 恆等式）。 |
| `Complex.normSq_pos` | 定理 | 非零複數的模平方為正。 |

### 模長

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.abs` | 定義 | 模長 `\|z\| = √(re² + im²)`。 |
| `Complex.abs_nonneg` | 定理 |  |
| `Complex.mul_self_abs` | 定理 | `\|z\|² = normSq z`。 |
| `Complex.abs_eq_zero` | 定理 |  |
| `Complex.abs_zero` | 定理 |  |
| `Complex.abs_I` | 定理 |  |
| `Complex.abs_ofReal` | 定理 | 實數的複數模長就是實數絕對值。 |
| `Complex.abs_conj` | 定理 |  |
| **`Complex.abs_mul`** | 定理 | **模長乘法性**：`\|zw\| = \|z\|\|w\|`。 |
| **`Complex.abs_add`** | 定理 | **三角不等式**：`\|z + w\| ≤ \|z\| + \|w\|`（Minkowski 不等式）。 |

### 複數平方根與二次方程

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.abs_re_le` | 定理 | 實部不超過模長：`\|re z\| ≤ \|z\|`。 |
| `Complex.imSign` | 定義 | 虛部的符號（`im ≥ 0` 取 `1`，否則 `−1`）。 |
| **`Complex.csqrt`** | 定義 | **複數平方根**：`√z = √((\|z\| + a)/2) + i·sign(b)·√((\|z\| − a)/2)`（`z = a + bi`）。 |
| `Complex.imSign_mul_self` | 定理 |  |
| `Complex.imSign_mul_abs` | 定理 | `sign(b)·\|b\| = b`。 |
| **`Complex.csqrt_mul_self`** | 定理 | **`√z · √z = z`**。 |
| **`Complex.quadratic_has_root`** | 定理 | **每個複係數二次方程都有根**（`a ≠ 0`）：`x = (−b + √(b² − 4ac)) / (2a)`。 |

### 實係數多項式的共軛根

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.conj_zero` | 定理 |  |
| `Complex.realPoly` | 定義 | 實係數多項式（係數經 `ofReal` 嵌入）。 |
| **`Complex.eval_conj`** | 定理 | **`p(z̄) = conj(p(z))`**（係數為實數）。 |
| **`Complex.conj_root`** | 定理 | **實係數多項式的根成對出現**：`p(z) = 0` ⇒ `p(z̄) = 0`。 |
| **`Complex.inv_eq_conj`** | 定理 | **單位複數的倒數是共軛**：`\|z\| = 1` ⇒ `z⁻¹ = z̄`。 |
| **`Complex.normSq_add_sub`** | 定理 | **複數的平行四邊形定律**：`\|z + w\|² + \|z − w\|² = 2(\|z\|² + \|w\|²)`。 |

---

## 192. Minilib.ComplexDeriv

| 名稱 | 種類 | 說明 |
|---|---|---|
| `RealAnalysis.hasDerivAt_of_bound` | 定理 | 以「`\|g(x+t) − g(x) − ct\| ≤ ε\|t\|`」刻劃實導數。 |
| `Complex.abs_im_le_abs` | 定理 |  |
| **`Complex.HasCDerivAt`** | 定義 | **複可微**。 |
| `Complex.hasCDerivAt_const` | 定理 |  |
| `Complex.hasCDerivAt_id` | 定理 |  |
| **`Complex.hasCDerivAt_sq`** | 定理 | **`(z²)' = 2z`**。 |
| **`Complex.cauchy_riemann`** | 定理 | **Cauchy–Riemann 方程**。 |

---

## 193. Minilib.ComplexRules

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.hasCDerivAt_congr` | 定理 |  |
| `Complex.of_bound` | 定理 | 誤差界帶常數 `K` 的版本。 |
| `Complex.cderiv_lip` | 定理 | 可微點附近的 Lipschitz 估計。 |
| `Complex.abs_add3` | 定理 |  |
| **`Complex.hasCDerivAt_add`** | 定理 | **和的法則**。 |
| `Complex.mul_rule_lin` | 定理 | 積的法則的收尾估計（純實數不等式）。 |
| **`Complex.hasCDerivAt_mul`** | 定理 | **積的法則**：`(fg)' = f'·g + f·g'`。 |
| `Complex.hasCDerivAt_const_mul` | 定理 | 常數倍。 |
| `Complex.chain_lin` | 定理 | 合成法則的收尾估計。 |
| **`Complex.hasCDerivAt_comp`** | 定理 | **合成法則**：`(f ∘ g)'(z) = f'(g z)·g'(z)`。 |
| **`Complex.hasCDerivAt_eval`** | 定理 | **多項式是全純的**：`eval p` 處處複可微，導數是形式導數的值。 |

---

## 194. Minilib.CExpDeriv

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.cexp_lin` | 定理 | 收尾的實數估計。 |
| **`Complex.cexp_small`** | 定理 | **`\|e^h − 1 − h\| ≤ 6ε\|h\|`**（`\|h\|` 夠小）。 |
| **`Complex.hasCDerivAt_cexp`** | 定理 | **`(e^z)' = e^z`**：複指數處處全純。 |

### 複三角函數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.half` | 定義 | `1/2`（複數）。 |
| `Complex.half_two` | 定理 |  |
| `Complex.ccos` | 定義 | `ccos z = (e^{iz} + e^{−iz})/2`。 |
| `Complex.csin` | 定義 | `csin z = (e^{iz} − e^{−iz})/(2i)`。 |
| `Complex.hasCDerivAt_cexp_mul` | 定理 |  |
| `Complex.ccos_eq` | 定理 |  |
| `Complex.csin_eq` | 定理 |  |
| `Complex.alg_ccos` | 定理 |  |
| `Complex.alg_csin` | 定理 |  |
| `Complex.alg_sq` | 定理 |  |
| **`Complex.hasCDerivAt_ccos`** | 定理 | **`(cos z)' = −sin z`**。 |
| **`Complex.hasCDerivAt_csin`** | 定理 | **`(sin z)' = cos z`**。 |
| **`Complex.csin_sq_add_ccos_sq`** | 定理 | **`sin² z + cos² z = 1`**。 |

---

## 195. Minilib.PathIntegral

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.CCont` | 定義 | 複函數處處連續。 |
| `Complex.seg` | 定義 | 線段的參數化 `a + t(b − a)`。 |
| `Complex.seg_zero` | 定理 |  |
| `Complex.seg_one` | 定理 |  |
| `Complex.seg_sub` | 定理 |  |
| `Complex.abs_seg_sub` | 定理 |  |
| `Complex.small_mul` | 定理 | `η = ε/(c + 1)`：`x < η ⇒ x·c < ε`，且 `η·c ≤ ε`。 |
| `Complex.abs_re_sub_le` | 定理 |  |
| `Complex.abs_im_sub_le` | 定理 |  |
| `Complex.seg_cont` | 定理 | 連續的 `f` 沿線段：`t ↦ f(seg t)·(b − a)` 的實部、虛部連續。 |
| `Complex.segInt` | 定義 | 沿線段 `[a, b]` 的積分 `∫ f dz`。 |
| `Complex.deriv_along_seg` | 定理 | 複可微 `F` 沿線段的實導數。 |
| **`Complex.segInt_primitive`** | 定理 | **路徑積分的基本定理**：`F' = f` 連續 ⇒ `∫_{[a,b]} f dz = F(b) − F(a)`。 |
| `Complex.polyInt` | 定義 | 折線 `z₀ → z₁ → ⋯ → zₙ` 上的積分。 |
| `Complex.endpt` | 定義 | 折線的終點。 |
| **`Complex.polyInt_primitive`** | 定理 | **伸縮**：有原函數時，折線積分 `= F(終點) − F(起點)`。 |
| **`Complex.polyInt_closed`** | 定理 | **有原函數 ⇒ 沿閉折線的積分為 0**。 |
| `Complex.triangle_zero` | 定理 | 例：三角形 `a → b → c → a`。 |

---

## 196. Minilib.SegIntAlg

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Integral.integral_affine_prim` | 定理 | 仿射代換的反導數形式。 |
| **`Integral.integral_affine`** | 定理 | **仿射代換**（`α > 0`）。 |
| `Integral.cont_one_sub` | 定理 |  |
| **`Integral.integral_reflect`** | 定理 | **反射**：`∫₀¹ g(1 − t) dt = ∫₀¹ g`。 |
| `Integral.integral_halves` | 定理 | 中點分割的實數版：`∫₀¹ g(t/2)/2 + ∫₀¹ g(t/2 + 1/2)/2 = ∫₀¹ g`。 |
| `Complex.re_ofReal_mul` | 定理 |  |
| `Complex.im_ofReal_mul` | 定理 |  |
| `Complex.segRe` | 定義 | 沿線段的被積函數（實部、虛部）。 |
| `Complex.segIm` | 定義 |  |
| `Complex.segInt_eq` | 定理 |  |
| `Complex.seg_rev` | 定理 |  |
| **`Complex.segInt_rev`** | 定理 | **反向**：`∫_{[b,a]} f = −∫_{[a,b]} f`。 |
| `Complex.rhalf` | 定義 | `1/2`（實數）。 |
| `Complex.rhalf_pos` | 定理 |  |
| `Complex.rhalf_add` | 定理 |  |
| `Complex.mid` | 定義 | 中點。 |
| `Complex.ofReal_rhalf` | 定理 |  |
| **`Complex.segInt_split`** | 定理 | **中點分割**：`∫_{[a,b]} f = ∫_{[a,m]} f + ∫_{[m,b]} f`。 |
| **`Complex.segInt_ML`** | 定理 | **ML 估計**：`\|f\| ≤ M` 於線段上 ⇒ `\|∫_{[a,b]} f\| ≤ 2M\|b − a\|`。 |
| `Complex.tri` | 定義 | 沿三角形 `a → b → c → a` 的積分。 |
| **`Complex.tri_subdiv`** | 定理 | **四分**：大三角形的積分 = 四個中點子三角形的積分之和。 |

---

## 197. Minilib.GoursatPrep

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Complex.ccont_of_deriv`** | 定理 | **處處複可微 ⇒ 連續**。 |
| `Complex.segInt_add` | 定理 |  |
| `Complex.tri_add` | 定理 |  |
| `Complex.hasCDerivAt_lin_prim` | 定理 | 線性函數 `p + qz` 有原函數 `pz + q·z²/2`。 |
| **`Complex.tri_linear`** | 定理 | **線性函數沿三角形積分為 0**。 |

### 三角形、周長、子三角形

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.Tri` | 結構 | 三角形（三個頂點）。 |
| `Complex.perim` | 定義 | 周長。 |
| `Complex.triOf` | 定義 |  |
| `Complex.sub1` | 定義 |  |
| `Complex.sub2` | 定義 |  |
| `Complex.sub3` | 定義 |  |
| `Complex.sub4` | 定義 |  |
| `Complex.triOf_subdiv` | 定理 |  |
| `Complex.mid_eq` | 定理 |  |
| `Complex.abs_half_mul` | 定理 |  |
| `Complex.abs_sub_swap'` | 定理 |  |
| `Complex.perim_of` | 定理 | 子三角形各邊都是原三角形某邊的一半。 |
| `Complex.perim_sub1` | 定理 |  |
| `Complex.perim_sub2` | 定理 |  |
| `Complex.perim_sub3` | 定理 |  |
| `Complex.perim_sub4` | 定理 |  |
| `Complex.perim_nonneg` | 定理 |  |
| `Complex.edges_le` | 定理 | 三邊都不超過周長。 |
| `Complex.jump_le` | 定理 | 子三角形的頂點 `a` 離原頂點 `a` 不超過周長。 |
| `Complex.seg_near` | 定理 | 邊上的點：`\|seg u v t − a\| ≤ 2·周長`（`u, v` 是頂點）。 |

### 選取與套疊

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.pick` | 定義 | 選出 `4\|∫\| ≥ \|∫_△\|` 的子三角形。 |
| `Complex.pick_spec` | 定理 |  |
| `Complex.nest` | 定義 | 套疊序列 `△ₙ`。 |
| `Complex.pw2` | 定義 | `2ⁿ`（實數）。 |
| `Complex.pw2_pos` | 定理 |  |
| `Complex.pw2_ge` | 定理 |  |
| `Complex.rhalf_two` | 定理 |  |
| **`Complex.nest_spec`** | 定理 | **套疊序列的性質**。 |
| `Complex.nest_jump` | 定理 |  |

---

## 198. Minilib.Goursat

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.nest_cauchy` | 定理 | `\|aₙ₊ₖ − aₙ\| ≤ 2pₙ − 2pₙ₊ₖ`。 |
| `Complex.perim_anti` | 定理 |  |
| `Complex.perim_small` | 定理 | 周長可以任意小：`c·pₙ < ε`。 |
| `Complex.nest_limit` | 定理 | 頂點序列的實部、虛部的極限。 |
| `Complex.eq_zero_of_le_eps` | 定理 | 收尾：`∀ ε > 0, x ≤ εC` 且 `x ≥ 0` ⇒ `x = 0`。 |
| `Complex.edge_bound` | 定理 | 每條邊的 ML 估計：邊上 `\|E\| ≤ K` ⇒ `\|∫\| ≤ 2K·邊長`。 |
| `Complex.ccont_add` | 定理 |  |
| **`Complex.goursat_core`** | 定理 | **Goursat 的核心**：`f` 連續，且在套疊三角形頂點的極限點可微 ⇒ 沿 `T` 的積分為 0。 |
| **`Complex.goursat`** | 定理 | **Goursat 定理**：整函數沿三角形的積分為 0。 |

---

## 199. Minilib.GoursatVertex

### 凸包

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.inHull` | 定義 | `p` 在三角形 `T` 的凸包內。 |
| `Complex.hull_a` | 定理 |  |
| `Complex.hull_sub` | 定理 |  |
| `Complex.pick_cases` | 定理 |  |
| `Complex.hull_nest` | 定理 |  |
| **`Complex.goursat_avoid`** | 定理 | **避開例外點的 Goursat**。 |

### 外積

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.cross` | 定義 | 外積。 |
| `Complex.abs_cross_le` | 定理 |  |
| `Complex.cross_lin` | 定理 |  |
| `Complex.lower_bound` | 定理 | 由外積給出的距離下界：`κ ≤ \|α\|·\|D\|` 或 `κ ≤ \|β\|·\|D\|` ⇒ `κ ≤ K·\|αv₁ + βv₂\|`（`K = \|v₁\| + \|v₂\| + 1`）。 |
| `Complex.rho_of` | 定理 | 以 `\|D\|/8 ≤ K·\|p − e\|` 得到 `ρ`。 |
| `Complex.rhalf_val` | 定理 |  |
| `Complex.side1_far` | 定理 | 側三角形一：`⟨mid e u, u, v⟩` 的凸包離 `e` 有正距離（`cross ≠ 0`）。 |
| `Complex.side2_far` | 定理 | 側三角形二：`⟨mid e u, v, mid v e⟩`。 |

### 共線的情形

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.segInt_line` | 定理 | 沿直線 `t ↦ e + t(w − e)` 的線段積分化成實積分之差。 |
| `Complex.segInt_self` | 定理 |  |
| **`Complex.tri_collinear`** | 定理 | **共線三角形**：`v = e + λ(u − e)` ⇒ `∫_△ g = 0`。 |
| `Complex.collinear_of_cross` | 定理 | 外積為 0 且 `u ≠ e` ⇒ `v` 在直線 `eu` 上。 |

### 例外頂點

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.qh` | 定義 | `2⁻ᵏ`。 |
| `Complex.qh_pos` | 定理 |  |
| `Complex.qh_pw` | 定理 |  |
| `Complex.qh_small` | 定理 |  |
| `Complex.tri_decomp` | 定理 | 靠近 `e` 的分解：`△(e, b, c) = △(e, b', c') + 兩個側三角形`。 |
| `Complex.mid_seg_left` | 定理 |  |
| `Complex.mid_seg_right` | 定理 |  |
| `Complex.cross_scale` | 定理 |  |
| **`Complex.tri_vertex`** | 定理 | **例外點版的 Goursat**：`g` 連續、除了頂點 `e` 外可微 ⇒ `∫_{△(e,u,v)} g = 0`。 |

---

## 200. Minilib.CPrimitive

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.ccont_const` | 定理 |  |
| `Complex.segInt_const` | 定理 | 常數的線段積分：`∫_{[a,b]} c dz = c(b − a)`。 |
| `Complex.prim_diff` | 定理 | `G(w) − G(z) = ∫_{[z,w]} g`。 |
| **`Complex.hasCDerivAt_prim`** | 定理 | **原函數**：`G(z) = ∫_{[e,z]} g` 滿足 `G' = g`。 |
| **`Complex.cauchy_polygon`** | 定理 | **閉折線上的 Cauchy 定理**。 |
| `Complex.cauchy_polygon_entire` | 定理 | 整函數：沿閉折線 `∮ f = 0`。 |

---

## 201. Minilib.CircleInt

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.PCont` | 定義 | 實參數複值函數在 `t` 連續。 |
| `Complex.HasCurveDeriv` | 定義 | 實參數複值函數的導數。 |
| `Complex.CContAt` | 定義 | 複函數在一點連續。 |
| `Complex.ccontAt_of_deriv` | 定理 |  |
| `Complex.curve_of_bound` | 定理 |  |
| `Complex.curve_lip` | 定理 |  |
| `Complex.pcont_of_curve` | 定理 |  |
| `Complex.curve_comp` | 定理 | 曲線的鏈鎖律：`(F ∘ φ)' = F'(φ t)·φ'(t)`。 |
| `Complex.curve_re` | 定理 | 曲線導數 ⇒ 實部、虛部的實導數。 |
| `Complex.pcont_re` | 定理 |  |
| `Complex.pcont_comp` | 定理 |  |
| `Complex.pcont_const` | 定理 |  |
| `Complex.pcont_mul` | 定理 | 乘積的連續性。 |

### 圓周

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.curve_cis` | 定理 |  |
| `Complex.circ` | 定義 | 圓周 `a + r·cis t`。 |
| `Complex.dcirc` | 定義 | 圓周的切向量 `r·i·cis t`。 |
| `Complex.curve_circ` | 定理 |  |
| `Complex.pcont_dcirc` | 定理 |  |
| `Complex.circ_two_pi` | 定理 |  |
| **`Complex.circInt`** | 定義 | **圓周積分** `∮_{\|z − a\| = r} f dz`。 |
| **`Complex.circInt_primitive`** | 定理 | **在圓周上有原函數 ⇒ `∮ f = 0`**。 |

### `1/z`

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.abs_inv_mul` | 定理 |  |
| **`Complex.hasCDerivAt_inv`** | 定理 | **`(1/z)' = −1/z²`**（`w ≠ 0`）。 |
| **`Complex.circInt_inv_center`** | 定理 | **`∮_{\|z − a\| = r} dz/(z − a) = 2πi`**（`r ≠ 0`）。 |

---

## 202. Minilib.CMeanValue

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.hasCDerivAt_local` | 定理 | 局部相等的函數有相同的導數。 |
| `Complex.dq` | 定義 | 差商。 |
| `Complex.dq'` | 定義 | 差商在 `z ≠ a` 的導數。 |
| `Complex.dq_deriv` | 定理 |  |
| `Complex.dq_cont` | 定理 | 差商處處連續（`d = f'(a)`）。 |
| `Complex.circ_ne` | 定理 |  |
| `Complex.re_I_mul` | 定理 |  |
| `Complex.im_I_mul` | 定理 |  |
| **`Complex.mean_value`** | 定理 | **均值性質**：`∫₀^{2π} f(a + r e^{it}) dt = 2π f(a)`。 |
| **`Complex.circInt_cauchy_center`** | 定理 | **Cauchy 積分公式（圓心）**：`∮_{\|z−a\|=r} f(z)/(z − a) dz = 2πi·f(a)`。 |

---

## 203. Minilib.Liouville

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.sub_ne_of_ne` | 定理 |  |
| `Complex.two_pi_pos` | 定理 |  |
| `Complex.abs_dcirc` | 定理 |  |
| `Complex.abs_circ_sub` | 定理 |  |
| `Complex.circInt_congr` | 定理 |  |
| `Complex.circInt_add` | 定理 |  |
| `Complex.circInt_cmul` | 定理 |  |
| **`Complex.circInt_ML`** | 定理 | **圓周積分的 ML 估計**。 |
| `Complex.abs_inv_le` | 定理 | `\|x\| ≥ m > 0` ⇒ `\|1/x\| ≤ 1/m`。 |
| `Complex.pcont_cmul` | 定理 |  |
| `Complex.pcont_add'` | 定理 |  |
| `Complex.pcont_inv_sub` | 定理 | `1/(z − u)` 沿圓周連續（`u` 不在圓周上）。 |
| `Complex.circInt_inv_sq` | 定理 | `∮ dz/(z − u)² = 0`（`u` 不在圓周上）。 |
| `Complex.circ_dist` | 定理 |  |
| `Complex.ne_of_dist` | 定理 |  |
| **`Complex.J_step`** | 定理 | **`J(u + h) − J(u) = O(\|h\|²)`**。 |
| **`Complex.J_const`** | 定理 | **`\|w − a\| < R` ⇒ `∮_{\|z−a\|=R} dz/(z − w) = 2πi`**。 |
| **`Complex.cauchy_formula`** | 定理 | **Cauchy 積分公式**：整函數 `f`、`\|w − a\| < R` ⇒ `∮_{\|z−a\|=R} f(z)/(z − w) dz = 2πi·f(w)`。 |
| `Complex.zero_of_mul_le` | 定理 | `∀ R ≥ R₀, X·R ≤ K` 且 `X ≥ 0` ⇒ `X = 0`。 |
| `Complex.abs_two_pi_I` | 定理 |  |
| **`Complex.liouville`** | 定理 | **Liouville 定理**：有界整函數是常數。 |
| **`Complex.fta_liouville`** | 定理 | **代數基本定理的第二個證明**（Liouville）：若 `p` 沒有根，`1/p` 是有界整函數，故 `p` 為常數，矛盾。 |

---

## 204. Minilib.MaxModulus

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.integral_pos_of_pos` | 定理 | 非負連續函數在內點為正 ⇒ 積分為正。 |
| `Complex.normSq_sub` | 定理 |  |
| `Complex.re_le_abs` | 定理 |  |
| **`Complex.max_on_circle_open`** | 定理 | **圓周上的最大模**：`\|f\| ≤ \|f(a)\|` 於 `\|z − a\| = r` ⇒ `f(a + re^{it}) = f(a)`（`0 < t < 2π`）。 |
| **`Complex.max_modulus`** | 定理 | **最大模原理**：`\|f\|` 在閉圓盤 `\|z − a\| ≤ R` 上於圓心取最大值 ⇒ `f` 在圓盤上恆為 `f(a)`。 |

---

## 205. Minilib.CExp

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.cexp` | 定義 | 複數指數：`cexp z = e^{Re z}(cos Im z + i sin Im z)`。 |
| `Complex.cis` | 定義 | `cis y = cos y + i sin y`。 |
| `Complex.cexp_re` | 定理 |  |
| `Complex.cexp_im` | 定理 |  |
| `Complex.cis_re` | 定理 |  |
| `Complex.cis_im` | 定理 |  |

### 加法公式

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.cexp_zero` | 定理 |  |
| **`Complex.cexp_add`** | 定理 | **加法公式** `e^{z + w} = e^z e^w`。 |
| `Complex.cexp_neg_mul_cexp` | 定理 |  |
| `Complex.cexp_ne_zero` | 定理 |  |
| `Complex.cexp_ofReal` | 定理 | 在實軸上就是實指數。 |
| `Complex.cexp_eq` | 定理 | `e^z = e^{Re z} · cis (Im z)`。 |

### Euler 公式與 De Moivre

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Complex.euler_formula`** | 定理 | **Euler 公式** `e^{iy} = cos y + i sin y`。 |
| `Complex.cexp_I_mul` | 定理 |  |
| `Complex.cis_add` | 定理 |  |
| `Complex.cis_zero` | 定理 |  |
| `Complex.normSq_cis` | 定理 | `\|e^{iy}\|² = cos² y + sin² y = 1`。 |
| **`Complex.abs_cis`** | 定理 | **`\|e^{iy}\| = 1`**：`cis y` 在單位圓上。 |
| **`Complex.abs_cexp`** | 定理 | **`\|e^z\| = e^{Re z}`**。 |
| **`Complex.de_moivre`** | 定理 | **De Moivre**：`cis(n·y) = (cis y)ⁿ`。 |

### `cis` 是 `z' = i·z`、`z(0) = 1` 的唯一解

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.deriv_cis` | 定理 | `cis` 滿足 `z' = i·z`：實部 `cos' = −sin`、虛部 `sin' = cos`。 |
| **`Complex.cis_unique`** | 定理 | **唯一性**：`z = f + i g` 滿足 `z' = i·z`（即 `f' = −g`、`g' = f`）且 `z(0) = 1` ⇒ `z = cis`。 能量法：`F = f − cos`、`G = g − sin` 滿足同樣的方程，`F² + G²` 的導數為零，而在 `0` 為零。 |

---

## 206. Minilib.Pi

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.continuousOn_cos` | 定理 |  |
| `Trig.continuousOn_sin` | 定理 |  |
| `Trig.sin_strictMono` | 定理 | `cos` 在 `[0, X]` 的內部為正 ⇒ `sin` 在 `[0, X]` 上嚴格遞增。 |
| **`Trig.exists_cos_eq_zero`** | 定理 | **`cos` 有正的零點**。 |
| **`Trig.exists_first_zero`** | 定理 | **`cos` 的第一個正零點存在**：`θ > 0`、`cos θ = 0`、`[0, θ)` 上 `cos > 0`。 `θ` 取 `{t ∈ [0, x₀] \| cos 在 [0, t] 上為正}` 的上確界（`x₀` 是某個零點）。 |
| **`Trig.halfPi`** | 定義 | **`π/2`**：`cos` 的第一個正零點。 |
| `Trig.halfPi_pos` | 定理 |  |
| `Trig.cos_halfPi` | 定理 |  |
| `Trig.cos_pos_of_lt_halfPi` | 定理 |  |
| `Trig.sin_halfPi` | 定理 | `sin (π/2) = 1`：`sin² = 1` 且 `sin` 在 `[0, π/2]` 上遞增、`sin 0 = 0`。 |
| **`Trig.pi`** | 定義 | **圓周率** `π = 2 · (π/2)`。 |
| `Trig.pi_pos` | 定理 |  |
| `Trig.cos_pi` | 定理 |  |
| `Trig.sin_pi` | 定理 |  |
| `Trig.cos_two_pi` | 定理 |  |
| `Trig.sin_two_pi` | 定理 |  |
| **`Trig.sin_add_two_pi`** | 定理 | **週期 `2π`**。 |
| `Trig.cos_add_two_pi` | 定理 |  |
| `Trig.sin_add_pi` | 定理 | `sin (x + π) = −sin x`、`cos (x + π) = −cos x`。 |
| `Trig.cos_add_pi` | 定理 |  |
| **`Complex.euler_identity`** | 定理 | **Euler 恆等式** `e^{iπ} = −1`（即 `e^{iπ} + 1 = 0`）。 |
| `Complex.euler_identity'` | 定理 |  |
| `Complex.cexp_two_pi_I` | 定理 | `e^{2πi} = 1`，以及 `cis` 的週期 `2π`。 |
| `Complex.cis_add_two_pi` | 定理 |  |

---

## 207. Minilib.Polar

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.cos_neg_sin_neg` | 定理 | `cos (−x) = cos x`、`sin (−x) = −sin x`。 |
| `Trig.sin_nonneg_of_le_pi` | 定理 | `[0, π]` 上 `sin ≥ 0`。 |
| **`Complex.polar_unit`** | 定理 | **單位複數都是 `cis θ`**，`0 ≤ θ < 2π`。 |
| **`Complex.polar`** | 定理 | **極座標** `z = \|z\| · cis θ`（`z ≠ 0`，`0 ≤ θ < 2π`）。 |

---

## 208. Minilib.RootsOfUnity

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.cis_nat_mul_two_pi` | 定理 | `cis(2πk) = 1`。 |
| **`Complex.root_of_unity`** | 定理 | **`cis(2πk/n)ⁿ = 1`**。 |
| `Complex.sin_pos_of_lt_pi` | 定理 | `(0, π)` 上 `sin > 0`。 |
| `Complex.eq_zero_of_cis_eq_one` | 定理 | `cis d = 1`、`0 ≤ d < 2π` ⇒ `d = 0`。 |
| **`Complex.cis_injOn`** | 定理 | **`cis` 在 `[0, 2π)` 上單射**。 |
| **`Complex.roots_distinct`** | 定理 | **`n` 個單位根兩兩不同**。 |

---

## 209. Minilib.RootsSum

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.omega` | 定義 | 本原 `n` 次單位根 `ω = cis(2π/n)`。 |
| `Complex.omega_ne_one` | 定理 |  |
| **`Complex.sum_roots_of_unity`** | 定理 | **`1 + ω + ⋯ + ωⁿ⁻¹ = 0`**（`n ≥ 2`）。 |

---

## 210. Minilib.TrigIneq

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.abs_sin_le_one` | 定理 |  |
| `Trig.abs_cos_le_one` | 定理 |  |
| `Trig.cos_le_one` | 定理 |  |
| `Trig.neg_one_le_cos` | 定理 |  |
| `Trig.ge_of_deriv_nonneg` | 定理 | 導數非負 ⇒ `g(x) ≥ g(0)`（`x ≥ 0`）。 |
| `Trig.sin_bounds` | 定理 | `x ≥ 0` ⇒ `−x ≤ sin x ≤ x`。 |
| **`Trig.abs_sin_le`** | 定理 | **`\|sin x\| ≤ \|x\|`**。 |
| **`Trig.one_sub_cos_le`** | 定理 | **`2(1 − cos x) ≤ x²`**。 |

---

## 211. Minilib.PiBounds

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.deriv_mul_id` | 定理 | 乘上 `t` 的導數（單項式的導數一層一層堆）。 |
| `Trig.sin_ge3` | 定理 | `6 sin x ≥ 6x − x³`（`x ≥ 0`）。 |
| `Trig.cos_le4` | 定理 | `24 cos x ≤ 24 − 12x² + x⁴`（`x ≥ 0`）。 |
| `Trig.sin_le5` | 定理 | `120 sin x ≤ 120x − 20x³ + x⁵`（`x ≥ 0`）。 |
| `Trig.cos_ge6` | 定理 | `720 cos x ≥ 720 − 360x² + 30x⁴ − x⁶`（`x ≥ 0`）。 |
| `Trig.one_lt_halfPi` | 定理 |  |
| `Trig.cos_nonpos_of` | 定理 | `π/2 ≤ y ≤ π/2 + π` ⇒ `cos y ≤ 0`。 |
| **`Trig.three_lt_pi`** | 定理 | **`3 < π`**。 |
| **`Trig.pi_lt`** | 定理 | **`π < 3.2`**（`5π < 16`）。 |

---

## 212. Minilib.SinLimit

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.sin_div_bound` | 定理 | `x ≠ 0` ⇒ `\|sin x / x − 1\| ≤ x²`。 |
| **`Trig.tendsTo_sin_div`** | 定理 | **`lim_{x→0} sin x / x = 1`**。 |

---

## 213. Minilib.Jordan

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Trig.neg_sin_convex` | 定理 |  |
| **`Trig.jordan`** | 定理 | **Jordan 不等式** `x ≤ (π/2)·sin x`（`0 ≤ x ≤ π/2`）。 |

---

## 214. Minilib.ExpIneq

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Log.add_one_le_exp`** | 定理 | **`1 + x ≤ exp x`**（對所有實數）。 |
| **`Log.log_le_sub_one`** | 定理 | **`log y ≤ y − 1`**（`y > 0`）。 |
| **`Log.one_sub_inv_le_log`** | 定理 | **`1 − 1/y ≤ log y`**（`y > 0`）。 |

---

## 215. Minilib.AMGM

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.prodR` | 定義 | 前 `n` 項的乘積 `a₀ ⋯ aₙ₋₁`。 |
| `Log.prodR_nonneg` | 定理 |  |
| `Log.npow_pos` | 定理 |  |
| `Log.prod_le_exp` | 定理 |  |
| `Log.partialSum_affine` | 定理 |  |
| **`Log.am_gm_n`** | 定理 | **`n` 元算幾不等式** `Π aᵢ ≤ ((Σ aᵢ)/n)ⁿ`。 |

---

## 216. Minilib.WeightedAMGM

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Log.weighted_am_gm`** | 定理 | **加權算幾不等式** `exp(Σ wₖ log aₖ) ≤ Σ wₖ aₖ`。 |

---

## 217. Minilib.ExpGrowth

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.expTerm_eq` | 定理 |  |
| `Log.expTerm_one_pos` | 定理 |  |
| `Log.expTerm_le_exp` | 定理 |  |
| **`Log.npow_le_eps_exp`** | 定理 | **指數成長勝過多項式**：`x` 夠大時 `xⁿ ≤ ε·exp x`。 |

---

## 218. Minilib.ExpPowBound

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.npow_le_npow` | 定理 |  |
| `Log.npow_exp` | 定理 |  |
| `Log.one_add_npow_le_exp` | 定理 | `0 ≤ 1 + y` ⇒ `(1 + y)ⁿ ≤ exp(n·y)`。 |
| **`Log.compound_le_exp`** | 定理 | **`(1 + x/n)ⁿ ≤ exp x`**。 |

---

## 219. Minilib.ELimit

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.eSeq` | 定義 | `(1 + 1/(n + 1))ⁿ⁺¹`。 |
| `Log.eSeq_bounds` | 定理 | `e·(1 − 1/(n + 2)) ≤ uₙ ≤ e`。 |
| **`Log.tendsTo_e`** | 定理 | **`(1 + 1/n)ⁿ → e`**。 |

---

## 220. Minilib.LogGrowth

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Log.log_le_eps_mul`** | 定理 | **`x` 夠大時 `log x ≤ ε·x`**。 |

---

## 221. Minilib.EulerGamma

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.log_succ_bounds` | 定理 |  |
| `Log.harm_le_log` | 定理 | `Hₙ = Σ_{k<n} 1/(k + 1)`；`Hₙ₊₁ − 1 ≤ log(n + 1)`。 |
| `Log.log_le_harm` | 定理 | `log(n + 1) ≤ Hₙ`。 |
| `Log.gammaSeq` | 定義 | `γₙ = Hₙ − log(n + 1)`。 |
| **`Log.euler_gamma`** | 定理 | **Euler–Mascheroni 常數存在**：`γₙ → γ`，且 `0 ≤ γ ≤ 1`。 |

---

## 222. Minilib.LogBounds

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.logRatio` | 定義 | `L(t) = log(1 + t) − log(1 − t)`。 |
| `Log.deriv_logRatio` | 定理 |  |
| `Log.logRatio_zero` | 定理 |  |
| `Log.uv_facts` | 定理 | `u = 1/(1+t)`、`v = 1/(1−t)` 時 `u + v = 2uv`、`uv(1 − t²) = 1`。 |
| **`Log.logRatio_bounds`** | 定理 | **`2t ≤ L(t) ≤ 2t + t³`**（`0 ≤ t ≤ 1/2`）。 |

---

## 223. Minilib.StirlingSeq

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.stirD` | 定義 | `Dₙ = 2 log(m!) − (2m + 1) log m + 2m`（`m = n + 1`）。 |
| `Log.fact_pos_real` | 定理 |  |
| `Log.log_fact_succ` | 定理 | `log((m + 1)!) = log(m!) + log(m + 1)`。 |
| **`Log.stirD_diff`** | 定理 | **`0 ≤ Dₙ − Dₙ₊₁ ≤ 1/(n+1)²`**。 |
| **`Log.stirling_converges`** | 定理 | **Stirling 數列收斂**。 |

---

## 224. Minilib.Stirling

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.Dm` | 定義 | `Dm m = 2 log(m!) − (2m + 1) log m + 2m`。 |
| `Log.stirD_eq` | 定理 |  |
| `Log.Dm_succ` | 定理 |  |
| `Log.wallis_pos` | 定理 |  |
| `Log.log_two_mul` | 定理 |  |
| `Log.log_wallis_succ` | 定理 | `log(2W_{k+1}) = log(2Wₖ) + 2 log(2k + 2) − log(2k + 1) − log(2k + 3)`。 |
| **`Log.log_wallis`** | 定理 | **`log(2Wₖ) = 2 Dm k − Dm (2k) + log k − log(2k + 1)`**（`k ≥ 1`）。 |
| `Log.two_eq` | 定理 |  |
| **`Log.stirling`** | 定理 | **Stirling 公式**：`Dₙ → log(2π)`。 |
| **`Log.stirling_exp`** | 定理 | **Stirling 公式**（指數形式）：`(m!)² e^{2m} / m^{2m+1} = e^{Dₙ} → 2π`。 |

---

## 225. Minilib.LogTaylor

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.deriv_log_one_add` | 定理 |  |
| `Log.deriv_log_one_sub` | 定理 |  |
| `Log.log_one_add_taylor` | 定理 | `u ≥ 0`：`0 ≤ log(1+u) − u + u²/2 ≤ u³`（寫成乘 2 的形式）。 |
| `Log.log_one_sub_taylor` | 定理 | `0 ≤ s ≤ 1/2`：`−s³ ≤ log(1 − s) + s + s²/2 ≤ 0`（寫成乘 2 的形式）。 |

---

## 226. Minilib.BinomLog

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Log.choose_mul_fact`** | 定理 | **`C(n, k)·k!·(n − k)! = n!`**。 |
| `Log.log_npow` | 定理 |  |
| `Log.two_log_fact` | 定理 | `2 log m! = Dm m + (2m + 1) log m − 2m`。 |
| **`Log.two_log_binom`** | 定理 | **二項機率的對數分解**。 |

---

## 227. Minilib.LocalLimit

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.prod_bound` | 定理 | `\|a\| ≤ c`、`\|b\| ≤ w` 型的乘積估計（不用絕對值）。 |
| **`Log.llt_alg`** | 定理 | **局部極限定理的代數核心**。 |
| `Log.taylor_r` | 定理 | `r(u) = 2(log(1+u) − u) + u²` 滿足 `\|r(u)\| ≤ 2w u²`（`\|u\| ≤ w ≤ 1/2`）。 |
| `Log.natCast_sub'` | 定理 |  |
| **`Log.two_log_binom_expand`** | 定理 | **`2 log P` 的展開**：`k = np(1+u)`、`n − k = nq(1−v)` 時 `2 log P = Dₙ − D_k − D_{n−k} − log n − log p − log q − (2k+1) log(1+u) − (2(n−k)+1) log(1−v)`。 |
| `Log.binomP` | 定義 | 二項機率 `C(n,k) pᵏ (1−p)ⁿ⁻ᵏ`。 |
| **`Log.llt_pointwise`** | 定理 | **局部極限定理（逐點版）**：所有條件都明列時， `\|2 log P + log(2π) + log n + log p + log q + d(u+v)\| ≤ 3δ + (C/2)·w`（寫成乘 2 的形式）。 |
| `Log.eq_inv_of_mul` | 定理 | `x·c = 1` ⇒ `x = 1/c`。 |
| `Log.u_bounds` | 定理 | 由 `d² ≤ BN` 與 `N ≥ B/(c²w²)` 得 `\|u\| ≤ w`、`du ≤ B/c`（`u = d/(Nc)`）。 |
| `Log.nat_ge_of` | 定理 | `natCast k = Nc(1+u)`、`u ≥ −1/2`、`N ≥ 2m/c` ⇒ `k ≥ m`。 |
| **`Log.local_limit`** | 定理 | **局部極限定理**（對數形式、一致）：`(k − np)² ≤ Bn` 的範圍內，`n` 夠大時 `\|2 log P(k) + log(2π) + log n + log p + log q + d²/(npq)\| ≤ ε`（`d = k − np`，`d²/(npq)` 寫成 `d(u + v)`）。 |

---

## 228. Minilib.CLTPrep

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.phi` | 定義 | 標準常態密度 `φ(x) = e^{−x²/2}/√(2π)`。 |
| `Log.phi_pos` | 定理 |  |
| `Log.log_sqrt` | 定理 |  |
| `Log.two_inv_half` | 定理 |  |
| **`Log.binom_eq_phi`** | 定理 | **`P = h·φ(x)·e^{η/2}`**：`η = 2 log P + log(2π) + log N + log p + log q + x²` 時的恆等式。 |
| `Log.llt_xsq` | 定理 | `d(d/(Np) + d/(Nq)) = x²`（`x = d/√(Npq)`，`p + q = 1`）。 |
| `Log.lin_mono` | 定理 |  |
| **`Log.lattice_block`** | 定理 | **格點區塊**：`xₖ = c + kh` 中落在 `(a, b]` 的 `k` 恰為一段連續的 `k₀, …, k₀ + m`。 |
| `Log.zero_sum` | 定理 |  |
| `Log.indicator_sum` | 定理 | 指標和化為區塊和。 |

---

## 229. Minilib.CLT

| 名稱 | 種類 | 說明 |
|---|---|---|
| `MeasureTheory.BernoulliProc.xnk` | 定義 | 標準化 `xₙₖ = (k − np)/√(npq)`。 |
| `MeasureTheory.BernoulliProc.xnk_lin` | 定理 |  |
| **`MeasureTheory.BernoulliProc.clt_block`** | 定理 | **步驟 1**：事件機率 = 區塊和。 |
| `MeasureTheory.phi_continuous` | 定理 |  |
| `MeasureTheory.sum_mult_close` | 定理 | `tᵢ ≥ 0`、`\|eᵢ − 1\| ≤ ρ` ⇒ `\|Σ tᵢeᵢ − Σ tᵢ\| ≤ ρ Σ tᵢ`（兩側形式）。 |
| `MeasureTheory.le_of_sq_le` | 定理 | `x, y ≥ 0`、`y² ≤ x²` ⇒ `y ≤ x`。 |
| `MeasureTheory.lt_of_sq_lt` | 定理 | `x, y ≥ 0`、`y² < x²` ⇒ `y < x`。 |
| `MeasureTheory.binomP_pos` | 定理 |  |
| `MeasureTheory.final_eps` | 定理 |  |
| `MeasureTheory.clt_thresholds` | 定理 | `n` 夠大時的三個條件（`σ = √(npq)`）。 |
| **`MeasureTheory.BernoulliProc.clt_at`** | 定理 | **固定 `n` 的估計**：所有「`n` 夠大」的條件都列為假設。 |
| **`MeasureTheory.BernoulliProc.clt`** | 定理 | **中央極限定理**（de Moivre–Laplace）：`P(a < (Sₙ − np)/√(npq) ≤ b) → ∫ₐᵇ φ`。 |

---

## 230. Minilib.EBounds

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Series.e_bounds`** | 定理 | **`8/3 ≤ e ≤ 17/6`**（寫成 `8 ≤ 3e`、`6e ≤ 17`）。 |
| **`Series.npow_le_fact_mul_exp`** | 定理 | **`nⁿ ≤ n!·eⁿ`**，即 `n! ≥ (n/e)ⁿ`。 |

---

## 231. Minilib.FactUpper

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.npow_mul'` | 定理 |  |
| `Log.e_mul_npow_le` | 定理 | `m > 0` ⇒ `e ≤ ((m + 1)/m)ᵐ⁺¹`，以 `m^{k}·e ≤ (m + 1)^{k}`（`k = m + 1`）的形式。 |
| **`Log.exp_mul_fact_le`** | 定理 | **`eⁿ·n! ≤ (n + 1)ⁿ⁺¹`**。 |

---

## 232. Minilib.ExpLimit

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.compoundSeq` | 定義 | `(1 + x/(n + 1))ⁿ⁺¹`。 |
| `Log.compoundSeq_bounds` | 定理 | `\|x\| ≤ m` ⇒ `(1 − x·y)·eˣ ≤ (1 + y)ᵐ ≤ eˣ`，`y = x/m`。 |
| **`Log.tendsTo_compound`** | 定理 | **`(1 + x/n)ⁿ → eˣ`**。 |

---

## 233. Minilib.Rpow

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Log.rpow`** | 定義 | **實數次方** `xʸ = exp(y·log x)`（只在 `x > 0` 時有意義）。 |
| `Log.rpow_pos` | 定理 |  |
| `Log.log_rpow` | 定理 |  |
| `Log.rpow_zero` | 定理 |  |
| `Log.rpow_one` | 定理 |  |
| `Log.one_rpow` | 定理 |  |
| **`Log.rpow_add`** | 定理 | **`x^{y+z} = xʸ·xᶻ`**。 |
| **`Log.rpow_mul`** | 定理 | **`(xʸ)ᶻ = x^{yz}`**。 |
| **`Log.mul_rpow`** | 定理 | **`(xy)ᶻ = xᶻ·yᶻ`**。 |
| `Log.rpow_natCast` | 定理 | `x^{(n : ℝ)} = xⁿ`。 |
| `Log.rpow_le_rpow` | 定理 | `0 < x ≤ y`、`z ≥ 0` ⇒ `xᶻ ≤ yᶻ`。 |
| `Log.rpow_neg_mul` | 定理 | `xᶻ` 與 `x^{-z}` 互為倒數。 |

---

## 234. Minilib.Young

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.two_point_am_gm` | 定理 | 兩點加權算幾 `exp(s log A + t log B) ≤ sA + tB`。 |
| **`Log.young`** | 定理 | **Young 不等式** `ab ≤ aᵖ/p + b^q/q`。 |

---

## 235. Minilib.Holder

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Log.rpow_inv_pow` | 定理 |  |
| `Log.inv_rpow` | 定理 |  |
| **`Log.holder`** | 定理 | **Hölder 不等式**（有限和）。 |

---

## 236. Minilib.PolyEst

### 模長的補充

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.abs_neg'` | 定理 |  |
| `Complex.abs_sub_abs_le` | 定理 |  |
| `Complex.abs_le_re_im` | 定理 |  |
| `Complex.abs_im_le` | 定理 |  |

### 係數的界

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.bnd` | 定義 | `bnd p R = Σ \|aᵢ\| Rⁱ`（Horner 形式）。 |
| `Complex.bnd_nonneg` | 定理 |  |
| `Complex.abs_eval_le` | 定理 | `\|z\| ≤ R` ⇒ `\|p(z)\| ≤ bnd p R`。 |
| `Complex.lip` | 定義 | Lipschitz 常數。 |
| `Complex.lip_nonneg` | 定理 |  |
| **`Complex.abs_eval_sub_le`** | 定理 | **Lipschitz 估計**：`\|p(z) − p(w)\| ≤ lip p R · \|z − w\|`。 |
| **`Complex.unifOn2_abs_eval`** | 定理 | **`\|p(x + iy)\|` 在矩形上一致連續**。 |

### 趨於無窮

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.eval_append_single` | 定理 |  |
| `Complex.abs_npow` | 定理 |  |
| `Complex.one_le_npow` | 定理 |  |
| `Complex.le_npow_succ` | 定理 |  |
| `Complex.bnd_mul_le` | 定理 | `r ≥ 1` ⇒ `r · bnd q r ≤ bnd q 1 · r^{\|q\|}`。 |
| `Complex.le_of_mul_le_mul_left'` | 定理 |  |
| **`Complex.abs_eval_ge`** | 定理 | **`\|p(z)\| → ∞`**：`p = q ++ [k]`、`k ≠ 0`、`q ≠ []`（次數 `≥ 1`）⇒ `\|z\|` 夠大時 `\|p(z)\| ≥ M`。 |

---

## 237. Minilib.FTA

### 冪的補充

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.npow_add'` | 定理 |  |
| `Complex.npow_mul_distrib` | 定理 |  |
| `Complex.npow_ofReal` | 定理 |  |
| `Complex.exp_npow` | 定理 |  |
| **`Complex.exists_npow_eq`** | 定理 | **`k` 次方根**：`w ≠ 0`、`k ≥ 1` ⇒ 有 `u` 使 `uᵏ = w`。 |

### 平移與第一個非零係數

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Complex.shift` | 定義 | 平移：`eval (shift z₀ p) h = eval p (z₀ + h)`。 |
| `Complex.eval_shift` | 定理 |  |
| `Complex.zeros_or` | 定理 | 串列要嘛全是 0，要嘛是「若干個 0、一個非零的 `c`、其餘」。 |
| `Complex.eval_all_zero` | 定理 |  |
| `Complex.eval_zeros_cons` | 定理 |  |
| `Complex.npow_pos'` | 定理 |  |
| `Complex.npow_le_one'` | 定理 |  |

### d'Alembert 引理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Complex.dalembert`** | 定理 | **d'Alembert 引理**：`p(z₀) ≠ 0`、`p` 不是常數 ⇒ 有 `z` 使 `\|p(z)\| < \|p(z₀)\|`。 |

### 代數基本定理

| 名稱 | 種類 | 說明 |
|---|---|---|
| **`Complex.fta`** | 定理 | **代數基本定理**：`p = q ++ [k]`（首項係數 `k ≠ 0`、次數 `= \|q\| ≥ 1`）有複數根。 |

---

## 238. Minilib.Eigen

| 名稱 | 種類 | 說明 |
|---|---|---|
| `Matrix.coeffs` | 定義 | 前 `n` 個係數組成的多項式串列。 |
| `Matrix.length_coeffs` | 定理 |  |
| `Matrix.eval_coeffs` | 定理 | 其值就是截斷求值。 |
| **`Matrix.exists_eigenvalue`** | 定理 | **每個複方陣都有特徵值**：有 `λ` 使 `det(λI − A) = 0`。 |
| `Matrix.eigMat` | 定義 | `λI − A`。 |
| `Matrix.not_invertible_eigen` | 定理 | 推論：在特徵值 `λ` 處 `λI − A` 沒有反矩陣。 |
