import Leech24.WindowFit
import Leech24.PairLower10

/-!
# Weighted radial certificate for comparison row 11

The cuts are distances from eight. The check distinguishes both sides
at jumps. All coefficients, breakpoints and inequalities are checked
from the rational data below.
-/
namespace Leech24.Cert.Lower10
open Radial
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 32000

def plan : Plan := ⟨(11/1000), (-954949150940291/125000000000000000000000),
  [(2173331827004521/200000000000000000000000000000000000),(7393664633373837/100000000000000000000000000),(38980007176239147/1000000000000000000000000000),(13531289062084623/500000000000000000000000000),(2236599327683131/100000000000000000000000000),(2373392127698499/125000000000000000000000000),(4190906962817871/250000000000000000000000000),(550302771639837/40000000000000000000000000),(12255049698303789/1000000000000000000000000000),(532132274042417/50000000000000000000000000),(9348867396339017/1000000000000000000000000000),(7538653277861787/1000000000000000000000000000),(15347577891097/2500000000000000000000000),(4122880194506941/1000000000000000000000000000),(12529782228869513/5000000000000000000000000000),(4276704442638421/5000000000000000000000000000),(1544177654667911/10000000000000000000000000000000000000),(2958768755174923/10000000000000000000000000000000000000),(108116857480689/400000000000000000000000000000000000),(4028930588398841/200000000000000000000000000)],
  ⟨(-2354108578100823/10000000000000000000000000000),(-11772593783850329/1000000000000000000000000000),(-307520600049013/40000000000000000000000000),(1697303747580509/2500000000000000000000000),(332744595402589/12500000000000000000000000),(-32150424547369667/1000000000000000000000000000000)⟩⟩
def tones : List Tone := [
  ⟨(72/25),(26/5),(506209/125000),(393311/1000000)⟩,
  ⟨(27/10),(121/25),(5287383/1000000),(196291/500000)⟩,
  ⟨(7/4),(451/100),(202389/250000),(20387/125000)⟩,
  ⟨(11/5),(61/10),(329169/200000),(33321/1000000)⟩,
  ⟨(3/2),(123/25),(4604197/1000000),(3257/500000)⟩,
  ⟨(3/2),(107/20),(1163663/1000000),(5131/1000000)⟩,
  ⟨(3/2),(124/25),(132439/31250),(3529/1000000)⟩,
  ⟨(79/50),(567/100),(1239731/250000),(629/250000)⟩
  ]
def cost : ℚ := (1317527896583859/10000000000000000)

def test := Band.weightedTest plan data tones cost 6048 15040

theorem left0 : test ⟨true,(11/1000),(11/500)⟩ = true := by decide +kernel

theorem left1 : test ⟨true,(11/500),(11/250)⟩ = true := by decide +kernel

theorem left2 : test ⟨true,(11/250),(11/200)⟩ = true := by decide +kernel

theorem left3 : test ⟨true,(11/200),(1/10)⟩ = true := by decide +kernel

theorem left4 : test ⟨true,(1/10),(1/5)⟩ = true := by decide +kernel

theorem left5 : test ⟨true,(1/5),(3/10)⟩ = true := by decide +kernel

theorem left6 : test ⟨true,(3/10),(2/5)⟩ = true := by decide +kernel

theorem left7 : test ⟨true,(2/5),(1/2)⟩ = true := by decide +kernel

theorem left8 : test ⟨true,(1/2),(3/5)⟩ = true := by decide +kernel

theorem left9 : test ⟨true,(3/5),(7/10)⟩ = true := by decide +kernel

theorem left10 : test ⟨true,(7/10),(4/5)⟩ = true := by decide +kernel

theorem left11 : test ⟨true,(4/5),(9/10)⟩ = true := by decide +kernel

theorem left12 : test ⟨true,(9/10),1⟩ = true := by decide +kernel

theorem left13 : test ⟨true,1,(11/10)⟩ = true := by decide +kernel

theorem left14 : test ⟨true,(11/10),(6/5)⟩ = true := by decide +kernel

theorem left15 : test ⟨true,(6/5),(13/10)⟩ = true := by decide +kernel

theorem left16 : test ⟨true,(13/10),(7/5)⟩ = true := by decide +kernel

theorem left17 : test ⟨true,(7/5),(3/2)⟩ = true := by decide +kernel

theorem left18 : test ⟨true,(3/2),(8/5)⟩ = true := by decide +kernel

theorem left19 : test ⟨true,(8/5),(17/10)⟩ = true := by decide +kernel

theorem left20 : test ⟨true,(17/10),(9/5)⟩ = true := by decide +kernel

theorem left21 : test ⟨true,(9/5),(19/10)⟩ = true := by decide +kernel

theorem left22 : test ⟨true,(19/10),2⟩ = true := by decide +kernel

theorem left23 : test ⟨true,2,(5/2)⟩ = true := by decide +kernel

theorem left24 : test ⟨true,(5/2),3⟩ = true := by decide +kernel

theorem left25 : test ⟨true,3,(7/2)⟩ = true := by decide +kernel

theorem left26 : test ⟨true,(7/2),(11/3)⟩ = true := by decide +kernel

theorem left27 : test ⟨true,(11/3),4⟩ = true := by decide +kernel

def leftCuts : List ℚ := [(11/500),(11/250),(11/200),(1/10),(1/5),(3/10),(2/5),(1/2),(3/5),(7/10),(4/5),(9/10),1,(11/10),(6/5),(13/10),(7/5),(3/2),(8/5),(17/10),(9/5),(19/10),2,(5/2),3,(7/2),(11/3),4]

theorem leftChecked : fullChain test true 4 plan.gap leftCuts = true :=
  full_intro (by decide +kernel) (
    cons_chain left0 (
    cons_chain left1 (
    cons_chain left2 (
    cons_chain left3 (
    cons_chain left4 (
    cons_chain left5 (
    cons_chain left6 (
    cons_chain left7 (
    cons_chain left8 (
    cons_chain left9 (
    cons_chain left10 (
    cons_chain left11 (
    cons_chain left12 (
    cons_chain left13 (
    cons_chain left14 (
    cons_chain left15 (
    cons_chain left16 (
    cons_chain left17 (
    cons_chain left18 (
    cons_chain left19 (
    cons_chain left20 (
    cons_chain left21 (
    cons_chain left22 (
    cons_chain left23 (
    cons_chain left24 (
    cons_chain left25 (
    cons_chain left26 (
    cons_chain left27 (
    chain_nil (v := 4) (by decide +kernel))))))))))))))))))))))))))))))

theorem right0 : test ⟨false,(11/1000),(11/500)⟩ = true := by decide +kernel

theorem right1 : test ⟨false,(11/500),(11/250)⟩ = true := by decide +kernel

theorem right2 : test ⟨false,(11/250),(11/200)⟩ = true := by decide +kernel

theorem right3 : test ⟨false,(11/200),(1/10)⟩ = true := by decide +kernel

theorem right4 : test ⟨false,(1/10),(1/5)⟩ = true := by decide +kernel

theorem right5 : test ⟨false,(1/5),(3/10)⟩ = true := by decide +kernel

theorem right6 : test ⟨false,(3/10),(2/5)⟩ = true := by decide +kernel

theorem right7 : test ⟨false,(2/5),(1/2)⟩ = true := by decide +kernel

theorem right8 : test ⟨false,(1/2),(3/5)⟩ = true := by decide +kernel

theorem right9 : test ⟨false,(3/5),(7/10)⟩ = true := by decide +kernel

theorem right10 : test ⟨false,(7/10),(4/5)⟩ = true := by decide +kernel

theorem right11 : test ⟨false,(4/5),(9/10)⟩ = true := by decide +kernel

theorem right12 : test ⟨false,(9/10),1⟩ = true := by decide +kernel

theorem right13 : test ⟨false,1,(11/10)⟩ = true := by decide +kernel

theorem right14 : test ⟨false,(11/10),(6/5)⟩ = true := by decide +kernel

theorem right15 : test ⟨false,(6/5),(13/10)⟩ = true := by decide +kernel

theorem right16 : test ⟨false,(13/10),(7/5)⟩ = true := by decide +kernel

theorem right17 : test ⟨false,(7/5),(3/2)⟩ = true := by decide +kernel

theorem right18 : test ⟨false,(3/2),(8/5)⟩ = true := by decide +kernel

theorem right19 : test ⟨false,(8/5),(17/10)⟩ = true := by decide +kernel

theorem right20 : test ⟨false,(17/10),(9/5)⟩ = true := by decide +kernel

theorem right21 : test ⟨false,(9/5),(19/10)⟩ = true := by decide +kernel

theorem right22 : test ⟨false,(19/10),2⟩ = true := by decide +kernel

theorem right23 : test ⟨false,2,(5/2)⟩ = true := by decide +kernel

theorem right24 : test ⟨false,(5/2),3⟩ = true := by decide +kernel

theorem right25 : test ⟨false,3,(7/2)⟩ = true := by decide +kernel

theorem right26 : test ⟨false,(7/2),(15/4)⟩ = true := by decide +kernel

theorem right27 : test ⟨false,(15/4),4⟩ = true := by decide +kernel

theorem right28 : test ⟨false,4,(9/2)⟩ = true := by decide +kernel

theorem right29 : test ⟨false,(9/2),5⟩ = true := by decide +kernel

theorem right30 : test ⟨false,5,(11/2)⟩ = true := by decide +kernel

theorem right31 : test ⟨false,(11/2),6⟩ = true := by decide +kernel

theorem right32 : test ⟨false,6,(13/2)⟩ = true := by decide +kernel

theorem right33 : test ⟨false,(13/2),7⟩ = true := by decide +kernel

theorem right34 : test ⟨false,7,(15/2)⟩ = true := by decide +kernel

theorem right35 : test ⟨false,(15/2),8⟩ = true := by decide +kernel

theorem right36 : test ⟨false,8,(17/2)⟩ = true := by decide +kernel

theorem right37 : test ⟨false,(17/2),9⟩ = true := by decide +kernel

theorem right38 : test ⟨false,9,(19/2)⟩ = true := by decide +kernel

theorem right39 : test ⟨false,(19/2),10⟩ = true := by decide +kernel

theorem right40 : test ⟨false,10,(21/2)⟩ = true := by decide +kernel

theorem right41 : test ⟨false,(21/2),11⟩ = true := by decide +kernel

theorem right42 : test ⟨false,11,(23/2)⟩ = true := by decide +kernel

theorem right43 : test ⟨false,(23/2),12⟩ = true := by decide +kernel

theorem right44 : test ⟨false,12,(25/2)⟩ = true := by decide +kernel

theorem right45 : test ⟨false,(25/2),13⟩ = true := by decide +kernel

theorem right46 : test ⟨false,13,(27/2)⟩ = true := by decide +kernel

theorem right47 : test ⟨false,(27/2),14⟩ = true := by decide +kernel

theorem right48 : test ⟨false,14,(29/2)⟩ = true := by decide +kernel

theorem right49 : test ⟨false,(29/2),15⟩ = true := by decide +kernel

theorem right50 : test ⟨false,15,(31/2)⟩ = true := by decide +kernel

theorem right51 : test ⟨false,(31/2),16⟩ = true := by decide +kernel

theorem right52 : test ⟨false,16,(33/2)⟩ = true := by decide +kernel

theorem right53 : test ⟨false,(33/2),17⟩ = true := by decide +kernel

theorem right54 : test ⟨false,17,(35/2)⟩ = true := by decide +kernel

theorem right55 : test ⟨false,(35/2),18⟩ = true := by decide +kernel

theorem right56 : test ⟨false,18,(37/2)⟩ = true := by decide +kernel

theorem right57 : test ⟨false,(37/2),19⟩ = true := by decide +kernel

theorem right58 : test ⟨false,19,(39/2)⟩ = true := by decide +kernel

theorem right59 : test ⟨false,(39/2),20⟩ = true := by decide +kernel

theorem right60 : test ⟨false,20,(41/2)⟩ = true := by decide +kernel

theorem right61 : test ⟨false,(41/2),21⟩ = true := by decide +kernel

theorem right62 : test ⟨false,21,(43/2)⟩ = true := by decide +kernel

theorem right63 : test ⟨false,(43/2),22⟩ = true := by decide +kernel

theorem right64 : test ⟨false,22,(45/2)⟩ = true := by decide +kernel

theorem right65 : test ⟨false,(45/2),23⟩ = true := by decide +kernel

theorem right66 : test ⟨false,23,(47/2)⟩ = true := by decide +kernel

theorem right67 : test ⟨false,(47/2),24⟩ = true := by decide +kernel

theorem right68 : test ⟨false,24,(49/2)⟩ = true := by decide +kernel

theorem right69 : test ⟨false,(49/2),25⟩ = true := by decide +kernel

theorem right70 : test ⟨false,25,(51/2)⟩ = true := by decide +kernel

theorem right71 : test ⟨false,(51/2),26⟩ = true := by decide +kernel

theorem right72 : test ⟨false,26,(53/2)⟩ = true := by decide +kernel

theorem right73 : test ⟨false,(53/2),27⟩ = true := by decide +kernel

theorem right74 : test ⟨false,27,(55/2)⟩ = true := by decide +kernel

theorem right75 : test ⟨false,(55/2),28⟩ = true := by decide +kernel

theorem right76 : test ⟨false,28,(57/2)⟩ = true := by decide +kernel

theorem right77 : test ⟨false,(57/2),29⟩ = true := by decide +kernel

theorem right78 : test ⟨false,29,(59/2)⟩ = true := by decide +kernel

theorem right79 : test ⟨false,(59/2),30⟩ = true := by decide +kernel

theorem right80 : test ⟨false,30,(61/2)⟩ = true := by decide +kernel

theorem right81 : test ⟨false,(61/2),31⟩ = true := by decide +kernel

theorem right82 : test ⟨false,31,(63/2)⟩ = true := by decide +kernel

theorem right83 : test ⟨false,(63/2),32⟩ = true := by decide +kernel

theorem right84 : test ⟨false,32,(65/2)⟩ = true := by decide +kernel

theorem right85 : test ⟨false,(65/2),33⟩ = true := by decide +kernel

theorem right86 : test ⟨false,33,(67/2)⟩ = true := by decide +kernel

theorem right87 : test ⟨false,(67/2),34⟩ = true := by decide +kernel

theorem right88 : test ⟨false,34,(69/2)⟩ = true := by decide +kernel

theorem right89 : test ⟨false,(69/2),35⟩ = true := by decide +kernel

theorem right90 : test ⟨false,35,(71/2)⟩ = true := by decide +kernel

theorem right91 : test ⟨false,(71/2),36⟩ = true := by decide +kernel

theorem right92 : test ⟨false,36,(73/2)⟩ = true := by decide +kernel

theorem right93 : test ⟨false,(73/2),37⟩ = true := by decide +kernel

theorem right94 : test ⟨false,37,(75/2)⟩ = true := by decide +kernel

theorem right95 : test ⟨false,(75/2),38⟩ = true := by decide +kernel

theorem right96 : test ⟨false,38,(77/2)⟩ = true := by decide +kernel

theorem right97 : test ⟨false,(77/2),39⟩ = true := by decide +kernel

theorem right98 : test ⟨false,39,(79/2)⟩ = true := by decide +kernel

theorem right99 : test ⟨false,(79/2),40⟩ = true := by decide +kernel

def rightCuts : List ℚ := [(11/500),(11/250),(11/200),(1/10),(1/5),(3/10),(2/5),(1/2),(3/5),(7/10),(4/5),(9/10),1,(11/10),(6/5),(13/10),(7/5),(3/2),(8/5),(17/10),(9/5),(19/10),2,(5/2),3,(7/2),(15/4),4,(9/2),5,(11/2),6,(13/2),7,(15/2),8,(17/2),9,(19/2),10,(21/2),11,(23/2),12,(25/2),13,(27/2),14,(29/2),15,(31/2),16,(33/2),17,(35/2),18,(37/2),19,(39/2),20,(41/2),21,(43/2),22,(45/2),23,(47/2),24,(49/2),25,(51/2),26,(53/2),27,(55/2),28,(57/2),29,(59/2),30,(61/2),31,(63/2),32,(65/2),33,(67/2),34,(69/2),35,(71/2),36,(73/2),37,(75/2),38,(77/2),39,(79/2),40]

theorem rightChecked : fullChain test false 40 plan.gap rightCuts = true :=
  full_intro (by decide +kernel) (
    cons_chain right0 (
    cons_chain right1 (
    cons_chain right2 (
    cons_chain right3 (
    cons_chain right4 (
    cons_chain right5 (
    cons_chain right6 (
    cons_chain right7 (
    cons_chain right8 (
    cons_chain right9 (
    cons_chain right10 (
    cons_chain right11 (
    cons_chain right12 (
    cons_chain right13 (
    cons_chain right14 (
    cons_chain right15 (
    cons_chain right16 (
    cons_chain right17 (
    cons_chain right18 (
    cons_chain right19 (
    cons_chain right20 (
    cons_chain right21 (
    cons_chain right22 (
    cons_chain right23 (
    cons_chain right24 (
    cons_chain right25 (
    cons_chain right26 (
    cons_chain right27 (
    cons_chain right28 (
    cons_chain right29 (
    cons_chain right30 (
    cons_chain right31 (
    cons_chain right32 (
    cons_chain right33 (
    cons_chain right34 (
    cons_chain right35 (
    cons_chain right36 (
    cons_chain right37 (
    cons_chain right38 (
    cons_chain right39 (
    cons_chain right40 (
    cons_chain right41 (
    cons_chain right42 (
    cons_chain right43 (
    cons_chain right44 (
    cons_chain right45 (
    cons_chain right46 (
    cons_chain right47 (
    cons_chain right48 (
    cons_chain right49 (
    cons_chain right50 (
    cons_chain right51 (
    cons_chain right52 (
    cons_chain right53 (
    cons_chain right54 (
    cons_chain right55 (
    cons_chain right56 (
    cons_chain right57 (
    cons_chain right58 (
    cons_chain right59 (
    cons_chain right60 (
    cons_chain right61 (
    cons_chain right62 (
    cons_chain right63 (
    cons_chain right64 (
    cons_chain right65 (
    cons_chain right66 (
    cons_chain right67 (
    cons_chain right68 (
    cons_chain right69 (
    cons_chain right70 (
    cons_chain right71 (
    cons_chain right72 (
    cons_chain right73 (
    cons_chain right74 (
    cons_chain right75 (
    cons_chain right76 (
    cons_chain right77 (
    cons_chain right78 (
    cons_chain right79 (
    cons_chain right80 (
    cons_chain right81 (
    cons_chain right82 (
    cons_chain right83 (
    cons_chain right84 (
    cons_chain right85 (
    cons_chain right86 (
    cons_chain right87 (
    cons_chain right88 (
    cons_chain right89 (
    cons_chain right90 (
    cons_chain right91 (
    cons_chain right92 (
    cons_chain right93 (
    cons_chain right94 (
    cons_chain right95 (
    cons_chain right96 (
    cons_chain right97 (
    cons_chain right98 (
    cons_chain right99 (
    chain_nil (v := 40) (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem fit : WindowFit plan data tones cost :=
  fit_of_tests (w := 6048) (W := 15040) valid (by decide +kernel)
    (by decide +kernel) leftChecked rightChecked

theorem gap_value : plan.gap = (11/1000) := rfl

end
end Leech24.Cert.Lower10
