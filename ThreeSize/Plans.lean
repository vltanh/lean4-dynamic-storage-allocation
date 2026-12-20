module

public import ThreeSize.Regional
public import ThreeSize.CellK

/-! Region multiplicities from scripts/plans.py. -/

@[expose] public section

namespace ThreeSize.Plan

def p1 := mask [1] 1 0 0 (by decide +kernel) (by decide)

def p31 := mask [3, 1] 2 1 0 (by decide +kernel) (by decide)

def p400 := mask [4, 0, 0] 0 0 3 (by decide +kernel) (by decide)

def p420 := mask [4, 2, 0] 0 2 2 (by decide +kernel) (by decide)

def p5601 := mask [5, 6, 0, 1] 2 2 2 (by decide +kernel) (by decide)

def p60431 := mask [6, 0, 4, 3, 1] 2 3 3 (by decide +kernel) (by decide)

def p711 := mask [7, 1, 1] 3 1 1 (by decide +kernel) (by decide)

def p7131 := mask [7, 1, 3, 1] 4 2 1 (by decide +kernel) (by decide)

def p713531 := mask [7, 1, 3, 5, 3, 1] 6 3 2 (by decide +kernel) (by decide)

def p71353431 := mask [7, 1, 3, 5, 3, 4, 3, 1] 7 4 3 (by decide +kernel) (by decide)

def p71353633531 := mask [7, 1, 3, 5, 3, 6, 3, 3, 5, 3, 1] 10 6 4 (by decide +kernel) (by decide)

def p7135601 := mask [7, 1, 3, 5, 6, 0, 1] 5 4 3 (by decide +kernel) (by decide)

def p7135603531 := mask [7, 1, 3, 5, 6, 0, 3, 5, 3, 1] 8 6 4 (by decide +kernel) (by decide)

def p7135603536335603531 := mask [7, 1, 3, 5, 6, 0, 3, 5, 3, 6, 3, 3, 5, 6, 0, 3, 5, 3, 1] 14 12 8 (by decide +kernel) (by decide)

def pA := unitPack cellA (by decide)

def pB := unitPack cellB (by decide)

def pC := unitPack cellC (by decide)

def pD := unitPack cell (by decide)

def pE := unitPack cellE (by decide)

def pF := unitPack cellF (by decide)

def pG := unitPack cellG (by decide)

def pJ := unitPack cellJ (by decide)

def pK := unitPack cellK (by decide)

def pL := unitPack cellL (by decide)

def pT := unitPack cellT (by decide)

def tails : List Pack := [
  zero,
  p1,
  p31,
  p7131,
  p713531,
  p7135601,
  p420 |>.add p713531,
  p60431 |>.add p713531,
  p420 |>.add p5601 |>.add p713531,
  pA,
  (p60431.copies 2) |>.add p713531,
  (p60431.copies 2) |>.add p71353431,
  p713531 |>.add pG,
  p420 |>.add (p60431.copies 2) |>.add p711 |>.add p713531,
  pB,
  p60431 |>.add p711 |>.add pD,
  p400 |>.add p60431 |>.add p7135603536335603531,
  (p60431.copies 4) |>.add p711 |>.add p713531,
  p420 |>.add p60431 |>.add p713531 |>.add pD,
  p400 |>.add p713531 |>.add p7135603531 |>.add pG,
  p60431 |>.add p713531 |>.add pK,
  p400 |>.add p60431 |>.add p7135603531 |>.add pE,
  p713531 |>.add p71353633531 |>.add pL,
  (p713531.copies 2) |>.add p7135601 |>.add pL,
  p400 |>.add pD |>.add pT,
  p713531 |>.add pG |>.add pJ,
  p400 |>.add p60431 |>.add p713531 |>.add pC |>.add pG,
  (p713531.copies 2) |>.add pA |>.add pL,
  (p60431.copies 2) |>.add (p713531.copies 3) |>.add pL,
  (p60431.copies 2) |>.add pC |>.add pJ,
  p713531 |>.add (pK.copies 2),
  p400 |>.add (p60431.copies 2) |>.add p713531 |>.add pD |>.add pE,
  p400 |>.add (p60431.copies 2) |>.add (p713531.copies 2) |>.add pD |>.add pG,
  (pD.copies 2) |>.add pJ,
  p400 |>.add p60431 |>.add pC |>.add (pD.copies 2),
  (p60431.copies 3) |>.add p713531 |>.add pD |>.add pJ,
  p400 |>.add (p60431.copies 4) |>.add p713531 |>.add pC |>.add pD,
  (p60431.copies 6) |>.add (p713531.copies 2) |>.add pJ,
  p60431 |>.add (p713531.copies 3) |>.add pK |>.add pL,
  p60431 |>.add pC |>.add pJ |>.add pK,
  p400 |>.add (p60431.copies 2) |>.add p713531 |>.add (pD.copies 3),
  p400 |>.add p60431 |>.add p713531 |>.add pG |>.add pJ |>.add pT,
  p400 |>.add (p713531.copies 2) |>.add pD |>.add pL |>.add pT,
  (p713531.copies 3) |>.add pG |>.add pJ |>.add pL,
  p400 |>.add pC |>.add (pD.copies 2) |>.add pK,
  (p60431.copies 2) |>.add p713531 |>.add pD |>.add pJ |>.add pK,
  p400 |>.add p713531 |>.add (pC.copies 2) |>.add pD |>.add pL,
  (p60431.copies 2) |>.add (p713531.copies 2) |>.add pC |>.add pJ |>.add pL,
  (p713531.copies 3) |>.add (pK.copies 2) |>.add pL,
  pC |>.add pJ |>.add (pK.copies 2),
  p400 |>.add p60431 |>.add p713531 |>.add (pD.copies 3) |>.add pK,
  (p713531.copies 2) |>.add (pD.copies 2) |>.add pJ |>.add pL,
  p400 |>.add p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 2) |>.add pL,
  (p60431.copies 3) |>.add (p713531.copies 3) |>.add pD |>.add pJ |>.add pL,
  (p60431.copies 3) |>.add pC |>.add pD |>.add (pJ.copies 2),
  p400 |>.add p713531 |>.add (pD.copies 3) |>.add pG |>.add pJ,
  (p400.copies 2) |>.add p60431 |>.add p713531 |>.add pC |>.add (pD.copies 3) |>.add pG,
  p60431 |>.add (p713531.copies 2) |>.add pC |>.add pJ |>.add pK |>.add pL,
  p60431 |>.add (pD.copies 3) |>.add (pJ.copies 2),
  p400 |>.add (p60431.copies 2) |>.add pC |>.add (pD.copies 3) |>.add pJ,
  p400 |>.add p713531 |>.add (pD.copies 3) |>.add (pK.copies 2),
  p713531 |>.add pD |>.add pF |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 2) |>.add pK |>.add pL,
  p400 |>.add (pD.copies 5) |>.add pJ,
  (p400.copies 2) |>.add p60431 |>.add pC |>.add (pD.copies 5),
  p400 |>.add (p60431.copies 3) |>.add p713531 |>.add (pD.copies 4) |>.add pJ,
  p713531 |>.add p7135603531 |>.add (pD.copies 2) |>.add (pJ.copies 2) |>.add pL,
  (p713531.copies 2) |>.add pC |>.add pJ |>.add (pK.copies 2) |>.add pL,
  (pD.copies 3) |>.add (pJ.copies 2) |>.add pK,
  p400 |>.add p60431 |>.add pC |>.add (pD.copies 3) |>.add pJ |>.add pK,
  p713531 |>.add pC |>.add (pD.copies 2) |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add p60431 |>.add p713531 |>.add (pC.copies 2) |>.add (pD.copies 2) |>.add pJ |>.add pL,
  (p60431.copies 3) |>.add (p713531.copies 2) |>.add pC |>.add pD |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p713531.copies 3) |>.add (pD.copies 3) |>.add pG |>.add pJ |>.add pL,
  (p400.copies 2) |>.add pC |>.add (pD.copies 5) |>.add pK,
  p400 |>.add (p60431.copies 2) |>.add p713531 |>.add (pD.copies 4) |>.add pJ |>.add pK,
  p60431 |>.add (p713531.copies 2) |>.add (pD.copies 3) |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p60431.copies 2) |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 3) |>.add pJ |>.add pL,
  p400 |>.add (p713531.copies 3) |>.add (pD.copies 3) |>.add (pK.copies 2) |>.add pL,
  p400 |>.add pC |>.add (pD.copies 3) |>.add pJ |>.add (pK.copies 2),
  (p400.copies 2) |>.add p60431 |>.add p713531 |>.add (pD.copies 6) |>.add pK,
  p400 |>.add (p713531.copies 2) |>.add (pD.copies 5) |>.add pJ |>.add pL,
  (p400.copies 2) |>.add p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 5) |>.add pL,
  (p60431.copies 2) |>.add (pD.copies 4) |>.add (pJ.copies 3),
  p400 |>.add (p60431.copies 3) |>.add pC |>.add (pD.copies 4) |>.add (pJ.copies 2),
  p713531 |>.add (pD.copies 2) |>.add (pJ.copies 3) |>.add pL |>.add pT,
  (p713531.copies 2) |>.add (pD.copies 3) |>.add (pJ.copies 2) |>.add pK |>.add pL,
  p400 |>.add p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 3) |>.add pJ |>.add pK |>.add pL,
  p400 |>.add p60431 |>.add (pD.copies 6) |>.add (pJ.copies 2),
  (pC.copies 2) |>.add (pD.copies 2) |>.add (pJ.copies 3) |>.add pL,
  (p400.copies 2) |>.add p713531 |>.add (pD.copies 6) |>.add (pK.copies 2),
  p60431 |>.add p713531 |>.add p7135603531 |>.add (pD.copies 3) |>.add (pJ.copies 3) |>.add pL,
  (p400.copies 2) |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 5) |>.add pK |>.add pL,
  (p400.copies 2) |>.add (pD.copies 8) |>.add pJ,
  (p400.copies 3) |>.add p60431 |>.add pC |>.add (pD.copies 8),
  p60431 |>.add p713531 |>.add pC |>.add (pD.copies 3) |>.add (pJ.copies 3) |>.add pL,
  p400 |>.add p713531 |>.add p7135603531 |>.add (pD.copies 5) |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 3) |>.add pJ |>.add (pK.copies 2) |>.add pL,
  p400 |>.add (pD.copies 6) |>.add (pJ.copies 2) |>.add pK,
  (p400.copies 2) |>.add p60431 |>.add pC |>.add (pD.copies 6) |>.add pJ |>.add pK,
  p400 |>.add p713531 |>.add pC |>.add (pD.copies 5) |>.add (pJ.copies 2) |>.add pL,
  (p60431.copies 2) |>.add (p713531.copies 2) |>.add (pD.copies 4) |>.add (pJ.copies 3) |>.add pL,
  p400 |>.add (p60431.copies 3) |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 4) |>.add (pJ.copies 2) |>.add pL,
  (pD.copies 4) |>.add (pJ.copies 3) |>.add (pK.copies 2),
  pC |>.add (pD.copies 2) |>.add (pJ.copies 4) |>.add pL |>.add pT,
  p713531 |>.add pC |>.add (pD.copies 3) |>.add (pJ.copies 3) |>.add pK |>.add pL,
  p400 |>.add p60431 |>.add (p713531.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 2) |>.add pL,
  (p713531.copies 2) |>.add (pC.copies 2) |>.add (pD.copies 2) |>.add (pJ.copies 3) |>.add (pL.copies 2),
  (p60431.copies 3) |>.add (pD.copies 5) |>.add (pJ.copies 4),
  (p400.copies 2) |>.add pC |>.add (pD.copies 6) |>.add pJ |>.add (pK.copies 2),
  p60431 |>.add p713531 |>.add (pD.copies 3) |>.add (pJ.copies 4) |>.add pL |>.add pT,
  (p400.copies 2) |>.add (p713531.copies 2) |>.add (pD.copies 8) |>.add pJ |>.add pL,
  (p400.copies 3) |>.add p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 8) |>.add pL,
  p400 |>.add (p60431.copies 2) |>.add (pD.copies 7) |>.add (pJ.copies 3),
  p60431 |>.add (pC.copies 2) |>.add (pD.copies 3) |>.add (pJ.copies 4) |>.add pL,
  p400 |>.add p713531 |>.add (pD.copies 5) |>.add (pJ.copies 3) |>.add pL |>.add pT,
  p400 |>.add (p713531.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 2) |>.add pK |>.add pL,
  (p400.copies 2) |>.add p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 6) |>.add pJ |>.add pK |>.add pL,
  (p400.copies 2) |>.add p60431 |>.add (pD.copies 9) |>.add (pJ.copies 2),
  p400 |>.add (pC.copies 2) |>.add (pD.copies 5) |>.add (pJ.copies 3) |>.add pL,
  (p60431.copies 2) |>.add p713531 |>.add pC |>.add (pD.copies 4) |>.add (pJ.copies 4) |>.add pL,
  (p713531.copies 2) |>.add (pD.copies 4) |>.add (pJ.copies 3) |>.add (pK.copies 2) |>.add pL,
  (p713531.copies 2) |>.add pC |>.add (pD.copies 2) |>.add (pJ.copies 4) |>.add (pL.copies 2) |>.add pT,
  (p400.copies 3) |>.add (pD.copies 11) |>.add pJ,
  p713531 |>.add (pD.copies 6) |>.add (pJ.copies 4) |>.add pL,
  p400 |>.add p60431 |>.add p713531 |>.add pC |>.add (pD.copies 6) |>.add (pJ.copies 3) |>.add pL,
  (p60431.copies 3) |>.add (p713531.copies 2) |>.add (pD.copies 5) |>.add (pJ.copies 4) |>.add pL,
  (p400.copies 2) |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 6) |>.add pJ |>.add (pK.copies 2) |>.add pL,
  (p400.copies 2) |>.add (pD.copies 9) |>.add (pJ.copies 2) |>.add pK,
  p60431 |>.add pC |>.add (pD.copies 3) |>.add (pJ.copies 5) |>.add pL |>.add pT,
  (p400.copies 2) |>.add p713531 |>.add pC |>.add (pD.copies 8) |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p60431.copies 2) |>.add (p713531.copies 2) |>.add (pD.copies 7) |>.add (pJ.copies 3) |>.add pL,
  p60431 |>.add (p713531.copies 2) |>.add (pC.copies 2) |>.add (pD.copies 3) |>.add (pJ.copies 4) |>.add (pL.copies 2),
  p400 |>.add (pD.copies 7) |>.add (pJ.copies 3) |>.add (pK.copies 2),
  (pD.copies 5) |>.add pF |>.add (pJ.copies 5) |>.add pL,
  p400 |>.add p713531 |>.add pC |>.add (pD.copies 6) |>.add (pJ.copies 3) |>.add pK |>.add pL,
  (p400.copies 2) |>.add p60431 |>.add (p713531.copies 2) |>.add (pD.copies 9) |>.add (pJ.copies 2) |>.add pL,
  p400 |>.add (p713531.copies 2) |>.add (pC.copies 2) |>.add (pD.copies 5) |>.add (pJ.copies 3) |>.add (pL.copies 2),
  p400 |>.add (p60431.copies 3) |>.add (pD.copies 8) |>.add (pJ.copies 4),
  p7135603531 |>.add (pD.copies 6) |>.add (pJ.copies 5) |>.add pL,
  p713531 |>.add pC |>.add (pD.copies 4) |>.add (pJ.copies 4) |>.add (pK.copies 2) |>.add pL,
  (p400.copies 3) |>.add (p713531.copies 2) |>.add (pD.copies 11) |>.add pJ |>.add pL,
  (p713531.copies 3) |>.add (pD.copies 6) |>.add (pJ.copies 4) |>.add (pL.copies 2),
  pC |>.add (pD.copies 6) |>.add (pJ.copies 5) |>.add pL,
  p400 |>.add p60431 |>.add (pC.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 4) |>.add pL,
  (p60431.copies 3) |>.add p713531 |>.add pC |>.add (pD.copies 5) |>.add (pJ.copies 5) |>.add pL,
  (p400.copies 2) |>.add (p713531.copies 2) |>.add (pD.copies 9) |>.add (pJ.copies 2) |>.add pK |>.add pL,
  p60431 |>.add (p713531.copies 2) |>.add pC |>.add (pD.copies 3) |>.add (pJ.copies 5) |>.add (pL.copies 2) |>.add pT,
  (p400.copies 3) |>.add p60431 |>.add (pD.copies 12) |>.add (pJ.copies 2),
  p60431 |>.add p713531 |>.add (pD.copies 7) |>.add (pJ.copies 5) |>.add pL,
  p400 |>.add (p60431.copies 2) |>.add p713531 |>.add pC |>.add (pD.copies 7) |>.add (pJ.copies 4) |>.add pL,
  p400 |>.add (p713531.copies 2) |>.add (pD.copies 7) |>.add (pJ.copies 3) |>.add (pK.copies 2) |>.add pL,
  (p713531.copies 2) |>.add (pD.copies 5) |>.add pF |>.add (pJ.copies 5) |>.add (pL.copies 2),
  (p400.copies 4) |>.add (pD.copies 14) |>.add pJ,
  p400 |>.add p713531 |>.add (pD.copies 9) |>.add (pJ.copies 4) |>.add pL,
  (p400.copies 2) |>.add p60431 |>.add p713531 |>.add pC |>.add (pD.copies 9) |>.add (pJ.copies 3) |>.add pL,
  p400 |>.add (p60431.copies 3) |>.add (p713531.copies 2) |>.add (pD.copies 8) |>.add (pJ.copies 4) |>.add pL,
  (p713531.copies 2) |>.add p7135603531 |>.add (pD.copies 6) |>.add (pJ.copies 5) |>.add (pL.copies 2),
  (pD.copies 6) |>.add (pJ.copies 6) |>.add pL |>.add pT,
  p713531 |>.add (pD.copies 7) |>.add (pJ.copies 5) |>.add pK |>.add pL,
  (p400.copies 3) |>.add p713531 |>.add pC |>.add (pD.copies 11) |>.add (pJ.copies 2) |>.add pL,
  (p713531.copies 2) |>.add pC |>.add (pD.copies 6) |>.add (pJ.copies 5) |>.add (pL.copies 2),
  p400 |>.add p60431 |>.add (p713531.copies 2) |>.add (pC.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 4) |>.add (pL.copies 2),
  (p400.copies 2) |>.add (pD.copies 10) |>.add (pJ.copies 3) |>.add (pK.copies 2),
  p60431 |>.add p7135603531 |>.add (pD.copies 7) |>.add (pJ.copies 6) |>.add pL,
  (p400.copies 2) |>.add p713531 |>.add pC |>.add (pD.copies 9) |>.add (pJ.copies 3) |>.add pK |>.add pL,
  (p400.copies 3) |>.add p60431 |>.add (p713531.copies 2) |>.add (pD.copies 12) |>.add (pJ.copies 2) |>.add pL,
  p60431 |>.add (p713531.copies 3) |>.add (pD.copies 7) |>.add (pJ.copies 5) |>.add (pL.copies 2),
  p60431 |>.add pC |>.add (pD.copies 7) |>.add (pJ.copies 6) |>.add pL,
  p400 |>.add p7135603531 |>.add (pD.copies 9) |>.add (pJ.copies 5) |>.add pL,
  p400 |>.add p713531 |>.add pC |>.add (pD.copies 7) |>.add (pJ.copies 4) |>.add (pK.copies 2) |>.add pL,
  (p400.copies 4) |>.add (p713531.copies 2) |>.add (pD.copies 14) |>.add pJ |>.add pL,
  p400 |>.add (p713531.copies 3) |>.add (pD.copies 9) |>.add (pJ.copies 4) |>.add (pL.copies 2),
  p400 |>.add pC |>.add (pD.copies 9) |>.add (pJ.copies 5) |>.add pL,
  (p60431.copies 2) |>.add p713531 |>.add (pD.copies 8) |>.add (pJ.copies 6) |>.add pL,
  p400 |>.add (p60431.copies 3) |>.add p713531 |>.add pC |>.add (pD.copies 8) |>.add (pJ.copies 5) |>.add pL,
  (p713531.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 6) |>.add (pL.copies 2) |>.add pT,
  (p713531.copies 3) |>.add (pD.copies 7) |>.add (pJ.copies 5) |>.add pK |>.add (pL.copies 2),
  pC |>.add (pD.copies 7) |>.add (pJ.copies 6) |>.add pK |>.add pL,
  p400 |>.add p60431 |>.add p713531 |>.add (pD.copies 10) |>.add (pJ.copies 5) |>.add pL,
  p713531 |>.add (pC.copies 2) |>.add (pD.copies 6) |>.add (pJ.copies 6) |>.add (pL.copies 2),
  (p400.copies 2) |>.add (p713531.copies 2) |>.add (pD.copies 10) |>.add (pJ.copies 3) |>.add (pK.copies 2) |>.add pL,
  p60431 |>.add (p713531.copies 2) |>.add p7135603531 |>.add (pD.copies 7) |>.add (pJ.copies 6) |>.add (pL.copies 2),
  p60431 |>.add (pD.copies 7) |>.add (pJ.copies 7) |>.add pL |>.add pT]

end ThreeSize.Plan
