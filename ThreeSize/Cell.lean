module

public import ThreeSize.CellTrie

/-!
# The seventeen-position cell

These suffix languages encode the permitted starts and forbidden
combinations of Section 5. A branch lists its children in the order
hole, unit, pair, triple. Identical suffix languages share a node.
-/

@[expose] public section

namespace ThreeSize
namespace Cell

open Trie

def z2 := br final final dead dead
def z3 := br z2 dead dead dead
def z4 := br z3 dead z2 final
def z5 := br z4 z4 dead z2
def z6 := br z5 z5 z4 dead
def z7 := br z6 z6 z5 z4
def z8 := br z7 z7 z6 z5
def z9 := br z8 z8 z7 z6
def z10 := br z9 z9 z8 z7
def z11 := br z10 z10 z9 z8
def z12 := br z11 dead z10 z9
def z13 := br z12 dead dead z10
def z14 := br z4 dead dead z2
def z15 := br z14 dead z4 dead
def z16 := br z6 z15 z5 z4
def z17 := br z16 z16 z6 z5
def z18 := br z17 z17 z16 z6
def z19 := br z9 z18 z8 z7
def z20 := br z10 z19 z9 z8
def z21 := br z20 dead z10 z9
def z22 := br z13 dead z21 z11
def z23 := br z22 z22 z13 z12
def z24 := br z23 dead dead dead
def z25 := br final dead dead dead
def z26 := br z25 dead dead dead
def z27 := br z26 dead z25 final
def z28 := br z4 z27 dead z2
def z29 := br z28 z28 z4 dead
def z30 := br z29 z29 z28 z4
def z31 := br z7 z30 z6 z5
def z32 := br z31 z31 z7 z6
def z33 := br z32 z32 z31 z7
def z34 := br z12 dead dead z33
def z35 := br z3 dead dead final
def z36 := br z26 dead dead final
def z37 := br z35 z36 dead z2
def z38 := br z37 z37 z35 dead
def z39 := br z6 z38 z5 z4
def z40 := br z29 z38 z28 z4
def z41 := br z39 z40 z6 z5
def z42 := br z41 z41 z39 z6
def z43 := br z9 z42 z8 z7
def z44 := br z35 dead dead z2
def z45 := br z44 dead z35 dead
def z46 := br z6 z45 z5 z4
def z47 := br z29 z45 z28 z4
def z48 := br z46 z47 z6 z5
def z49 := br z48 z48 z46 z6
def z50 := br z32 z49 z31 z7
def z51 := br z43 z50 z9 z8
def z52 := br z51 dead z43 z9
def z53 := br z34 dead z52 z11
def z54 := br z11 dead z33 z9
def z55 := br z54 dead dead z33
def z56 := br z32 z42 z31 z7
def z57 := br z51 dead z56 z9
def z58 := br z55 dead z57 z11
def z59 := br z9 z32 z8 z7
def z60 := br z59 z33 z9 z8
def z61 := br z60 dead z59 z9
def z62 := br z61 dead dead z33
def z63 := br z53 z58 z62 z12
def z64 := br z54 dead dead z10
def z65 := br z20 dead z33 z9
def z66 := br z64 dead z65 z11
def z67 := br z24 dead z63 z66
def z68 := br z27 z27 dead z25
def z69 := br z68 z68 z27 dead
def z70 := br z69 z69 z68 z27
def z71 := br z70 z70 z69 z68
def z72 := br z71 z71 z70 z69
def z73 := br z72 z72 z71 z70
def z74 := br z11 dead z73 z9
def z75 := br z74 dead dead z10
def z76 := br z20 dead z73 z9
def z77 := br z75 dead z76 z11
def z78 := br z36 z36 dead z25
def z79 := br z78 z78 z36 dead
def z80 := br z79 z79 z78 z36
def z81 := br z36 z36 dead dead
def z82 := br z81 z81 z36 dead
def z83 := br z82 z82 z81 z36
def z84 := br z80 z83 z79 z78
def z85 := br z84 z84 z80 z79
def z86 := br z85 z85 z84 z80
def z87 := br z40 z40 z29 z28
def z88 := br z87 z87 z40 z29
def z89 := br z11 dead z86 z88
def z90 := br z89 dead dead z33
def z91 := br z30 z30 z29 z28
def z92 := br z91 z87 z30 z29
def z93 := br z92 z88 z91 z30
def z94 := br z47 z47 z29 z28
def z95 := br z94 z94 z47 z29
def z96 := br z92 z95 z91 z30
def z97 := br z93 z96 z92 z91
def z98 := br z97 dead z86 z88
def z99 := br z90 dead z98 z11
def z100 := br z10 dead z88 z8
def z101 := br z100 dead z73 z9
def z102 := br z101 dead dead z10
def z103 := br z43 z56 z9 z8
def z104 := br z69 z79 z68 z27
def z105 := br z104 z104 z69 z68
def z106 := br z105 z105 z104 z69
def z107 := br z72 z106 z71 z70
def z108 := br z103 dead z107 z9
def z109 := br z77 z99 z102 z108
def z110 := br z109 dead dead dead
def z111 := br z74 dead dead z33
def z112 := br z51 dead z107 z9
def z113 := br z111 dead z112 z11
def z114 := br z59 dead z88 z8
def z115 := br z114 dead z73 z9
def z116 := br z115 dead dead z33
def z117 := br z113 z99 z116 z108
def z118 := br z110 dead z117 z77
def z119 := br z67 z118 dead z23

/-- Legal boards of the cell. -/
def boards := {x | width x = 17 ∧ Accepts z119 x}

theorem guarantees : Safe 17 10 10 9 boards :=
  safe z119 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Cell

/-- **Lemma 5.1** (`lem:cell`). The compact insertion policy. -/
theorem cell : Feasible 17 10 10 9 := ⟨_, Cell.guarantees⟩

end ThreeSize
