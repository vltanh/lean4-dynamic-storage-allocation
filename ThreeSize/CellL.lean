module

public import ThreeSize.CellTrie

/-!
# Region L

A branch lists its children in the order hole, unit, pair, triple.
The suffix languages are computed from the start mask in `scripts/cell_tries.py`.
-/

@[expose] public section

namespace ThreeSize
namespace Cell

open Trie

def l2 := br final dead dead dead
def l3 := br l2 dead final dead
def l4 := br l3 dead dead final
def l5 := br l4 dead dead dead
def l6 := br l5 dead l4 l3
def l7 := br l6 dead dead l4
def l8 := br l5 dead l4 dead
def l9 := br l8 dead dead l4
def l10 := br l7 l9 l6 dead
def l11 := br l9 l9 l8 dead
def l12 := br l10 l11 l7 l6
def l13 := br l12 l12 l10 dead
def l14 := br l13 l13 l12 dead
def l15 := br l14 dead l13 l12
def l16 := br l15 dead dead dead
def l17 := br l12 l12 l11 dead
def l18 := br l17 l17 l12 dead
def l19 := br l18 dead l17 l12
def l20 := br l16 dead l19 l14
def l21 := br l2 dead dead dead
def l22 := br l21 dead dead final
def l23 := br l22 dead dead dead
def l24 := br l23 dead l22 dead
def l25 := br l24 dead dead l22
def l26 := br l7 l25 l6 dead
def l27 := br l9 l25 l8 dead
def l28 := br l26 l27 l7 l6
def l29 := br l12 l28 l10 dead
def l30 := br l29 l29 l12 dead
def l31 := br l10 dead l25 l6
def l32 := br l6 dead dead l22
def l33 := br l32 l25 l6 dead
def l34 := br l33 dead l25 l6
def l35 := br l31 l34 l10 dead
def l36 := br l30 dead l35 l12
def l37 := br l36 dead dead dead
def l38 := br l12 l28 l11 dead
def l39 := br l38 l38 l12 dead
def l40 := br l31 l34 l11 dead
def l41 := br l39 dead l40 l12
def l42 := br l37 dead l41 l30
def l43 := br l20 l42 dead l15
def l44 := br l43 l43 l20 dead
def l45 := br l25 l25 dead dead
def l46 := br l10 l45 l25 l6
def l47 := br l33 l45 l25 l6
def l48 := br l46 l47 l11 dead
def l49 := br l17 l48 l12 dead
def l50 := br l49 dead l17 l12
def l51 := br l50 dead dead dead
def l52 := br l32 l25 dead dead
def l53 := br l52 l45 l25 l6
def l54 := br l5 dead l22 dead
def l55 := br l54 dead dead l4
def l56 := br l55 l55 l24 dead
def l57 := br l12 l53 l56 dead
def l58 := br l53 l53 l45 dead
def l59 := br l57 l58 l12 dead
def l60 := br l59 dead l57 l12
def l61 := br l58 l58 l53 dead
def l62 := br l51 dead l60 l61
def l63 := br l12 l53 l45 dead
def l64 := br l63 l58 l53 dead
def l65 := br l52 dead l25 l6
def l66 := br l65 l65 l45 dead
def l67 := br l64 dead l66 l12
def l68 := br l67 dead dead dead
def l69 := br l68 dead l67 l61
def l70 := br l62 l69 dead l50
def l71 := br l14 dead l58 l12
def l72 := br l71 dead dead dead
def l73 := br l18 dead l58 l12
def l74 := br l72 dead l73 l14
def l75 := br l44 dead l70 l74
def l76 := br l75 dead dead dead
def l77 := br l14 dead l17 l12
def l78 := br l77 dead dead dead
def l79 := br l78 dead l19 l14
def l80 := br l30 dead l66 l12
def l81 := br l80 dead dead dead
def l82 := br l39 dead l66 l12
def l83 := br l81 dead l82 l30
def l84 := br l79 l83 dead l19
def l85 := br l84 l84 l79 dead
def l86 := br l85 dead l70 l74
def l87 := br l76 dead l86 l44
def l88 := br l23 dead dead dead
def l89 := br l88 dead dead l22
def l90 := br l89 l89 dead dead
def l91 := br l12 dead l90 dead
def l92 := br l91 dead l53 dead
def l93 := br l53 dead l90 dead
def l94 := br l92 dead l93 l12
def l95 := br l74 dead dead l94
def l96 := br l94 dead dead dead
def l97 := br l96 dead l94 dead
def l98 := br l97 dead dead l94
def l99 := br l61 dead dead l53
def l100 := br l99 dead dead dead
def l101 := br l100 dead l99 l61
def l102 := br l95 l98 l101 dead
def l103 := br l64 dead l58 l12
def l104 := br l103 dead dead dead
def l105 := br l104 dead l103 l61
def l106 := br l105 dead dead l94
def l107 := br l102 dead l106 l74
def l108 := br l87 dead dead l107
def l109 := br l108 dead dead dead
def l110 := br l9 l55 l8 dead
def l111 := br l12 l53 l110 dead
def l112 := br l14 dead l111 l12
def l113 := br l112 dead dead dead
def l114 := br l18 dead l57 l12
def l115 := br l113 dead l114 l14
def l116 := br l39 dead l111 l12
def l117 := br l115 l101 dead l116
def l118 := br l12 l53 l27 dead
def l119 := br l32 l25 l8 dead
def l120 := br l119 dead l25 l6
def l121 := br l8 dead dead l22
def l122 := br l121 l25 l8 dead
def l123 := br l120 l65 l122 dead
def l124 := br l118 l123 l12 dead
def l125 := br l124 dead l118 l12
def l126 := br l125 dead dead dead
def l127 := br l25 l25 l24 dead
def l128 := br l12 l53 l127 dead
def l129 := br l128 l66 l12 dead
def l130 := br l129 dead l128 l12
def l131 := br l58 l66 l53 dead
def l132 := br l126 dead l130 l131
def l133 := br l131 dead dead l53
def l134 := br l133 dead dead dead
def l135 := br l134 dead l133 l131
def l136 := br l132 l135 dead l125
def l137 := br l60 dead dead dead
def l138 := br l137 dead l60 l61
def l139 := br l117 l136 l138 dead
def l140 := br l137 dead l103 l61
def l141 := br l140 l101 dead l60
def l142 := br l139 dead l141 l74
def l143 := br l142 dead dead dead
def l144 := br l14 dead l57 l12
def l145 := br l144 dead dead dead
def l146 := br l145 dead l73 l14
def l147 := br l146 l101 dead l60
def l148 := br l130 dead dead dead
def l149 := br l129 dead l58 l12
def l150 := br l148 dead l149 l131
def l151 := br l150 l135 dead l130
def l152 := br l147 l151 l105 dead
def l153 := br l152 dead l141 l74
def l154 := br l116 dead dead dead
def l155 := br l154 dead l60 l61
def l156 := br l155 l101 dead l116
def l157 := br l156 l136 l138 dead
def l158 := br l143 dead l153 l157
def l159 := br l158 dead dead l107
def l160 := br l109 dead l159 l87

end Cell

set_option maxHeartbeats 3000000 in
/-- Region L in the repeating policy of width 295. -/
theorem cellL : Feasible 21 6 12 14 :=
  ⟨_, Cell.safe Cell.l160 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end ThreeSize
