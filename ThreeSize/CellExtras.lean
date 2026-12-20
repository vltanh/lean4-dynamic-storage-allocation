module

public import ThreeSize.CellTrie

/-!
# Finite remainder regions

The branch labels read hole, unit, pair and triple in order.
The masks in `scripts/cell_tries.py` determine the suffix languages.
-/

@[expose] public section

namespace ThreeSize
namespace Cell

open Trie

def a2 := br final final dead dead
def a3 := br a2 dead dead dead
def a4 := br a3 dead a2 final
def a5 := br a4 a4 dead a2
def a6 := br a5 a5 a4 dead
def a7 := br a6 a6 a5 a4
def a8 := br a7 a7 a6 a5
def a9 := br a8 a8 dead dead
def a10 := br a9 a9 a8 a7
def a11 := br a10 a10 dead a8
def a12 := br a11 a11 a10 dead
def a13 := br final dead dead dead
def a14 := br a13 dead dead dead
def a15 := br a14 dead a13 final
def a16 := br a4 a15 dead a2
def a17 := br a16 a16 a4 dead
def a18 := br a17 a17 a16 a4
def a19 := br a7 a18 a6 a5
def a20 := br a19 a19 dead dead
def a21 := br a20 a20 a19 a7
def a22 := br a12 dead dead a21
def a23 := br a22 dead dead dead
def a24 := br a21 a21 dead a19
def a25 := br a24 a24 a21 dead
def a26 := br a25 dead dead a21
def a27 := br a23 dead a26 a12

def c2 := br final final dead dead
def c3 := br c2 dead dead dead
def c4 := br c3 dead c2 final
def c5 := br c4 c4 dead c2
def c6 := br c5 c5 c4 dead
def c7 := br c6 c6 c5 c4
def c8 := br c7 c7 c6 c5
def c9 := br c8 c8 c7 dead
def c10 := br c9 dead c8 c7
def c11 := br c10 dead dead c8
def c12 := br final dead dead dead
def c13 := br c12 dead dead dead
def c14 := br c13 dead c12 final
def c15 := br c4 c14 dead c2
def c16 := br c15 c15 c4 dead
def c17 := br c16 c16 c15 c4
def c18 := br c7 c17 c6 c5
def c19 := br c18 c18 c7 dead
def c20 := br c19 dead c18 c7
def c21 := br c11 dead c20 c9
def c22 := br c8 dead dead dead
def c23 := br c22 dead c8 c7
def c24 := br c23 dead dead c8
def c25 := br c21 c21 c24 c10
def c26 := br c25 c25 c21 dead
def c27 := br c26 c26 c25 c21
def c28 := br c17 c17 c16 c15
def c29 := br c9 dead c28 c7
def c30 := br c29 dead dead c8
def c31 := br c19 dead c28 c7
def c32 := br c30 dead c31 c9
def c33 := br c3 dead dead final
def c34 := br c13 dead dead final
def c35 := br c33 c34 dead c2
def c36 := br c15 c35 c14 dead
def c37 := br c35 c35 c34 dead
def c38 := br c36 c37 c15 c4
def c39 := br c38 c38 c36 c15
def c40 := br c9 dead c39 c17
def c41 := br c40 dead dead c8
def c42 := br c28 c28 c17 dead
def c43 := br c42 dead c39 c17
def c44 := br c41 dead c43 c9
def c45 := br c22 dead c28 c7
def c46 := br c45 dead dead c8
def c47 := br c32 c44 c46 c31
def c48 := br c47 c47 c32 dead
def c49 := br c48 c48 c47 c32
def c50 := br c27 c49 c26 c25
def c51 := br c50 c50 dead dead
def c52 := br c51 c51 c50 c27

def e2 := br final final dead dead
def e3 := br e2 dead dead dead
def e4 := br e3 dead e2 final
def e5 := br e4 e4 dead e2
def e6 := br e5 e5 e4 dead
def e7 := br e6 e6 e5 e4
def e8 := br e7 e7 e6 e5
def e9 := br e8 e8 e7 dead
def e10 := br e9 dead e8 e7
def e11 := br e10 dead dead dead
def e12 := br e11 dead e10 e9
def e13 := br e12 e12 dead e10
def e14 := br e13 dead dead dead
def e15 := br e14 dead e13 e12
def e16 := br final dead dead dead
def e17 := br e16 dead dead dead
def e18 := br e17 dead e16 final
def e19 := br e4 e18 dead e2
def e20 := br e3 dead dead final
def e21 := br e17 dead dead final
def e22 := br e20 e21 dead e2
def e23 := br e19 e22 e18 dead
def e24 := br e22 e22 e21 dead
def e25 := br e23 e24 e19 e4
def e26 := br e25 e25 e23 e19
def e27 := br e19 e19 e4 dead
def e28 := br e27 e27 e19 e4
def e29 := br e9 dead e26 e28
def e30 := br e29 dead dead dead
def e31 := br e28 e28 e27 e19
def e32 := br e31 e31 e28 dead
def e33 := br e32 dead e26 e28
def e34 := br e30 dead e33 e9
def e35 := br e7 e28 e6 e5
def e36 := br e35 e35 e7 dead
def e37 := br e36 dead e35 e7
def e38 := br e12 e34 dead e37
def e39 := br e38 dead dead dead
def e40 := br e39 dead e38 e12
def e41 := br e15 e40 dead e13
def e42 := br e11 dead e37 e9
def e43 := br e42 e42 dead e10
def e44 := br e14 dead e43 e12
def e45 := br e42 e34 dead e37
def e46 := br e39 dead e45 e12
def e47 := br e44 e46 dead e13
def e48 := br e41 e47 e40 dead
def e49 := br e47 e47 e46 dead
def e50 := br e48 e49 dead dead
def e51 := br e49 e49 dead dead
def e52 := br e50 e51 e48 e41

def f2 := br final final dead dead
def f3 := br f2 f2 final dead
def f4 := br f3 f3 dead final
def f5 := br f4 f4 f3 dead
def f6 := br f5 f5 dead dead
def f7 := br f6 dead f5 f4
def f8 := br f7 dead dead dead
def f9 := br f8 dead f7 f6
def f10 := br f9 f9 dead f7
def f11 := br f10 f10 f9 dead
def f12 := br f11 f11 f10 f9
def f13 := br f12 f12 f11 f10
def f14 := br f13 dead dead dead
def f15 := br f14 dead f13 f12
def f16 := br f6 dead dead f4
def f17 := br f16 dead dead dead
def f18 := br f17 dead f16 f6
def f19 := br f9 f18 dead f7
def f20 := br f19 f19 f9 dead
def f21 := br f20 f20 f19 f9
def f22 := br f12 f21 f11 f10
def f23 := br f22 dead dead dead
def f24 := br f23 dead f22 f12
def f25 := br f15 f24 dead f13
def f26 := br f25 f25 f24 dead
def f27 := br f26 f26 dead dead
def f28 := br f27 f27 f26 f25

def g2 := br final dead dead dead
def g3 := br g2 dead final dead
def g4 := br g3 dead dead final
def g5 := br g4 g4 dead dead
def g6 := br g5 dead g4 g3
def g7 := br g6 dead dead dead
def g8 := br g7 dead g6 g5
def g9 := br g8 g8 dead g6
def g10 := br g9 g9 g8 dead
def g11 := br g10 g10 g9 g8
def g12 := br g11 g11 g10 g9
def g13 := br g12 dead dead dead
def g14 := br g5 dead g4 dead
def g15 := br g14 dead dead dead
def g16 := br g15 dead g14 g5
def g17 := br g8 g16 dead g6
def g18 := br g9 g17 g16 dead
def g19 := br g17 g17 g16 dead
def g20 := br g18 g19 g9 g8
def g21 := br g19 g19 g17 g8
def g22 := br g20 g21 g18 g9
def g23 := br g17 g17 g8 dead
def g24 := br g23 g23 g17 g8
def g25 := br g13 dead g22 g24
def g26 := br g2 dead dead dead
def g27 := br g26 dead dead final
def g28 := br g5 dead g27 dead
def g29 := br g28 dead dead dead
def g30 := br g27 g27 dead dead
def g31 := br g30 dead g27 dead
def g32 := br g29 dead g31 g5
def g33 := br g8 g32 dead g6
def g34 := br g31 dead dead dead
def g35 := br g34 dead g31 g30
def g36 := br g8 g35 dead g6
def g37 := br g33 g36 g16 dead
def g38 := br g36 g36 g16 dead
def g39 := br g37 g38 g33 g8
def g40 := br g24 g39 g23 g17
def g41 := br g40 dead dead dead
def g42 := br g21 g39 g19 g17
def g43 := br g41 dead g42 g24
def g44 := br g25 g43 dead g12

def t2 := br final final dead dead
def t3 := br t2 t2 final dead
def t4 := br t3 t3 dead final
def t5 := br t4 t4 t3 dead
def t6 := br t5 dead dead dead
def t7 := br t6 dead t5 t4
def t8 := br t7 t7 dead t5
def t9 := br t8 t8 t7 dead
def t10 := br t9 t9 t8 t7
def t11 := br t10 t10 t9 t8
def t12 := br t11 dead t10 dead
def t13 := br t12 dead t11 t10
def t14 := br t13 dead dead t11
def t15 := br t11 dead dead dead
def t16 := br t15 dead t11 t10
def t17 := br t16 dead dead t11
def t18 := br t14 t17 t13 t12
def t19 := br t18 t18 t17 t13
def t20 := br t19 t19 t18 dead
def t21 := br t20 t20 t19 t18
def t22 := br t21 t21 t20 t19
def t23 := br t22 dead dead dead
def t24 := br t4 dead dead dead
def t25 := br t24 dead dead dead
def t26 := br t25 dead t24 t4
def t27 := br t7 t26 dead t5
def t28 := br t27 t27 t7 dead
def t29 := br t28 t28 t27 t7
def t30 := br t10 t29 t9 t8
def t31 := br t30 dead t10 dead
def t32 := br t31 dead t30 t10
def t33 := br t14 t17 t32 t12
def t34 := br t33 t33 t17 t13
def t35 := br t19 t34 t18 dead
def t36 := br t34 t34 t33 dead
def t37 := br t35 t36 t19 t18
def t38 := br t37 t37 t35 t19
def t39 := br t23 dead t38 t21
def t40 := br t12 dead t30 t10
def t41 := br t40 dead dead t11
def t42 := br t15 dead t30 t10
def t43 := br t42 dead dead t11
def t44 := br t29 t29 t28 t27
def t45 := br t44 dead t29 dead
def t46 := br t45 dead t44 t29
def t47 := br t41 t43 t46 t12
def t48 := br t6 dead dead t4
def t49 := br t25 dead dead t4
def t50 := br t48 t49 dead t5
def t51 := br t27 t50 t26 dead
def t52 := br t50 t50 t49 dead
def t53 := br t51 t52 t27 t7
def t54 := br t53 t53 t51 t27
def t55 := br t12 dead t54 t29
def t56 := br t55 dead dead t11
def t57 := br t4 dead t3 dead
def t58 := br t57 dead dead dead
def t59 := br t58 dead dead t4
def t60 := br t59 dead dead t57
def t61 := br t60 t60 t49 dead
def t62 := br t51 t61 t27 t7
def t63 := br t62 t62 t51 t27
def t64 := br t15 dead t63 t29
def t65 := br t64 dead dead t11
def t66 := br t45 dead t54 t29
def t67 := br t56 t65 t66 t12
def t68 := br t47 t67 t43 t32
def t69 := br t68 t68 t47 dead
def t70 := br t69 t69 t68 t47
def t71 := br t21 t70 t36 t19
def t72 := br t71 dead dead dead
def t73 := br t37 t70 t36 t19
def t74 := br t72 dead t73 t21
def t75 := br t39 t74 dead t22

end Cell

/-- Region A for the finite remainder construction. -/
theorem cellA : Feasible 14 9 8 7 :=
  ⟨_, Cell.safe Cell.a27 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-- Region C for the finite remainder construction. -/
theorem cellC : Feasible 17 12 10 8 :=
  ⟨_, Cell.safe Cell.c52 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-- Region E for the finite remainder construction. -/
theorem cellE : Feasible 18 11 11 9 :=
  ⟨_, Cell.safe Cell.e52 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-- Region F for the finite remainder construction. -/
theorem cellF : Feasible 18 13 11 8 :=
  ⟨_, Cell.safe Cell.f28 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-- Region G for the finite remainder construction. -/
theorem cellG : Feasible 14 6 9 8 :=
  ⟨_, Cell.safe Cell.g44 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-- Region T for the finite remainder construction. -/
theorem cellT : Feasible 21 14 13 10 :=
  ⟨_, Cell.safe Cell.t75 (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end ThreeSize
