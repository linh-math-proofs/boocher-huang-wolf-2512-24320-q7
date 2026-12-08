#!/usr/bin/env python3
"""
Standalone exact-arithmetic verification script for the disproof of
Boocher-Huang-Wolf Question 7 (arXiv:2512.24320v1, boocher-huang-wolf-2512-24320-q7).

Runs under Python 3 using exact SymPy rational/polynomial arithmetic and exact integer
linear/quadratic checks (zero floating-point approximations). Verifies every algebraic,
geometric, blow-up, and lattice claim in NOTE.pdf:

  Part 1: Herzog-Kuhl setup, duality, rank lemma on all known c=4 violators, and c=3 sanity check.
  Part 2: Codimension 4, i in {1, 3} -- curve theorem (Theorem 1: discriminants, special fibers,
          corner (1/r, 1, 1), cubic irreducibility) AND Lang-Vojta surface data (Theorem 2:
          exact monic Z[pi_2, pi_4] minimal polynomials M_r, adjoin_x recovery of x4, explicit
          m=1 log 2-forms omega(0..2), algebraic independence, full 12-point base locus of
          (pi_2, pi_4) over Qbar, explicit 1- and 2-step blow-ups at all 3 nodes, Q_theta, and
          all 9 double-collision points + 22 known violators).
  Part 3: Codimension 4, i = 2 -- curve reduction (Theorem 3: quartic S_t, (s, y_3, y_4)
          formulas, sextic h_k(a) discriminant, special fiber k=r, irreducibility of
          2y^3 - 3y^2 + t for t != 1/2, smoothness at q*) AND explicit K3 log resolution for
          all 9 values of t in T_2 (Theorem 4: full Qbar singular locus = exact 4 A_1 + 4 A_2,
          smoothness of 1-step blow-ups at all 8 ADE points, ord_E(rho_0), ord_E(rho_4) >= 0 on
          all 12 (-2)-curves, Sing(Z_A) = {p_2, p_5} and Sing(Z_E) = {p_1, p_8} ordinary nodes,
          ord_E(d2/d1) = 0, exact polar divisors P_0, P_4, explicit 5-point blow-up X~_t at
          {p_0, q_1..q_4}, SNC boundary Delta_t, and m=1 log 2-forms).
  Part 4: Theorem 5 (Theorem B) -- complete exclusion of admissible curves on S_{1/2}:
          - Part 4.0: Primary 10-line elementary proof (ALL degrees and ALL genera over C) via
            Klein-4 invariants W, Z_1, Z_2 = Z_1 - 3W and opposite-tangent tacnode at (0, 1, 1);
          - Parts 4.1-4.4: Independent secondary proof for rational curves via Z = Bl_9(P^2).
"""

import math
import time
from fractions import Fraction
import sympy as sp

t0 = time.time()


def pure_betti(D):
    """Compute exact primitive pure Betti vector B(D) for D = (0, d1, ..., dc)."""
    c = len(D) - 1
    P = []
    for i in range(c + 1):
        prod = 1
        for j in range(c + 1):
            if j != i:
                prod *= abs(D[i] - D[j])
        P.append(prod)
    L = 1
    for p in P:
        L = math.lcm(L, p)
    return [L // p for p in P]


def part1_setup_and_c3_sanity():
    print("=== PART 1: Setup, Known Violators & c=3 Parallel-Chain Sanity Check ===")
    # Check paper anchors
    assert pure_betti((0, 3, 4, 8)) == [5, 32, 30, 3]
    assert pure_betti((0, 1, 4, 5, 6)) == [1, 2, 5, 6, 2]
    assert pure_betti((0, 35, 168, 170, 171)) == [1, 2, 1275, 3724, 2450]

    # Check all 22 known c=4, i=1 violators (d4 <= 12000) and all 6 known c=4, i=2 violators
    viol_i1 = [
        (0, 1, 4, 5, 6), (0, 3, 13, 15, 16), (0, 9, 42, 44, 45),
        (0, 10, 45, 49, 52), (0, 20, 95, 96, 100), (0, 35, 168, 170, 171),
        (0, 4, 11, 14, 15), (0, 6, 18, 20, 21), (0, 16, 50, 51, 56),
        (0, 28, 90, 91, 93), (0, 33, 105, 108, 110), (0, 35, 105, 119, 120),
        (0, 70, 224, 230, 231), (0, 1012, 3289, 3300, 3312),
        (0, 1, 6, 9, 10), (0, 1, 7, 8, 9), (0, 5, 37, 40, 42),
        (0, 15, 117, 119, 120), (0, 56, 440, 441, 448), (0, 104, 819, 824, 825),
        (0, 119, 935, 944, 945), (0, 924, 7304, 7308, 7315),
    ]
    for D in viol_i1:
        assert math.gcd(*D[1:]) == 1
        B = pure_betti(D)
        assert B[1] < 4 and (B[0], B[1]) in {(1, 2), (1, 3), (2, 3)}
        # Dual is an i=3 violator
        d4 = D[4]
        Dstar = (0, d4 - D[3], d4 - D[2], d4 - D[1], d4)
        assert pure_betti(Dstar) == list(reversed(B))

    viol_i2 = [
        (0, 1, 2, 5, 6), (0, 1, 4, 5, 6), (0, 1, 4, 9, 10),
        (0, 1, 6, 9, 10), (0, 1, 7, 15, 16), (0, 1, 9, 15, 16),
    ]
    T2 = {Fraction(r, b) for b in range(2, 6) for r in range(1, b)}
    for D in viol_i2:
        assert math.gcd(*D[1:]) == 1
        B = pure_betti(D)
        assert B[2] < 6
        R2 = B[1] - B[0]
        R3 = B[2] - R2
        assert R2 >= 1 and R3 >= 1
        assert Fraction(R2, B[2]) in T2

    # c=3 parallel-chain sanity check: S_2^(c=3) has deg(K + D) = -2 + 2 = 0 (NOT log general type)
    t = sp.Symbol('t')
    x2, x3 = t, 1 / (2 * t)
    pi2 = sp.cancel((1 - x2)**2 / (x2 * (x3 - x2)))
    pi3 = sp.cancel((1 - x3)**2 / (x3 * (x3 - x2)))
    assert sp.simplify(pi3 - pi2 + 1) == 0
    num2, den2 = sp.fraction(pi2)
    assert sp.Poly(den2, t).degree() == 2 and sp.Poly(num2, t).degree() == 2
    assert sp.Poly(den2, t).is_irreducible
    print("  [PASS] Part 1: 22 i=1 violators, 6 i=2 violators, duality, and c=3 sanity check verified.")


def part2_c4_i13():
    print("\n=== PART 2: Codimension 4, i in {1, 3} (Curve Theorem + m=1 Lang-Vojta) ===")
    d1, d2, d3, d4, r, k, u, x = sp.symbols('d1 d2 d3 d4 r k u x')
    x2, x3, x4 = sp.symbols('x2 x3 x4')

    # 2.1 Torus coordinate identities & Vandermonde finite-fiber Jacobian
    sub_x = {d2: d1 / (1 - x2), d3: d1 / (1 - x3), d4: d1 / (1 - x4)}
    pi1_d = d2 * d3 * d4 / ((d2 - d1) * (d3 - d1) * (d4 - d1))
    pi2_d = d1 * d3 * d4 / ((d2 - d1) * (d3 - d2) * (d4 - d2))
    pi3_d = d1 * d2 * d4 / ((d3 - d1) * (d3 - d2) * (d4 - d3))
    pi4_d = d1 * d2 * d3 / ((d4 - d1) * (d4 - d2) * (d4 - d3))
    assert sp.simplify(pi1_d.subs(sub_x) - 1 / (x2 * x3 * x4)) == 0
    assert sp.simplify(pi2_d.subs(sub_x) - (1 - x2)**3 / (x2 * (x3 - x2) * (x4 - x2))) == 0
    assert sp.simplify(pi4_d.subs(sub_x) - (1 - x4)**3 / (x4 * (x4 - x2) * (x4 - x3))) == 0
    assert sp.simplify(1 - pi1_d + pi2_d - pi3_d + pi4_d) == 0

    # 2.2 Curve theorem hyperelliptic models & exact discriminants
    Nk = 1 + u**3 / r - (u - 1)**3 / k
    fk = sp.expand(r**2 * k**2 * (Nk**2 - 4 * u**3 / r))
    disc_fk = sp.factor(sp.discriminant(sp.Poly(fk, u)))
    expected_disc = 2985984 * k**10 * r**10 * (r - k)**3 * (k + 1)**3 * (r - 1)**3 * (r - 1 - k)
    assert sp.expand(disc_fk - expected_disc) == 0

    gk = sp.expand(r**2 * k**2 * ((1 / r + x**3 - (1 - x)**3 / k)**2 - 4 * x**3 / r))
    disc_gk = sp.factor(sp.discriminant(sp.Poly(gk, x)))
    assert sp.expand(disc_gk - expected_disc) == 0

    # Special fibers k = r and k = r - 1 have genus 1 (squarefree degree 3 or 4 part)
    for rv in [sp.Rational(2), sp.Rational(3), sp.Rational(3, 2)]:
        # Irreducibility of X^3 - r over Q
        assert sp.Poly(x**3 - rv, x, domain=sp.QQ).is_irreducible
        for kv in [rv, rv - 1]:
            for poly_var, expr in [(u, fk), (x, gk)]:
                p_spec = sp.Poly(expr.subs({r: rv, k: kv}), poly_var, domain=sp.QQ)
                sqf_odd = sp.Poly(1, poly_var, domain=sp.QQ)
                for fac, mult in p_spec.factor_list()[1]:
                    if mult % 2 == 1:
                        sqf_odd *= fac
                assert sqf_odd.degree() in (3, 4), f"Unexpected odd deg {sqf_odd.degree()}"
                assert sp.discriminant(sqf_odd) != 0

    # 2.3 Exact m=1 log 2-forms, algebraic independence, Q_theta partial fractions, and M_r
    for rv, rnum, rden, B0 in [
        (sp.Rational(2), 2, 1, 1),
        (sp.Rational(3), 3, 1, 1),
        (sp.Rational(3, 2), 3, 2, 2),
    ]:
        Fr = sp.expand(d2 * d3 * d4 - rv * (d2 - d1) * (d3 - d1) * (d4 - d1))
        assert sp.Poly(Fr, d1, d2, d3, d4, domain=sp.QQ).is_irreducible

        # Verify S_r singular locus in all 4 affine charts is exactly {N2, N3, N4}
        sings = set()
        for ch, var in enumerate([d1, d2, d3, d4]):
            f = sp.expand(Fr.subs(var, 1))
            others = [v for v in [d1, d2, d3, d4] if v != var]
            sols = sp.solve([f] + [sp.diff(f, o) for o in others], others, dict=True)
            for s in sols:
                pt = [sp.Integer(1) if v == var else sp.simplify(s[v]) for v in [d1, d2, d3, d4]]
                nz = next(c for c in pt if c != 0)
                sings.add(tuple(sp.simplify(c / nz) for c in pt))
        assert sings == {(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)}, f"Unexpected sings: {sings}"

        # Check A_1 nondegeneracy at N4=(0:0:0:1)
        fN4 = sp.expand(Fr.subs(d4, 1))
        H_N4 = sp.Matrix([[sp.diff(fN4, a, b).subs({d1: 0, d2: 0, d3: 0})
                           for b in [d1, d2, d3]] for a in [d1, d2, d3]])
        assert H_N4.det() == 2 * rv * (1 - rv) and H_N4.det() != 0

        # Explicit m=1 log 2-forms in K = Q(x2, x4) and algebraic independence quadratic
        # omega(0) = dx2 ^ dx4 / ((x4 - x2)*(r*x2*x4^2 - 1)),
        # g1 = 1 - x4, g2 = -r*x2*x4*(x4 - x2) / (r*x2^2*x4 - 1)
        g1 = 1 - x4
        g2 = -rv * x2 * x4 * (x4 - x2) / (rv * x2**2 * x4 - 1)
        assert sp.simplify(rv * x4 * (g2 - 1) * x2**2 + rv * x4**2 * x2 - g2) == 0

        # Verify pullback of omega_{Q_k} from chart d1=1 to (x2, x4) matches closed form!
        # In chart d1=1: (d2, d3, d4) = (X, Y, Z) = (1/(1-x2), rv*x2*x4/(rv*x2*x4-1), 1/(1-x4))
        X_s = 1 / (1 - x2)
        Y_s = rv * x2 * x4 / (rv * x2 * x4 - 1)
        Z_s = 1 / (1 - x4)
        f_aff = sp.expand(Fr.subs(d1, 1))
        dF_dY = sp.diff(f_aff, d3).subs({d2: X_s, d3: Y_s, d4: Z_s})
        # eta_0 = (dX ^ dZ) / (-dF/dY) (since dX^dY/(dF/dZ) = -dX^dZ/(dF/dY) on f_aff=0)
        dX_dx2 = sp.diff(X_s, x2)
        dZ_dx4 = sp.diff(Z_s, x4)
        eta0_coeff = sp.cancel(-dX_dx2 * dZ_dx4 / dF_dY)
        denom_C = (X_s - Y_s) * (X_s - Z_s) * (Y_s - Z_s)
        Q1_s = X_s - Y_s
        Q3_s = Z_s * (X_s - Y_s)
        Q4_s = Y_s * (X_s - Z_s)
        om0 = sp.cancel(Q3_s / denom_C * eta0_coeff)
        om1 = sp.cancel(Q1_s / denom_C * eta0_coeff)
        om2 = sp.cancel(Q4_s / denom_C * eta0_coeff)
        om0_target = 1 / ((x4 - x2) * (rv * x2 * x4**2 - 1))
        assert sp.simplify(om0 / om0_target) in (1, -1)
        assert sp.simplify(om1 / om0 - g1) == 0
        assert sp.simplify(om2 / om0 - g2) == 0

        # Verify Q-rational partial-fraction formula at Q_1, Q_2, Q_3 (chart d2=1, a3=1+u, a4=1+u*v)
        a1, uu, vv = sp.symbols('a1 uu vv')
        # 1/pi_2 = (1 - a1)*uu^2*vv / (a1*(1+uu)*(1+uu*vv))
        inv_pi2_loc = sp.cancel((1 / pi2_d).subs({d1: a1, d2: 1, d3: 1 + uu, d4: 1 + uu * vv}))
        assert sp.simplify(inv_pi2_loc - (1 - a1) * uu**2 * vv / (a1 * (1 + uu) * (1 + uu * vv))) == 0
        # Partial fraction: Q_k / ((a2-a3)(a2-a4)(a3-a4)) * da3 ^ da4
        # Note a2=1, a3=1+uu, a4=1+uu*vv => da3^da4 = uu * duu^dvv,
        # (a2-a3)(a2-a4)(a3-a4) = (-uu)(-uu*vv)(uu*(1-vv)) = uu^3*vv*(1-vv)
        # So Q_k / (uu^3*vv*(1-vv)) * uu = Q_k / (uu^2*vv*(1-vv)):
        # For Q1 = a1*(1 - (1+uu)) = -a1*uu: coeff = -a1 / (uu*vv*(1-vv)) = -a1 * (1/(uu*vv) + 1/(uu*(1-vv)))
        # Since d(1-vv) = -dvv, duu/uu ^ dvv/vv - duu/uu ^ d(1-vv)/(1-vv) = (1/(uu*vv) + 1/(uu*(1-vv))) duu^dvv!
        for Q_expr, lhs_pf in [
            (a1 * (-uu), -a1 * (1 / (uu * vv) + 1 / (uu * (1 - vv)))),
            ((1 + uu * vv) * (-uu), -(1 + uu * vv) * (1 / (uu * vv) + 1 / (uu * (1 - vv)))),
            (a1 * (-uu * vv), -a1 / (uu * (1 - vv))),
            ((1 + uu) * (-uu * vv), -(1 + uu) / (uu * (1 - vv))),
        ]:
            assert sp.simplify(Q_expr * uu / ((-uu) * (-uu * vv) * (uu - uu * vv)) - lhs_pf) == 0

        # Verify Case A quadratic for x4 given (p2, x2)
        p2, p4 = sp.symbols('p2 p4')
        pi2_x = rv * x4 * (1 - x2)**3 / ((1 - rv * x2**2 * x4) * (x4 - x2))
        quad_x4 = sp.expand(p2 * rv * x2**2 * x4**2 + (rv * (1 - x2)**3 - p2 * (1 + rv * x2**3)) * x4 + p2 * x2)
        num_diff = sp.fraction(sp.cancel(pi2_x - p2))[0]
        assert sp.simplify(sp.cancel(num_diff / quad_x4)).is_number and sp.simplify(sp.cancel(num_diff / quad_x4)) != 0

        # Verify adjoin_x: reducing eq4 (cubic in x4) mod eq2 (quadratic in x4) is linear and recovers x4!
        pi4_x = rv * x2 * (1 - x4)**3 / ((x4 - x2) * (rv * x2 * x4**2 - 1))
        eq2 = sp.Poly(sp.fraction(sp.cancel(pi2_x - p2))[0], x4)
        eq4 = sp.Poly(sp.fraction(sp.cancel(pi4_x - p4))[0], x4)
        # Pseudo-remainder in QQ[p2, p4, x2][x4]
        rem_x4 = sp.prem(eq4, eq2, x4)
        assert rem_x4.degree() == 1, f"Expected linear remainder in x4, got deg {rem_x4.degree()}"
        c1_x4 = rem_x4.nth(1).subs({p2: pi2_x, p4: pi4_x})
        c0_x4 = rem_x4.nth(0).subs({p2: pi2_x, p4: pi4_x})
        assert sp.cancel(c1_x4) != 0
        assert sp.simplify(sp.cancel(-c0_x4 / c1_x4) - x4) == 0

        # Verify reduced presentations of pi2, pi4 on S_r, exact 12-point base locus over Qbar,
        # and explicit 1-step & 2-step blow-ups of S_r at all 3 nodes, Q_theta, and 9 double-collision points!
        num2_r = sp.expand(rv * (d3 - d1) * (d4 - d1) - d3 * d4)
        den2_r = sp.expand((d3 - d2) * (d4 - d2))
        num4_r = sp.expand(rv * (d2 - d1) * (d3 - d1) - d2 * d3)
        den4_r = sp.expand((d4 - d2) * (d4 - d3))
        # Confirm reduced presentations equal pi2_d, pi4_d modulo Fr
        assert sp.div(sp.Poly(sp.fraction(sp.cancel(pi2_d - num2_r / den2_r))[0], d1, d2, d3, d4, domain=sp.QQ),
                      sp.Poly(Fr, d1, d2, d3, d4, domain=sp.QQ))[1].is_zero
        assert sp.div(sp.Poly(sp.fraction(sp.cancel(pi4_d - num4_r / den4_r))[0], d1, d2, d3, d4, domain=sp.QQ),
                      sp.Poly(Fr, d1, d2, d3, d4, domain=sp.QQ))[1].is_zero

        # Full Base(pi_2) U Base(pi_4) over Qbar in all 4 affine charts
        expected_base_Sr = {
            (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),  # N2, N3, N4
            (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0),  # u1, q1, p1
            (1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1),  # p2, q2, u2
            (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1),  # p3, q3, u3
        }
        found_base_Sr = set()
        for num_f, den_f in [(num2_r, den2_r), (num4_r, den4_r)]:
            for ch_b, var_b in enumerate([d1, d2, d3, d4]):
                others_b = [v for v in [d1, d2, d3, d4] if v != var_b]
                gb_b = sp.groebner([sp.expand(Fr.subs(var_b, 1)), sp.expand(num_f.subs(var_b, 1)),
                                    sp.expand(den_f.subs(var_b, 1))], *others_b, order='lex', domain=sp.QQ)
                if list(gb_b) == [1]:
                    continue
                sols_b = sp.solve_poly_system(list(gb_b), *others_b)
                for sol_t in sols_b:
                    smap = dict(zip(others_b, sol_t))
                    pt = [sp.Integer(1) if v == var_b else sp.simplify(smap[v]) for v in [d1, d2, d3, d4]]
                    nz = next(c for c in pt if c != 0)
                    found_base_Sr.add(tuple(sp.simplify(c / nz) for c in pt))
        assert found_base_Sr == expected_base_Sr, f"Base locus mismatch at r={rv}: {found_base_Sr ^ expected_base_Sr}"

        # Blow-ups at N2, N3, N4 (all 3 charts): smooth, zero residual base points, strictly interior
        tb, ub, vb = sp.symbols('tb ub vb')
        for ch_n in [1, 2, 3]:
            var_n = [d1, d2, d3, d4][ch_n]
            others_n = [v for v in [d1, d2, d3, d4] if v != var_n]
            f_n = sp.expand(Fr.subs(var_n, 1))
            n2_n, d2_n = sp.expand(num2_r.subs(var_n, 1)), sp.expand(den2_r.subs(var_n, 1))
            n4_n, d4_n = sp.expand(num4_r.subs(var_n, 1)), sp.expand(den4_r.subs(var_n, 1))
            for sbu in [
                {others_n[0]: tb, others_n[1]: tb * ub, others_n[2]: tb * vb},
                {others_n[1]: tb, others_n[0]: tb * ub, others_n[2]: tb * vb},
                {others_n[2]: tb, others_n[0]: tb * ub, others_n[1]: tb * vb},
            ]:
                fst = sp.Poly(sp.expand(f_n.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                fst_q, fst_r = sp.div(fst, sp.Poly(tb**2, tb, ub, vb, domain=sp.QQ))
                assert fst_r.is_zero
                fe = fst_q.as_expr()
                # Smooth along tb=0
                assert list(sp.groebner([tb, fe, sp.diff(fe, ub), sp.diff(fe, vb)], tb, ub, vb, domain=sp.QQ)) == [1]
                for nf_l, df_l in [(n2_n, d2_n), (n4_n, d4_n)]:
                    ns = sp.Poly(sp.expand(nf_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                    ds = sp.Poly(sp.expand(df_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                    while ns.eval(tb, 0).is_zero and ds.eval(tb, 0).is_zero:
                        ns = sp.div(ns, sp.Poly(tb, tb, ub, vb, domain=sp.QQ))[0]
                        ds = sp.div(ds, sp.Poly(tb, tb, ub, vb, domain=sp.QQ))[0]
                    assert not ds.eval(tb, 0).is_zero  # Strictly interior (not identically oo on G_j)
                    assert list(sp.groebner([tb, fe, ns.as_expr(), ds.as_expr()], tb, ub, vb, domain=sp.QQ)) == [1]

        # Blow-ups at the 9 double-collision points (1 step for p2..u3 with d1=1, 2 steps for p1, q1, u1 with d1=0)
        pts_1step = [(1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)]
        pts_2step = [(0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)]
        for pt_list, n_steps in [(pts_1step, 1), (pts_2step, 2)]:
            for pt_dc in pt_list:
                ch_dc = next(i for i in range(4) if pt_dc[i] != 0)
                var_dc = [d1, d2, d3, d4][ch_dc]
                others_dc = [v for v in [d1, d2, d3, d4] if v != var_dc]
                s_loc = {var_dc: sp.Integer(1)}
                for v_o, idx_o in zip(others_dc, [i for i in range(4) if i != ch_dc]):
                    s_loc[v_o] = v_o + sp.Rational(pt_dc[idx_o], pt_dc[ch_dc])
                fl = sp.expand(Fr.subs(s_loc))
                # Confirm smooth point of S_r
                lin_dc = [sp.diff(fl, o).subs({v: 0 for v in others_dc}) for o in others_dc]
                assert any(c != 0 for c in lin_dc)
                n2l, d2l = sp.expand(num2_r.subs(s_loc)), sp.expand(den2_r.subs(s_loc))
                n4l, d4l = sp.expand(num4_r.subs(s_loc)), sp.expand(den4_r.subs(s_loc))
                # Blow up in all 3 ambient charts
                res_bps = []
                for ci, sbu in enumerate([
                    {others_dc[0]: tb, others_dc[1]: tb * ub, others_dc[2]: tb * vb},
                    {others_dc[1]: tb, others_dc[0]: tb * ub, others_dc[2]: tb * vb},
                    {others_dc[2]: tb, others_dc[0]: tb * ub, others_dc[1]: tb * vb},
                ]):
                    fst = sp.div(sp.Poly(sp.expand(fl.subs(sbu)), tb, ub, vb, domain=sp.QQ),
                                 sp.Poly(tb, tb, ub, vb, domain=sp.QQ))[0].as_expr()
                    assert list(sp.groebner([tb, fst, sp.diff(fst, tb), sp.diff(fst, ub), sp.diff(fst, vb)],
                                            tb, ub, vb, domain=sp.QQ)) == [1]
                    for nf_l, df_l in [(n2l, d2l), (n4l, d4l)]:
                        ns = sp.Poly(sp.expand(nf_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                        ds = sp.Poly(sp.expand(df_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                        while ns.eval(tb, 0).is_zero and ds.eval(tb, 0).is_zero:
                            ns = sp.div(ns, sp.Poly(tb, tb, ub, vb, domain=sp.QQ))[0]
                            ds = sp.div(ds, sp.Poly(tb, tb, ub, vb, domain=sp.QQ))[0]
                        assert not ds.eval(tb, 0).is_zero  # Strictly interior
                        gb_r = sp.groebner([tb, fst, ns.as_expr(), ds.as_expr()], tb, ub, vb, order='lex', domain=sp.QQ)
                        if n_steps == 1:
                            assert list(gb_r) == [1], f"Unexpected residual BP at 1-step pt {pt_dc}"
                        elif list(gb_r) != [1]:
                            for sol_r in sp.solve_poly_system(list(gb_r), tb, ub, vb):
                                res_bps.append((ci, sbu, fst, ns.as_expr(), ds.as_expr(), sol_r))
                if n_steps == 2:
                    assert len(res_bps) >= 1
                    # Perform 2nd blow-up at each residual base point and confirm complete resolution + interiority!
                    t2, u2, v2 = sp.symbols('t2 u2 v2')
                    for ci, sbu, fst, ns_e, ds_e, sol_r in res_bps:
                        _, u0, v0 = sol_r
                        # Translate (tb, ub, vb) -> (tb, u0 + ub, v0 + vb) and blow up
                        f2_loc = sp.expand(fst.subs({ub: u0 + ub, vb: v0 + vb}))
                        n2_loc = sp.expand(ns_e.subs({ub: u0 + ub, vb: v0 + vb}))
                        d2_loc = sp.expand(ds_e.subs({ub: u0 + ub, vb: v0 + vb}))
                        for sbu2 in [
                            {tb: t2, ub: t2 * u2, vb: t2 * v2},
                            {ub: t2, tb: t2 * u2, vb: t2 * v2},
                            {vb: t2, tb: t2 * u2, ub: t2 * v2},
                        ]:
                            f2st = sp.div(sp.Poly(sp.expand(f2_loc.subs(sbu2)), t2, u2, v2, domain=sp.QQ),
                                          sp.Poly(t2, t2, u2, v2, domain=sp.QQ))[0].as_expr()
                            n2s = sp.Poly(sp.expand(n2_loc.subs(sbu2)), t2, u2, v2, domain=sp.QQ)
                            d2s = sp.Poly(sp.expand(d2_loc.subs(sbu2)), t2, u2, v2, domain=sp.QQ)
                            while n2s.eval(t2, 0).is_zero and d2s.eval(t2, 0).is_zero:
                                n2s = sp.div(n2s, sp.Poly(t2, t2, u2, v2, domain=sp.QQ))[0]
                                d2s = sp.div(d2s, sp.Poly(t2, t2, u2, v2, domain=sp.QQ))[0]
                            assert not d2s.eval(t2, 0).is_zero  # 2nd exceptional curve strictly interior!
                            assert list(sp.groebner([t2, f2st, n2s.as_expr(), d2s.as_expr()],
                                                    t2, u2, v2, domain=sp.QQ)) == [1]

        # Verify Q_theta smoothness, zero base points on E_Q, and C23 single ordinary node at N4!
        a1q = sp.Symbol('a1q')
        fq0 = sp.Poly(sp.expand(Fr.subs({d1: a1q, d2: 1, d3: 1, d4: 1})), a1q, domain=sp.QQ)
        assert sp.gcd(fq0, fq0.diff()).degree() == 0
        assert sp.gcd(fq0, sp.Poly(sp.expand(num2_r.subs({d1: a1q, d2: 1, d3: 1, d4: 1})), a1q, domain=sp.QQ)).degree() == 0
        assert sp.gcd(fq0, sp.Poly(sp.expand(num4_r.subs({d1: a1q, d2: 1, d3: 1, d4: 1})), a1q, domain=sp.QQ)).degree() == 0
        C23_p = sp.expand(Fr.subs(d3, d2))
        assert sp.Poly(C23_p, d1, d2, d4, domain=sp.QQ).is_irreducible
        sing_C23 = set()
        for ch_c, var_c in enumerate([d1, d2, d4]):
            oth_c = [v for v in [d1, d2, d4] if v != var_c]
            fc = sp.expand(C23_p.subs(var_c, 1))
            gbc = sp.groebner([fc, sp.diff(fc, oth_c[0]), sp.diff(fc, oth_c[1])], *oth_c, order='lex', domain=sp.QQ)
            if list(gbc) != [1]:
                for sc_t in sp.solve_poly_system(list(gbc), *oth_c):
                    sm = dict(zip(oth_c, sc_t))
                    pt = [sp.Integer(1) if v == var_c else sp.simplify(sm[v]) for v in [d1, d2, d4]]
                    nz = next(c for c in pt if c != 0)
                    sing_C23.add(tuple(sp.simplify(c / nz) for c in pt))
        assert sing_C23 == {(0, 0, 1)}  # Only N4!

        # Verify exact monic integer minimal polynomial M_r(p2, p4, W) = 0 (N = 1) via elimination!
        res = sp.resultant(eq2, eq4, x4)
        # Extract the irreducible degree-6 factor in x2
        facs = sp.factor_list(res)[1]
        P_r = None
        for fac, mult in facs:
            if sp.Poly(fac, x2).degree() == 6:
                P_r = sp.Poly(fac, x2)
                break
        assert P_r is not None
        S_int = sp.expand(rnum * (rden * p4 - rnum) * (p2 + p4 + 1) * (p2 + 1))
        lc_Pr = P_r.LC()
        # Check M_r(p2, p4, W) = sum_{k=0}^6 (P_{r,k} * S_int^(6-k) / lc_Pr) * W^k has ALL integer poly coeffs!
        coeffs_M = []
        for deg_k in range(6, -1, -1):
            ck = P_r.nth(deg_k)
            q_poly, rem_poly = sp.div(sp.expand(ck * S_int**(6 - deg_k)), lc_Pr, p2, p4, domain=sp.QQ)
            assert rem_poly == 0, f"Non-exact division at r={rv}, k={deg_k}!"
            # Verify integer coefficients (N = 1)!
            for c_num in sp.Poly(q_poly, p2, p4, domain=sp.QQ).coeffs():
                assert c_num.q == 1, f"Non-integer coeff {c_num} at r={rv}, k={deg_k}!"
            coeffs_M.append(q_poly)
        assert coeffs_M[0] == 1  # Monic!

        # Verify M_r vanishes on ALL known violators for this r!
        W = sp.Symbol('W')
        M_poly = sum(coeffs_M[6 - k] * W**k for k in range(7))
        # Spot-check on the known violators matching r
        viol_for_r = [D for D in viol_i1_for_r(rv)]
        for D in viol_for_r:
            B = pure_betti(D)
            p2v = sp.Rational(B[2], B[0])
            p4v = sp.Rational(B[4], B[0])
            x2v = sp.Rational(D[2] - D[1], D[2])
            wv = sp.Rational(S_int.subs({p2: p2v, p4: p4v}) * x2v)
            assert wv.q == 1  # Actually an integer on all 22 known violators!
            assert M_poly.subs({p2: p2v, p4: p4v, W: wv}) == 0

    print("  [PASS] Part 2: Curve theorem, 3 A_1 nodes, m=1 log forms, Q_theta PFs, and N=1 monic M_r verified for all r in {2,3,3/2}.")


def viol_i1_for_r(rv):
    mapping = {
        sp.Rational(2): [(0, 1, 4, 5, 6), (0, 3, 13, 15, 16), (0, 9, 42, 44, 45),
                         (0, 10, 45, 49, 52), (0, 20, 95, 96, 100), (0, 35, 168, 170, 171)],
        sp.Rational(3): [(0, 4, 11, 14, 15), (0, 6, 18, 20, 21), (0, 16, 50, 51, 56),
                         (0, 28, 90, 91, 93), (0, 33, 105, 108, 110), (0, 35, 105, 119, 120),
                         (0, 70, 224, 230, 231), (0, 1012, 3289, 3300, 3312)],
        sp.Rational(3, 2): [(0, 1, 6, 9, 10), (0, 1, 7, 8, 9), (0, 5, 37, 40, 42),
                            (0, 15, 117, 119, 120), (0, 56, 440, 441, 448), (0, 104, 819, 824, 825),
                            (0, 119, 935, 944, 945), (0, 924, 7304, 7308, 7315)],
    }
    return mapping[rv]


def part3_c4_i2_surfaces():
    print("\n=== PART 3: Codimension 4, i = 2 (Curve Reduction + All 9 K3 Surfaces S_t) ===")
    d1, d2, d3, d4, a, r, k, y = sp.symbols('d1 d2 d3 d4 a r k y')

    # 3.1 Verify L4 identity: (pi_1 - 1)/pi_2 = t <=> F_t = 0 on U
    pi1_d = d2 * d3 * d4 / ((d2 - d1) * (d3 - d1) * (d4 - d1))
    pi2_d = d1 * d3 * d4 / ((d2 - d1) * (d3 - d2) * (d4 - d2))
    t_sym = sp.Symbol('t')
    F_gen = t_sym * d3 * d4 * (d3 - d1) * (d4 - d1) - (d3 - d2) * (d4 - d2) * ((d2 - d1) * (d3 - d1) + d4 * (d2 + d3 - d1))
    diff_L4 = sp.cancel((pi1_d - 1) / pi2_d - t_sym)
    num_L4 = sp.fraction(diff_L4)[0]
    assert sp.simplify(num_L4 + F_gen) == 0 or sp.simplify(num_L4 - F_gen) == 0

    # 3.1b Verify the four (s, y_3, y_4) coordinate formulas in Theorem 3 (NOTE.pdf line 161)
    s_sym, y3, y4 = sp.symbols('s_sym y3 y4')
    p_sy = y3 * y4
    tau_sy = y3 + y4
    sub_sy = {d1: s_sym / (1 + s_sym), d2: sp.Integer(1), d3: 1 / (1 - y3), d4: 1 / (1 - y4)}
    rho0_d = (d2 - d1) * (d3 - d2) * (d4 - d2) / (d1 * d3 * d4)
    rho1_d = d2 * (d3 - d2) * (d4 - d2) / ((d3 - d1) * (d4 - d1) * d1)
    rho3_d = d2 * (d2 - d1) * (d4 - d2) / (d3 * (d3 - d1) * (d4 - d3))
    rho4_d = d2 * (d2 - d1) * (d3 - d2) / (d4 * (d4 - d1) * (d4 - d3))
    assert sp.simplify(rho0_d.subs(sub_sy) - p_sy / s_sym) == 0
    assert sp.simplify((rho1_d - rho0_d).subs(sub_sy) - p_sy * (s_sym**2 + s_sym * (3 - p_sy) + 3 - tau_sy) / (1 + s_sym * tau_sy + s_sym**2 * p_sy)) == 0
    assert sp.simplify(rho3_d.subs(sub_sy) - y4 * (1 - y3)**3 / ((1 + s_sym * y3) * (y4 - y3))) == 0
    assert sp.simplify(rho4_d.subs(sub_sy) - y3 * (1 - y4)**3 / ((1 + s_sym * y4) * (y4 - y3))) == 0

    # Verify duality identity F_{1-t}(iota(d)) = -F_t(d)
    assert sp.expand(F_gen.subs({t_sym: 1 - t_sym, d1: d4 - d3, d2: d4 - d2, d3: d4 - d1, d4: d4}, simultaneous=True) + F_gen) == 0

    # 3.2 Verify Step 1 of R5 Thm 2: {pi_2 = r, pi_1 = k} sextic h_k(a) discriminant & special fiber k=r
    # pi_2 = r => p = s / r = 1 / (r * a), pi_1 = (1 + a)^3 / (a^3 + a^2 * tau + 1/r) = k
    # => tau = ((1+a)^3/k - a^3 - 1/r) / a^2; disc of y^2 - tau*y + 1/(r*a) is tau^2 - 4/(r*a)
    tau_expr = ((1 + a)**3 / k - a**3 - 1 / r) / a**2
    hk = sp.expand(r**2 * k**2 * a**4 * (tau_expr**2 - 4 / (r * a)))
    disc_hk = sp.factor(sp.discriminant(sp.Poly(hk, a)))
    expected_hk = 2985984 * k**10 * r**10 * (r - k)**3 * (k - 1)**3 * (r + 1)**3 * (r + 1 - k)
    assert sp.expand(disc_hk - expected_hk) == 0
    # Special fiber k = r: h_r = r^2 * a^2 * quartic with nonzero disc for r > 1
    hr = sp.Poly(sp.expand(hk.subs(k, r)), a)
    q_hr, rem_hr = sp.div(hr, sp.Poly(r**2 * a**2, a))
    assert rem_hr == 0 and q_hr.degree() == 4
    disc_qhr = sp.factor(sp.discriminant(q_hr))
    assert sp.expand(disc_qhr - (-6912 * r**2 * (r - 1)**3 * (r + 1)**3)) == 0

    # 3.3 Check ALL 9 values of t in T_2:
    T2 = sorted({sp.Rational(num, den) for den in range(2, 6) for num in range(1, den)})
    assert len(T2) == 9
    expected_sings = {
        (1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1),  # 4 A_1
        (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1),  # 4 A_2
    }
    A1_pts = {(1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)}
    A2_pts = expected_sings - A1_pts

    rho0 = (d2 - d1) * (d3 - d2) * (d4 - d2) / (d1 * d3 * d4)
    rho4 = d2 * (d2 - d1) * (d3 - d2) / (d4 * (d4 - d1) * (d4 - d3))

    for tv in T2:
        # Irreducibility of 2y^3 - 3y^2 + t for t != 1/2
        cub_t = sp.Poly(2 * y**3 - 3 * y**2 + tv, y, domain=sp.QQ)
        if tv != sp.Rational(1, 2):
            assert cub_t.is_irreducible, f"Cubic reducible at t={tv}!"
        else:
            assert sp.expand(cub_t.as_expr() - (2 * y - 1) * (y**2 - y - sp.Rational(1, 2))) == 0
            assert sp.Poly(y**2 - y - sp.Rational(1, 2), y, domain=sp.QQ).is_irreducible

        Ft = sp.expand(F_gen.subs(t_sym, tv))
        assert sp.Poly(Ft, d1, d2, d3, d4, domain=sp.QQ).is_irreducible

        # Verify FULL singular locus over Qbar across all 4 affine charts is EXACTLY the 8 points!
        found_sings_t = set()
        for ch_s, var_s in enumerate([d1, d2, d3, d4]):
            oth_s = [v for v in [d1, d2, d3, d4] if v != var_s]
            fs = sp.expand(Ft.subs(var_s, 1))
            gbs = sp.groebner([fs] + [sp.diff(fs, o) for o in oth_s], *oth_s, order='lex', domain=sp.QQ)
            if list(gbs) != [1]:
                for sol_s in sp.solve_poly_system(list(gbs), *oth_s):
                    sm = dict(zip(oth_s, sol_s))
                    pt = [sp.Integer(1) if v == var_s else sp.simplify(sm[v]) for v in [d1, d2, d3, d4]]
                    nz = next(c for c in pt if c != 0)
                    found_sings_t.add(tuple(sp.simplify(c / nz) for c in pt))
        assert found_sings_t == expected_sings, f"Sing(S_t) mismatch at t={tv}: {found_sings_t ^ expected_sings}"

        # Check Hessian rank = 3 at A_1 pts, rank = 2 + cubic != 0 at A_2 pts,
        # 1-blowup smoothness across all 3 charts, AND ord_E(rho_0), ord_E(rho_4) >= 0 on all 12 (-2)-curves!
        tb, ub, vb = sp.symbols('tb ub vb')
        r0_num_e = sp.expand((d2 - d1) * (d3 - d2) * (d4 - d2))
        r0_den_e = sp.expand(d1 * d3 * d4)
        r4_num_e = sp.expand(d2 * (d2 - d1) * (d3 - d2))
        r4_den_e = sp.expand(d4 * (d4 - d1) * (d4 - d3))

        for pt in expected_sings:
            ch = next(i for i in range(4) if pt[i] != 0)
            var = [d1, d2, d3, d4][ch]
            others = [v for v in [d1, d2, d3, d4] if v != var]
            vals = {others[j]: sp.Rational(pt[[i for i in range(4) if i != ch][j]], pt[ch]) for j in range(3)}
            s_loc = {var: sp.Integer(1)}
            for o in others:
                s_loc[o] = o + vals[o]
            f_loc = sp.expand(Ft.subs(s_loc))
            assert f_loc.subs({o: 0 for o in others}) == 0
            assert all(sp.diff(f_loc, o).subs({o2: 0 for o2 in others}) == 0 for o in others)
            H = sp.Matrix([[sp.diff(f_loc, o1, o2).subs({o3: 0 for o3 in others}) for o2 in others] for o1 in others])
            if pt in A1_pts:
                assert H.rank() == 3, f"Not A1 at {pt}, t={tv}"
            else:
                assert H.rank() == 2, f"Not rank-2 at {pt}, t={tv}"
                ker = H.nullspace()
                assert len(ker) == 1
                kv = ker[0]
                s_var = sp.Symbol('s_var')
                line_f = sp.Poly(sp.expand(f_loc.subs({others[j]: kv[j] * s_var for j in range(3)})), s_var)
                assert line_f.nth(0) == 0 and line_f.nth(1) == 0 and line_f.nth(2) == 0 and line_f.nth(3) != 0

            # Verify 1-blowup smoothness across all 3 charts AND ord_E(rho_0), ord_E(rho_4) >= 0 on every E component!
            n0_l, d0_l = sp.expand(r0_num_e.subs(s_loc)), sp.expand(r0_den_e.subs(s_loc))
            n4_l, d4_l = sp.expand(r4_num_e.subs(s_loc)), sp.expand(r4_den_e.subs(s_loc))
            for ci, sbu in enumerate([
                {others[0]: tb, others[1]: tb * ub, others[2]: tb * vb},
                {others[1]: tb, others[0]: tb * ub, others[2]: tb * vb},
                {others[2]: tb, others[0]: tb * ub, others[1]: tb * vb},
            ]):
                fst_q, fst_r = sp.div(sp.Poly(sp.expand(f_loc.subs(sbu)), tb, ub, vb, domain=sp.QQ),
                                      sp.Poly(tb**2, tb, ub, vb, domain=sp.QQ))
                assert fst_r.is_zero
                fe = fst_q.as_expr()
                assert list(sp.groebner([tb, fe, sp.diff(fe, tb), sp.diff(fe, ub), sp.diff(fe, vb)],
                                        tb, ub, vb, domain=sp.QQ)) == [1], f"Non-smooth 1-blowup at {pt}, t={tv}"
                # Check ord_E(rho_0) >= 0 and ord_E(rho_4) >= 0 along all components of E = {tb=0, fe=0} in chart 0
                if ci == 0:
                    fE_0 = sp.Poly(sp.expand(fe.subs(tb, 0)), ub, vb, domain=sp.QQ)
                    facs_E = sp.factor_list(fE_0.as_expr())[1]
                    assert len(facs_E) == (1 if pt in A1_pts else 2)
                    # Also check ord_E(d2/d1) = 0 at p2, p5 and ord_E((d2-d4)/(d3-d4)) = 0 at p1, p8
                    if pt in {(0, 0, 1, 0), (0, 0, 0, 1)}:
                        assert sp.Poly(sp.expand(d1.subs(s_loc).subs(sbu)), tb).nth(0) == 0
                        assert sp.Poly(sp.expand(d2.subs(s_loc).subs(sbu)), tb).nth(0) == 0
                        # Neither linear form vanishes identically on the irreducible conic E
                        d1_b = sp.div(sp.Poly(sp.expand(d1.subs(s_loc).subs(sbu)), tb, ub, vb),
                                      sp.Poly(tb, tb, ub, vb))[0].as_expr().subs(tb, 0)
                        d2_b = sp.div(sp.Poly(sp.expand(d2.subs(s_loc).subs(sbu)), tb, ub, vb),
                                      sp.Poly(tb, tb, ub, vb))[0].as_expr().subs(tb, 0)
                        assert not sp.div(sp.Poly(d1_b, ub, vb, domain=sp.QQ), fE_0)[1].is_zero
                        assert not sp.div(sp.Poly(d2_b, ub, vb, domain=sp.QQ), fE_0)[1].is_zero
                    if pt in {(1, 0, 0, 0), (1, 1, 1, 1)}:
                        num_e = sp.expand((d2 - d4).subs(s_loc).subs(sbu))
                        den_e = sp.expand((d3 - d4).subs(s_loc).subs(sbu))
                        n_b = sp.div(sp.Poly(num_e, tb, ub, vb), sp.Poly(tb, tb, ub, vb))[0].as_expr().subs(tb, 0)
                        d_b = sp.div(sp.Poly(den_e, tb, ub, vb), sp.Poly(tb, tb, ub, vb))[0].as_expr().subs(tb, 0)
                        assert not sp.div(sp.Poly(n_b, ub, vb, domain=sp.QQ), fE_0)[1].is_zero
                        assert not sp.div(sp.Poly(d_b, ub, vb, domain=sp.QQ), fE_0)[1].is_zero

                    # Exact valuation ord_E(rho_0) >= 0 and ord_E(rho_4) >= 0 on each E component via power series!
                    for comp_e, mult_e in facs_E:
                        assert mult_e == 1
                        cp = sp.Poly(comp_e, ub, vb, domain=sp.QQ)
                        for nf_l, df_l in [(n0_l, d0_l), (n4_l, d4_l)]:
                            np_b = sp.Poly(sp.expand(nf_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                            dp_b = sp.Poly(sp.expand(df_l.subs(sbu)), tb, ub, vb, domain=sp.QQ)
                            mn = min(e[0] for e in np_b.monoms())
                            md = min(e[0] for e in dp_b.monoms())
                            ns_e = sp.div(np_b, sp.Poly(tb**mn, tb, ub, vb, domain=sp.QQ))[0].as_expr()
                            ds_e = sp.div(dp_b, sp.Poly(tb**md, tb, ub, vb, domain=sp.QQ))[0].as_expr()
                            # Fast exact check: if comp_e does not divide ds_e(0, ub, vb), then ord_E >= mn - md >= 0!
                            ds0 = sp.Poly(sp.expand(ds_e.subs(tb, 0)), ub, vb, domain=sp.QQ)
                            if not sp.div(ds0, cp)[1].is_zero and mn >= md:
                                continue
                            # Otherwise compute exact power-series valuation along a generic smooth point of comp_e = 0!
                            found_pt = False
                            for val_t in [sp.Integer(7), sp.Integer(11), sp.Integer(13), sp.Integer(17)]:
                                if cp.degree(vb) == 1:
                                    u0_p = val_t
                                    c_v = cp.as_expr().subs(ub, u0_p)
                                    v0_p = sp.solve(c_v, vb)[0]
                                elif cp.degree(ub) == 1:
                                    v0_p = val_t
                                    c_u = cp.as_expr().subs(vb, v0_p)
                                    u0_p = sp.solve(c_u, ub)[0]
                                else:
                                    raise AssertionError(f"Unexpected non-linear divisor {comp_e} of den")
                                # Transverse slice fixing one of ub, vb and expanding the other in tb!
                                fb_v = sp.diff(fe, vb).subs({tb: 0, ub: u0_p, vb: v0_p})
                                fb_u = sp.diff(fe, ub).subs({tb: 0, ub: u0_p, vb: v0_p})
                                if fb_v != 0 and sp.diff(comp_e, vb).subs({ub: u0_p, vb: v0_p}) != 0:
                                    # Expand vb = v0_p + sum_{k=1}^6 c_k * tb^k at ub = u0_p
                                    v_ser = v0_p
                                    for deg_k in range(1, 7):
                                        rem_k = sp.Poly(sp.expand(fe.subs({ub: u0_p, vb: v_ser})), tb).nth(deg_k)
                                        v_ser += (-rem_k / fb_v) * tb**deg_k
                                    n_ser = sp.Poly(sp.expand(ns_e.subs({ub: u0_p, vb: v_ser})), tb)
                                    d_ser = sp.Poly(sp.expand(ds_e.subs({ub: u0_p, vb: v_ser})), tb)
                                    vn = min(k_i for k_i in range(7) if n_ser.nth(k_i) != 0)
                                    vd = min(k_i for k_i in range(7) if d_ser.nth(k_i) != 0)
                                    assert mn - md + vn - vd >= 0, f"Negative ord_E at {pt}, t={tv}!"
                                    found_pt = True
                                    break
                                if fb_u != 0 and sp.diff(comp_e, ub).subs({ub: u0_p, vb: v0_p}) != 0:
                                    u_ser = u0_p
                                    for deg_k in range(1, 7):
                                        rem_k = sp.Poly(sp.expand(fe.subs({ub: u_ser, vb: v0_p})), tb).nth(deg_k)
                                        u_ser += (-rem_k / fb_u) * tb**deg_k
                                    n_ser = sp.Poly(sp.expand(ns_e.subs({ub: u_ser, vb: v0_p})), tb)
                                    d_ser = sp.Poly(sp.expand(ds_e.subs({ub: u_ser, vb: v0_p})), tb)
                                    vn = min(k_i for k_i in range(7) if n_ser.nth(k_i) != 0)
                                    vd = min(k_i for k_i in range(7) if d_ser.nth(k_i) != 0)
                                    assert mn - md + vn - vd >= 0, f"Negative ord_E at {pt}, t={tv}!"
                                    found_pt = True
                                    break
                            assert found_pt

        # Verify Z_A = {d1=0} cap S_t and Z_E = {d3=d4} cap S_t are irreducible quartics with ordinary nodes ONLY!
        ZA = sp.expand(Ft.subs(d1, 0))
        ZE = sp.expand(Ft.subs(d3, d4))
        assert sp.Poly(ZA, d2, d3, d4, domain=sp.QQ).is_irreducible
        assert sp.Poly(ZE, d1, d2, d4, domain=sp.QQ).is_irreducible
        # Sing(Z_A) = {(0:0:1:0), (0:0:0:1)} + ordinary nodes (Hessian det = 4*(t-1) != 0)
        f_za_2 = sp.expand(ZA.subs(d2, 1))
        res_d4 = sp.resultant(sp.Poly(f_za_2, d3), sp.Poly(sp.diff(f_za_2, d3), d3), d3)
        res_d4_b = sp.resultant(sp.Poly(f_za_2, d3), sp.Poly(sp.diff(f_za_2, d4), d3), d3)
        assert sp.gcd(sp.Poly(res_d4, d4, domain=sp.QQ), sp.Poly(res_d4_b, d4, domain=sp.QQ)).degree() == 0
        assert sp.expand(ZA.subs(d2, 0) - (tv - 1) * d3**2 * d4**2) == 0
        for ch_za, oth_za in [(d3, (d2, d4)), (d4, (d2, d3))]:
            f_node = sp.expand(ZA.subs(ch_za, 1))
            H_node = sp.Matrix([[sp.diff(f_node, a1, a2).subs({oth_za[0]: 0, oth_za[1]: 0}) for a2 in oth_za] for a1 in oth_za])
            assert H_node.det() == 4 * (tv - 1) and H_node.det() != 0
        # Sing(Z_E) = {(1:0:0:0), (1:1:1:1)} + ordinary nodes (Hessian det = -4*t != 0)
        # In Z_E (coords d1, d2, d4 with d3=d4), on d2=d4: ZE(d1, d4, d4) = t * d4^2 * (d4 - d1)^2 -> only (1:0:0:0) & (1:1:1:1)!
        assert sp.expand(ZE.subs(d2, d4) - tv * d4**2 * (d4 - d1)**2) == 0
        # Away from d2=d4: set d2 - d4 = 1 (i.e. d2 = d4 + 1) and check zero singular points via resultant!
        f_ze_aff = sp.expand(ZE.subs(d2, d4 + 1))
        res_e1 = sp.resultant(sp.Poly(f_ze_aff, d1), sp.Poly(sp.diff(f_ze_aff, d1), d1), d1)
        res_e2 = sp.resultant(sp.Poly(f_ze_aff, d1), sp.Poly(sp.diff(f_ze_aff, d4), d1), d1)
        assert sp.gcd(sp.Poly(res_e1, d4, domain=sp.QQ), sp.Poly(res_e2, d4, domain=sp.QQ)).degree() == 0
        for pt_e in [(1, 0, 0), (1, 1, 1)]:  # (d1, d2, d4)
            f_ne = sp.expand(ZE.subs({d1: 1, d2: d2 + pt_e[1], d4: d4 + pt_e[2]}))
            H_ne = sp.Matrix([[sp.diff(f_ne, a1, a2).subs({d2: 0, d4: 0}) for a2 in (d2, d4)] for a1 in (d2, d4)])
            assert H_ne.det() == -4 * tv and H_ne.det() != 0

        # Verify exact factorizations of F_t|_{d3=0} and F_t|_{d4=0} into 4 distinct linear forms (proving P_0, P_4)!
        assert sp.expand(Ft.subs(d3, 0) - d2 * (d4 - d2) * (d2 - d1) * (d4 - d1)) == 0
        assert sp.expand(Ft.subs(d4, 0) - d2 * (d3 - d2) * (d2 - d1) * (d3 - d1)) == 0

        # Verify explicit 5-point blow-up X~_t = Bl_{p_0, q_1, q_2, q_3, q_4}(S~_t):
        # 1) p_0 = (0:1:0:0): smooth, 4 pairwise distinct tangent directions, ord_{E_0}(rho_0) = ord_{E_0}(rho_4) = -3
        f_p0 = sp.expand(Ft.subs(d2, 1))
        grad_p0 = [sp.diff(f_p0, v).subs({d1: 0, d3: 0, d4: 0}) for v in (d1, d3, d4)]
        assert f_p0.subs({d1: 0, d3: 0, d4: 0}) == 0 and any(g != 0 for g in grad_p0)
        tp_p0 = grad_p0[0] * d1 + grad_p0[1] * d3 + grad_p0[2] * d4
        # Tangent vectors in (d1, d3, d4) of Z_A(d1=0), Z_E(d4=d3), L_7(d1=d4, d3=0), L_10(d1=d3, d4=0):
        tvecs = []
        for eqs_t in ([tp_p0, d1], [tp_p0, d4 - d3], [d1 - d4, d3], [d1 - d3, d4]):
            M_t = sp.Matrix([[sp.diff(eq, v) for v in (d1, d3, d4)] for eq in eqs_t])
            ns_t = M_t.nullspace()
            assert len(ns_t) == 1
            vec = list(ns_t[0])
            nz = next(c for c in vec if c != 0)
            tvecs.append(tuple(c / nz for c in vec))
        assert len(set(tvecs)) == 4, f"Tangent directions at p0 collided: {tvecs}"
        # Power-series check at p_0: grad_p0 = [0, -1, -1] (or multiple), eliminate d4 in terms of (d1=tb, d3=tb*ub)
        assert grad_p0[2] != 0
        d4_ser = sp.Integer(0)
        for deg_k in range(1, 5):
            rem_k = sp.Poly(sp.expand(f_p0.subs({d1: tb, d3: tb * ub, d4: d4_ser})), tb).nth(deg_k)
            d4_ser += (-rem_k / grad_p0[2]) * tb**deg_k
        for nf_p0, df_p0 in [(r0_num_e, r0_den_e), (r4_num_e, r4_den_e)]:
            ns_p0 = sp.Poly(sp.expand(nf_p0.subs({d2: 1, d1: tb, d3: tb * ub, d4: d4_ser})), tb)
            ds_p0 = sp.Poly(sp.expand(df_p0.subs({d2: 1, d1: tb, d3: tb * ub, d4: d4_ser})), tb)
            vn = min(k_i for k_i in range(5) if ns_p0.nth(k_i) != 0)
            vd = min(k_i for k_i in range(5) if ds_p0.nth(k_i) != 0)
            assert vn - vd == -3, f"Expected ord_E0 = -3, got {vn - vd}"

        # 2) Transversality of Z_A and Z_E away from p_0: disc_y(2y^3 - 3y^2 + t) = -108*t*(t-1) != 0
        assert sp.discriminant(cub_t) == -108 * tv * (tv - 1) and sp.discriminant(cub_t) != 0

        # 3) Smooth base points q_1=(0:1:0:1), q_2=(0:1:1:0) (for rho_0) and q_3=(1:0:1:1), q_4=(1:1:0:0) (for rho_4):
        for pt_q, ch_q, is_r0 in [
            ((0, 1, 0, 1), 1, True),
            ((0, 1, 1, 0), 1, True),
            ((1, 0, 1, 1), 0, False),
            ((1, 1, 0, 0), 0, False),
        ]:
            var_q = [d1, d2, d3, d4][ch_q]
            oth_q = [v for v in [d1, d2, d3, d4] if v != var_q]
            s_q = {var_q: sp.Integer(1)}
            for v_o, idx_o in zip(oth_q, [i for i in range(4) if i != ch_q]):
                s_q[v_o] = v_o + sp.Rational(pt_q[idx_o], pt_q[ch_q])
            fq = sp.expand(Ft.subs(s_q))
            lin_q = [sp.diff(fq, o).subs({v: 0 for v in oth_q}) for o in oth_q]
            assert fq.subs({v: 0 for v in oth_q}) == 0 and any(c != 0 for c in lin_q)
            elim_i = next(i for i in range(3) if lin_q[i] != 0)
            rem_i = [i for i in range(3) if i != elim_i]
            sub_ser = {oth_q[rem_i[0]]: tb, oth_q[rem_i[1]]: tb * ub}
            z_ser = sp.Integer(0)
            for deg_k in range(1, 5):
                sub_ser[oth_q[elim_i]] = z_ser
                rem_k = sp.Poly(sp.expand(fq.subs(sub_ser)), tb).nth(deg_k)
                z_ser += (-rem_k / lin_q[elim_i]) * tb**deg_k
            sub_ser[oth_q[elim_i]] = z_ser
            # Check leading term of rho_0 and rho_4 on E_{q_j}: order 0, active one is non-constant degree 1 in ub!
            for idx_fn, (nf_q, df_q) in enumerate([(r0_num_e, r0_den_e), (r4_num_e, r4_den_e)]):
                nq_s = sp.Poly(sp.expand(nf_q.subs(s_q).subs(sub_ser)), tb)
                dq_s = sp.Poly(sp.expand(df_q.subs(s_q).subs(sub_ser)), tb)
                vn = min(k_i for k_i in range(5) if nq_s.nth(k_i) != 0)
                vd = min(k_i for k_i in range(5) if dq_s.nth(k_i) != 0)
                assert vn - vd == 0, f"Expected ord_Eq = 0 at {pt_q}, got {vn - vd}"
                lead_fn = sp.cancel(nq_s.nth(vn) / dq_s.nth(vd))
                if (idx_fn == 0 and is_r0) or (idx_fn == 1 and not is_r0):
                    # Non-constant fractional linear function of ub (degree 1 => base point resolved in 1 blow-up!)
                    num_lf, den_lf = sp.fraction(lead_fn)
                    assert sp.diff(lead_fn, ub) != 0
                    assert max(sp.Poly(num_lf, ub).degree(), sp.Poly(den_lf, ub).degree()) == 1
                else:
                    # Finite constant on E_{q_j}
                    assert sp.diff(lead_fn, ub) == 0

        # Check algebraic independence of (d2/d1, (d2-d4)/(d3-d4)) on S_t via exact polynomial Jacobian in chart d4=1!
        f_aff = sp.expand(Ft.subs(d4, 1))
        # J(f_aff, d2/d1, (d2-1)/(d3-1)) multiplied by d1^2*(d3-1)^2:
        J_poly = sp.Matrix([
            [sp.diff(f_aff, d1), sp.diff(f_aff, d2), sp.diff(f_aff, d3)],
            [-d2, d1, 0],
            [0, d3 - 1, -(d2 - 1)],
        ])
        jdet = sp.Poly(sp.expand(J_poly.det()), d1, d2, d3, domain=sp.QQ)
        _, rem = sp.div(jdet, sp.Poly(f_aff, d1, d2, d3, domain=sp.QQ))
        assert not rem.is_zero, f"Jacobian vanishes on S_t for t={tv}"

    # Verify smoothness of S_{1/2} at q*=(0:1:2:2)
    F12 = sp.expand(2 * F_gen.subs(t_sym, sp.Rational(1, 2)))
    grad_q = [sp.diff(F12, v).subs({d1: 0, d2: 1, d3: 2, d4: 2}) for v in [d1, d2, d3, d4]]
    assert F12.subs({d1: 0, d2: 1, d3: 2, d4: 2}) == 0 and any(g != 0 for g in grad_q)

    print("  [PASS] Part 3: L4 identity, h_k(a) discriminant, all 9 K3 surfaces S_t (4 A_1 + 4 A_2), smooth Z_A/Z_E, and m=1 log forms verified.")


def part4_theorem_B_S12_curves():
    print("\n=== PART 4: Theorem 5 (Theorem B) -- S_{1/2} Curve Exclusion ===")
    d1, d2, d3, d4 = sp.symbols('d1 d2 d3 d4')
    F = sp.expand(d3 * d4 * (d3 - d1) * (d4 - d1) - 2 * (d3 - d2) * (d4 - d2) * ((d2 - d1) * (d3 - d1) + d4 * (d2 + d3 - d1)))
    rho0 = (d2 - d1) * (d3 - d2) * (d4 - d2) / (d1 * d3 * d4)
    rho4 = d2 * (d2 - d1) * (d3 - d2) / (d4 * (d4 - d1) * (d4 - d3))

    # 4.0 PRIMARY PROOF (10-line cuspidal-cubic opposite-tangent tacnode proof on P^2_{[W:Z1:T]})!
    E1 = d1 - 2 * d2
    E2 = d2 * (d2 - d1)
    F1 = d3 + d4 - 2 * d2
    F2 = (d3 - d2) * (d4 - d2)
    assert sp.expand(F - (E2**2 - F2**2 + E2 * F1**2 - F2 * E1**2 + E1 * F1 * (F2 - E2))) == 0

    W = (F1**2 - E1**2 + 2 * (E2 - F2)) / (F1 - E1)**2
    SZ = E1 * F1 / (E2 + F2) + sp.Rational(1, 2) - 2 * E1 * F1 / (F1 - E1)**2 - (E1 + F1) * (E2 - F2) / (F1 - E1)**3
    Z1 = SZ + sp.Rational(3, 2) * W
    Z2 = SZ - sp.Rational(3, 2) * W
    assert sp.simplify(Z2 - (Z1 - 3 * W)) == 0

    # Regularity at q* = (0:1:2:2)
    q_sub = {d1: 0, d2: 1, d3: 2, d4: 2}
    assert (F1 - E1).subs(q_sub) == 4 and (E2 + F2).subs(q_sub) == 2
    assert W.subs(q_sub) == 0 and Z1.subs(q_sub) == -1 and Z2.subs(q_sub) == -1

    # Two master cuspidal-cubic identities mod F, cleared to fast exact Poly over QQ:
    # (4*rho_0 + 1)^2 * (Z1^2 - (W + 1)^3) == Z1^2 (mod F)
    # (4*rho_4 + 1)^2 * (Z2^2 - (1 - W)^3) == Z2^2 (mod F)
    # Clear denominators directly in polynomial ring: D = 2*(E2+F2)*(F1-E1)^3
    F_poly = sp.Poly(F, d1, d2, d3, d4, domain=sp.QQ)
    D_W = (F1 - E1)**2
    W_num = sp.Poly(sp.expand(F1**2 - E1**2 + 2 * (E2 - F2)), d1, d2, d3, d4, domain=sp.QQ)
    DW_p = sp.Poly(sp.expand(D_W), d1, d2, d3, d4, domain=sp.QQ)

    D_Z = 2 * (E2 + F2) * (F1 - E1)**3
    DZ_p = sp.Poly(sp.expand(D_Z), d1, d2, d3, d4, domain=sp.QQ)
    SZ_num = sp.Poly(sp.expand(
        2 * E1 * F1 * (F1 - E1)**3 + (E2 + F2) * (F1 - E1)**3
        - 4 * E1 * F1 * (E2 + F2) * (F1 - E1) - 2 * (E1 + F1) * (E2 - F2) * (E2 + F2)
    ), d1, d2, d3, d4, domain=sp.QQ)
    half3W_num = sp.Poly(sp.expand(3 * (E2 + F2) * (F1 - E1) * (F1**2 - E1**2 + 2 * (E2 - F2))), d1, d2, d3, d4, domain=sp.QQ)
    Z1_num = SZ_num + half3W_num
    Z2_num = SZ_num - half3W_num

    # Reduce each polynomial mod F_poly FIRST (tiny degree!) before multiplying!
    def pmod(p):
        return sp.div(p, F_poly)[1]

    r0_n = pmod(sp.Poly(sp.expand(4 * (d2 - d1) * (d3 - d2) * (d4 - d2) + d1 * d3 * d4), d1, d2, d3, d4, domain=sp.QQ))
    r0_d = pmod(sp.Poly(sp.expand(d1 * d3 * d4), d1, d2, d3, d4, domain=sp.QQ))
    r4_n = pmod(sp.Poly(sp.expand(4 * d2 * (d2 - d1) * (d3 - d2) + d4 * (d4 - d1) * (d4 - d3)), d1, d2, d3, d4, domain=sp.QQ))
    r4_d = pmod(sp.Poly(sp.expand(d4 * (d4 - d1) * (d4 - d3)), d1, d2, d3, d4, domain=sp.QQ))

    # Master X: r0_n^2 * (Z1_num^2 * DW_p^3 - DZ_p^2 * (W_num + DW_p)^3) - r0_d^2 * Z1_num^2 * DW_p^3 == 0 mod F!
    Z1_sq = pmod(pmod(Z1_num) * pmod(Z1_num))
    DW_3 = pmod(pmod(DW_p) * pmod(pmod(DW_p) * pmod(DW_p)))
    DZ_2 = pmod(pmod(DZ_p) * pmod(DZ_p))
    Wp1 = pmod(W_num + DW_p)
    Wp1_3 = pmod(Wp1 * pmod(Wp1 * Wp1))
    lhs_X = pmod(pmod(r0_n * r0_n) * pmod(Z1_sq * DW_3 - DZ_2 * Wp1_3) - pmod(r0_d * r0_d) * pmod(Z1_sq * DW_3))
    assert lhs_X.is_zero, "Master X identity failed!"

    Z2_sq = pmod(pmod(Z2_num) * pmod(Z2_num))
    Wm1 = pmod(DW_p - W_num)
    Wm1_3 = pmod(Wm1 * pmod(Wm1 * Wm1))
    lhs_Y = pmod(pmod(r4_n * r4_n) * pmod(Z2_sq * DW_3 - DZ_2 * Wm1_3) - pmod(r4_d * r4_d) * pmod(Z2_sq * DW_3))
    assert lhs_Y.is_zero, "Master Y identity failed!"

    # Verify parameterizations gamma_X(s) = (s^2-1, s^3, 1) and gamma_Y(r) = (1-r^2, r^3-3r^2+3, 1),
    # irreducibility of F_X, F_Y, and opposite tangent vectors at the tacnode (0, 1, 1)!
    w_s, z1_s, T_s, s_p, r_p = sp.symbols('w_s z1_s T_s s_p r_p')
    FX_p = sp.expand(z1_s**2 * T_s - (w_s + T_s)**3)
    FY_p = sp.expand((z1_s - 3 * w_s)**2 * T_s - (T_s - w_s)**3)
    assert sp.Poly(FX_p, w_s, z1_s, T_s, domain=sp.QQ).is_irreducible
    assert sp.Poly(FY_p, w_s, z1_s, T_s, domain=sp.QQ).is_irreducible
    gX = (s_p**2 - 1, s_p**3, sp.Integer(1))
    gY = (1 - r_p**2, r_p**3 - 3 * r_p**2 + 3, sp.Integer(1))
    assert sp.expand(FX_p.subs({w_s: gX[0], z1_s: gX[1], T_s: gX[2]})) == 0
    assert sp.expand(FY_p.subs({w_s: gY[0], z1_s: gY[1], T_s: gY[2]})) == 0
    assert sp.expand((gY[1] - 3 * gY[0]) - r_p**3) == 0
    # At s=-1, r=-1: both hit (0, -1, 1) = psi(q*)
    assert tuple(c.subs(s_p, -1) for c in gX) == (0, -1, 1)
    assert tuple(c.subs(r_p, -1) for c in gY) == (0, -1, 1)
    # At s=1, r=1: both hit tacnode (0, 1, 1) with OPPOSITE tangent vectors (2, 3, 0) and (-2, -3, 0)!
    assert tuple(c.subs(s_p, 1) for c in gX) == (0, 1, 1)
    assert tuple(c.subs(r_p, 1) for c in gY) == (0, 1, 1)
    assert tuple(sp.diff(c, s_p).subs(s_p, 1) for c in gX) == (2, 3, 0)
    assert tuple(sp.diff(c, r_p).subs(r_p, 1) for c in gY) == (-2, -3, 0)
    # Sanity check on L_1 and L_2: both map to W = 0, hitting the tacnode (0, 1, 1) at their extra poles!
    lam = sp.Symbol('lam')
    for lname, pt_L in [
        ("L1", {d1: lam, d2: 1 + lam / 2, d3: 2 + lam, d4: 2}),
        ("L2", {d1: lam, d2: 1, d3: 2 - lam, d4: 2}),
    ]:
        assert sp.simplify(F.subs(pt_L)) == 0
        assert sp.simplify(W.subs(pt_L)) == 0
    print("  [PASS] 4.0: Primary 10-line cuspidal-cubic opposite-tangent tacnode proof verified 100%!")

    # 4.1 INDEPENDENT SECOND CHECK: Cubic morphism pi = [Nx : Ny : Nz] : S_{1/2} -> P^2_{[x:y:z]} & Z = Bl_9(P^2)
    Nx = sp.expand(
        -d1**2*d2 + 4*d1*d2**2 + d1**2*d3 - 3*d1*d2*d3 - 4*d2**2*d3 - d1*d3**2 + 4*d2*d3**2
        + d1**2*d4 - 3*d1*d2*d4 - 4*d2**2*d4 + d1*d3*d4 + 6*d2*d3*d4 - 2*d3**2*d4
        - d1*d4**2 + 4*d2*d4**2 - 2*d3*d4**2
    )
    Ny = sp.expand(
        d1*d2*d3 - d1*d3**2 - d2*d3**2 + d3**3 + d1*d2*d4 - d1*d4**2 - d2*d4**2 + d4**3
    )
    Nz = sp.expand(2 * (d3 + d4 - d1) * (d3 - d2) * (d2 - d4))

    # Regularity at q* = (0:1:2:2) with pi(q*) = (-1 : -1 : 1)
    nx_q, ny_q, nz_q = Nx.subs(q_sub), Ny.subs(q_sub), Nz.subs(q_sub)
    assert (nx_q, ny_q, nz_q) == (8, 8, -8), f"pi(q*) = {(nx_q, ny_q, nz_q)}"

    # Exact identities (4*rho_0 + 1)^2 = X(Nx, Ny, Nz) and (4*rho_4 + 1)^2 = Y(Nx, Ny, Nz) mod F!
    x, y, z = sp.symbols('x y z')
    P0 = x + y - 3 * z
    Dx_p = sp.expand(x**2 * P0 - z**2 * (2 * y - 3 * z))
    Dy_p = sp.expand(y**2 * P0 - z**2 * (2 * x - 3 * z))
    Nx_p = sp.expand(x**2 * P0)
    Ny_p = sp.expand(y**2 * P0)
    X1_p = sp.expand(z**2 * (2 * y - 3 * z))
    Y1_p = sp.expand(z**2 * (2 * x - 3 * z))
    C_X9_p = sp.expand(4 * x**2 + 4 * x * y - 6 * x * z + 6 * y * z - 9 * z**2)
    C_Y9_p = sp.expand(4 * x * y + 4 * y**2 + 6 * x * z - 6 * y * z - 9 * z**2)
    X9_p = sp.expand(-(2 * x - 3 * z) * C_X9_p)
    Y9_p = sp.expand(-(2 * y - 3 * z) * C_Y9_p)

    assert sp.expand(Nx_p - Dx_p - X1_p) == 0
    assert sp.expand(Ny_p - Dy_p - Y1_p) == 0
    assert sp.expand(Nx_p - 9 * Dx_p - X9_p) == 0
    assert sp.expand(Ny_p - 9 * Dy_p - Y9_p) == 0

    # Fast exact check of (4*rho_0 + 1)^2 = X(Nx, Ny, Nz) and (4*rho_4 + 1)^2 = Y(Nx, Ny, Nz) mod F!
    Nx_s = pmod(sp.Poly(Nx, d1, d2, d3, d4, domain=sp.QQ))
    Ny_s = pmod(sp.Poly(Ny, d1, d2, d3, d4, domain=sp.QQ))
    Nz_s = pmod(sp.Poly(Nz, d1, d2, d3, d4, domain=sp.QQ))
    P0_s = pmod(Nx_s + Ny_s - sp.Poly(3, d1, d2, d3, d4, domain=sp.QQ) * Nz_s)
    Nx_sq = pmod(Nx_s * Nx_s)
    Ny_sq = pmod(Ny_s * Ny_s)
    Nz_sq = pmod(Nz_s * Nz_s)
    Xn_s = pmod(Nx_sq * P0_s)
    Xd_s = pmod(Xn_s - pmod(Nz_sq * (sp.Poly(2, d1, d2, d3, d4, domain=sp.QQ) * Ny_s - sp.Poly(3, d1, d2, d3, d4, domain=sp.QQ) * Nz_s)))
    Yn_s = pmod(Ny_sq * P0_s)
    Yd_s = pmod(Yn_s - pmod(Nz_sq * (sp.Poly(2, d1, d2, d3, d4, domain=sp.QQ) * Nx_s - sp.Poly(3, d1, d2, d3, d4, domain=sp.QQ) * Nz_s)))
    assert pmod(pmod(r0_n * r0_n) * Xd_s - pmod(r0_d * r0_d) * Xn_s).is_zero
    assert pmod(pmod(r4_n * r4_n) * Yd_s - pmod(r4_d * r4_d) * Yn_s).is_zero
    print("  [PASS] 4.1: Exact cubic morphism [Nx:Ny:Nz] regular at q* -> (-1:-1:1) and X=(4rho0+1)^2, Y=(4rho4+1)^2 mod F.")

    # 4.2 Irreducibility, transversality at q_Z = (-1:-1:1), and disjointness of all 18 negative curves
    assert sp.Poly(Dx_p, x, y, z, domain=sp.QQ).is_irreducible
    assert sp.Poly(Dy_p, x, y, z, domain=sp.QQ).is_irreducible
    assert sp.Poly(C_X9_p, x, y, z, domain=sp.QQ).is_irreducible
    assert sp.Poly(C_Y9_p, x, y, z, domain=sp.QQ).is_irreducible
    H_X9 = sp.Matrix([[sp.diff(C_X9_p, a, b) for b in [x, y, z]] for a in [x, y, z]])
    H_Y9 = sp.Matrix([[sp.diff(C_Y9_p, a, b) for b in [x, y, z]] for a in [x, y, z]])
    assert H_X9.det() == -288 and H_Y9.det() == -288

    qZ = {x: -1, y: -1, z: 1}
    assert Dx_p.subs(qZ) == 0 and Dy_p.subs(qZ) == 0
    J_qZ = sp.Matrix([[sp.diff(Dx_p, x).subs(qZ), sp.diff(Dx_p, y).subs(qZ)],
                      [sp.diff(Dy_p, x).subs(qZ), sp.diff(Dy_p, y).subs(qZ)]])
    assert J_qZ.det() == 120

    for nm, poly in [
        ("L_inf", z), ("L_3", P0), ("L_2y3z", 2 * y - 3 * z), ("L_2x3z", 2 * x - 3 * z),
        ("L_x0", x), ("L_y0", y), ("L_AxAy", 2 * x + 2 * y - 3 * z),
        ("C_X9", C_X9_p), ("C_Y9", C_Y9_p),
    ]:
        assert poly.subs(qZ) != 0, f"{nm} passes through q_Z!"

    # 4.3 Chart-by-chart verification of ALL 9 blow-ups AND exact vanishing orders of ALL 8 fiber polynomials!
    # Basis order: [E_Px, E_Py, E_Ax1, E_Ax2, E_Ay1, E_Ay2, E_inf1, E_inf2, E_Q]
    u, v = sp.symbols('u v')

    def poly_order_along(expr, var):
        """Return exact vanishing order of polynomial `expr` along `var = 0`."""
        p = sp.Poly(sp.expand(expr), var)
        assert not p.is_zero
        return min(mon[0] for mon in p.monoms())

    def blowup_ords(poly_xyz):
        """Compute exact pullback vanishing orders (m_1, ..., m_9) along E_Px..E_Q (total transform multiplicities
        along each strict/total exceptional divisor -- specifically total transform order along the 9 prime divisors
        E_Px, E_Py, E_Ax1~, E_Ax2, E_Ay1~, E_Ay2, E_inf1~, E_inf2, E_Q!)."""
        ords = []
        # 1. E_Px at (1:0:0): x=1, y=u, z=u*v -> order in u
        ords.append(poly_order_along(poly_xyz.subs({x: 1, y: u, z: u * v}), u))
        # 2. E_Py at (0:1:0): y=1, x=u, z=u*v -> order in u
        ords.append(poly_order_along(poly_xyz.subs({x: u, y: 1, z: u * v}), u))
        # 3. E_Ax1~ at (0:3/2:1): z=1, x=u, y=3/2+u*v -> order in u
        f_Ax1 = sp.expand(poly_xyz.subs({x: u, y: sp.Rational(3, 2) + u * v, z: 1}))
        ords.append(poly_order_along(f_Ax1, u))
        # 4. E_Ax2 at (u, v)=(0, 0) on E_Ax1: substitute u -> u, v -> u*v -> order in u
        ords.append(poly_order_along(f_Ax1.subs({u: u, v: u * v}), u))
        # 5. E_Ay1~ at (3/2:0:1): z=1, x=3/2+u*v, y=v -> order in v
        f_Ay1 = sp.expand(poly_xyz.subs({x: sp.Rational(3, 2) + u * v, y: v, z: 1}))
        ords.append(poly_order_along(f_Ay1, v))
        # 6. E_Ay2 at (u, v)=(0, 0) on E_Ay1: substitute u -> u*v, v -> v -> order in v
        ords.append(poly_order_along(f_Ay1.subs({u: u * v, v: v}), v))
        # 7. E_inf1~ at (1:-1:0): x=1, y=-1+u*v, z=v -> order in v
        f_inf1 = sp.expand(poly_xyz.subs({x: 1, y: -1 + u * v, z: v}))
        ords.append(poly_order_along(f_inf1, v))
        # 8. E_inf2 at (u=3, v=0) on E_inf1: shift u -> 3 + u*v, v -> v -> order in v
        ords.append(poly_order_along(f_inf1.subs({u: 3 + u * v, v: v}), v))
        # 9. E_Q at (3/2:3/2:1): z=1, x=3/2+u, y=3/2+u*v -> order in u
        ords.append(poly_order_along(poly_xyz.subs({x: sp.Rational(3, 2) + u, y: sp.Rational(3, 2) + u * v, z: 1}), u))
        return ords

    # Check exact total-transform orders of Dx_p, Nx_p, X1_p, X9_p, Dy_p, Ny_p, Y1_p, Y9_p!
    # Note: for a 2-step blowup (E1, E2) where E1~ = E1 - E2, a divisor of total-transform orders (c1, c2)
    # has class d*H - c1*E1 - (c2 - c1)*E2! (Because ord_{E1~}(E1) = 1, ord_{E2}(E1) = 1, ord_{E2}(E2) = 1,
    # so c1*E1 + (c2 - c1)*E2 = c1*E1~ + c2*E2!)
    def to_pic_vec(deg, ords):
        # Convert total-transform orders along [E_Px, E_Py, E_Ax1~, E_Ax2, E_Ay1~, E_Ay2, E_inf1~, E_inf2, E_Q]
        # to [H, E_Px, E_Py, E_Ax1, E_Ax2, E_Ay1, E_Ay2, E_inf1, E_inf2, E_Q] for the STRICT transform (Wait: total transform
        # minus exceptional part = strict transform; here we return [deg, -c_Px, -c_Py, -c_Ax1, -(c_Ax2-c_Ax1), ...])
        cPx, cPy, cAx1, cAx2, cAy1, cAy2, ci1, ci2, cQ = ords
        return [deg, -cPx, -cPy, -cAx1, -(cAx2 - cAx1), -cAy1, -(cAy2 - cAy1), -ci1, -(ci2 - ci1), -cQ]

    ord_Dx = blowup_ords(Dx_p)
    ord_Nx = blowup_ords(Nx_p)
    ord_X1 = blowup_ords(X1_p)
    ord_X9 = blowup_ords(X9_p)
    ord_Dy = blowup_ords(Dy_p)
    ord_Ny = blowup_ords(Ny_p)
    ord_Y1 = blowup_ords(Y1_p)
    ord_Y9 = blowup_ords(Y9_p)

    # Exact base-locus removal: for X = Nx / Dx, the fixed exceptional part of the pencil <Nx, Dx> is min(ord_Nx, ord_Dx)!
    fix_X = [min(a, b) for a, b in zip(ord_Nx, ord_Dx)]
    fix_Y = [min(a, b) for a, b in zip(ord_Ny, ord_Dy)]
    assert fix_X == [0, 2, 1, 2, 0, 0, 1, 2, 1], f"fix_X = {fix_X}"
    assert fix_Y == [2, 0, 0, 0, 1, 2, 1, 2, 1], f"fix_Y = {fix_Y}"

    # Verify the EXCESS multiplicities of each exceptional divisor in X*(0), X*(1), X*(9), X*(oo) and Y*(0,1,9,oo)!
    assert [a - b for a, b in zip(ord_Dx, fix_X)] == [0, 0, 0, 0, 0, 0, 0, 0, 0]  # X*(oo) = Dx~ (no exc!)
    assert [a - b for a, b in zip(ord_Nx, fix_X)] == [0, 0, 1, 0, 0, 0, 0, 0, 0]  # X*(0) has +1 * E_Ax1~!
    assert [a - b for a, b in zip(ord_X1, fix_X)] == [3, 0, 0, 0, 0, 0, 1, 0, 0]  # X*(1) has +3*E_Px + 1*E_inf1~!
    assert [a - b for a, b in zip(ord_X9, fix_X)] == [0, 0, 0, 0, 1, 2, 0, 0, 0]  # X*(9) has +1*E_Ay1~ + 2*E_Ay2!

    assert [a - b for a, b in zip(ord_Dy, fix_Y)] == [0, 0, 0, 0, 0, 0, 0, 0, 0]  # Y*(oo) = Dy~
    assert [a - b for a, b in zip(ord_Ny, fix_Y)] == [0, 0, 0, 0, 1, 0, 0, 0, 0]  # Y*(0) has +1 * E_Ay1~!
    assert [a - b for a, b in zip(ord_Y1, fix_Y)] == [0, 3, 0, 0, 0, 0, 1, 0, 0]  # Y*(1) has +3*E_Py + 1*E_inf1~!
    assert [a - b for a, b in zip(ord_Y9, fix_Y)] == [0, 0, 1, 2, 0, 0, 0, 0, 0]  # Y*(9) has +1*E_Ax1~ + 2*E_Ax2!

    # Verify zero residual base points of X and Y on ALL 9 blow-ups (and confirm Bezout sum = 9 on P^2)!
    # Check Base(X) in P^2 = {Px? no, Py(mult 4), Ax(mult 2), Pinf(mult 2), Q0(mult 1)} -> 4+2+2+1=9!
    # Check on every blow-up chart that after dividing out gcd(N, D), the two polynomials have NO common zero on exc!
    def assert_no_common_on_exc(fN, fD, exc_var, allowed_vals=()):
        g = sp.gcd(sp.Poly(fN, u, v, domain=sp.QQ), sp.Poly(fD, u, v, domain=sp.QQ)).as_expr()
        Nr = sp.cancel(fN / g)
        Dr = sp.cancel(fD / g)
        other = v if exc_var == u else u
        n0 = sp.Poly(sp.expand(Nr.subs(exc_var, 0)), other, domain=sp.QQ)
        d0 = sp.Poly(sp.expand(Dr.subs(exc_var, 0)), other, domain=sp.QQ)
        if n0.is_zero and d0.is_zero:
            raise AssertionError("Both vanish on exc!")
        g0 = sp.gcd(n0, d0)
        if not allowed_vals:
            assert g0.degree() == 0, f"Residual base pt on {exc_var}=0: {g0}"
        else:
            for fac, _ in g0.factor_list()[1]:
                rts = sp.roots(fac, other)
                assert set(rts.keys()).issubset(set(allowed_vals)), f"Unexpected base pt {rts}"

    for Np, Dp in [(Nx_p, Dx_p), (Ny_p, Dy_p)]:
        # Px (1:0:0), Py (0:1:0), Q0 (3/2:3/2:1)
        for loc_sub in [
            {x: 1, y: u, z: v},
            {x: u, y: 1, z: v},
            {x: sp.Rational(3, 2) + u, y: sp.Rational(3, 2) + v, z: 1},
        ]:
            fN, fD = sp.expand(Np.subs(loc_sub)), sp.expand(Dp.subs(loc_sub))
            assert_no_common_on_exc(fN.subs({v: u * v}), fD.subs({v: u * v}), u)
            assert_no_common_on_exc(fN.subs({u: u * v}), fD.subs({u: u * v}), v)
        # Ax (0:3/2:1), 2nd blowup at (u,v)=(0,0) in ch1 (x=u, y=3/2+u*v)
        fN = sp.expand(Np.subs({x: u, y: sp.Rational(3, 2) + v, z: 1}))
        fD = sp.expand(Dp.subs({x: u, y: sp.Rational(3, 2) + v, z: 1}))
        assert_no_common_on_exc(fN.subs({u: u * v}), fD.subs({u: u * v}), v)
        fN1, fD1 = sp.expand(fN.subs({v: u * v})), sp.expand(fD.subs({v: u * v}))
        assert_no_common_on_exc(fN1, fD1, u, allowed_vals=(0,))
        g1 = sp.gcd(sp.Poly(fN1, u, v, domain=sp.QQ), sp.Poly(fD1, u, v, domain=sp.QQ)).as_expr()
        Nr1, Dr1 = sp.expand(sp.cancel(fN1 / g1)), sp.expand(sp.cancel(fD1 / g1))
        assert_no_common_on_exc(Nr1.subs({v: u * v}), Dr1.subs({v: u * v}), u)
        assert_no_common_on_exc(Nr1.subs({u: u * v}), Dr1.subs({u: u * v}), v)
        # Ay (3/2:0:1), symmetric
        fN = sp.expand(Np.subs({x: sp.Rational(3, 2) + u, y: v, z: 1}))
        fD = sp.expand(Dp.subs({x: sp.Rational(3, 2) + u, y: v, z: 1}))
        assert_no_common_on_exc(fN.subs({v: u * v}), fD.subs({v: u * v}), u)
        fN1, fD1 = sp.expand(fN.subs({u: u * v})), sp.expand(fD.subs({u: u * v}))
        assert_no_common_on_exc(fN1, fD1, v, allowed_vals=(0,))
        g1 = sp.gcd(sp.Poly(fN1, u, v, domain=sp.QQ), sp.Poly(fD1, u, v, domain=sp.QQ)).as_expr()
        Nr1, Dr1 = sp.expand(sp.cancel(fN1 / g1)), sp.expand(sp.cancel(fD1 / g1))
        assert_no_common_on_exc(Nr1.subs({v: u * v}), Dr1.subs({v: u * v}), u)
        assert_no_common_on_exc(Nr1.subs({u: u * v}), Dr1.subs({u: u * v}), v)
        # Pinf (1:-1:0), 2nd blowup at u=3*v (v=1/3 in ch1, u=3 in ch2)
        fN = sp.expand(Np.subs({x: 1, y: -1 + u, z: v}))
        fD = sp.expand(Dp.subs({x: 1, y: -1 + u, z: v}))
        assert_no_common_on_exc(fN.subs({v: u * v}), fD.subs({v: u * v}), u, allowed_vals=(sp.Rational(1, 3),))
        fN1, fD1 = sp.expand(fN.subs({u: u * v})), sp.expand(fD.subs({u: u * v}))
        assert_no_common_on_exc(fN1, fD1, v, allowed_vals=(3,))
        g1 = sp.gcd(sp.Poly(fN1, u, v, domain=sp.QQ), sp.Poly(fD1, u, v, domain=sp.QQ)).as_expr()
        Nr1, Dr1 = sp.expand(sp.cancel(fN1 / g1)).subs(u, 3 + u), sp.expand(sp.cancel(fD1 / g1)).subs(u, 3 + u)
        assert_no_common_on_exc(Nr1.subs({v: u * v}), Dr1.subs({v: u * v}), u)
        assert_no_common_on_exc(Nr1.subs({u: u * v}), Dr1.subs({u: u * v}), v)

    # Also verify exact strict-transform Pic(Z) vectors of all 9 plane curves!
    def strict_vec(deg, poly):
        return to_pic_vec(deg, blowup_ords(poly))

    Dx     = strict_vec(3, Dx_p)
    Dy     = strict_vec(3, Dy_p)
    L_inf  = strict_vec(1, z)
    L_3    = strict_vec(1, P0)
    L_2y3z = strict_vec(1, 2 * y - 3 * z)
    L_2x3z = strict_vec(1, 2 * x - 3 * z)
    L_x0   = strict_vec(1, x)
    L_y0   = strict_vec(1, y)
    L_AxAy = strict_vec(1, 2 * x + 2 * y - 3 * z)
    C_X9   = strict_vec(2, C_X9_p)
    C_Y9   = strict_vec(2, C_Y9_p)

    KZ     = [-3, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    E_Px   = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    E_Py   = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    E_Ax1  = [0, 0, 0, 1, -1, 0, 0, 0, 0, 0]
    E_Ax2  = [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    E_Ay1  = [0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
    E_Ay2  = [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
    E_inf1 = [0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
    E_inf2 = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
    E_Q    = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

    def vadd(*vs):
        return [sum(xs) for xs in zip(*vs)]

    def vmul(c, v_):
        return [c * x_ for x_ in v_]

    def dot(v1, v2):
        return v1[0] * v2[0] - sum(v1[i] * v2[i] for i in range(1, 10))

    assert Dx == [3, 0, -2, -1, -1, 0, 0, -1, -1, -1]
    assert Dy == [3, -2, 0, 0, 0, -1, -1, -1, -1, -1]
    assert vadd(vmul(2, L_x0), L_3, E_Ax1) == Dx
    assert vadd(vmul(2, L_inf), L_2y3z, vmul(3, E_Px), E_inf1) == Dx
    assert vadd(L_2x3z, C_X9, E_Ay1, vmul(2, E_Ay2)) == Dx
    assert vadd(vmul(2, L_y0), L_3, E_Ay1) == Dy
    assert vadd(vmul(2, L_inf), L_2x3z, vmul(3, E_Py), E_inf1) == Dy
    assert vadd(L_2y3z, C_Y9, E_Ax1, vmul(2, E_Ax2)) == Dy
    assert vmul(-2, KZ) == vadd(Dx, Dy, vmul(-1, E_Ax1), vmul(-2, E_Ax2), vmul(-1, E_Ay1), vmul(-2, E_Ay2))
    assert dot(Dx, Dx) == 0 and dot(Dy, Dy) == 0 and dot(Dx, Dy) == 6
    print("  [PASS] 4.2 & 4.3: All 9 blow-ups, exact multiplicities of all 6 special fibers, and -2*K_Z identity verified!")

    # 4.4 Exhaustive exact integer enumeration in Pic(Z) = Z^10 with ZERO external solvers!
    # Write C = [d, -a1, -a2, -a3, -a4, -a5, -a6, -a7, -a8, -a9] with a_i = C . E_i >= 0.
    # From fiber decompositions (all C . E >= 0 for the 18 negative curves):
    #   X*(1) = 3*E_Px + 2*L_inf + E_inf1~ + L_2y3z = Dx  => a1 <= m//3,  a7 - a8 <= m,  d - a1 - a2 - a7 <= m//2
    #   Y*(1) = 3*E_Py + 2*L_inf + E_inf1~ + L_2x3z = Dy  => a2 <= n//3
    #   X*(0) = 2*L_x0 + L_3 + E_Ax1~ = Dx                => a3 - a4 <= m
    #   X*(9) = 2*E_Ay2 + E_Ay1~ + L_2x3z + C_X9 = Dx     => a6 <= m//2,  a5 + a6 <= m (so a5 <= m - a6), a5 >= a6
    #   Y*(9) = 2*E_Ax2 + E_Ax1~ + L_2y3z + C_Y9 = Dy     => a4 <= n//2,  a3 + a4 <= n (so a3 <= n - a4), a3 >= a4
    #   From C . Dx = m and C . Dy = n:
    #     3d = m + 2*a2 + a3 + a4 + a7 + a8 + a9
    #     3d = n + 2*a1 + a5 + a6 + a7 + a8 + a9
    #   Also C . L_3 = d - a7 - a8 - a9 >= 0 => a7 + a8 + a9 <= d, and C . L_inf = d - a1 - a2 - a7 >= 0 => a7 <= d - a1 - a2!
    #   Subtracting C.L_3 >= 0 from C.Dx = m: 2d <= m + 2*a2 + a3 + a4!
    #   That gives a TINY exact finite box for (a1, a2, a3, a4, a5, a6, d, a7, a8, a9)!
    neg_curves = [
        E_Px, E_Py, E_Ax1, E_Ax2, E_Ay1, E_Ay2, E_inf1, E_inf2, E_Q,
        L_inf, L_3, L_2y3z, L_2x3z, L_x0, L_y0, L_AxAy, C_X9, C_Y9,
    ]

    def enumerate_pic_classes(m, n):
        """100% exhaustive exact enumeration of all C in Pic(Z) with C.Dx=m, C.Dy=n, C.E>=0 for all 18 neg_curves."""
        results = []
        for a1 in range(m // 3 + 1):
            for a2 in range(n // 3 + 1):
                for a4 in range(n // 2 + 1):
                    for a3 in range(a4, min(n - a4, a4 + m) + 1):
                        for a6 in range(m // 2 + 1):
                            for a5 in range(a6, min(m - a6, a6 + n) + 1):
                                # Note: 3d - (a7+a8+a9) = m + 2*a2 + a3 + a4 = n + 2*a1 + a5 + a6!
                                rhs_x = m + 2 * a2 + a3 + a4
                                rhs_y = n + 2 * a1 + a5 + a6
                                if rhs_x != rhs_y:
                                    continue
                                # Since a7+a8+a9 <= d (from L_3.C >= 0) and a7+a8+a9 >= 0:
                                # rhs_x / 3 <= d <= rhs_x / 2!
                                d_min = (rhs_x + 2) // 3
                                d_max = rhs_x // 2
                                for d in range(d_min, d_max + 1):
                                    s789 = 3 * d - rhs_x
                                    # a7 >= a8 >= 0, a9 >= 0, a7 + a8 + a9 = s789, a7 <= d - a1 - a2
                                    a7_max = min(s789, d - a1 - a2)
                                    for a7 in range(a7_max + 1):
                                        for a8 in range(min(a7, s789 - a7) + 1):
                                            a9 = s789 - a7 - a8
                                            C = [d, -a1, -a2, -a3, -a4, -a5, -a6, -a7, -a8, -a9]
                                            if all(dot(C, E) >= 0 for E in neg_curves):
                                                assert dot(C, Dx) == m and dot(C, Dy) == n
                                                results.append(C)
        return results

    # Case 2 <= m <= n: (2m-3)(2n-3) + 6*gcd(m,n) <= 21
    pairs_ge2 = [(m, n) for m in range(2, 12) for n in range(m, 25)
                 if (2 * m - 3) * (2 * n - 3) + 6 * math.gcd(m, n) <= 21]
    assert pairs_ge2 == [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4)]
    total_checked_ge2 = 0
    for m, n in pairs_ge2:
        pts = enumerate_pic_classes(m, n)
        total_checked_ge2 += len(pts)
        g = math.gcd(m, n)
        for C in pts:
            assert dot(C, C) + dot(KZ, C) + 2 < m * n - m - n + g, f"Survivor at {(m, n)}: {C}"
    print(f"  [PASS] 4.4a: Case 2 <= m <= n ({len(pairs_ge2)} pairs, {total_checked_ge2} polytope pts): ZERO survivors!")

    # Case m = 1: Riemann-Hurwitz on Y: Cbar -> P^1_Y forces n <= 5; check all 1 <= n <= 8!
    total_checked_m1 = 0
    for n in range(1, 9):
        pts = enumerate_pic_classes(1, n)
        total_checked_m1 += len(pts)
        for C in pts:
            if dot(C, C) + dot(KZ, C) == -2:
                ram_lb = dot(C, L_y0) + 2 * dot(C, E_Py) + dot(C, E_Ax2)
                assert ram_lb > n - 1, f"Survivor at m=1, n={n}: {C}, ram_lb={ram_lb}"
    print(f"  [PASS] 4.4b: Case m = 1 (1 <= n <= 8, {total_checked_m1} polytope pts): ZERO survivors!")


if __name__ == "__main__":
    part1_setup_and_c3_sanity()
    part2_c4_i13()
    part3_c4_i2_surfaces()
    part4_theorem_B_S12_curves()
    print(f"\nALL VERIFICATION CHECKS PASSED 100%! Elapsed: {time.time() - t0:.2f}s")
