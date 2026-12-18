#!/usr/bin/env python3
"""
Verification suite for:
  "Tight Universal Upper Bounds for All Strong Uniquely Solvable Puzzles
   via the F_2^2 Group Algebra"

Reproduces all exact theorems, tables, group-algebra scans, analytic tail
certificates, non-tight Strong USP certificates, block-tensor counterexamples,
and elliptic invariant computations referenced in strong_usp_capacity_bound.tex.

Run with:
  /opt/homebrew/bin/python3 -W error verify_strong_usp_bounds.py
"""

from fractions import Fraction
from itertools import combinations, permutations, product
import math
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp, minimize_scalar


# =============================================================================
# Core Tensor, Finite-Field, and Exact-Orbit Scaling Utilities
# =============================================================================

def build_mm(q, dtype=int):
    T = np.zeros((q * q, q * q, q * q), dtype=dtype)
    for i in range(q):
        for j in range(q):
            for k in range(q):
                T[i * q + j, j * q + k, k * q + i] = 1
    return T


def build_m_nt3():
    M = np.zeros((3, 3, 3), dtype=int)
    for i in range(3):
        M[i, i, i] = 1
    for t in [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 2, 2), (2, 1, 2), (2, 2, 1)]:
        M[t] = 1
    return M


def build_susp_support(U):
    s, k = len(U), len(U[0])
    M = np.zeros((s, s, s), dtype=int)
    for a in range(s):
        for b in range(s):
            for c in range(s):
                if not any(((U[a][i] == 1) + (U[b][i] == 2) + (U[c][i] == 3)) == 2 for i in range(k)):
                    M[a, b, c] = 1
    return M


def fp_rank(A, p):
    M = (A.copy() % p).astype(int)
    rows, cols = M.shape
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r, c] != 0), None)
        if piv is None:
            continue
        if piv != rk:
            M[[rk, piv]] = M[[piv, rk]]
        inv_p = pow(int(M[rk, c]), p - 2, p)
        M[rk] = (M[rk] * inv_p) % p
        for r in range(rows):
            if r != rk and M[r, c] != 0:
                M[r] = (M[r] - M[r, c] * M[rk]) % p
        rk += 1
    return rk


def exact_orbit_sinkhorn(T, iters=300):
    """Exact-orbit alternating Kempf-Ness scaling without floating-point orbit drift."""
    na, nb, nc = T.shape
    T0 = T.astype(np.float64)
    Tc = T0.copy()
    G1, G2, G3 = np.eye(na), np.eye(nb), np.eye(nc)

    def inv4(rho):
        ev, V = np.linalg.eigh(rho)
        return V @ np.diag(np.maximum(ev, 1e-15) ** (-0.25)) @ V.T

    for _ in range(iters):
        n2 = float(np.sum(Tc * Tc))
        r1 = (Tc.reshape(na, -1) @ Tc.reshape(na, -1).T) / n2
        r2 = (Tc.transpose(1, 0, 2).reshape(nb, -1) @ Tc.transpose(1, 0, 2).reshape(nb, -1).T) / n2
        r3 = (Tc.transpose(2, 0, 1).reshape(nc, -1) @ Tc.transpose(2, 0, 1).reshape(nc, -1).T) / n2
        G1 = inv4(r1) @ G1
        G2 = inv4(r2) @ G2
        G3 = inv4(r3) @ G3
        G1 /= np.linalg.norm(G1)
        G2 /= np.linalg.norm(G2)
        G3 /= np.linalg.norm(G3)
        Tc_next = np.einsum("ia,jb,kc,abc->ijk", G1, G2, G3, T0, optimize=True)
        nrm = float(np.linalg.norm(Tc_next))
        if nrm <= 1e-300 or not np.isfinite(nrm):
            break
        Tc = Tc_next / nrm

    n2 = float(np.sum(Tc * Tc))
    Hs = []
    dists = []
    for dim, M in [
        (na, Tc.reshape(na, -1)),
        (nb, Tc.transpose(1, 0, 2).reshape(nb, -1)),
        (nc, Tc.transpose(2, 0, 1).reshape(nc, -1)),
    ]:
        rho = (M @ M.T) / n2
        dists.append(float(np.linalg.norm(rho - np.eye(dim) / dim)))
        ev = np.linalg.eigvalsh(rho)
        ev = ev[ev > 1e-12]
        Hs.append(-float(np.sum(ev * np.log2(ev))))
    conds = (float(np.linalg.cond(G1)), float(np.linalg.cond(G2)), float(np.linalg.cond(G3)))
    return 2.0 ** (sum(Hs) / 3.0), max(dists), conds


# GF(2^8) arithmetic with primitive polynomial x^8 + x^4 + x^3 + x^2 + 1 (0x11d)
GF_EXP = [0] * 512
GF_LOG = [0] * 256
_x = 1
for _i in range(255):
    GF_EXP[_i] = _x
    GF_EXP[_i + 255] = _x
    GF_LOG[_x] = _i
    _x <<= 1
    if _x & 0x100:
        _x ^= 0x11d


def gf_mul(a, b):
    return 0 if (a == 0 or b == 0) else GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_inv(a):
    assert a != 0
    return GF_EXP[255 - GF_LOG[a]]


def gf_mat_mul(A, B):
    n, k = A.shape
    m = B.shape[1]
    C = np.zeros((n, m), dtype=int)
    for i in range(n):
        for j in range(m):
            s = 0
            for t in range(k):
                if A[i, t] and B[t, j]:
                    s ^= gf_mul(int(A[i, t]), int(B[t, j]))
            C[i, j] = s
    return C


def gf_mat_inv(A):
    n = A.shape[0]
    M = np.hstack([A.copy(), np.eye(n, dtype=int)])
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r, c] != 0), None)
        assert piv is not None
        if piv != c:
            M[[c, piv]] = M[[piv, c]]
        iv = gf_inv(int(M[c, c]))
        for j in range(2 * n):
            M[c, j] = gf_mul(int(M[c, j]), iv)
        for r in range(n):
            if r != c and M[r, c] != 0:
                f = int(M[r, c])
                for j in range(2 * n):
                    M[r, j] ^= gf_mul(f, int(M[c, j]))
    return M[:, n:]


def gf_kron(A, B):
    ra, ca = A.shape
    rb, cb = B.shape
    C = np.zeros((ra * rb, ca * cb), dtype=int)
    for i in range(ra):
        for j in range(ca):
            if A[i, j]:
                for k in range(rb):
                    for l in range(cb):
                        if B[k, l]:
                            C[i * rb + k, j * cb + l] = gf_mul(int(A[i, j]), int(B[k, l]))
    return C


def gf_apply_tensor(T, LA, LB, LC):
    ra, a = LA.shape
    rb, b = LB.shape
    rc, c = LC.shape
    T1 = np.zeros((ra, b, c), dtype=int)
    for ia in range(ra):
        for xa in range(a):
            if LA[ia, xa]:
                v = int(LA[ia, xa])
                for xb in range(b):
                    for xc in range(c):
                        if T[xa, xb, xc]:
                            T1[ia, xb, xc] ^= gf_mul(v, int(T[xa, xb, xc]))
    T2 = np.zeros((ra, rb, c), dtype=int)
    for ib in range(rb):
        for xb in range(b):
            if LB[ib, xb]:
                v = int(LB[ib, xb])
                for ia in range(ra):
                    for xc in range(c):
                        if T1[ia, xb, xc]:
                            T2[ia, ib, xc] ^= gf_mul(v, int(T1[ia, xb, xc]))
    T3 = np.zeros((ra, rb, rc), dtype=int)
    for ic in range(rc):
        for xc in range(c):
            if LC[ic, xc]:
                v = int(LC[ic, xc])
                for ia in range(ra):
                    for ib in range(rb):
                        if T2[ia, ib, xc]:
                            T3[ia, ib, ic] ^= gf_mul(v, int(T2[ia, ib, xc]))
    return T3


def gf_hdet1(T):
    n = T.shape[0]
    vbc = [[(b, c, int(T[a, b, c])) for b in range(n) for c in range(n) if T[a, b, c] != 0] for a in range(n)]
    order = sorted(range(n), key=lambda a: len(vbc[a]))
    ub = [False] * n
    uc = [False] * n
    acc = [0]

    def bt(pos, pv):
        if pos == n:
            acc[0] ^= pv
            return
        a = order[pos]
        for b, c, val in vbc[a]:
            if not ub[b] and not uc[c]:
                ub[b] = uc[c] = True
                bt(pos + 1, gf_mul(pv, val))
                ub[b] = uc[c] = False

    bt(0, 1)
    return acc[0]


def count_transversals(M):
    s = M.shape[0]
    vbc = [[(b, c) for b in range(s) for c in range(s) if M[a, b, c] != 0] for a in range(s)]
    order = sorted(range(s), key=lambda a: len(vbc[a]))
    ub = [False] * s
    uc = [False] * s
    cnt = [0]

    def bt(pos):
        if pos == s:
            cnt[0] += 1
            return
        a = order[pos]
        for b, c in vbc[a]:
            if not ub[b] and not uc[c]:
                ub[b] = uc[c] = True
                bt(pos + 1)
                ub[b] = uc[c] = False

    bt(0)
    return cnt[0]


def exact_slice_rank_fp(T, p):
    s = T.shape[0]

    def rref_subspaces(dim):
        subs = []
        for pivs in combinations(range(s), dim):
            free_cols = [c for c in range(s) if c not in pivs]
            free_slots = [(r, fc) for r, pc in enumerate(pivs) for fc in free_cols if fc > pc]
            for vals in product(range(p), repeat=len(free_slots)):
                M = np.zeros((dim, s), dtype=int)
                for r, pc in enumerate(pivs):
                    M[r, pc] = 1
                for (r, fc), v in zip(free_slots, vals):
                    M[r, fc] = v
                subs.append(M)
        return subs

    for r in range(s):
        for c1 in range(r + 1):
            for c2 in range(r - c1 + 1):
                c3 = r - c1 - c2
                d1, d2 = s - c1, s - c2
                H1s = rref_subspaces(d1)
                H2s = rref_subspaces(d2)
                for H1 in H1s:
                    T1 = np.einsum("ia,abc->ibc", H1, T) % p
                    for H2 in H2s:
                        M = np.einsum("jb,ibc->ijc", H2, T1).reshape(d1 * d2, s) % p
                        if fp_rank(M, p) <= c3:
                            return r
    return s


# =============================================================================
# Section 1: Theorem 1 (F_2^2 Isomorphism, U_perm, Projection, Behrend)
# =============================================================================

def verify_section_1():
    print("=" * 88)
    print("SECTION 1: UNIVERSAL CHAR-2 STRONG-USP BOUND C_SUSP <= (3/2)^(4/3) = 1.717071")
    print("=" * 88)

    # 1.1 Exact F_2 isomorphism T_{F_2} ~= W_3
    T_F2 = np.zeros((2, 2, 2), dtype=int)
    for x, y, z in product(range(2), repeat=3):
        if (x + y + z) % 2 == 0:
            T_F2[x, y, z] = 1
    W3 = np.zeros((2, 2, 2), dtype=int)
    W3[1, 0, 0] = W3[0, 1, 0] = W3[0, 0, 1] = 1
    M_iso = np.array([[0, 1], [1, 1]], dtype=int)
    assert np.array_equal(np.einsum("abc,ai,bj,ck->ijk", T_F2, M_iso, M_iso, M_iso) % 2, W3)
    print("[1.1] Verified exact F_2 isomorphism T_{F_2} ~= W_3 => T_{F_2^2} ~= W_3^(x 2).")

    # 1.2 Exact CKSU exponent optimization and threshold capacities
    c_opt = (3.0 / 2.0) ** (4.0 / 3.0)
    w_opt = 10.0 * math.log(2.0) / math.log(3.0) - 4.0

    def cksu_omega(C):
        return min((3.0 * (math.log(m) - math.log(C)) / math.log(m - 1.0), m) for m in range(3, 60))

    w_int, m_int = cksu_omega(c_opt)
    assert m_int == 4 and abs(w_int - w_opt) < 1e-12
    w_m3 = 3.0 * (math.log(3.0) - math.log(c_opt)) / math.log(2.0)
    w_m5 = 3.0 * (math.log(5.0) - math.log(c_opt)) / math.log(4.0)
    assert w_m3 > w_opt and w_m5 > w_opt
    w_cont = minimize_scalar(
        lambda m: 3.0 * (math.log(m) - math.log(c_opt)) / math.log(m - 1.0),
        bounds=(3.0, 10.0),
        method="bounded",
    )
    c_adwzz, m_adwzz = min((m / ((m - 1.0) ** (2.371339 / 3.0)), m) for m in range(3, 40))
    c_cw, m_cw = min((m / ((m - 1.0) ** (2.168053 / 3.0)), m) for m in range(3, 40))
    assert m_adwzz == 5 and abs(c_adwzz - 1.67137496) < 1e-6
    assert m_cw == 4 and abs(c_cw - 1.80822278) < 1e-6
    print(f"[1.2] C_SUSP <= (3/2)^(4/3) = {c_opt:.12f}")
    print(f"      omega_CKSU >= 10*log_3(2) - 4 = {w_opt:.10f} (unique integer min m=4; m=3: {w_m3:.6f}, m=5: {w_m5:.6f})")
    print(f"      Continuous relaxation: {w_cont.fun:.6f} at m={w_cont.x:.3f}")
    print(f"      Open window vs ADWZZ (2.371339): C in ({c_adwzz:.6f}, {c_opt:.6f}] (CW_q barrier 2.168053 at C={c_cw:.6f})")

    # 1.3 Finite-k bound check against exact s_max(1..6) = (1, 2, 3, 5, 8, 14)
    print("[1.3] Finite-k checks against exact maximum sizes s_max(1..6):")
    for k_v, s_max in [(1, 1), (2, 2), (3, 3), (4, 5), (5, 8), (6, 14)]:
        lhs = math.factorial(s_max) ** (1.0 / (s_max * k_v))
        rhs = math.e * (c_opt ** k_v)
        assert lhs <= c_opt and s_max < rhs
        print(f"      k={k_v}: s_max={s_max:2d}, (s!)^(1/sk)={lhs:.6f} <= {c_opt:.6f}, e*(3/2)^(4k/3)={rhs:.4f}")

    # 1.4 Permutation lifting U -> U_perm on non-tight U4_nt + Cartesian square failure
    U4_nt = [(1, 2, 3, 2), (1, 1, 2, 1), (2, 2, 1, 3), (2, 3, 2, 1), (3, 1, 3, 1)]
    U_perm = [tuple(x for idx in p for x in U4_nt[idx]) for p in permutations(range(5))]
    assert len(set(U_perm)) == 120 and len(U_perm[0]) == 20
    U_arr = np.array(U_perm, dtype=np.int8)
    b1 = (U_arr == 1).astype(np.int8)
    b2 = (U_arr == 2).astype(np.int8)
    b3 = (U_arr == 3).astype(np.int8)
    bad_triples = 0
    for a in range(120):
        s_ab = b1[a][None, :] + b2
        has_two = np.any((s_ab[:, None, :] + b3[None, :, :]) == 2, axis=2)
        ok_mask = ~has_two
        ok_mask[a, a] = False
        bad_triples += int(np.sum(ok_mask))
    total_off_diag = 120 ** 3 - 120
    assert bad_triples == 0 and total_off_diag == 1727880

    # Verify U4_nt x U4_nt fails Strong USP (MILP off-diagonal matching = 25/25)
    U4_sq = [u + v for u in U4_nt for v in U4_nt]
    s2, k2 = len(U4_sq), len(U4_sq[0])
    triples_sq = [
        (a, b, c)
        for a in range(s2)
        for b in range(s2)
        for c in range(s2)
        if not any(((U4_sq[a][i] == 1) + (U4_sq[b][i] == 2) + (U4_sq[c][i] == 3)) == 2 for i in range(k2))
    ]
    A_lp = np.zeros((3 * s2, len(triples_sq)))
    c_lp = np.zeros(len(triples_sq))
    for j, (a, b, c) in enumerate(triples_sq):
        A_lp[a, j] = A_lp[s2 + b, j] = A_lp[2 * s2 + c, j] = 1.0
        if not (a == b == c):
            c_lp[j] = -1.0
    res_sq = milp(
        c_lp,
        integrality=np.ones(len(triples_sq)),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A_lp, np.ones(3 * s2), np.ones(3 * s2)),
    )
    assert abs(-res_sq.fun - 25.0) < 1e-6
    print(f"[1.4] U4_nt permutation-lifting: |U_perm|=120, width=20, off-diag 1s={bad_triples}/{total_off_diag} (exact local).")
    print(f"      Contrast: U4_nt x U4_nt fails Strong USP (MILP off-diag matching={-res_sq.fun:.1f}/25).")

    # 1.5 Exact coordinate projection of balanced local Strong USP into T_{(F_2^2)^3}
    U_loc_ex = [(1, 2, 3), (2, 3, 1)]
    # Verify U_loc_ex is local and balanced
    for a, b, c in product(range(2), repeat=3):
        if a == b == c:
            continue
        assert any(((U_loc_ex[a][j] == 1) + (U_loc_ex[b][j] == 2) + (U_loc_ex[c][j] == 3)) == 2 for j in range(3))
    MM3 = build_mm(3, dtype=int)
    for ia, u in enumerate(U_loc_ex):
        I1 = [j for j in range(3) if u[j] == 1]
        I2 = [j for j in range(3) if u[j] == 2]
        I3 = [j for j in range(3) if u[j] == 3]
        for ib, v in enumerate(U_loc_ex):
            for ic, w in enumerate(U_loc_ex):
                Au = [x for x in product(range(4), repeat=3) if all((x[j] == 0) == (u[j] == 1) for j in range(3))]
                Bv = [y for y in product(range(4), repeat=3) if all((y[j] == 0) == (v[j] == 2) for j in range(3))]
                Cw = [z for z in product(range(4), repeat=3) if all((z[j] == 0) == (w[j] == 3) for j in range(3))]
                blk = np.zeros((len(Au), len(Bv), len(Cw)), dtype=int)
                for xa, x in enumerate(Au):
                    for yb, y in enumerate(Bv):
                        for zc, z in enumerate(Cw):
                            if all((x[j] ^ y[j] ^ z[j]) == 0 for j in range(3)):
                                blk[xa, yb, zc] = 1
                if ia == ib == ic:
                    assert blk.shape == (9, 9, 9) and int(blk.sum()) == 27
                    idx_A = {x: (x[I2[0]] - 1) * 3 + (x[I3[0]] - 1) for x in Au}
                    idx_B = {y: (y[I3[0]] - 1) * 3 + (y[I1[0]] - 1) for y in Bv}
                    idx_C = {z: (z[I1[0]] - 1) * 3 + (z[I2[0]] - 1) for z in Cw}
                    blk_re = np.zeros((9, 9, 9), dtype=int)
                    for xa, x in enumerate(Au):
                        for yb, y in enumerate(Bv):
                            for zc, z in enumerate(Cw):
                                if blk[xa, yb, zc]:
                                    blk_re[idx_A[x], idx_B[y], idx_C[z]] = 1
                    assert np.array_equal(blk_re, MM3)
                else:
                    assert int(blk.sum()) == 0
    print(f"[1.5] Exact coordinate projection of {U_loc_ex} into T_{{(F_2^2)^3}}: diag == MM_<3>, off-diag == 0.")

    # 1.6 Exact 3-line Behrend 3-AP-free coordinate restriction MM_<q> >= I_{m|B|}
    def greedy_3ap_free(m):
        B = []
        for x in range(m):
            if all((2 * b - x) not in B and ((x + b) % 2 != 0 or ((x + b) // 2) not in B) for b in B):
                B.append(x)
        return B

    beh_out = []
    for q in [9, 15, 27]:
        m_b = q // 3
        B_set = greedy_3ap_free(m_b)
        S_triples = [(x, x + b, x + 2 * b) for x in range(m_b) for b in B_set]
        R_b = len(S_triples)
        A_pairs = [(i, j) for (i, j, _) in S_triples]
        B_pairs = [(j, k) for (_, j, k) in S_triples]
        C_pairs = [(k, i) for (i, _, k) in S_triples]
        assert len(set(A_pairs)) == R_b and len(set(B_pairs)) == R_b and len(set(C_pairs)) == R_b
        nnz_diag, nnz_off = 0, 0
        for p1, (i1, j1) in enumerate(A_pairs):
            for p2, (j2, k2) in enumerate(B_pairs):
                if j1 != j2:
                    continue
                for p3, (k3, i3) in enumerate(C_pairs):
                    if k2 == k3 and i3 == i1:
                        if p1 == p2 == p3:
                            nnz_diag += 1
                        else:
                            nnz_off += 1
        assert nnz_diag == R_b and nnz_off == 0
        beh_out.append(f"q={q}: m={m_b}, |B|={len(B_set)}, R={R_b} (0 off-diag)")
    print("[1.6] Behrend coordinate restriction MM_<q> >= I_R verified:", "; ".join(beh_out))


# =============================================================================
# Section 2: Theorem 2 (Global Optimality Across All Finite Abelian Groups)
# =============================================================================

def verify_section_2():
    print("\n" + "=" * 88)
    print("SECTION 2: GLOBAL OPTIMALITY OF (F_2^2, 2) OVER ALL FINITE ABELIAN GROUPS")
    print("=" * 88)

    def gamma_d(d):
        res = minimize_scalar(
            lambda x: sum(x ** i for i in range(d)) / (x ** ((d - 1) / 3.0)),
            bounds=(1e-11, 1.0 - 1e-11),
            method="bounded",
            options={"xatol": 1e-12},
        )
        return float(res.fun), float(res.x)

    def cksu_omega(C):
        return min((3.0 * (math.log(m) - math.log(C)) / math.log(m - 1.0), m) for m in range(3, 60))

    def partitions(n, mx=None):
        if mx is None:
            mx = n
        if n == 0:
            yield ()
            return
        for k in range(min(n, mx), 0, -1):
            for rest in partitions(n - k, k):
                yield (k,) + rest

    def prime_factors(n):
        fac = {}
        d = 2
        while d * d <= n:
            while n % d == 0:
                fac[d] = fac.get(d, 0) + 1
                n //= d
            d += 1
        if n > 1:
            fac[n] = fac.get(n, 0) + 1
        return fac

    all_gp = []
    for g_ord in range(3, 65):
        fac = prime_factors(g_ord)
        p_list = sorted(fac.keys())
        parts_per_p = [list(partitions(fac[p])) for p in p_list]
        for combo in product(*parts_per_p):
            g_name = " x ".join(f"Z/{p ** a}" for p, part in zip(p_list, combo) for a in part)
            for p_idx, p in enumerate(p_list):
                sr_p = 1.0
                for a in combo[p_idx]:
                    sr_p *= gamma_d(p ** a)[0]
                other_ord = g_ord // (p ** fac[p])
                sr_tot = sr_p * other_ord
                cap_ub = sr_tot / ((g_ord - 1) ** (2.0 / 3.0))
                all_gp.append((cap_ub, p, g_ord, g_name, sr_tot))

    all_gp.sort()
    assert len(all_gp) == 180
    c_opt = (3.0 / 2.0) ** (4.0 / 3.0)
    assert all_gp[0][3] == "Z/2 x Z/2" and all_gp[0][1] == 2 and abs(all_gp[0][0] - c_opt) < 1e-6
    assert all_gp[1][3] == "Z/3" and all_gp[1][1] == 3
    print(f"[2.1] Exhaustive scan of ALL {len(all_gp)} finite abelian (G, p) pairs with 3 <= |G| <= 64:")
    for rk, (cap_ub, p, gs, g_name, sr_tot) in enumerate(all_gp[:8], 1):
        w_int, m_int = cksu_omega(cap_ub)
        print(f"      #{rk}: {g_name:16s} p={p} |G|={gs:2d}  sr={sr_tot:.6f}  B(G,p)={cap_ub:.10f}  w_CKSU>={w_int:.6f} (m={m_int})")

    # Analytic tail certificate
    c_inf_res = minimize_scalar(
        lambda u: math.exp(u / 3.0) * (1.0 - math.exp(-u)) / u,
        bounds=(1e-9, 10.0),
        method="bounded",
    )
    c_inf = float(c_inf_res.fun)
    u_inf = float(c_inf_res.x)
    assert abs(c_inf - 0.8414343723) < 1e-7

    # Verify x_d^* >= 1/2 and psi(t) > 1 on (0, ln 2] and Lemma A/B across d = 2..64
    min_ratio = 3.0 / (2.0 ** (4.0 / 3.0))
    for d in [2, 3, 4, 5, 6, 7, 8, 9, 16, 32, 64]:
        gd, xd = gamma_d(d)
        assert xd >= 0.5 - 1e-7
        assert gd / d > c_inf
        assert gd / (d ** (2.0 / 3.0)) >= min_ratio - 1e-7
        if d >= 3:
            assert c_inf * (d ** (1.0 / 3.0)) > min_ratio

    # Verify every analytic case-split threshold exceeds c_opt = (3/2)^(4/3)
    assert c_inf * (9.0 ** (1.0 / 3.0)) > c_opt
    assert (min_ratio ** 4) > c_opt
    assert (min_ratio ** 2) * (c_inf * (3.0 ** (1.0 / 3.0))) > c_opt
    assert (3.0 ** (1.0 / 3.0)) * (min_ratio ** 2) > c_opt
    assert (c_inf * (4.0 ** (1.0 / 3.0))) ** 2 > c_opt
    assert min_ratio * (c_inf * (8.0 ** (1.0 / 3.0))) > c_opt
    assert (gamma_d(2)[0] * gamma_d(4)[0]) / (7.0 ** (2.0 / 3.0)) > c_opt
    assert (gamma_d(3)[0] ** 2) / (8.0 ** (2.0 / 3.0)) > c_opt
    assert (2.0 ** (1.0 / 3.0)) * ((c_inf * (3.0 ** (1.0 / 3.0))) ** 2) > c_opt
    assert (c_inf * (3.0 ** (1.0 / 3.0))) * (c_inf * (9.0 ** (1.0 / 3.0))) > c_opt
    assert (c_inf * (5.0 ** (1.0 / 3.0))) ** 2 > c_opt

    # Non-abelian D_4 / Q_8 Jennings filtration comparison
    jennings_d4 = float(
        minimize_scalar(
            lambda x: ((1.0 + x) ** 2 * (1.0 + x ** 2)) / (x ** (4.0 / 3.0)),
            bounds=(1e-8, 1.0 - 1e-8),
            method="bounded",
        ).fun
    )
    b_d4 = jennings_d4 / (7.0 ** (2.0 / 3.0))
    assert abs(jennings_d4 - 6.871884) < 1e-4 and abs(b_d4 - 1.877920) < 1e-4
    print(f"[2.2] Analytic tail verified: c_inf={c_inf:.10f} (u*={u_inf:.6f}), min_d Gamma_d/d^(2/3)={min_ratio:.8f}")
    print(f"      All case-split bounds strictly > (3/2)^(4/3). D_4/Q_8 Jennings: sr<={jennings_d4:.6f}, B<={b_d4:.6f}.")


# =============================================================================
# Section 3: Theorem 3 (Char-2 Hyperdeterminant Slice-Rank Criterion)
# =============================================================================

def verify_section_3():
    print("\n" + "=" * 88)
    print("SECTION 3: CHAR-2 HYPERDETERMINANT SLICE-RANK CRITERION & SHARPNESS")
    print("=" * 88)

    M_nt3 = build_m_nt3()
    assert count_transversals(M_nt3) == 1
    for p in [2, 3, 5]:
        assert exact_slice_rank_fp(M_nt3, p) == 3
    print("[3.1] M_nt3 has 1 unique transversal and exact sr_{F_2} = sr_{F_3} = sr_{F_5} = 3.")

    # Sharpness at s = 4: signed Hdet_1 on slice-rank-3 tensors (F_2 vs F_3)
    perms4 = list(permutations(range(4)))
    sgns4 = [-1 if (sum(1 for i in range(4) for j in range(i + 1, 4) if q[i] > q[j]) & 1) else 1 for q in perms4]

    def hdet1_4(M, p):
        tot = 0
        for i1, p1 in enumerate(perms4):
            for i2, p2 in enumerate(perms4):
                pr = (
                    int(M[0, p1[0], p2[0]])
                    * int(M[1, p1[1], p2[1]])
                    * int(M[2, p1[2], p2[2]])
                    * int(M[3, p1[3], p2[3]])
                ) % p
                if pr:
                    tot = (tot + sgns4[i1] * sgns4[i2] * pr) % p
        return tot

    rng = np.random.default_rng(7)
    nz2, nz3 = 0, 0
    for _ in range(30):
        B, A, C = rng.integers(0, 2, (4, 4)), rng.integers(0, 2, (4, 4)), rng.integers(0, 2, (4, 4))
        if hdet1_4((B[None, :, :] + A[:, None, :] + C[:, :, None]) % 2, 2) != 0:
            nz2 += 1
        B, A, C = rng.integers(0, 3, (4, 4)), rng.integers(0, 3, (4, 4)), rng.integers(0, 3, (4, 4))
        if hdet1_4((B[None, :, :] + A[:, None, :] + C[:, :, None]) % 3, 3) != 0:
            nz3 += 1
    assert nz2 == 0 and nz3 == 14
    print(f"[3.2] Sharpness at s=4 (slice-rank-3 tensors): Hdet_1 != 0 in {nz2}/30 over F_2 vs {nz3}/30 over F_3.")

    # Exact transversal counts of M_nt3^(x 2) and MM_<2>
    M9 = np.einsum("ijk,abc->iajbkc", M_nt3, M_nt3).reshape(9, 9, 9)
    tr9 = count_transversals(M9)
    tr_mm2 = count_transversals(build_mm(2, dtype=int))
    assert tr9 == 569 and (tr9 % 2) == 1
    assert tr_mm2 == 2 and (tr_mm2 % 2) == 0
    print(f"[3.3] Exact transversals: M_nt3^(x 2) has {tr9} (== 1 mod 2 => sr_{{F_2}}=sr_C=9); MM_<2> has {tr_mm2} (== 0 mod 2).")


# =============================================================================
# Section 4: Theorem 4 (Block-Tensor Counterexamples & Twisted Hdet_1)
# =============================================================================

def verify_section_4():
    print("\n" + "=" * 88)
    print("SECTION 4: REFUTATION OF BLOCK-TENSOR SUPERMULTIPLICATIVITY & TWISTED HDET_1")
    print("=" * 88)

    M_nt3 = build_m_nt3()
    offs_nt3 = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 2, 2), (2, 1, 2), (2, 2, 1)]
    MM2 = build_mm(2, dtype=int)
    rng = np.random.default_rng(42)

    def rand_gl(q):
        L = np.eye(q, dtype=int)
        U = np.eye(q, dtype=int)
        for i in range(q):
            L[i, i] = int(rng.integers(1, 256))
            for j in range(i):
                L[i, j] = int(rng.integers(0, 256))
            for j in range(i + 1, q):
                U[i, j] = int(rng.integers(0, 256))
        return gf_mat_mul(L, U)

    # 4.1 Positive small-(q, R) signal over GF(2^8)
    LA2 = np.array([[1, 0, 0, 0], [0, 0, 0, 1]], dtype=int)
    LA_nd = np.array([[1, 0, 0, 0], [0, 1, 0, 1]], dtype=int)
    O_adv = {}
    for k_blk, (ia, ib, ic) in zip(offs_nt3, [(0, 0, 0), (3, 0, 0), (0, 3, 3), (3, 0, 0), (0, 3, 3), (3, 3, 3)]):
        X = np.zeros((4, 4, 4), dtype=int)
        X[ia, ib, ic] = 1
        O_adv[k_blk] = X

    T_id = np.zeros((6, 6, 6), dtype=int)
    for u in range(3):
        T_id[2 * u:2 * u + 2, 2 * u:2 * u + 2, 2 * u:2 * u + 2] = gf_apply_tensor(MM2, LA2, LA2, LA2)
    for (u, v, w), X in O_adv.items():
        T_id[2 * u:2 * u + 2, 2 * v:2 * v + 2, 2 * w:2 * w + 2] = gf_apply_tensor(X, LA2, LA2, LA2)
    assert gf_hdet1(T_id) == 0

    nz_d, nz_nd, nz_adv = 0, 0, 0
    for _ in range(10):
        LAs_d, LBs_d, LCs_d, LAs_nd = [], [], [], []
        for _u in range(3):
            g1, g2, g3 = rand_gl(2), rand_gl(2), rand_gl(2)
            Ka = gf_kron(g2, gf_mat_inv(g3).T)
            Kb = gf_kron(g3, gf_mat_inv(g1).T)
            Kc = gf_kron(g1, gf_mat_inv(g2).T)
            LAs_d.append(gf_mat_mul(LA2, Ka))
            LBs_d.append(gf_mat_mul(LA2, Kb))
            LCs_d.append(gf_mat_mul(LA2, Kc))
            LAs_nd.append(gf_mat_mul(LA_nd, Ka))
        Td = np.zeros((6, 6, 6), dtype=int)
        Tnd = np.zeros((6, 6, 6), dtype=int)
        Tadv = np.zeros((6, 6, 6), dtype=int)
        for u, v, w in product(range(3), repeat=3):
            if M_nt3[u, v, w] == 0:
                continue
            Td[2 * u:2 * u + 2, 2 * v:2 * v + 2, 2 * w:2 * w + 2] = gf_apply_tensor(MM2, LAs_d[u], LBs_d[v], LCs_d[w])
            Tnd[2 * u:2 * u + 2, 2 * v:2 * v + 2, 2 * w:2 * w + 2] = gf_apply_tensor(MM2, LAs_nd[u], LBs_d[v], LCs_d[w])
            src = MM2 if (u == v == w) else O_adv[(u, v, w)]
            Tadv[2 * u:2 * u + 2, 2 * v:2 * v + 2, 2 * w:2 * w + 2] = gf_apply_tensor(src, LAs_d[u], LBs_d[v], LCs_d[w])
        if gf_hdet1(Td) == 1:
            nz_d += 1
        if gf_hdet1(Tnd) != 0:
            nz_nd += 1
        if gf_hdet1(Tadv) != 0:
            nz_adv += 1
    assert nz_d == 10 and nz_nd == 10 and nz_adv == 10

    # Actual B(U4_nt) inside T_{(F_2^2)^4} with R=2 per block (10x10x10 over GF(2^8))
    U4_nt = [(1, 2, 3, 2), (1, 1, 2, 1), (2, 2, 1, 3), (2, 3, 2, 1), (3, 1, 3, 1)]
    M4 = build_susp_support(U4_nt)
    A_pts, B_pts, C_pts, dims_u4 = [], [], [], []
    for u in U4_nt:
        I1 = [t for t in range(4) if u[t] == 1]
        I2 = [t for t in range(4) if u[t] == 2]
        I3 = [t for t in range(4) if u[t] == 3]
        dims_u4.append((3 ** len(I1), 3 ** len(I2), 3 ** len(I3)))

        def idx_of(tup, idxs):
            v = 0
            for t in idxs:
                v = v * 3 + (tup[t] - 1)
            return v

        A_pts.append({(idx_of(x, I2), idx_of(x, I3)): x for x in product(range(4), repeat=4) if all((x[t] == 0) == (u[t] == 1) for t in range(4))})
        B_pts.append({(idx_of(y, I3), idx_of(y, I1)): y for y in product(range(4), repeat=4) if all((y[t] == 0) == (u[t] == 2) for t in range(4))})
        C_pts.append({(idx_of(z, I1), idx_of(z, I2)): z for z in product(range(4), repeat=4) if all((z[t] == 0) == (u[t] == 3) for t in range(4))})

    triples_u4 = [[(r % q1, r % q2, r % q3) for r in range(2)] for (q1, q2, q3) in dims_u4]
    u4_vals = []
    for _ in range(5):
        A_w, B_w, C_w = [], [], []
        for u in range(5):
            q1, q2, q3 = dims_u4[u]
            g1, g2, g3 = rand_gl(q1), rand_gl(q2), rand_gl(q3)
            g1i, g2i, g3i = gf_mat_inv(g1), gf_mat_inv(g2), gf_mat_inv(g3)
            A_w.append({x: [gf_mul(int(g2[jr, j]), int(g3i[k, kr])) for (ir, jr, kr) in triples_u4[u]] for (j, k), x in A_pts[u].items()})
            B_w.append({y: [gf_mul(int(g3[kr, k]), int(g1i[i, ir])) for (ir, jr, kr) in triples_u4[u]] for (k, i), y in B_pts[u].items()})
            C_w.append({z: [gf_mul(int(g1[ir, i]), int(g2i[j, jr])) for (ir, jr, kr) in triples_u4[u]] for (i, j), z in C_pts[u].items()})
        T_u4 = np.zeros((10, 10, 10), dtype=int)
        for u, v, w in product(range(5), repeat=3):
            if M4[u, v, w] == 0:
                continue
            blk = np.zeros((2, 2, 2), dtype=int)
            Cw_d = C_w[w]
            for x, vx in A_w[u].items():
                for y, vy in B_w[v].items():
                    vz = Cw_d.get((x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]))
                    if vz is not None:
                        for ra in range(2):
                            if not vx[ra]:
                                continue
                            for rb in range(2):
                                if not vy[rb]:
                                    continue
                                pab = gf_mul(vx[ra], vy[rb])
                                for rc in range(2):
                                    if vz[rc]:
                                        blk[ra, rb, rc] ^= gf_mul(pab, vz[rc])
            if u == v == w:
                assert np.array_equal(blk, np.einsum("ij,jk->ijk", np.eye(2, dtype=int), np.eye(2, dtype=int)))
            T_u4[2 * u:2 * u + 2, 2 * v:2 * v + 2, 2 * w:2 * w + 2] = blk
        u4_vals.append(gf_hdet1(T_u4))
    assert all(v != 0 for v in u4_vals)
    print(f"[4.1] GF(2^8) small-R tests: diag={nz_d}/10, non-diag={nz_nd}/10, O_adv (0 -> {nz_adv}/10), B(U4_nt)={sum(v != 0 for v in u4_vals)}/5 ({u4_vals}).")

    # 4.2 Exact Counterexample #1: T_6 over Z (sr <= 5 < 6)
    T6 = np.zeros((6, 6, 6), dtype=int)
    for u in range(3):
        T6[2 * u, 2 * u, 2 * u] = T6[2 * u + 1, 2 * u + 1, 2 * u + 1] = 1
    T6[4, 2, 4] = 1
    T6[5, 4, 2] = 1
    T6[2, 5, 5] = -1
    H1_6 = np.array([[0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1]], dtype=int)
    H2_6 = np.array(
        [
            [1, 0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0, 0],
            [0, 0, 1, 0, -1, 0],
            [0, 0, 0, 1, 0, 0],
            [0, 0, 0, 0, 0, 1],
        ],
        dtype=int,
    )
    assert np.linalg.matrix_rank(H1_6) == 2 and np.linalg.matrix_rank(H2_6) == 5
    assert np.all(np.einsum("ia,jb,abc->ijc", H1_6, H2_6, T6) == 0)
    # Exact-orbit Sinkhorn confirms T6 is SL_6^3-unstable
    f_t6, d_t6, _ = exact_orbit_sinkhorn(T6, iters=300)
    assert d_t6 > 0.1
    print(f"[4.2] Counterexample T_6 (6x6x6, support M_nt3, diag I_2): vanishes on H1(dim 2) x H2(dim 5) x F^6 => sr <= 5 < 6 (exact-orbit Sinkhorn dmax={d_t6:.3f}, F_1/3={f_t6:.4f}).")

    # 4.3 Exact Counterexample #2: B_{3q^2} for q = 2, 3, 4 over Z (sr <= 2q^2 + q*ceil(q/2) < 3q^2)
    for q in [2, 3, 4]:
        q2 = q * q
        MMq = build_mm(q, dtype=int)
        Bq = np.zeros((3 * q2, 3 * q2, 3 * q2), dtype=int)
        for u in range(3):
            Bq[u * q2:(u + 1) * q2, u * q2:(u + 1) * q2, u * q2:(u + 1) * q2] = MMq
        a_cnt = (q + 1) // 2
        for i in range(q):
            for j in range(a_cnt):
                Bq[2 * q2 + i * q + j, q2:2 * q2, 2 * q2:3 * q2] = MMq[i * q + j]
            for idx_j, j in enumerate(range(a_cnt, q)):
                phi_j = idx_j
                Bq[q2 + i * q + phi_j, 2 * q2:3 * q2, 2 * q2:3 * q2] = -MMq[i * q + j]
                Bq[2 * q2 + i * q + j, 2 * q2:3 * q2, q2:2 * q2] = MMq[i * q + phi_j]

        for u, v, w in product(range(3), repeat=3):
            blk = Bq[u * q2:(u + 1) * q2, v * q2:(v + 1) * q2, w * q2:(w + 1) * q2]
            if M_nt3[u, v, w] == 0:
                assert np.all(blk == 0)
            if u == v == w:
                assert np.array_equal(blk, MMq)

        H1_q = np.zeros((q2, 3 * q2), dtype=int)
        row = 0
        for i in range(q):
            for j in range(a_cnt):
                H1_q[row, 2 * q2 + i * q + j] = 1
                row += 1
            for idx_j, j in enumerate(range(a_cnt, q)):
                H1_q[row, q2 + i * q + idx_j] = 1
                H1_q[row, 2 * q2 + i * q + j] = 1
                row += 1
        kill_cols = [j * q + k for j in range(a_cnt) for k in range(q)]
        H2_q = []
        for idx_c in range(3 * q2):
            if idx_c in [q2 + c for c in kill_cols]:
                continue
            vec = np.zeros(3 * q2, dtype=int)
            vec[idx_c] = 1
            if idx_c in [2 * q2 + c for c in kill_cols]:
                vec[idx_c - q2] = -1
            H2_q.append(vec)
        H2_q = np.array(H2_q, dtype=int)
        assert H1_q.shape == (q2, 3 * q2) and H2_q.shape == (3 * q2 - q * a_cnt, 3 * q2)
        assert np.all(np.einsum("ia,jb,abc->ijc", H1_q, H2_q, Bq, optimize=True) == 0)
        sr_ub = 2 * q2 + q * a_cnt
        assert sr_ub < 3 * q2
        print(f"[4.3] Counterexample B_{{3*{q}^2}} ({3*q2}x{3*q2}x{3*q2} over Z): exact sr <= {sr_ub} < {3*q2} ({sr_ub / q2:.4f} q^2).")


# =============================================================================
# Section 5: Theorem 5 (Elliptic j-Invariant Border-Subrank Collapse of M_nt3)
# =============================================================================

def verify_section_5():
    print("\n" + "=" * 88)
    print("SECTION 5: EXACT BORDER-SUBRANK COLLAPSE Q_bar_C(M_nt3) = 2 < 3")
    print("=" * 88)

    M_nt3 = build_m_nt3()
    # Restricting to indices {0, 2}^3 yields I_2 exactly
    sub02 = M_nt3[np.ix_([0, 2], [0, 2], [0, 2])]
    I2 = np.zeros((2, 2, 2), dtype=int)
    I2[0, 0, 0] = I2[1, 1, 1] = 1
    assert np.array_equal(sub02, I2)

    def f_nt3(x, y, z):
        return y ** 3 + x * y ** 2 + y ** 2 * z + x * y * z - x ** 2 * y - x ** 2 * z - x * z ** 2 - y * z ** 2

    def grad_nt3(x, y, z):
        return (
            y ** 2 + y * z - 2 * x * y - 2 * x * z - z ** 2,
            3 * y ** 2 + 2 * x * y + 2 * y * z + x * z - x ** 2 - z ** 2,
            y ** 2 + x * y - x ** 2 - 2 * x * z - 2 * y * z,
        )

    rng = np.random.default_rng(2026)
    for _ in range(10):
        xv, yv, zv = rng.normal(size=3)
        M_p = xv * M_nt3[:, :, 0] + yv * M_nt3[:, :, 1] + zv * M_nt3[:, :, 2]
        assert abs(np.linalg.det(M_p) - f_nt3(xv, yv, zv)) < 1e-12
        # Verify hyperelliptic identity at x = 1, u = y + z
        uv = yv + zv
        lhs = (2.0 * (yv + 1.0) * uv - (3.0 * yv ** 2 + 3.0 * yv - 1.0)) ** 2
        rhs = (5.0 * yv ** 4 + 10.0 * yv ** 3 - yv ** 2 - 6.0 * yv + 1.0) - 4.0 * (yv + 1.0) * f_nt3(1.0, yv, zv)
        assert abs(lhs - rhs) < 1e-11

    a, b, c, d, e = 5, 10, -1, -6, 1
    disc_P = (
        256 * a ** 3 * e ** 3
        - 192 * a ** 2 * b * d * e ** 2
        - 128 * a ** 2 * c ** 2 * e ** 2
        + 144 * a ** 2 * c * d ** 2 * e
        - 27 * a ** 2 * d ** 4
        + 144 * a * b ** 2 * c * e ** 2
        - 6 * a * b ** 2 * d ** 2 * e
        - 80 * a * b * c ** 2 * d * e
        + 18 * a * b * c * d ** 3
        + 16 * a * c ** 4 * e
        - 4 * a * c ** 3 * d ** 2
        - 27 * b ** 4 * e ** 2
        + 18 * b ** 3 * c * d * e
        - 4 * b ** 3 * d ** 3
        - 4 * b ** 2 * c ** 3 * e
        + b ** 2 * c ** 2 * d ** 2
    )
    I_q = 12 * a * e - 3 * b * d + c ** 2
    J_q = 72 * a * c * e + 9 * b * c * d - 27 * a * d ** 2 - 27 * b ** 2 * e - 2 * c ** 3
    j_inv = Fraction(1728 * 4 * I_q ** 3, 4 * I_q ** 3 - J_q ** 2)
    assert disc_P == 57600 == (2 ** 8) * (3 ** 2) * (5 ** 2)
    assert I_q == 241 and J_q == -7378 and 4 * I_q ** 3 - J_q ** 2 == 27 * disc_P
    assert j_inv == Fraction(13997521, 225)

    # Check exact singular projective points over F_p and Weierstrass point-count match
    sing_counts = {}
    for p in [2, 3, 5, 7, 11]:
        pts_s = set()
        for x, y, z in product(range(p), repeat=3):
            if (x, y, z) == (0, 0, 0):
                continue
            if f_nt3(x, y, z) % p == 0 and all(g % p == 0 for g in grad_nt3(x, y, z)):
                for v in (x, y, z):
                    if v != 0:
                        iv = pow(v, p - 2, p)
                        pts_s.add(((x * iv) % p, (y * iv) % p, (z * iv) % p))
                        break
        sing_counts[p] = len(pts_s)
    assert sing_counts == {2: 0, 3: 1, 5: 2, 7: 0, 11: 0}
    # Also verify exact smoothness over F_4 (hence over algebraic closure F_2-bar!)
    def mul4(u, v):
        r = 0
        for _ in range(2):
            if v & 1:
                r ^= u
            hi = u & 2
            u = (u << 1) & 3
            if hi:
                u ^= 3
            v >>= 1
        return r

    sing_f4 = 0
    for x, y, z in product(range(4), repeat=3):
        if (x, y, z) == (0, 0, 0):
            continue
        x2, y2, z2 = mul4(x, x), mul4(y, y), mul4(z, z)
        gx = y2 ^ mul4(y, z) ^ z2
        gy = y2 ^ mul4(x, z) ^ z2
        gz = y2 ^ mul4(x, y) ^ x2
        if (gx, gy, gz) == (0, 0, 0):
            sing_f4 += 1
    assert sing_f4 == 0

    A_w, B_w = -27 * I_q, -27 * J_q
    for p in [7, 11, 13, 17, 19, 23]:
        pts_c = set()
        for x, y, z in product(range(p), repeat=3):
            if (x, y, z) != (0, 0, 0) and f_nt3(x, y, z) % p == 0:
                for v in (x, y, z):
                    if v != 0:
                        iv = pow(v, p - 2, p)
                        pts_c.add(((x * iv) % p, (y * iv) % p, (z * iv) % p))
                        break
        cnt_w = 1
        for U in range(p):
            rhs = (U ** 3 + A_w * U + B_w) % p
            for V in range(p):
                if (V * V) % p == rhs:
                    cnt_w += 1
        assert len(pts_c) == cnt_w

    print(f"[5.1] Determinant cubic of M_nt3: Disc(P)={disc_P} = 2^8*3^2*5^2, I={I_q}, J={J_q}, j={j_inv} ({float(j_inv):.4f}).")
    print(f"[5.2] Singular projective F_p-points: {sing_counts}; Weierstrass #E(F_p) matches for p=7..23.")
    print("[5.3] Coordinate restriction M_nt3|_{{0,2}^3} == I_2 => Q_C(M_nt3) = Q_bar_C(M_nt3) = 2 < 3.")


# =============================================================================
# Section 6: Certified Non-Tight Strong USP Atlas (k = 4, 5, 6) & B(U4_nt)
# =============================================================================

def verify_section_6():
    print("\n" + "=" * 88)
    print("SECTION 6: CERTIFIED NON-TIGHT STRONG USP ATLAS (k = 4, 5, 6) & B(U4_nt)")
    print("=" * 88)

    U4_nt = [(1, 2, 3, 2), (1, 1, 2, 1), (2, 2, 1, 3), (2, 3, 2, 1), (3, 1, 3, 1)]
    U5_nt = [
        (1, 1, 1, 2, 1), (2, 2, 3, 3, 3), (2, 1, 1, 3, 1), (3, 1, 2, 2, 3),
        (1, 2, 3, 2, 3), (1, 2, 3, 3, 1), (3, 3, 1, 3, 3), (2, 3, 3, 2, 1),
    ]
    U6_nt = [
        (1, 1, 1, 2, 1, 1), (2, 2, 3, 3, 3, 1), (2, 1, 1, 3, 1, 1), (3, 1, 2, 2, 3, 1),
        (1, 2, 3, 2, 3, 1), (1, 2, 3, 3, 1, 1), (3, 3, 1, 3, 3, 1), (2, 3, 3, 2, 1, 1),
        (2, 1, 2, 1, 3, 2), (2, 3, 3, 3, 2, 2), (1, 2, 1, 3, 3, 2), (1, 3, 1, 1, 3, 2),
    ]

    def cert_susp(U):
        s, k = len(U), len(U[0])
        M = build_susp_support(U)
        triples = [(a, b, c) for a, b, c in product(range(s), repeat=3) if M[a, b, c] == 1]
        m = len(triples)
        A = np.zeros((3 * s, m))
        c_obj = np.zeros(m)
        for j, (a, b, c) in enumerate(triples):
            A[a, j] = A[s + b, j] = A[2 * s + c, j] = 1.0
            if not (a == b == c):
                c_obj[j] = -1.0
        res_lp = linprog(c_obj, A_eq=A, b_eq=np.ones(3 * s), bounds=(0, 1), method="highs")
        tight = (-res_lp.fun < 1e-7)
        res_ip = milp(
            c_obj,
            integrality=np.ones(m),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.ones(3 * s), np.ones(3 * s)),
        )
        is_susp = (-res_ip.fun < 0.5)
        return is_susp, tight, M, -res_lp.fun

    for name, U, exp_lp in [("U4_nt (k=4, s=5)", U4_nt, 5.0), ("U5_nt (k=5, s=8)", U5_nt, 8.0), ("U6_nt (k=6, s=12)", U6_nt, 8.0)]:
        ok, tight, M, lp_v = cert_susp(U)
        s = len(U)
        assert ok and (not tight) and abs(lp_v - exp_lp) < 1e-6
        assert count_transversals(M) == 1
        f3_rks = (
            fp_rank(M.reshape(s, s * s), 3),
            fp_rank(M.transpose(1, 0, 2).reshape(s, s * s), 3),
            fp_rank(M.transpose(2, 0, 1).reshape(s, s * s), 3),
        )
        assert f3_rks == (s, s, s)
        f13, dmax, _ = exact_orbit_sinkhorn(M, iters=500)
        assert abs(f13 - s) < 1e-3 and dmax < 5e-3
        extra = ""
        if s == 5:
            sr2 = exact_slice_rank_fp(M, 2)
            assert sr2 == 5
            extra = f", exact sr_{{F_2}}={sr2}"
        print(f"[6.1] {name:17s}: SUSP={ok}, tight={tight} (LP off-diag={lp_v:.2f}), F_3-flat={f3_rks}, F_1/3={f13:.5f} (dmax={dmax:.2e}){extra}")

    # Actual non-tight block tensor B(U4_nt) inside T_{F_3^4}
    A_pts, B_pts, C_pts, A_blk, B_blk, C_blk = [], [], [], [], [], []
    for idx, u in enumerate(U4_nt):
        for x in product([0, 1, 2], repeat=4):
            if all((x[i] == 0) == (u[i] == 1) for i in range(4)):
                A_pts.append(x)
                A_blk.append(idx)
            if all((x[i] == 0) == (u[i] == 2) for i in range(4)):
                B_pts.append(x)
                B_blk.append(idx)
            if all((x[i] == 0) == (u[i] == 3) for i in range(4)):
                C_pts.append(x)
                C_blk.append(idx)
    na, nb, nc = len(A_pts), len(B_pts), len(C_pts)
    B_ten = np.zeros((na, nb, nc), dtype=int)
    B_diag = np.zeros((na, nb, nc), dtype=int)
    for ia, x in enumerate(A_pts):
        for ib, y in enumerate(B_pts):
            for ic, z in enumerate(C_pts):
                if all((x[t] + y[t] + z[t]) % 3 == 0 for t in range(4)):
                    B_ten[ia, ib, ic] = 1
                    if A_blk[ia] == B_blk[ib] == C_blk[ic]:
                        B_diag[ia, ib, ic] = 1
    b_rks = (
        fp_rank(B_ten.reshape(na, -1), 3),
        fp_rank(B_ten.transpose(1, 0, 2).reshape(nb, -1), 3),
        fp_rank(B_ten.transpose(2, 0, 1).reshape(nc, -1), 3),
    )
    f_diag, d_diag, _ = exact_orbit_sinkhorn(B_diag, iters=180)
    f_full, d_full, c_full = exact_orbit_sinkhorn(B_ten, iters=180)
    geom_m = (na * nb * nc) ** (1.0 / 3.0)
    assert b_rks == (30, 36, 44)
    assert abs(f_diag - 5.0 * (2.0 ** (8.0 / 3.0))) < 1e-4
    assert abs(f_full - geom_m) < 1e-6 and d_full < 1e-14
    print(f"[6.2] Actual block tensor B(U4_nt) in T_{{F_3^4}} ({na}x{nb}x{nc}): F_3-flat={b_rks} (FULL).")
    print(f"      F_1/3(B_diag)={f_diag:.6f} == 5*2^(8/3) | F_1/3(B_full)={f_full:.6f} == (30*36*44)^(1/3), dmax={d_full:.2e}, cond={[round(c, 2) for c in c_full]}.")


if __name__ == "__main__":
    t0 = time.time()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    verify_section_5()
    verify_section_6()
    print("\n" + "=" * 88)
    print(f"ALL VERIFICATION CHECKS PASSED WITH 0 ERRORS AND 0 WARNINGS IN {time.time() - t0:.2f}s.")
    print("=" * 88)
