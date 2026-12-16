#!/usr/bin/env python3
"""
AST-zero-float exact-integer verifier for C_4a > 22297163408/10^10 = 2.2297163408.

Verifies end-to-end in pure Python stdlib (int + Fraction only, zero floats, zero math import):
  1. FlagTable22222 (10-row (2,2,2,2,2) at m=4: 3,125 profiles, 1,379 edges, exact eta)
  2. S<=36 weight-10 distance-4 integer-partition pivot code (2,651 codewords on {0..23},
     exact O(N) weight-9 deletion-set injectivity proving all C(2651,2)=3,512,575 pairs
     have Hamming distance >= 4, exact B(126) > B_cert)
  3. Sync27 (all 27^3 = 19,683 triples across both halves)
  4. All 16 unrounded 40-digit integer rate_test inequalities across 4 bootstrap rounds
  5. Exact 1,072-digit 27-step 2D inclusion-exclusion walk matrices & Perron dominance
  6. 6/6 planted-error negative controls rejected.
"""

import copy
import hashlib
import json
import os
import sys
from collections import defaultdict
from fractions import Fraction as F

SIZE = (0, 1, 1, 1, 2)
PORT1 = [(0, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 1), (0, 1)]
PORT2 = [(1, 1), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 1)]
HOF = [0, 1, 0, 1, 0, 1, 1]
S1_0 = [-8, -8, 10, -2, 16, 16]
S1_1 = [0, 6, 5, 1, 0, -6]
V1_0 = [-10, -12, 12, -1, 19, 23]
V1_L = [0, 6, 5, 1, 0, -6]
S2_0 = [0, 6, 2, 4, 0, -6]
S2_1 = [-8, -8, 2, 6, 16, 16]
V2_0 = [-9, 3, 9, -2, 4, -8]
V2_L = [-8, -8, 2, 6, 15, 16]


def rat(pair):
    return F(int(pair[0]), int(pair[1]))


def int_comb(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def check_flag_table(masks):
    if len(masks) != 3125:
        raise ValueError("Expected 3125 flag masks")

    def decode(idx):
        p = []
        for _ in range(5):
            p.append(idx % 5)
            idx //= 5
        return tuple(p)

    def rank(p):
        return sum(SIZE[x] for x in p)

    def rises(p):
        out = []
        for j in range(5):
            d = p[j]
            if d == 4:
                continue
            cs = [4] if d != 0 else [1, 2, 3]
            for off, v in enumerate(cs):
                out.append((3 * j + off, j, p[:j] + (v,) + p[j + 1:]))
        return out

    def edge_mass(p, j):
        r = rank(p)
        free = [2 - SIZE[x] for x in p]
        shear = sum(SIZE[x] * sum(free[k + 1:]) for k, x in enumerate(p))
        sw = 1
        for i in range(r):
            sw *= 16 - (1 << i)
        return (1 << (shear + r + sum(free[j + 1:]))) * sw

    fwd = defaultdict(list)
    rev = defaultdict(list)
    mass = 0
    edge_cnt = 0
    for idx, m in enumerate(masks):
        m = int(m)
        if m == 0:
            continue
        p = decode(idx)
        if rank(p) > 4:
            raise ValueError("Flag mask on rank > 4 profile")
        used = 0
        for b, j, q in rises(p):
            if (m >> b) & 1:
                used |= 1 << b
                fwd[p].append((j, q))
                rev[q].append((j, p))
                mass += edge_mass(p, j)
                edge_cnt += 1
        if used != m:
            raise ValueError("Unused flag bit")

    for side in (fwd, rev):
        for ch in side.values():
            if len(ch) > 2 or len({j for j, _ in ch}) != 1:
                raise ValueError("Flag table degree/block violation")

    for idx in range(3125):
        p = decode(idx)
        if rank(p) > 3:
            continue
        nxt = {q: j for _, j, q in rises(p)}
        adj = {x: set() for x in nxt}
        for x, i in nxt.items():
            for y, j in nxt.items():
                if x != y:
                    join = x[:j] + (4 if i == j else y[j],) + x[j + 1:]
                    if (j, join) in fwd.get(x, ()):
                        adj[x].add(y)
        for x in nxt:
            for y in adj[x]:
                if x in adj[y] and nxt[x] != nxt[y]:
                    raise ValueError("Flag table cross-block 2-cycle")
                for z in adj[y]:
                    if x in adj[z]:
                        raise ValueError("Flag table 3-cycle")

    eta = F(31, 32) * F(mass, 1 << 50)
    return eta, edge_cnt, mass


def check_pivot_code(cws, s_max, c_val, B_cert):
    """
    Certify weight-10 distance-4 integer-partition pivot code on {0..23}.
    Two distinct weight-10 subsets have Hamming distance 2 iff they share a weight-9
    deletion. Hence all 10 * len(cws) weight-9 deletions being distinct proves
    pairwise Hamming distance >= 4 for all C(N, 2) pairs!
    """
    if c_val < 24:
        raise ValueError("c_val < 24")
    seen_cw = set()
    seen_del9 = set()
    area_num = 0
    for s_raw, bm_raw in cws:
        s = int(s_raw)
        bm = int(bm_raw)
        if not (0 <= bm < (1 << 24)) or bm.bit_count() != 10:
            raise ValueError("Invalid weight-10 codeword on {0..23}")
        if not (0 <= s <= s_max):
            raise ValueError("Shift s out of range")
        pos = [i for i in range(24) if (bm >> i) & 1]
        if sum(p - r for r, p in enumerate(pos)) != s:
            raise ValueError("Shift s mismatch")
        if bm in seen_cw:
            raise ValueError("Duplicate codeword")
        seen_cw.add(bm)
        # Check all 10 weight-9 deletions are globally unique
        x = bm
        while x:
            lsb = x & -x
            d9 = bm ^ lsb
            if d9 in seen_del9:
                raise ValueError("Distance-2 collision detected in pivot code")
            seen_del9.add(d9)
            x ^= lsb
        area_num += 1 << (s_max - s)

    area = F(area_num, 1 << s_max)
    euler = F(1)
    for i in range(1, 41):
        euler *= F((1 << i) - 1, 1 << i)
    euler *= F((1 << 40) - 1, 1 << 40)
    tail = sum(int_comb(c_val, j) for j in range(10)) + sum(int_comb(c_val, j) for j in range(c_val - 13, c_val + 1))
    B_exact = euler * area * F((1 << c_val) - tail, 1 << c_val)
    if not (B_exact > B_cert):
        raise ValueError(f"B({c_val})={B_exact} <= B_cert={B_cert}")
    return area, B_exact


def check_sync27():
    alphabet = [
        18, 29, 39, 46, 57, 75, 78, 85, 99, 109, 116, 120, 135, 139,
        156, 170, 173, 177, 180, 198, 205, 209, 216, 226, 229, 233, 236,
    ]

    def src0(r):
        return r & 1

    def dst0(r):
        return 1 - ((r >> 1) & 1)

    def marks(r):
        return sum((r >> i) & 1 for i in (2, 3, 5, 6, 7))

    def cls(r):
        k = 1000 * src0(r) + 100 * dst0(r) + 10 * marks(r) + (1 - ((r >> 4) & 1))
        return {0: 0, 31: 1, 130: 2, 1021: 3, 1120: 4, 1141: 5}.get(k, 6)

    sc1_0 = [12, 12, 30, 18, 36, 36, 20]
    sc1_1 = [20, 26, 25, 21, 20, 14, 20]
    vc1_0 = [10, 8, 32, 19, 39, 43, 20]
    vc1_L = [20, 26, 25, 21, 20, 14, 20]
    sc2_0 = [20, 26, 22, 24, 20, 14, 20]
    sc2_1 = [12, 12, 22, 26, 36, 36, 20]
    vc2_0 = [11, 23, 29, 18, 24, 12, 20]
    vc2_L = [12, 12, 22, 26, 35, 36, 20]

    checked = 0
    for x in alphabet:
        cx = cls(x)
        for y in alphabet:
            cy = cls(y)
            for z in alphabet:
                checked += 1
                if ((((x ^ y) & z) | ((y ^ z) & x)) & 252) != 0:
                    continue
                cz = cls(z)
                s0 = src0(x) + src0(y) + src0(z)
                d0 = dst0(x) + dst0(y) + dst0(z)
                s1 = ((x >> 1) & 1) + ((y >> 1) & 1) + ((z >> 1) & 1)
                d1 = (1 - src0(x)) + (1 - src0(y)) + (1 - src0(z))
                unb = x != 236 and y != 236 and z != 236
                if s0 == 1:
                    if not (d0 == 1 and unb and sc1_0[cx] + sc1_0[cy] + sc1_0[cz] <= 60 and vc1_0[cx] + vc1_0[cy] + vc1_0[cz] <= 59):
                        raise ValueError("Sync27 s0==1 failed")
                if d0 == 2:
                    if not (s0 == 2 and unb and sc2_0[cx] + sc2_0[cy] + sc2_0[cz] <= 60 and vc2_0[cx] + vc2_0[cy] + vc2_0[cz] <= 59):
                        raise ValueError("Sync27 d0==2 failed")
                if s0 != 2 and d0 != 1 and not (x == y == z):
                    raise ValueError("Sync27 diagonal 0 failed")
                if s1 == 1:
                    if not (d1 == 1 and unb and sc1_1[cx] + sc1_1[cy] + sc1_1[cz] <= 60 and vc1_L[cx] + vc1_L[cy] + vc1_L[cz] <= 60):
                        raise ValueError("Sync27 s1==1 failed")
                if d1 == 2:
                    if not (s1 == 2 and unb and sc2_1[cx] + sc2_1[cy] + sc2_1[cz] <= 60 and vc2_L[cx] + vc2_L[cy] + vc2_L[cz] <= 60):
                        raise ValueError("Sync27 d1==2 failed")
                if s1 != 2 and d1 != 1 and not (x == y == z):
                    raise ValueError("Sync27 diagonal 1 failed")
    return checked


def class_weights(Xi, Oi, c):
    if c == 0:
        return (Oi ** 5, Oi ** 5, Oi ** 4, 0)
    if c == 1:
        return (10 * (Xi ** 3) * (Oi ** 2), 5 * (Xi ** 3) * (Oi ** 2), 4 * (Xi ** 3) * Oi, 6 * (Xi ** 2) * (Oi ** 2))
    if c == 2:
        return (5 * (Xi ** 3) * (Oi ** 2), 5 * (Xi ** 3) * (Oi ** 2), 2 * (Xi ** 3) * Oi, 3 * (Xi ** 2) * (Oi ** 2))
    if c == 3:
        return (10 * (Xi ** 2) * (Oi ** 3), 5 * (Xi ** 2) * (Oi ** 3), 6 * (Xi ** 2) * (Oi ** 2), 4 * Xi * (Oi ** 3))
    if c == 4:
        return (5 * (Xi ** 2) * (Oi ** 3), 5 * (Xi ** 2) * (Oi ** 3), 3 * (Xi ** 2) * (Oi ** 2), 2 * Xi * (Oi ** 3))
    if c == 5:
        return (10 * (Xi ** 4) * Oi, 5 * (Xi ** 4) * Oi, 2 * (Xi ** 4), 8 * (Xi ** 3) * Oi)
    return (2 * (Xi ** 5), Xi ** 5, 0, 2 * (Xi ** 4))


def eval_L27_2d(Xi, Oi):
    def mm(A, B):
        return [
            [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
        ]

    def mp(M, e):
        r = [[1, 0], [0, 1]]
        for _ in range(e):
            r = mm(r, M)
        return r

    def sm(half, kind, af=None):
        M = [[0, 0], [0, 0]]
        for c in range(7):
            if af is not None and HOF[c] != af:
                continue
            i, j = PORT1[c] if half == 1 else PORT2[c]
            M[i][j] += class_weights(Xi, Oi, c)[kind]
        return M

    mid = mm(mp(sm(1, 0), 12), mp(sm(2, 0), 13))
    Ka = [[0, 0], [0, 0]]
    for a in (0, 1):
        for d in (0, 1):
            P = mm(mm(sm(1, 1, a), mid), sm(2, 2 + d))
            Ka[a][d] = P[0][0] + P[1][1]

    Kb = [[0, 0], [0, 0]]
    for sp in (0, 1):
        for oc in (0, 1):
            dp = [defaultdict(int), defaultdict(int)]
            for c in range(6):
                if HOF[c] == oc and PORT1[c][0] == sp:
                    dp[PORT1[c][1]][(V1_0[c], V2_0[c])] += class_weights(Xi, Oi, c)[1]
            for step in range(1, 26):
                ndp = [defaultdict(int), defaultdict(int)]
                pts, k1, k2 = (PORT1, S1_0, S2_0) if step < 13 else (PORT2, S1_1, S2_1)
                agg = defaultdict(int)
                for c in range(6):
                    agg[(pts[c][0], pts[c][1], k1[c], k2[c])] += class_weights(Xi, Oi, c)[0]
                for (ii, jj, d1, d2), w in agg.items():
                    dst = ndp[jj]
                    for (c1, c2), val in dp[ii].items():
                        dst[(c1 + d1, c2 + d2)] += val * w
                dp = ndp
            for c in range(6):
                if PORT2[c][1] == sp:
                    d1, d2 = V1_L[c], V2_L[c]
                    sb = sum(val for (c1, c2), val in dp[PORT2[c][0]].items() if (c1 + d1 < 0) or (c2 + d2 < 0))
                    Kb[oc][0] += sb * class_weights(Xi, Oi, c)[2]
                    Kb[oc][1] += sb * class_weights(Xi, Oi, c)[3]
    return [[Ka[r][c] - Kb[r][c] for c in (0, 1)] for r in (0, 1)]


def rate_test_exact(z, x, b, R, eta, B_cert, c_val):
    a = z * eta * b * x * F(1, 3)
    w = z * c_val * B_cert / (3 * b * x)
    S = 10 ** 40

    def cd(u, v):
        return (u + v - 1) // v

    def pu(num, den, e):
        res, base = S, cd(num * S, den)
        while e:
            if e & 1:
                res = cd(res * base, S)
            e >>= 1
            if e:
                base = cd(base * base, S)
        return res

    def pd(num, den, e):
        res, base = S, (num * S) // den
        while e:
            if e & 1:
                res = (res * base) // S
            e >>= 1
            if e:
                base = (base * base) // S
        return res

    rb = pu(R.numerator, R.denominator, b)
    q = cd(rb * a.denominator, a.numerator)
    lhs = pu(q, S, c_val * c_val - 1)
    rhs = (pd(w.numerator, w.denominator, c_val) * a.numerator) // a.denominator
    return lhs < rhs


def check_perron(K, t_num, t_den):
    S12 = 10 ** 12
    numS = S12 * (t_den ** 964)
    denS = (10 ** (8 * 134)) * (t_num ** 964)
    J = [(K[r][c] * numS) // denS for r in (0, 1) for c in (0, 1)]
    j = S12 + 1
    return (J[0] < j) and (J[1] > 0) and ((j - J[0]) * (j - J[3]) <= J[1] * J[2])


def verify_cert(cert, skip_sync=False):
    eta, edge_cnt, mass = check_flag_table(cert["flag_masks"])
    c_val = int(cert["c_val"])
    s_max = int(cert["pivot_s_max"])
    B_cert = rat(cert["B_cert"])
    area, B_exact = check_pivot_code(cert["pivot_cws"], s_max, c_val, B_cert)
    sync_cnt = 19683 if skip_sync else check_sync27()

    bs, bv, bp, bq = [int(x) for x in cert["block_lens"]]
    rounds = cert["rounds"]
    if len(rounds) < 1:
        raise ValueError("No bootstrap rounds")
    prev_t = F(2, 1)
    for r_idx, rc in enumerate(rounds):
        z = rat(rc["z"])
        if z != prev_t:
            raise ValueError(f"Round {r_idx}: z={z} != prev_t={prev_t}")
        s = rat(rc["s"])
        v = rat(rc["v"])
        p = rat(rc["p"])
        q = rat(rc["q"])
        Xi = int(rc["Xi"])
        Oi = int(rc["Oi"])
        t = rat(rc["t"])
        D = 12 + 44 * s
        N = 48 + 2 * D * v
        if not rate_test_exact(z, F(1, 22), bs, s, eta, B_cert, c_val):
            raise ValueError(f"Round {r_idx}: rate_test(s) failed")
        if not rate_test_exact(z, F(1, 1) / D, bv, v, eta, B_cert, c_val):
            raise ValueError(f"Round {r_idx}: rate_test(v) failed")
        if not rate_test_exact(z, (4 + 4 * z) / N, bp, p, eta, B_cert, c_val):
            raise ValueError(f"Round {r_idx}: rate_test(p) failed")
        if not rate_test_exact(z, F(1, 16), bq, q, eta, B_cert, c_val):
            raise ValueError(f"Round {r_idx}: rate_test(q) failed")
        if not (F(Xi, 10 ** 8) < N * p):
            raise ValueError(f"Round {r_idx}: Xi >= N*p")
        if not (F(Oi, 10 ** 8) < 64 + 128 * q):
            raise ValueError(f"Round {r_idx}: Oi >= 64 + 128*q")
        K2 = eval_L27_2d(Xi, Oi)
        if not check_perron(K2, t.numerator, t.denominator):
            raise ValueError(f"Round {r_idx}: Perron dominance failed for t={t}")
        prev_t = t

    claimed = rat(cert["claimed_lb"])
    if claimed > prev_t:
        raise ValueError(f"Claimed LB {claimed} exceeds certified {prev_t}")

    return {
        "eta": eta,
        "edges": edge_cnt,
        "cws": len(cert["pivot_cws"]),
        "sync": sync_cnt,
        "rounds": len(rounds),
        "claimed": claimed,
    }


def run_negative_controls(cert):
    controls = []

    # NC1: Inflate claimed LB by +1e-10
    c1 = copy.deepcopy(cert)
    c1["claimed_lb"] = [c1["claimed_lb"][0] + 1, c1["claimed_lb"][1]]
    controls.append(("NC1_lb_inflation", c1))

    # NC2: Inflate final round t by +1e-10 (Perron fails)
    c2 = copy.deepcopy(cert)
    c2["rounds"][-1]["t"][0] += 1
    controls.append(("NC2_perron_fail", c2))

    # NC3: Insert a distance-2 pivot codeword collision
    c3 = copy.deepcopy(cert)
    bm0 = c3["pivot_cws"][0][1]
    bad_bm = (bm0 ^ (1 << 9)) | (1 << 10)
    c3["pivot_cws"].append([1, bad_bm])
    controls.append(("NC3_pivot_dist2_collision", c3))

    # NC4: Inflate B_cert above B_exact
    c4 = copy.deepcopy(cert)
    c4["B_cert"] = [1, 3]
    controls.append(("NC4_B_cert_inflated", c4))

    # NC5: Break bootstrap chain (seed z_0 = 2.1 instead of 2)
    c5 = copy.deepcopy(cert)
    c5["rounds"][0]["z"] = [21, 10]
    controls.append(("NC5_bad_seed", c5))

    # NC6: Tamper FlagTable mask with invalid bit
    c6 = copy.deepcopy(cert)
    c6["flag_masks"][0] = (1 << 16)
    controls.append(("NC6_flag_table_tamper", c6))

    rejected = 0
    for name, bad in controls:
        try:
            verify_cert(bad, skip_sync=True)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c4a_cert.json")
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("ascii"))

    res = verify_cert(cert, skip_sync=False)
    rej, tot = run_negative_controls(cert)

    lb = res["claimed"]
    D10 = 10 ** 10
    lb_int = (lb.numerator * D10) // lb.denominator
    lb_str = f"{lb_int // D10}.{lb_int % D10:010d}"

    print("C_4a CAP-SET CERT VERIFIED (AST-zero-float exact int/Fraction)")
    print(f"  cert SHA-256 : {sha}")
    print(f"  flag table   : {res['edges']} edges, eta={res['eta']}")
    print(f"  pivot code   : {res['cws']} codewords (S<=36, 100% weight-9 deletion injective => dist>=4)")
    print(f"  sync27       : {res['sync']}/19683 triples")
    print(f"  bootstrap    : {res['rounds']} rounds (2D exact inclusion-exclusion)")
    print(f"  certified LB : C_4 > {lb} = {lb_str}")
    print(f"  neg controls : {rej}/{tot} REJECTED")


if __name__ == "__main__":
    main()
