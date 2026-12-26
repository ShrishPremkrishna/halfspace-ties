#!/usr/bin/env python3
"""Checks for the paper. Needs Python 3.9 or later and nothing else.

  python3 check.py [folder of the Lean files, default lean/Half]

1. The names in claims.md exist in the files given there.
2. Lemma 5.1: the certificate for n = 6, 8, 10, in exact integer arithmetic.
3. The numbers in Sections 3 to 9.
4. Theorem 1.1 and the formulas in the introduction on small examples; the example of dimension 7 that is not covered.
5. Section 9: the polynomial inequality, in exact rational arithmetic.
Parts 3 and 4 use floating point arithmetic, except where Fraction appears. They illustrate the paper; the proofs are in Lean.
"""
import itertools, math, os, re, sys
from fractions import Fraction as Q
from math import comb, cos, exp, pi, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
KAPPA = sqrt(2 / pi)


def names(folder):
    count = 0
    for line in open(os.path.join(HERE, "claims.md")):
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if not line.startswith("| ") or len(cells) != 3 or cells[1] == "Lean":
            continue
        ns, files = re.findall(r"`([^`]+)`", cells[1]), [f.strip() for f in cells[2].split(",")]
        assert len(files) in (1, len(ns)), line
        for i, name in enumerate(ns):
            path = os.path.join(folder, files[i if len(files) > 1 else 0] + ".lean")
            last = re.escape(name.split(".")[-1])
            full = re.escape(".".join(name.split(".")[-2:]))
            assert re.search(r"^(?:private |noncomputable )*(?:theorem|lemma|def|abbrev|structure) (?:" + last + "|" + full + r")(?![\w'.])", open(path).read(), re.M), f"{name} not in {path}"
            count += 1
    print("names:", count)


# The data of Lemma 5.1. For each n: the choices of the three lower bounds in (5.1), one digit to the base three for every half of the
# positions, and the products (i, j, weight) of the linear forms g_i, g_j.
CERT = {
6: ([
2322985473,
1698485436,
1743362676,
1564070229,
1764915561,
], [
(0,9,43875),(0,12,4604),(0,15,30340),(0,16,1317),(1,9,78517),
(1,13,12912),(1,17,2442),(1,18,121737),(2,11,10204),(2,14,150000),
(3,9,41100),(3,11,110679),(3,12,26956),(3,17,31918),(4,8,14093),
(4,9,21695),(4,11,20408),(4,15,87318),(5,12,61524),(5,17,44837),
(6,9,100361),(7,9,1987),(8,12,28206),(8,16,37229),(9,10,82279),
(9,12,1518),(10,13,184773),(11,13,3638),(13,16,5894),(16,17,7139),
(16,18,8780),
]),

8: ([
1251514251906966524081761055180883,
1241144117389972370253482320460760,
1251641253086271074710201862996163,
1251445168849499104732601999676507,
1263591051961499821507101435174699,
], [
(0,11,6956),(0,12,73664),(0,14,9293),(0,17,39687),(1,12,25403),
(1,14,108332),(1,19,35397),(1,20,47080),(2,11,4380),(2,19,199429),
(2,20,3475),(3,10,6036),(3,13,33448),(3,16,119910),(3,18,71896),
(4,10,20571),(4,11,8016),(4,13,189300),(4,18,17873),(4,20,21878),
(5,10,21751),(5,11,8211),(5,13,107860),(5,18,3817),(5,19,50201),
(6,10,39253),(6,11,6956),(6,17,67403),(7,20,126041),(8,11,100401),
(9,11,2730),(10,14,33499),(11,15,15287),(11,16,24618),(12,14,41114),
(12,15,220808),
]),

10: ([
858081710312917998240947772388747883442174947419749930973949584768669971285489727953934683434683008019301588586077698326,
858076866525584770153852486511396052225465757585621543002263815812984384840151896690763132521868979908379556351505957302,
858076866525584764437043666391898780981865722081871326408693998531566890183102416184247914248361798882262600377999070110,
858076926244409769985494935058072247609129185511895009145029357595901569709685686227106433441336682153135125320452481302,
855712933752078080443916228142096659514520539860788052142505266790207862628118751574588215659926175843219907021691035772,
858076864392769591588536821429068096628390975041041933203907327252281286118431430879194117316238844423692190429303370710,
858076991213241363208629274222726495898070657972915168834730625514587798916281192736945867064133775020877223269795776910,
858076866525584770154729898054649358564385365189690593511204011100904628439944018368965708728980474332897092426445296446,
858078361629024944646646585213042873408721931303296854866600789504032908346498047075785338072365263274053862563147387525,
], [
(0,16,22357),(0,23,96514),(1,13,13859),(1,14,90820),(1,15,78255),
(1,25,97094),(2,12,2965),(2,13,3286),(2,14,115121),(2,22,168454),
(3,12,1641),(3,13,20405),(3,19,191572),(3,24,129393),(4,12,14764),
(4,14,10125),(4,17,97739),(4,18,170574),(4,19,17518),(4,22,35915),
(4,23,13255),(5,12,36693),(5,15,5131),(5,18,76736),(5,19,10387),
(5,20,239747),(6,13,13762),(6,15,177118),(6,22,91298),(6,24,38442),
(7,13,10676),(7,14,8207),(7,15,138451),(7,16,5515),(7,19,52656),
(7,23,65461),(8,12,54559),(8,13,11975),(8,14,178450),(8,16,1287),
(8,21,49115),(9,13,6854),(9,16,31418),(9,25,68693),(10,13,103742),
(11,13,118),(12,13,3419),(12,14,152998),(13,18,7141),(13,20,24647),
(14,16,65442),(14,25,38667),(16,24,84617),
]),
}


def certificate(n, codes, terms):
    """1 - |a|^2 - b^2 - r^2 minus the weighted products has only positive coefficients in the gaps, b, r, 1."""
    M, A, H, R = {6: (72041, 650, 1027, 433), 8: (71736, 679, 981, 300), 10: (71544, 708, 954, 245)}[n]
    d = n + 2  # the n - 1 gaps, b, r, 1
    E = [[int(i == j) for j in range(d)] for i in range(d)]
    b, r, t = E[-3:]
    a = [[n * int(i < j) - j for j in range(1, n)] + [0, 0, 0] for i in range(n)]  # n times the i-th coefficient
    U = E[:]

    def add(*parts):
        U.append([sum(c * v[j] for c, v in parts) for j in range(d)])

    add((1, a[0]), (1, a[-1]))
    add((R, t), (-1000, r))
    add((n * A, t), (-1000, a[0]), (-1000, a[1]))
    add((n * A, t), (1000, a[-1]), (1000, a[-2]))
    add((n * H, t), (-1000, a[0]), (-1000 * n, b))
    if n < 10:
        add((721, t), (-1000, b))
    halves = list(itertools.combinations(range(n), n // 2))
    for code in codes:
        v = [0] * d
        for I in halves:
            code, k = divmod(code, 3)
            for j in range(d):
                z = 2 * sum(a[i][j] for i in I) + n * b[j]
                v[j] += (10000 * z, -10000 * z, 7071 * n * r[j])[k]
        assert code == 0
        add((n * M * len(halves), t), (-10, v))
    L = [max(map(abs, row)) for row in U]
    D = math.prod(L)
    V = [[c * (D // m) for c in row] for row, m in zip(U, L)]
    assert min(L) > 0 and all(w > 0 for _, _, w in terms)

    def gap(i, j):
        q = n * n * (t[i] * t[j] - b[i] * b[j] - r[i] * r[j]) - sum(x[i] * x[j] for x in a)
        return 200000 * D * D * q - n * n * sum(w * (V[l][i] * V[m][j] + V[l][j] * V[m][i]) for l, m, w in terms)

    assert all(1000 * gap(i, j) > 200000 * D * D * n * n for i in range(d) for j in range(i, d))
    print(f"Lemma 5.1, n = {n}: {len(codes)} choices, {len(terms)} products, all coefficients positive")


def p(n):
    return comb(n, n // 2) / 2**n


def mu2(n):
    return 2 / (pi * p(n) ** 2) - n


def m0(n):
    return sqrt((1 - 1 / (n - 1) ** 2) / 2)


def eta(n):
    return (n - 1) / n * mu2(n) - (n - 2) / (2 * (n - 1))


def numbers_majority():
    # Section 3
    r = lambda z: sqrt((8 + 4 * z * z) / (8 + 8 * z * z + 3 * z**4))
    J = lambda y, z: (y + z) / 2 + sqrt(1 - 2 * y * z) / (2 * sqrt(2))
    assert KAPPA * r(0.5) >= 0.74
    for l, h, t, L, L2 in ((0.50, 0.64, 0.47, 0.7217, 0.7552),
                           (0.64, 0.70, 0.27, 0.7082, 0.7834),
                           (0.70, 0.74, 0.16, 0.6989, 0.7927)):
        assert J(l, t) >= 0.74 and L <= KAPPA * r(h) and L2 <= KAPPA * r(t)
        assert h * h * L + (1 - h * h) * L2 >= 0.74
        assert 8 * (0.74 - (l + t) / 2)**2 <= 1 - 2 * l * t
    assert mu2(2) < 0.5465 < 0.74**2 and mu2(4) < 0.54 < 0.74**2 - 1 / 144
    # Section 4
    assert all(mu2(n) <= 0.5 + 1 / (8 * n + 4) + 1e-9 and 0.5 < mu2(n) < 0.55 for n in range(2, 400, 2))
    assert eta(6) < 0.03249 and eta(8) < 0.02170 and eta(10) < 0.01622
    assert all((t - 1) / t * 0.51 - (t - 2) / (2 * (t - 1)) < 0.013 for t in range(12, 2000))
    for i in range(1, 40001):
        z = i / 10000
        assert 1 - cos(2 * pi * z) <= 21.8 * z * (z - 1) ** 2 + 1e-12
    # Section 5
    rows = {6: (0.72041, 0.650, 1.027, 0.433, 0.2499), 8: (0.71736, 0.679, 0.981, 0.300, 0.181), 10: (0.71544, 0.708, 0.954, 0.245, 0.150)}
    trials = {6: (0.644174, 0.562916, 0.758489),
              8: (0.644174, 0.554401, 0.716421),
              10: (0.644174, 0.559723, 0.692104)}
    slack = 1
    for n, (mu, g1, g2, g3, ell) in rows.items():
        assert sqrt(mu2(n)) < mu
        tests = ((0.911, 2, 1 / sqrt(2), m0(n) / 2), (g1, 2 - 4 / n, m0(n), n * m0(n - 2) / (2 * (n - 1))),
                                     (g2, 2 - 1 / n, (2 - 1 / n) ** -0.5, m0(n) / 2 - 1 / (2 * (n - 1))))
        for rho, (bound, length2, A, B) in zip(trials[n], tests):
            assert rho * sqrt(length2) <= bound
            slack = min(slack, rho * A + sqrt(1 - rho * rho) * B - mu)
        assert 1 - 21.8 * eta(n) > exp(-((2 * pi * ell) ** 2) / 2) and sqrt(2 * n / (n - 2)) * ell <= g3 and sqrt(2) - 2 * ell > 0.911
    assert slack >= 0
    # Section 6
    assert all(1 - exp(-t / 2) >= 0.42 * t - 0.06 * t * t - 1e-12 for t in (i / 1000 for i in range(20001)))
    assert 0.42 - 0.06 * (1 + 11 / 9) > 0.2834 >= 21.8 * 0.013 and 0.031 - 81 / 16 * 0.031**2 > 0.026 and 0.052 + 3 / 22 < 0.25
    assert all(4 - 16 / n > 3.12 - 5.62 / n for n in range(12, 1000)) and 1 - 2.4 * 0.031 > 0.962**2
    for n in range(12, 400, 2):
        AB = ((1 / sqrt(2), m0(n) / 2), (m0(n), n * m0(n - 2) / (2 * (n - 1))), ((2 - 1 / n) ** -0.5, m0(n) / 2 - 1 / (2 * (n - 1))),
              (n / (sqrt(2) * (n - 1)), (n - 4) / (2 * (n - 1)) * m0(n - 2)))
        assert all(A >= 0.69 and B >= 0.20 for A, B in AB)
    assert 0.962 * 0.69 + sqrt(1 - 0.962**2) * 0.20 >= 0.717 > sqrt(0.51)
    print("numbers of Sections 3 to 6: ok, least slack for a pair", round(slack, 6))


def numbers_cutoff():
    h, z = 1 / 3000, 3.4e-4
    # Section 7
    assert h * h + 0.074**4 < 3.1e-5 and KAPPA * (1 + 0.074**2 / 2 - 0.074**4 / 24) / sqrt(1 + 0.074**2) >= KAPPA + 8 * h * h
    assert 13 / 6 * sqrt(pi / 2) + 3 * sqrt(2 * pi) < 12 and 2 / pi * 12 < 8 and 2048 * 0.074 + 3 * sqrt(8 * pi) < 168
    assert KAPPA / 12 - 2 / pi * (0.1032 + 15 / 288 * sqrt(pi / 2) * 3.1e-5) > 1e-4 and exp(-3 * 6.5**2 / 8) < 1 / 2.7e6
    assert sqrt(pi / 0.497) < 2.52 and sqrt(pi / 0.48) < 2.56 and 2.52 * 5 / 3 / 49 < 0.103
    assert max(1 / 1.96, sqrt(pi / 0.455) * exp(-0.455 * 1.25**2) / 2.52) < 0.62 and 2.52 * (0.62 + 2 / 3) / (3.3 * pi**2) < 0.103
    g = lambda y: exp(-0.48 * y * y)
    c = 0.82 * pi
    assert max(g(i * c / 100000) + g(c - i * c / 100000) for i in range(100001)) <= 1.07
    total = 2.56 * 1.012 * (g(c) + g(0.58 * pi) / 4 + 1.07 * sum(1 / j**2 for j in (3, 5, 7, 9))) + 0.252
    assert total <= 1.012 < 0.103 * 0.997 * pi**2 and 1 / (1 - 46 / 9400) ** 2 < 1.012 and 0.29**2 + 0.5 < 0.82**2
    assert 0.58 + 2 * 63 / pi < 42
    assert g(c) <= 0.0431 and g(0.58 * pi) <= 0.206
    assert 0.98 * 3.3 - 200 * 0.034**2 * 0.4**2 >= 1.001 * 3.1
    for mass, cap, radius, goal in ((10.6, 0.035, 0.4, 12), (3.35, 0.026, 0.82, 3.6),
                                    (13.4, 0.026, 0.58, 14.4)):
        assert mass + 200 * cap**2 * radius**2 <= 0.98 * 0.999 * goal
    # Section 8
    q = lambda w, th: 0.36 * w * sqrt(th) + 2e-4
    assert 3.1 / 6 - 2 / 3 + 0.822 * (0.5 - q(0.035, 12)) - 0.411**2 - 2e-4 > 0.03
    assert -0.004 + 1.162 * 0.30 - 0.581**2 > 0.007 and 0.5 - 2e-4 - 0.602 * 0.044 - 0.301**2 > 0.3
    ends = [0, 0.02, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8, 1.35, 2.3, 2.6]
    R, worst, gain = 0.821, 0, 1
    for i, (a, b) in enumerate(zip(ends, ends[1:])):
        w = sqrt((z * z + sqrt(z**4 + 4 * z * z * b)) / 2) + 1e-7  # w^4 <= z^2 (b + w^2)
        th, L = 1 + b, 1 / sqrt(1 - b / 3 - 1e-5)
        J, S, G, M = z * L * th, 3 * z * sqrt(th) / 0.398, w / 0.796, (w + 0.0007) / 0.398
        mean = ((0.25012 + R * R / 2 - a / 12) / R + q(w, th) + 34 * J) / (1 - S - G)
        e0, e1 = S + M + 8 * J, S + M + G + 34 * J
        if i < 6:
            low = a / 6 - 3e-4 - 1.42 * q(w, th) - e0 + 0.4 * (0.35 - q(w, th) - 2 * e1) - 0.04
            assert mean < 0.739 and w < 0.017 and e0 < 0.06 and e1 < 0.1 and low > 0.004
            worst, gain = max(worst, mean), min(gain, low)
        else:
            assert mean < 0.707
    f = lambda s: sqrt((1 - s * s) / 2) + 0.35 * s
    assert min(f(0.11), f(0.71)) >= 0.739
    print("numbers of Sections 7 and 8: ok, largest mean", round(worst, 6), "least gain", round(gain, 6))


def numbers_large():
    # (9.6): the difference as an exact polynomial in y = n - 1.32
    def mul(u, v):
        w = [Q(0)] * (len(u) + len(v) - 1)
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                w[i + j] += a * b
        return w

    def lin(c):
        return [Q(132, 100) + c, Q(1)]

    # (n + 0.3989)^2 - (n + 1/4) (((n+1)/(n+2))^2 (n + 5/2 + 1/(8 (n + 5/2))) + 0.0004), times (n+2)^2 (n+5/2)
    n2, n52, n1, nq, nc = lin(Q(2)), lin(Q(5, 2)), lin(Q(1)), lin(Q(1, 4)), lin(Q(3989, 10000))
    left = mul(mul(nc, nc), mul(mul(n2, n2), n52))
    R2 = mul(n52, n52)
    R2[0] += Q(1, 8)
    right = mul(nq, mul(mul(n1, n1), R2))
    small = mul(nq, mul(mul(n2, n2), n52))
    right = [x + (Q(4, 10000) * small[i] if i < len(small) else 0) for i, x in enumerate(right)]
    diff = [x - y for x, y in zip(left, right)]
    assert len(left) == len(right) and all(x >= 0 for x in diff) and diff[0] > 0
    assert KAPPA / 2 > 0.3989 and 8 / (8e-5 * KAPPA) < 1.3e5
    delta, hh = Q(1, 45_000_000), Q(1, 3000) ** 2
    assert 8 * float(delta) ** 2 / (8e-5 * KAPPA) <= 6.3e-11 and Q(1, 10**7) <= Q(9, 10) * hh and delta**2 <= Q(1, 10**7)
    b0, b1, t1 = 1e-14, 7e-11, 1.2e8  # Section 9, the fourth sum of the normalized list and the time t_1
    assert 6.3e-11 / b0 <= 7000 and b1**0.25 < 0.003 and 105000**2 * b1 < 0.78 and 105000 / 7000 >= 15 and pi - t1 * float(delta) >= 15 * float(delta)
    assert exp(-(15**2) / 2) < 1e-16 and 1e-16 * 0.003 < 0.001 * b0 and t1 * sqrt(b0) >= 11.999
    assert all(sqrt(2 * pi) * (1 / t1**2 + sqrt(b) / (3 * t1)) <= 0.09 * b for b in (b0, 1e-13, 1e-12, 1e-11, b1))
    assert 2 / pi * (0.091 + 15 / 288 * sqrt(pi / 2) * b1) < 2 / pi * 0.1 < KAPPA / 12
    assert all(sum(j * j * exp(-2 * j * j / s**2) for j in range(2, 30)) <= exp(-2 / s**2) for s in (0.1, 0.2, 0.3, 0.4, 0.5))
    print("numbers of Section 9: ok, polynomial", [float(x) for x in diff])


def weight(a, s=0, tie=1):
    n = len(a)
    tot, co = 0, [0] * n
    for x in itertools.product((1, -1), repeat=n):
        v = sum(p_ * q_ for p_, q_ in zip(a, x)) - s
        f = tie if v == 0 else (1 if v > 0 else -1)
        tot += f
        for i in range(n):
            co[i] += f * x[i]
    return Q(tot * tot + sum(c * c for c in co), 4**n)


def agrees(a, k):
    for x in itertools.product((1, -1), repeat=len(a)):
        v, K = sum(i * j for i, j in zip(a, x)), k[0] + sum(i * j for i, j in zip(k[1:], x))
        if K and v * K <= 0:
            return False
    return True


def examples():
    # majority of n bits, ties decided by the majority of q others: W = p_n^2 (n + q p_{q-1}^2)
    for n, q in ((2, 3), (4, 3), (4, 5), (6, 3)):
        assert abs(weight([q + 1] * n + [1] * q) - p(n) ** 2 * (n + q * p(q - 1) ** 2)) < 1e-12
    # The consecutive odd weights and the conditional slice bound.
    for n in range(2, 102, 2):
        pn = Q(comb(n, n // 2), 2**n)
        prev = Q(comb(n - 2, n // 2 - 1), 2**(n - 2))
        assert (n + 1) * pn**2 < (n - 1) * prev**2
        assert pn**2 * (n + (1 - Q(1, (n - 1)**2)) / 2) >= 2 / pi - 1 / n**2
    n, q = 400, 10001
    c = 2 / pi * (2 / pi - 0.5)
    assert abs(c - 0.087) < 1e-3 and abs(n * (p(n) ** 2 * (n + q * p(q - 1) ** 2) - 2 / pi) - c) < 1e-3
    assert all(n * p(n) ** 2 < 2 / pi for n in range(2, 200, 2))
    # Corollary 1.2 on random coefficients; the tie rule and the threshold are included
    import random
    rnd, low, seen = random.Random(1), 1, 0
    for _ in range(1500):
        n = rnd.randint(2, 9)
        k = [rnd.choice((0, 1, -1)) for _ in range(n + 1)]
        M = sum(map(abs, k))
        if M == 0:
            continue
        e = [rnd.choice((0, rnd.randint(0, 100), rnd.randint(0, 100) ** 2)) * rnd.choice((1, -1)) for _ in range(n + 1)]
        r = sum(map(abs, e)) // (1 if M % 2 else 2) + 1
        w = weight([r * i + j for i, j in zip(k[1:], e[1:])], e[0] - r * k[0], rnd.choice((1, -1)))
        assert w > 2 / pi
        low, seen = min(low, w), seen + 1
    print("Corollary 1.2 on", seen, "random halfspaces: smallest weight", round(low, 5))
    a = (4, 3, 2, 2, 2, 1, 1)
    assert not any(agrees(a, k) for k in itertools.product((0, 1, -1), repeat=8) if any(k))
    assert weight(a) == Q(173, 256)
    print("seven-bit example: no signed majority agreement, weight", weight(a))


if __name__ == "__main__":
    names(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "lean", "Half"))
    for n, (codes, terms) in CERT.items():
        certificate(n, codes, terms)
    numbers_majority()
    numbers_cutoff()
    numbers_large()
    examples()
    print("all checks passed")
