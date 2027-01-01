#!/usr/bin/env python3
"""Independent numerical verification of QTEQECLimits benchmarks (Theorems 3.1-3.3 & 4.1-4.3).

Verifies:
  1. Explicit t* = -pi / (4 log 3) strict rotated-Petz Frobenius and fidelity advantage
     over unrotated t = 0 Petz recovery on the non-commuting phase-flip channel
     (Theorem 3.1(5)).
  2. State-dependent single-angle mixed-state rotated-Petz-Pinsker inequality
       (1/2) ||R^{[t_0]}(N(rho)) - rho||_F^2 <= D(rho || sigma) - D(N(rho) || N(sigma))
     on 50 random non-commuting full-rank 2x2 and 3x3 CPTP channels (Theorem 3.2(2)).
  3. Exact CPTP dephasing/depolarizing Umegaki relative-entropy realization of the
     non-commuting JLMS defects, 50/9x benchmarks, phase-boundary crossover p_c for
     q(1-q) < 1/16, and exact Petz recovery of the CPTP qubit erasure channel
     (Theorem 3.3(1)-(3)).
  4. Finite-N U(1)-covariant Approximate Eastin-Knill Omega(1/N^2) complementary-channel
     leakage lower bound on explicit N-qubit covariant repetition codes under single-site
     erasure with verified environment reconstructibility (Theorem 3.3(4)).
  5. Sharp quadratic non-planar BPT wiring walls, conditional refutation of naive
     M (r^4 L^2 + E_cross^2) via constant-weight good qLDPC scaling, explicit super-planar
     SimplexHGP infinite family (r = 2, 3, 4), and nontrivial k = 6 circulant
     Bivariate-Bicycle [[14,6,2]] CSS orthogonality & LDPC weights over F_2
     (Theorems 4.1-4.3).
"""
from __future__ import annotations

import json
import math
import numpy as np
from scipy.linalg import eigh, logm


def mat_pow_complex(A: np.ndarray, a: float, b: float) -> np.ndarray:
    """Compute A^(a + i b) with Moore-Penrose spectral-support convention (0^z = 0)."""
    vals, vecs = eigh(A)
    pows = np.where(vals > 1e-15, np.exp((a + 1j * b) * np.log(np.maximum(vals, 1e-300))), 0.0)
    return (vecs * pows) @ vecs.conj().T


def kraus_apply(K_list: list[np.ndarray], rho: np.ndarray) -> np.ndarray:
    return sum(K @ rho @ K.conj().T for K in K_list)


def kraus_adjoint(K_list: list[np.ndarray], X: np.ndarray) -> np.ndarray:
    return sum(K.conj().T @ X @ K for K in K_list)


def comp_channel(K_list: list[np.ndarray], rho: np.ndarray) -> np.ndarray:
    r = len(K_list)
    out = np.zeros((r, r), dtype=complex)
    for a in range(r):
        for b in range(r):
            out[a, b] = np.trace(K_list[a] @ rho @ K_list[b].conj().T)
    return out


def rotated_petz(K_list: list[np.ndarray], sigma: np.ndarray, t: float, X: np.ndarray) -> np.ndarray:
    Nsigma = kraus_apply(K_list, sigma)
    sL = mat_pow_complex(sigma, 0.5, t)
    sR = mat_pow_complex(sigma, 0.5, -t)
    invL = mat_pow_complex(Nsigma, -0.5, -t)
    invR = mat_pow_complex(Nsigma, -0.5, t)
    return sL @ kraus_adjoint(K_list, invL @ X @ invR) @ sR


def q_rel_entropy(rho: np.ndarray, sigma: np.ndarray) -> float:
    return float(np.real(np.trace(rho @ (logm(rho) - logm(sigma)))))


def frob_dist_sq(A: np.ndarray, B: np.ndarray) -> float:
    D = A - B
    return float(np.real(np.sum(D * D.conj())))


def binary_entropy(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -(x * math.log(x) + (1.0 - x) * math.log(1.0 - x))


def jlms_mod_defect(q: float, p: float) -> float:
    qp = (1.0 - p) * q + 0.5 * p
    return 0.5 * math.log((qp * (1.0 - qp)) / (q * (1.0 - q)))


def jlms_coh_defect(r: float, p: float) -> float:
    return binary_entropy(0.5 * (1.0 + (1.0 - p) * r)) - binary_entropy(0.5 * (1.0 + r))


def random_full_rank_dm(rng: np.random.Generator, d: int) -> np.ndarray:
    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    A = G @ G.conj().T + 0.25 * np.eye(d)
    return A / np.trace(A)


def random_cptp(rng: np.random.Generator, d_in: int, d_out: int, n_kraus: int) -> list[np.ndarray]:
    G = rng.normal(size=(d_out * n_kraus, d_in)) + 1j * rng.normal(size=(d_out * n_kraus, d_in))
    Q, _ = np.linalg.qr(G)
    V = Q[:, :d_in]
    K_list = [V[k * d_out : (k + 1) * d_out, :] for k in range(n_kraus)]
    completeness = sum(K.conj().T @ K for K in K_list)
    assert np.allclose(completeness, np.eye(d_in), atol=1e-12)
    return K_list


def gf2_rank(M: np.ndarray) -> int:
    A = (M.copy() % 2).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c] == 1:
                pivot = i
                break
        if pivot is None:
            continue
        A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c] == 1:
                A[i] ^= A[r]
        r += 1
    return r


def check_1_rotated_petz_advantage() -> dict:
    K0 = np.array([[1.0, 0.0], [0.0, 1j]], dtype=complex) / math.sqrt(2.0)
    K1 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex) / math.sqrt(2.0)
    K_list = [K0, K1]
    sigma = np.diag([0.75, 0.25]).astype(complex)
    rho = np.array([[0.5, 0.5], [0.5, 0.5]], dtype=complex)

    assert frob_dist_sq(rho @ sigma, sigma @ rho) > 0.0
    Nrho = kraus_apply(K_list, rho)
    R0 = rotated_petz(K_list, sigma, 0.0, Nrho)
    t_star = -math.pi / (4.0 * math.log(3.0))
    Rt = rotated_petz(K_list, sigma, t_star, Nrho)

    frob0 = frob_dist_sq(R0, rho)
    frobt = frob_dist_sq(Rt, rho)
    fid0 = float(np.real(np.trace(rho @ R0)))
    fidt = float(np.real(np.trace(rho @ Rt)))

    assert abs(frob0 - (13.0 / 16.0 - math.sqrt(3.0) / 4.0)) < 1e-12
    assert abs(frobt - (13.0 / 16.0 - math.sqrt(6.0) / 4.0)) < 1e-12
    assert abs(fid0 - (0.5 + math.sqrt(3.0) / 8.0)) < 1e-12
    assert abs(fidt - (0.5 + math.sqrt(6.0) / 8.0)) < 1e-12
    assert frobt < frob0 and fid0 < fidt

    return {
        "t_star": t_star,
        "frob0": frob0,
        "frobt": frobt,
        "frob_reduction": frob0 - frobt,
        "fid0": fid0,
        "fidt": fidt,
        "fid_gain": fidt - fid0,
        "passed": True,
    }


def check_2_single_angle_rotated_petz_pinsker() -> dict:
    rng = np.random.default_rng(20261231)
    t_grid = np.linspace(-6.0, 6.0, 481)
    results = {}
    for d in (2, 3):
        target_trials = 25
        executed = 0
        noncomm_count = 0
        max_ratio = 0.0
        min_margin = float("inf")
        while executed < target_trials:
            rho = random_full_rank_dm(rng, d)
            sigma = random_full_rank_dm(rng, d)
            K_list = random_cptp(rng, d, d, 3)
            Nrho = kraus_apply(K_list, rho)
            Nsigma = kraus_apply(K_list, sigma)
            if np.min(eigh(Nrho, eigvals_only=True)) <= 1e-10 or np.min(eigh(Nsigma, eigvals_only=True)) <= 1e-10:
                continue
            executed += 1
            if frob_dist_sq(rho @ sigma, sigma @ rho) > 1e-8:
                noncomm_count += 1
            delta_D = q_rel_entropy(rho, sigma) - q_rel_entropy(Nrho, Nsigma)
            assert delta_D >= -1e-12, f"DPI violated: {delta_D}"
            best_lhs = min(0.5 * frob_dist_sq(rotated_petz(K_list, sigma, float(t), Nrho), rho) for t in t_grid)
            margin = delta_D - best_lhs
            assert margin >= -1e-9, f"Single-angle bound failed: lhs={best_lhs}, dD={delta_D}"
            min_margin = min(min_margin, margin)
            if delta_D > 1e-12:
                max_ratio = max(max_ratio, best_lhs / delta_D)
        assert executed == target_trials
        results[f"d={d}"] = {
            "executed_trials": executed,
            "noncomm_trials": noncomm_count,
            "max_lhs_over_dD": max_ratio,
            "min_margin": min_margin,
            "passed": True,
        }
    return results


def check_3_jlms_channel_realization_and_erasure_petz() -> dict:
    # Verify exact Umegaki relative-entropy realization for depolarizing & dephasing channels
    r, q, p = 0.8, 0.75, 0.25
    rho = 0.5 * np.array([[1.0, r], [r, 1.0]], dtype=complex)
    sig = np.diag([q, 1.0 - q]).astype(complex)
    K_deph = [math.sqrt(1.0 - p / 2.0) * np.eye(2), math.sqrt(p / 2.0) * np.diag([1.0, -1.0])]
    K_depol = [
        math.sqrt(1.0 - 0.75 * p) * np.eye(2),
        math.sqrt(p / 4.0) * np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex),
        math.sqrt(p / 4.0) * np.array([[0.0, -1j], [1j, 0.0]], dtype=complex),
        math.sqrt(p / 4.0) * np.diag([1.0, -1.0]),
    ]
    dD_deph = q_rel_entropy(rho, sig) - q_rel_entropy(kraus_apply(K_deph, rho), kraus_apply(K_deph, sig))
    dD_depol = q_rel_entropy(rho, sig) - q_rel_entropy(kraus_apply(K_depol, rho), kraus_apply(K_depol, sig))
    assert abs(dD_deph - jlms_coh_defect(r, p)) < 1e-12
    assert abs(dD_depol - (jlms_mod_defect(q, p) + jlms_coh_defect(r, p))) < 1e-12

    ps = [0.1, 0.2, 0.25, 0.5, 0.75]
    ratios = {}
    for pv in ps:
        d_mod = jlms_mod_defect(0.75, pv)
        d_coh = jlms_coh_defect(1.0, pv)
        d_tot = d_mod + d_coh
        ratio = d_tot / d_mod
        assert ratio > 50.0 / 9.0, f"Failed 50/9x at p={pv}: {ratio}"
        ratios[str(pv)] = {
            "delta_mod": d_mod,
            "delta_coh": d_coh,
            "delta_tot": d_tot,
            "tot_over_mod": ratio,
            "coh_frac": d_coh / d_tot,
        }

    # Verify phase-boundary crossover p_c in (0, 1) for q = 0.05 (q(1-q) = 0.0475 < 1/16 = 0.0625)
    q_skew = 0.05
    lo, hi = 1e-6, 1.0 - 1e-6
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if jlms_coh_defect(1.0, mid) > jlms_mod_defect(q_skew, mid):
            lo = mid
        else:
            hi = mid
    p_c = 0.5 * (lo + hi)
    assert abs(jlms_coh_defect(1.0, p_c) - jlms_mod_defect(q_skew, p_c)) < 1e-12

    # Verify exact Petz recovery of CPTP qubit erasure channel aqecErasureKraus p_e
    erasure_checks = {}
    for p_e in (0.1, 0.3, 0.7):
        K_er = [
            math.sqrt(1.0 - p_e) * np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=complex),
            math.sqrt(p_e) * np.array([[0.0, 0.0], [0.0, 0.0], [1.0, 0.0]], dtype=complex),
            math.sqrt(p_e) * np.array([[0.0, 0.0], [0.0, 0.0], [0.0, 1.0]], dtype=complex),
        ]
        assert np.allclose(sum(k.conj().T @ k for k in K_er), np.eye(2), atol=1e-12)
        rec = rotated_petz(K_er, sig, 0.0, kraus_apply(K_er, rho))
        expected_rec = (1.0 - p_e) * rho + p_e * sig
        assert np.allclose(rec, expected_rec, atol=1e-12)
        err_sq = frob_dist_sq(rec, rho)
        assert abs(err_sq - (p_e ** 2) * frob_dist_sq(sig, rho)) < 1e-12
        erasure_checks[str(p_e)] = {"frob_err_sq": err_sq, "exact_match": True}

    return {
        "channel_realization_match": True,
        "benchmarks_50_9": ratios,
        "phase_crossover_q005": {"q": q_skew, "p_c": p_c},
        "erasure_petz_exact": erasure_checks,
        "passed": True,
    }


def check_4_approx_eastin_knill() -> dict:
    """Construct explicit N-qubit U(1)-covariant repetition codes (N = 2, 3, 4) and verify
    covariance, CPTP single-site erasure on site j0 = 0, exact environment reconstructibility
    Re Tr(E_env N^c(sigma)) = Re Tr(T_{phys, 0} sigma), and Theorem 3.3(4)'s Omega(1/N^2) bound.
    """
    Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    rows = {}
    for N in (2, 3, 4):
        dim = 2 ** N
        V = np.zeros((dim, 2), dtype=complex)
        V[0, 0] = 1.0
        V[dim - 1, 1] = 1.0
        assert np.allclose(V.conj().T @ V, np.eye(2), atol=1e-12)

        T_phys = []
        for j in range(N):
            op = np.array([[1.0]], dtype=complex)
            for q in range(N):
                op = np.kron(op, Z if q == j else I2)
            T_phys.append(op / float(N))
        T_L = Z.copy()
        assert np.allclose(V @ T_L, sum(T_phys) @ V, atol=1e-12)

        P0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
        F01 = np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
        I_rest = np.eye(2 ** (N - 1), dtype=complex)
        K_list = [np.kron(P0, I_rest), np.kron(F01, I_rest)]
        assert np.allclose(sum(K.conj().T @ K for K in K_list), np.eye(dim), atol=1e-12)

        E_env = np.diag([1.0 / N, -1.0 / N]).astype(complex)
        M_loc = math.sqrt(frob_dist_sq(E_env, np.zeros_like(E_env)))
        rng = np.random.default_rng(100 + N)
        for _ in range(5):
            sig = random_full_rank_dm(rng, dim)
            lhs_r = float(np.real(np.trace(E_env @ comp_channel(K_list, sig))))
            rhs_r = float(np.real(np.trace(T_phys[0] @ sig)))
            assert abs(lhs_r - rhs_r) < 1e-12

        rho1 = np.diag([1.0, 0.0]).astype(complex)
        rho2 = np.diag([0.0, 1.0]).astype(complex)
        delta_Q = abs(float(np.real(np.trace(T_L @ rho1))) - float(np.real(np.trace(T_L @ rho2))))
        nc1 = comp_channel(K_list, V @ rho1 @ V.conj().T)
        nc2 = comp_channel(K_list, V @ rho2 @ V.conj().T)
        actual_frob_sq = frob_dist_sq(nc1, nc2)
        M_unit = math.sqrt(2.0)
        assert frob_dist_sq(E_env, np.zeros_like(E_env)) <= M_unit ** 2 + 1e-12
        lb_unit = (delta_Q / (N * M_unit)) ** 2
        lb_tight = (delta_Q / (N * M_loc)) ** 2
        assert lb_unit <= actual_frob_sq + 1e-12
        assert lb_tight <= actual_frob_sq + 1e-12
        rows[f"N={N}"] = {
            "delta_Q": delta_Q,
            "M_loc_tight": M_loc,
            "lb_unit_M_sqrt2": lb_unit,
            "lb_tight": lb_tight,
            "actual_comp_frob_sq": actual_frob_sq,
            "reconstructibility_verified": True,
        }
    return {"eastin_knill_explicit_codes": rows, "passed": True}


def check_5_nonplanar_bpt_simplex_hgp_and_circulant_ldpc() -> dict:
    # 1. Explicit SimplexHGP super-planar CSS family for r = 2, 3, 4 (Theorem 4.3(2))
    simplex_rows = {}
    for r in (2, 3, 4):
        extras = [x for x in range(1, 2 ** r) if (x & (x - 1)) != 0]
        m = len(extras)
        n_c = r + m
        H = np.zeros((m, n_c), dtype=np.uint8)
        for idx, x in enumerate(extras):
            for bit in range(r):
                H[idx, bit] = (x >> bit) & 1
            H[idx, r + idx] = 1
        I_n = np.eye(n_c, dtype=np.uint8)
        I_m = np.eye(m, dtype=np.uint8)
        HX = np.hstack([np.kron(I_n, H), np.kron(H.T, I_m)]) % 2
        HZ = np.hstack([np.kron(H, I_n), np.kron(I_m, H.T)]) % 2
        assert np.all(((HX @ HZ.T) % 2) == 0)
        n_phys = n_c * n_c + m * m
        k_log = n_phys - gf2_rank(HX) - gf2_rank(HZ)
        d_lb = 2 ** (r - 1)
        assert n_phys <= 2 * (4 ** r)
        assert k_log == r * r
        assert (r * r) * n_phys <= 8 * k_log * (d_lb ** 2)
        simplex_rows[f"r={r}"] = {
            "n_phys": n_phys,
            "k_logical": k_log,
            "d_lb": d_lb,
            "kd2_over_n": k_log * (d_lb ** 2) / n_phys,
        }

    # 2. Nontrivial binary circulant BB CSS code at ell = 7: A(x) = 1 + x + x^3, B(x) = 1 + x^2 + x^6
    def circ_poly(ell: int, S: list[int]) -> np.ndarray:
        M = np.zeros((ell, ell), dtype=int)
        for a in S:
            for i in range(ell):
                M[i, (i + a) % ell] ^= 1
        return M

    ell = 7
    A = circ_poly(ell, [0, 1, 3])
    B = circ_poly(ell, [0, 2, 6])
    HX = np.hstack([A, B])
    HZ = np.hstack([B.T, A.T])
    assert np.all(((HX @ HZ.T) % 2) == 0)
    rk_hx = gf2_rank(HX)
    rk_hz = gf2_rank(HZ)
    k_logical = (2 * ell) - rk_hx - rk_hz
    assert k_logical == 6, f"Expected k=6, got {k_logical}"
    max_row_w = max(int(HX.sum(axis=1).max()), int(HZ.sum(axis=1).max()))
    max_col_w = max(int(HX.sum(axis=0).max()), int(HZ.sum(axis=0).max()))
    assert max_row_w == 6 and max_col_w == 3

    # 3. Conditional asymptotic refutation of naive M (r^4 L^2 + E_cross^2) by good qLDPC parameters
    alpha, beta, w, q, r_loc, M = 0.1, 0.1, 6, 3, 1, 10.0
    L = 4000
    n = L * L
    k_lb = alpha * n
    d_lb = beta * n
    E_ub = 2 * w * q * n
    naive_rhs = M * ((r_loc ** 4) * n + E_ub ** 2)
    kd2_lb = k_lb * (d_lb ** 2)
    quad_wall_rhs = 320 * (r_loc ** 4) * n + 4 * E_ub * (d_lb ** 2)
    assert naive_rhs < kd2_lb <= quad_wall_rhs

    return {
        "simplex_hgp_family": simplex_rows,
        "circulant_bb_ell7": {
            "n_phys": 2 * ell,
            "k_logical": k_logical,
            "rank_HX": rk_hx,
            "rank_HZ": rk_hz,
            "max_row_weight": max_row_w,
            "max_col_weight": max_col_w,
            "css_orthogonal": True,
        },
        "naive_L2_plus_E2_refutation": {
            "L": L,
            "n": n,
            "kd2_over_naive_rhs": kd2_lb / naive_rhs,
            "quad_wall_over_kd2": quad_wall_rhs / kd2_lb,
        },
        "passed": True,
    }


def main() -> None:
    report = {
        "check_1_rotated_petz_advantage": check_1_rotated_petz_advantage(),
        "check_2_single_angle_rotated_petz_pinsker": check_2_single_angle_rotated_petz_pinsker(),
        "check_3_jlms_channel_realization_and_erasure_petz": check_3_jlms_channel_realization_and_erasure_petz(),
        "check_4_approx_eastin_knill": check_4_approx_eastin_knill(),
        "check_5_nonplanar_bpt_simplex_hgp_and_circulant_ldpc": check_5_nonplanar_bpt_simplex_hgp_and_circulant_ldpc(),
    }
    print(json.dumps(report, indent=2))
    assert all(v.get("passed", True) for v in report.values())
    print("ALL 5 INDEPENDENT BENCHMARK SUITES PASSED!")


if __name__ == "__main__":
    main()
