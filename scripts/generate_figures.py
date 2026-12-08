#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-2YDE42KFDY8Y3AA0 (v2)."""
from __future__ import annotations

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def exact_L3_ring(beta: float, gamma: float):
    t = math.exp(beta)
    w3 = math.exp(3.0 * gamma)
    w1 = math.exp(-gamma)
    Z3 = (t + 1.0 / t) ** 3
    # Even 2x2 A3
    a11 = w3 * (t**3 + t**-3)
    a12 = 3.0 * w3 * (t + t**-1)
    a21 = w1 * (t + t**-1)
    a22 = w1 * (t**3 + 2.0 * t + 2.0 * t**-1 + t**-3)
    tr_e = a11 + a22
    disc_e = math.sqrt((a11 - a22) ** 2 + 4.0 * a12 * a21)
    lam1 = 0.5 * (tr_e + disc_e)
    lam2_e = 0.5 * (tr_e - disc_e)
    # Odd 2x2 B3
    b11 = w3 * (t**3 - t**-3)
    b12 = 3.0 * w3 * (t - t**-1)
    b21 = w1 * (t - t**-1)
    b22 = w1 * (t**3 - 2.0 * t + 2.0 * t**-1 - t**-3)
    tr_o = b11 + b22
    disc_o = math.sqrt((b11 - b22) ** 2 + 4.0 * b12 * b21)
    lam1_o = 0.5 * (tr_o + disc_o)
    lam_std_o = w1 * (t - t**-1) * (t + t**-1) ** 2
    lam2_true = max(lam1_o, lam2_e, lam_std_o)
    # Bounds
    cw_lo = min(w3, w1) * Z3
    cw_hi = max(w3, w1) * Z3
    # Frobenius-Rayleigh: (2*w3*a11 + 2*w3*a12_norm + ...)
    # sum_{i,j} w_i w_j K0_{ij} = 2*w3*(w3*(t^3+t^-3) + 3*w1*(t+t^-1)) + 6*w1*(w3*(t+t^-1) + w1*(t^3+2t+2t^-1+t^-3))
    num_fr = 2.0 * w3 * (w3 * (t**3 + t**-3) + 3.0 * w1 * (t + t**-1)) + 6.0 * w1 * (
        w3 * (t + t**-1) + w1 * (t**3 + 2.0 * t + 2.0 * t**-1 + t**-3)
    )
    den_fr = 2.0 * w3 + 6.0 * w1
    fr_lo = num_fr / den_fr
    # Reversible variance & susceptibility
    v3 = a12
    v1 = lam1 - a11
    m3 = 2.0 * v3 * v3 / w3
    m1 = 6.0 * v1 * v1 / w1
    p3 = m3 / (m3 + m1)
    p1 = m1 / (m3 + m1)
    E_H = 3.0 * p3 - p1
    V_H = 9.0 * p3 + p1 - E_H * E_H
    chi = V_H * (lam1 + lam2_e) / (lam1 - lam2_e)
    return lam1, lam2_true, lam2_e, cw_lo, cw_hi, fr_lo, V_H, chi


def make_fig1() -> None:
    beta = math.log(2.0)
    gs = np.linspace(0.0, 0.85, 220)
    lam1s, cw_los, cw_his, fr_los, vs, chis = [], [], [], [], [], []
    for g in gs:
        l1, _, _, clo, chi_b, fr, vh, ch = exact_L3_ring(beta, float(g))
        lam1s.append(l1)
        cw_los.append(clo)
        cw_his.append(chi_b)
        fr_los.append(fr)
        vs.append(vh)
        chis.append(ch)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.55), dpi=300)

    # Panel A: Normalized eigenvalue enclosures lambda / (e^{3 gamma} Z_beta^3)
    scale = np.array([math.exp(3.0 * float(g)) * (2.5**3) for g in gs])
    ax1.fill_between(gs, np.array(cw_los) / scale, np.array(cw_his) / scale,
                     color="#d9e6f2", alpha=0.55, label=r"Collatz--Wielandt $[w_{\min}Z_\beta^3,\,w_{\max}Z_\beta^3]$")
    ax1.plot(gs, np.array(cw_his) / scale, "--", color="#5c7d99", lw=1.1)
    ax1.plot(gs, np.array(cw_los) / scale, ":", color="#5c7d99", lw=1.1)
    ax1.plot(gs, np.array(fr_los) / scale, "-.", color="#d95f02", lw=1.6,
             label=r"Frobenius--Rayleigh lower bound")
    ax1.plot(gs, np.array(lam1s) / scale, "-", color="#1b4f72", lw=2.0,
             label=r"Exact Perron $\lambda_1(K_{w^{\mathrm{ring}}})$")
    g_w3 = math.log(3.0) / 4.0
    l1_w3, _, _, _, _, fr_w3, v_w3, c_w3 = exact_L3_ring(beta, g_w3)
    sc_w3 = math.exp(3.0 * g_w3) * (2.5**3)
    ax1.scatter([g_w3], [l1_w3 / sc_w3], color="#c0392b", s=34, zorder=5,
                label=r"Witness W3 ($\gamma = \frac{1}{4}\ln 3$)")
    ax1.set_xlabel(r"Spatial ring coupling $\gamma$")
    ax1.set_ylabel(r"Normalized eigenvalue $\lambda / (w_{\max} Z_\beta^3)$")
    ax1.set_title(r"(a) $L=3$ Perron Enclosures ($\beta = \ln 2$)")
    ax1.set_xlim(0.0, 0.85)
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel B: Susceptibility chi_gamma vs Variance Var_{pi_w}(H_ring)
    ax2.plot(gs, chis, "-", color="#1b4f72", lw=2.0, label=r"$\chi_\gamma = \partial_\gamma^2 \log \lambda_1(\gamma)$")
    ax2.plot(gs, vs, "--", color="#2e8b57", lw=1.7, label=r"$\mathrm{Var}_{\pi_w}(H_{\mathrm{ring}})$")
    ax2.fill_between(gs, vs, chis, color="#a9cce3", alpha=0.35,
                     label=r"Autocorrelation enhancement $\frac{2\lambda_2^{\mathrm{even}}}{\lambda_1-\lambda_2^{\mathrm{even}}}\mathrm{Var}$")
    ax2.scatter([g_w3, g_w3], [c_w3, v_w3], color="#c0392b", s=30, zorder=5)
    ax2.annotate(r"W3: $\chi_\gamma = \frac{128}{25} = 2\,\mathrm{Var}$",
                 xy=(g_w3, c_w3), xytext=(g_w3 + 0.14, c_w3 + 0.55),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.9),
                 fontsize=8.0, color="#7b241c")
    ax2.set_xlabel(r"Spatial ring coupling $\gamma$")
    ax2.set_ylabel(r"Susceptibility / Variance")
    ax2.set_title(r"(b) Exact Fluctuation--Dissipation Enhancement ($L=3$)")
    ax2.set_xlim(0.0, 0.85)
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_enclosures_and_susceptibility.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    betas = np.linspace(0.08, 1.15, 220)
    gamma = math.log(3.0) / 4.0

    # L = 2 (periodic ring with w_+ = e^{2g}, w_- = e^{-2g})
    r_l2_true, r_l2_even, hopf_l2 = [], [], []
    r_l3_true, r_l3_even, hopf_l3 = [], [], []
    decoupled = [math.tanh(float(b)) for b in betas]

    for b in betas:
        bf = float(b)
        t = math.exp(bf)
        # L=2 ring
        wp, wm = math.exp(2.0 * gamma), math.exp(-2.0 * gamma)
        a11, a12 = wp * (t**2 + t**-2), 2.0 * wp
        a21, a22 = 2.0 * wm, wm * (t**2 + t**-2)
        tr = a11 + a22
        disc = math.sqrt((a11 - a22) ** 2 + 4.0 * a12 * a21)
        l1 = 0.5 * (tr + disc)
        l2e = 0.5 * (tr - disc)
        l1o = wp * (t**2 - t**-2)
        r_l2_true.append(max(l1o, l2e) / l1)
        r_l2_even.append(l2e / l1)
        hopf_l2.append(math.tanh(2.0 * bf))

        # L=3 ring
        l1_3, l2_3, l2e_3, *_ = exact_L3_ring(bf, gamma)
        r_l3_true.append(l2_3 / l1_3)
        r_l3_even.append(l2e_3 / l1_3)
        hopf_l3.append(math.tanh(3.0 * bf))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.55), dpi=300)

    ax1.plot(betas, hopf_l2, "--", color="#c0392b", lw=1.7, label=r"Hopf bound $\tanh(2\beta)$")
    ax1.plot(betas, r_l2_true, "-", color="#1b4f72", lw=2.0, label=r"True odd-sector $\lambda_2/\lambda_1$")
    ax1.plot(betas, decoupled, ":", color="#555555", lw=1.4, label=r"Decoupled $\tanh(\beta)$ ($\gamma=0$)")
    ax1.plot(betas, r_l2_even, "-.", color="#2e8b57", lw=1.6, label=r"Even-sector $\lambda_2^{\mathrm{even}}/\lambda_1$")
    ax1.set_xlabel(r"Temporal coupling $\beta$")
    ax1.set_ylabel(r"Spectral ratio $\lambda_k / \lambda_1$")
    ax1.set_title(r"(a) $L=2$ Coupled Ring ($\gamma = \frac{1}{4}\ln 3$)")
    ax1.set_xlim(0.08, 1.15)
    ax1.set_ylim(0.0, 1.02)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    ax2.plot(betas, hopf_l3, "--", color="#c0392b", lw=1.7, label=r"Hopf bound $\tanh(3\beta)$")
    ax2.plot(betas, r_l3_true, "-", color="#1b4f72", lw=2.0, label=r"True odd-sector $\lambda_2/\lambda_1$")
    ax2.plot(betas, decoupled, ":", color="#555555", lw=1.4, label=r"Decoupled $\tanh(\beta)$ ($\gamma=0$)")
    ax2.plot(betas, r_l3_even, "-.", color="#2e8b57", lw=1.6, label=r"Even-sector $\lambda_2^{\mathrm{even}}/\lambda_1$")
    b_w3 = math.log(2.0)
    l1_w3, l2_w3, l2e_w3, *_ = exact_L3_ring(b_w3, gamma)
    ax2.scatter([b_w3, b_w3], [l2_w3 / l1_w3, l2e_w3 / l1_w3], color="#8e44ad", s=30, zorder=5,
                label=r"Witness W3 ($\beta = \ln 2$)")
    ax2.set_xlabel(r"Temporal coupling $\beta$")
    ax2.set_ylabel(r"Spectral ratio $\lambda_k / \lambda_1$")
    ax2.set_title(r"(b) $L=3$ Coupled Ring ($\gamma = \frac{1}{4}\ln 3$)")
    ax2.set_xlim(0.08, 1.15)
    ax2.set_ylim(0.0, 1.02)
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_spectral_gap_vs_hopf.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated 2 vector PDF figures successfully.")
