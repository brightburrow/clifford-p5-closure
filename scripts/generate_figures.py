#!/usr/bin/env python3
"""
Publication-Grade Figure Generator for Clifford Hierarchy P^5 Closure.

BrightBurrow Labs (2026).

Reads 100% of plotted numerical values directly from `results/audit_results.json`
(zero hardcoded numbers) and renders three publication-grade figures in both
vector PDF and 300-DPI PNG formats inside `paper/figures/`:

  1. fig1_density_landscape.{pdf,png}
  2. fig2_separation_and_wire_collision.{pdf,png}
  3. fig3_block_diagonal_landscape.{pdf,png}
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
import numpy as np


REPO_ROOT = Path(__file__).resolve().parent.parent
AUDIT_PATH = REPO_ROOT / "results" / "audit_results.json"
FIG_DIR = REPO_ROOT / "paper" / "figures"

# Colorblind-safe academic palette (Okabe-Ito / Tol inspired)
NAVY = "#1B3B6F"
VERMILION = "#C83E2B"
TEAL = "#1A8A7D"
AMBER = "#D97B1E"
PURPLE = "#6A4C93"
CHARCOAL = "#222831"
MUTED = "#5C677D"
LIGHT_BG = "#F8FAFC"
TEAL_BG = "#EBF7F5"
RED_BG = "#FDF0EE"
NAVY_BG = "#EEF3FA"
AMBER_BG = "#FEF6EB"


def configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
            "mathtext.fontset": "stix",
            "axes.edgecolor": CHARCOAL,
            "axes.linewidth": 0.9,
            "axes.labelsize": 11,
            "axes.titlesize": 12.2,
            "xtick.labelsize": 10,
            "ytick.labelsize": 10,
            "legend.fontsize": 9.0,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.10,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )


def save_fig(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    fig.savefig(png_path, dpi=300)
    plt.close(fig)
    print(f"  Saved {pdf_path.relative_to(REPO_ROOT)} and {png_path.relative_to(REPO_ROOT)}")


def fmt_sci_tex(val: float, sig: int = 2) -> str:
    """Format a float in clean LaTeX scientific notation, e.g. 2.48 \\times 10^{-8}."""
    exp = int(math.floor(math.log10(abs(val))))
    mant = val / (10.0**exp)
    return rf"{mant:.{sig}f} \times 10^{{{exp}}}"


# ==============================================================================
# FIGURE 1: PRIME-DEPENDENT DENSITY LANDSCAPE mu_3(V)
# ==============================================================================

def make_fig1(audit: Dict[str, Any]) -> None:
    consts = audit["separation_and_constants"]["analytic_constants"]
    landscape: List[Dict[str, Any]] = consts["density_landscape"]
    hc = audit["headline_constants"]
    sp_sweep = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "Sp2m_F2_phase_transition_sweep"
    ]
    vacuum_lo, vacuum_hi = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "empirical_vacuum_qubit_interval"
    ]
    vacuum_hits = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "empirical_vacuum_qubit_hits_strictly_inside"
    ]
    vp7_gens_pass = audit["odd_prime_witnesses"]["V_p_7"]["primes"]["5"]["generators_pass"]
    vp7_gens_tot = audit["odd_prime_witnesses"]["V_p_7"]["primes"]["5"]["generators_total"]
    p32_ic_str = hc["p32_ic_qubit"]

    primes = [row["p"] for row in landscape]
    x = np.arange(len(primes), dtype=float)
    semi_y = np.array([row["semi_clifford_ceiling"] for row in landscape], dtype=float)
    attained_y = np.array([row["attained_mu3"] for row in landscape], dtype=float)
    p32_y = np.array([row["P32_ceiling"] for row in landscape], dtype=float)
    tau_y = np.array([row["thm9_block_diag_threshold_tau_p"] for row in landscape], dtype=float)

    # Assert exact sharp match between P^(3),2_p ceiling and attained witnesses for all odd primes p >= 3
    for row in landscape:
        if row["p"] >= 3:
            assert row["P32_exact_sharp_match"], f"Expected exact sharp match at p={row['p']}"

    fig, ax = plt.subplots(figsize=(10.2, 6.0))

    # Subtle shaded region above tau_p (Theorem 9 / Theorem 13 block-diagonal & World-2 elimination)
    ax.fill_between(
        x,
        tau_y,
        np.ones_like(tau_y),
        color=PURPLE,
        alpha=0.08,
        zorder=1,
        label=rf"Thm. 9 / Thm. 13 block-diag & World-2 elimination ($\tau_p^{{\mathrm{{W2}}}} = {hc['tau_w2_p2']},\, {hc['tau_w2_p3']},\, {hc['tau_w2_p5']},\, {hc['tau_w2_p7plus']}$)",
    )

    # Shaded empirical vacuum at p = 2 on (3/4, 1)
    vac_rect = mpatches.Rectangle(
        (-0.25, vacuum_lo),
        0.50,
        vacuum_hi - vacuum_lo,
        facecolor=VERMILION,
        alpha=0.14,
        edgecolor=VERMILION,
        linewidth=1.1,
        linestyle="--",
        hatch="///",
        zorder=2,
    )
    ax.add_patch(vac_rect)

    # C^(4)_p boundary at mu_3 = 1
    ax.axhline(1.0, color=CHARCOAL, linewidth=1.15, linestyle=":", zorder=2)
    ax.text(
        5.40,
        1.018,
        rf"$\mu_3 = 1 \Leftrightarrow V \in \mathcal{{C}}^{{(4)}}_p$  (v2.0.0: ALL odd $p\geq 3$ closed at $1-\eta_{{\mathrm{{FO}}}}(p)$; qubit $\mathsf{{GSC}}_2$: $1-2^{{-{hc['qubit_gsc_gap_exp']}}}$, SC-$V_0$: $1-2^{{-{hc['qubit_qsc_gap_exp']}}}$)",
        fontsize=8.1,
        color=CHARCOAL,
        ha="right",
        va="bottom",
    )

    # 1. Theorem 9 block-diagonal threshold tau_p
    ax.plot(
        x,
        tau_y,
        color=PURPLE,
        linestyle="-.",
        linewidth=2.0,
        marker="D",
        markersize=6.5,
        markerfacecolor="white",
        markeredgewidth=1.8,
        zorder=4,
        label=r"Universal block-diagonal threshold $\tau_p$ (Thm. 9)",
    )

    # 2. Theorem 7 attained witnesses (vermilion solid + filled star)
    ax.plot(
        x,
        attained_y,
        color=VERMILION,
        linestyle="-",
        linewidth=2.5,
        marker="*",
        markersize=12.6,
        markeredgecolor="white",
        markeredgewidth=0.55,
        zorder=6,
        label=rf"Attained non-$\mathcal{{C}}^{{(4)}}_p$ witnesses: ${landscape[0]['attained_exact']}$ ($p=2$), $\frac{{2p-1}}{{p^2}}$ ($p\geq 3$) (Thm. 7)",
    )

    # 3. Theorem 8(3) EXACT SHARP P^(3),2_p ceiling (open amber squares framing stars identically for p >= 3!)
    ax.plot(
        x,
        p32_y,
        color=AMBER,
        linestyle="--",
        linewidth=2.1,
        marker="s",
        markersize=10.5,
        markerfacecolor="none",
        markeredgecolor=AMBER,
        markeredgewidth=2.1,
        zorder=7,
        label=rf"$\mathcal{{P}}^{{(3),2}}_p$ ceiling: ${p32_ic_str}$ ($p=2$ ic), EXACT sharp $\frac{{2p-1}}{{p^2}}$ ($p\geq 3$) (Thm. 8(3))",
    )

    # 4. Theorem 8(1) semi-Clifford ceiling 1/p
    ax.plot(
        x,
        semi_y,
        color=TEAL,
        linestyle="-",
        linewidth=2.0,
        marker="^",
        markersize=7.0,
        zorder=5,
        label=r"Proved semi-Clifford ceiling $1/p$ (Thm. 8(1), sharp)",
    )

    # Exact qubit P^(3),2,ic label cleanly to the left of the p=2 amber square
    ax.text(
        x[0] - 0.16,
        p32_y[0] + 0.012,
        rf"${landscape[0]['P32_exact']}$",
        color="#9E5409",
        fontsize=8.8,
        ha="right",
        va="center",
        fontweight="bold",
        zorder=8,
    )

    # tau_p labels — all derived directly from JSON (zero hardcoded numbers!)
    for i, row in enumerate(landscape):
        t_raw = row["thm9_tau_exact"]
        if "sqrt" in t_raw:
            t_str = rf"$\approx {row['thm9_block_diag_threshold_tau_p']:.3f}$"
        else:
            t_str = rf"${t_raw}$"
        if i == 0:
            dx, dy, ha_t, va_t = -0.16, -0.012, "right", "center"
        else:
            dx, dy, ha_t, va_t = 0.0, -0.040, "center", "top"
        ax.text(
            x[i] + dx,
            tau_y[i] + dy,
            t_str,
            color=PURPLE,
            fontsize=8.6,
            ha=ha_t,
            va=va_t,
            fontweight="bold",
            zorder=7,
        )

    # Attained witness + exact P^(3),2_p match labels
    for i, row in enumerate(landscape):
        if i == 0:
            dx, dy, ha_a, va_a = -0.15, -0.042, "right", "top"
        else:
            dx, dy, ha_a, va_a = 0.0, 0.042, "center", "bottom"
        ax.text(
            x[i] + dx,
            attained_y[i] + dy,
            rf"${row['attained_exact']}$",
            color=VERMILION,
            fontsize=9.3,
            ha=ha_a,
            va=va_a,
            fontweight="bold",
            zorder=8,
        )

    # Semi-Clifford 1/p labels cleanly below triangles
    for i, row in enumerate(landscape):
        ax.text(
            x[i],
            semi_y[i] - 0.036,
            rf"${row['semi_clifford_exact']}$",
            color="#116359",
            fontsize=8.6,
            ha="center",
            va="top",
            zorder=7,
        )

    # Callout for Qubit Empirical Vacuum — placed cleanly in upper-middle open lavender space
    ax.annotate(
        f"Qubit empirical vacuum on $({landscape[0]['attained_exact']}, 1)$\n"
        f"{vacuum_hits} hits across {sp_sweep['total_trials']:,} Sp trials + T4 GPU\n"
        f"({sp_sweep['hits_at_3_4']:,} at ${landscape[0]['attained_exact']}$; {sp_sweep['hits_in_C4']:,} in "
        + r"$\mathcal{C}^{(4)}$)",
        xy=(0.25, 0.875),
        xytext=(1.22, 0.918),
        fontsize=7.9,
        color=VERMILION,
        ha="left",
        va="center",
        bbox=dict(
            boxstyle="round,pad=0.34",
            facecolor=RED_BG,
            edgecolor=VERMILION,
            linewidth=0.95,
        ),
        arrowprops=dict(
            arrowstyle="-|>",
            mutation_scale=12,
            color=VERMILION,
            lw=1.15,
            connectionstyle="arc3,rad=0.12",
        ),
        zorder=8,
    )

    # v2.0.0 Full Odd-Prime & Qubit Closure Badge in upper-right open space
    ax.text(
        5.36,
        0.892,
        r"v2.0.0 FULL CLOSURE (Thms. 13–17)" + "\n"
        + rf"ALL odd $p \geq 3$: 100% closed ($D_{{\mathrm{{FO}}}}(3)={hc['odd_fo_D_3']}$, $D_{{\mathrm{{FO}}}}(5)={hc['odd_fo_D_5']}$)" + "\n"
        + rf"Qubits $p=2$: $\mathsf{{GSC}}_2$ ($1-2^{{-{hc['qubit_gsc_gap_exp']}}}$) & SC-$V_0$ ($1-2^{{-{hc['qubit_qsc_gap_exp']}}}$)",
        fontsize=7.85,
        color="#116359",
        fontweight="bold",
        ha="right",
        va="center",
        bbox=dict(
            boxstyle="round,pad=0.35",
            facecolor=TEAL_BG,
            edgecolor=TEAL,
            linewidth=1.05,
        ),
        zorder=8,
    )

    # Highlight callout for EXACT SHARP P^(3),2_p == (2p-1)/p^2 match for all odd p >= 3!
    ax.annotate(
        r"EXACT SHARP MATCH (Thm. 8(3))" + "\n"
        r"Proved $\mathcal{P}^{(3),2}_p$ ceiling $= \frac{2p-1}{p^2}$" + "\n"
        r"overlaps $V_{5/9},\, V_p^{(7)}$ with zero gap",
        xy=(3.06, p32_y[3] + 0.020),
        xytext=(3.28, 0.505),
        fontsize=8.3,
        color="#9E5409",
        fontweight="bold",
        ha="left",
        va="center",
        bbox=dict(
            boxstyle="round,pad=0.36",
            facecolor=AMBER_BG,
            edgecolor=AMBER,
            linewidth=1.0,
        ),
        arrowprops=dict(
            arrowstyle="-|>",
            mutation_scale=12,
            color=AMBER,
            lw=1.2,
            connectionstyle="arc3,rad=-0.12",
        ),
        zorder=8,
    )

    # Witness callouts — cleanly placed in open white regions with ZERO overlaps!
    ax.annotate(
        r"$V_{\mathrm{tiny}},\, V_{\mathrm{3q,new}}$" + "\n" + r"$V_5,\, V^{(3)}$",
        xy=(0.04, attained_y[0] - 0.015),
        xytext=(0.18, 0.565),
        fontsize=8.2,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )
    ax.annotate(
        r"$V_{5/9},\, V_3^{(7)}$" + "\n(refutes De Silva $k=3$)",
        xy=(1.05, attained_y[1] + 0.018),
        xytext=(1.32, 0.648),
        fontsize=8.2,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )
    ax.annotate(
        r"Universal 7-qudit $V_p^{(7)}$"
        + "\n"
        + rf"({vp7_gens_pass}/{vp7_gens_tot} gens pass, $\forall p \geq 3$)",
        xy=(2.05, attained_y[2] + 0.018),
        xytext=(2.18, 0.510),
        fontsize=8.1,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )

    xlabels = [
        f"$p = {row['p']}$\n(qubits)"
        if row["p"] == 2
        else (f"$p = {row['p']}$\n(qutrits)" if row["p"] == 3 else f"$p = {row['p']}$")
        for row in landscape
    ]
    ax.set_xticks(x)
    ax.set_xticklabels(xlabels)
    ax.set_xlim(-0.56, 5.45)
    ax.set_ylim(0.0, 1.09)
    ax.set_ylabel(r"Good-Pauli Density $\mu_3(V) = |S_3(V)| / p^{2n}$")
    ax.set_xlabel(r"Prime Local Dimension $p$", labelpad=8)
    ax.set_title(
        r"Prime-Dependent Density Landscape $\mu_3(V)$ for Non-$\mathcal{C}^{(4)}_p$ Unitaries",
        fontweight="bold",
        pad=10,
    )
    ax.grid(True, axis="y", linestyle=":", alpha=0.45, color=MUTED)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # Legend placed cleanly below xlabel with ample clearance
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.5, -0.175),
        ncol=2,
        frameon=True,
        facecolor=LIGHT_BG,
        edgecolor="#CBD5E1",
        framealpha=0.97,
        columnspacing=1.2,
    )

    fig.subplots_adjust(bottom=0.25, top=0.91, left=0.08, right=0.98)
    save_fig(fig, "fig1_density_landscape")


# ==============================================================================
# FIGURE 2: (a) P^(3),m SEPARATION ZERO n-DECAY  |  (b) WIRE-COLLISION CHASM
# ==============================================================================

def make_fig2(audit: Dict[str, Any]) -> None:
    sep_d2 = audit["empirical_census_and_gpu"]["combined_separation_series"]["d2_n1_to_n9"]
    sep_d3 = audit["empirical_census_and_gpu"]["combined_separation_series"]["d3_n1_to_n4"]
    consts = audit["separation_and_constants"]["analytic_constants"]
    wc = audit["refutation_witnesses"]["wire_collision_scaling"]
    v7 = audit["refutation_witnesses"]["qubit_7q_V7"]

    gap_p3star_p3 = consts["non_adjoint_P3star_P3_gap"]  # 2^{-3/2}
    gap_p3_3 = consts["non_adjoint_P3_3_gap"]  # 2^{-5/2}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 5.0))

    # ---------- Panel (a): P^(3),m Separation vs n ----------
    n2 = np.array([int(k) for k in sorted(sep_d2.keys(), key=int)])
    d2_m2 = np.array([sep_d2[str(n)]["m2"] for n in n2])
    d2_m4 = np.array([sep_d2[str(n)]["m4"] for n in n2])
    d2_m6 = np.array([sep_d2[str(n)]["m6"] for n in n2])

    n3 = np.array([int(k) for k in sorted(sep_d3.keys(), key=int)])
    d3_m2 = np.array([sep_d3[str(n)]["m2"] for n in n3])
    d3_m4 = np.array([sep_d3[str(n)]["m4"] for n in n3])
    d3_m6 = np.array([sep_d3[str(n)]["m6"] for n in n3])

    # Analytic non-adjoint lower bounds (Theorems 1 & 2(a))
    ax1.axhline(
        gap_p3star_p3,
        color=NAVY,
        linestyle=":",
        linewidth=1.6,
        alpha=0.85,
        zorder=2,
    )
    # Placed cleanly in the white channel between y=0.354 and y=0.293 at n=6..9!
    ax1.text(
        8.98,
        gap_p3star_p3 - 0.011,
        rf"Thm. 1: $2^{{-3/2}} \approx {gap_p3star_p3:.3f}$",
        color=NAVY,
        fontsize=8.1,
        ha="right",
        va="top",
        bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.85),
        zorder=7,
    )

    ax1.axhline(
        gap_p3_3,
        color=VERMILION,
        linestyle="--",
        linewidth=1.6,
        alpha=0.85,
        zorder=2,
    )
    ax1.text(
        8.98,
        gap_p3_3 - 0.016,
        rf"Thm. 2(a) ($\mathcal{{P}}^{{(3),3}}$ bypass): $2^{{-5/2}} \approx {gap_p3_3:.3f}$",
        color=VERMILION,
        fontsize=8.1,
        ha="right",
        va="top",
        zorder=7,
    )
    ax1.axhspan(0.0, gap_p3_3, color=VERMILION, alpha=0.06, zorder=1)

    # Plot d=2 series
    ax1.plot(n2, d2_m2, color=NAVY, marker="o", markersize=5.8, lw=1.9, label=r"$d=2,\; m=2$", zorder=5)
    ax1.plot(n2, d2_m4, color=TEAL, marker="s", markersize=5.5, lw=1.9, label=r"$d=2,\; m=4$", zorder=5)
    ax1.plot(n2, d2_m6, color=VERMILION, marker="D", markersize=5.8, lw=2.0, label=r"$d=2,\; m=6$", zorder=6)

    # Plot d=3 series (open markers, dashed lines)
    ax1.plot(
        n3,
        d3_m2,
        color=PURPLE,
        linestyle="--",
        marker="o",
        markersize=6.2,
        markerfacecolor="white",
        markeredgewidth=1.7,
        lw=1.7,
        label=r"$d=3,\; m=2$",
        zorder=4,
    )
    ax1.plot(
        n3,
        d3_m4,
        color=AMBER,
        linestyle="--",
        marker="s",
        markersize=6.0,
        markerfacecolor="white",
        markeredgewidth=1.7,
        lw=1.7,
        label=r"$d=3,\; m=4$",
        zorder=4,
    )
    ax1.plot(
        n3,
        d3_m6,
        color="#8B3A62",
        linestyle="--",
        marker="D",
        markersize=6.0,
        markerfacecolor="white",
        markeredgewidth=1.7,
        lw=1.7,
        label=r"$d=3,\; m=6$",
        zorder=4,
    )

    ax1.annotate(
        rf"$n=1$ exh.: {d2_m6[0]:.4f}",
        xy=(1.04, d2_m6[0]),
        xytext=(1.85, 0.225),
        fontsize=8.1,
        color=VERMILION,
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
    )

    ax1.set_xticks(range(1, 10))
    ax1.set_xlim(0.6, 9.35)
    ax1.set_ylim(0.08, 1.08)
    ax1.set_xlabel(r"Number of Qudits $n$ (dimension $N = d^n$ up to $512$)")
    ax1.set_ylabel(r"Min Nonzero $\mathrm{dist}_2(U, \mathbb{T}I)$")
    ax1.set_title(r"(a) $\mathcal{P}^{(3),m}$ Uniform Separation: Zero $n$-Decay", fontweight="bold", pad=9)
    ax1.grid(True, linestyle=":", alpha=0.4, color=MUTED)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(
        loc="upper right",
        ncol=2,
        frameon=True,
        facecolor=LIGHT_BG,
        edgecolor="#CBD5E1",
        fontsize=8.3,
        columnspacing=0.9,
        handlelength=1.8,
    )

    # ---------- Panel (b): Local Subgroup Density -> 1 vs Global Collapse ----------
    local_sub = wc["local_subgroup_density"]
    gc = wc["global_collapse"]

    m_vals = np.array([row["m"] for row in local_sub["2"]], dtype=float)
    loc_p2 = np.array([row["local_density"] for row in local_sub["2"]], dtype=float)
    loc_p3 = np.array([row["local_density"] for row in local_sub["3"]], dtype=float)
    loc_p5 = np.array([row["local_density"] for row in local_sub["5"]], dtype=float)

    ax2.axhline(1.0, color=CHARCOAL, linestyle=":", linewidth=1.1, zorder=2)

    ax2.plot(
        m_vals,
        loc_p2,
        color=NAVY,
        marker="o",
        markersize=5.8,
        lw=2.1,
        label=r"Local $p=2$: $1 - 2^{-m}$ (Thm. 6(4))",
        zorder=5,
    )
    ax2.plot(
        m_vals,
        loc_p3,
        color=VERMILION,
        marker="s",
        markersize=5.8,
        lw=2.1,
        label=r"Local $p=3$: $1 - 2\cdot 3^{-m}$",
        zorder=5,
    )
    ax2.plot(
        m_vals,
        loc_p5,
        color=TEAL,
        marker="^",
        markersize=6.2,
        lw=2.1,
        label=r"Local $p=5$: $1 - 4\cdot 5^{-m}$",
        zorder=5,
    )

    ax2.axhspan(0.0, 0.56, color=AMBER, alpha=0.07, zorder=1)
    q4_left = gc["qubit_4q_exact_T2dag_V0"]["mu3"]
    q4_conj = gc["qubit_4q_exact_T2dag_V0_T2"]["mu3"]
    q7_wc = gc["qubit_7q_sampled_T3dag_V0_T3"]["mu3_est"]
    q5_3 = gc["qutrit_5q_sampled_T2dag_V0_T2"]["mu3_est"]
    v7_global = v7["global_mu3"]

    ax2.axhline(q4_left, color=NAVY, linestyle="--", linewidth=1.15, alpha=0.60, zorder=2)
    ax2.axhline(q5_3, color=VERMILION, linestyle="--", linewidth=1.15, alpha=0.70, zorder=2)

    ax2.scatter(
        [3.0],
        [v7_global],
        color=PURPLE,
        marker="P",
        s=95,
        edgecolor="white",
        linewidth=0.7,
        zorder=7,
        label=rf"Global $V_7$ ($p={v7['p']}$, $n={v7['n']}$): $\mu_3 = {v7['global_mu3_exact']}$",
    )
    ax2.scatter(
        [3.0, 3.0, 4.0],
        [q4_left, q4_conj, q7_wc],
        color=NAVY,
        marker="v",
        s=78,
        edgecolor="white",
        linewidth=0.7,
        zorder=7,
        label=r"Global wire-collision ($p=2$, $n=4,7$)",
    )
    ax2.scatter(
        [3.0],
        [q5_3],
        color=VERMILION,
        marker="X",
        s=90,
        edgecolor="white",
        linewidth=0.7,
        zorder=7,
        label=r"Global wire-collision ($p=3$, $n=5$)",
    )

    ax2.annotate(
        "",
        xy=(3.0, v7_global + 0.03),
        xytext=(3.0, loc_p2[0] - 0.03),
        arrowprops=dict(arrowstyle="->", color=CHARCOAL, lw=1.45, ls="--"),
        zorder=6,
    )
    ax2.text(
        3.18,
        0.705,
        "Global embedding\ncollapse",
        fontsize=8.3,
        color=CHARCOAL,
        fontweight="bold",
        ha="left",
        va="center",
    )

    ax2.annotate(
        rf"$V_7$ global: {v7_global:.5f} (${v7['global_mu3_exact']}$)",
        xy=(3.07, v7_global),
        xytext=(3.88, 0.505),
        fontsize=8.1,
        color=PURPLE,
        fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=PURPLE, lw=0.95),
    )
    ax2.annotate(
        rf"4q $T_2^* V_0$: {q4_left:.3f} (max $p=2$ WC)",
        xy=(3.07, q4_left),
        xytext=(4.15, 0.405),
        fontsize=8.0,
        color=NAVY,
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95),
    )
    ax2.annotate(
        rf"4q $T_2^* V_0 T_2$: {q4_conj:.4f}",
        xy=(3.07, q4_conj),
        xytext=(4.15, 0.255),
        fontsize=8.0,
        color=NAVY,
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95),
    )
    ax2.annotate(
        rf"7q $T_3^* V_0 T_3$: {q7_wc:.4f}",
        xy=(4.07, q7_wc + 0.004),
        xytext=(4.95, 0.165),
        fontsize=8.0,
        color=NAVY,
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95),
    )
    ax2.annotate(
        rf"5-qutrit WC: {q5_3:.4f} (parity obstr.)",
        xy=(3.08, q5_3),
        xytext=(4.52, 0.046),
        fontsize=8.0,
        color=VERMILION,
        fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
    )

    ax2.set_xticks(m_vals)
    ax2.set_xticklabels([f"{int(m)}\n($r={int(m)-1}$)" for m in m_vals])
    ax2.set_xlim(2.65, 8.35)
    ax2.set_ylim(-0.03, 1.07)
    ax2.set_xlabel(r"Cube Dimension $m = r + 1$ ($n = p^r$ qudits)")
    ax2.set_ylabel(r"$\mathcal{C}^{(3)}_p$ Density (Local Subgroup vs. Global $\mu_3$)")
    ax2.set_title(r"(b) Wire-Collision $(\star_m)$ Refutation vs. Global Collapse", fontweight="bold", pad=9)
    ax2.grid(True, linestyle=":", alpha=0.4, color=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(
        loc="center right",
        bbox_to_anchor=(0.99, 0.72),
        frameon=True,
        facecolor=LIGHT_BG,
        edgecolor="#CBD5E1",
        fontsize=7.9,
    )

    fig.tight_layout(w_pad=2.4)
    save_fig(fig, "fig2_separation_and_wire_collision")


# ==============================================================================
# FIGURE 3: 99% P^5 REDUCTION PIPELINE & BLOCK-DIAGONAL CLOSURE FRONTIER
# ==============================================================================

def add_box(
    ax: plt.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    title: str,
    body_lines: List[str],
    facecolor: str,
    edgecolor: str,
    title_color: str = CHARCOAL,
    title_size: float = 9.4,
    body_size: float = 8.1,
    lw: float = 1.4,
    linestyle: str = "-",
    pad: float = 0.006,
    title_offset: float = 0.014,
    body_top_offset: float = 0.046,
    body_bot_offset: float = 0.014,
) -> None:
    patch = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle=f"round,pad={pad},rounding_size=0.014",
        facecolor=facecolor,
        edgecolor=edgecolor,
        linewidth=lw,
        linestyle=linestyle,
        zorder=3,
    )
    ax.add_patch(patch)
    title_y = y + h - title_offset
    ax.text(
        x + w / 2.0,
        title_y,
        title,
        ha="center",
        va="top",
        fontsize=title_size,
        fontweight="bold",
        color=title_color,
        zorder=5,
    )
    n_lines = len(body_lines)
    top_body = y + h - body_top_offset
    bot_body = y + body_bot_offset
    if n_lines == 1:
        ys = [(top_body + bot_body) / 2.0]
    else:
        ys = np.linspace(top_body, bot_body, n_lines)
    for line, ly in zip(body_lines, ys):
        ax.text(
            x + w / 2.0,
            float(ly),
            line,
            ha="center",
            va="center",
            fontsize=body_size,
            color=CHARCOAL,
            zorder=5,
        )


def add_arrow(
    ax: plt.Axes,
    xy_start: tuple,
    xy_end: tuple,
    label: str = "",
    label_pos: tuple = (0.0, 0.0),
    color: str = NAVY,
    lw: float = 1.9,
    ls: str = "-",
    rad: float = 0.0,
) -> None:
    arr = FancyArrowPatch(
        xy_start,
        xy_end,
        arrowstyle="-|>,head_length=6.5,head_width=4.0",
        color=color,
        linewidth=lw,
        linestyle=ls,
        connectionstyle=f"arc3,rad={rad}",
        zorder=4,
    )
    ax.add_patch(arr)
    if label:
        ax.text(
            label_pos[0],
            label_pos[1],
            label,
            ha="center",
            va="center",
            fontsize=8.1,
            fontweight="bold",
            color=color,
            bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.92),
            zorder=6,
        )


def make_fig3(audit: Dict[str, Any]) -> None:
    consts = audit["separation_and_constants"]["analytic_constants"]
    landscape = consts["density_landscape"]
    hc = audit["headline_constants"]
    v59 = audit["odd_prime_witnesses"]["V_5_9"]
    sp_sweep = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "Sp2m_F2_phase_transition_sweep"
    ]
    w1_res = audit["v2_world1_collapse"]
    q_gsc = audit["v2_qubit_gsc_m1"]
    fo_res = audit["v2_final_odd_master"]
    qsc_res = audit["v2_qubit_sc_v0_and_m2b"]
    op1 = qsc_res["open_problem_1_obstructions"]

    sp_trials = sp_sweep["total_trials"]
    sp_vac = sp_sweep["hits_in_3_4_to_1"]
    eps5_ratio = consts["thm2b_eps5_over_eta"]
    f_gap_num, f_gap_den = consts["thm3a_F_C4_upper_bound_exact"].split("/")
    C4_val = consts["C4_2605_26983"]
    sing_cnt = q_gsc["singular_Lw_p2_witness"]["singular_count"]
    sing_tot = q_gsc["singular_Lw_p2_witness"]["total_w"]
    tlb = q_gsc["three_layer_bootstrap_n8"]
    l1_b, l2_b, l3_b = tlb["layer1_bound"], tlb["layer2_bound"], tlb["layer3_bound"]
    conj_tot = w1_res["exact_conjugation_law_total_checks"]
    p_lo, p_hi = fo_res["all_168_odd_primes_audit"]["prime_range"]
    o8_wit = op1["five_qubit_ord8_witness"]
    o8_m = o8_wit["m"]
    o8_sp_dim = 2 * o8_m
    o8_max_ord = o8_wit["g2H_max_order"]
    ord8_cnt = o8_wit["g2H_ord8_count"]
    ord8_tot = o8_wit["total_u"]

    fig, ax = plt.subplots(figsize=(14.0, 9.2))
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    ax.text(
        0.5,
        0.992,
        r"Complete v2.0.0 Resolution of the $99\%$ $P^5$ Inverse Problem (All Odd Primes Closed; Sole Qubit Non-SC Corner)",
        ha="center",
        va="top",
        fontsize=12.9,
        fontweight="bold",
        color=CHARCOAL,
    )

    # ---------- TIER 1: UNIVERSAL REDUCTION SPINE (y = 0.775 .. 0.945) ----------
    y_top = 0.775
    h_top = 0.170

    add_box(
        ax,
        0.015,
        y_top,
        0.266,
        h_top,
        title=r"1. Obstacle 2 Bypass & Equivalence (Thms. 1–3)",
        body_lines=[
            r"$U \in U(p^n)$ (any prime $p \geq 2$, $n \geq 1$); $\|U\|_{P^5}^{32} \geq 1 - \varepsilon$",
            rf"$\mathcal{{P}}^{{(3),3}}$ gap $2^{{-5/2}}$ bypasses $\mathcal{{P}}^{{(3),6}}$ (Thms. 1–2); $C_4 = {C4_val:,}$",
            rf"$\exists W$: $|\langle U, W\rangle|^2 \geq 1 - (8C_4/\eta)\varepsilon$, $\mu_3(W) \geq 1 - \eta$ ($\varepsilon < {fmt_sci_tex(eps5_ratio)}\eta$)",
            rf"Thm. 3 ($F_{{\mathcal{{C}}^{{(4)}}}} \leq {f_gap_num}/{f_gap_den}$): $\mu_3$-closure $\Leftrightarrow$ $99\%$ $P^5$ & $O(1/\varepsilon)$ tester",
        ],
        facecolor=NAVY_BG,
        edgecolor=NAVY,
        title_color=NAVY,
        title_size=8.45,
        body_size=7.3,
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.014,
    )

    add_box(
        ax,
        0.358,
        y_top,
        0.268,
        h_top,
        title=r"2. Block-Diagonal & Uniformity (Thms. 9, 11)",
        body_lines=[
            r"$\mu_3(W) > \tau_p \Rightarrow S_1(W) \neq \{0\} \Rightarrow$ max. $\mathcal{M}_r$-normalizer $V$ ($1 \leq r \leq n$)",
            r"$V \sim_C (\Pi \otimes I_m)\bigoplus_u |u\rangle\langle u| \otimes V_u$, $\Pi \in S_{p^r}$ (arbitrary)",
            rf"Block-Uniformity ($\mu_3 > {hc['block_uniformity_threshold']}$): $S_k(V_u) = S_k(V_0)$ across all blocks",
            r"Dichotomy: World 2 ($V_u \notin \mathcal{C}^{(4)}$) vs. World 1 ($V_u \in \mathcal{C}^{(4)}$)",
        ],
        facecolor="#F3EFFA",
        edgecolor=PURPLE,
        title_color=PURPLE,
        title_size=8.45,
        body_size=7.3,
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.014,
    )

    add_box(
        ax,
        0.698,
        y_top,
        0.287,
        h_top,
        title=r"3. Universal World-2 Elimination (Thm. 13, ALL $p \geq 2$)",
        body_lines=[
            rf"Sharp $\tau_p^{{\mathrm{{W2}}}} = ({hc['tau_w2_p2']},\, {hc['tau_w2_p3']},\, {hc['tau_w2_p5']},\, {hc['tau_w2_p7plus']})$ ($p=2,3,5,\geq 7$)",
            r"Quadratic span $L_r \subseteq R_x$ ($0 \notin W_x$) $\Rightarrow$ wire extraction $r \to r+1$",
            r"Contradicts global $\mathcal{M}_r$-maximality $\Rightarrow$ World 2 100% ELIMINATED!",
            r"Cor. 2 ($\Pi$-transfer): Outcome A ($r=n$) or Outcome B ($r<n$)",
        ],
        facecolor=TEAL_BG,
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.4,
        body_size=7.3,
        lw=1.55,
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.014,
    )

    add_arrow(
        ax,
        (0.292, y_top + h_top / 2.0),
        (0.347, y_top + h_top / 2.0),
        label="Thms. 9, 11",
        label_pos=(0.3195, y_top + h_top / 2.0 + 0.036),
        color=PURPLE,
    )
    add_arrow(
        ax,
        (0.637, y_top + h_top / 2.0),
        (0.687, y_top + h_top / 2.0),
        label="Thm. 13",
        label_pos=(0.662, y_top + h_top / 2.0 + 0.036),
        color=TEAL,
    )

    # ---------- BRANCHING ARROWS FROM BOX 3 TO OUTCOME A (LEFT) & OUTCOME B (RIGHT) ----------
    add_arrow(
        ax,
        (0.755, y_top - 0.008),
        (0.220, 0.692),
        label=r"Outcome A ($r = n$): Pure $\mathsf{GSC}_p(n)$",
        label_pos=(0.455, 0.736),
        color=TEAL,
        lw=2.0,
    )
    add_arrow(
        ax,
        (0.865, y_top - 0.008),
        (0.745, 0.692),
        label=r"Outcome B ($1 \leq r < n$): World 1",
        label_pos=(0.882, 0.734),
        color=NAVY,
        lw=2.0,
    )

    # ---------- LEFT BRANCH: OUTCOME A — PURE GSC_p(n) 100% CLOSED ALL PRIMES p >= 2 ----------
    left_frame = FancyBboxPatch(
        (0.015, 0.018),
        0.400,
        0.664,
        boxstyle="round,pad=0.008,rounding_size=0.016",
        facecolor=TEAL_BG,
        edgecolor=TEAL,
        linewidth=1.75,
        zorder=1,
    )
    ax.add_patch(left_frame)
    ax.text(
        0.215,
        0.674,
        r"OUTCOME A ($r = n$): PURE $\mathsf{GSC}_p(n)$ — 100% CLOSED ALL $p \geq 2$",
        ha="center",
        va="top",
        fontsize=8.3,
        fontweight="bold",
        color="#116359",
        zorder=5,
    )

    add_box(
        ax,
        0.029,
        0.452,
        0.372,
        0.186,
        title=r"Theorem 14(1): Qubit $\mathsf{GSC}_2(n)$ — 100% CLOSED",
        body_lines=[
            rf"Arbitrary $V = C_L \widetilde{{D}} \Pi C_R \in \mathsf{{GSC}}_2(n)$: $\mathbf{{\mu_3(V) \leq 1 - 2^{{-{hc['qubit_gsc_gap_exp']}}}}}$",
            rf"$\Pi \in \mathcal{{C}}^{{(4)}}_2(n)$ at $1 - 2^{{-{hc['qubit_gsc_pi_c4_exp']}}}$; bypasses singular $L_w$ ({sing_cnt}/{sing_tot} on $\mathbb{{F}}_2^4$)",
            r"$\mathbb{Z}/8\mathbb{Z}$-Lift Weight Lemma 6 + zero $\mathbb{Z}/16\mathbb{Z}$ cocycle leakage",
            rf"3-layer bilinear bootstrap (Layers ${l1_b}, {l2_b}, {l3_b}$) closes all $n \geq 1$",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.55,
        body_size=7.45,
        lw=1.35,
        title_offset=0.013,
        body_top_offset=0.049,
        body_bot_offset=0.015,
    )

    add_box(
        ax,
        0.029,
        0.236,
        0.372,
        0.192,
        title=r"Theorem 14(2): Odd-Prime $\mathsf{GSC}_p(n)$ — 100% CLOSED",
        body_lines=[
            r"ALL odd primes $p \geq 3$: $\mathbf{\mu_3(V) \leq 1 - \eta_{\mathrm{GSC}}(p)}$ ($D_{\mathrm{GSC}} = 6 + 8 D_\iota$)",
            rf"Addition-chain $D_\iota(3,5,7) = ({hc['odd_gsc_D_iota_3']},{hc['odd_gsc_D_iota_5']},{hc['odd_gsc_D_iota_7']})$ $\Rightarrow D_{{\mathrm{{GSC}}}} = ({hc['odd_gsc_D_gsc_3']},{hc['odd_gsc_D_gsc_5']},{hc['odd_gsc_D_gsc_7']})$",
            r"Exact $L_w^{-1} = L_{\iota(w)} + \widetilde{B}_{\iota(w)}(w, \cdot)$ + $\mathbb{Z}/p^2\mathbb{Z}$ Lemma 8",
            r"Nilpotent quartic cancellation (Lemma 9, $N_3^T H_1 N_2 = 0$) + Linear Collapse",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.55,
        body_size=7.45,
        lw=1.35,
        title_offset=0.013,
        body_top_offset=0.049,
        body_bot_offset=0.015,
    )

    add_box(
        ax,
        0.029,
        0.032,
        0.372,
        0.180,
        title=r"Foundational Ceilings & Refutations (Thms. 5–8, 10–12)",
        body_lines=[
            rf"Exact sharp $\mathcal{{P}}^{{(3),2}}_p$: $\frac{{2p-1}}{{p^2}}$ (odd, matches $V_{{5/9}}, V_p^{{(7)}}$); ${hc['p32_ic_qubit']}$ ($p=2$ ic)",
            rf"$\mathsf{{SC}}_p$: $1/p$; $\mathcal{{F}}_2(k,m)$: $1-2^{{-{hc['odd_f2km_gap_exp']}}}$ (odd), $1-2^{{-{hc['qubit_f2km_gap_exp']}}}$ (qubit)",
            rf"Refuted: $(\star_m), (\mathcal{{L}}_3)$, Lemma A; $V_{{\mathrm{{tiny}}}}$ (${landscape[0]['attained_exact']}$), $V_{{5/9}}$ (${v59['mu3_exact']}$)",
            rf"Qubit vacuum: {sp_vac}/{sp_trials:,} in $({landscape[0]['attained_exact']}, 1)$ (Sp + T4 GPU)",
        ],
        facecolor=LIGHT_BG,
        edgecolor=NAVY,
        title_color=NAVY,
        title_size=8.45,
        body_size=7.35,
        lw=1.1,
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.015,
    )

    # ---------- RIGHT BRANCH: OUTCOME B — 20-LINE WORLD-1 COLLAPSE & 3-WAY RESOLUTION ----------
    right_frame = FancyBboxPatch(
        (0.435, 0.018),
        0.550,
        0.664,
        boxstyle="round,pad=0.008,rounding_size=0.016",
        facecolor=NAVY_BG,
        edgecolor=NAVY,
        linewidth=1.75,
        zorder=1,
    )
    ax.add_patch(right_frame)
    ax.text(
        0.710,
        0.674,
        r"OUTCOME B ($1 \leq r < n$): WORLD 1 — 20-LINE COLLAPSE & COMPLETE CLASSIFICATION",
        ha="center",
        va="top",
        fontsize=8.5,
        fontweight="bold",
        color=NAVY,
        zorder=5,
    )

    # Top Banner Box B0: Theorem 15 (20-Line World-1 Collapse)
    add_box(
        ax,
        0.449,
        0.526,
        0.522,
        0.114,
        title=r"Theorem 15: 20-Line World-1 Collapse (ALL $p \geq 2$) + Lemma 10 ($\mathcal{C}^{(3)}_p \subseteq \mathsf{GSC}_p$)",
        body_lines=[
            rf"Exact Conjugation Law ({conj_tot:,}/{conj_tot:,} checks, $p=2,3,5$) $\Rightarrow H_{{a,h}} \trianglelefteq G_2^{{\mathrm{{full}}}}$ normal $p$-group",
            r"Nonzero $J_{\mathrm{full}} = I_{\mathrm{full}} \cap I_{\mathrm{full}}^\perp \Rightarrow \mathcal{M}_{r+d}$ contradiction unless $I_{\mathrm{full}} = \{0\}$",
            r"Collapses ALL $\mathcal{F}_4, \mathcal{F}_3 \longrightarrow$ $\Pi$-twisted $\mathcal{F}_2 \cdot (I_r \otimes V_0)$ with $V_0 \in \mathcal{C}^{(3)}_p(m)$, $C_y \in \mathcal{C}^{(2)}_p(m)$!",
        ],
        facecolor="white",
        edgecolor=NAVY,
        title_color=NAVY,
        title_size=8.45,
        body_size=7.35,
        lw=1.35,
        title_offset=0.011,
        body_top_offset=0.041,
        body_bot_offset=0.013,
    )

    # Two parallel arrows directly out of Theorem 15 (Box B0): Left = Odd Primes p >= 3, Right = Qubits p = 2!
    add_arrow(
        ax,
        (0.576, 0.518),
        (0.576, 0.486),
        label=r"ALL odd $p \geq 3$",
        label_pos=(0.506, 0.503),
        color=TEAL,
        lw=1.9,
    )
    add_arrow(
        ax,
        (0.844, 0.518),
        (0.844, 0.486),
        label=r"Qubits $p = 2$",
        label_pos=(0.910, 0.503),
        color=NAVY,
        lw=1.9,
    )

    # Left Column (Card B1): ALL ODD PRIMES p >= 3 — 100% UNCONDITIONALLY CLOSED! (Theorem 16)
    add_box(
        ax,
        0.449,
        0.032,
        0.256,
        0.446,
        title=r"ALL ODD PRIMES $p \geq 3$: CLOSED! (Thm. 16)",
        body_lines=[
            r"100% UNCONDITIONALLY CLOSED!",
            r"5-Link Master Theorem:",
            r"$\bullet$ $V_0 = D \in \mathcal{D}^{(3)}_p(m)$ ([Aft26, Thm. 5.6])",
            r"$\bullet$ Exact 9-block symplectic law + Linear Collapse",
            rf"$\bullet$ $\mathbf{{\mu_3(V) \leq 1 - \eta_{{\mathrm{{FO}}}}(p)}}$ ($D_{{\mathrm{{FO}}}} = 178 + 178 D_\iota$):",
            rf"  $p=3$: $D_{{\mathrm{{FO}}}} = {hc['odd_fo_D_3']}$ ($\log_2\eta \approx {hc['odd_fo_log2_eta_3']:.1f}$)",
            rf"  $p=5$: $D_{{\mathrm{{FO}}}} = {hc['odd_fo_D_5']}$ ($\log_2\eta \approx {hc['odd_fo_log2_eta_5']:.1f}$)",
            rf"  {hc['odd_fo_primes_audited']}/{hc['odd_fo_primes_audited']} odd primes ${p_lo} \leq p \leq {p_hi}$ audited",
            r"$\Longrightarrow$ FULL $99\%$ $P^5$ INVERSE THEOREM",
            r"  ($\forall$ odd prime $p \geq 3$, $\forall n \geq 1$)!",
            r"$\Longrightarrow$ $O(1/\varepsilon)$ TOLERANT $\mathcal{C}^{(4)}_p$ TESTER",
            r"  ($\forall$ odd prime $p \geq 3$, $\forall n \geq 1$)!",
        ],
        facecolor=TEAL_BG,
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.25,
        body_size=7.3,
        lw=2.1,
        title_offset=0.015,
        body_top_offset=0.055,
        body_bot_offset=0.018,
    )

    # Right Column Top (Card B2): Qubits p=2, V_0 in SC_2 — 100% CLOSED (Theorem 17)
    add_box(
        ax,
        0.718,
        0.264,
        0.253,
        0.214,
        title=r"Qubits ($p=2$), $V_0 \in \mathsf{SC}_2$: CLOSED (Thm. 17)",
        body_lines=[
            r"Covers ALL $m \leq 6$ & ALL inv-closed $V_0$!",
            r"Thm. 17(1) ($\mathsf{SC}_2 \cap \mathcal{C}^{(4)}_2$-twisted $\mathcal{F}_2$):",
            rf"  Lemmas 11–12 $\Rightarrow 1 - 2^{{-{hc['qubit_m2b_gap_exp']}}}$",
            r"Thm. 17(2) ALL SC-$V_0$ Outcome B (any $\Pi$):",
            rf"  $a$-cancel ($\deg\leq {hc['qubit_qsc_deg_acancel']}$) + Normality Law $\Rightarrow \mathbf{{1 - 2^{{-{hc['qubit_qsc_gap_exp']}}}}}$",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=7.95,
        body_size=7.2,
        lw=1.55,
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.014,
    )

    # Right Column Bottom (Card B3): Qubits p=2, non-SC V_0 — SOLE REMAINING OPEN CORNER (Open Problem 1)
    add_box(
        ax,
        0.718,
        0.032,
        0.253,
        0.214,
        title=r"Qubits ($p=2$), Non-SC $V_0$: OPEN PROB. 1",
        body_lines=[
            r"SOLE open corner ($m \geq 7$, $C^{(Q_0)}_y \neq 0$)",
            r"$V_0 = \widetilde{D}_0 \Pi_0 \notin \mathsf{SC}_2$ (e.g. $\Pi_3$, $m=7$)",
            r"3 verified obstructions (Open Prob. 1):",
            r"$\bullet$ $V_{\mathrm{Pfaff}}$ ($\deg_a = r-1$); poly-ref. ($D_{\min} \geq r/2 + 1$)",
            rf"$\bullet$ {o8_m}q $\mathrm{{Sp}}({o8_sp_dim},2)$: $\mathrm{{ord}}(g^2 H_u) = {o8_max_ord}$ ({ord8_cnt}/{ord8_tot})",
        ],
        facecolor=AMBER_BG,
        edgecolor=AMBER,
        title_color="#9E5409",
        title_size=7.95,
        body_size=7.2,
        lw=1.65,
        linestyle="--",
        title_offset=0.012,
        body_top_offset=0.047,
        body_bot_offset=0.014,
    )

    save_fig(fig, "fig3_block_diagonal_landscape")


def main() -> int:
    if not AUDIT_PATH.exists():
        print(f"ERROR: {AUDIT_PATH} not found. Run scripts/verify_all.py first.", file=sys.stderr)
        return 1
    audit = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))
    assert audit.get("verification_status", {}).get("all_passed", False), "Audit did not pass!"

    configure_style()
    print("Generating publication-grade figures from results/audit_results.json...")
    make_fig1(audit)
    make_fig2(audit)
    make_fig3(audit)
    print("All 3 figures (PDF + PNG) generated successfully.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
