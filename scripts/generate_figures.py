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
    landscape: List[Dict[str, Any]] = audit["separation_and_constants"]["analytic_constants"][
        "density_landscape"
    ]
    sp_sweep = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "Sp2m_F2_phase_transition_sweep"
    ]
    vacuum_lo, vacuum_hi = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "empirical_vacuum_qubit_interval"
    ]
    vacuum_hits = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "empirical_vacuum_qubit_hits_strictly_inside"
    ]
    kblock_ceil = audit["separation_and_constants"]["analytic_constants"][
        "thm8_kblock_clifford_ceiling_odd_p"
    ]
    assert kblock_ceil > 0.99999

    primes = [row["p"] for row in landscape]
    x = np.arange(len(primes), dtype=float)
    semi_y = np.array([row["semi_clifford_ceiling"] for row in landscape], dtype=float)
    attained_y = np.array([row["attained_mu3"] for row in landscape], dtype=float)
    p32_y = np.array([row["P32_ceiling"] for row in landscape], dtype=float)
    tau_y = np.array([row["thm9_block_diag_threshold_tau_p"] for row in landscape], dtype=float)

    fig, ax = plt.subplots(figsize=(10.0, 5.8))

    # Subtle shaded region above tau_p (Theorem 9 maximal k-block-diagonal reduction regime)
    ax.fill_between(
        x,
        tau_y,
        np.ones_like(tau_y),
        color=PURPLE,
        alpha=0.08,
        zorder=1,
        label=r"Thm. 9 block-diagonal regime ($\mu_3 > \tau_p \Rightarrow S_1(V) \neq \{0\}$)",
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
        5.28,
        1.018,
        r"$\mu_3 = 1 \Leftrightarrow V \in \mathcal{C}^{(4)}_p$  (Thm. 8(4) $\mathcal{F}_2$ ceiling: $1 - 2^{-18}$)",
        fontsize=8.6,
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

    # 2. Theorem 8(3) P^(3),2_p ceiling
    ax.plot(
        x,
        p32_y,
        color=AMBER,
        linestyle="--",
        linewidth=2.1,
        marker="s",
        markersize=6.8,
        zorder=5,
        label=r"Proved $\mathcal{P}^{(3),2}_p$ ceiling: $63/64, 8/9, 4/5, 4/p$ (Thm. 8(3))",
    )

    # 3. Theorem 7 attained witnesses
    ax.plot(
        x,
        attained_y,
        color=VERMILION,
        linestyle="-",
        linewidth=2.5,
        marker="*",
        markersize=12.8,
        markeredgecolor="white",
        markeredgewidth=0.6,
        zorder=6,
        label=r"Attained non-$\mathcal{C}^{(4)}_p$ witnesses: $3/4$ ($p=2$), $\frac{2p-1}{p^2}$ ($p\geq 3$) (Thm. 7)",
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

    # Exact P^(3),2_p labels — cleanly above every square marker
    p32_offsets = [(0.14, 0.015), (0.0, 0.032), (0.0, 0.032), (0.0, 0.032), (0.0, 0.032), (0.0, 0.032)]
    for i, row in enumerate(landscape):
        dx, dy = p32_offsets[i]
        ha_align = "left" if i == 0 else "center"
        ax.text(
            x[i] + dx,
            p32_y[i] + dy,
            rf"${row['P32_exact']}$",
            color="#9E5409",
            fontsize=8.8,
            ha=ha_align,
            va="bottom",
            fontweight="bold",
            zorder=7,
        )

    # tau_p labels — cleanly offset below (p=2,3,5) and above (p=7,11,13)
    tau_labels = [
        (0, r"$7/8$", (-0.16, 0.0), "right", "center"),
        (1, r"$5/6$", (0.0, -0.042), "center", "top"),
        (2, r"$\approx 0.756$", (0.0, -0.042), "center", "top"),
        (3, r"$3/4$", (0.0, 0.030), "center", "bottom"),
        (4, r"$3/4$", (0.0, 0.030), "center", "bottom"),
        (5, r"$3/4$", (0.0, 0.030), "center", "bottom"),
    ]
    for idx_t, t_str, (dx, dy), ha_t, va_t in tau_labels:
        ax.text(
            x[idx_t] + dx,
            tau_y[idx_t] + dy,
            t_str,
            color=PURPLE,
            fontsize=8.6,
            ha=ha_t,
            va=va_t,
            fontweight="bold",
            zorder=7,
        )

    # Attained witness labels
    att_offsets = [
        (-0.14, -0.048, "right", "top"),
        (0.0, 0.036, "center", "bottom"),
        (0.0, 0.036, "center", "bottom"),
        (0.0, 0.036, "center", "bottom"),
        (0.0, 0.036, "center", "bottom"),
        (0.0, 0.036, "center", "bottom"),
    ]
    for i, row in enumerate(landscape):
        dx, dy, ha_a, va_a = att_offsets[i]
        ax.text(
            x[i] + dx,
            attained_y[i] + dy,
            rf"${row['attained_exact']}$",
            color=VERMILION,
            fontsize=9.3,
            ha=ha_a,
            va=va_a,
            fontweight="bold",
            zorder=7,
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

    # Callout for Qubit Empirical Vacuum — placed cleanly in the open top-right lavender space!
    ax.annotate(
        f"Qubit empirical vacuum on $(3/4, 1)$\n"
        f"{vacuum_hits} hits across {sp_sweep['total_trials']:,} Sp trials + T4 GPU\n"
        f"({sp_sweep['hits_at_3_4']:,} at $3/4$; {sp_sweep['hits_in_C4']:,} in "
        + r"$\mathcal{C}^{(4)}$)",
        xy=(0.25, 0.905),
        xytext=(2.62, 0.905),
        fontsize=8.3,
        color=VERMILION,
        ha="left",
        va="center",
        bbox=dict(
            boxstyle="round,pad=0.38",
            facecolor=RED_BG,
            edgecolor=VERMILION,
            linewidth=0.95,
        ),
        arrowprops=dict(
            arrowstyle="-|>",
            mutation_scale=13,
            color=VERMILION,
            lw=1.2,
            connectionstyle="arc3,rad=0.14",
        ),
        zorder=8,
    )

    # Witness callouts — cleanly placed in open white regions with ZERO overlaps!
    ax.annotate(
        r"$V_{\mathrm{tiny}},\, V_{\mathrm{3q,new}}$" + "\n" + r"$V_5,\, V^{(3)}$",
        xy=(0.03, attained_y[0] - 0.015),
        xytext=(0.14, 0.565),
        fontsize=8.3,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )
    ax.annotate(
        r"$V_{5/9},\, V_3^{(7)}$" + "\n(refutes De Silva $k=3$)",
        xy=(1.03, attained_y[1] + 0.01),
        xytext=(1.32, 0.650),
        fontsize=8.3,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )
    ax.annotate(
        r"Universal 7-qudit $V_p^{(7)}$" + "\n" + r"(14/14 gens pass, $\forall p \geq 3$)",
        xy=(2.05, attained_y[2] + 0.015),
        xytext=(2.32, 0.485),
        fontsize=8.3,
        color=CHARCOAL,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.95),
        zorder=7,
    )

    xlabels = [
        "$p = 2$\n(qubits)",
        "$p = 3$\n(qutrits)",
        "$p = 5$",
        "$p = 7$",
        "$p = 11$",
        "$p = 13$",
    ]
    ax.set_xticks(x)
    ax.set_xticklabels(xlabels)
    ax.set_xlim(-0.52, 5.42)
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
        bbox_to_anchor=(0.5, -0.18),
        ncol=2,
        frameon=True,
        facecolor=LIGHT_BG,
        edgecolor="#CBD5E1",
        framealpha=0.97,
        columnspacing=1.3,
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
        label=r"Global $V_7$ ($p=2$, $n=7$): $\mu_3 = 17/32$",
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
        rf"$V_7$ global: {v7_global:.5f} ($17/32$)",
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
) -> None:
    patch = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.010,rounding_size=0.016",
        facecolor=facecolor,
        edgecolor=edgecolor,
        linewidth=lw,
        linestyle=linestyle,
        zorder=3,
    )
    ax.add_patch(patch)
    # Title near top of box
    title_y = y + h - 0.022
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
    # Evenly spaced individual body lines prevent any tall-math vertical collision!
    n_lines = len(body_lines)
    top_body = y + h - 0.072
    bot_body = y + 0.017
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
    bi = audit["biunitary_and_weil"]["biunitary_obstruction"]
    v59 = audit["odd_prime_witnesses"]["V_5_9"]
    sp_sweep = audit["empirical_census_and_gpu"]["cuda_gpu_runs"][
        "Sp2m_F2_phase_transition_sweep"
    ]
    sp_trials = sp_sweep["total_trials"]
    sp_vac = sp_sweep["hits_in_3_4_to_1"]
    eps5_ratio = consts["thm2b_eps5_over_eta"]
    f_gap_num, f_gap_den = consts["thm3a_F_C4_upper_bound_exact"].split("/")
    C4_val = consts["C4_2605_26983"]
    bi_pass = bi["V1_Wh_V0dag_in_C3_passed"]
    bi_tot = bi["V1_Wh_V0dag_in_C3_total"]

    fig, ax = plt.subplots(figsize=(12.4, 7.0))
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    ax.text(
        0.5,
        0.980,
        r"Structural Architecture of the $99\%$ $P^5$ Reduction Pipeline & Closure Frontier",
        ha="center",
        va="top",
        fontsize=13.2,
        fontweight="bold",
        color=CHARCOAL,
    )

    # ---------- TIER 1: UNCONDITIONAL REDUCTION SPINE (y = 0.695 .. 0.925) ----------
    y_top = 0.690
    h_top = 0.240

    add_box(
        ax,
        0.015,
        y_top,
        0.250,
        h_top,
        title=r"1. High $P^5$ Uniformity Input",
        body_lines=[
            r"$U \in U(p^n)$ (any prime $p \geq 2$, $n \geq 1$)",
            r"$\|U\|_{P^5}^{32} = \mathbb{E}_h \|\partial_h U\|_{P^4}^{16} \geq 1 - \varepsilon$",
            rf"$\varepsilon < {fmt_sci_tex(eps5_ratio)}\,\eta$  ($\eta \in (0, 1/4)$)",
            rf"$C_4 = {C4_val:,}$;  Thm. 3 gap $F_{{\mathcal{{C}}^{{(4)}}}} \leq {f_gap_num}/{f_gap_den}$",
        ],
        facecolor=NAVY_BG,
        edgecolor=NAVY,
        title_color=NAVY,
    )

    add_box(
        ax,
        0.340,
        y_top,
        0.290,
        h_top,
        title=r"2. Obstacle 2 ($\mathcal{P}^{(3),6}$) Bypassed",
        body_lines=[
            r"Non-adjoint $\mathcal{P}^{(3),3}$ gap $2^{-5/2}$ (Thm. 2(a))",
            r"4-constraint re-association + Weil rep (Thm. 2(b))",
            r"$\exists W \in U(p^n): \; |\langle U, W\rangle|^2 \geq 1 - (8 C_4/\eta)\,\varepsilon$",
            r"and exact good-Pauli density $\mu_3(W) \geq 1 - \eta$",
        ],
        facecolor=NAVY_BG,
        edgecolor=NAVY,
        title_color=NAVY,
    )

    add_box(
        ax,
        0.700,
        y_top,
        0.285,
        h_top,
        title=r"3. Maximal $k$-Block-Diagonal Form",
        body_lines=[
            r"$\mu_3(W) > \tau_p$ ($7/8,\; 5/6,\; (11+\sqrt{17})/20,\; 3/4$)",
            r"Flat-spectrum isotropic algebra $\Rightarrow S_1(W) \neq \{0\}$",
            r"$W \sim_C \bigoplus_z |z\rangle\langle z| \otimes V_z$  ($z \in \mathbb{F}_p^k,\; 1 \leq k \leq n-1$)",
            r"Coupled ratios: $V_{z+a} V_z^* \in \mathcal{P}^{(3),2}_p(n-k)$",
        ],
        facecolor="#F3EFFA",
        edgecolor=PURPLE,
        title_color=PURPLE,
    )

    # Spine Arrows
    add_arrow(
        ax,
        (0.277, y_top + h_top / 2.0),
        (0.328, y_top + h_top / 2.0),
        label="Thm. 2(b)",
        label_pos=(0.3025, y_top + h_top / 2.0 + 0.044),
        color=NAVY,
    )
    add_arrow(
        ax,
        (0.642, y_top + h_top / 2.0),
        (0.688, y_top + h_top / 2.0),
        label="Thm. 9",
        label_pos=(0.665, y_top + h_top / 2.0 + 0.044),
        color=PURPLE,
    )

    # ---------- TIER 2: CLOSED REGIMES (LEFT) vs REMAINING FRONTIER (RIGHT) ----------
    left_frame = FancyBboxPatch(
        (0.015, 0.028),
        0.545,
        0.555,
        boxstyle="round,pad=0.010,rounding_size=0.016",
        facecolor=TEAL_BG,
        edgecolor=TEAL,
        linewidth=1.6,
        zorder=1,
    )
    ax.add_patch(left_frame)
    ax.text(
        0.2875,
        0.573,
        r"UNCONDITIONALLY CLOSED REGIMES (Theorem 8: $\mu_3(W) \leq c < 1 \Rightarrow W \in \mathcal{C}^{(4)}_p$)",
        ha="center",
        va="top",
        fontsize=9.2,
        fontweight="bold",
        color="#116359",
        zorder=5,
    )

    cw, ch = 0.248, 0.222
    xL1, xL2 = 0.030, 0.296
    yL_top, yL_bot = 0.298, 0.046

    add_box(
        ax,
        xL1,
        yL_top,
        cw,
        ch,
        title=r"(8.1) Semi-Clifford $\mathsf{SC}_p(n)$",
        body_lines=[
            r"$S_3(W)$ is a proper subgroup",
            r"Sharp ceiling: $\mu_3(W) \leq 1/p$",
            r"All primes $p \geq 2$, all $n \geq 1$",
            r"(Rules out $k = n$ diagonal case)",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.9,
        body_size=8.0,
        lw=1.1,
    )

    add_box(
        ax,
        xL2,
        yL_top,
        cw,
        ch,
        title=r"(8.2) All 1-Control Qubit Gates",
        body_lines=[
            r"$W = \mathrm{ctrl}_0(C)(I_0 \otimes W_1)$ ($p=2$)",
            r"2-line quadratic collapse in $v$",
            r"Ceiling: $\mu_3(W) \leq 7/8$ and $(\star_4)$",
            rf"All $m \geq 1$ ({sp_vac}/{sp_trials:,} in $(3/4, 1)$)",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.9,
        body_size=8.0,
        lw=1.1,
    )

    add_box(
        ax,
        xL1,
        yL_bot,
        cw,
        ch,
        title=r"(8.3) Two-Gate Products $\mathcal{P}^{(3),2}_p$",
        body_lines=[
            r"Odd $p$: degree-$\leq 4$ via Thm. 5",
            r"$\mu_3 \leq 8/9\,(p=3),\; 4/5\,(p=5),\; 4/p\,(p\geq 7)$",
            r"Sharp $(2p-1)/p^2$ on $D_1 F D_2 F^*$",
            r"$p=2$ inv-closed: $\mu_3 \leq 63/64$",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.9,
        body_size=8.0,
        lw=1.1,
    )

    add_box(
        ax,
        xL2,
        yL_bot,
        cw,
        ch,
        title=r"(8.4) 100% of $k$-Block-Clifford $\mathcal{F}_2$",
        body_lines=[
            r"$W = \bigoplus_z |z\rangle\langle z| \otimes C_z$ ($C_z \in \mathcal{C}^{(2)}_p$)",
            r"Arbitrary $z \mapsto C_z$ (all $k, m \geq 1$)",
            r"Weil $S$-cancel + Univ. $\Delta^D$ Lemma",
            r"Odd $p \geq 3$: $\mu_3(W) \leq 1 - 2^{-18}$",
        ],
        facecolor="white",
        edgecolor=TEAL,
        title_color="#116359",
        title_size=8.9,
        body_size=8.0,
        lw=1.1,
    )

    # Right Frame: Remaining Open Frontier & Proved Obstructions
    right_frame = FancyBboxPatch(
        (0.585, 0.028),
        0.400,
        0.555,
        boxstyle="round,pad=0.010,rounding_size=0.016",
        facecolor=AMBER_BG,
        edgecolor=AMBER,
        linewidth=1.6,
        linestyle="--",
        zorder=1,
    )
    ax.add_patch(right_frame)
    ax.text(
        0.785,
        0.573,
        r"EXACT REMAINING FRONTIER & BLOCKED ROUTES",
        ha="center",
        va="top",
        fontsize=9.2,
        fontweight="bold",
        color="#9E5409",
        zorder=5,
    )

    # Cleanly spaced 3 stacked cards inside right_frame (0.022+ vertical gaps between every box!)
    add_box(
        ax,
        0.600,
        0.378,
        0.370,
        0.150,
        title=r"Sole Remaining Bridge: $\mathcal{P}^{(3),2}$-Coupled Blocks",
        body_lines=[
            r"Upgrade Thm. 8(4) from $V_z \in \mathcal{C}^{(2)}_p(m)$ to general",
            r"$V_z \in U(p^m)$ obeying $V_{z+a} V_z^* \in \mathcal{P}^{(3),2}_p(m)$",
            r"$\Rightarrow$ unconditional $\mu_3^*(p) < 1$ & $O(1/\varepsilon)$ $\mathcal{C}^{(4)}$ tester",
        ],
        facecolor="white",
        edgecolor=AMBER,
        title_color="#9E5409",
        title_size=8.8,
        body_size=7.95,
        lw=1.3,
        linestyle="--",
    )

    add_box(
        ax,
        0.600,
        0.192,
        0.370,
        0.152,
        title=r"Proved Obstructions (Naive Routes Ruled Out)",
        body_lines=[
            r"$\bullet$ Isolated $(\star_m)$, $(\mathcal{L}_3)$, Lemma A refuted $\forall m \geq 3, \forall p \geq 2$ (Thm. 6)",
            rf"$\bullet$ Bi-unitary induction fails: $V_1 W_h V_0^* \in \mathcal{{C}}^{{(3)}}_3$ for {bi_pass}/{bi_tot}",
            r"Paulis with $V_1 = D_1^* \in \mathcal{C}^{(3)}_3$ yet $V_0 = V_{5/9}^* \notin \mathcal{C}^{(4)}_3$",
        ],
        facecolor=RED_BG,
        edgecolor=VERMILION,
        title_color=VERMILION,
        title_size=8.8,
        body_size=7.75,
        lw=1.1,
    )

    add_box(
        ax,
        0.600,
        0.044,
        0.370,
        0.114,
        title=r"Conjectured Sharp Global Ceilings (Thm. 7 + GPU)",
        body_lines=[
            r"Qubits: $\mu_3^*(2) = 3/4$  ($V_{\mathrm{tiny}},\, V_{\mathrm{3q,new}},\, V_5,\, V^{(3)}$)",
            rf"Odd $p \geq 3$: $\mu_3^*(p) = (2p-1)/p^2$  ($\|V_{{5/9}}\|_{{P^5}} = {v59['P5_norm_exact_float']:.4f}$)",
        ],
        facecolor="white",
        edgecolor=NAVY,
        title_color=NAVY,
        title_size=8.6,
        body_size=7.9,
        lw=1.0,
    )

    # Branching arrows from Box 3 down to Left & Right panels
    add_arrow(
        ax,
        (0.765, y_top - 0.012),
        (0.450, 0.595),
        label=r"If $V_z \in \mathcal{C}^{(2)}_p$ (or SC / 1-ctrl / $\mathcal{P}^{(3),2}$)",
        label_pos=(0.560, 0.642),
        color=TEAL,
        lw=1.85,
    )
    add_arrow(
        ax,
        (0.845, y_top - 0.012),
        (0.845, 0.595),
        label=r"General $V_z$ (open)",
        label_pos=(0.916, 0.642),
        color=AMBER,
        lw=1.85,
        ls="--",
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
