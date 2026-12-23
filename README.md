# Omnidomain Additive-Combinatorial Frontiers in Zero-Mathlib Lean 4

**Repository:** `0thernes/erdos-142-omnidomain-atg-nof-fink-dual-and-nonclassical-crowns`  
**Author:** Alexander Stephen Donahue ([ORCID: 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art` · [0thernes.art](https://0thernes.art))  
**Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib · `autoImplicit = false` · `warningAsError = true`)  
**Scale:** `12` Lean files · `12,797` lines · `102` axiom-audited declarations · `0` `sorry` · `0` `admit` · `0` `native_decide` · `0` `maxHeartbeats` · `0` custom axioms  
**Licenses:** Code (`*.lean`, `scripts/`, `.github/`) under [Apache-2.0](LICENSE); manuscript and documentation (`paper/`, `dist/`, `*.md`) under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).

> **Epistemic Boundary:** **Erdős Problem #142 (\$10,000) remains OPEN worldwide.** Zero grand Mega-Atlas problems (`0 / 1,900`) are claimed retired by this repository. This work is **not peer reviewed**. See [`CLAIMS.md`](CLAIMS.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for full scope and epistemic classification.

---

## Six Zero-Mathlib Lean 4.36.0 Frontier Pillars

1. **Pillar 1 — Constructive `FIN_k` Tetris Algebra, Hales–Jewett, Folkman, Hubička Largeness & Quantitative Sumset Extraction** ([`OmniFrontier/HubickaFinKAndProofMining.lean`](OmniFrontier/HubickaFinKAndProofMining.lean))
   - Exact `|FIN_k(n)| = (k + 1)^n - k^n` (`finK_cardinality_exact`, `finK_cardinality_sub`) and disjoint-support tetris homomorphism (`tetris_blockAdd_disjoint`).
   - Constructive all-`(A, r, d)` Hales–Jewett Theorem (`hales_jewett_1d`, `hales_jewett_dim_d`) and constructive off-diagonal / finite-unions / integer finite-sums Folkman Theorems (`folkman_off_diagonal_all_r`, `folkman_finite_unions_all_m_r`, `folkman_integer_finite_sums_all_m_r`).
   - Ultrafilter-free Hubička (Dec 2026) `FIN_k` largeness calculus: hereditary closure, binary & finite partition regularity (`isLarge_partition_regular_fin`), large shift colouring, and lower-level insensitivity (`hubicka_fink_lower_level_insensitivity`).
   - Quantitative finite sumset extraction (`|A|^s ≤ N^{s-1} |B_2|` over `ℤ/Nℤ`, `|A|(|A|-1) ≤ 2(N-1)|B_2|` over `ℕ`).

2. **Pillar 2 — Bochner–Delsarte Duality, Bose–Mesner All-`k`-Power & Sharp Paley `√p` Sárközy, Prime-Power Barrier & 15 Exact Cubic Extremals** ([`OmniFrontier/BochnerDelsarteDualSarkozy.lean`](OmniFrontier/BochnerDelsarteDualSarkozy.lean))
   - Cyclic Bochner–Delsarte PSD LP duality (`bochner_delsarte_dual_bound`) and autocorrelation PSD construction (`autoCorrKernel_isCyclicPSD`).
   - Pure-integer Bose–Mesner all-`k`-power Sárközy bound `|A|^2 |H|^2 ≤ (p - |H|)(p - |A|)^2` (`all_k_power_sarkozy_fp_bound`) and sharp Paley bound `|A|^2 ≤ p` for every prime `p` and symmetric index-2 subgroup `2|H|+1 = p` (`paley_sarkozy_sharp_sqrt_p_bound`), plus `|A| ≤ 1` whenever `-1` is a non-residue (`square_diff_free_le_one_of_minus_one_nonsquare`).
   - Universal prime-power ring constant-density obstruction `pℤ/p^kℤ` of size `p^{k-1}` avoiding all `k`-th-power differences for every prime `p` and `k ≥ 2` (`prime_power_ring_constant_density_kth_power_free`).
   - Pure-kernel (`0` `native_decide`) sound branch-and-bound verifier certifying ALL **15 exact cyclic cubic-Sárközy extremals** (`exact_cubic_sarkozy_15_moduli`):
     - `N = 7..19`: `3, 4, 4, 1, 1, 2, 4, 3, 1, 4, 1, 4, 4`
     - `N = 25`: `5` (prime-square jump `5ℤ/25ℤ`)
     - `p = 31`: `6` (non-AP witness `[0, 3, 6, 12, 17, 24]`).

3. **Pillar 3 — 3-Party & 4-Party NOF Corners Reductions, Converse Cylinder Cover, Footnote-4 Exponential Separation & BNS Mixing** ([`OmniFrontier/NOFGridNormAndMatrixMixing.lean`](OmniFrontier/NOFGridNormAndMatrixMixing.lean))
   - Deterministic 3-party (`M^2 ≤ 2^c · c_2`) and 4-party (`M^3 ≤ 2^c · c_3`) Chandra–Furst–Lipton NOF corners lower bounds (`nof3_exactly_N_corners_lower_bound`, `nof4_exactly_N_3d_corners_lower_bound`).
   - Exact converse lifting any 3-AP-free `T`-coloring of `[0, 4N]` to an exact `T`-cylinder cover of `Exactly-N` on `[0, N]^3` (`ap3_free_coloring_to_nof3_cylinder_cover`).
   - All-`(n, k)` exact exponential separation on the 3-cylinder tensor `F(x,y,z) = (-1)^{⟨y,z⟩+⟨x,z⟩+⟨x,y⟩}` (`footnote4_u3_vs_u2k_exponential_separation`): `box3Norm8 = N^6` while every 2D slice has exact Gram `M_z M_z^T = N I` and `gridNormK2k = gridNormSchatten2k = N^{k+1}`.
   - Exact `K_3` vs `C_4` matrix box-mixing (`graph_k3_c4_box_mixing_bound`, `graph_k3_l2_c4_mixing_bound`) and Babai–Nisan–Szegedy 3-cylinder discrepancy (`nof3_cylinder_discrepancy_box3_bound`).

4. **Pillar 4 — All-`k` Dyadic & Ternary Non-Classical Polynomial Towers, Quantum Stabilizer `U^3` Bridge & Exact 4D Tensor Rank Separation** ([`OmniFrontier/NonClassicalUsAndStabilizerBridge.lean`](OmniFrontier/NonClassicalUsAndStabilizerBridge.lean))
   - Exact closed-form dyadic carry-phase iterated differences (`2^k ∣ Δ^{k+1} wt_2`, `Δ_1^k wt_2(0) = (-2)^{k-1}`, `2^k ∤`) and ternary carry-phase tower (`3^k ∣ Δ^{2k} wt_3`, `3^k ∤ Δ_{e_0}^{2k-1} wt_3(0)`) for ALL `n ≥ 1, k ≥ 1` (`U^4, U^5, U^6, ...`).
   - Exact all-`n` Weyl–Pauli 4th-moment = `2^n · gowersU3Norm8` identity (`stabilizer_moment_eq_gowers_u3_all_n`), `±1` quadratic-stabilizer rigidity (`stabilizer_u3_rigidity_pm1`), and exact 3-qubit CCZ magic-state gap `11264 / 32768 = 11/32` (`ccz_magic_state_exact_gap_11_32`).
   - Pure-integer kernel existence (`exists_nonzero_int_ortho`) and exact all-`N ≥ 1` 4D tensor separation `PR_4(I_N ⊗ I_N) = 1` vs `SR_4(I_N ⊗ I_N) = N` (`partition_rank_4d_vs_slice_rank_exact_N`).

5. **Pillar 5 — Abelian-Code Submodularity, Universal `d`-Corner Non-MDS Cut-Rank, Rado–Edmonds Matroid Optimality & Adelic `v_p` Lock** ([`OmniFrontier/ATGSubmodularityAndExteriorMatroids.lean`](OmniFrontier/ATGSubmodularityAndExteriorMatroids.lean))
   - Exact finite abelian product-code Lagrange identity (`|C| = |π_S| · |K_S|`), multiplicative projection submodularity (`abelian_code_projection_submodular`), and cut-rank divisibility (`abelian_code_cut_rank_divisibility`).
   - Universal `d`-corner code single-vertex surjectivity, two-vertex global uniqueness, and strict non-MDS separation `m^{d+1} < m^{2d}` for ALL `d ≥ 3, m ≥ 2` (`d_corner_code_cut_rank_law`).
   - Exact Abel summation-by-parts for the Lovász extension (`lovasz_extension_abel_identity`) and Rado–Edmonds matroid greedy optimality (`rado_edmonds_matroid_greedy_optimal`).
   - Exact `p`-adic valuation `v_p`, ultrametric triangle inequality, strict isosceles law, and odd-prime 3-AP scale lock (`ultrametric_triangle_and_3ap_scale_lock`).

6. **Pillar 6 — Sovereign Digit-Curvature Behrend Construction, Multiplicative Prime-Encoding Export & Simultaneous Parabola + 3-AP Shells** ([`OmniFrontier/SovereignBehrendMultiplicativeAndExtremals.lean`](OmniFrontier/SovereignBehrendMultiplicativeAndExtremals.lean))
   - 100% self-contained digit-curvature Behrend construction (`sovereign_digit_curvature_behrend`: `(d(B-1)^2 + 1)|S_R| ≥ B^d`, 3-AP-free in `[0, (2B-1)^d)`).
   - Multiplicative 3-AP-free (`multiplicative_3ap_free_behrend_export`) and general `k`-AP-free (`multiplicative_kap_free_general_export`) prime-encoding exports, plus the 0-axiom 6-element geometric-3-AP-free witness `[12, 18, 20, 45, 50, 75]` (`geom3ap_free_witness_6_elements`).
   - Simultaneous generalized parabola + 3-AP-free curved lattice shells (`parabola_and_3ap_free_curved_lattice_shell`: `(d·B(B-1)+1)|S| ≥ B^{2d}` avoiding all `c ≥ 0` parabolas).

---

## Independent Verification & Reproduction

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 targets (0 warnings, warningAsError = true)
lake build OmniFrontier Challenge Solution VerifyAxioms

# 2. Audit all 102 exported declarations against committed axiom log & README
lake env lean VerifyAxioms.lean > /tmp/verify_axioms.txt
diff -u --strip-trailing-cr audit_artifacts/verify_axioms_output.txt /tmp/verify_axioms.txt
python3 scripts/check_readme_axioms.py

# 3. Independent full kernel replay from scratch
lake env leanchecker --fresh Solution

# 4. Verify SHA-256 manifest & AST-audited zero-float exact-integer Python oracle (+ tamper tests)
sha256sum -c CHECKSUMS.sha256
python3 scripts/verify_omnifrontier.py --tamper-test
```

## Transparent AI-Assistance Disclosure

This repository, its Lean 4.36.0 proofs, exact-integer verification oracle, and LaTeX monograph were conceived, directed, audited, and published by **Alexander Stephen Donahue** (ORCID `0009-0006-8168-9648`) with AI-assisted formalization and proof engineering. Every mathematical claim rests strictly on independent machine verification by the Lean 4.36.0 kernel (`lake env leanchecker --fresh Solution`) and the AST-audited exact-integer Python oracle (`scripts/verify_omnifrontier.py --tamper-test`), rather than human or AI authority.

---

## Verbatim `#print axioms` Audit (`102` Declarations)

Checked automatically on every CI push by `scripts/check_readme_axioms.py`:

<!-- VERIFY_AXIOMS_START -->
```text
'OmniFrontier.HubickaFinK.finK_cardinality_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.finK_cardinality_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.tetris_blockAdd_disjoint' depends on axioms: [propext, Quot.sound]
'OmniFrontier.HubickaFinK.hales_jewett_1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.hales_jewett_dim_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.folkman_off_diagonal_all_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.folkman_finite_unions_all_m_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.folkman_integer_finite_sums_all_m_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.HubickaFinK.isLarge_hereditary' depends on axioms: [propext, Quot.sound]
'OmniFrontier.HubickaFinK.isLarge_partition_regular_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.isLarge_partition_regular_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.HubickaFinK.hubicka_large_shift_colouring_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.HubickaFinK.hubicka_fink_lower_level_insensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.HubickaFinK.quantitative_finite_sumset_extraction_cyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.HubickaFinK.quantitative_finite_sumset_pair_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.BochnerDelsarte.autoCorrKernel_isCyclicPSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.bochner_delsarte_dual_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.bose_mesner_subgroup_energy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.BochnerDelsarte.all_k_power_sarkozy_fp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.paley_sarkozy_sharp_sqrt_p_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.BochnerDelsarte.square_diff_free_le_one_of_minus_one_nonsquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.BochnerDelsarte.prime_power_ring_constant_density_kth_power_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.BochnerDelsarte.bnb_no_indep_gt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.cubic_upper_bound_of_bnb' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_p7' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_p13' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_N25' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_p31' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.BochnerDelsarte.exact_cubic_sarkozy_15_moduli' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.nof3_protocol_cylinder_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.cylinder3_monochromatic_is_cornerFree2D' depends on axioms: [propext, Quot.sound]
'OmniFrontier.NOFGridNorm.nof3_exactly_N_corners_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.ap3_free_coloring_to_nof3_cylinder_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NOFGridNorm.nof4_protocol_cylinder_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.cylinder4_monochromatic_is_cornerFree3D' depends on axioms: [propext, Quot.sound]
'OmniFrontier.NOFGridNorm.nof4_exactly_N_3d_corners_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NOFGridNorm.footnote4F_slice_gram_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.footnote4_u3_vs_u2k_exponential_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NOFGridNorm.graph_k3_c4_box_mixing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.graph_k3_l2_c4_mixing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NOFGridNorm.nof3_cylinder_discrepancy_box3_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NonClassicalUs.dyadic_carry_iter_diff_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NonClassicalUs.dyadic_nonclassical_annihilation_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NonClassicalUs.dyadic_nonclassical_sharp_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NonClassicalUs.ternary_1d_two_step_div3' depends on axioms: [propext, Quot.sound]
'OmniFrontier.NonClassicalUs.ternary_nonclassical_annihilation_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NonClassicalUs.ternary_nonclassical_sharp_all_k' depends on axioms: [propext, Quot.sound]
'OmniFrontier.NonClassicalUs.walsh_fourth_moment_eq_gowers_u2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NonClassicalUs.stabilizer_moment_eq_gowers_u3_all_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.NonClassicalUs.stabilizer_u3_rigidity_pm1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.NonClassicalUs.ccz_magic_state_exact_gap_11_32' depends on axioms: [propext]
'OmniFrontier.NonClassicalUs.exists_nonzero_int_ortho' depends on axioms: [propext, Quot.sound]
'OmniFrontier.NonClassicalUs.partition_rank_4d_vs_slice_rank_exact_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.ATGSubmodularity.subgroup_lagrange_proj_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.ATGSubmodularity.subgroup_kernel_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.ATGSubmodularity.abelian_code_projection_submodular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.ATGSubmodularity.abelian_code_cut_rank_divisibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.ATGSubmodularity.d_corner_code_cut_rank_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.ATGSubmodularity.lovasz_extension_abel_identity' depends on axioms: [propext, Quot.sound]
'OmniFrontier.ATGSubmodularity.lovasz_extension_greedy_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.ATGSubmodularity.rado_edmonds_matroid_greedy_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.ATGSubmodularity.vp_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.ATGSubmodularity.vp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.ATGSubmodularity.ultrametric_triangle_and_3ap_scale_lock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.SovereignBehrend.behrend_carry_free_digit_ap3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.SovereignBehrend.behrend_sphere_convexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.SovereignBehrend.sovereign_digit_curvature_behrend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.SovereignBehrend.vp_primeEncode_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.SovereignBehrend.multiplicative_3ap_free_behrend_export' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.SovereignBehrend.multiplicative_kap_free_general_export' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.SovereignBehrend.geom3ap_free_witness_6_elements' does not depend on any axioms
'OmniFrontier.SovereignBehrend.parabola_and_3ap_free_curved_lattice_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OmniFrontier.nonvac_finK_card_k2_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_blockSeq_std' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_paley_F5_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_bochner_autocorr_F7' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_nof3_protocol_exactly4' depends on axioms: [propext, Quot.sound]
'OmniFrontier.nonvac_footnote4_n2_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_stabilizer_constant_hits_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_abelian_code_3ap_F5' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_uniform_matroid_U23' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.nonvac_sovereign_behrend_and_parabola' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_cubic_p7_rejects_size4' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_cubic_p31_rejects_size7' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_p3_square_free_rejects_size2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_dyadic_U4_not_classical_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_ternary_U6_not_order5' depends on axioms: [propext, Quot.sound]
'OmniFrontier.adversarial_ccz_is_not_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_4d_slice_rank_rejects_2_at_N3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.adversarial_d3_corner_code_strictly_non_mds' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmniFrontier.omni_frontier_master_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C10' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- VERIFY_AXIOMS_END -->
