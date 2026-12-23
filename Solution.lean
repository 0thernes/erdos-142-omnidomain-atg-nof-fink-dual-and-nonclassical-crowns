/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Solution Witness (`Solution.lean`) for
`erdos-142-omnidomain-atg-nof-fink-dual-and-nonclassical-crowns`.

Proves all 10 crown challenge suites (`C1`–`C10`) from `OmniFrontier` with
zero `sorry`, zero `native_decide`, zero Mathlib, and axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

import Challenge
import OmniFrontier

namespace Solution

open OmniFrontier

theorem solve_C1 : Challenge.C1_HubickaFinK_HalesJewett_Folkman :=
  ⟨HubickaFinK.finK_cardinality_sub,
   fun A r d hA hr => HubickaFinK.hales_jewett_dim_d A r d hA hr,
   HubickaFinK.folkman_finite_unions_all_m_r,
   HubickaFinK.folkman_integer_finite_sums_all_m_r⟩

theorem solve_C2 : Challenge.C2_Hubicka_Largeness_And_Sumset_Extraction :=
  ⟨fun r hr B chi hchi => HubickaFinK.isLarge_partition_regular_fin r hr B chi hchi,
   fun e r he hr B chi hchi hext =>
     HubickaFinK.hubicka_fink_lower_level_insensitivity e r he hr B chi hchi hext,
   HubickaFinK.quantitative_finite_sumset_extraction_cyclic,
   HubickaFinK.quantitative_finite_sumset_pair_nat⟩

theorem solve_C3 : Challenge.C3_BochnerDelsarte_BoseMesner_And_Paley :=
  ⟨fun N hN D A w hPSD hdual hfree =>
     BochnerDelsarte.bochner_delsarte_dual_bound N hN D A w hPSD hdual hfree,
   fun H A hfree => BochnerDelsarte.all_k_power_sarkozy_fp_bound H A hfree,
   fun H hidx2 A hfree => BochnerDelsarte.paley_sarkozy_sharp_sqrt_p_bound H hidx2 A hfree,
   BochnerDelsarte.square_diff_free_le_one_of_minus_one_nonsquare,
   BochnerDelsarte.prime_power_ring_constant_density_kth_power_free⟩

theorem solve_C4 : Challenge.C4_Exact_Cubic_Sarkozy_15_Moduli :=
  BochnerDelsarte.exact_cubic_sarkozy_15_moduli

theorem solve_C5 : Challenge.C5_NOF_CFL_Corners_And_Converse :=
  ⟨NOFGridNorm.nof3_exactly_N_corners_lower_bound,
   NOFGridNorm.ap3_free_coloring_to_nof3_cylinder_cover,
   NOFGridNorm.nof4_exactly_N_3d_corners_lower_bound⟩

theorem solve_C6 : Challenge.C6_Footnote4_Exponential_Separation_And_BNS_Mixing :=
  ⟨NOFGridNorm.footnote4_u3_vs_u2k_exponential_separation,
   NOFGridNorm.graph_k3_c4_box_mixing_bound,
   NOFGridNorm.nof3_cylinder_discrepancy_box3_bound⟩

theorem solve_C7 : Challenge.C7_NonClassical_Dyadic_And_Ternary_Tower :=
  ⟨fun n k h hs hlen x => NonClassicalUs.dyadic_nonclassical_annihilation_all_k n k h hs hlen x,
   NonClassicalUs.dyadic_nonclassical_sharp_all_k,
   fun n k hs hlen x => NonClassicalUs.ternary_nonclassical_annihilation_all_k n k hs hlen x,
   NonClassicalUs.ternary_nonclassical_sharp_all_k⟩

theorem solve_C8 : Challenge.C8_Quantum_Stabilizer_U3_And_4D_Rank_Separation :=
  ⟨NonClassicalUs.stabilizer_moment_eq_gowers_u3_all_n,
   NonClassicalUs.stabilizer_u3_rigidity_pm1,
   NonClassicalUs.ccz_magic_state_exact_gap_11_32,
   NonClassicalUs.partition_rank_4d_vs_slice_rank_exact_N⟩

theorem solve_C9 : Challenge.C9_ATG_Submodularity_CornerCode_Matroid_And_Adelic :=
  ⟨fun C S T => ATGSubmodularity.abelian_code_projection_submodular C S T,
   fun C S => ATGSubmodularity.abelian_code_cut_rank_divisibility C S,
   ATGSubmodularity.d_corner_code_cut_rank_law,
   ATGSubmodularity.rado_edmonds_matroid_greedy_optimal,
   fun hp => ATGSubmodularity.ultrametric_triangle_and_3ap_scale_lock hp⟩

theorem solve_C10 : Challenge.C10_Sovereign_Behrend_Multiplicative_And_Parabola_Shell :=
  ⟨SovereignBehrend.sovereign_digit_curvature_behrend,
   SovereignBehrend.multiplicative_3ap_free_behrend_export,
   SovereignBehrend.multiplicative_kap_free_general_export,
   SovereignBehrend.geom3ap_free_witness_6_elements,
   SovereignBehrend.parabola_and_3ap_free_curved_lattice_shell⟩

end Solution
