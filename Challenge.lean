/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Challenge Specification Interface (`Challenge.lean`) for
`erdos-142-omnidomain-atg-nof-fink-dual-and-nonclassical-crowns`.

Declares 10 self-contained zero-Mathlib crown challenge suites (`C1`–`C10`)
covering all six pillars, audited by `Solution.lean`, `VerifyAxioms.lean`, and
`lake env leanchecker --fresh Solution`.
-/

import OmniFrontier.Core
import OmniFrontier.HubickaFinKAndProofMining
import OmniFrontier.BochnerDelsarteDualSarkozy
import OmniFrontier.NOFGridNormAndMatrixMixing
import OmniFrontier.NonClassicalUsAndStabilizerBridge
import OmniFrontier.ATGSubmodularityAndExteriorMatroids
import OmniFrontier.SovereignBehrendMultiplicativeAndExtremals

namespace Challenge

open OmniFrontier
open OmniFrontier.Core

/-- Crown C1 (Pillar 1a — Constructive `FIN_k`, All-`(A,r,d)` Hales–Jewett & Folkman Finite-Sums):
    Exact `|FIN_k(n)| = (k+1)^n - k^n`, constructive all-`(A, r, d)` Hales–Jewett,
    and choice-free all-`(m, r)` Folkman finite-unions and integer finite-sums theorems. -/
def C1_HubickaFinK_HalesJewett_Folkman : Prop :=
  (∀ k n : Nat,
    HubickaFinK.countBelow ((k + 1) ^ n) (HubickaFinK.hasDigitBase (k + 1) k n) = (k + 1) ^ n - k ^ n) ∧
  (∀ (A r d : Nat), 1 ≤ A → 1 ≤ r →
    ∃ N : Nat, ∀ col, HubickaFinK.ValidColoring A N r col → HubickaFinK.HasMonoSubspace A N d col) ∧
  (∀ m r : Nat, 1 ≤ r →
    ∃ N : Nat, ∀ chi, HubickaFinK.ValidFin1Coloring N r chi →
      ∃ c < r, HubickaFinK.HasMonoFUSystem N m c chi) ∧
  (∀ m r : Nat, 1 ≤ r →
    ∃ M : Nat, 1 ≤ M ∧ ∀ col : Nat → Nat, (∀ x, 1 ≤ x → x ≤ M → col x < r) →
      ∃ (xs : Fin m → Nat) (c : Nat), c < r ∧
        (∀ j, 1 ≤ xs j) ∧
        (∀ S : Fin m → Bool, HubickaFinK.SelectorNonempty S →
          let s := sumListNat (List.finRange m) (fun j => if S j then xs j else 0)
          1 ≤ s ∧ s ≤ M ∧ col s = c))

/-- Crown C2 (Pillar 1b — Hubička Dec 2026 `FIN_k` Largeness & Quantitative Finite Sumset Extraction):
    Ultrafilter-free finite partition regularity of `IsLarge`, Hubička's lower-level insensitivity
    shift theorem (`arXiv:2612.25362`), and exact quantitative finite sumset extraction over `ℤ/Nℤ` and `ℕ`. -/
def C2_Hubicka_Largeness_And_Sumset_Extraction : Prop :=
  (∀ {k : Nat} (r : Nat), 1 ≤ r →
    ∀ (B : HubickaFinK.BlockSeq k) (chi : (Nat → Nat) → Nat),
      (∀ p, HubickaFinK.InTetrisSpace B p → chi p < r) →
      ∃ (c : Nat) (C : HubickaFinK.BlockSeq k),
        c < r ∧ HubickaFinK.SubBlockSeq C B ∧ HubickaFinK.IsLarge C (fun p => chi p = c)) ∧
  (∀ {k : Nat} (e r : Nat), e ≤ k → 1 ≤ r →
    ∀ (B : HubickaFinK.BlockSeq k) (chi : (Nat → Nat) → Nat),
      (∀ p, chi p < r) →
      (∀ p q, (∀ i, p i = q i) → chi p = chi q) →
      ∃ (s : Nat → Nat) (C : HubickaFinK.BlockSeq k),
        HubickaFinK.InLowerTetrisSpace B s ∧ HubickaFinK.SubBlockSeq C B ∧
        HubickaFinK.IsLarge C (fun y => chi (HubickaFinK.blockAdd s y) = chi y)) ∧
  (∀ (N s : Nat), 1 ≤ N → 1 ≤ s → ∀ (A : Nat → Bool),
    ∃ (B1 : List Nat) (B2 : Nat → Bool),
      B1.length = s ∧ (∀ b ∈ B1, b < N) ∧
      HubickaFinK.CyclicSumsetContained N A B1 B2 ∧
      (HubickaFinK.cardSubset N A) ^ s ≤ N ^ (s - 1) * HubickaFinK.cardSubset N B2) ∧
  (∀ (N : Nat), 2 ≤ N → ∀ (A : Nat → Bool),
    ∃ (d : Nat) (B2 : Nat → Bool),
      1 ≤ d ∧ d < N ∧
      (∀ b < N, B2 b = true → A b = true ∧ b + d < N ∧ A (b + d) = true) ∧
      HubickaFinK.cardSubset N A * (HubickaFinK.cardSubset N A - 1) ≤
        2 * (N - 1) * HubickaFinK.cardSubset N B2)

/-- Crown C3 (Pillar 2a — Bochner–Delsarte Duality, All-`k`-Power & Paley `√p` Sárközy, Prime-Power Barrier):
    Cyclic PSD linear-programming duality, pure-integer Bose–Mesner all-`k`-power bound,
    sharp Paley `|A|² ≤ p` bound for every index-2 symmetric subgroup, `|A| ≤ 1` when `-1 ∉ QR`,
    and constant-density `pℤ/p^kℤ` obstruction for every prime `p` and `k ≥ 2`. -/
def C3_BochnerDelsarte_BoseMesner_And_Paley : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (D A : Nat → Bool) (w : Nat → Int),
    BochnerDelsarte.IsCyclicPSD N w →
    (∀ d < N, d ≠ 0 → D d = false → w d ≤ 0) →
    BochnerDelsarte.IsDiffFreeMod N D A →
    (BochnerDelsarte.cardMod N A : Int) * sumRangeInt N w ≤ (N : Int) * w 0) ∧
  (∀ {p : Nat} (H : BochnerDelsarte.PrimeMultSubgroup p) (A : Nat → Bool),
    BochnerDelsarte.IsDiffFreeMod p H.mem A →
    (BochnerDelsarte.cardMod p A) ^ 2 * H.card ^ 2 ≤ (p - H.card) * (p - BochnerDelsarte.cardMod p A) ^ 2) ∧
  (∀ {p : Nat} (H : BochnerDelsarte.PrimeMultSubgroup p), 2 * H.card + 1 = p →
    ∀ (A : Nat → Bool), BochnerDelsarte.IsDiffFreeMod p H.mem A →
      (BochnerDelsarte.cardMod p A) ^ 2 ≤ p) ∧
  (∀ (p : Nat) (QR A : Nat → Bool),
    (∀ d, 0 < d → d < p → QR d = true ∨ QR (p - d) = true) →
    BochnerDelsarte.IsDiffFreeMod p QR A →
    BochnerDelsarte.cardMod p A ≤ 1) ∧
  (∀ (p k : Nat), BochnerDelsarte.IsPrime p → 2 ≤ k →
    let N := p ^ k
    let A : Nat → Bool := fun x => (x % p == 0)
    BochnerDelsarte.cardMod N A = p ^ (k - 1) ∧
    BochnerDelsarte.IsDiffFreeMod N (BochnerDelsarte.isKthPowerMod N k) A)

/-- Crown C4 (Pillar 2b — Pure-Kernel Exact Cyclic Cubic-Sárközy Classification Across 15 Moduli):
    Exact `r_cube(ℤ/Nℤ)` across all 13 consecutive moduli `N = 7..19` plus `N = 25` and `p = 31`
    (`3, 4, 4, 1, 1, 2, 4, 3, 1, 4, 1, 4, 4`, `5`, `6`), proved with `0` `native_decide`. -/
def C4_Exact_Cubic_Sarkozy_15_Moduli : Prop :=
  BochnerDelsarte.ExactCubicExtremal 7 3 ∧
  BochnerDelsarte.ExactCubicExtremal 8 4 ∧
  BochnerDelsarte.ExactCubicExtremal 9 4 ∧
  BochnerDelsarte.ExactCubicExtremal 10 1 ∧
  BochnerDelsarte.ExactCubicExtremal 11 1 ∧
  BochnerDelsarte.ExactCubicExtremal 12 2 ∧
  BochnerDelsarte.ExactCubicExtremal 13 4 ∧
  BochnerDelsarte.ExactCubicExtremal 14 3 ∧
  BochnerDelsarte.ExactCubicExtremal 15 1 ∧
  BochnerDelsarte.ExactCubicExtremal 16 4 ∧
  BochnerDelsarte.ExactCubicExtremal 17 1 ∧
  BochnerDelsarte.ExactCubicExtremal 18 4 ∧
  BochnerDelsarte.ExactCubicExtremal 19 4 ∧
  BochnerDelsarte.ExactCubicExtremal 25 5 ∧
  BochnerDelsarte.ExactCubicExtremal 31 6

/-- Crown C5 (Pillar 3a — Chandra–Furst–Lipton 3-Party & 4-Party NOF Corners Reduction & Converse):
    Exact deterministic NOF lower bounds `M² ≤ 2^c · c₂` (2D corners) and `M³ ≤ 2^c · c₃` (3D corners),
    plus the exact converse lifting any 3-AP-free `T`-coloring of `[0, 4N]` to a `T`-cylinder cover of `Exactly-N`. -/
def C5_NOF_CFL_Corners_And_Converse : Prop :=
  (∀ (M c2_max : Nat) (P : NOFGridNorm.NOF3Protocol),
    (∀ x y z, x < M → y < M → z ≤ 2 * M → P.eval x y z = decide (x + y + z = 2 * M)) →
    (∀ A : Nat → Nat → Bool, NOFGridNorm.IsCornerFree2D M A → NOFGridNorm.card2D M A ≤ c2_max) →
    M * M ≤ 2 ^ P.depth * c2_max) ∧
  (∀ (N T : Nat) (col : Nat → Nat),
    (∀ u ≤ 4 * N, col u < T) →
    (∀ a d, 0 < d → a + 2 * d ≤ 4 * N →
      ¬ (col a = col (a + d) ∧ col (a + d) = col (a + 2 * d))) →
    let cyl (i x y z : Nat) : Bool :=
      (col (N + y + 2 * z) == i) && (col (2 * N + z - x) == i) && (col (3 * N - 2 * x - y) == i)
    (∀ i, NOFGridNorm.IsCylinder3 (cyl i)) ∧
    (∀ x y z, x ≤ N → y ≤ N → z ≤ N →
      (x + y + z = N ↔ ∃ i < T, cyl i x y z = true))) ∧
  (∀ (M c3_max : Nat) (P : NOFGridNorm.NOF4Protocol),
    (∀ x y z w, x < M → y < M → z < M → w ≤ 3 * M → P.eval x y z w = decide (x + y + z + w = 3 * M)) →
    (∀ A : Nat → Nat → Nat → Bool, NOFGridNorm.IsCornerFree3D M A → NOFGridNorm.card3D M A ≤ c3_max) →
    M ^ 3 ≤ 2 ^ P.depth * c3_max)

/-- Crown C6 (Pillar 3b — `arXiv:2505.01587` Footnote-4 Exponential Separation & BNS Box-Norm Mixing):
    All-`(n, k)` exact exponential separation `box3Norm8 = N^6` vs slice `gridNormK2k = Schatten2k = N^{k+1}`,
    exact `K_3` vs `C_4` matrix box-mixing inequality, and Babai–Nisan–Szegedy 3-cylinder discrepancy bound. -/
def C6_Footnote4_Exponential_Separation_And_BNS_Mixing : Prop :=
  (∀ (n k : Nat), 1 ≤ k →
    let N := 2 ^ n
    (∀ x y z, NOFGridNorm.footnote4F n x y z =
      negOnePow (dotF2 n y z) * negOnePow (dotF2 n x z) * negOnePow (dotF2 n x y)) ∧
    NOFGridNorm.box3Norm8 N (NOFGridNorm.footnote4F n) = (N : Int) ^ 6 ∧
    (∀ z < N, NOFGridNorm.gridNormK2k N k (fun x y => NOFGridNorm.footnote4F n x y z) = (N : Int) ^ (k + 1)) ∧
    (∀ z < N, NOFGridNorm.gridNormSchatten2k N k (fun x y => NOFGridNorm.footnote4F n x y z) = (N : Int) ^ (k + 1))) ∧
  (∀ (N : Nat) (f g h : Nat → Nat → Int),
    (NOFGridNorm.triCount N f g h) ^ 4 ≤
      (NOFGridNorm.frobNorm2 N f) ^ 2 * NOFGridNorm.box2Norm4 N g * NOFGridNorm.box2Norm4 N h) ∧
  (∀ (N : Nat) (F : Nat → Nat → Nat → Int) (a b c : Nat → Nat → Int),
    (∀ y < N, ∀ z < N, a y z * a y z ≤ 1) →
    (∀ x < N, ∀ z < N, b x z * b x z ≤ 1) →
    (∀ x < N, ∀ y < N, c x y * c x y ≤ 1) →
    (sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z =>
      F x y z * a y z * b x z * c x y)))) ^ 8 ≤
    (N : Int) ^ 18 * NOFGridNorm.box3Norm8 N F)

/-- Crown C7 (Pillar 4a — Exact All-`k` Dyadic & Ternary Non-Classical Polynomial Towers):
    Universal exact divisibility and sharp non-divisibility for dyadic carry phases (`2^k ∣ Δ^{k+1} wt_2`,
    `2^k ∤ Δ_1^k wt_2(0)`) and ternary carry phases (`3^k ∣ Δ^{2k} wt_3`, `3^k ∤ Δ_{e0}^{2k-1} wt_3(0)`). -/
def C7_NonClassical_Dyadic_And_Ternary_Tower : Prop :=
  (∀ (n k : Nat) (h : Nat) (hs : List Nat), hs.length = k → ∀ x : Nat,
    ((2 ^ k : Nat) : Int) ∣ NonClassicalUs.iterDiffF2 (h :: hs) (NonClassicalUs.wt2 n) x) ∧
  (∀ (n k : Nat), 1 ≤ n → 1 ≤ k →
    NonClassicalUs.iterDiffF2 (List.replicate k 1) (NonClassicalUs.wt2 n) 0 = (-2 : Int) ^ (k - 1) ∧
    ¬ (((2 ^ k : Nat) : Int) ∣ NonClassicalUs.iterDiffF2 (List.replicate k 1) (NonClassicalUs.wt2 n) 0)) ∧
  (∀ (n k : Nat) (hs : List (NonClassicalUs.Vec3 n)), hs.length = 2 * k → ∀ x : NonClassicalUs.Vec3 n,
    ((3 ^ k : Nat) : Int) ∣ NonClassicalUs.iterDiffF3 hs (NonClassicalUs.wt3 n) x) ∧
  (∀ (n k : Nat), 1 ≤ n → 1 ≤ k →
    let e0 : NonClassicalUs.Vec3 n := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let z0 : NonClassicalUs.Vec3 n := fun _ => ⟨0, by omega⟩
    ¬ (((3 ^ k : Nat) : Int) ∣ NonClassicalUs.iterDiffF3 (List.replicate (2 * k - 1) e0) (NonClassicalUs.wt3 n) z0))

/-- Crown C8 (Pillar 4b — Quantum Stabilizer `W^4 = 2^n U^3` Bridge, CCZ `11/32` Gap & Exact 4D Rank Separation):
    Exact all-`n` Weyl–Pauli 4th-moment identity, `±1` quadratic-stabilizer rigidity, exact 3-qubit CCZ
    magic gap `11/32`, and exact all-`N` 4D Partition Rank `1` vs Slice Rank `N` separation on `I_N ⊗ I_N`. -/
def C8_Quantum_Stabilizer_U3_And_4D_Rank_Separation : Prop :=
  (∀ (n : Nat) (ψ : Nat → Int),
    NonClassicalUs.stabMoment4 n ψ = ((2 ^ n : Nat) : Int) * NonClassicalUs.gowersU3Norm8 n ψ) ∧
  (∀ (n : Nat) (ψ : Nat → Int), (∀ x < 2 ^ n, ψ x * ψ x = 1) →
    let N : Nat := 2 ^ n
    let cube (x h1 h2 h3 : Nat) : Int :=
      ψ x * ψ (x ^^^ h1) * ψ (x ^^^ h2) * ψ (x ^^^ h1 ^^^ h2) *
      ψ (x ^^^ h3) * ψ (x ^^^ h1 ^^^ h3) * ψ (x ^^^ h2 ^^^ h3) * ψ (x ^^^ h1 ^^^ h2 ^^^ h3)
    NonClassicalUs.stabMoment4 n ψ ≤ (N : Int) ^ 5 ∧
    (NonClassicalUs.stabMoment4 n ψ = (N : Int) ^ 5 ↔
      ∀ x < N, ∀ h1 < N, ∀ h2 < N, ∀ h3 < N, cube x h1 h2 h3 = 1)) ∧
  (NonClassicalUs.gowersU3Norm8 3 NonClassicalUs.cczMagicState = 1408 ∧
   NonClassicalUs.stabMoment4 3 NonClassicalUs.cczMagicState = 11264 ∧
   32 * NonClassicalUs.stabMoment4 3 NonClassicalUs.cczMagicState = 11 * ((2 ^ 3 : Nat) : Int) ^ 5) ∧
  (∀ (N : Nat), 1 ≤ N →
    NonClassicalUs.HasPartitionRank4Le1 N NonClassicalUs.diagProdTensor4 ∧
    NonClassicalUs.HasSliceRank4Le N N NonClassicalUs.diagProdTensor4 ∧
    (∀ r < N, ¬ NonClassicalUs.HasSliceRank4Le N r NonClassicalUs.diagProdTensor4))

/-- Crown C9 (Pillar 5 — `[AT]` Appendix A & B Submodularity, `d`-Corner Code, Matroid Greedy & Adelic Lock):
    Abelian product-code projection submodularity & cut-rank divisibility, exact `d`-corner non-MDS law,
    Rado–Edmonds matroid greedy optimality via Abel summation-by-parts, and `p`-adic ultrametric 3-AP lock. -/
def C9_ATG_Submodularity_CornerCode_Matroid_And_Adelic : Prop :=
  (∀ {k : Nat} (C : ATGSubmodularity.AbelianProductCode k) (S T : Nat → Bool),
    ATGSubmodularity.projCard C (fun i => S i || T i) * ATGSubmodularity.projCard C (fun i => S i && T i) ≤
    ATGSubmodularity.projCard C S * ATGSubmodularity.projCard C T) ∧
  (∀ {k : Nat} (C : ATGSubmodularity.AbelianProductCode k) (S : Nat → Bool),
    let Sc := fun i => !S i
    ATGSubmodularity.kernelCard C S * ATGSubmodularity.kernelCard C Sc ≤ C.words.length ∧
    C.words.length ≤ ATGSubmodularity.projCard C S * ATGSubmodularity.projCard C Sc) ∧
  (∀ (d m : Nat), 2 ≤ d → 2 ≤ m →
    (∀ pt ≤ d, ∀ y : Nat → Nat, (∀ j < d, y j < m) → ∀ h < m,
      ∃ x : Nat → Nat, (∀ j < d, x j < m) ∧ ∀ j < d, ATGSubmodularity.dCornerVertex m x h pt j = y j) ∧
    (∀ pt1 ≤ d, ∀ pt2 ≤ d, pt1 ≠ pt2 →
      ∀ (x1 x2 : Nat → Nat) (h1 h2 : Nat),
        (∀ j < d, x1 j < m) → (∀ j < d, x2 j < m) → h1 < m → h2 < m →
        (∀ j < d, ATGSubmodularity.dCornerVertex m x1 h1 pt1 j = ATGSubmodularity.dCornerVertex m x2 h2 pt1 j) →
        (∀ j < d, ATGSubmodularity.dCornerVertex m x1 h1 pt2 j = ATGSubmodularity.dCornerVertex m x2 h2 pt2 j) →
        h1 = h2 ∧ ∀ j < d, x1 j = x2 j) ∧
    (3 ≤ d → m ^ (d + 1) < m ^ (2 * d))) ∧
  (∀ (n : Nat) (M : ATGSubmodularity.FinMatroid n),
    let g (i : Nat) : Int :=
      (M.rk (ATGSubmodularity.prefixMask (i + 1)) : Int) - (M.rk (ATGSubmodularity.prefixMask i) : Int)
    (∀ i < n, g i = 0 ∨ g i = 1) ∧
    (∀ S : Nat → Bool, ATGSubmodularity.sumSubset n S g ≤ (M.rk S : Int)) ∧
    (∀ (w : Nat → Int), (∀ j < n, w (j + 1) ≤ w j) → w n = 0 →
      ∀ (x : Nat → Int), (∀ S : Nat → Bool, ATGSubmodularity.sumSubset n S x ≤ (M.rk S : Int)) →
      sumRangeInt n (fun i => w i * x i) ≤ sumRangeInt n (fun i => w i * g i))) ∧
  (∀ {p : Nat}, ATGSubmodularity.IsPrimeNat p →
    (∀ a b, 0 < a → 0 < b → min (ATGSubmodularity.vp p a) (ATGSubmodularity.vp p b) ≤ ATGSubmodularity.vp p (a + b)) ∧
    (∀ a b, 0 < a → 0 < b → ATGSubmodularity.vp p a < ATGSubmodularity.vp p b →
      ATGSubmodularity.vp p (a + b) = ATGSubmodularity.vp p a) ∧
    (3 ≤ p → ∀ a d, 0 < a → 0 < d →
      ATGSubmodularity.vp p a = ATGSubmodularity.vp p (a + d) →
      ATGSubmodularity.vp p a = ATGSubmodularity.vp p (a + 2 * d) →
      ATGSubmodularity.vp p a ≤ ATGSubmodularity.vp p d))

/-- Crown C10 (Pillar 6 — Sovereign Behrend, Multiplicative Prime-Encoding Export & Curved Parabola Shells):
    Zero-external-dependency digit-curvature Behrend construction, multiplicative 3-AP and general `k`-AP-free
    prime-encoding exports, 6-element witness `[12, 18, 20, 45, 50, 75]`, and simultaneous parabola + 3-AP-free
    curved lattice shells for all `(B, d)`. -/
def C10_Sovereign_Behrend_Multiplicative_And_Parabola_Shell : Prop :=
  (∀ (B d : Nat), 2 ≤ B →
    ∃ (R : Nat) (S : List Nat),
      R ≤ d * (B - 1) ^ 2 ∧ S.Nodup ∧ (∀ u ∈ S, u < (2 * B - 1) ^ d) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ b = c) ∧
      B ^ d ≤ (d * (B - 1) ^ 2 + 1) * S.length) ∧
  (∀ (ps : List Nat) (B : Nat), ps.Nodup → (∀ p ∈ ps, ATGSubmodularity.IsPrimeNat p) → 2 ≤ B →
    let d := ps.length
    ∃ (R : Nat) (M : List Nat),
      R ≤ d * (B - 1) ^ 2 ∧ M.Nodup ∧ (∀ u ∈ M, 0 < u) ∧
      (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * c = b * b → a = b ∧ b = c) ∧
      B ^ d ≤ (d * (B - 1) ^ 2 + 1) * M.length) ∧
  (∀ (ps : List Nat) (k : Nat), ps.Nodup → (∀ p ∈ ps, ATGSubmodularity.IsPrimeNat p) →
    ∀ (E : List (List Nat)), (∀ x ∈ E, x.length = ps.length) →
    (∀ (seq : Nat → List Nat),
      (∀ i < k, seq i ∈ E) →
      (∀ i, i + 2 < k → ∀ j < ps.length,
        (seq i).getD j 0 + (seq (i + 2)).getD j 0 = 2 * (seq (i + 1)).getD j 0) →
      ∀ i < k, seq i = seq 0) →
    ∀ (a : Nat → Nat),
      (∀ i < k, a i ∈ E.map (SovereignBehrend.primeEncode ps)) →
      (∀ i, i + 2 < k → a i * a (i + 2) = a (i + 1) * a (i + 1)) →
      ∀ i < k, a i = a 0) ∧
  (let W : List Nat := [12, 18, 20, 45, 50, 75]
   W.length = 6 ∧
   W.all (fun a => W.all (fun b => W.all (fun c =>
     if a * c == b * b then (a == b && b == c) else true))) = true) ∧
  (∀ (B d : Nat),
    let Rmax := d * (B * (B - 1))
    ∃ (R : Nat) (S_shell : List (List Nat × List Nat)),
      R ≤ Rmax ∧
      (∀ p ∈ S_shell, p.1 ∈ SovereignBehrend.digitCube B d ∧
        p.2 ∈ SovereignBehrend.digitCube B d ∧ SovereignBehrend.curvedPotential p.1 p.2 = R) ∧
      B ^ (2 * d) ≤ (Rmax + 1) * S_shell.length ∧
      (∀ c : Nat, ∀ p0 ∈ S_shell, ∀ p1 ∈ S_shell, ∀ p2 ∈ S_shell,
        (∀ j < d, p0.1.getD j 0 + p2.1.getD j 0 = 2 * p1.1.getD j 0) →
        (∀ j < d, ((p0.2.getD j 0 : Int) + (p2.2.getD j 0 : Int) - 2 * (p1.2.getD j 0 : Int)) =
          2 * (c : Int) * (((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)) *
                           ((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)))) →
        p0.1 = p1.1 ∧ p1.1 = p2.1))

end Challenge
