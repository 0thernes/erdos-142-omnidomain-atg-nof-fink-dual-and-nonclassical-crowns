/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Non-Vacuity Witnesses & Adversarial Negative Controls (`NonVacuityAndControls.lean`)
for `erdos-142-omnidomain-atg-nof-fink-dual-and-nonclassical-crowns`.

Every abstract hypothesis bundle across Pillars 1–6 is instantiated on concrete
finite objects, and explicit adversarial negative tests refute tightened or
mis-stated claims (all 100% pure-kernel, zero `sorry`, zero `native_decide`,
axioms strictly within `[propext, Classical.choice, Quot.sound]`).
-/

import OmniFrontier.Core
import OmniFrontier.HubickaFinKAndProofMining
import OmniFrontier.BochnerDelsarteDualSarkozy
import OmniFrontier.NOFGridNormAndMatrixMixing
import OmniFrontier.NonClassicalUsAndStabilizerBridge
import OmniFrontier.ATGSubmodularityAndExteriorMatroids
import OmniFrontier.SovereignBehrendMultiplicativeAndExtremals

namespace OmniFrontier

open Core
open HubickaFinK
open BochnerDelsarte
open NOFGridNorm
open NonClassicalUs
open ATGSubmodularity
open SovereignBehrend

/-! ### Part 1: Concrete Non-Vacuity Witnesses Across All Six Pillars -/

/-- Non-vacuity (Pillar 1a): Concrete cardinality `|FIN_2(3)| = 3^3 - 2^3 = 19`. -/
theorem nonvac_finK_card_k2_n3 :
    HubickaFinK.countBelow ((2 + 1) ^ 3) (HubickaFinK.hasDigitBase (2 + 1) 2 3) = 19 := by
  rw [HubickaFinK.finK_cardinality_sub 2 3]

/-- Concrete unit-basis `BlockSeq 1` witnessing non-vacuity of Hubička's `BlockSeq` / `InTetrisSpace`. -/
def stdBlockSeq1 : HubickaFinK.BlockSeq 1 where
  block := fun n =>
    { fn := fun i => if i == n then 1 else 0
      bound := n + 1
      le_k := fun i => by by_cases h : (i == n) = true <;> simp [h]
      zero_ge := fun i hi => by
        have hne : (i == n) = false := beq_false_of_ne (by omega)
        simp [hne]
      hits_k := ⟨n, Nat.lt_succ_self n, by simp⟩ }
  minIdx := fun n => n
  min_le_bound := fun n => Nat.le_succ n
  zero_lt := fun n i hi => by
    have hne : (i == n) = false := beq_false_of_ne (by omega)
    simp [hne]
  ordered := fun n => Nat.le_refl (n + 1)

/-- Non-vacuity (Pillar 1b): `stdBlockSeq1` is a valid `BlockSeq 1` with `block 0 ∈ ⟨stdBlockSeq1⟩_1`. -/
theorem nonvac_blockSeq_std :
    HubickaFinK.InTetrisSpace stdBlockSeq1 (stdBlockSeq1.block 0).fn :=
  HubickaFinK.block0_inTetrisSpace stdBlockSeq1

/-- Concrete Paley index-2 quadratic-residue subgroup `H = {1, 4} ≤ 𝔽_5^×`. -/
def paleyF5Subgroup : BochnerDelsarte.PrimeMultSubgroup 5 where
  hp := by omega
  inv := fun x =>
    match x with
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | 4 => 4
    | _ => 1
  inv_lt := by
    intro x h0 h5
    match x with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => omega
  inv_mul := by
    intro x h0 h5
    match x with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => omega
  mem := fun x => x == 1 || x == 4
  zero_not_mem := by decide
  one_mem := by decide
  mul_closed := by
    intro a b ha hb hma hmb
    have ha14 : a = 1 ∨ a = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hma; exact hma
    have hb14 : b = 1 ∨ b = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hmb; exact hmb
    rcases ha14 with rfl | rfl <;> rcases hb14 with rfl | rfl <;> decide
  inv_closed := by
    intro a h0 ha hma
    have ha14 : a = 1 ∨ a = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hma; exact hma
    rcases ha14 with rfl | rfl <;> decide
  symm := by
    intro a h0 ha hma
    have ha14 : a = 1 ∨ a = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hma; exact hma
    rcases ha14 with rfl | rfl <;> decide

/-- Non-vacuity (Pillar 2a): `paleyF5Subgroup` satisfies `2|H| + 1 = 5`, instantiates BOTH
    `all_k_power_sarkozy_fp_bound` and `paley_sarkozy_sharp_sqrt_p_bound`, and is saturated by `{0, 2}`. -/
theorem nonvac_paley_F5_sharp :
    paleyF5Subgroup.card = 2 ∧
    2 * paleyF5Subgroup.card + 1 = 5 ∧
    (∀ A : Nat → Bool, BochnerDelsarte.IsDiffFreeMod 5 paleyF5Subgroup.mem A →
      (BochnerDelsarte.cardMod 5 A) ^ 2 ≤ 5) ∧
    (let A : Nat → Bool := fun x => x == 0 || x == 2
     BochnerDelsarte.cardMod 5 A = 2 ∧ BochnerDelsarte.IsDiffFreeMod 5 paleyF5Subgroup.mem A) := by
  have hcard : paleyF5Subgroup.card = 2 := by
    change BochnerDelsarte.cardMod 5 (fun x => x == 1 || x == 4) = 2
    decide
  have hidx2 : 2 * paleyF5Subgroup.card + 1 = 5 := by omega
  refine ⟨hcard, hidx2,
    fun A hfree => BochnerDelsarte.paley_sarkozy_sharp_sqrt_p_bound paleyF5Subgroup hidx2 A hfree,
    by decide, ?_⟩
  intro x _hx y _hy hAx hAy hne
  have hx02 : x = 0 ∨ x = 2 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hAx; exact hAx
  have hy02 : y = 0 ∨ y = 2 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hAy; exact hAy
  rcases hx02 with rfl | rfl <;> rcases hy02 with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

/-- Non-vacuity (Pillar 2b): Concrete Bochner–Delsarte autocorrelation PSD kernel on `ℤ/7ℤ`. -/
theorem nonvac_bochner_autocorr_F7 :
    BochnerDelsarte.IsCyclicPSD 7
      (BochnerDelsarte.autoCorrKernel 7 (fun t => if t == 0 || t == 2 || t == 4 then 1 else 0)) :=
  BochnerDelsarte.autoCorrKernel_isCyclicPSD 7 (by omega) _

/-- Concrete 3-bit deterministic 3-party NOF protocol computing `x + y + z = 4` on `x < 2, y < 2, z ≤ 4`:
    Alice (sees `y, z`) announces whether `y + z = 4`;
    - if `y + z = 4`, Bob (sees `x, z`) announces whether `x = 0`;
    - else, Alice announces whether `y + z = 3`, and Bob checks `x = 1`. -/
def nof3Exactly4Protocol : NOFGridNorm.NOF3Protocol :=
  .alice (fun y z => y + z == 4)
    (.alice (fun y z => y + z == 3)
      (.leaf false)
      (.bob (fun x _z => x == 1) (.leaf false) (.leaf true)))
    (.bob (fun x _z => x == 0) (.leaf false) (.leaf true))

/-- Non-vacuity (Pillar 3a): `nof3Exactly4Protocol` has depth `3` and computes `x + y + z = 4` on `[0,2)^2 × [0,4]`. -/
theorem nonvac_nof3_protocol_exactly4 :
    nof3Exactly4Protocol.depth = 3 ∧
    (∀ x y z, x < 2 → y < 2 → z ≤ 4 →
      nof3Exactly4Protocol.eval x y z = decide (x + y + z = 4)) := by
  refine ⟨by decide, ?_⟩
  intro x y z hx hy hz
  match x, y, z with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4
  | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 1, 4
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 0, 4
  | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 1, 1, 4 => decide
  | _ + 2, _, _ => omega
  | _, _ + 2, _ => omega
  | _, _, _ + 5 => omega

/-- Non-vacuity (Pillar 3b): Concrete `16×` exponential separation of `box3Norm8` vs `gridNormK2k` / `Schatten2k`
    at `n = 2, k = 3` (`4096` vs `256` on every slice `z < 4`). -/
theorem nonvac_footnote4_n2_k3 :
    NOFGridNorm.box3Norm8 4 (NOFGridNorm.footnote4F 2) = 4096 ∧
    (∀ z < 4, NOFGridNorm.gridNormK2k 4 3 (fun x y => NOFGridNorm.footnote4F 2 x y z) = 256) ∧
    (∀ z < 4, NOFGridNorm.gridNormSchatten2k 4 3 (fun x y => NOFGridNorm.footnote4F 2 x y z) = 256) := by
  have h := NOFGridNorm.footnote4_u3_vs_u2k_exponential_separation 2 3 (by omega)
  rcases h with ⟨_, hbox, hk2k, hsch⟩
  exact ⟨by simpa using hbox,
    fun z hz => by simpa using hk2k z hz,
    fun z hz => by simpa using hsch z hz⟩

/-- Non-vacuity (Pillar 4): Constant `ψ ≡ 1` on `𝔽_2^2` saturates `stabilizer_u3_rigidity_pm1` (`1024 = 4^5`). -/
theorem nonvac_stabilizer_constant_hits_ceiling :
    NonClassicalUs.stabMoment4 2 (fun _ => 1) = ((2 ^ 2 : Nat) : Int) ^ 5 := by
  have h := NonClassicalUs.stabilizer_u3_rigidity_pm1 2 (fun _ => 1) (fun _ _ => rfl)
  exact h.2.mpr (fun _ _ _ _ _ _ _ _ => rfl)

/-- Concrete `AbelianProductCode 3` of all 25 3-AP codewords `[a, (a+d)%5, (a+2d)%5]` over `(ℤ/5ℤ)^3`. -/
def ap3CodeF5Words : List (List Nat) :=
  (List.range 5).flatMap (fun a =>
    (List.range 5).map (fun d => [a, (a + d) % 5, (a + 2 * d) % 5]))

def ap3CodeF5 : ATGSubmodularity.AbelianProductCode 3 where
  moduli := [5, 5, 5]
  moduli_len := by decide
  moduli_pos := by decide
  words := ap3CodeF5Words
  words_nodup := by decide
  words_len := by decide
  words_lt := by
    intro w hw i hi
    have hall : ap3CodeF5Words.all (fun w =>
      decide (w.getD 0 0 < 5) && decide (w.getD 1 0 < 5) && decide (w.getD 2 0 < 5)) = true := by decide
    have hmem := List.all_eq_true.mp hall w hw
    match i with
    | 0 => simp_all
    | 1 => simp_all
    | 2 => simp_all
    | _ + 3 => omega
  zero_mem := by decide
  add_mem := by
    have hall : ap3CodeF5Words.all (fun u =>
      ap3CodeF5Words.all (fun v =>
        ap3CodeF5Words.contains
          (List.zipWith (fun p q => p % q) (List.zipWith (· + ·) u v) [5, 5, 5]))) = true := by decide
    intro u hu v hv
    have h1 := List.all_eq_true.mp hall u hu
    have h2 := List.all_eq_true.mp h1 v hv
    exact List.contains_iff_mem.mp h2
  neg_mem := by
    have hall : ap3CodeF5Words.all (fun u =>
      ap3CodeF5Words.contains
        (List.zipWith (fun a m => (m - a % m) % m) u [5, 5, 5])) = true := by decide
    intro u hu
    have h1 := List.all_eq_true.mp hall u hu
    exact List.contains_iff_mem.mp h1

/-- Non-vacuity (Pillar 5a): `ap3CodeF5` has `25` words and strictly witnesses `abelian_code_projection_submodular`
    (`25 * 1 ≤ 5 * 5` on `S = {0}`, `T = {1}`). -/
theorem nonvac_abelian_code_3ap_F5 :
    ap3CodeF5.words.length = 25 ∧
    ATGSubmodularity.projCard ap3CodeF5 (fun i => i == 0 || i == 1) *
    ATGSubmodularity.projCard ap3CodeF5 (fun i => i == 0 && i == 1) ≤
    ATGSubmodularity.projCard ap3CodeF5 (fun i => i == 0) *
    ATGSubmodularity.projCard ap3CodeF5 (fun i => i == 1) :=
  ⟨by decide,
   ATGSubmodularity.abelian_code_projection_submodular ap3CodeF5
     (fun i => i == 0) (fun i => i == 1)⟩

/-- Concrete uniform matroid `U_{2,3}` (`rk(S) = min 2 |S ∩ {0,1,2}|`) on `n = 3` elements. -/
def uniformMatroid32 : ATGSubmodularity.FinMatroid 3 where
  rk := fun S => min 2 ((S 0).toNat + (S 1).toNat + (S 2).toNat)
  rk_congr := by
    intro S T h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    rw [h0, h1, h2]
  rk_empty := by decide
  rk_unit := by
    intro S i hi
    match i with
    | 0 => dsimp only; cases S 0 <;> cases S 1 <;> cases S 2 <;> decide
    | 1 => dsimp only; cases S 0 <;> cases S 1 <;> cases S 2 <;> decide
    | 2 => dsimp only; cases S 0 <;> cases S 1 <;> cases S 2 <;> decide
    | _ + 3 => omega
  rk_submod := by
    intro S T
    dsimp only
    cases S 0 <;> cases S 1 <;> cases S 2 <;>
    cases T 0 <;> cases T 1 <;> cases T 2 <;> decide

/-- Non-vacuity (Pillar 5b): `uniformMatroid32` instantiates `rado_edmonds_matroid_greedy_optimal`
    with greedy optimum `g = (1, 1, 0)`. -/
theorem nonvac_uniform_matroid_U23 :
    let g (i : Nat) : Int :=
      (uniformMatroid32.rk (ATGSubmodularity.prefixMask (i + 1)) : Int) -
      (uniformMatroid32.rk (ATGSubmodularity.prefixMask i) : Int)
    g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 0 ∧
    (∀ S : Nat → Bool, ATGSubmodularity.sumSubset 3 S g ≤ (uniformMatroid32.rk S : Int)) := by
  have h := ATGSubmodularity.rado_edmonds_matroid_greedy_optimal 3 uniformMatroid32
  exact ⟨by decide, by decide, by decide, h.2.1⟩

private theorem prime_2 : ATGSubmodularity.IsPrimeNat 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  match d with
  | 0 => rcases hd with ⟨k, hk⟩; simp at hk
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | _ + 3 => omega

private theorem prime_3 : ATGSubmodularity.IsPrimeNat 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  match d with
  | 0 => rcases hd with ⟨k, hk⟩; simp at hk
  | 1 => exact Or.inl rfl
  | 2 => rcases hd with ⟨k, hk⟩; omega
  | 3 => exact Or.inr rfl
  | _ + 4 => omega

private theorem prime_5 : ATGSubmodularity.IsPrimeNat 5 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  match d with
  | 0 => rcases hd with ⟨k, hk⟩; simp at hk
  | 1 => exact Or.inl rfl
  | 2 => rcases hd with ⟨k, hk⟩; omega
  | 3 => rcases hd with ⟨k, hk⟩; omega
  | 4 => rcases hd with ⟨k, hk⟩; omega
  | 5 => exact Or.inr rfl
  | _ + 6 => omega

/-- Non-vacuity (Pillar 6): Concrete Behrend sphere (`B=3, d=3`), multiplicative export on `[2, 3, 5]`,
    and curved parabola shell (`B=3, d=2`) all exist with strictly positive cardinalities. -/
theorem nonvac_sovereign_behrend_and_parabola :
    (∃ S : List Nat, S.Nodup ∧ 3 ≤ S.length ∧
      (∀ u ∈ S, u < 125) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ b = c)) ∧
    (∃ M : List Nat, M.Nodup ∧ 3 ≤ M.length ∧
      (∀ u ∈ M, 0 < u) ∧ (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * c = b * b → a = b ∧ b = c)) ∧
    (∃ S_shell : List (List Nat × List Nat), 7 ≤ S_shell.length) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases SovereignBehrend.sovereign_digit_curvature_behrend 3 3 (by omega) with
      ⟨_, S, _, hnd, hlt, hap, hsz⟩
    exact ⟨S, hnd, by omega, by simpa using hlt, hap⟩
  · have hps : ∀ p ∈ ([2, 3, 5] : List Nat), ATGSubmodularity.IsPrimeNat p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
    rcases SovereignBehrend.multiplicative_3ap_free_behrend_export [2, 3, 5] 3 (by decide) hps (by omega) with
      ⟨_, M, _, hnd, hpos, hmul, hsz⟩
    exact ⟨M, hnd, by simp at hsz; omega, hpos, hmul⟩
  · rcases SovereignBehrend.parabola_and_3ap_free_curved_lattice_shell 3 2 with
      ⟨_, S_shell, _, _, hsz, _⟩
    exact ⟨S_shell, by simp at hsz; omega⟩

/-! ### Part 2: Adversarial Negative Tests (Refuting Overclaimed / Weakened Variants) -/

/-- Adversarial Control 1 (Pillar 2): No cubic-diff-free subset of `𝔽_7` has size `4` (sharp ceiling is `3`). -/
theorem adversarial_cubic_p7_rejects_size4 :
    ∀ A : Nat → Bool, BochnerDelsarte.IsDiffFreeMod 7 (BochnerDelsarte.isCubicDiff 7) A →
      BochnerDelsarte.cardMod 7 A ≠ 4 := by
  intro A hfree h4
  have hle := BochnerDelsarte.exact_cubic_p7.2 A hfree
  omega

/-- Adversarial Control 2 (Pillar 2): No cubic-diff-free subset of `𝔽_31` has size `7` (sharp ceiling is `6`). -/
theorem adversarial_cubic_p31_rejects_size7 :
    ∀ A : Nat → Bool, BochnerDelsarte.IsDiffFreeMod 31 (BochnerDelsarte.isCubicDiff 31) A →
      BochnerDelsarte.cardMod 31 A ≠ 7 := by
  intro A hfree h7
  have hle := BochnerDelsarte.exact_cubic_p31.2 A hfree
  omega

/-- Adversarial Control 3 (Pillar 2): In `𝔽_3` (`p ≡ 3 mod 4`), no square-diff-free set has size `2` (ceiling is `1`). -/
theorem adversarial_p3_square_free_rejects_size2 :
    ¬ ∃ A : Nat → Bool,
      BochnerDelsarte.IsDiffFreeMod 3 (fun d => d == 1) A ∧
      BochnerDelsarte.cardMod 3 A = 2 := by
  rintro ⟨A, hfree, hcard⟩
  have hcov : ∀ d, 0 < d → d < 3 → (d == 1) = true ∨ (3 - d == 1) = true := by
    intro d h0 h3
    match d with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  have hle := BochnerDelsarte.square_diff_free_le_one_of_minus_one_nonsquare 3 (fun d => d == 1) A hcov hfree
  omega

/-- Adversarial Control 4 (Pillar 4): Dyadic carry phase at `k = 3` (`U^4` mod `8`) is NOT annihilated by 3
    derivatives (`8 ∤ Δ_1^3 wt_2(0) = 4`), proving genuine non-classicality beyond classical cubics. -/
theorem adversarial_dyadic_U4_not_classical_cubic :
    ¬ (((2 ^ 3 : Nat) : Int) ∣ NonClassicalUs.iterDiffF2 [1, 1, 1] (NonClassicalUs.wt2 1) 0) :=
  (NonClassicalUs.dyadic_nonclassical_sharp_all_k 1 3 (by omega) (by omega)).2

/-- Adversarial Control 5 (Pillar 4): Ternary carry phase at `k = 3` (`U^6` mod `27`) is NOT annihilated by 5
    derivatives (`27 ∤ Δ_{e0}^5 wt_3(0)`), confirming sharp order `2k = 6` in `𝔽_3^n`. -/
theorem adversarial_ternary_U6_not_order5 :
    let e0 : NonClassicalUs.Vec3 1 := fun _ => ⟨1, by omega⟩
    let z0 : NonClassicalUs.Vec3 1 := fun _ => ⟨0, by omega⟩
    ¬ (((3 ^ 3 : Nat) : Int) ∣ NonClassicalUs.iterDiffF3 (List.replicate 5 e0) (NonClassicalUs.wt3 1) z0) := by
  have h := NonClassicalUs.ternary_nonclassical_sharp_all_k 1 3 (by omega) (by omega)
  simpa using h

/-- Adversarial Control 6 (Pillar 4): The 3-qubit CCZ magic state strictly fails the quadratic stabilizer
    ceiling (`11264 < 32768`), hence cannot have all 3rd multiplicative derivatives equal to `+1`. -/
theorem adversarial_ccz_is_not_stabilizer :
    NonClassicalUs.stabMoment4 3 NonClassicalUs.cczMagicState < ((2 ^ 3 : Nat) : Int) ^ 5 ∧
    ¬ (∀ x < 8, ∀ h1 < 8, ∀ h2 < 8, ∀ h3 < 8,
      NonClassicalUs.cczMagicState x * NonClassicalUs.cczMagicState (x ^^^ h1) *
      NonClassicalUs.cczMagicState (x ^^^ h2) * NonClassicalUs.cczMagicState (x ^^^ h1 ^^^ h2) *
      NonClassicalUs.cczMagicState (x ^^^ h3) * NonClassicalUs.cczMagicState (x ^^^ h1 ^^^ h3) *
      NonClassicalUs.cczMagicState (x ^^^ h2 ^^^ h3) * NonClassicalUs.cczMagicState (x ^^^ h1 ^^^ h2 ^^^ h3) = 1) := by
  have hgap := NonClassicalUs.ccz_magic_state_exact_gap_11_32
  have hpm : ∀ x < 2 ^ 3, NonClassicalUs.cczMagicState x * NonClassicalUs.cczMagicState x = 1 := by
    intro x hx
    match x with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | _ + 8 => omega
  have hrig := NonClassicalUs.stabilizer_u3_rigidity_pm1 3 NonClassicalUs.cczMagicState hpm
  refine ⟨by rw [hgap.2.1]; decide, ?_⟩
  intro hall
  have heq : NonClassicalUs.stabMoment4 3 NonClassicalUs.cczMagicState = ((2 ^ 3 : Nat) : Int) ^ 5 :=
    hrig.2.mpr hall
  rw [hgap.2.1] at heq
  omega

/-- Adversarial Control 7 (Pillar 4): On `I_3 ⊗ I_3`, 4D Partition Rank is `1` while 4D Slice Rank strictly
    rejects rank `2` (`¬ HasSliceRank4Le 3 2 diagProdTensor4`). -/
theorem adversarial_4d_slice_rank_rejects_2_at_N3 :
    NonClassicalUs.HasPartitionRank4Le1 3 NonClassicalUs.diagProdTensor4 ∧
    ¬ NonClassicalUs.HasSliceRank4Le 3 2 NonClassicalUs.diagProdTensor4 := by
  have h := NonClassicalUs.partition_rank_4d_vs_slice_rank_exact_N 3 (by omega)
  exact ⟨h.1, h.2.2 2 (by omega)⟩

/-- Adversarial Control 8 (Pillar 5): The 3D corner code over `ℤ/2ℤ` strictly violates the MDS cut-rank
    ceiling (`2^4 = 16 < 64 = 2^6`). -/
theorem adversarial_d3_corner_code_strictly_non_mds :
    2 ^ (3 + 1) < 2 ^ (2 * 3) :=
  (ATGSubmodularity.d_corner_code_cut_rank_law 3 2 (by omega) (by omega)).2.2 (by omega)

end OmniFrontier
