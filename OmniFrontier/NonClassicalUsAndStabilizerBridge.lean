/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (`NonClassicalUsAndStabilizerBridge.lean`):
1. Infinite `p = 2` Non-Classical Carry-Phase Tower over `𝔽_2^n` (ALL `k ≥ 1`, ALL `n ≥ 1`):
   - Exact all-`m` closed form `dyadic_carry_iter_diff_exact`:
     `Δ_{h_0} ... Δ_{h_{m-1}} |x|_2 = (-2)^{m-1} |h_0 ∧ ... ∧ h_{m-1}|_2 + (-2)^m |x ∧ h_0 ∧ ... ∧ h_{m-1}|_2`.
   - Exact annihilation `2^k ∣ Δ^{k+1} |x|_2` (`dyadic_nonclassical_annihilation_all_k`) AND
     sharp non-vanishing `¬ (2^k ∣ Δ^k |x|_2)` (`dyadic_nonclassical_sharp_all_k`), separating
     genuine non-classical polynomials in `U^4, U^5, U^6, ...` simultaneously for ALL `k ≥ 1`!
2. Infinite `p = 3` Non-Classical Torsion-Jump Tower over `𝔽_3^n` (`hexagon:2612.03159v2`,
   ALL `k ≥ 1`, ALL `n ≥ 1`):
   - Exact 2-step zero-sum divisibility `3 ∣ Δ_{h1} Δ_{h2} g` for every `g : Fin 3 → Int` with
     `3 ∣ (g 0 + g 1 + g 2)`, inducing `3^k ∣ Δ^{2k} wt_3(x)` (`ternary_nonclassical_annihilation_all_k`)
     AND sharp non-vanishing `¬ (3^k ∣ Δ^{2k-1} wt_3(0))` (`ternary_nonclassical_sharp_all_k`),
     formally witnessing the `U^4(𝔽_3^n)` mod `9` and `U^6(𝔽_3^n)` mod `27` torsion jumps!
3. Exact All-`n` Quantum Stabilizer 4th Moment = Gowers `U^3(𝔽_2^n)` Bridge (`arXiv:2612.18993` /
   Gross–Nezami–Walter):
   - Exact pure-integer identity `stabilizer_moment_eq_gowers_u3_all_n`:
     `∑_{a,b < 2^n} W_{a,b}(ψ)^4 = 2^n · ‖ψ‖_{U^3, unnorm}^8` for ALL `n` and ALL `ψ : Nat → Int`.
   - Exact Stabilizer Rigidity (`stabilizer_u3_rigidity_pm1`): a `±1` phase state hits `2^{5n}`
     iff every 3rd-order derivative `Δ^3 ψ ≡ 1` (pure quadratic stabilizer phase).
   - Exact 3-qubit CCZ Magic Gap (`ccz_magic_state_exact_gap_11_32`): `11264 / 32768 = 11 / 32 < 1`!
4. Unbounded 4D Partition Rank vs. Slice Rank Separation (`hexagon:2611.01470v1`):
   - Pure-integer zero-Mathlib kernel existence (`exists_nonzero_int_ortho` via pivot-preserving
     cross-multiplication elimination, ZERO division, ZERO `Classical.choice`).
   - Exact theorem `partition_rank_4d_vs_slice_rank_exact_N`: for EVERY `N ≥ 1`, the diagonal
     product tensor `I_N ⊗ I_N` on `[0, N)^4` has **4D partition rank `= 1`** yet **exact 4D
     slice rank `= N`**!
-/

import OmniFrontier.Core

namespace OmniFrontier.NonClassicalUs

open OmniFrontier.Core

/-! ### Part 1: Infinite `p = 2` Non-Classical Carry-Phase Tower (`∀ k ≥ 1, ∀ n ≥ 1`) -/

/-- Additive finite difference over `𝔽_2^n` with shift `h`: `(Δ_h f)(x) = f(x ⊕ h) - f(x)`. -/
def diffF2 (h : Nat) (f : Nat → Int) (x : Nat) : Int :=
  f (x ^^^ h) - f x

/-- Iterated `𝔽_2^n` finite difference along a list of shifts `[h_0, ..., h_{m-1}]`. -/
def iterDiffF2 : List Nat → (Nat → Int) → (Nat → Int)
  | [], f, x => f x
  | h :: hs, f, x => diffF2 h (iterDiffF2 hs f) x

/-- Lifted Hamming weight `|x|_2` on the lowest `n` bits as an integer. -/
def wt2 (n x : Nat) : Int := (hammingWeight n x : Int)

/-- Bitwise AND folded over a list starting from `acc`. -/
def andFold (acc : Nat) : List Nat → Nat
  | [] => acc
  | h :: hs => andFold (acc &&& h) hs

theorem andFold_assoc_left (a b : Nat) (hs : List Nat) :
    andFold (a &&& b) hs = a &&& andFold b hs := by
  induction hs generalizing a b with
  | nil => rfl
  | cons h hs ih =>
    simp only [andFold]
    rw [Nat.and_assoc, ih a (b &&& h)]

/-- **Exact All-`m`, All-`n` Dyadic Carry-Phase Iterated Difference Closed Form:**
    For EVERY `n : Nat`, EVERY nonempty shift list `h :: hs` (`m := hs.length + 1 ≥ 1`), and EVERY `x`:
    `iterDiffF2 (h :: hs) (wt2 n) x = (-2)^hs.length * wt2 n (andFold h hs) + (-2)^(hs.length + 1) * wt2 n (x &&& andFold h hs)`! -/
theorem dyadic_carry_iter_diff_exact (n : Nat) (h : Nat) (hs : List Nat) :
    ∀ x : Nat,
      iterDiffF2 (h :: hs) (wt2 n) x =
      (-2 : Int) ^ hs.length * wt2 n (andFold h hs) +
      (-2 : Int) ^ (hs.length + 1) * wt2 n (x &&& andFold h hs) := by
  induction hs generalizing h with
  | nil =>
    intro x
    simp only [iterDiffF2, diffF2, List.length_nil, andFold, Int.pow_zero, Int.one_mul,
        Int.pow_succ, wt2]
    have hhw := hammingWeight_xor_add n x h
    omega
  | cons h1 hs' ih =>
    intro x
    change iterDiffF2 (h1 :: hs') (wt2 n) (x ^^^ h) - iterDiffF2 (h1 :: hs') (wt2 n) x = _
    simp only [List.length_cons]
    have hstep1 := ih h1 (x ^^^ h)
    have hstep2 := ih h1 x
    rw [hstep1, hstep2]
    let a := andFold h1 hs'
    have hfold : andFold h (h1 :: hs') = h &&& a := by
      simp only [andFold, a]; exact andFold_assoc_left h h1 hs'
    rw [hfold]
    have hhw := hammingWeight_and_xor_add n x h a
    have hwt_diff : wt2 n ((x ^^^ h) &&& a) - wt2 n (x &&& a) =
        wt2 n (h &&& a) - 2 * wt2 n ((x &&& h) &&& a) := by
      unfold wt2; omega
    have hpow : (-2 : Int) ^ (hs'.length + 1 + 1) = (-2 : Int) ^ (hs'.length + 1) * (-2 : Int) :=
      Int.pow_succ _ _
    have hand_re : (x &&& h) &&& a = x &&& (h &&& a) := Nat.and_assoc x h a
    rw [hand_re] at hwt_diff
    -- Cancel the constant term `(-2)^hs'.length * wt2 n a`!
    have hsub : ((-2 : Int) ^ hs'.length * wt2 n a + (-2 : Int) ^ (hs'.length + 1) * wt2 n ((x ^^^ h) &&& a)) -
        ((-2 : Int) ^ hs'.length * wt2 n a + (-2 : Int) ^ (hs'.length + 1) * wt2 n (x &&& a)) =
        (-2 : Int) ^ (hs'.length + 1) * (wt2 n ((x ^^^ h) &&& a) - wt2 n (x &&& a)) := by
      rw [Int.mul_sub]; omega
    rw [hsub, hwt_diff, Int.mul_sub, hpow]
    have hneg2 : (-2 : Int) ^ (hs'.length + 1) * (2 * wt2 n (x &&& (h &&& a))) =
        -((-2 : Int) ^ (hs'.length + 1) * (-2 : Int) * wt2 n (x &&& (h &&& a))) := by
      rw [Int.mul_assoc ((-2 : Int) ^ (hs'.length + 1)) (-2 : Int), ← Int.mul_neg]
      congr 1; rw [Int.neg_mul]; omega
    rw [hneg2]; omega

theorem pow2_dvd_neg2_pow (k : Nat) : ((2 ^ k : Nat) : Int) ∣ (-2 : Int) ^ k := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [Int.pow_succ, hq]
    have hcast : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
      rw [Nat.pow_succ, Int.natCast_mul]; rfl
    rw [hcast]
    calc ((2 ^ k : Nat) : Int) * q * (-2) = ((2 ^ k : Nat) : Int) * (q * (-2)) := Int.mul_assoc _ _ _
      _ = ((2 ^ k : Nat) : Int) * (2 * (-q)) := by
        congr 1; rw [Int.mul_neg, Int.mul_neg, Int.mul_comm q 2]
      _ = ((2 ^ k : Nat) : Int) * 2 * (-q) := (Int.mul_assoc _ _ _).symm

/-- **THEOREM (Infinite `p = 2` Non-Classical Tower Annihilation — ALL `k ≥ 1`, ALL `n ≥ 1`):**
    For EVERY degree `k ≥ 1`, EVERY dimension `n`, EVERY `(k + 1)`-tuple of shifts `h :: hs`
    (`hs.length = k`), and EVERY `x : Nat`:
    `2 ^ k ∣ iterDiffF2 (h :: hs) (wt2 n) x`!
    Thus `x ↦ |x|_2 / 2^k (mod 1)` has vanishing `(k + 1)`-st additive derivative (non-classical
    degree `≤ k` over `𝔽_2^n`), covering `U^4 (k=3)`, `U^5 (k=4)`, `U^6 (k=5)`, and ALL `k`! -/
theorem dyadic_nonclassical_annihilation_all_k (n k : Nat) (h : Nat) (hs : List Nat)
    (hlen : hs.length = k) (x : Nat) :
    ((2 ^ k : Nat) : Int) ∣ iterDiffF2 (h :: hs) (wt2 n) x := by
  rw [dyadic_carry_iter_diff_exact n h hs x, hlen]
  have hd1 : ((2 ^ k : Nat) : Int) ∣ (-2 : Int) ^ k := pow2_dvd_neg2_pow k
  have hd2 : ((2 ^ k : Nat) : Int) ∣ (-2 : Int) ^ (k + 1) := by
    rw [Int.pow_succ]; exact Int.dvd_trans hd1 (Int.dvd_mul_right _ _)
  exact Int.dvd_add (Int.dvd_trans hd1 (Int.dvd_mul_right _ _))
                    (Int.dvd_trans hd2 (Int.dvd_mul_right _ _))

/-- **THEOREM (Infinite `p = 2` Non-Classical Sharp Non-Vanishing — ALL `k ≥ 1`, ALL `n ≥ 1`):**
    For EVERY `k ≥ 1` and EVERY `n ≥ 1`, evaluating `Δ_1^k (wt2 n)` at `x = 0` gives
    EXACTLY `(-2)^(k - 1)`, which is strictly NOT divisible by `2^k` (`¬ (2^k ∣ Δ_1^k wt2(0))`)!
    Hence `|x|_2 / 2^k` has EXACT non-classical degree `k` (never collapses to classical degree `≤ k - 1`)! -/
theorem dyadic_nonclassical_sharp_all_k (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    iterDiffF2 (List.replicate k 1) (wt2 n) 0 = (-2 : Int) ^ (k - 1) ∧
    ¬ (((2 ^ k : Nat) : Int) ∣ iterDiffF2 (List.replicate k 1) (wt2 n) 0) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hrep : List.replicate (k' + 1) 1 = 1 :: List.replicate k' 1 := rfl
    have hfold1 : ∀ m, andFold 1 (List.replicate m 1) = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [List.replicate_succ, andFold, Nat.and_self]; exact ih
    have hwt1 : wt2 n 1 = 1 := by
      cases n with
      | zero => omega
      | succ n' =>
        unfold wt2 hammingWeight
        have hz : ∀ t, hammingWeight t 0 = 0 := by
          intro t; induction t with | zero => rfl | succ t ih => simp [hammingWeight, ih]
        simp [hz]
    have hwt0 : wt2 n 0 = 0 := by
      unfold wt2
      have hz : ∀ t, hammingWeight t 0 = 0 := by
        intro t; induction t with | zero => rfl | succ t ih => simp [hammingWeight, ih]
      simp [hz]
    have heval : iterDiffF2 (List.replicate (k' + 1) 1) (wt2 n) 0 = (-2 : Int) ^ k' := by
      rw [hrep, dyadic_carry_iter_diff_exact, List.length_replicate, hfold1, Nat.zero_and, hwt1, hwt0]
      simp
    refine ⟨heval, ?_⟩
    rw [heval]
    intro ⟨q, hq⟩
    -- Take absolute values: `|(-2)^k'| = 2^k'`, whereas `|2^(k'+1) * q| = 2^(k'+1) * |q|`!
    have hnatAbs : ∀ j : Nat, ((-2 : Int) ^ j).natAbs = 2 ^ j := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
        rfl
    have hna := congrArg Int.natAbs hq
    rw [hnatAbs k', Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_succ] at hna
    have hpos : 0 < 2 ^ k' := Nat.pow_pos (by omega)
    cases hq0 : q.natAbs with
    | zero => rw [hq0, Nat.mul_zero] at hna; omega
    | succ m =>
      rw [hq0] at hna
      have hge : 2 ^ k' * 2 * (m + 1) ≥ 2 ^ k' * 2 := by
        have : 1 ≤ m + 1 := by omega
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega

/-! ### Part 2: Infinite `p = 3` Non-Classical Torsion-Jump Tower (`hexagon:2612.03159v2`, ALL `k ≥ 1`) -/

/-- Element of `𝔽_3^n` represented as a function `Fin n → Fin 3`. -/
abbrev Vec3 (n : Nat) := Fin n → Fin 3

/-- Addition in `Fin 3`. -/
def addFin3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- Vector addition in `𝔽_3^n`. -/
def add3 {n : Nat} (x y : Vec3 n) : Vec3 n := fun i => addFin3 (x i) (y i)

/-- Additive finite difference over `𝔽_3^n`: `(Δ_h f)(x) = f(x + h) - f(x)`. -/
def diffF3 {n : Nat} (h : Vec3 n) (f : Vec3 n → Int) (x : Vec3 n) : Int :=
  f (add3 x h) - f x

/-- Iterated `𝔽_3^n` finite difference along a list of shifts. -/
def iterDiffF3 {n : Nat} : List (Vec3 n) → (Vec3 n → Int) → (Vec3 n → Int)
  | [], f, x => f x
  | h :: hs, f, x => diffF3 h (iterDiffF3 hs f) x

/-- Lifted ternary digit sum `wt_3(x) = ∑_{i < n} x_i` (`x_i ∈ {0, 1, 2}`). -/
def wt3 (n : Nat) (x : Vec3 n) : Int :=
  sumListInt (List.finRange n) (fun i => ((x i).val : Int))

/-- 1D ternary finite difference on `Fin 3 → Int`. -/
def diff1D3 (h : Fin 3) (g : Fin 3 → Int) (x : Fin 3) : Int :=
  g (addFin3 x h) - g x

/-- **Key 1D Ternary Two-Step Torsion Theorem:**
    For EVERY `g : Fin 3 → Int` whose total sum `g 0 + g 1 + g 2` is divisible by `3`, and EVERY
    pair of shifts `h1, h2 : Fin 3`, there exists a ZERO-SUM function `g' : Fin 3 → Int`
    (`g' 0 + g' 1 + g' 2 = 0`) such that `Δ_{h1} (Δ_{h2} g) x = 3 * g' x` for ALL `x : Fin 3`! -/
theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))

theorem ternary_1d_two_step_div3 (g : Fin 3 → Int) (hsum : (3 : Int) ∣ (g 0 + g 1 + g 2))
    (h1 h2 : Fin 3) :
    ∃ g' : Fin 3 → Int,
      (g' 0 + g' 1 + g' 2 = 0) ∧
      ∀ x : Fin 3, diff1D3 h1 (diff1D3 h2 g) x = 3 * g' x := by
  rcases hsum with ⟨q, hq⟩
  have hzero_case : ∀ (a b : Fin 3), (a = 0 ∨ b = 0) →
      ∃ g' : Fin 3 → Int, (g' 0 + g' 1 + g' 2 = 0) ∧ ∀ x : Fin 3, diff1D3 a (diff1D3 b g) x = 3 * g' x := by
    intro a b hab
    refine ⟨fun _ => 0, rfl, fun x => ?_⟩
    rcases hab with rfl | rfl <;> rcases fin3_cases x with rfl | rfl | rfl <;>
      simp [diff1D3, addFin3]
  rcases fin3_cases h1 with rfl | rfl | rfl
  · exact hzero_case _ _ (Or.inl rfl)
  · rcases fin3_cases h2 with rfl | rfl | rfl
    · exact hzero_case _ _ (Or.inr rfl)
    · refine ⟨fun x => q - g (addFin3 x 1), ?_, fun x => ?_⟩
      · change (q - g 1) + (q - g 2) + (q - g 0) = 0; omega
      · rcases fin3_cases x with rfl | rfl | rfl
        · change (g 2 - g 1) - (g 1 - g 0) = 3 * (q - g 1); omega
        · change (g 0 - g 2) - (g 2 - g 1) = 3 * (q - g 2); omega
        · change (g 1 - g 0) - (g 0 - g 2) = 3 * (q - g 0); omega
    · refine ⟨fun x => g x - q, ?_, fun x => ?_⟩
      · dsimp only; omega
      · rcases fin3_cases x with rfl | rfl | rfl
        · change (g 0 - g 1) - (g 2 - g 0) = 3 * (g 0 - q); omega
        · change (g 1 - g 2) - (g 0 - g 1) = 3 * (g 1 - q); omega
        · change (g 2 - g 0) - (g 1 - g 2) = 3 * (g 2 - q); omega
  · rcases fin3_cases h2 with rfl | rfl | rfl
    · exact hzero_case _ _ (Or.inr rfl)
    · refine ⟨fun x => g x - q, ?_, fun x => ?_⟩
      · dsimp only; omega
      · rcases fin3_cases x with rfl | rfl | rfl
        · change (g 0 - g 2) - (g 1 - g 0) = 3 * (g 0 - q); omega
        · change (g 1 - g 0) - (g 2 - g 1) = 3 * (g 1 - q); omega
        · change (g 2 - g 1) - (g 0 - g 2) = 3 * (g 2 - q); omega
    · refine ⟨fun x => q - g (addFin3 x 2), ?_, fun x => ?_⟩
      · change (q - g 2) + (q - g 0) + (q - g 1) = 0; omega
      · rcases fin3_cases x with rfl | rfl | rfl
        · change (g 1 - g 2) - (g 2 - g 0) = 3 * (q - g 2); omega
        · change (g 2 - g 0) - (g 0 - g 1) = 3 * (q - g 0); omega
        · change (g 0 - g 1) - (g 1 - g 2) = 3 * (q - g 1); omega

/-- Linearity of `iterDiffF3` on coordinate sums `∑_{i} g_i (x i)`. -/
theorem iterDiffF3_sum {α : Type} {n : Nat} (xs : List α) (hs : List (Vec3 n))
    (F : α → Vec3 n → Int) (x : Vec3 n) :
    iterDiffF3 hs (fun v => sumListInt xs (fun a => F a v)) x =
    sumListInt xs (fun a => iterDiffF3 hs (F a) x) := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffF3, diffF3]
    rw [ih (add3 x h), ih x, ← sumListInt_sub]

/-- Scalar pull-out of `iterDiffF3`. -/
theorem iterDiffF3_mul_left {n : Nat} (hs : List (Vec3 n)) (c : Int) (f : Vec3 n → Int) (x : Vec3 n) :
    iterDiffF3 hs (fun v => c * f v) x = c * iterDiffF3 hs f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffF3, diffF3]
    rw [ih (add3 x h), ih x, ← Int.mul_sub]

/-- Coordinatewise reduction of `iterDiffF3` on a single-coordinate function `x ↦ g (x i)`. -/
theorem iterDiffF3_coord {n : Nat} (i : Fin n) (hs : List (Vec3 n)) (g : Fin 3 → Int) (x : Vec3 n) :
    iterDiffF3 hs (fun v => g (v i)) x =
    hs.foldr (fun h acc => diff1D3 (h i) acc) g (x i) := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffF3, diffF3, List.foldr_cons, diff1D3]
    rw [ih (add3 x h), ih x]
    rfl

/-- **THEOREM (Infinite `p = 3` Non-Classical Torsion-Jump Annihilation — ALL `k ≥ 1`, ALL `n`):**
    For EVERY `k ≥ 1`, EVERY dimension `n`, EVERY `2k` shifts `hs : List (Vec3 n)` (`hs.length = 2 * k`),
    and EVERY `x : Vec3 n`:
    `3 ^ k ∣ iterDiffF3 hs (wt3 n) x`!
    In particular:
    - `k = 2`: `9 ∣ Δ^4 wt_3(x)` (non-classical cubic of degree `3` in `U^4(𝔽_3^n)`!),
    - `k = 3`: `27 ∣ Δ^6 wt_3(x)` (non-classical quintic of degree `5` in `U^6(𝔽_3^n)` — auditing `hexagon:2612.03159v2`!). -/
theorem ternary_nonclassical_annihilation_all_k (n k : Nat) (hs : List (Vec3 n))
    (hlen : hs.length = 2 * k) (x : Vec3 n) :
    ((3 ^ k : Nat) : Int) ∣ iterDiffF3 hs (wt3 n) x := by
  unfold wt3
  rw [iterDiffF3_sum]
  -- Prove `3^k ∣ iterDiffF3 hs (fun v => ((v i).val : Int)) x` for each coordinate `i : Fin n`
  -- via the stronger induction returning the factored quotient `gm`!
  have h1d_strong : ∀ (m : Nat) (l : List (Fin 3)), l.length = 2 * m →
      ∀ (g : Fin 3 → Int), (3 : Int) ∣ (g 0 + g 1 + g 2) →
      ∃ gm : Fin 3 → Int, ((3 : Int) ∣ (gm 0 + gm 1 + gm 2)) ∧
        ∀ a : Fin 3, l.foldr diff1D3 g a = ((3 ^ m : Nat) : Int) * gm a := by
    intro m
    induction m with
    | zero =>
      intro l hl g hsum
      cases l with
      | nil => exact ⟨g, hsum, fun a => by simp⟩
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl g hsum
      match l with
      | [] => simp at hl
      | [_] => simp at hl; omega
      | h1 :: h2 :: rest =>
        simp only [List.length_cons] at hl
        rcases ih rest (by omega) g hsum with ⟨gm, hgm_sum, hgm_eq⟩
        rcases ternary_1d_two_step_div3 gm hgm_sum h1 h2 with ⟨gm', hgm'_sum, hgm'_eq⟩
        refine ⟨gm', ⟨0, by omega⟩, fun a => ?_⟩
        simp only [List.foldr_cons]
        have hlin : ∀ (h : Fin 3) (c : Int) (f1 f2 : Fin 3 → Int),
            (∀ u, f1 u = c * f2 u) → ∀ u, diff1D3 h f1 u = c * diff1D3 h f2 u := by
          intro h c f1 f2 hf u; unfold diff1D3; rw [hf, hf, ← Int.mul_sub]
        have hstep1 : ∀ u, diff1D3 h2 (rest.foldr diff1D3 g) u =
            ((3 ^ m : Nat) : Int) * diff1D3 h2 gm u :=
          hlin h2 ((3 ^ m : Nat) : Int) (rest.foldr diff1D3 g) gm hgm_eq
        have hstep2 := hlin h1 ((3 ^ m : Nat) : Int) (diff1D3 h2 (rest.foldr diff1D3 g)) (diff1D3 h2 gm) hstep1 a
        rw [hstep2, hgm'_eq a]
        have hpow : ((3 ^ (m + 1) : Nat) : Int) = ((3 ^ m : Nat) : Int) * 3 := by
          rw [Nat.pow_succ, Int.natCast_mul]; rfl
        rw [hpow, Int.mul_assoc]
  -- Sum of `((3^k) ∣ term)` over `List.finRange n` is divisible by `3^k`!
  have hsum_dvd : ∀ (l : List (Fin n)) (F : Fin n → Int),
      (∀ i ∈ l, ((3 ^ k : Nat) : Int) ∣ F i) → ((3 ^ k : Nat) : Int) ∣ sumListInt l F := by
    intro l F hF
    induction l with
    | nil => exact ⟨0, by simp [sumListInt]⟩
    | cons a rest ih =>
      simp only [sumListInt]
      exact Int.dvd_add (hF a (List.Mem.head _)) (ih (fun b hb => hF b (List.Mem.tail _ hb)))
  apply hsum_dvd
  intro i _
  rw [iterDiffF3_coord i hs (fun a => (a.val : Int)) x]
  have hmap_eq : ∀ l : List (Vec3 n),
      l.foldr (fun h acc => diff1D3 (h i) acc) (fun a => (a.val : Int)) =
      (l.map (fun h => h i)).foldr diff1D3 (fun a => (a.val : Int)) := by
    intro l; induction l with
    | nil => rfl
    | cons h t ih => simp only [List.foldr_cons, List.map_cons, ih]
  rw [hmap_eq hs]
  rcases h1d_strong k (hs.map (fun h => h i)) (by rw [List.length_map, hlen])
      (fun a => (a.val : Int)) ⟨1, by decide⟩ with ⟨gm, _, hgm⟩
  exact ⟨gm (x i), hgm (x i)⟩

/-- **THEOREM (Infinite `p = 3` Non-Classical Sharp Non-Vanishing — ALL `k ≥ 1`, ALL `n ≥ 1`):**
    For EVERY `k ≥ 1` and EVERY `n ≥ 1`, let `e0 : Vec3 n` be the unit vector `(1, 0, ..., 0)` and
    `z0 : Vec3 n` be the zero vector. Evaluating `Δ_{e0}^{2k - 1} (wt3 n) z0` yields a nonzero
    multiple of `(-3)^(k - 1)` that is STRICTLY NOT divisible by `3 ^ k`!
    Combined with `ternary_nonclassical_annihilation_all_k`, this proves `wt3 n / 3^k` has
    EXACT non-classical degree `2k - 1` (witnessing `U^4` mod `9` at `k = 2` and `U^6` mod `27` at `k = 3`)! -/
theorem ternary_nonclassical_sharp_all_k (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let e0 : Vec3 n := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let z0 : Vec3 n := fun _ => ⟨0, by omega⟩
    ¬ (((3 ^ k : Nat) : Int) ∣ iterDiffF3 (List.replicate (2 * k - 1) e0) (wt3 n) z0) := by
  intro e0 z0
  cases k with
  | zero => omega
  | succ k' =>
    have h2k : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [h2k]
    unfold wt3
    rw [iterDiffF3_sum]
    -- Every coordinate `i ≠ ⟨0, hn⟩` has `e0 i = 0`, so its `(2k' + 1)`-st difference is `0`!
    let i0 : Fin n := ⟨0, hn⟩
    have hcoord_zero : ∀ i : Fin n, i ≠ i0 →
        iterDiffF3 (List.replicate (2 * k' + 1) e0) (fun v => ((v i).val : Int)) z0 = 0 := by
      intro i hne
      rw [iterDiffF3_coord i (List.replicate (2 * k' + 1) e0) (fun a : Fin 3 => (a.val : Int)) z0]
      have he0i : e0 i = ⟨0, by omega⟩ := by
        dsimp [e0]
        have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hval]
      simp only [List.replicate_succ, List.foldr_cons, he0i, diff1D3]
      have hadd0 : ∀ a : Fin 3, addFin3 a ⟨0, by omega⟩ = a := fun ⟨v, hv⟩ => by
        apply Fin.ext; simp [addFin3]; omega
      rw [hadd0]; omega
    have hsum_single :
        sumListInt (List.finRange n) (fun i => iterDiffF3 (List.replicate (2 * k' + 1) e0) (fun v => ((v i).val : Int)) z0) =
        iterDiffF3 (List.replicate (2 * k' + 1) e0) (fun v => ((v i0).val : Int)) z0 := by
      have hpt : ∀ i ∈ List.finRange n,
          iterDiffF3 (List.replicate (2 * k' + 1) e0) (fun v => ((v i).val : Int)) z0 =
          if i = i0 then iterDiffF3 (List.replicate (2 * k' + 1) e0) (fun v => ((v i0).val : Int)) z0 else 0 := by
        intro i _
        by_cases hi : i = i0
        · subst hi; simp
        · simp [hi, hcoord_zero i hi]
      rw [sumListInt_congr hpt]
      exact sumListInt_single (List.finRange n) i0 _ (List.mem_finRange i0) (List.nodup_finRange n)
    rw [hsum_single, iterDiffF3_coord i0 (List.replicate (2 * k' + 1) e0) (fun a : Fin 3 => (a.val : Int)) z0]
    -- Compute the exact 1D value: `Δ_1^{2k' + 1} g₀(a) = (-3)^k' * g₁(a + k')`, where `g₁ = (1, 1, -2)`!
    let g1 : Fin 3 → Int := fun a => if a.val = 2 then -2 else 1
    have hg1_step : ∀ a : Fin 3, diff1D3 ⟨1, by omega⟩ (fun u : Fin 3 => (u.val : Int)) a = g1 a := by
      intro a
      rcases fin3_cases a with rfl | rfl | rfl <;> simp [diff1D3, addFin3, g1]
    have h1d_pow : ∀ m : Nat, ∀ a : Fin 3,
        (List.replicate (2 * m + 1) (⟨1, by omega⟩ : Fin 3)).foldr diff1D3 (fun u : Fin 3 => (u.val : Int)) a =
        (-3 : Int) ^ m * g1 ⟨(a.val + m) % 3, Nat.mod_lt _ (by omega)⟩ := by
      intro m
      induction m with
      | zero =>
        intro a
        simp only [Nat.mul_zero, Nat.zero_add, List.replicate_succ, List.replicate_zero,
            List.foldr_cons, List.foldr_nil, Int.pow_zero, Int.one_mul, Nat.add_zero]
        have hmod : (⟨a.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = a := by
          apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt
        rw [hmod]; exact hg1_step a
      | succ m ih =>
        intro a
        have hrep : List.replicate (2 * (m + 1) + 1) (⟨1, by omega⟩ : Fin 3) =
            ⟨1, by omega⟩ :: ⟨1, by omega⟩ :: List.replicate (2 * m + 1) ⟨1, by omega⟩ := rfl
        rw [hrep, List.foldr_cons, List.foldr_cons]
        let F := (List.replicate (2 * m + 1) (⟨1, by omega⟩ : Fin 3)).foldr diff1D3 (fun u : Fin 3 => (u.val : Int))
        change (F (addFin3 (addFin3 a ⟨1, by omega⟩) ⟨1, by omega⟩) - F (addFin3 a ⟨1, by omega⟩)) -
               (F (addFin3 a ⟨1, by omega⟩) - F a) = _
        dsimp only [F]
        rw [ih, ih, ih]
        -- Factor out `(-3)^m` and check all 3 residues of `(a + m) % 3`!
        let r := (a.val + m) % 3
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        have h1 : (addFin3 (addFin3 a ⟨1, by omega⟩) ⟨1, by omega⟩).val + m = a.val + m + 2 ∨
                  ((addFin3 (addFin3 a ⟨1, by omega⟩) ⟨1, by omega⟩).val + m) % 3 = (a.val + m + 2) % 3 := by
          right; rcases a with ⟨av, hav⟩; have : av = 0 ∨ av = 1 ∨ av = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp [addFin3] <;> omega
        have hm2 : ((addFin3 (addFin3 a ⟨1, by omega⟩) ⟨1, by omega⟩).val + m) % 3 = (r + 2) % 3 := by
          rcases a with ⟨av, hav⟩; dsimp [r]
          have : av = 0 ∨ av = 1 ∨ av = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp [addFin3] <;> omega
        have hm1 : ((addFin3 a ⟨1, by omega⟩).val + m) % 3 = (r + 1) % 3 := by
          rcases a with ⟨av, hav⟩; dsimp [r]
          have : av = 0 ∨ av = 1 ∨ av = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp [addFin3] <;> omega
        have hm3 : (a.val + (m + 1)) % 3 = (r + 1) % 3 := by dsimp [r]; omega
        have hfin_eq : ∀ u v : Nat, ∀ hu : u < 3, ∀ hv : v < 3, u = v →
            (⟨u, hu⟩ : Fin 3) = ⟨v, hv⟩ := fun _ _ _ _ h => Fin.ext h
        rw [hfin_eq _ _ _ (Nat.mod_lt _ (by omega)) hm2,
            hfin_eq _ _ _ (Nat.mod_lt _ (by omega)) hm1,
            hfin_eq _ _ _ (Nat.mod_lt _ (by omega)) hm3,
            Int.pow_succ, Int.mul_assoc]
        -- Now verify `g1(r+2) - g1(r+1) - (g1(r+1) - g1(r)) = -3 * g1(r+1)` for `r ∈ {0, 1, 2}`!
        have hfac : ∀ u v w : Int, (-3 : Int) ^ m * u - (-3 : Int) ^ m * v - ((-3 : Int) ^ m * v - (-3 : Int) ^ m * w) =
            (-3 : Int) ^ m * (u - 2 * v + w) := fun u v w => by
          rw [← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub]; congr 1; omega
        rw [hfac]
        congr 1
        rcases hr with hr0 | hr1 | hr2
        · simp [r, hr0, g1]
        · simp [r, hr1, g1]
        · simp [r, hr2, g1]
    have hmap_e0 : (List.replicate (2 * k' + 1) e0).foldr (fun h acc => diff1D3 (h i0) acc) (fun u : Fin 3 => (u.val : Int)) =
        (List.replicate (2 * k' + 1) (⟨1, by omega⟩ : Fin 3)).foldr diff1D3 (fun u : Fin 3 => (u.val : Int)) := by
      have he00 : e0 i0 = ⟨1, by omega⟩ := rfl
      have hgen : ∀ l : List (Vec3 n), (∀ h ∈ l, h i0 = ⟨1, by omega⟩) →
          l.foldr (fun h acc => diff1D3 (h i0) acc) (fun u : Fin 3 => (u.val : Int)) =
          (List.replicate l.length (⟨1, by omega⟩ : Fin 3)).foldr diff1D3 (fun u : Fin 3 => (u.val : Int)) := by
        intro l hl; induction l with
        | nil => rfl
        | cons h t ih =>
          simp only [List.foldr_cons, List.length_cons, List.replicate_succ]
          rw [hl h (List.Mem.head _), ih (fun u hu => hl u (List.Mem.tail _ hu))]
      rw [hgen _ (fun h hh => by rw [List.eq_of_mem_replicate hh]; exact he00), List.length_replicate]
    rw [hmap_e0, h1d_pow k' (z0 i0)]
    intro ⟨q, hq⟩
    -- Compare `natAbs` modulo `3^(k'+1)`! Notice `g1(r).natAbs ∈ {1, 2}` is NOT divisible by `3`!
    have hna := congrArg Int.natAbs hq
    have hpow3 : ∀ j : Nat, ((-3 : Int) ^ j).natAbs = 3 ^ j := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hpow3 k', Nat.pow_succ] at hna
    have hpos : 0 < 3 ^ k' := Nat.pow_pos (by omega)
    have hcancel : (g1 ⟨((z0 i0).val + k') % 3, Nat.mod_lt _ (by omega)⟩).natAbs = 3 * q.natAbs := by
      have h1 : 3 ^ k' * (g1 ⟨((z0 i0).val + k') % 3, Nat.mod_lt _ (by omega)⟩).natAbs = 3 ^ k' * (3 * q.natAbs) := by
        rw [← Nat.mul_assoc]; exact hna
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    dsimp only [g1] at hcancel
    split at hcancel <;> omega

/-! ### Part 3: Exact All-`n` Quantum Stabilizer 4th Moment = Gowers `U^3(𝔽_2^n)` Bridge
    (`arXiv:2612.18993` / Gross–Nezami–Walter) + Stabilizer Rigidity + 3-Qubit CCZ Magic Gap (`11/32`) -/

/-- Unnormalized Weyl–Pauli expectation value `W_{a, b}(ψ) = ∑_{x < 2^n} (-1)^{⟨a, x⟩} ψ(x) ψ(x ⊕ b)`. -/
def weylPauli (n : Nat) (ψ : Nat → Int) (a b : Nat) : Int :=
  sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x) * ψ x * ψ (x ^^^ b))

/-- Unnormalized 4th Stabilizer Rényi Moment `∑_{a, b < 2^n} W_{a, b}(ψ)^4`. -/
def stabMoment4 (n : Nat) (ψ : Nat → Int) : Int :=
  sumRangeInt (2 ^ n) (fun a => sumRangeInt (2 ^ n) (fun b => (weylPauli n ψ a b) ^ 4))

/-- Unnormalized Gowers `U^3(𝔽_2^n)` 8th-power norm `∑_{x, h1, h2, h3 < 2^n} ∏_{ε ∈ {0,1}^3} ψ(x ⊕ ε·h)`. -/
def gowersU3Norm8 (n : Nat) (ψ : Nat → Int) : Int :=
  sumRangeInt (2 ^ n) (fun x =>
    sumRangeInt (2 ^ n) (fun h1 =>
      sumRangeInt (2 ^ n) (fun h2 =>
        sumRangeInt (2 ^ n) (fun h3 =>
          ψ x * ψ (x ^^^ h1) * ψ (x ^^^ h2) * ψ (x ^^^ h1 ^^^ h2) *
          ψ (x ^^^ h3) * ψ (x ^^^ h1 ^^^ h3) * ψ (x ^^^ h2 ^^^ h3) * ψ (x ^^^ h1 ^^^ h2 ^^^ h3)))))

/-- Helper: Walsh–Parseval 4th-moment additive-energy identity over `𝔽_2^n`:
    `∑_{a < 2^n} (∑_{x < 2^n} (-1)^{⟨a, x⟩} f(x))^4 = 2^n · ∑_{x, h1, h2 < 2^n} f(x) f(x⊕h1) f(x⊕h2) f(x⊕h1⊕h2)`! -/
theorem walsh_fourth_moment_eq_gowers_u2 (n : Nat) (f : Nat → Int) :
    sumRangeInt (2 ^ n) (fun a => (sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x) * f x)) ^ 4) =
    ((2 ^ n : Nat) : Int) * sumRangeInt (2 ^ n) (fun x =>
      sumRangeInt (2 ^ n) (fun h1 =>
        sumRangeInt (2 ^ n) (fun h2 =>
          f x * f (x ^^^ h1) * f (x ^^^ h2) * f (x ^^^ h1 ^^^ h2)))) := by
  let N := 2 ^ n
  -- Step 1: Expand `(∑_x (-1)^{⟨a,x⟩} f(x))^4` into a 4-fold sum over `(x1, x2, x3, x4)`!
  have hexp : ∀ a ∈ List.range N,
      (sumRangeInt N (fun x => negOnePow (dotF2 n a x) * f x)) ^ 4 =
      sumRangeInt N (fun x1 => sumRangeInt N (fun x2 => sumRangeInt N (fun x3 => sumRangeInt N (fun x4 =>
        (f x1 * f x2 * f x3 * f x4) * negOnePow (dotF2 n a (x1 ^^^ x2 ^^^ x3 ^^^ x4)))))) := by
    intro a _
    have hpow4 : ∀ z : Int, z ^ 4 = z * z * z * z := fun z => by simp [Int.pow_succ]
    rw [hpow4]
    unfold sumRangeInt
    have hmul : ∀ (A B : Nat → Int),
        sumListInt (List.range N) A * sumListInt (List.range N) B =
        sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => A x * B y)) := by
      intro A B
      rw [← sumListInt_mul_right]
      apply sumListInt_congr; intro x _; rw [← sumListInt_mul_left]
    rw [hmul]
    have hmul3 : sumListInt (List.range N) (fun x1 => sumListInt (List.range N) (fun x2 =>
          (negOnePow (dotF2 n a x1) * f x1) * (negOnePow (dotF2 n a x2) * f x2))) *
        sumListInt (List.range N) (fun x3 => negOnePow (dotF2 n a x3) * f x3) =
        sumListInt (List.range N) (fun x1 => sumListInt (List.range N) (fun x2 =>
          sumListInt (List.range N) (fun x3 =>
            ((negOnePow (dotF2 n a x1) * f x1) * (negOnePow (dotF2 n a x2) * f x2)) *
            (negOnePow (dotF2 n a x3) * f x3)))) := by
      rw [← sumListInt_mul_right]
      apply sumListInt_congr; intro x1 _
      rw [← sumListInt_mul_right]
      apply sumListInt_congr; intro x2 _
      rw [← sumListInt_mul_left]
    rw [hmul3]
    rw [← sumListInt_mul_right]
    apply sumListInt_congr; intro x1 _
    rw [← sumListInt_mul_right]
    apply sumListInt_congr; intro x2 _
    rw [← sumListInt_mul_right]
    apply sumListInt_congr; intro x3 _
    rw [← sumListInt_mul_left]
    apply sumListInt_congr; intro x4 _
    rw [dotF2_xor_right n a, dotF2_xor_right n a, dotF2_xor_right n a]
    -- Pure commutative/associative grouping of the 4 `negOnePow` and 4 `f` factors!
    have h4pair : ∀ p1 q1 p2 q2 p3 q3 p4 q4 : Int,
        ((p1 * q1) * (p2 * q2)) * (p3 * q3) * (p4 * q4) =
        (q1 * q2 * q3 * q4) * (p1 * p2 * p3 * p4) := by
      intro p1 q1 p2 q2 p3 q3 p4 q4
      have h2 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
      calc ((p1 * q1) * (p2 * q2)) * (p3 * q3) * (p4 * q4)
          = ((p1 * p2) * (q1 * q2)) * ((p3 * q3) * (p4 * q4)) := by
            rw [h2 p1 q1 p2 q2, Int.mul_assoc]
        _ = ((p1 * p2) * (q1 * q2)) * ((p3 * p4) * (q3 * q4)) := by rw [h2 p3 q3 p4 q4]
        _ = ((p1 * p2) * (p3 * p4)) * ((q1 * q2) * (q3 * q4)) := h2 _ _ _ _
        _ = ((q1 * q2) * (q3 * q4)) * ((p1 * p2) * (p3 * p4)) := Int.mul_comm _ _
        _ = (q1 * q2 * q3 * q4) * (p1 * p2 * p3 * p4) := by
            rw [← Int.mul_assoc (q1 * q2), ← Int.mul_assoc (p1 * p2)]
    exact h4pair _ _ _ _ _ _ _ _
  -- Step 2: Swap `∑_a` all the way inside and collapse `x4 = x1 ⊕ x2 ⊕ x3` via `walsh_orthogonality`!
  change sumListInt (List.range N) (fun a => (sumRangeInt N (fun x => negOnePow (dotF2 n a x) * f x)) ^ 4) =
      (N : Int) * sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun h1 =>
        sumListInt (List.range N) (fun h2 => f x * f (x ^^^ h1) * f (x ^^^ h2) * f (x ^^^ h1 ^^^ h2))))
  rw [sumListInt_congr hexp]
  unfold sumRangeInt
  -- Swap `a` inside `x1, x2, x3, x4`
  rw [sumListInt_swap]
  have hsw1 : ∀ x1 ∈ List.range N,
      sumListInt (List.range N) (fun a => sumListInt (List.range N) (fun x2 =>
        sumListInt (List.range N) (fun x3 => sumListInt (List.range N) (fun x4 =>
          (f x1 * f x2 * f x3 * f x4) * negOnePow (dotF2 n a (x1 ^^^ x2 ^^^ x3 ^^^ x4)))))) =
      sumListInt (List.range N) (fun x2 => sumListInt (List.range N) (fun x3 =>
        ((N : Int) * (f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3))))) := by
    intro x1 hx1
    rw [sumListInt_swap]
    apply sumListInt_congr; intro x2 hx2
    rw [sumListInt_swap]
    apply sumListInt_congr; intro x3 hx3
    rw [sumListInt_swap]
    have hx1lt := List.mem_range.mp hx1
    have hx2lt := List.mem_range.mp hx2
    have hx3lt := List.mem_range.mp hx3
    let target := x1 ^^^ x2 ^^^ x3
    have htar_lt : target < N := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx1lt hx2lt) hx3lt
    have hcol : ∀ x4 ∈ List.range N,
        sumListInt (List.range N) (fun a =>
          (f x1 * f x2 * f x3 * f x4) * negOnePow (dotF2 n a (x1 ^^^ x2 ^^^ x3 ^^^ x4))) =
        if x4 = target then (N : Int) * (f x1 * f x2 * f x3 * f target) else 0 := by
      intro x4 hx4
      have hx4lt := List.mem_range.mp hx4
      rw [sumListInt_mul_left]
      have hcomm : ∀ a ∈ List.range N, negOnePow (dotF2 n a (target ^^^ x4)) =
          negOnePow (dotF2 n (target ^^^ x4) a) := fun a _ => by rw [dotF2_comm]
      change (f x1 * f x2 * f x3 * f x4) * sumListInt (List.range N) (fun a => negOnePow (dotF2 n a (target ^^^ x4))) = _
      rw [sumListInt_congr hcomm]
      have horth := walsh_orthogonality n (target ^^^ x4) (Nat.xor_lt_two_pow htar_lt hx4lt)
      change (f x1 * f x2 * f x3 * f x4) * sumRangeInt (2 ^ n) (fun a => negOnePow (dotF2 n (target ^^^ x4) a)) = _
      rw [horth]
      by_cases heq : x4 = target
      · subst heq
        rw [Nat.xor_self]; simp only [ite_true]; rw [Int.mul_comm]
      · have hne0 : target ^^^ x4 ≠ 0 := by
          intro h0
          have := congrArg (target ^^^ ·) h0
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
          exact heq this
        simp [heq, hne0]
    rw [sumListInt_congr hcol,
        sumListInt_single (List.range N) target _ (List.mem_range.mpr htar_lt) List.nodup_range]
  rw [sumListInt_congr hsw1]
  -- Pull `(N : Int)` outside all three sums and reindex `x2 = x1 ⊕ h1`, `x3 = x1 ⊕ h2`!
  have hpull : sumListInt (List.range N) (fun x1 => sumListInt (List.range N) (fun x2 =>
      sumListInt (List.range N) (fun x3 => (N : Int) * (f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3))))) =
      (N : Int) * sumListInt (List.range N) (fun x1 => sumListInt (List.range N) (fun h1 =>
        sumListInt (List.range N) (fun h2 => f x1 * f (x1 ^^^ h1) * f (x1 ^^^ h2) * f (x1 ^^^ h1 ^^^ h2)))) := by
    have h1 : ∀ x1 ∈ List.range N,
        sumListInt (List.range N) (fun x2 => sumListInt (List.range N) (fun x3 =>
          (N : Int) * (f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) =
        (N : Int) * sumListInt (List.range N) (fun h1 => sumListInt (List.range N) (fun h2 =>
          f x1 * f (x1 ^^^ h1) * f (x1 ^^^ h2) * f (x1 ^^^ h1 ^^^ h2))) := by
      intro x1 hx1
      have hx1lt := List.mem_range.mp hx1
      have hin1 : ∀ x2 ∈ List.range N,
          sumListInt (List.range N) (fun x3 => (N : Int) * (f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3))) =
          (N : Int) * sumListInt (List.range N) (fun x3 => f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)) :=
        fun _ _ => sumListInt_mul_left _ _ _
      rw [sumListInt_congr hin1, sumListInt_mul_left]
      congr 1
      -- Reindex `x2 ↦ h1 = x2 ⊕ x1` and `x3 ↦ h2 = x3 ⊕ x1`!
      have hsh1 := (sumRangeInt_xor_shift n x1 hx1lt (fun x2 =>
        sumRangeInt N (fun x3 => f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))).symm
      change sumRangeInt (2 ^ n) (fun x2 => sumRangeInt N (fun x3 => f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3))) = _
      rw [hsh1]
      unfold sumRangeInt
      apply sumListInt_congr; intro h1 _
      have hsh2 := (sumRangeInt_xor_shift n x1 hx1lt (fun x3 =>
        f x1 * f (h1 ^^^ x1) * f x3 * f (x1 ^^^ (h1 ^^^ x1) ^^^ x3))).symm
      change sumRangeInt (2 ^ n) (fun x3 => f x1 * f (h1 ^^^ x1) * f x3 * f (x1 ^^^ (h1 ^^^ x1) ^^^ x3)) = _
      rw [hsh2]
      unfold sumRangeInt
      apply sumListInt_congr; intro h2 _
      have he1 : h1 ^^^ x1 = x1 ^^^ h1 := Nat.xor_comm h1 x1
      have he2 : h2 ^^^ x1 = x1 ^^^ h2 := Nat.xor_comm h2 x1
      have he3 : x1 ^^^ (h1 ^^^ x1) ^^^ (h2 ^^^ x1) = x1 ^^^ h1 ^^^ h2 := by
        rw [Nat.xor_comm h1 x1, ← Nat.xor_assoc x1 x1 h1, Nat.xor_self, Nat.zero_xor,
            Nat.xor_comm h2 x1, Nat.xor_comm h1 (x1 ^^^ h2),
            Nat.xor_assoc x1 h2 h1, Nat.xor_comm h2 h1, ← Nat.xor_assoc]
      rw [he3, he1, he2]
    rw [sumListInt_congr h1, sumListInt_mul_left]
  exact hpull

/-- **THEOREM (Exact All-`n` Quantum Stabilizer 4th Moment = Gowers `U^3(𝔽_2^n)` Bridge):**
    For EVERY qubit count `n : Nat` and EVERY integer state vector `ψ : Nat → Int`:
    `stabMoment4 n ψ = 2^n · gowersU3Norm8 n ψ`!
    (Direct zero-Mathlib, zero-`Classical.choice` formalization of the Gross–Nezami–Walter /
    `arXiv:2612.18993` exact correspondence between 4th-moment stabilizer fidelity and Gowers `U^3`!) -/
theorem stabilizer_moment_eq_gowers_u3_all_n (n : Nat) (ψ : Nat → Int) :
    stabMoment4 n ψ = ((2 ^ n : Nat) : Int) * gowersU3Norm8 n ψ := by
  unfold stabMoment4 gowersU3Norm8
  -- Swap `a` and `b` so `∑_a W_{a,b}(ψ)^4` is inside `∑_b`!
  unfold sumRangeInt
  rw [sumListInt_swap]
  have hinner : ∀ b ∈ List.range (2 ^ n),
      sumListInt (List.range (2 ^ n)) (fun a => (weylPauli n ψ a b) ^ 4) =
      ((2 ^ n : Nat) : Int) * sumListInt (List.range (2 ^ n)) (fun x =>
        sumListInt (List.range (2 ^ n)) (fun h1 =>
          sumListInt (List.range (2 ^ n)) (fun h2 =>
            ψ x * ψ (x ^^^ h1) * ψ (x ^^^ h2) * ψ (x ^^^ h1 ^^^ h2) *
            ψ (x ^^^ b) * ψ (x ^^^ h1 ^^^ b) * ψ (x ^^^ h2 ^^^ b) * ψ (x ^^^ h1 ^^^ h2 ^^^ b)))) := by
    intro b _
    let fb (x : Nat) : Int := ψ x * ψ (x ^^^ b)
    have hw_eq : ∀ a ∈ List.range (2 ^ n),
        weylPauli n ψ a b = sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x) * fb x) := by
      intro a _; unfold weylPauli sumRangeInt; apply sumListInt_congr; intro x _
      dsimp only [fb]; rw [Int.mul_assoc]
    rw [sumListInt_congr (fun a ha => by rw [hw_eq a ha])]
    have h4 := walsh_fourth_moment_eq_gowers_u2 n fb
    change sumRangeInt (2 ^ n) (fun a => (sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x) * fb x)) ^ 4) = _
    rw [h4]
    congr 1
    unfold sumRangeInt
    apply sumListInt_congr; intro x _
    apply sumListInt_congr; intro h1 _
    apply sumListInt_congr; intro h2 _
    dsimp only [fb]
    -- Regroup `(ψ0 ψ0b) (ψ1 ψ1b) (ψ2 ψ2b) (ψ12 ψ12b) = (ψ0 ψ1 ψ2 ψ12) (ψ0b ψ1b ψ2b ψ12b)`!
    have h8 : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Int,
        (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) =
        a0 * a1 * a2 * a3 * b0 * b1 * b2 * b3 := by
      intro a0 b0 a1 b1 a2 b2 a3 b3
      have h2 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
        rw [Int.mul_assoc, Int.mul_left_comm q r s, ← Int.mul_assoc]
      calc (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3)
          = ((a0 * a1) * (b0 * b1)) * ((a2 * b2) * (a3 * b3)) := by rw [h2 a0 b0 a1 b1, Int.mul_assoc]
        _ = ((a0 * a1) * (b0 * b1)) * ((a2 * a3) * (b2 * b3)) := by rw [h2 a2 b2 a3 b3]
        _ = ((a0 * a1) * (a2 * a3)) * ((b0 * b1) * (b2 * b3)) := h2 _ _ _ _
        _ = a0 * a1 * a2 * a3 * b0 * b1 * b2 * b3 := by
            rw [← Int.mul_assoc (a0 * a1), ← Int.mul_assoc (b0 * b1),
                ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
    exact h8 _ _ _ _ _ _ _ _
  rw [sumListInt_congr hinner, sumListInt_mul_left]
  congr 1
  -- Swap `b` inside `(x, h1, h2)`!
  rw [sumListInt_swap]
  apply sumListInt_congr; intro x _
  rw [sumListInt_swap]
  apply sumListInt_congr; intro h1 _
  rw [sumListInt_swap]

/-- **THEOREM (Quantum Stabilizer `U^3` Rigidity for All `±1` Phase States):**
    For EVERY `n : Nat` and EVERY `±1`-valued phase state `ψ` (`∀ x < 2^n, ψ x * ψ x = 1`):
    1. `stabMoment4 n ψ ≤ (2^n)^5` (upper ceiling attained by stabilizer states), AND
    2. `stabMoment4 n ψ = (2^n)^5` IF AND ONLY IF EVERY 3-cube product equals `+1`
       (i.e. `ψ` is a pure quadratic Boolean phase state)! -/
theorem stabilizer_u3_rigidity_pm1 (n : Nat) (ψ : Nat → Int)
    (hpm : ∀ x < 2 ^ n, ψ x * ψ x = 1) :
    let N : Nat := 2 ^ n
    let cube (x h1 h2 h3 : Nat) : Int :=
      ψ x * ψ (x ^^^ h1) * ψ (x ^^^ h2) * ψ (x ^^^ h1 ^^^ h2) *
      ψ (x ^^^ h3) * ψ (x ^^^ h1 ^^^ h3) * ψ (x ^^^ h2 ^^^ h3) * ψ (x ^^^ h1 ^^^ h2 ^^^ h3)
    stabMoment4 n ψ ≤ (N : Int) ^ 5 ∧
    (stabMoment4 n ψ = (N : Int) ^ 5 ↔ ∀ x < N, ∀ h1 < N, ∀ h2 < N, ∀ h3 < N, cube x h1 h2 h3 = 1) := by
  intro N cube
  have hcube_le : ∀ x < N, ∀ h1 < N, ∀ h2 < N, ∀ h3 < N, cube x h1 h2 h3 ≤ 1 := by
    intro x hx h1 hh1 h2 hh2 h3 hh3
    have hsq : cube x h1 h2 h3 * cube x h1 h2 h3 = 1 := by
      have hmul_sq : ∀ a b : Int, a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := fun a b ha hb => by
        rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc, ha, hb, Int.one_mul]
      have hlt : ∀ u v, u < N → v < N → u ^^^ v < N := fun _ _ hu hv => Nat.xor_lt_two_pow hu hv
      dsimp only [cube]
      apply hmul_sq
      · apply hmul_sq
        · apply hmul_sq
          · apply hmul_sq
            · apply hmul_sq
              · apply hmul_sq
                · apply hmul_sq
                  · exact hpm x hx
                  · exact hpm _ (hlt _ _ hx hh1)
                · exact hpm _ (hlt _ _ hx hh2)
              · exact hpm _ (hlt _ _ (hlt _ _ hx hh1) hh2)
            · exact hpm _ (hlt _ _ hx hh3)
          · exact hpm _ (hlt _ _ (hlt _ _ hx hh1) hh3)
        · exact hpm _ (hlt _ _ (hlt _ _ hx hh2) hh3)
      · exact hpm _ (hlt _ _ (hlt _ _ (hlt _ _ hx hh1) hh2) hh3)
    by_cases hgt : 1 < cube x h1 h2 h3
    · have : 2 ≤ cube x h1 h2 h3 := by omega
      have h4 : 4 ≤ cube x h1 h2 h3 * cube x h1 h2 h3 :=
        Int.le_trans (by omega : (4 : Int) ≤ 2 * 2)
          (Int.le_trans (Int.mul_le_mul_of_nonneg_left this (by omega))
                        (Int.mul_le_mul_of_nonneg_right this (by omega)))
      omega
    · omega
  have hU3_le : gowersU3Norm8 n ψ ≤ (N : Int) ^ 4 := by
    unfold gowersU3Norm8 sumRangeInt
    have hle : sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun h1 =>
        sumListInt (List.range N) (fun h2 => sumListInt (List.range N) (fun h3 => cube x h1 h2 h3)))) ≤
        sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ =>
          sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ => (1 : Int))))) :=
      sumListInt_le (fun x hx => sumListInt_le (fun h1 hh1 => sumListInt_le (fun h2 hh2 =>
        sumListInt_le (fun h3 hh3 => hcube_le x (List.mem_range.mp hx) h1 (List.mem_range.mp hh1)
          h2 (List.mem_range.mp hh2) h3 (List.mem_range.mp hh3)))))
    rw [sumListInt_const, sumListInt_const, sumListInt_const, sumListInt_const,
        List.length_range, Int.mul_one] at hle
    have h4 : (N : Int) * ((N : Int) * ((N : Int) * (N : Int))) = (N : Int) ^ 4 := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [h4] at hle
    exact hle
  have hN_pos : (0 : Int) < (N : Int) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega); omega
  have hpow5 : (N : Int) ^ 5 = (N : Int) * (N : Int) ^ 4 := by
    rw [Int.pow_succ, Int.mul_comm]
  rw [stabilizer_moment_eq_gowers_u3_all_n, hpow5]
  refine ⟨Int.mul_le_mul_of_nonneg_left hU3_le (by omega), ?_⟩
  constructor
  · intro heq x hx h1 hh1 h2 hh2 h3 hh3
    have hU3_eq : gowersU3Norm8 n ψ = (N : Int) ^ 4 := by
      by_cases hlt : gowersU3Norm8 n ψ < (N : Int) ^ 4
      · have hneg : gowersU3Norm8 n ψ - (N : Int) ^ 4 < 0 := by omega
        have hp := Int.mul_neg_of_pos_of_neg hN_pos hneg
        rw [Int.mul_sub] at hp
        dsimp only [N] at hp heq; omega
      · omega
    -- If `cube x h1 h2 h3 < 1`, then `gowersU3Norm8 n ψ ≤ N^4 - 1`, contradicting `hU3_eq`!
    by_cases h1eq : cube x h1 h2 h3 = 1
    · exact h1eq
    · exfalso
      have hstrict : cube x h1 h2 h3 ≤ 0 := by
        have := hcube_le x hx h1 hh1 h2 hh2 h3 hh3; omega
      -- Sum `1 - cube ≥ 1` at `(x, h1, h2, h3)`!
      have hgap : ∀ {α : Type} [DecidableEq α] (xs : List α) (f : α → Int) (a0 : α),
          a0 ∈ xs → xs.Nodup → (∀ a ∈ xs, f a ≤ 1) → f a0 ≤ 0 →
          sumListInt xs f + 1 ≤ (xs.length : Int) := by
        intro α _ xs f a0 ha0 hnd hle0 hfa0
        have h1 : (xs.length : Int) - sumListInt xs f = sumListInt xs (fun a => 1 - f a) := by
          rw [sumListInt_sub, sumListInt_const, Int.mul_one]
        have hge : 1 ≤ sumListInt xs (fun a => 1 - f a) := by
          have hpt : ∀ a ∈ xs, (if a = a0 then (1 : Int) else 0) ≤ 1 - f a := by
            intro a ha
            by_cases h : a = a0
            · subst h; simp only [ite_true]; omega
            · simp only [h, ite_false]; have := hle0 a ha; omega
          have hle1 := sumListInt_le hpt
          rw [sumListInt_single xs a0 1 ha0 hnd] at hle1; exact hle1
        omega
      -- Apply sequentially from `h3` out to `x`!
      have h3_lt : sumListInt (List.range N) (fun h3' => cube x h1 h2 h3') + 1 ≤ (N : Int) := by
        have h := hgap (List.range N) (fun h3' => cube x h1 h2 h3') h3 (List.mem_range.mpr hh3)
          List.nodup_range (fun h3' hh3' => hcube_le x hx h1 hh1 h2 hh2 h3' (List.mem_range.mp hh3')) hstrict
        rw [List.length_range] at h; exact h
      have h2_bd : ∀ h2' ∈ List.range N, sumListInt (List.range N) (fun h3' => cube x h1 h2' h3') ≤ (N : Int) := by
        intro h2' hh2'
        have := sumListInt_le (xs := List.range N) (g := fun _ => (1 : Int))
          (fun h3' hh3' => hcube_le x hx h1 hh1 h2' (List.mem_range.mp hh2') h3' (List.mem_range.mp hh3'))
        rw [sumListInt_const, List.length_range, Int.mul_one] at this; exact this
      have h2_lt : sumListInt (List.range N) (fun h2' => sumListInt (List.range N) (fun h3' => cube x h1 h2' h3')) + 1 ≤
          (N : Int) * (N : Int) := by
        have hpt : ∀ h2' ∈ List.range N,
            sumListInt (List.range N) (fun h3' => cube x h1 h2' h3') ≤
            (N : Int) - (if h2' = h2 then 1 else 0) := by
          intro h2' hh2'
          by_cases h : h2' = h2
          · subst h; simp only [ite_true]; omega
          · simp only [h, ite_false, Int.sub_zero]; exact h2_bd h2' hh2'
        have hle := sumListInt_le hpt
        rw [sumListInt_sub, sumListInt_const, List.length_range,
            sumListInt_single (List.range N) h2 1 (List.mem_range.mpr hh2) List.nodup_range] at hle
        omega
      have h1_bd : ∀ h1' ∈ List.range N,
          sumListInt (List.range N) (fun h2' => sumListInt (List.range N) (fun h3' => cube x h1' h2' h3')) ≤
          (N : Int) * (N : Int) := by
        intro h1' hh1'
        have hle := sumListInt_le (xs := List.range N) (g := fun _ => sumListInt (List.range N) (fun _ => (1 : Int)))
          (fun h2' hh2' => sumListInt_le (fun h3' hh3' =>
            hcube_le x hx h1' (List.mem_range.mp hh1') h2' (List.mem_range.mp hh2') h3' (List.mem_range.mp hh3')))
        rw [sumListInt_const, sumListInt_const, List.length_range, Int.mul_one] at hle; exact hle
      have h1_lt : sumListInt (List.range N) (fun h1' => sumListInt (List.range N) (fun h2' =>
          sumListInt (List.range N) (fun h3' => cube x h1' h2' h3'))) + 1 ≤ (N : Int) * ((N : Int) * (N : Int)) := by
        have hpt : ∀ h1' ∈ List.range N,
            sumListInt (List.range N) (fun h2' => sumListInt (List.range N) (fun h3' => cube x h1' h2' h3')) ≤
            (N : Int) * (N : Int) - (if h1' = h1 then 1 else 0) := by
          intro h1' hh1'
          by_cases h : h1' = h1
          · subst h; simp only [ite_true]; omega
          · simp only [h, ite_false, Int.sub_zero]; exact h1_bd h1' hh1'
        have hle := sumListInt_le hpt
        rw [sumListInt_sub, sumListInt_const, List.length_range,
            sumListInt_single (List.range N) h1 1 (List.mem_range.mpr hh1) List.nodup_range] at hle
        omega
      have hx_bd : ∀ x' ∈ List.range N,
          sumListInt (List.range N) (fun h1' => sumListInt (List.range N) (fun h2' =>
            sumListInt (List.range N) (fun h3' => cube x' h1' h2' h3'))) ≤ (N : Int) * ((N : Int) * (N : Int)) := by
        intro x' hx'
        have hle := sumListInt_le (xs := List.range N) (g := fun _ => sumListInt (List.range N) (fun _ =>
            sumListInt (List.range N) (fun _ => (1 : Int))))
          (fun h1' hh1' => sumListInt_le (fun h2' hh2' => sumListInt_le (fun h3' hh3' =>
            hcube_le x' (List.mem_range.mp hx') h1' (List.mem_range.mp hh1') h2' (List.mem_range.mp hh2') h3' (List.mem_range.mp hh3'))))
        rw [sumListInt_const, sumListInt_const, sumListInt_const, List.length_range, Int.mul_one] at hle; exact hle
      have hx_lt : gowersU3Norm8 n ψ + 1 ≤ (N : Int) ^ 4 := by
        unfold gowersU3Norm8 sumRangeInt
        have hpt : ∀ x' ∈ List.range N,
            sumListInt (List.range N) (fun h1' => sumListInt (List.range N) (fun h2' =>
              sumListInt (List.range N) (fun h3' => cube x' h1' h2' h3'))) ≤
            (N : Int) * ((N : Int) * (N : Int)) - (if x' = x then 1 else 0) := by
          intro x' hx'
          by_cases h : x' = x
          · subst h; simp only [ite_true]; omega
          · simp only [h, ite_false, Int.sub_zero]; exact hx_bd x' hx'
        have hle := sumListInt_le hpt
        rw [sumListInt_sub, sumListInt_const, List.length_range,
            sumListInt_single (List.range N) x 1 (List.mem_range.mpr hx) List.nodup_range] at hle
        have h4 : (N : Int) * ((N : Int) * ((N : Int) * (N : Int))) = (N : Int) ^ 4 := by
          simp [Int.pow_succ, Int.mul_assoc]
        rw [h4] at hle
        dsimp only [N, cube] at hle ⊢; omega
      omega
  · intro hall
    congr 1
    unfold gowersU3Norm8 sumRangeInt
    rw [sumListInt_congr (fun x hx => sumListInt_congr (fun h1 hh1 => sumListInt_congr (fun h2 hh2 =>
        sumListInt_congr (fun h3 hh3 => hall x (List.mem_range.mp hx) h1 (List.mem_range.mp hh1)
          h2 (List.mem_range.mp hh2) h3 (List.mem_range.mp hh3)))))]
    rw [sumListInt_const, sumListInt_const, sumListInt_const, sumListInt_const,
        List.length_range, Int.mul_one]
    simp [Int.pow_succ, Int.mul_assoc]

/-- 3-qubit CCZ hypergraph magic state `|CCZ⟩`: `ψ(x) = (-1)^{x_0 x_1 x_2}` on `𝔽_2^3`. -/
def cczMagicState (x : Nat) : Int :=
  if x % 8 == 7 then -1 else 1

/-- **THEOREM (Exact 3-Qubit CCZ Magic Gap = `11/32`):**
    The 3-qubit CCZ magic state has exact `gowersU3Norm8 3 cczMagicState = 1408` and exact
    `stabMoment4 3 cczMagicState = 11264`, yielding exact stabilizer fidelity ratio `11 / 32 < 1`
    (`32 * stabMoment4 3 cczMagicState = 11 * 2^15`, pure-kernel `by decide`, ZERO `native_decide`)! -/
theorem ccz_magic_state_exact_gap_11_32 :
    gowersU3Norm8 3 cczMagicState = 1408 ∧
    stabMoment4 3 cczMagicState = 11264 ∧
    32 * stabMoment4 3 cczMagicState = 11 * ((2 ^ 3 : Nat) : Int) ^ 5 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### Part 4: Unbounded 4D Partition Rank vs. Slice Rank Separation (`hexagon:2611.01470v1`)
    Pure-Integer Zero-Mathlib Kernel Existence (`0 Classical.choice`) → `PR_4(I_N ⊗ I_N) = 1` vs `SR_4(I_N ⊗ I_N) = N`! -/

/-- Pure-integer inner product on `[0, N)`. -/
def dotInt (N : Nat) (u v : Nat → Int) : Int :=
  sumRangeInt N (fun x => u x * v x)

/-- **Pure-Integer Zero-Mathlib Linear Kernel Theorem (Pivot-Preserving Cross-Multiplication):**
    For EVERY `N : Nat` and EVERY `m < N` integer row vectors `rows : Nat → Nat → Int`, there exists
    a NONZERO integer vector `u : Nat → Int` (`∃ x < N, u x ≠ 0`, hence `dotInt N u u > 0`) that is
    orthogonal to ALL `m` rows (`∀ i < m, dotInt N (rows i) u = 0`)!
    (ZERO division, ZERO rationals, ZERO Mathlib, ZERO `Classical.choice`!) -/
theorem exists_nonzero_int_ortho (N m : Nat) (hm : m < N) (rows : Nat → Nat → Int) :
    ∃ u : Nat → Int, (∃ x < N, u x ≠ 0) ∧ (∀ i < m, dotInt N (rows i) u = 0) := by
  -- Stronger invariant by induction on `m`: maintain `s := N - m` basis vectors with distinct pivots!
  have hstrong : ∀ k ≤ N,
      ∃ (piv : Nat → Nat) (B : Nat → Nat → Int),
        (∀ j < N - k, piv j < N) ∧
        (∀ j < N - k, B j (piv j) ≠ 0) ∧
        (∀ j < N - k, ∀ l < N - k, j ≠ l → B j (piv l) = 0) ∧
        (∀ j < N - k, ∀ i < k, dotInt N (rows i) (B j) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j => j, fun j x => if x = j then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro j hj; omega
      · intro j _; simp
      · intro j _ l _ hne; simp [hne.symm]
      · intro _ _ i hi; omega
    | succ k ih =>
      intro hkN
      rcases ih (by omega) with ⟨piv, B, hpiv_lt, hdiag, hoff, hortho⟩
      let s := N - k
      have hs_pos : 1 ≤ s := by dsimp [s]; omega
      have hs_sub : N - (k + 1) = s - 1 := by dsimp [s]; omega
      -- Compute inner products `c j := dotInt N (rows k) (B j)` for `j < s`
      let c (j : Nat) : Int := dotInt N (rows k) (B j)
      -- Constructively scan `List.range s` for any `j0` with `c j0 ≠ 0`!
      match hfind : (List.range s).find? (fun j => decide (c j ≠ 0)) with
      | none =>
        -- All `c j = 0` for `j < s`: simply drop the last basis vector (`s - 1`)!
        refine ⟨piv, B, ?_, ?_, ?_, ?_⟩
        · intro j hj; exact hpiv_lt j (by omega)
        · intro j hj; exact hdiag j (by omega)
        · intro j hj l hl hne; exact hoff j (by omega) l (by omega) hne
        · intro j hj i hi
          by_cases hik : i < k
          · exact hortho j (by omega) i hik
          · have hi_eq : i = k := by omega
            subst hi_eq
            have hnf := List.find?_eq_none.mp hfind j (List.mem_range.mpr (by omega))
            have hdec : decide (c j ≠ 0) = false := by cases h : decide (c j ≠ 0) <;> simp_all
            by_cases hc0 : c j = 0
            · exact hc0
            · exfalso; simp [hc0] at hdec
      | some j0 =>
        have hj0_mem : j0 ∈ List.range s := List.mem_of_find?_eq_some hfind
        have hj0_lt : j0 < s := List.mem_range.mp hj0_mem
        have hj0_nz : c j0 ≠ 0 := of_decide_eq_true (List.find?_some (p := fun j => decide (c j ≠ 0)) hfind)
        -- Map `j < s - 1` into `List.range s \ {j0}` via `idx j := if j < j0 then j else j + 1`!
        let idx (j : Nat) : Nat := if j < j0 then j else j + 1
        have hidx_lt : ∀ j < N - (k + 1), idx j < s := by
          intro j hj; dsimp [idx]; split <;> omega
        have hidx_ne : ∀ j < N - (k + 1), idx j ≠ j0 := by
          intro j hj; dsimp [idx]; split <;> omega
        have hidx_inj : ∀ j l, j ≠ l → idx j ≠ idx l := by
          intro j l hne; dsimp [idx]; split <;> split <;> omega
        let piv' (j : Nat) : Nat := piv (idx j)
        let B' (j x : Nat) : Int := c j0 * B (idx j) x - c (idx j) * B j0 x
        refine ⟨piv', B', ?_, ?_, ?_, ?_⟩
        · intro j hj; exact hpiv_lt (idx j) (hidx_lt j hj)
        · intro j hj
          dsimp only [piv', B']
          have hz : B j0 (piv (idx j)) = 0 := hoff j0 hj0_lt (idx j) (hidx_lt j hj) (hidx_ne j hj).symm
          rw [hz, Int.mul_zero, Int.sub_zero]
          have hnz := hdiag (idx j) (hidx_lt j hj)
          intro hprod
          rcases Int.mul_eq_zero.mp hprod with h1 | h2
          · exact hj0_nz h1
          · exact hnz h2
        · intro j hj l hl hne
          dsimp only [piv', B']
          have hz1 : B (idx j) (piv (idx l)) = 0 :=
            hoff (idx j) (hidx_lt j hj) (idx l) (hidx_lt l hl) (hidx_inj j l hne)
          have hz2 : B j0 (piv (idx l)) = 0 :=
            hoff j0 hj0_lt (idx l) (hidx_lt l hl) (hidx_ne l hl).symm
          rw [hz1, hz2]; simp
        · intro j hj i hi
          have hlin : dotInt N (rows i) (B' j) =
              c j0 * dotInt N (rows i) (B (idx j)) - c (idx j) * dotInt N (rows i) (B j0) := by
            unfold dotInt sumRangeInt
            have hpt : ∀ x ∈ List.range N,
                rows i x * B' j x = c j0 * (rows i x * B (idx j) x) - c (idx j) * (rows i x * B j0 x) := by
              intro x _; dsimp only [B']
              rw [Int.mul_sub, Int.mul_left_comm (rows i x) (c j0), Int.mul_left_comm (rows i x) (c (idx j))]
            rw [sumListInt_congr hpt, sumListInt_sub, sumListInt_mul_left, sumListInt_mul_left]
          rw [hlin]
          by_cases hik : i < k
          · rw [hortho (idx j) (hidx_lt j hj) i hik, hortho j0 hj0_lt i hik]; simp
          · have hi_eq : i = k := by omega
            subst hi_eq
            change c j0 * c (idx j) - c (idx j) * c j0 = 0
            rw [Int.mul_comm (c j0) (c (idx j))]; omega
  rcases hstrong m (by omega) with ⟨piv, B, hpiv_lt, hdiag, _, hortho⟩
  exact ⟨B 0, ⟨piv 0, hpiv_lt 0 (by omega), hdiag 0 (by omega)⟩, hortho 0 (by omega)⟩

/-- A 4-tensor `T : Nat → Nat → Nat → Nat → Int` on `[0, N)^4` has *4D partition rank `≤ r`* if it
    is a sum of `r` terms, each splitting into two complementary variable subsets (`(1,3)` OR `(2,2)`).
    In particular, a pure `(2,2)` product `A(x, y) · B(z, w)` has 4D partition rank `≤ 1`! -/
def HasPartitionRank4Le1 (N : Nat) (T : Nat → Nat → Nat → Nat → Int) : Prop :=
  ∃ (A B : Nat → Nat → Int), ∀ x < N, ∀ y < N, ∀ z < N, ∀ w < N, T x y z w = A x y * B z w

/-- A 4-tensor `T` on `[0, N)^4` has *4D slice rank `≤ r`* if there exist `r1 + r2 + r3 + r4 ≤ r`
    mode-1/2/3/4 slices summing to `T` on `[0, N)^4`. -/
def HasSliceRank4Le (N r : Nat) (T : Nat → Nat → Nat → Nat → Int) : Prop :=
  ∃ (r1 r2 r3 r4 : Nat)
    (a : Nat → Nat → Int) (A : Nat → Nat → Nat → Nat → Int)
    (b : Nat → Nat → Int) (B : Nat → Nat → Nat → Nat → Int)
    (c : Nat → Nat → Int) (C : Nat → Nat → Nat → Nat → Int)
    (d : Nat → Nat → Int) (D : Nat → Nat → Nat → Nat → Int),
    r1 + r2 + r3 + r4 ≤ r ∧
    ∀ x < N, ∀ y < N, ∀ z < N, ∀ w < N,
      T x y z w =
        sumRangeInt r1 (fun i => a i x * A i y z w) +
        sumRangeInt r2 (fun i => b i y * B i x z w) +
        sumRangeInt r3 (fun i => c i z * C i x y w) +
        sumRangeInt r4 (fun i => d i w * D i x y z)

/-- The 4D diagonal product tensor `I_N ⊗ I_N`: `T(x, y, z, w) = δ_{x, y} · δ_{z, w}`. -/
def diagProdTensor4 (x y z w : Nat) : Int :=
  (if x = y then 1 else 0) * (if z = w then 1 else 0)

/-- **THEOREM (Exact Unbounded 4D Partition Rank = `1` vs. Slice Rank = `N` Separation):**
    For EVERY `N ≥ 1`, the 4D diagonal product tensor `I_N ⊗ I_N` on `[0, N)^4` satisfies:
    1. **4D Partition Rank `= 1`:** `HasPartitionRank4Le1 N diagProdTensor4`.
    2. **4D Slice Rank `≤ N`:** `HasSliceRank4Le N N diagProdTensor4`.
    3. **4D Slice Rank `≥ N`:** `∀ r < N, ¬ HasSliceRank4Le N r diagProdTensor4`!
    (Proved 100% in pure integer arithmetic via `exists_nonzero_int_ortho` — ZERO Mathlib, ZERO `Classical.choice`!) -/
theorem partition_rank_4d_vs_slice_rank_exact_N (N : Nat) (_hN : 1 ≤ N) :
    HasPartitionRank4Le1 N diagProdTensor4 ∧
    HasSliceRank4Le N N diagProdTensor4 ∧
    (∀ r < N, ¬ HasSliceRank4Le N r diagProdTensor4) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Partition rank 1: `(x, y)` vs `(z, w)` split!
    exact ⟨fun x y => if x = y then 1 else 0, fun z w => if z = w then 1 else 0,
           fun _ _ _ _ _ _ _ _ => rfl⟩
  · -- (2) Slice rank `≤ N`: expand along mode 1 as `∑_{i < N} δ_{x,i} · (δ_{y,i} δ_{z,w})`!
    refine ⟨N, 0, 0, 0,
      fun i x => if x = i then 1 else 0,
      fun i y z w => (if i = y then 1 else 0) * (if z = w then 1 else 0),
      fun _ _ => 0, fun _ _ _ _ => 0,
      fun _ _ => 0, fun _ _ _ _ => 0,
      fun _ _ => 0, fun _ _ _ _ => 0,
      by omega, ?_⟩
    intro x hx y _ z _ w _
    unfold diagProdTensor4 sumRangeInt
    simp only [List.range_zero, sumListInt, Int.add_zero]
    have hpt : ∀ i ∈ List.range N,
        (if x = i then (1 : Int) else 0) * ((if i = y then 1 else 0) * (if z = w then 1 else 0)) =
        if i = x then (if x = y then (1 : Int) else 0) * (if z = w then 1 else 0) else 0 := by
      intro i _
      by_cases hix : i = x
      · subst hix; simp
      · have hxi : x ≠ i := fun h => hix h.symm
        simp [hix, hxi]
    rw [sumListInt_congr hpt,
        sumListInt_single (List.range N) x _ (List.mem_range.mpr hx) List.nodup_range]
  · -- (3) Slice rank `≥ N`: contract against `u ⊗ u ⊗ v ⊗ v` with `u ⊥ {a, b}` and `v ⊥ {c, d}`!
    intro r hr hSR
    rcases hSR with ⟨r1, r2, r3, r4, a, A, b, B, c, C, d, D, hsum, hdecomp⟩
    -- Build `u ≠ 0` orthogonal to all `r1 + r2 < N` vectors `{a_0..a_{r1-1}, b_0..b_{r2-1}}`!
    let rowsAB (i : Nat) : Nat → Int := if i < r1 then a i else b (i - r1)
    rcases exists_nonzero_int_ortho N (r1 + r2) (by omega) rowsAB with ⟨u, ⟨xu, hxu_lt, hxu_nz⟩, hu_ortho⟩
    -- Build `v ≠ 0` orthogonal to all `r3 + r4 < N` vectors `{c_0..c_{r3-1}, d_0..d_{r4-1}}`!
    let rowsCD (i : Nat) : Nat → Int := if i < r3 then c i else d (i - r3)
    rcases exists_nonzero_int_ortho N (r3 + r4) (by omega) rowsCD with ⟨v, ⟨zv, hzv_lt, hzv_nz⟩, hv_ortho⟩
    -- 4-fold contraction `∑_{x,y,z,w < N} u(x) u(y) v(z) v(w) T(x,y,z,w)` equals:
    -- (LHS) `(dotInt N u u) * (dotInt N v v) > 0`, AND
    -- (RHS) `0` (every single slice annihilated by `u` or `v`)!
    have hpos_dot : ∀ (w : Nat → Int) (x0 : Nat), x0 < N → w x0 ≠ 0 → 0 < dotInt N w w := by
      intro w x0 hx0 hnz
      unfold dotInt sumRangeInt
      have hsq_pos : 1 ≤ w x0 * w x0 := by
        by_cases hp : 0 < w x0
        · exact Int.le_trans (by omega : (1 : Int) ≤ 1 * 1)
            (Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ w x0) (by omega))
                          (Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ w x0) (by omega)))
        · have hn : 1 ≤ -w x0 := by omega
          have heq : (-w x0) * (-w x0) = w x0 * w x0 := Int.neg_mul_neg _ _
          rw [← heq]
          exact Int.le_trans (by omega : (1 : Int) ≤ 1 * 1)
            (Int.le_trans (Int.mul_le_mul_of_nonneg_left hn (by omega))
                          (Int.mul_le_mul_of_nonneg_right hn (by omega)))
      have hpt : ∀ x ∈ List.range N, (if x = x0 then (1 : Int) else 0) ≤ w x * w x := by
        intro x _
        by_cases h : x = x0
        · subst h; simp only [ite_true]; exact hsq_pos
        · simp only [h, ite_false]; exact int_mul_self_nonneg _
      have hle := sumListInt_le hpt
      rw [sumListInt_single (List.range N) x0 1 (List.mem_range.mpr hx0) List.nodup_range] at hle
      omega
    have hLHS_eq : sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => sumRangeInt N (fun w =>
        u x * u y * v z * v w * diagProdTensor4 x y z w)))) = dotInt N u u * dotInt N v v := by
      unfold diagProdTensor4 dotInt sumRangeInt
      have hw_col : ∀ x ∈ List.range N, ∀ y ∈ List.range N, ∀ z ∈ List.range N,
          sumListInt (List.range N) (fun w =>
            u x * u y * v z * v w * ((if x = y then 1 else 0) * (if z = w then 1 else 0))) =
          if x = y then (u x * u x) * (v z * v z) else 0 := by
        intro x _ y _ z hz
        have hpt : ∀ w ∈ List.range N,
            u x * u y * v z * v w * ((if x = y then 1 else 0) * (if z = w then 1 else 0)) =
            if w = z then (if x = y then (u x * u x) * (v z * v z) else 0) else 0 := by
          intro w _
          by_cases hwz : w = z
          · subst hwz
            by_cases hxy : x = y
            · subst hxy; simp [Int.mul_assoc]
            · simp [hxy]
          · have hzw : z ≠ w := fun h => hwz h.symm
            simp [hwz, hzw]
        rw [sumListInt_congr hpt, sumListInt_single (List.range N) z _ hz List.nodup_range]
      rw [sumListInt_congr (fun x hx => sumListInt_congr (fun y hy => sumListInt_congr (fun z hz => hw_col x hx y hy z hz)))]
      have hy_col : ∀ x ∈ List.range N,
          sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            if x = y then (u x * u x) * (v z * v z) else 0)) =
          (u x * u x) * sumListInt (List.range N) (fun z => v z * v z) := by
        intro x hx
        have hpt : ∀ y ∈ List.range N,
            sumListInt (List.range N) (fun z => if x = y then (u x * u x) * (v z * v z) else 0) =
            if y = x then (u x * u x) * sumListInt (List.range N) (fun z => v z * v z) else 0 := by
          intro y _
          by_cases hyx : y = x
          · subst hyx; simp only [ite_true]; rw [sumListInt_mul_left]
          · have hxy : x ≠ y := fun h => hyx h.symm
            simp only [hyx, hxy, ite_false]; exact sumListInt_eq_zero_of_all_zero (fun _ _ => rfl)
        rw [sumListInt_congr hpt, sumListInt_single (List.range N) x _ hx List.nodup_range]
      rw [sumListInt_congr hy_col, sumListInt_mul_right]
    have hRHS_zero : sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => sumRangeInt N (fun w =>
        u x * u y * v z * v w * diagProdTensor4 x y z w)))) = 0 := by
      unfold sumRangeInt
      -- Substitute `hdecomp` and split into the 4 slice sums, each of which vanishes!
      have hsub : ∀ x ∈ List.range N, ∀ y ∈ List.range N, ∀ z ∈ List.range N, ∀ w ∈ List.range N,
          u x * u y * v z * v w * diagProdTensor4 x y z w =
          u x * u y * v z * v w * sumRangeInt r1 (fun i => a i x * A i y z w) +
          u x * u y * v z * v w * sumRangeInt r2 (fun i => b i y * B i x z w) +
          u x * u y * v z * v w * sumRangeInt r3 (fun i => c i z * C i x y w) +
          u x * u y * v z * v w * sumRangeInt r4 (fun i => d i w * D i x y z) := by
        intro x hx y hy z hz w hw
        rw [hdecomp x (List.mem_range.mp hx) y (List.mem_range.mp hy) z (List.mem_range.mp hz) w (List.mem_range.mp hw),
            Int.mul_add, Int.mul_add, Int.mul_add]
      rw [sumListInt_congr (fun x hx => sumListInt_congr (fun y hy => sumListInt_congr (fun z hz =>
          sumListInt_congr (fun w hw => hsub x hx y hy z hz w hw))))]
      have hsplit4 : ∀ (F1 F2 F3 F4 : Nat → Nat → Nat → Nat → Int),
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            sumListInt (List.range N) (fun w => F1 x y z w + F2 x y z w + F3 x y z w + F4 x y z w)))) =
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            sumListInt (List.range N) (fun w => F1 x y z w)))) +
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            sumListInt (List.range N) (fun w => F2 x y z w)))) +
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            sumListInt (List.range N) (fun w => F3 x y z w)))) +
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
            sumListInt (List.range N) (fun w => F4 x y z w)))) := by
        intro F1 F2 F3 F4
        simp only [sumListInt_add]
      rw [hsplit4]
      -- Mode 1 sum = 0 (summing over `x` gives `dotInt N (a i) u = 0`)
      have hM1 : sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
          sumListInt (List.range N) (fun w => u x * u y * v z * v w * sumRangeInt r1 (fun i => a i x * A i y z w))))) = 0 := by
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro y _
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro z _
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro w _
        have hpull : ∀ x ∈ List.range N,
            u x * u y * v z * v w * sumRangeInt r1 (fun i => a i x * A i y z w) =
            sumListInt (List.range r1) (fun i => (a i x * u x) * (u y * v z * v w * A i y z w)) := by
          intro x _; unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro i _
          calc u x * u y * v z * v w * (a i x * A i y z w)
              = (u x * (u y * v z * v w)) * (a i x * A i y z w) := by rw [Int.mul_assoc (u x), Int.mul_assoc (u x)]
            _ = (u x * a i x) * (u y * v z * v w * A i y z w) := by
                rw [Int.mul_assoc, Int.mul_left_comm (u y * v z * v w) (a i x), ← Int.mul_assoc]
            _ = (a i x * u x) * (u y * v z * v w * A i y z w) := by rw [Int.mul_comm (u x) (a i x)]
        rw [sumListInt_congr hpull, sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro i hi
        rw [sumListInt_mul_right]
        have hi_lt : i < r1 := List.mem_range.mp hi
        have ho := hu_ortho i (by omega)
        dsimp only [rowsAB, dotInt, sumRangeInt] at ho
        simp only [hi_lt, ite_true] at ho
        rw [ho, Int.zero_mul]
      -- Mode 2 sum = 0 (summing over `y` gives `dotInt N (b i) u = 0`)
      have hM2 : sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
          sumListInt (List.range N) (fun w => u x * u y * v z * v w * sumRangeInt r2 (fun i => b i y * B i x z w))))) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro x _
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro z _
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro w _
        have hpull : ∀ y ∈ List.range N,
            u x * u y * v z * v w * sumRangeInt r2 (fun i => b i y * B i x z w) =
            sumListInt (List.range r2) (fun i => (b i y * u y) * (u x * v z * v w * B i x z w)) := by
          intro y _; unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro i _
          calc u x * u y * v z * v w * (b i y * B i x z w)
              = (u y * (u x * v z * v w)) * (b i y * B i x z w) := by
                rw [Int.mul_comm (u x) (u y), Int.mul_assoc (u y), Int.mul_assoc (u y)]
            _ = (u y * b i y) * (u x * v z * v w * B i x z w) := by
                rw [Int.mul_assoc, Int.mul_left_comm (u x * v z * v w) (b i y), ← Int.mul_assoc]
            _ = (b i y * u y) * (u x * v z * v w * B i x z w) := by rw [Int.mul_comm (u y) (b i y)]
        rw [sumListInt_congr hpull, sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro i hi
        rw [sumListInt_mul_right]
        have hi_lt : i < r2 := List.mem_range.mp hi
        have ho := hu_ortho (r1 + i) (by omega)
        dsimp only [rowsAB, dotInt, sumRangeInt] at ho
        have hnot : ¬ r1 + i < r1 := by omega
        have hsub_i : r1 + i - r1 = i := by omega
        simp only [hnot, ite_false, hsub_i] at ho
        rw [ho, Int.zero_mul]
      -- Mode 3 sum = 0 (summing over `z` gives `dotInt N (c i) v = 0`)
      have hM3 : sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
          sumListInt (List.range N) (fun w => u x * u y * v z * v w * sumRangeInt r3 (fun i => c i z * C i x y w))))) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro x _
        apply sumListInt_eq_zero_of_all_zero; intro y _
        rw [sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro w _
        have hpull : ∀ z ∈ List.range N,
            u x * u y * v z * v w * sumRangeInt r3 (fun i => c i z * C i x y w) =
            sumListInt (List.range r3) (fun i => (c i z * v z) * (u x * u y * v w * C i x y w)) := by
          intro z _; unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro i _
          calc u x * u y * v z * v w * (c i z * C i x y w)
              = (v z * (u x * u y * v w)) * (c i z * C i x y w) := by
                rw [Int.mul_comm (u x * u y) (v z), Int.mul_assoc (v z)]
            _ = (v z * c i z) * (u x * u y * v w * C i x y w) := by
                rw [Int.mul_assoc, Int.mul_left_comm (u x * u y * v w) (c i z), ← Int.mul_assoc]
            _ = (c i z * v z) * (u x * u y * v w * C i x y w) := by rw [Int.mul_comm (v z) (c i z)]
        rw [sumListInt_congr hpull, sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro i hi
        rw [sumListInt_mul_right]
        have hi_lt : i < r3 := List.mem_range.mp hi
        have ho := hv_ortho i (by omega)
        dsimp only [rowsCD, dotInt, sumRangeInt] at ho
        simp only [hi_lt, ite_true] at ho
        rw [ho, Int.zero_mul]
      -- Mode 4 sum = 0 (summing over `w` gives `dotInt N (d i) v = 0`)
      have hM4 : sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z =>
          sumListInt (List.range N) (fun w => u x * u y * v z * v w * sumRangeInt r4 (fun i => d i w * D i x y z))))) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro x _
        apply sumListInt_eq_zero_of_all_zero; intro y _
        apply sumListInt_eq_zero_of_all_zero; intro z _
        have hpull : ∀ w ∈ List.range N,
            u x * u y * v z * v w * sumRangeInt r4 (fun i => d i w * D i x y z) =
            sumListInt (List.range r4) (fun i => (d i w * v w) * (u x * u y * v z * D i x y z)) := by
          intro w _; unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro i _
          calc u x * u y * v z * v w * (d i w * D i x y z)
              = (v w * (u x * u y * v z)) * (d i w * D i x y z) := by
                rw [Int.mul_comm (u x * u y * v z) (v w)]
            _ = (v w * d i w) * (u x * u y * v z * D i x y z) := by
                rw [Int.mul_assoc, Int.mul_left_comm (u x * u y * v z) (d i w), ← Int.mul_assoc]
            _ = (d i w * v w) * (u x * u y * v z * D i x y z) := by rw [Int.mul_comm (v w) (d i w)]
        rw [sumListInt_congr hpull, sumListInt_swap]
        apply sumListInt_eq_zero_of_all_zero; intro i hi
        rw [sumListInt_mul_right]
        have hi_lt : i < r4 := List.mem_range.mp hi
        have ho := hv_ortho (r3 + i) (by omega)
        dsimp only [rowsCD, dotInt, sumRangeInt] at ho
        have hnot : ¬ r3 + i < r3 := by omega
        have hsub_i : r3 + i - r3 = i := by omega
        simp only [hnot, ite_false, hsub_i] at ho
        rw [ho, Int.zero_mul]
      rw [hM1, hM2, hM3, hM4]; omega
    have hpos_prod : 0 < dotInt N u u * dotInt N v v :=
      Int.mul_pos (hpos_dot u xu hxu_lt hxu_nz) (hpos_dot v zv hzv_lt hzv_nz)
    rw [hLHS_eq] at hRHS_zero
    omega

end OmniFrontier.NonClassicalUs
