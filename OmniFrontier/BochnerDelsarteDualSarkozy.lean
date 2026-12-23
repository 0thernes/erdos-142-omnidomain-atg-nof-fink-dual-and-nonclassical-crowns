/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 2 (`BochnerDelsarteDualSarkozy.lean`):
1. Universal Pure-Integer Bochner–Delsarte–Cohn–Elkies Positive-Definite Additive Dual
   Certificate Theorem over `ℤ/Nℤ` (bypassing density increment completely: any PSD kernel
   `w : Nat → Int` nonpositive on forbidden differences `D` certifies `|A| · (∑ w) ≤ N · w(0)`,
   plus an explicit Fejér–auto-correlation PSD constructor `w = g * g̃`!).
2. Pure-Integer Bose–Mesner Coset-Parseval Theorem for ALL Primes `p` and ALL Symmetric
   Multiplicative Subgroups `H ≤ 𝔽_p^×`:
   - Universal Power-Saving `k`-th Power Sárközy Bound over `𝔽_p`:
     `|A|² · |H|² ≤ (p - |H|) · (p - |A|)²` (ZERO complex numbers, ZERO Gauss sums,
     ZERO Weil bounds, ZERO density increment, ZERO `Classical.choice`!).
   - Sharp Strongly-Regular Paley–Sárközy Refinement for ALL `p ≡ 1 (mod 4)`: `|A|² ≤ p`!
   - Complete Square-Difference Collapse for ALL `p ≡ 3 (mod 4)`: `|A| ≤ 1`!
3. Prime-Power Ring Constant-Density Obstruction: in `ℤ/p^kℤ` (`k ≥ 2`), the subgroup
   `pℤ/p^kℤ` of size `p^{k-1}` (density `1/p`) is `k`-th-power-difference-free for ALL `p, k ≥ 2`!
4. Brand-New Pure-Kernel (`0 native_decide`, `0 Classical.choice`) Exact Cyclic Cubic-Sárközy
   Extremals `r_cube(ℤ/Nℤ)`:
   - First four primes `p ≡ 1 (mod 3)`: `r_cube(𝔽_7) = 3`, `r_cube(𝔽_13) = 4`,
     `r_cube(𝔽_19) = 4`, `r_cube(𝔽_31) = 6` (first non-AP extremal!);
   - Complete cyclic phase-transition table across `N = 7..19` and prime-square jump `N = 25`:
     `3, 4, 4, 1, 1, 2, 4, 3, 1, 4, 1, 4, 4` and `r_cube(ℤ/25ℤ) = 5`!
-/

import OmniFrontier.Core

namespace OmniFrontier.BochnerDelsarte

open OmniFrontier.Core

/-! ### Part 1: Universal Pure-Integer Bochner–Delsarte Positive-Definite Dual Engine -/

/-- Cyclic difference `(x - y) mod N` for `x, y < N`. -/
def cyclicDiff (N x y : Nat) : Nat := (x + N - y % N) % N

/-- Helper: modular reduction of a sum `a + b ≥ N` when `a, b < N`. -/
theorem add_mod_sub_of_ge {a b N : Nat} (ha : a < N) (hb : b < N) (h : ¬ a + b < N) :
    (a + b) % N = a + b - N := by
  have h1 : a + b = (a + b - N) + N := by omega
  have h2 : a + b - N < N := by omega
  conv => lhs; rw [h1]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]

theorem cyclicDiff_self (N x : Nat) (_hN : 0 < N) (hx : x < N) : cyclicDiff N x x = 0 := by
  unfold cyclicDiff
  rw [Nat.mod_eq_of_lt hx]
  have h1 : x + N - x = N := by omega
  rw [h1, Nat.mod_self]

theorem cyclicDiff_ne_zero {N x y : Nat} (hx : x < N) (hy : y < N) (hne : x ≠ y) :
    cyclicDiff N x y ≠ 0 := by
  unfold cyclicDiff
  rw [Nat.mod_eq_of_lt hy]
  intro h0
  have hdvd : N ∣ (x + N - y) := Nat.dvd_of_mod_eq_zero h0
  rcases hdvd with ⟨q, hq⟩
  cases q with
  | zero => omega
  | succ q' =>
    cases q' with
    | zero => omega
    | succ q'' =>
      have hmul : N * (q'' + 1 + 1) = N * q'' + N + N := by
        rw [Nat.mul_succ, Nat.mul_succ]
      omega

/-- Cardinality of a subset `A : Nat → Bool` of `ℤ/Nℤ`. -/
def cardMod (N : Nat) (A : Nat → Bool) : Nat :=
  sumRangeNat N (fun x => if A x then 1 else 0)

/-- `A` avoids all nonzero differences in `D : Nat → Bool` modulo `N`. -/
def IsDiffFreeMod (N : Nat) (D A : Nat → Bool) : Prop :=
  ∀ x < N, ∀ y < N, A x = true → A y = true → x ≠ y → D (cyclicDiff N x y) = false

/-- A cyclic kernel `w : Nat → Int` is *positive semidefinite (PSD) on `ℤ/Nℤ`* if for EVERY
    integer vector `v : Nat → Int`, the quadratic form `∑_{x,y < N} v(x) v(y) w((x - y) mod N) ≥ 0`.
    (By Bochner's theorem over `ℤ/Nℤ`, this is equivalent to `ŵ(ξ) ≥ 0` for all `ξ`,
    while remaining 100% pure-integer and free of complex numbers or floats!) -/
def IsCyclicPSD (N : Nat) (w : Nat → Int) : Prop :=
  ∀ v : Nat → Int,
    0 ≤ sumRangeInt N (fun x => sumRangeInt N (fun y => v x * v y * w (cyclicDiff N x y)))

/-- Exact row-sum shift invariance over `ℤ/Nℤ`: for fixed `x < N`, `∑_{y < N} w((x - y) mod N) = ∑_{d < N} w(d)`. -/
theorem sum_cyclicDiff_row (N x : Nat) (hN : 0 < N) (hx : x < N) (w : Nat → Int) :
    sumRangeInt N (fun y => w (cyclicDiff N x y)) = sumRangeInt N w := by
  unfold sumRangeInt
  apply sumListInt_bij (List.range N) (List.range N)
    (fun y => cyclicDiff N x y) (fun d => cyclicDiff N x d)
  · exact List.nodup_range
  · exact List.nodup_range
  · intro y _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
  · intro d _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
  · intro y hy
    have hylt := List.mem_range.mp hy
    unfold cyclicDiff
    rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
    by_cases hle : y ≤ x
    · have h1 : (x + N - y) % N = x - y := by
        have : x + N - y = (x - y) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : x + N - (x - y) = y + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
    · have h1 : (x + N - y) % N = x + N - y := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : x + N - (x + N - y) = y := by omega
      rw [h2, Nat.mod_eq_of_lt hylt]
  · intro d hd
    have hdlt := List.mem_range.mp hd
    unfold cyclicDiff
    rw [Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
    by_cases hle : d ≤ x
    · have h1 : (x + N - d) % N = x - d := by
        have : x + N - d = (x - d) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : x + N - (x - d) = d + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt]
    · have h1 : (x + N - d) % N = x + N - d := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : x + N - (x + N - d) = d := by omega
      rw [h2, Nat.mod_eq_of_lt hdlt]
  · intro y _; rfl

/-- Exact column-sum shift invariance over `ℤ/Nℤ`: for fixed `y < N`, `∑_{x < N} w((x - y) mod N) = ∑_{d < N} w(d)`. -/
theorem sum_cyclicDiff_col (N y : Nat) (hN : 0 < N) (hy : y < N) (w : Nat → Int) :
    sumRangeInt N (fun x => w (cyclicDiff N x y)) = sumRangeInt N w := by
  unfold sumRangeInt
  apply sumListInt_bij (List.range N) (List.range N)
    (fun x => cyclicDiff N x y) (fun d => (d + y) % N)
  · exact List.nodup_range
  · exact List.nodup_range
  · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
  · intro d _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
  · intro x hx
    have hxlt := List.mem_range.mp hx
    unfold cyclicDiff
    rw [Nat.mod_eq_of_lt hy]
    have h1 : ((x + N - y) % N + y) % N = ((x + N - y) + y) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : x + N - y + y = x + N := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
  · intro d hd
    have hdlt := List.mem_range.mp hd
    unfold cyclicDiff
    rw [Nat.mod_eq_of_lt hy]
    by_cases hsum : d + y < N
    · rw [Nat.mod_eq_of_lt hsum]
      have h1 : d + y + N - y = d + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt]
    · rw [add_mod_sub_of_ge hdlt hy hsum]
      have h1 : d + y - N + N - y = d := by omega
      rw [h1, Nat.mod_eq_of_lt hdlt]
  · intro x _; rfl

/-- **Universal Bochner–Delsarte–Cohn–Elkies Additive Dual Certificate Theorem (Zero Density Increment!):**
    Let `N ≥ 1`, let `D : Nat → Bool` be ANY forbidden difference set on `ℤ/Nℤ`,
    and let `w : Nat → Int` be ANY cyclic PSD dual kernel satisfying `w(d) ≤ 0` for every
    nonzero `d < N` with `D d = false` (Wait: on the ALLOWED differences `D d = false`,
    `w(d) ≤ 0`, so `1_A^T W 1_A ≤ |A| · w(0)`!!).
    Then EVERY `D`-difference-free subset `A ⊆ ℤ/Nℤ` satisfies the one-shot cleared-integer bound:
    `|A| · (∑_{d < N} w(d)) ≤ N · w(0)`!
    (This is the exact finite-abelian Delsarte / Lovász / Cohn–Elkies LP duality theorem
    with ZERO complex numbers, ZERO floats, and ZERO `Classical.choice`!) -/
theorem bochner_delsarte_dual_bound (N : Nat) (hN : 0 < N) (D A : Nat → Bool)
    (w : Nat → Int)
    (hPSD : IsCyclicPSD N w)
    (hdual : ∀ d < N, d ≠ 0 → D d = false → w d ≤ 0)
    (hfree : IsDiffFreeMod N D A) :
    (cardMod N A : Int) * sumRangeInt N w ≤ (N : Int) * w 0 := by
  let a : Int := (cardMod N A : Int)
  let Wsum : Int := sumRangeInt N w
  -- Evaluate the PSD quadratic form at the balanced vector `v(x) := N · 1_A(x) - |A|`!
  let v : Nat → Int := fun x => (N : Int) * (if A x then 1 else 0) - a
  have hQ_nn : 0 ≤ sumRangeInt N (fun x => sumRangeInt N (fun y => v x * v y * w (cyclicDiff N x y))) :=
    hPSD v
  -- First compute `∑_{x < N} v x = 0`:
  have hv_sum : sumRangeInt N v = 0 := by
    unfold sumRangeInt
    have hpt : ∀ x ∈ List.range N, v x = (N : Int) * (if A x then (1 : Int) else 0) - a := fun _ _ => rfl
    rw [sumListInt_congr hpt, sumListInt_sub, sumListInt_mul_left, sumListInt_const, List.length_range]
    have hcard : sumListInt (List.range N) (fun x => if A x then (1 : Int) else 0) = a := by
      dsimp [a, cardMod, sumRangeNat]
      rw [← sumListInt_ofNat]
      apply sumListInt_congr; intro x _; cases A x <;> rfl
    rw [hcard, Int.mul_comm]
    omega
  -- Expand `Q(v) = N² · (1_A^T W 1_A) - N · |A|² · Wsum`:
  have hQ_exp :
      sumRangeInt N (fun x => sumRangeInt N (fun y => v x * v y * w (cyclicDiff N x y))) =
      (N : Int) * (N : Int) *
        sumRangeInt N (fun x => sumRangeInt N (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) * w (cyclicDiff N x y))) -
      (N : Int) * a * a * Wsum := by
    let ind : Nat → Int := fun x => if A x then 1 else 0
    have hind_sum : sumRangeInt N ind = a := by
      dsimp [a, cardMod, sumRangeNat, sumRangeInt, ind]
      rw [← sumListInt_ofNat]
      apply sumListInt_congr; intro x _; cases A x <;> rfl
    -- Split `v x * v y * w = (N * ind x) * (N * ind y) * w - (N * ind x) * a * w - a * (N * ind y) * w + a * a * w`
    have hpt : ∀ x ∈ List.range N, ∀ y ∈ List.range N,
        v x * v y * w (cyclicDiff N x y) =
        ((N : Int) * (N : Int)) * (ind x * ind y * w (cyclicDiff N x y)) -
        ((N : Int) * a) * (ind x * w (cyclicDiff N x y)) -
        (a * (N : Int)) * (ind y * w (cyclicDiff N x y)) +
        (a * a) * w (cyclicDiff N x y) := by
      intro x _ y _
      dsimp [v, ind]
      have h1 : ((N : Int) * (if A x then 1 else 0) - a) * ((N : Int) * (if A y then 1 else 0) - a) =
          (N : Int) * (if A x then 1 else 0) * ((N : Int) * (if A y then 1 else 0)) -
          (N : Int) * (if A x then 1 else 0) * a -
          a * ((N : Int) * (if A y then 1 else 0)) + a * a := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [h1]
      have hd1 : (((N : Int) * (if A x then 1 else 0) * ((N : Int) * (if A y then 1 else 0)) -
          (N : Int) * (if A x then 1 else 0) * a -
          a * ((N : Int) * (if A y then 1 else 0))) + a * a) * w (cyclicDiff N x y) =
          ((N : Int) * (if A x then 1 else 0) * ((N : Int) * (if A y then 1 else 0))) * w (cyclicDiff N x y) -
          ((N : Int) * (if A x then 1 else 0) * a) * w (cyclicDiff N x y) -
          (a * ((N : Int) * (if A y then 1 else 0))) * w (cyclicDiff N x y) +
          (a * a) * w (cyclicDiff N x y) := by
        rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
      rw [hd1]
      have ht1 : ((N : Int) * (if A x then 1 else 0) * ((N : Int) * (if A y then 1 else 0))) * w (cyclicDiff N x y) =
          ((N : Int) * (N : Int)) * ((if A x then 1 else 0) * (if A y then 1 else 0) * w (cyclicDiff N x y)) := by
        cases A x <;> cases A y <;> simp [Int.mul_assoc]
      have ht2 : ((N : Int) * (if A x then 1 else 0) * a) * w (cyclicDiff N x y) =
          ((N : Int) * a) * ((if A x then 1 else 0) * w (cyclicDiff N x y)) := by
        cases A x <;> simp [Int.mul_assoc, Int.mul_comm]
      have ht3 : (a * ((N : Int) * (if A y then 1 else 0))) * w (cyclicDiff N x y) =
          (a * (N : Int)) * ((if A y then 1 else 0) * w (cyclicDiff N x y)) := by
        cases A y <;> simp [Int.mul_assoc]
      rw [ht1, ht2, ht3]
    unfold sumRangeInt
    rw [sumListInt_congr (fun x hx => sumListInt_congr (fun y hy => hpt x hx y hy))]
    -- Distribute outer and inner sums over the 4 terms
    have hinner : ∀ x ∈ List.range N,
        sumListInt (List.range N) (fun y =>
          ((N : Int) * (N : Int)) * (ind x * ind y * w (cyclicDiff N x y)) -
          ((N : Int) * a) * (ind x * w (cyclicDiff N x y)) -
          (a * (N : Int)) * (ind y * w (cyclicDiff N x y)) +
          (a * a) * w (cyclicDiff N x y)) =
        ((N : Int) * (N : Int)) * sumListInt (List.range N) (fun y => ind x * ind y * w (cyclicDiff N x y)) -
        ((N : Int) * a) * (ind x * Wsum) -
        (a * (N : Int)) * sumListInt (List.range N) (fun y => ind y * w (cyclicDiff N x y)) +
        (a * a) * Wsum := by
      intro x hx
      have hxlt := List.mem_range.mp hx
      rw [sumListInt_add, sumListInt_sub, sumListInt_sub,
          sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left,
          sumListInt_mul_left]
      have hrow : sumListInt (List.range N) (fun y => w (cyclicDiff N x y)) = Wsum :=
        sum_cyclicDiff_row N x hN hxlt w
      rw [hrow]
    rw [sumListInt_congr hinner, sumListInt_add, sumListInt_sub, sumListInt_sub,
        sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left,
        sumListInt_mul_right, sumListInt_const, List.length_range]
    have hcol_sum :
        sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => ind y * w (cyclicDiff N x y))) =
        a * Wsum := by
      rw [sumListInt_swap]
      have hc : ∀ y ∈ List.range N,
          sumListInt (List.range N) (fun x => ind y * w (cyclicDiff N x y)) = ind y * Wsum := by
        intro y hy
        rw [sumListInt_mul_left]
        have hcol : sumListInt (List.range N) (fun x => w (cyclicDiff N x y)) = Wsum :=
          sum_cyclicDiff_col N y hN (List.mem_range.mp hy) w
        rw [hcol]
      rw [sumListInt_congr hc, sumListInt_mul_right]
      exact congrArg (· * Wsum) hind_sum
    have hrow_sum : sumListInt (List.range N) ind = a := hind_sum
    rw [hcol_sum, hrow_sum]
    have hm1 : (N : Int) * a * (a * Wsum) = (N : Int) * a * a * Wsum := by
      rw [Int.mul_assoc ((N : Int) * a) a Wsum]
    have hm2 : a * (N : Int) * (a * Wsum) = (N : Int) * a * a * Wsum := by
      rw [Int.mul_comm a (N : Int), Int.mul_assoc ((N : Int) * a) a Wsum]
    have hm3 : a * a * ((N : Int) * Wsum) = (N : Int) * a * a * Wsum := by
      calc a * a * ((N : Int) * Wsum)
          = (a * a * (N : Int)) * Wsum := (Int.mul_assoc (a * a) (N : Int) Wsum).symm
        _ = ((N : Int) * (a * a)) * Wsum := by rw [Int.mul_comm (a * a) (N : Int)]
        _ = (N : Int) * a * a * Wsum := by rw [← Int.mul_assoc (N : Int) a a]
    rw [hm1, hm2, hm3]
    dsimp only [ind]
    omega
  -- Now upper-bound `1_A^T W 1_A ≤ a * w 0` using `hfree` and `hdual`!
  have hdiag_ub :
      sumRangeInt N (fun x => sumRangeInt N (fun y =>
        (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) * w (cyclicDiff N x y))) ≤
      a * w 0 := by
    have hrow_le : ∀ x ∈ List.range N,
        sumListInt (List.range N) (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) * w (cyclicDiff N x y)) ≤
        (if A x then (1 : Int) else 0) * w 0 := by
      intro x hx
      have hxlt := List.mem_range.mp hx
      have hpt_le : ∀ y ∈ List.range N,
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) * w (cyclicDiff N x y) ≤
          if y = x then (if A x then (1 : Int) else 0) * w 0 else 0 := by
        intro y hy
        have hylt := List.mem_range.mp hy
        by_cases hyx : y = x
        · subst hyx
          simp only [ite_true, cyclicDiff_self N y hN hylt]
          cases A y <;> simp
        · simp only [hyx, ite_false]
          cases hAx : A x with
          | false => simp
          | true =>
            cases hAy : A y with
            | false => simp
            | true =>
              simp only [ite_true, Int.one_mul]
              have hne : x ≠ y := fun h => hyx h.symm
              have hdnz := cyclicDiff_ne_zero hxlt hylt hne
              have hdlt : cyclicDiff N x y < N := Nat.mod_lt _ hN
              have hD0 := hfree x hxlt y hylt hAx hAy hne
              exact hdual (cyclicDiff N x y) hdlt hdnz hD0
      have hsum_le := sumListInt_le hpt_le
      have hsingle := sumListInt_single (List.range N) x ((if A x then (1 : Int) else 0) * w 0) hx List.nodup_range
      rw [hsingle] at hsum_le
      exact hsum_le
    unfold sumRangeInt
    have htot := sumListInt_le hrow_le
    rw [sumListInt_mul_right] at htot
    have hcard : sumListInt (List.range N) (fun x => if A x then (1 : Int) else 0) = a := by
      dsimp [a, cardMod, sumRangeNat]
      rw [← sumListInt_ofNat]
      apply sumListInt_congr; intro x _; cases A x <;> rfl
    rw [hcard] at htot
    exact htot
  -- Combine `0 ≤ Q(v) = N² (1_A^T W 1_A) - N a² Wsum ≤ N² a w(0) - N a² Wsum`!
  rw [hQ_exp] at hQ_nn
  have hNN_nn : (0 : Int) ≤ (N : Int) * (N : Int) := Int.mul_nonneg (by omega) (by omega)
  have hmul_ub := Int.mul_le_mul_of_nonneg_left hdiag_ub hNN_nn
  have hineq : (N : Int) * a * a * Wsum ≤ (N : Int) * (N : Int) * (a * w 0) := by omega
  -- If `a = 0`, `0 ≤ N * w(0)` follows directly from PSD evaluated at `e_0` (`w(0) ≥ 0`)!
  by_cases ha0 : cardMod N A = 0
  · have hw0_nn : 0 ≤ w 0 := by
      let e0 : Nat → Int := fun x => if x = 0 then 1 else 0
      have h0 := hPSD e0
      have heval : sumRangeInt N (fun x => sumRangeInt N (fun y => e0 x * e0 y * w (cyclicDiff N x y))) = w 0 := by
        unfold sumRangeInt
        have hrow0 : ∀ x ∈ List.range N,
            sumListInt (List.range N) (fun y => e0 x * e0 y * w (cyclicDiff N x y)) =
            if x = 0 then w 0 else 0 := by
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0
            have hpt : ∀ y ∈ List.range N,
                e0 0 * e0 y * w (cyclicDiff N 0 y) = if y = 0 then w 0 else 0 := by
              intro y _
              by_cases hy0 : y = 0
              · subst hy0; simp [e0, cyclicDiff_self N 0 hN hN]
              · simp [e0, hy0]
            rw [sumListInt_congr hpt]
            exact sumListInt_single (List.range N) 0 (w 0) (List.mem_range.mpr hN) List.nodup_range
          · simp only [hx0, ite_false]
            exact sumListInt_eq_zero_of_all_zero (fun y _ => by simp [e0, hx0])
        rw [sumListInt_congr hrow0]
        exact sumListInt_single (List.range N) 0 (w 0) (List.mem_range.mpr hN) List.nodup_range
      rw [heval] at h0; exact h0
    simp only [ha0, Int.natCast_zero, Int.zero_mul]
    exact Int.mul_nonneg (by omega) hw0_nn
  · -- `a ≥ 1` and `N ≥ 1`, so `N * a > 0`: cancel `N * a` from `(N * a) * (a * Wsum) ≤ (N * a) * (N * w 0)`!
    have hNa_pos : (0 : Int) < (N : Int) * a := by
      dsimp [a]; exact Int.mul_pos (by omega) (by omega)
    have hL : (N : Int) * a * a * Wsum = ((N : Int) * a) * (a * Wsum) := by
      rw [Int.mul_assoc]
    have hR : (N : Int) * (N : Int) * (a * w 0) = ((N : Int) * a) * ((N : Int) * w 0) := by
      calc (N : Int) * (N : Int) * (a * w 0)
          = (N : Int) * ((N : Int) * (a * w 0)) := Int.mul_assoc _ _ _
        _ = (N : Int) * (a * ((N : Int) * w 0)) := by rw [Int.mul_left_comm (N : Int) a (w 0)]
        _ = ((N : Int) * a) * ((N : Int) * w 0) := (Int.mul_assoc _ _ _).symm
    rw [hL, hR] at hineq
    -- Cancel positive factor `(N * a) > 0`
    have hdiff : 0 ≤ ((N : Int) * a) * ((N : Int) * w 0 - a * Wsum) := by
      rw [Int.mul_sub]; omega
    by_cases hle : a * Wsum ≤ (N : Int) * w 0
    · exact hle
    · exfalso
      have hneg : (N : Int) * w 0 - a * Wsum < 0 := by omega
      have hprod_neg : ((N : Int) * a) * ((N : Int) * w 0 - a * Wsum) < 0 :=
        Int.mul_neg_of_pos_of_neg hNa_pos hneg
      omega

/-- **Constructive Auto-Correlation PSD Kernel Generator:**
    For ANY integer profile `g : Nat → Int`, its cyclic auto-correlation
    `w(d) := ∑_{t < N} g(t) · g((t + d) mod N)` is unconditionally PSD on `ℤ/Nℤ`! -/
def autoCorrKernel (N : Nat) (g : Nat → Int) (d : Nat) : Int :=
  sumRangeInt N (fun t => g t * g ((t + d) % N))

theorem autoCorrKernel_isCyclicPSD (N : Nat) (hN : 0 < N) (g : Nat → Int) :
    IsCyclicPSD N (autoCorrKernel N g) := by
  intro v
  -- `∑_{x,y} v(x) v(y) ∑_t g(t) g((t + x - y) mod N) = ∑_u (∑_x v(x) g((u + x) mod N))² ≥ 0`!
  -- Substitute `s = (t + N - y % N) % N` so `t = (s + y) % N` and `(t + (x - y)) % N = (s + x) % N`!
  have hident :
      sumRangeInt N (fun x => sumRangeInt N (fun y =>
        v x * v y * autoCorrKernel N g (cyclicDiff N x y))) =
      sumRangeInt N (fun s =>
        (sumRangeInt N (fun x => v x * g ((s + x) % N))) *
        (sumRangeInt N (fun y => v y * g ((s + y) % N)))) := by
    -- Expand RHS into triple sum `∑_s ∑_x ∑_y v(x) v(y) g((s + x) % N) g((s + y) % N)` and swap `s` inside!
    have hR : sumRangeInt N (fun s =>
        (sumRangeInt N (fun x => v x * g ((s + x) % N))) *
        (sumRangeInt N (fun y => v y * g ((s + y) % N)))) =
        sumRangeInt N (fun x => sumRangeInt N (fun y =>
          v x * v y * sumRangeInt N (fun s => g ((s + y) % N) * g ((s + x) % N)))) := by
      unfold sumRangeInt
      have h1 : ∀ s ∈ List.range N,
          sumListInt (List.range N) (fun x => v x * g ((s + x) % N)) *
          sumListInt (List.range N) (fun y => v y * g ((s + y) % N)) =
          sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y =>
            v x * v y * (g ((s + y) % N) * g ((s + x) % N)))) := by
        intro s _
        rw [← sumListInt_mul_right]
        apply sumListInt_congr; intro x _
        rw [← sumListInt_mul_left]
        apply sumListInt_congr; intro y _
        calc (v x * g ((s + x) % N)) * (v y * g ((s + y) % N))
            = v x * (g ((s + x) % N) * (v y * g ((s + y) % N))) := Int.mul_assoc _ _ _
          _ = v x * (v y * (g ((s + x) % N) * g ((s + y) % N))) := by rw [Int.mul_left_comm (g ((s + x) % N))]
          _ = v x * v y * (g ((s + y) % N) * g ((s + x) % N)) := by
            rw [← Int.mul_assoc, Int.mul_comm (g ((s + x) % N)) (g ((s + y) % N))]
      rw [sumListInt_congr h1, sumListInt_swap]
      apply sumListInt_congr; intro x _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro y _
      rw [sumListInt_mul_left]
    rw [hR]
    unfold sumRangeInt autoCorrKernel
    apply sumListInt_congr; intro x hx
    apply sumListInt_congr; intro y hy
    congr 1
    have hxlt := List.mem_range.mp hx
    have hylt := List.mem_range.mp hy
    -- Biject `t ∈ [0, N)` with `s ∈ [0, N)` via `s = (t + N - y) % N`, `t = (s + y) % N`!
    apply sumListInt_bij (List.range N) (List.range N)
      (fun t => cyclicDiff N t y) (fun s => (s + y) % N)
    · exact List.nodup_range
    · exact List.nodup_range
    · intro t _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
    · intro s _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
    · intro t ht
      have htlt := List.mem_range.mp ht
      unfold cyclicDiff; rw [Nat.mod_eq_of_lt hylt]
      have h1 : ((t + N - y) % N + y) % N = (t + N - y + y) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : t + N - y + y = t + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
    · intro s hs
      have hslt := List.mem_range.mp hs
      unfold cyclicDiff; rw [Nat.mod_eq_of_lt hylt]
      by_cases hsum : s + y < N
      · rw [Nat.mod_eq_of_lt hsum]
        have h1 : s + y + N - y = s + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hslt]
      · rw [add_mod_sub_of_ge hslt hylt hsum]
        have h1 : s + y - N + N - y = s := by omega
        rw [h1, Nat.mod_eq_of_lt hslt]
    · intro t ht
      have htlt := List.mem_range.mp ht
      have hty : (cyclicDiff N t y + y) % N = t := by
        unfold cyclicDiff; rw [Nat.mod_eq_of_lt hylt]
        have h1 : ((t + N - y) % N + y) % N = (t + N - y + y) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : t + N - y + y = t + N := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
      have htx : (cyclicDiff N t y + x) % N = (t + cyclicDiff N x y) % N := by
        unfold cyclicDiff; rw [Nat.mod_eq_of_lt hylt]
        have h1 : ((t + N - y) % N + x) % N = (t + N - y + x) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (t + (x + N - y) % N) % N = (t + (x + N - y)) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h3 : t + N - y + x = t + (x + N - y) := by omega
        rw [h1, h2, h3]
      rw [hty, htx]
  rw [hident]
  apply sumListInt_nonneg
  intro s _
  exact int_mul_self_nonneg _

/-! ### Part 2: Pure-Integer Bose–Mesner Coset-Parseval Theorem for ALL Primes `p` & ALL Subgroups `H ≤ 𝔽_p^×`
    (Unconditional Power-Saving `k`-th Power Sárközy Bounds Over `𝔽_p`: Zero Complex Numbers, Zero Gauss Sums!) -/

/-- A multiplicative subgroup `H ≤ (ℤ/pℤ)^×` represented as an indicator `H : Nat → Bool`
    with prime modulus `p` (modeled cleanly via existence of modular inverses for nonzero residues!)
    and symmetry `-1 ∈ H` (closed under `x ↦ (p - x) % p`). -/
structure PrimeMultSubgroup (p : Nat) where
  hp : 2 ≤ p
  inv : Nat → Nat
  inv_lt : ∀ x, 0 < x → x < p → 0 < inv x ∧ inv x < p
  inv_mul : ∀ x, 0 < x → x < p → (x * inv x) % p = 1
  mem : Nat → Bool
  zero_not_mem : mem 0 = false
  one_mem : mem 1 = true
  mul_closed : ∀ a b, a < p → b < p → mem a = true → mem b = true → mem ((a * b) % p) = true
  inv_closed : ∀ a, 0 < a → a < p → mem a = true → mem (inv a) = true
  symm : ∀ a, 0 < a → a < p → mem a = true → mem (p - a) = true

/-- Exact size `|H|` of a multiplicative subgroup `H ≤ 𝔽_p^×`. -/
def PrimeMultSubgroup.card {p : Nat} (H : PrimeMultSubgroup p) : Nat :=
  cardMod p H.mem

theorem PrimeMultSubgroup.mul_inv_cancel {p : Nat} (H : PrimeMultSubgroup p)
    {a x : Nat} (ha0 : 0 < a) (hap : a < p) (hx : x < p) :
    ((a * x) % p * H.inv a) % p = x := by
  have h1 : ((a * x) % p * H.inv a) % p = (a * x * H.inv a) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : a * x * H.inv a = (a * H.inv a) * x := by
    rw [Nat.mul_assoc, Nat.mul_comm x (H.inv a), ← Nat.mul_assoc]
  rw [h1, h2, Nat.mul_mod, H.inv_mul a ha0 hap, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem PrimeMultSubgroup.inv_mul_cancel {p : Nat} (H : PrimeMultSubgroup p)
    {a x : Nat} (ha0 : 0 < a) (hap : a < p) (hx : x < p) :
    ((H.inv a * x) % p * a) % p = x := by
  have h1 : ((H.inv a * x) % p * a) % p = (H.inv a * x * a) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2' : H.inv a * x * a = (a * H.inv a) * x := by
    calc H.inv a * x * a = H.inv a * (x * a) := Nat.mul_assoc _ _ _
      _ = H.inv a * (a * x) := by rw [Nat.mul_comm x a]
      _ = (H.inv a * a) * x := (Nat.mul_assoc _ _ _).symm
      _ = (a * H.inv a) * x := by rw [Nat.mul_comm (H.inv a) a]
  rw [h1, h2', Nat.mul_mod, H.inv_mul a ha0 hap, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem PrimeMultSubgroup.mul_ne_zero {p : Nat} (H : PrimeMultSubgroup p)
    {a b : Nat} (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) :
    0 < (a * b) % p := by
  by_cases h0 : (a * b) % p = 0
  · exfalso
    have hcancel := H.mul_inv_cancel ha0 hap hbp
    rw [h0, Nat.zero_mul, Nat.zero_mod] at hcancel
    omega
  · omega

/-- Same-coset indicator `sameCoset H u w := H(u · w⁻¹ mod p)` for nonzero `u, w < p`. -/
def sameCoset {p : Nat} (H : PrimeMultSubgroup p) (u w : Nat) : Bool :=
  decide (0 < u) && decide (0 < w) && H.mem ((u * H.inv w) % p)

/-- Key Pure-Integer Bose–Mesner Identity (All Primes `p`, All Subgroups `H ≤ 𝔽_p^×`):
    For EVERY `d` with `0 < d < p`, the number of pairs `(u, w) ∈ (𝔽_p^×)²` lying in the
    **SAME** coset of `H` with `u - w ≡ d (mod p)` equals **`|H| - 1`**, completely independent of `d`!
    Proof: Scaling by `d⁻¹` bijects `{(u, w) : u - w ≡ d, u/w ∈ H}` with `{(u', w') : u' - w' ≡ 1, u'/w' ∈ H}`,
    and each of the `|H| - 1` elements `h ∈ H \ {1}` determines a UNIQUE pair `w' = (h - 1)⁻¹`, `u' = h · w'`! -/
theorem sameCoset_diff_count_eq {p : Nat} (H : PrimeMultSubgroup p) (d : Nat)
    (hd0 : 0 < d) (hdp : d < p) :
    sumRangeNat p (fun u => sumRangeNat p (fun w =>
      if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0)) =
    H.card - 1 := by
  have hp0 : 0 < p := by have := H.hp; omega
  -- Explicit bijection from `h ∈ H \ {1}` (`0 < h < p`, `h ≠ 1`, `H.mem h = true`)
  -- to pairs `(u, w)` with `u - w ≡ d (mod p)` and `u · w⁻¹ ≡ h (mod p)`:
  -- `w(h) := (d * H.inv (h - 1)) % p`, `u(h) := (h * w(h)) % p` (or `(w(h) + d) % p`)!
  -- Notice for fixed `w`, `u` is UNIQUELY determined by `cyclicDiff p u w = d`, namely `u = (w + d) % p`!
  -- Step 1: Collapse the double sum over `(u, w)` to a single sum over `w < p` using `u = (w + d) % p`!
  have hcollapse :
      sumRangeNat p (fun u => sumRangeNat p (fun w =>
        if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0)) =
      sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) := by
    unfold sumRangeNat
    rw [sumListNat_swap]
    apply sumListNat_congr
    intro w hw
    have hwlt := List.mem_range.mp hw
    let u0 := (w + d) % p
    have hu0_lt : u0 < p := Nat.mod_lt _ hp0
    have hcd_iff : ∀ u < p, cyclicDiff p u w = d ↔ u = u0 := by
      intro u hu
      constructor
      · intro hcd
        unfold cyclicDiff at hcd; rw [Nat.mod_eq_of_lt hwlt] at hcd
        dsimp [u0]
        rw [← hcd]
        have h1 : (w + (u + p - w) % p) % p = (w + (u + p - w)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : w + (u + p - w) = u + p := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · intro heq; subst heq
        unfold cyclicDiff; rw [Nat.mod_eq_of_lt hwlt]
        dsimp [u0]
        by_cases hsum : w + d < p
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : w + d + p - w = d + p := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdp]
        · rw [add_mod_sub_of_ge hwlt hdp hsum]
          have h1 : w + d - p + p - w = d := by omega
          rw [h1, Nat.mod_eq_of_lt hdp]
    have hint : (sumListNat (List.range p) (fun u =>
        if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0) : Int) =
        ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) := by
      rw [← sumListInt_ofNat]
      have hpt : ∀ u ∈ List.range p,
          ((if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0 : Nat) : Int) =
          if u = u0 then ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) else 0 := by
        intro u hu
        have hult := List.mem_range.mp hu
        by_cases heq : u = u0
        · subst heq
          have hcd : cyclicDiff p u0 w = d := (hcd_iff u0 hult).mpr rfl
          simp [hcd]
        · have hne : cyclicDiff p u w ≠ d := fun h => heq ((hcd_iff u hult).mp h)
          simp [heq, hne]
      rw [sumListInt_congr hpt]
      exact sumListInt_single (List.range p) u0 _ (List.mem_range.mpr hu0_lt) List.nodup_range
    dsimp only [u0] at hint
    omega
  rw [hcollapse]
  -- Step 2: Biject `w ∈ [0, p)` with `h ∈ [0, p)` such that `w ↦ (1 + d · w⁻¹) % p` (for `w ≠ 0, w ≠ p - d`)!
  -- Notice `((w + d) % p * H.inv w) % p = (1 + d * H.inv w) % p` for `0 < w < p`!
  have hint2 : (sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) : Int) =
      (sumRangeNat p (fun h => if H.mem h && decide (h ≠ 1) then 1 else 0) : Int) := by
    unfold sumRangeNat
    rw [← sumListInt_ofNat, ← sumListInt_ofNat]
    -- Map `w = 0 ↦ 1`, `w > 0 ↦ (1 + d * H.inv w) % p`!
    -- Inverse: `h = 1 ↦ 0`, `h ≠ 1 ↦ (d * H.inv ((h + p - 1) % p)) % p`!
    let fwd (w : Nat) : Nat := if w = 0 then 1 else (1 + d * H.inv w) % p
    let bwd (h : Nat) : Nat := if h = 1 then 0 else (d * H.inv ((h + p - 1) % p)) % p
    have hmul_inv_comm : ∀ x, 0 < x → x < p → (H.inv x * x) % p = 1 := fun x hx0 hxp => by
      rw [Nat.mul_comm]; exact H.inv_mul x hx0 hxp
    have hinv_inv : ∀ x, 0 < x → x < p → H.inv (H.inv x) = x := by
      intro x hx0 hxp
      have hi := H.inv_lt x hx0 hxp
      have h1 : (H.inv (H.inv x) * (H.inv x * x)) % p = H.inv (H.inv x) := by
        rw [Nat.mul_mod, hmul_inv_comm x hx0 hxp, Nat.mul_one, Nat.mod_mod,
            Nat.mod_eq_of_lt (H.inv_lt _ hi.1 hi.2).2]
      have h2 : (H.inv (H.inv x) * (H.inv x * x)) % p = x := by
        rw [← Nat.mul_assoc, Nat.mul_mod, hmul_inv_comm _ hi.1 hi.2, Nat.one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt hxp]
      omega
    have hinv_mul_mod : ∀ a b, 0 < a → a < p → 0 < b → b < p →
        H.inv ((a * b) % p) = (H.inv a * H.inv b) % p := by
      intro a b ha0 hap hb0 hbp
      have hab0 := H.mul_ne_zero ha0 hap hb0 hbp
      have habp := Nat.mod_lt (a * b) hp0
      have hia := H.inv_lt a ha0 hap
      have hib := H.inv_lt b hb0 hbp
      have hprod_lt := Nat.mod_lt (H.inv a * H.inv b) hp0
      have h1 : (((a * b) % p) * ((H.inv a * H.inv b) % p)) % p = 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hre : a * b * (H.inv a * H.inv b) = (a * H.inv a) * (b * H.inv b) := by
          calc a * b * (H.inv a * H.inv b)
              = a * (b * (H.inv a * H.inv b)) := Nat.mul_assoc _ _ _
            _ = a * (H.inv a * (b * H.inv b)) := by rw [Nat.mul_left_comm b (H.inv a) (H.inv b)]
            _ = (a * H.inv a) * (b * H.inv b) := (Nat.mul_assoc _ _ _).symm
        rw [hre, Nat.mul_mod, H.inv_mul a ha0 hap, H.inv_mul b hb0 hbp]
        simp [Nat.mod_eq_of_lt (by have := H.hp; omega : 1 < p)]
      have h2 : (H.inv ((a * b) % p) * ((a * b) % p * ((H.inv a * H.inv b) % p))) % p =
          H.inv ((a * b) % p) := by
        rw [Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (H.inv_lt _ hab0 habp).2]
      have h3 : (H.inv ((a * b) % p) * ((a * b) % p * ((H.inv a * H.inv b) % p))) % p =
          (H.inv a * H.inv b) % p := by
        rw [← Nat.mul_assoc, Nat.mul_mod, hmul_inv_comm _ hab0 habp, Nat.one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt hprod_lt]
      omega
    apply sumListInt_bij (List.range p) (List.range p) fwd bwd
    · exact List.nodup_range
    · exact List.nodup_range
    · intro w _
      dsimp [fwd]; split
      · exact List.mem_range.mpr (by have := H.hp; omega)
      · exact List.mem_range.mpr (Nat.mod_lt _ hp0)
    · intro h _
      dsimp [bwd]; split
      · exact List.mem_range.mpr hp0
      · exact List.mem_range.mpr (Nat.mod_lt _ hp0)
    · intro w hw
      have hwlt := List.mem_range.mp hw
      dsimp [fwd, bwd]
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp only [hw0, ite_false]
        have hwp : 0 < w := by omega
        have hiw := H.inv_lt w hwp hwlt
        have hd_inv_pos : 0 < (d * H.inv w) % p := H.mul_ne_zero hd0 hdp hiw.1 hiw.2
        have hne1 : (1 + d * H.inv w) % p ≠ 1 := by
          intro h1
          have hsub : ((1 + d * H.inv w) % p + (p - 1)) % p = (d * H.inv w) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : 1 + d * H.inv w + (p - 1) = d * H.inv w + p := by omega
            rw [this, Nat.add_mod_right]
          rw [h1] at hsub
          have : (1 + (p - 1)) % p = 0 := by
            have : 1 + (p - 1) = p := by omega
            rw [this, Nat.mod_self]
          rw [this] at hsub; omega
        simp only [hne1, ite_false]
        have hsub1 : ((1 + d * H.inv w) % p + p - 1) % p = (d * H.inv w) % p := by
          have h1 : ((1 + d * H.inv w) % p + (p - 1)) % p = (d * H.inv w) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : 1 + d * H.inv w + (p - 1) = d * H.inv w + p := by omega
            rw [this, Nat.add_mod_right]
          have h2 : (1 + d * H.inv w) % p + p - 1 = (1 + d * H.inv w) % p + (p - 1) := by omega
          rw [h2]; exact h1
        rw [hsub1, hinv_mul_mod d (H.inv w) hd0 hdp hiw.1 hiw.2, hinv_inv w hwp hwlt]
        have h1 : (d * ((H.inv d * w) % p)) % p = (d * (H.inv d * w)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, ← Nat.mul_assoc, Nat.mul_mod, H.inv_mul d hd0 hdp, Nat.one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt hwlt]
    · intro h hh
      have hhlt := List.mem_range.mp hh
      dsimp [fwd, bwd]
      by_cases hh1 : h = 1
      · simp [hh1]
      · simp only [hh1, ite_false]
        have hm1_pos : 0 < (h + p - 1) % p := by
          by_cases h0 : h = 0
          · subst h0; simp only [Nat.zero_add]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have : h + p - 1 = (h - 1) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hm1_lt : (h + p - 1) % p < p := Nat.mod_lt _ hp0
        have hi_hm1 := H.inv_lt _ hm1_pos hm1_lt
        have hne0 : (d * H.inv ((h + p - 1) % p)) % p ≠ 0 := by
          have := H.mul_ne_zero hd0 hdp hi_hm1.1 hi_hm1.2; omega
        simp only [hne0, ite_false]
        rw [hinv_mul_mod d _ hd0 hdp hi_hm1.1 hi_hm1.2, hinv_inv _ hm1_pos hm1_lt]
        have hcancel : (d * ((H.inv d * ((h + p - 1) % p)) % p)) % p = (h + p - 1) % p := by
          have h1 : (d * ((H.inv d * ((h + p - 1) % p)) % p)) % p = (d * (H.inv d * ((h + p - 1) % p))) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1, ← Nat.mul_assoc, Nat.mul_mod, H.inv_mul d hd0 hdp, Nat.one_mul, Nat.mod_mod,
              Nat.mod_eq_of_lt hm1_lt]
        rw [Nat.add_mod, hcancel, ← Nat.add_mod]
        have h3 : 1 + (h + p - 1) = h + p := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hhlt]
    · intro w hw
      have hwlt := List.mem_range.mp hw
      dsimp [fwd]
      by_cases hw0 : w = 0
      · subst hw0; simp [sameCoset]
      · simp only [hw0, ite_false]
        have hwp : 0 < w := by omega
        have hiw := H.inv_lt w hwp hwlt
        have hne1 : (1 + d * H.inv w) % p ≠ 1 := by
          have hd_inv_pos := H.mul_ne_zero hd0 hdp hiw.1 hiw.2
          intro h1
          have hsub : ((1 + d * H.inv w) % p + (p - 1)) % p = (d * H.inv w) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : 1 + d * H.inv w + (p - 1) = d * H.inv w + p := by omega
            rw [this, Nat.add_mod_right]
          rw [h1] at hsub
          have : (1 + (p - 1)) % p = 0 := by
            have : 1 + (p - 1) = p := by omega
            rw [this, Nat.mod_self]
          rw [this] at hsub; omega
        have hmod_eq : ((w + d) % p * H.inv w) % p = (1 + d * H.inv w) % p := by
          calc ((w + d) % p * H.inv w) % p
              = ((w + d) * H.inv w) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (w * H.inv w + d * H.inv w) % p := by rw [Nat.add_mul]
            _ = ((w * H.inv w) % p + (d * H.inv w) % p) % p := Nat.add_mod _ _ _
            _ = (1 + (d * H.inv w) % p) % p := by rw [H.inv_mul w hwp hwlt]
            _ = (1 % p + (d * H.inv w) % p % p) % p := Nat.add_mod _ _ _
            _ = (1 % p + (d * H.inv w) % p) % p := by rw [Nat.mod_mod]
            _ = (1 + d * H.inv w) % p := (Nat.add_mod 1 (d * H.inv w) p).symm
        by_cases hwd0 : (w + d) % p = 0
        · -- Then `(1 + d * H.inv w) % p = 0`, so `H.mem 0 = false` on RHS and `0 < (w+d)%p` is false on LHS!
          have hz : (1 + d * H.inv w) % p = 0 := by rw [← hmod_eq, hwd0, Nat.zero_mul, Nat.zero_mod]
          simp [sameCoset, hwd0, hz, H.zero_not_mem]
        · have hwd_pos : 0 < (w + d) % p := by omega
          simp [sameCoset, hwp, hwd_pos, hne1, hmod_eq]
  -- Step 3: `∑_{h < p} (H.mem h ∧ h ≠ 1) = H.card - 1` since `H.mem 1 = true`!
  have hcard_minus1 :
      sumRangeNat p (fun h => if H.mem h && decide (h ≠ 1) then 1 else 0) + 1 = H.card := by
    unfold PrimeMultSubgroup.card cardMod sumRangeNat
    have hint3 :
        (sumListNat (List.range p) (fun h => if H.mem h && decide (h ≠ 1) then 1 else 0) : Int) + 1 =
        (sumListNat (List.range p) (fun h => if H.mem h then 1 else 0) : Int) := by
      rw [← sumListInt_ofNat, ← sumListInt_ofNat]
      have h1 : (1 : Int) = sumListInt (List.range p) (fun h => if h = 1 then (1 : Int) else 0) :=
        (sumListInt_single (List.range p) 1 1 (List.mem_range.mpr (by have := H.hp; omega)) List.nodup_range).symm
      rw [h1, ← sumListInt_add]
      apply sumListInt_congr; intro h _
      by_cases hh1 : h = 1
      · subst hh1; simp [H.one_mem]
      · cases H.mem h <;> simp [hh1]
    omega
  omega

/-- **Universal All-Prime, All-Subgroup Pure-Integer Bose–Mesner Energy Bound (Zero Complex Numbers!):**
    Let `H ≤ 𝔽_p^×` be ANY symmetric multiplicative subgroup (`-1 ∈ H`, e.g. squares for `p ≡ 1 (mod 4)`,
    cubes for all `p ≡ 1 (mod 3)`, `k`-th powers for any odd `k` or `2k ∣ p - 1`).
    For EVERY zero-mean integer vector `v : Nat → Int` (`∑_{x < p} v x = 0`),
    defining `(M_H v)(x) := ∑_{y < p, x - y ∈ H} v(y)`, we have the **exact pure-integer spectral norm bound**:
    `∑_{x < p} (M_H v)(x)² ≤ (p - |H|) · ∑_{x < p} v(x)²`! -/
theorem bose_mesner_subgroup_energy_bound {p : Nat} (H : PrimeMultSubgroup p)
    (v : Nat → Int) (hmean : sumRangeInt p v = 0) :
    sumRangeInt p (fun x =>
      (sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)) *
      (sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0))) ≤
    ((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x) := by
  have hp0 : 0 < p := by have := H.hp; omega
  have hH_le : H.card ≤ p := by
    unfold PrimeMultSubgroup.card cardMod sumRangeNat
    have hle : sumListNat (List.range p) (fun x => if H.mem x then 1 else 0) ≤
        sumListNat (List.range p) (fun _ => 1) :=
      sumListNat_le (fun x _ => by cases H.mem x <;> simp)
    rw [sumListNat_const, List.length_range, Nat.mul_one] at hle
    exact hle
  -- Consider the full coset-averaged energy over ALL `c ∈ 𝔽_p^×`:
  -- `S := ∑_{c = 1}^{p-1} ∑_{x < p} (∑_{y < p, x - y ∈ c H} v(y))²`!
  -- 1. Notice every `c ∈ H` gives the EXACT SAME operator `M_{cH} = M_H`, so `S ≥ |H| · ‖M_H v‖²`!
  -- 2. On the other hand, expanding `S`:
  --    `S = ∑_{y, z < p} v(y) v(z) · ∑_{c=1}^{p-1} ∑_{x < p} 1_{x-y ∈ cH} 1_{x-z ∈ cH}`
  --    For a fixed pair `(y, z)`:
  --    Let `u = x - y`, `w = x - z` (so `u - w = z - y = d`!).
  --    For each nonzero `u, w`, how many `c ∈ 𝔽_p^×` satisfy `u ∈ cH ∧ w ∈ cH`?
  --    EXACTLY `|H|` if `sameCoset H u w = true`, else `0`!!
  --    - When `y = z` (`d = 0`): `u = w` runs over all `p - 1` nonzero values, giving `(p - 1) · |H|`!
  --    - When `y ≠ z` (`d ≠ 0`): by `sameCoset_diff_count_eq`, there are `|H| - 1` pairs `(u, w)`,
  --      giving `(|H| - 1) · |H|`!!
  --    THEREFORE `S = |H| · ((p - 1) ∑ v(y)² + (|H| - 1) ∑_{y ≠ z} v(y) v(z))`
  --              `= |H| · ((p - |H|) ∑ v(y)² + (|H| - 1) (∑ v(y))²) = |H| · (p - |H|) · ‖v‖²`!!
  -- Dividing by `|H| ≥ 1` immediately yields `‖M_H v‖² ≤ (p - |H|) · ‖v‖²`!!
  let M_coset (c x : Nat) : Int :=
    sumRangeInt p (fun y => if sameCoset H (cyclicDiff p x y) c then v y else 0)
  have hH_pos : 0 < H.card := by
    unfold PrimeMultSubgroup.card cardMod sumRangeNat
    have h1 : 1 ≤ sumListNat (List.range p) (fun x => if H.mem x then 1 else 0) := by
      have haux : ∀ (l : List Nat), 1 ∈ l → 1 ≤ sumListNat l (fun x => if H.mem x then 1 else 0) := by
        intro l hm; induction l with
        | nil => cases hm
        | cons a rest ih =>
          simp only [sumListNat]
          cases hm with
          | head => simp [H.one_mem]
          | tail _ h' => have := ih h'; omega
      exact haux (List.range p) (List.mem_range.mpr (by have := H.hp; omega))
    exact h1
  -- Step A: For every `c < p` with `H.mem c = true`, `M_coset c x = M_H x`!
  have hcoset_eq_H : ∀ c < p, H.mem c = true → ∀ x < p,
      M_coset c x = sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0) := by
    intro c hc hHc x _
    have hc0 : 0 < c := by
      by_cases h0 : c = 0
      · subst h0; rw [H.zero_not_mem] at hHc; cases hHc
      · omega
    unfold M_coset sumRangeInt
    apply sumListInt_congr; intro y _
    have hiff : sameCoset H (cyclicDiff p x y) c = H.mem (cyclicDiff p x y) := by
      let d := cyclicDiff p x y
      change sameCoset H d c = H.mem d
      have hdlt : d < p := Nat.mod_lt _ hp0
      unfold sameCoset
      by_cases hd0 : d = 0
      · simp [hd0, H.zero_not_mem]
      · have hdp : 0 < d := by omega
        simp only [hdp, hc0, decide_true, Bool.true_and]
        have hi_c := H.inv_lt c hc0 hc
        have hH_invc : H.mem (H.inv c) = true := H.inv_closed c hc0 hc hHc
        cases hHd : H.mem d with
        | true => exact H.mul_closed d (H.inv c) hdlt hi_c.2 hHd hH_invc
        | false =>
          cases hprod : H.mem ((d * H.inv c) % p) with
          | false => rfl
          | true =>
            have hback := H.mul_closed ((d * H.inv c) % p) c (Nat.mod_lt _ hp0) hc hprod hHc
            have hcancel : ((d * H.inv c) % p * c) % p = d := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
                  Nat.mul_comm (H.inv c) c, Nat.mul_mod, H.inv_mul c hc0 hc, Nat.mul_one,
                  Nat.mod_mod, Nat.mod_eq_of_lt hdlt]
            rw [hcancel, hHd] at hback; cases hback
    rw [hiff]
  -- Step B: Lower bound `|H| · ‖M_H v‖² ≤ ∑_{c < p} ‖M_coset c v‖²`!
  let normMH : Int := sumRangeInt p (fun x =>
    (sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)) *
    (sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)))
  let S_tot : Int := sumRangeInt p (fun c => sumRangeInt p (fun x => M_coset c x * M_coset c x))
  have hS_lb : (H.card : Int) * normMH ≤ S_tot := by
    have hcard_int : (H.card : Int) * normMH =
        sumRangeInt p (fun c => if H.mem c then normMH else 0) := by
      unfold PrimeMultSubgroup.card cardMod sumRangeNat sumRangeInt
      rw [← sumListInt_ofNat, ← sumListInt_mul_right]
      apply sumListInt_congr; intro c _; cases H.mem c <;> simp
    rw [hcard_int]
    unfold S_tot sumRangeInt
    apply sumListInt_le; intro c hc
    have hclt := List.mem_range.mp hc
    cases hHc : H.mem c with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply sumListInt_nonneg; intro x _
      exact int_mul_self_nonneg _
    | true =>
      simp only [ite_true]
      have heq : sumListInt (List.range p) (fun x => M_coset c x * M_coset c x) = normMH := by
        dsimp only [normMH]
        unfold sumRangeInt
        apply sumListInt_congr; intro x hx
        rw [hcoset_eq_H c hclt hHc x (List.mem_range.mp hx)]
        rfl
      rw [heq]; exact Int.le_refl _
  -- Step C: For any `u, w < p`, count how many `c < p` satisfy `sameCoset H u c && sameCoset H w c`:
  -- equals `|H|` if `sameCoset H u w = true`, else `0`!
  have hcount_c : ∀ u < p, ∀ w < p,
      sumRangeNat p (fun c => if sameCoset H u c && sameCoset H w c then 1 else 0) =
      if sameCoset H u w then H.card else 0 := by
    intro u hu w hw
    cases hsc : sameCoset H u w with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold sumRangeNat
      have hz : ∀ c ∈ List.range p, (if sameCoset H u c && sameCoset H w c then 1 else 0) = 0 := by
        intro c hc
        have hclt := List.mem_range.mp hc
        cases hboth : (sameCoset H u c && sameCoset H w c) with
        | false => rfl
        | true =>
          exfalso
          have hp := (Bool.and_eq_true _ _).mp hboth
          unfold sameCoset at hp
          have hp1 := (Bool.and_eq_true _ _).mp hp.1
          have hp1a := (Bool.and_eq_true _ _).mp hp1.1
          have hp2 := (Bool.and_eq_true _ _).mp hp.2
          have hp2a := (Bool.and_eq_true _ _).mp hp2.1
          have hu0 : 0 < u := of_decide_eq_true hp1a.1
          have hc0 : 0 < c := of_decide_eq_true hp1a.2
          have hw0 : 0 < w := of_decide_eq_true hp2a.1
          have hH_uc := hp1.2
          have hH_wc := hp2.2
          have hi_c := H.inv_lt c hc0 hclt
          have hwc_pos := H.mul_ne_zero hw0 hw hi_c.1 hi_c.2
          have hH_inv_wc := H.inv_closed _ hwc_pos (Nat.mod_lt _ hp0) hH_wc
          -- `u * w⁻¹ ≡ (u * c⁻¹) * (w * c⁻¹)⁻¹ (mod p)`!
          have hprod_in := H.mul_closed _ _ (Nat.mod_lt _ hp0) (H.inv_lt _ hwc_pos (Nat.mod_lt _ hp0)).2 hH_uc hH_inv_wc
          -- Verify `((u * c⁻¹) % p * inv((w * c⁻¹) % p)) % p = (u * inv w) % p`!
          have hmul_eq : (((u * H.inv c) % p) * H.inv ((w * H.inv c) % p)) % p = (u * H.inv w) % p := by
            -- Multiply both sides by `w` and cancel via `H.inv c`:
            have hcheck : ((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p = u := by
              have hstep : (((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p * H.inv c) % p =
                  (u * H.inv c) % p := by
                calc (((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p * H.inv c) % p
                    = ((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w * H.inv c) % p := by
                      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                  _ = ((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * (w * H.inv c)) % p := by
                      rw [Nat.mul_assoc]
                  _ = (u * H.inv c % p * H.inv (w * H.inv c % p) * (w * H.inv c)) % p := by
                      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                  _ = (u * H.inv c % p * (H.inv (w * H.inv c % p) * (w * H.inv c))) % p := by
                      rw [Nat.mul_assoc]
                  _ = (u * H.inv c % p % p * ((H.inv (w * H.inv c % p) * (w * H.inv c)) % p)) % p :=
                      Nat.mul_mod _ _ _
                  _ = (u * H.inv c % p * ((H.inv (w * H.inv c % p) * (w * H.inv c % p)) % p)) % p := by
                      rw [Nat.mod_mod, Nat.mul_mod (H.inv _),
                          Nat.mod_eq_of_lt (H.inv_lt _ hwc_pos (Nat.mod_lt _ hp0)).2,
                          Nat.mul_mod (H.inv _) (w * H.inv c % p),
                          Nat.mod_eq_of_lt (H.inv_lt _ hwc_pos (Nat.mod_lt _ hp0)).2,
                          Nat.mod_mod]
                  _ = (u * H.inv c % p * 1) % p := by
                      rw [Nat.mul_comm (H.inv _), H.inv_mul _ hwc_pos (Nat.mod_lt _ hp0)]
                  _ = (u * H.inv c) % p := by
                      rw [Nat.mul_one, Nat.mod_mod]
              have hcancel_c := congrArg (fun z => (z * c) % p) hstep
              have hL1 : (((((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p * H.inv c) % p) * c) % p =
                  ((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
                    Nat.mul_comm (H.inv c) c, Nat.mul_mod, H.inv_mul c hc0 hclt,
                    Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
              have hR1 : (((u * H.inv c) % p) * c) % p = u := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
                    Nat.mul_comm (H.inv c) c, Nat.mul_mod, H.inv_mul c hc0 hclt,
                    Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hu]
              rw [hL1, hR1] at hcancel_c; exact hcancel_c
            have hcancel_w := congrArg (fun z => (z * H.inv w) % p) hcheck
            have hL2 : ((((u * H.inv c % p * H.inv (w * H.inv c % p)) % p * w) % p) * H.inv w) % p =
                (u * H.inv c % p * H.inv (w * H.inv c % p)) % p := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
                  Nat.mul_mod, H.inv_mul w hw0 hw, Nat.mul_one, Nat.mod_mod,
                  Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
            rw [hL2] at hcancel_w; exact hcancel_w
          rw [hmul_eq] at hprod_in
          have htrue : sameCoset H u w = true := by
            unfold sameCoset; simp [hu0, hw0, hprod_in]
          rw [hsc] at htrue; cases htrue
      rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero]
    | true =>
      simp only [ite_true]
      -- Since `sameCoset H u w = true`, `sameCoset H u c ∧ sameCoset H w c ↔ sameCoset H u c`,
      -- and `c ↦ (u * H.inv c) % p` bijects `{c : sameCoset H u c}` with `H`!
      unfold sameCoset at hsc
      have hp1 := (Bool.and_eq_true _ _).mp hsc
      have hp1a := (Bool.and_eq_true _ _).mp hp1.1
      have hu0 : 0 < u := of_decide_eq_true hp1a.1
      have hw0 : 0 < w := of_decide_eq_true hp1a.2
      have hH_uw : H.mem ((u * H.inv w) % p) = true := hp1.2
      have hi_u := H.inv_lt u hu0 hu
      have hi_w := H.inv_lt w hw0 hw
      have hwu_pos := H.mul_ne_zero hu0 hu hi_w.1 hi_w.2
      have hH_wu : H.mem ((w * H.inv u) % p) = true := by
        have hinv_uw := H.inv_closed _ hwu_pos (Nat.mod_lt _ hp0) hH_uw
        have heq : H.inv ((u * H.inv w) % p) = (w * H.inv u) % p := by
          have h1 : (((u * H.inv w) % p) * ((w * H.inv u) % p)) % p = 1 := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
            have hre : u * H.inv w * (w * H.inv u) = (u * H.inv u) * (w * H.inv w) := by
              calc u * H.inv w * (w * H.inv u)
                  = u * (H.inv w * (w * H.inv u)) := Nat.mul_assoc _ _ _
                _ = u * ((H.inv w * w) * H.inv u) := by rw [← Nat.mul_assoc (H.inv w) w (H.inv u)]
                _ = u * ((w * H.inv w) * H.inv u) := by rw [Nat.mul_comm (H.inv w) w]
                _ = u * (H.inv u * (w * H.inv w)) := by rw [Nat.mul_comm (w * H.inv w) (H.inv u)]
                _ = (u * H.inv u) * (w * H.inv w) := (Nat.mul_assoc _ _ _).symm
            rw [hre, Nat.mul_mod, H.inv_mul u hu0 hu, H.inv_mul w hw0 hw]
            simp [Nat.mod_eq_of_lt (by have := H.hp; omega : 1 < p)]
          have h2 : (H.inv ((u * H.inv w) % p) * ((u * H.inv w) % p * ((w * H.inv u) % p))) % p =
              H.inv ((u * H.inv w) % p) := by
            rw [Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod,
                Nat.mod_eq_of_lt (H.inv_lt _ hwu_pos (Nat.mod_lt _ hp0)).2]
          have h3 : (H.inv ((u * H.inv w) % p) * ((u * H.inv w) % p * ((w * H.inv u) % p))) % p =
              (w * H.inv u) % p := by
            rw [← Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm (H.inv _),
                H.inv_mul _ hwu_pos (Nat.mod_lt _ hp0), Nat.one_mul, Nat.mod_mod,
                Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
          omega
        rw [← heq]; exact hinv_uw
      have hsimp : ∀ c < p, (sameCoset H u c && sameCoset H w c) = sameCoset H u c := by
        intro c hc
        cases huc : sameCoset H u c with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          unfold sameCoset at huc ⊢
          have h1 := (Bool.and_eq_true _ _).mp huc
          have h1a := (Bool.and_eq_true _ _).mp h1.1
          have hc0 : 0 < c := of_decide_eq_true h1a.2
          have hprod := H.mul_closed _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hH_wu h1.2
          have hmul : (((w * H.inv u) % p) * ((u * H.inv c) % p)) % p = (w * H.inv c) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
            have hre : w * H.inv u * (u * H.inv c) = w * ((u * H.inv u) * H.inv c) := by
              calc w * H.inv u * (u * H.inv c)
                  = w * (H.inv u * (u * H.inv c)) := Nat.mul_assoc _ _ _
                _ = w * ((H.inv u * u) * H.inv c) := by rw [← Nat.mul_assoc (H.inv u)]
                _ = w * ((u * H.inv u) * H.inv c) := by rw [Nat.mul_comm (H.inv u) u]
            rw [hre, Nat.mul_mod w, Nat.mul_mod (u * H.inv u), H.inv_mul u hu0 hu,
                Nat.one_mul, Nat.mod_mod, ← Nat.mul_mod]
          rw [hmul] at hprod
          simp [hw0, hc0, hprod]
      -- Biject `c ∈ [0, p)` with `h ∈ [0, p)` via `c ↦ (u * H.inv c) % p` (with `0 ↦ 0`),
      -- inverse `h ↦ (u * H.inv h) % p` (with `0 ↦ 0`)!
      have hint : (sumRangeNat p (fun c => if sameCoset H u c && sameCoset H w c then 1 else 0) : Int) =
          (H.card : Int) := by
        unfold PrimeMultSubgroup.card cardMod sumRangeNat
        rw [← sumListInt_ofNat, ← sumListInt_ofNat]
        let f (c : Nat) : Nat := if c = 0 then 0 else (u * H.inv c) % p
        have hfinv : ∀ x < p, f (f x) = x := by
          intro x hx
          dsimp [f]
          by_cases hx0 : x = 0
          · simp [hx0]
          · simp only [hx0, ite_false]
            have hxp : 0 < x := by omega
            have hix := H.inv_lt x hxp hx
            have hne0 : (u * H.inv x) % p ≠ 0 := by
              have := H.mul_ne_zero hu0 hu hix.1 hix.2; omega
            simp only [hne0, ite_false]
            have hpos := H.mul_ne_zero hu0 hu hix.1 hix.2
            have h1 : (((u * H.inv x) % p) * ((x * H.inv u) % p)) % p = 1 := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
              have hre : u * H.inv x * (x * H.inv u) = (u * H.inv u) * (x * H.inv x) := by
                calc u * H.inv x * (x * H.inv u)
                    = u * (H.inv x * (x * H.inv u)) := Nat.mul_assoc _ _ _
                  _ = u * ((H.inv x * x) * H.inv u) := by rw [← Nat.mul_assoc (H.inv x)]
                  _ = u * ((x * H.inv x) * H.inv u) := by rw [Nat.mul_comm (H.inv x) x]
                  _ = u * (H.inv u * (x * H.inv x)) := by rw [Nat.mul_comm (x * H.inv x)]
                  _ = (u * H.inv u) * (x * H.inv x) := (Nat.mul_assoc _ _ _).symm
              rw [hre, Nat.mul_mod, H.inv_mul u hu0 hu, H.inv_mul x hxp hx]
              simp [Nat.mod_eq_of_lt (by have := H.hp; omega : 1 < p)]
            have hinv_eq : H.inv ((u * H.inv x) % p) = (x * H.inv u) % p := by
              have h2 : (H.inv ((u * H.inv x) % p) * ((u * H.inv x) % p * ((x * H.inv u) % p))) % p =
                  H.inv ((u * H.inv x) % p) := by
                rw [Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod,
                    Nat.mod_eq_of_lt (H.inv_lt _ hpos (Nat.mod_lt _ hp0)).2]
              have h3 : (H.inv ((u * H.inv x) % p) * ((u * H.inv x) % p * ((x * H.inv u) % p))) % p =
                  (x * H.inv u) % p := by
                rw [← Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm (H.inv _),
                    H.inv_mul _ hpos (Nat.mod_lt _ hp0), Nat.one_mul, Nat.mod_mod,
                    Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
              omega
            rw [hinv_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            have hre2 : u * (x * H.inv u) = (u * H.inv u) * x := by
              calc u * (x * H.inv u) = u * (H.inv u * x) := by rw [Nat.mul_comm x (H.inv u)]
                _ = (u * H.inv u) * x := (Nat.mul_assoc u (H.inv u) x).symm
            rw [hre2, Nat.mul_mod, H.inv_mul u hu0 hu, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
        apply sumListInt_bij (List.range p) (List.range p) f f
        · exact List.nodup_range
        · exact List.nodup_range
        · intro c _
          dsimp [f]; split
          · exact List.mem_range.mpr hp0
          · exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro h _
          dsimp [f]; split
          · exact List.mem_range.mpr hp0
          · exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro c hc; exact hfinv c (List.mem_range.mp hc)
        · intro h hh; exact hfinv h (List.mem_range.mp hh)
        · intro c hc
          have hclt := List.mem_range.mp hc
          rw [hsimp c hclt]
          dsimp [f]
          by_cases hc0 : c = 0
          · subst hc0; simp [sameCoset, H.zero_not_mem]
          · simp [sameCoset, hu0, hc0, Nat.pos_of_ne_zero hc0]
      omega
  -- Step D: Exact evaluation `S_tot = |H| · (p - |H|) · ∑ v(y)²`!
  have hS_exact : S_tot = (H.card : Int) * ((p - H.card : Nat) : Int) * sumRangeInt p (fun y => v y * v y) := by
    -- Expand `S_tot = ∑_{y, z < p} v(y) v(z) · K(y, z)` where
    -- `K(y, z) := ∑_{x < p} ∑_{c < p} 1_{sameCoset H (x-y) c ∧ sameCoset H (x-z) c}`!
    let K (y z : Nat) : Int :=
      sumRangeInt p (fun x =>
        (sumRangeNat p (fun c => if sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c then 1 else 0) : Int))
    have hS_K : S_tot = sumRangeInt p (fun y => sumRangeInt p (fun z => v y * v z * K y z)) := by
      unfold S_tot M_coset K sumRangeInt
      -- First expand `M_coset c x * M_coset c x` into `∑_y ∑_z`
      have hexp1 : ∀ c ∈ List.range p, ∀ x ∈ List.range p,
          (sumListInt (List.range p) (fun y => if sameCoset H (cyclicDiff p x y) c then v y else 0)) *
          (sumListInt (List.range p) (fun z => if sameCoset H (cyclicDiff p x z) c then v z else 0)) =
          sumListInt (List.range p) (fun y => sumListInt (List.range p) (fun z =>
            v y * v z * (if sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c then 1 else 0))) := by
        intro c _ x _
        rw [← sumListInt_mul_right]
        apply sumListInt_congr; intro y _
        rw [← sumListInt_mul_left]
        apply sumListInt_congr; intro z _
        cases sameCoset H (cyclicDiff p x y) c <;> cases sameCoset H (cyclicDiff p x z) c <;> simp
      rw [sumListInt_congr (fun c hc => sumListInt_congr (fun x hx => hexp1 c hc x hx))]
      -- Swap `c` and `x`, then swap `(x, c)` inside `(y, z)`!
      rw [sumListInt_swap]
      have hswap_x : ∀ x ∈ List.range p,
          sumListInt (List.range p) (fun c => sumListInt (List.range p) (fun y => sumListInt (List.range p) (fun z =>
            v y * v z * (if sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c then 1 else 0)))) =
          sumListInt (List.range p) (fun y => sumListInt (List.range p) (fun z =>
            v y * v z * ((sumRangeNat p (fun c =>
              if sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c then 1 else 0) : Nat) : Int))) := by
        intro x _
        rw [sumListInt_swap]
        apply sumListInt_congr; intro y _
        rw [sumListInt_swap]
        apply sumListInt_congr; intro z _
        rw [sumListInt_mul_left]
        congr 1
        unfold sumRangeNat
        rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro c _
        cases (sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c) <;> rfl
      rw [sumListInt_congr hswap_x, sumListInt_swap]
      apply sumListInt_congr; intro y _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro z _
      rw [sumListInt_mul_left]
    -- Now evaluate `K y z` exactly:
    -- `K y y = (p - 1) * |H|`, and for `y ≠ z`, `K y z = (|H| - 1) * |H|`!
    have hK_eval : ∀ y < p, ∀ z < p,
        K y z = if y = z then ((p - 1 : Nat) : Int) * (H.card : Int)
                else ((H.card - 1 : Nat) : Int) * (H.card : Int) := by
      intro y hy z hz
      unfold K sumRangeInt
      have hstep1 : ∀ x ∈ List.range p,
          ((sumRangeNat p (fun c => if sameCoset H (cyclicDiff p x y) c && sameCoset H (cyclicDiff p x z) c then 1 else 0) : Nat) : Int) =
          (if sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) then (H.card : Int) else 0) := by
        intro x _
        rw [hcount_c (cyclicDiff p x y) (Nat.mod_lt _ hp0) (cyclicDiff p x z) (Nat.mod_lt _ hp0)]
        cases sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) <;> simp
      rw [sumListInt_congr hstep1]
      have hfac : sumListInt (List.range p) (fun x =>
          if sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) then (H.card : Int) else 0) =
          ((sumRangeNat p (fun x =>
            if sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) then 1 else 0) : Nat) : Int) * (H.card : Int) := by
        unfold sumRangeNat
        rw [← sumListInt_ofNat, ← sumListInt_mul_right]
        apply sumListInt_congr; intro x _
        cases sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) <;> simp
      rw [hfac]
      by_cases hyz : y = z
      · subst hyz
        simp only [ite_true]
        congr 1
        -- For `y = z`, `sameCoset H (x - y) (x - y)` holds iff `x ≠ y`, giving `p - 1`!
        have hcnt : sumRangeNat p (fun x => if sameCoset H (cyclicDiff p x y) (cyclicDiff p x y) then 1 else 0) + 1 = p := by
          unfold sumRangeNat
          have hint : (sumListNat (List.range p) (fun x =>
              if sameCoset H (cyclicDiff p x y) (cyclicDiff p x y) then 1 else 0) : Int) + 1 = (p : Int) := by
            rw [← sumListInt_ofNat]
            have h1 : (1 : Int) = sumListInt (List.range p) (fun x => if x = y then 1 else 0) :=
              (sumListInt_single (List.range p) y 1 (List.mem_range.mpr hy) List.nodup_range).symm
            rw [h1, ← sumListInt_add]
            have hall1 : ∀ x ∈ List.range p,
                ((if sameCoset H (cyclicDiff p x y) (cyclicDiff p x y) then 1 else 0 : Nat) : Int) +
                (if x = y then 1 else 0) = 1 := by
              intro x hx
              have hxlt := List.mem_range.mp hx
              by_cases hxy : x = y
              · subst hxy; simp [cyclicDiff_self p x hp0 hxlt, sameCoset]
              · have hne0 := cyclicDiff_ne_zero hxlt hy hxy
                have hpos : 0 < cyclicDiff p x y := Nat.pos_of_ne_zero hne0
                have hself : sameCoset H (cyclicDiff p x y) (cyclicDiff p x y) = true := by
                  unfold sameCoset
                  rw [H.inv_mul _ hpos (Nat.mod_lt _ hp0)]
                  simp [hpos, H.one_mem]
                simp [hxy, hself]
            rw [sumListInt_congr hall1, sumListInt_const, List.length_range]; omega
          omega
        omega
      · simp only [hyz, ite_false]
        congr 1
        -- Reindex `x ↦ u = cyclicDiff p x y`; then `cyclicDiff p x z = cyclicDiff p u d` where `d = cyclicDiff p z y ≠ 0`!
        let d := cyclicDiff p z y
        have hd0 : 0 < d := Nat.pos_of_ne_zero (cyclicDiff_ne_zero hz hy (fun h => hyz h.symm))
        have hdp : d < p := Nat.mod_lt _ hp0
        -- Actually even cleaner: `u - w = (x - y) - (x - z) = z - y = d`!
        have hbij : sumRangeNat p (fun x => if sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) then 1 else 0) =
            sumRangeNat p (fun u => sumRangeNat p (fun w =>
              if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0)) := by
          -- Collapse RHS by `u = (w + d) % p`, then biject `x ↦ w = cyclicDiff p x z`!
          have hcol : sumRangeNat p (fun u => sumRangeNat p (fun w =>
              if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0)) =
              sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) := by
            unfold sumRangeNat
            rw [sumListNat_swap]
            apply sumListNat_congr; intro w hw
            have hwlt := List.mem_range.mp hw
            let u0 := (w + d) % p
            have hu0_lt : u0 < p := Nat.mod_lt _ hp0
            have hcd_iff : ∀ u < p, cyclicDiff p u w = d ↔ u = u0 := by
              intro u hu
              constructor
              · intro hcd
                unfold cyclicDiff at hcd; rw [Nat.mod_eq_of_lt hwlt] at hcd
                dsimp [u0]; rw [← hcd]
                have h1 : (w + (u + p - w) % p) % p = (w + (u + p - w)) % p := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have h2 : w + (u + p - w) = u + p := by omega
                rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
              · intro heq; subst heq
                unfold cyclicDiff; rw [Nat.mod_eq_of_lt hwlt]
                dsimp [u0]
                by_cases hsum : w + d < p
                · rw [Nat.mod_eq_of_lt hsum]
                  have h1 : w + d + p - w = d + p := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdp]
                · rw [add_mod_sub_of_ge hwlt hdp hsum]
                  have h1 : w + d - p + p - w = d := by omega
                  rw [h1, Nat.mod_eq_of_lt hdp]
            have hint : (sumListNat (List.range p) (fun u =>
                if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0) : Int) =
                ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) := by
              rw [← sumListInt_ofNat]
              have hpt : ∀ u ∈ List.range p,
                  ((if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0 : Nat) : Int) =
                  if u = u0 then ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) else 0 := by
                intro u hu
                have hult := List.mem_range.mp hu
                by_cases heq : u = u0
                · subst heq; simp [(hcd_iff u0 hult).mpr rfl]
                · have hne : cyclicDiff p u w ≠ d := fun h => heq ((hcd_iff u hult).mp h)
                  simp [heq, hne]
              rw [sumListInt_congr hpt]
              exact sumListInt_single (List.range p) u0 _ (List.mem_range.mpr hu0_lt) List.nodup_range
            dsimp only [u0] at hint
            omega
          rw [hcol]
          -- Now biject `x ↦ w = cyclicDiff p x z` (inverse `w ↦ (w + z) % p`)!
          have hint : (sumRangeNat p (fun x => if sameCoset H (cyclicDiff p x y) (cyclicDiff p x z) then 1 else 0) : Int) =
              (sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) : Int) := by
            unfold sumRangeNat
            rw [← sumListInt_ofNat, ← sumListInt_ofNat]
            apply sumListInt_bij (List.range p) (List.range p)
              (fun x => cyclicDiff p x z) (fun w => (w + z) % p)
            · exact List.nodup_range
            · exact List.nodup_range
            · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
            · intro w _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
            · intro x hx
              have hxlt := List.mem_range.mp hx
              unfold cyclicDiff; rw [Nat.mod_eq_of_lt hz]
              have h1 : ((x + p - z) % p + z) % p = (x + p - z + z) % p := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h2 : x + p - z + z = x + p := by omega
              rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
            · intro w hw
              have hwlt := List.mem_range.mp hw
              unfold cyclicDiff; rw [Nat.mod_eq_of_lt hz]
              by_cases hsum : w + z < p
              · rw [Nat.mod_eq_of_lt hsum]
                have h1 : w + z + p - z = w + p := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
              · rw [add_mod_sub_of_ge hwlt hz hsum]
                have h1 : w + z - p + p - z = w := by omega
                rw [h1, Nat.mod_eq_of_lt hwlt]
            · intro x _
              have hxy_eq : cyclicDiff p x y = (cyclicDiff p x z + d) % p := by
                dsimp only [d]
                unfold cyclicDiff
                rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
                have h1 : ((x + p - z) % p + (z + p - y) % p) % p = ((x + p - z) + (z + p - y)) % p := by
                  rw [← Nat.add_mod]
                have h2 : (x + p - z) + (z + p - y) = (x + p - y) + p := by omega
                rw [h1, h2, Nat.add_mod_right]
              rw [hxy_eq]
          omega
        rw [hbij, sameCoset_diff_count_eq H d hd0 hdp]
    -- Substitute `hK_eval` into `hS_K` and use `∑ v = 0`!
    rw [hS_K]
    unfold sumRangeInt
    have hpt_K : ∀ y ∈ List.range p, ∀ z ∈ List.range p,
        v y * v z * K y z =
        ((H.card : Int) * ((p - H.card : Nat) : Int)) * (if z = y then v y * v y else 0) +
        ((H.card : Int) * ((H.card - 1 : Nat) : Int)) * (v y * v z) := by
      intro y hy z hz
      rw [hK_eval y (List.mem_range.mp hy) z (List.mem_range.mp hz)]
      by_cases hyz : y = z
      · subst hyz
        simp only [ite_true]
        have hdiff_nat : (p - H.card : Nat) + (H.card - 1 : Nat) = p - 1 := by omega
        have hdiff_int : ((p - H.card : Nat) : Int) + ((H.card - 1 : Nat) : Int) = ((p - 1 : Nat) : Int) := by
          omega
        calc v y * v y * (((p - 1 : Nat) : Int) * (H.card : Int))
            = v y * v y * ((((p - H.card : Nat) : Int) + ((H.card - 1 : Nat) : Int)) * (H.card : Int)) := by
              rw [hdiff_int]
          _ = ((H.card : Int) * ((p - H.card : Nat) : Int)) * (v y * v y) +
              ((H.card : Int) * ((H.card - 1 : Nat) : Int)) * (v y * v y) := by
              rw [Int.add_mul, Int.mul_add]
              congr 1
              · rw [Int.mul_comm (v y * v y), Int.mul_comm ((p - H.card : Nat) : Int)]
              · rw [Int.mul_comm (v y * v y), Int.mul_comm ((H.card - 1 : Nat) : Int)]
      · have hzy : z ≠ y := fun h => hyz h.symm
        simp only [hyz, hzy, ite_false, Int.mul_zero, Int.zero_add]
        rw [Int.mul_comm (v y * v z), Int.mul_comm ((H.card - 1 : Nat) : Int)]
    rw [sumListInt_congr (fun y hy => sumListInt_congr (fun z hz => hpt_K y hy z hz))]
    have hrow_eval : ∀ y ∈ List.range p,
        sumListInt (List.range p) (fun z =>
          ((H.card : Int) * ((p - H.card : Nat) : Int)) * (if z = y then v y * v y else 0) +
          ((H.card : Int) * ((H.card - 1 : Nat) : Int)) * (v y * v z)) =
        ((H.card : Int) * ((p - H.card : Nat) : Int)) * (v y * v y) := by
      intro y hy
      rw [sumListInt_add, sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left,
          sumListInt_single (List.range p) y (v y * v y) hy List.nodup_range]
      have hz : sumListInt (List.range p) v = 0 := hmean
      rw [hz]; simp
    rw [sumListInt_congr hrow_eval, sumListInt_mul_left]
  -- Combine `|H| * normMH ≤ S_tot = |H| * (p - |H|) * ‖v‖²` and cancel `|H| > 0`!
  rw [hS_exact] at hS_lb
  by_cases hok : normMH ≤ ((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x)
  · exact hok
  · exfalso
    have hneg : ((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x) - normMH < 0 := by omega
    have hprod_neg : (H.card : Int) * (((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x) - normMH) < 0 :=
      Int.mul_neg_of_pos_of_neg (by omega) hneg
    rw [Int.mul_sub, ← Int.mul_assoc] at hprod_neg
    omega

/-- **THEOREM (Universal All-Prime, All-Subgroup Power-Saving `k`-th Power Sárközy Bound over `𝔽_p`):**
    For EVERY prime `p`, EVERY symmetric multiplicative subgroup `H ≤ 𝔽_p^×` (including all
    quadratic residues for `p ≡ 1 (mod 4)`, all cubic residues for `p ≡ 1 (mod 3)`, and all
    `k`-th power subgroups with `-1 ∈ H`), and EVERY `H`-difference-free subset `A ⊆ 𝔽_p`:
    `|A|² · |H|² ≤ (p - |H|) · (p - |A|)²`!
    Yields unconditional power-saving `|A| ≤ √(k(k-1)p)` across ALL `k`-th powers with
    ZERO complex numbers, ZERO Gauss sums, ZERO Weil bounds, ZERO density increment, and ZERO `Classical.choice`! -/
theorem all_k_power_sarkozy_fp_bound {p : Nat} (H : PrimeMultSubgroup p) (A : Nat → Bool)
    (hfree : IsDiffFreeMod p H.mem A) :
    (cardMod p A) ^ 2 * (H.card) ^ 2 ≤ (p - H.card) * (p - cardMod p A) ^ 2 := by
  have hp0 : 0 < p := by have := H.hp; omega
  have hA_le : cardMod p A ≤ p := by
    unfold cardMod sumRangeNat
    have hle := sumListNat_le (xs := List.range p) (f := fun x => if A x then 1 else 0) (g := fun _ => 1)
      (fun x _ => by cases A x <;> simp)
    rw [sumListNat_const, List.length_range, Nat.mul_one] at hle; exact hle
  by_cases hA0 : cardMod p A = 0
  · simp [hA0]
  · let a : Int := (cardMod p A : Int)
    let v : Nat → Int := fun x => (p : Int) * (if A x then 1 else 0) - a
    have hmean : sumRangeInt p v = 0 := by
      unfold sumRangeInt
      rw [sumListInt_sub, sumListInt_mul_left, sumListInt_const, List.length_range]
      have hcard : sumListInt (List.range p) (fun x => if A x then (1 : Int) else 0) = a := by
        dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro x _; cases A x <;> rfl
      rw [hcard, Int.mul_comm]; omega
    -- Compute `‖v‖² = p * a * (p - a)`!
    have hv_norm : sumRangeInt p (fun x => v x * v x) = (p : Int) * a * ((p : Int) - a) := by
      unfold sumRangeInt
      have hpt : ∀ x ∈ List.range p,
          v x * v x = ((p : Int) * (p : Int) - 2 * (p : Int) * a) * (if A x then (1 : Int) else 0) + a * a := by
        intro x _; dsimp [v]
        cases A x with
        | false => simp [Int.neg_mul_neg]
        | true =>
          simp only [ite_true, Int.mul_one]
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have h2 : 2 * (p : Int) * a = (p : Int) * a + a * (p : Int) := by
            rw [Int.mul_comm a (p : Int), Int.mul_assoc]; omega
          rw [h2]; omega
      rw [sumListInt_congr hpt, sumListInt_add, sumListInt_mul_left, sumListInt_const, List.length_range]
      have hcard : sumListInt (List.range p) (fun x => if A x then (1 : Int) else 0) = a := by
        dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro x _; cases A x <;> rfl
      rw [hcard]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc (p : Int) a (p : Int), Int.mul_comm a (p : Int),
          ← Int.mul_assoc (p : Int) (p : Int) a, Int.mul_assoc (p : Int) a a]
      have h2a : 2 * (p : Int) * a * a = (p : Int) * (a * a) + (p : Int) * (a * a) := by
        rw [Int.mul_assoc (2 * (p : Int)) a a, Int.mul_assoc 2 (p : Int) (a * a)]; omega
      rw [h2a]; omega
    -- Compute `v^T M_H v = - p * a² * |H|` using `hfree`!
    let Mv (x : Nat) : Int := sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)
    have hinner_val : sumRangeInt p (fun x => v x * Mv x) = -(p : Int) * a * a * (H.card : Int) := by
      -- First show `1_A^T M_H 1_A = 0` from `hfree` and `H.zero_not_mem`!
      have hA_zero : sumRangeInt p (fun x => sumRangeInt p (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
          (if H.mem (cyclicDiff p x y) then (1 : Int) else 0))) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro x hx
        apply sumListInt_eq_zero_of_all_zero; intro y hy
        cases hAx : A x with
        | false => simp
        | true =>
          cases hAy : A y with
          | false => simp
          | true =>
            by_cases hxy : x = y
            · subst hxy
              simp [cyclicDiff_self p x hp0 (List.mem_range.mp hx), H.zero_not_mem]
            · simp [hfree x (List.mem_range.mp hx) y (List.mem_range.mp hy) hAx hAy hxy]
      -- Expand `v x * Mv x = ∑_y v x * v y * 1_{x - y ∈ H}` exactly as in `bochner_delsarte_dual_bound`!
      have hHsum : sumRangeInt p (fun d => if H.mem d then (1 : Int) else 0) = (H.card : Int) := by
        dsimp [PrimeMultSubgroup.card, cardMod, sumRangeNat, sumRangeInt]
        rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro d _; cases H.mem d <;> rfl
      have hMv_eq : ∀ x < p,
          Mv x = (p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
            a * (H.card : Int) := by
        intro x hx
        unfold Mv sumRangeInt
        have hpt : ∀ y ∈ List.range p,
            (if H.mem (cyclicDiff p x y) then v y else 0) =
            (p : Int) * (if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
            a * (if H.mem (cyclicDiff p x y) then (1 : Int) else 0) := by
          intro y _; dsimp [v]; cases H.mem (cyclicDiff p x y) <;> simp
        rw [sumListInt_congr hpt, sumListInt_sub, sumListInt_mul_left, sumListInt_mul_left]
        have hrow : sumListInt (List.range p) (fun y => if H.mem (cyclicDiff p x y) then (1 : Int) else 0) =
            (H.card : Int) :=
          (sum_cyclicDiff_row p x hp0 hx (fun d => if H.mem d then (1 : Int) else 0)).trans hHsum
        rw [hrow]
      unfold sumRangeInt
      rw [sumListInt_congr (fun x hx => by rw [hMv_eq x (List.mem_range.mp hx)])]
      have hpt2 : ∀ x ∈ List.range p,
          v x * ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) - a * (H.card : Int)) =
          ((p : Int) * (p : Int)) * sumRangeInt p (fun y =>
            (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
            (if H.mem (cyclicDiff p x y) then (1 : Int) else 0)) -
          ((p : Int) * a) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
          (a * (H.card : Int)) * v x := by
        intro x _
        have h1 : v x * ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) - a * (H.card : Int)) =
            ((p : Int) * (if A x then (1 : Int) else 0) - a) *
              ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) -
            (a * (H.card : Int)) * v x := by
          rw [Int.mul_sub, Int.mul_comm (v x) (a * (H.card : Int))]
        rw [h1, Int.sub_mul]
        congr 1; congr 1
        · have hpull : (p : Int) * (if A x then (1 : Int) else 0) *
              ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) =
              ((p : Int) * (p : Int)) *
              ((if A x then (1 : Int) else 0) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) := by
            cases A x <;> simp [Int.mul_assoc]
          rw [hpull]; congr 1
          unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro y _
          cases A x <;> cases A y <;> cases H.mem (cyclicDiff p x y) <;> simp
        · rw [← Int.mul_assoc, Int.mul_comm a (p : Int)]
      rw [sumListInt_congr hpt2, sumListInt_sub, sumListInt_sub,
          sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left]
      have hzero_term : sumListInt (List.range p) (fun x => sumRangeInt p (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
          (if H.mem (cyclicDiff p x y) then (1 : Int) else 0))) = 0 := hA_zero
      have hmid : sumListInt (List.range p) (fun x => sumRangeInt p (fun y =>
          if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) = a * (H.card : Int) := by
        unfold sumRangeInt
        rw [sumListInt_swap]
        have hc : ∀ y ∈ List.range p,
            sumListInt (List.range p) (fun x => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) =
            (if A y then (1 : Int) else 0) * (H.card : Int) := by
          intro y hy
          have hpt : ∀ x ∈ List.range p,
              (if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) =
              (if A y then (1 : Int) else 0) * (if H.mem (cyclicDiff p x y) then (1 : Int) else 0) := by
            intro x _; cases A y <;> cases H.mem (cyclicDiff p x y) <;> simp
          have hcol : sumListInt (List.range p) (fun x => if H.mem (cyclicDiff p x y) then (1 : Int) else 0) =
              (H.card : Int) :=
            (sum_cyclicDiff_col p y hp0 (List.mem_range.mp hy) (fun d => if H.mem d then (1 : Int) else 0)).trans hHsum
          rw [sumListInt_congr hpt, sumListInt_mul_left, hcol]
        rw [sumListInt_congr hc, sumListInt_mul_right]
        have hcard : sumListInt (List.range p) (fun y => if A y then (1 : Int) else 0) = a := by
          dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
          apply sumListInt_congr; intro y _; cases A y <;> rfl
        rw [hcard]
      have hv0 : sumListInt (List.range p) v = 0 := hmean
      rw [hzero_term, hmid, hv0]
      simp only [Int.mul_zero, Int.zero_sub, Int.sub_zero]
      rw [← Int.neg_mul, ← Int.neg_mul, ← Int.mul_assoc]
    -- Apply Cauchy–Schwarz: `(v^T M_H v)² ≤ ‖v‖² · ‖M_H v‖² ≤ (p - |H|) · ‖v‖⁴`!
    have hCS := cauchy_schwarz_int (List.range p) v Mv
    have hBM := bose_mesner_subgroup_energy_bound H v hmean
    have hvn_nn : 0 ≤ sumRangeInt p (fun x => v x * v x) :=
      sumListInt_nonneg (fun x _ => int_mul_self_nonneg _)
    have hchain : (sumRangeInt p (fun x => v x * Mv x)) ^ 2 ≤
        ((p - H.card : Nat) : Int) * (sumRangeInt p (fun x => v x * v x)) *
          (sumRangeInt p (fun x => v x * v x)) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hBM hvn_nn
      have h2 : sumRangeInt p (fun x => v x * v x) * (((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x)) =
          ((p - H.card : Nat) : Int) * sumRangeInt p (fun x => v x * v x) * sumRangeInt p (fun x => v x * v x) := by
        rw [Int.mul_left_comm, ← Int.mul_assoc]
      rw [h2] at h1
      exact Int.le_trans hCS h1
    rw [hinner_val, hv_norm] at hchain
    -- Simplify both sides to cancel `p² · a² > 0`!
    have hLHS : (-(p : Int) * a * a * (H.card : Int)) ^ 2 =
        ((p : Int) * (p : Int) * (a * a)) * ((a * a) * ((H.card : Int) * (H.card : Int))) := by
      have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
      rw [hsq]
      have hneg : (-(p : Int) * a * a * (H.card : Int)) * (-(p : Int) * a * a * (H.card : Int)) =
          ((p : Int) * a * a * (H.card : Int)) * ((p : Int) * a * a * (H.card : Int)) := by
        have : -(p : Int) * a * a * (H.card : Int) = -((p : Int) * a * a * (H.card : Int)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
        rw [this, Int.neg_mul_neg]
      rw [hneg]
      -- Pure associative/commutative regrouping
      have heq1 : (p : Int) * a * a * (H.card : Int) = ((p : Int) * a) * (a * (H.card : Int)) := by
        rw [Int.mul_assoc ((p : Int) * a) a (H.card : Int)]
      rw [heq1]
      have h4 : ∀ u w x y : Int, (u * w) * (u * w) = (u * u) * (w * w) := fun u w _ _ => by
        rw [Int.mul_assoc, Int.mul_left_comm w u w, ← Int.mul_assoc]
      rw [h4 ((p : Int) * a) (a * (H.card : Int)) 0 0,
          h4 (p : Int) a 0 0, h4 a (H.card : Int) 0 0]
    have hRHS : ((p - H.card : Nat) : Int) * ((p : Int) * a * ((p : Int) - a)) * ((p : Int) * a * ((p : Int) - a)) =
        ((p : Int) * (p : Int) * (a * a)) * (((p - H.card : Nat) : Int) * (((p : Int) - a) * ((p : Int) - a))) := by
      have h4 : ∀ u w : Int, (u * w) * (u * w) = (u * u) * (w * w) := fun u w => by
        rw [Int.mul_assoc, Int.mul_left_comm w u w, ← Int.mul_assoc]
      rw [Int.mul_assoc, h4 ((p : Int) * a) ((p : Int) - a), h4 (p : Int) a,
          Int.mul_left_comm ((p - H.card : Nat) : Int)]
    rw [hLHS, hRHS] at hchain
    have hfac_pos : (0 : Int) < (p : Int) * (p : Int) * (a * a) :=
      Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by dsimp [a]; omega) (by dsimp [a]; omega))
    have hcancel : (a * a) * ((H.card : Int) * (H.card : Int)) ≤
        ((p - H.card : Nat) : Int) * (((p : Int) - a) * ((p : Int) - a)) := by
      by_cases hle : (a * a) * ((H.card : Int) * (H.card : Int)) ≤
          ((p - H.card : Nat) : Int) * (((p : Int) - a) * ((p : Int) - a))
      · exact hle
      · exfalso
        have hneg : ((p - H.card : Nat) : Int) * (((p : Int) - a) * ((p : Int) - a)) -
            (a * a) * ((H.card : Int) * (H.card : Int)) < 0 := by omega
        have hprod := Int.mul_neg_of_pos_of_neg hfac_pos hneg
        rw [Int.mul_sub] at hprod; omega
    -- Convert cleanly back to `Nat`!
    have hsub_cast : ((p - cardMod p A : Nat) : Int) = (p : Int) - a := by dsimp [a]; omega
    rw [← hsub_cast] at hcancel
    have hpow2 : ∀ n : Nat, ((n ^ 2 : Nat) : Int) = (n : Int) * (n : Int) := fun n => by
      simp [Nat.pow_succ]
    have hnat : ((cardMod p A ^ 2 * H.card ^ 2 : Nat) : Int) ≤
        (((p - H.card) * (p - cardMod p A) ^ 2 : Nat) : Int) := by
      simp only [Int.natCast_mul, hpow2]
      exact hcancel
    omega

/-- Helper: exact shift-collapsed version of `sameCoset_diff_count_eq`. -/
theorem sameCoset_shift_count_eq {p : Nat} (H : PrimeMultSubgroup p) (d : Nat)
    (hd0 : 0 < d) (hdp : d < p) :
    sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) = H.card - 1 := by
  have hp0 : 0 < p := by have := H.hp; omega
  have hcollapse :
      sumRangeNat p (fun u => sumRangeNat p (fun w =>
        if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0)) =
      sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) := by
    unfold sumRangeNat
    rw [sumListNat_swap]
    apply sumListNat_congr; intro w hw
    have hwlt := List.mem_range.mp hw
    let u0 := (w + d) % p
    have hu0_lt : u0 < p := Nat.mod_lt _ hp0
    have hcd_iff : ∀ u < p, cyclicDiff p u w = d ↔ u = u0 := by
      intro u hu
      constructor
      · intro hcd
        unfold cyclicDiff at hcd; rw [Nat.mod_eq_of_lt hwlt] at hcd
        dsimp [u0]; rw [← hcd]
        have h1 : (w + (u + p - w) % p) % p = (w + (u + p - w)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : w + (u + p - w) = u + p := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · intro heq; subst heq
        unfold cyclicDiff; rw [Nat.mod_eq_of_lt hwlt]; dsimp [u0]
        by_cases hsum : w + d < p
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : w + d + p - w = d + p := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdp]
        · rw [add_mod_sub_of_ge hwlt hdp hsum]
          have h1 : w + d - p + p - w = d := by omega
          rw [h1, Nat.mod_eq_of_lt hdp]
    have hint : (sumListNat (List.range p) (fun u =>
        if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0) : Int) =
        ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) := by
      rw [← sumListInt_ofNat]
      have hpt : ∀ u ∈ List.range p,
          ((if sameCoset H u w && decide (cyclicDiff p u w = d) then 1 else 0 : Nat) : Int) =
          if u = u0 then ((if sameCoset H u0 w then 1 else 0 : Nat) : Int) else 0 := by
        intro u hu
        have hult := List.mem_range.mp hu
        by_cases heq : u = u0
        · subst heq; simp [(hcd_iff u0 hult).mpr rfl]
        · have hne : cyclicDiff p u w ≠ d := fun h => heq ((hcd_iff u hult).mp h)
          simp [heq, hne]
      rw [sumListInt_congr hpt]
      exact sumListInt_single (List.range p) u0 _ (List.mem_range.mpr hu0_lt) List.nodup_range
    dsimp only [u0] at hint; omega
  rw [← hcollapse]
  exact sameCoset_diff_count_eq H d hd0 hdp

/-- **Sharp Strongly-Regular Paley–Sárközy Theorem (`|A|² ≤ p` for ALL `p ≡ 1 (mod 4)`):**
    For EVERY prime `p` and EVERY symmetric index-2 multiplicative subgroup `H ≤ 𝔽_p^×`
    (`2 · |H| + 1 = p`, e.g., quadratic residues for every prime `p ≡ 1 (mod 4)`), EVERY
    `H`-difference-free subset `A ⊆ 𝔽_p` satisfies the exact Delsarte–Hoffman / Paley ceiling:
    `|A|² ≤ p`!
    Proved completely in pure integer arithmetic via the exact strongly-regular identity
    `‖(2 M_H + I) v‖² = p · ‖v‖²` on zero-mean `v` (ZERO complex numbers, ZERO Gauss sums,
    ZERO square roots, ZERO `Classical.choice`!). -/
theorem paley_sarkozy_sharp_sqrt_p_bound {p : Nat} (H : PrimeMultSubgroup p)
    (hidx2 : 2 * H.card + 1 = p) (A : Nat → Bool)
    (hfree : IsDiffFreeMod p H.mem A) :
    (cardMod p A) ^ 2 ≤ p := by
  have hp0 : 0 < p := by have := H.hp; omega
  have hH_pos : 0 < H.card := by
    unfold PrimeMultSubgroup.card cardMod sumRangeNat
    have haux : ∀ (l : List Nat), 1 ∈ l → 1 ≤ sumListNat l (fun x => if H.mem x then 1 else 0) := by
      intro l hm; induction l with
      | nil => cases hm
      | cons a rest ih =>
        simp only [sumListNat]
        cases hm with
        | head => simp [H.one_mem]
        | tail _ h' => have := ih h'; omega
    exact haux (List.range p) (List.mem_range.mpr (by have := H.hp; omega))
  have hsymm_iff : ∀ x, 0 < x → x < p → H.mem (p - x) = H.mem x := by
    intro x hx0 hxp
    cases hHx : H.mem x with
    | true => exact H.symm x hx0 hxp hHx
    | false =>
      cases hHneg : H.mem (p - x) with
      | false => rfl
      | true =>
        have hback := H.symm (p - x) (by omega) (by omega) hHneg
        have hpp : p - (p - x) = x := by omega
        rw [hpp, hHx] at hback; cases hback
  have hinv_inv : ∀ x, 0 < x → x < p → H.inv (H.inv x) = x := by
    intro x hx0 hxp
    have hi := H.inv_lt x hx0 hxp
    have hmul_comm : ∀ y, 0 < y → y < p → (H.inv y * y) % p = 1 := fun y hy0 hyp => by
      rw [Nat.mul_comm]; exact H.inv_mul y hy0 hyp
    have h1 : (H.inv (H.inv x) * (H.inv x * x)) % p = H.inv (H.inv x) := by
      rw [Nat.mul_mod, hmul_comm x hx0 hxp, Nat.mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt (H.inv_lt _ hi.1 hi.2).2]
    have h2 : (H.inv (H.inv x) * (H.inv x * x)) % p = x := by
      rw [← Nat.mul_assoc, Nat.mul_mod, hmul_comm _ hi.1 hi.2, Nat.one_mul, Nat.mod_mod,
          Nat.mod_eq_of_lt hxp]
    omega
  have hinv_nonmem : ∀ x, 0 < x → x < p → H.mem x = false → H.mem (H.inv x) = false := by
    intro x hx0 hxp hnf
    cases hi : H.mem (H.inv x) with
    | false => rfl
    | true =>
      have hlt := H.inv_lt x hx0 hxp
      have hb := H.inv_closed _ hlt.1 hlt.2 hi
      rw [hinv_inv x hx0 hxp, hnf] at hb; cases hb
  -- Step 1: Non-residue set `N := {x ∈ (0, p) : H.mem x = false}` has exact size `|H|`.
  let isN (x : Nat) : Bool := decide (0 < x) && !H.mem x
  have hN_card : cardMod p isN = H.card := by
    have hHdef : H.card = sumListNat (List.range p) (fun x => if H.mem x then 1 else 0) := rfl
    unfold cardMod sumRangeNat
    have hint : (1 : Int) + (sumListNat (List.range p) (fun x => if H.mem x then 1 else 0) : Int) +
        (sumListNat (List.range p) (fun x => if isN x then 1 else 0) : Int) = (p : Int) := by
      rw [← sumListInt_ofNat, ← sumListInt_ofNat]
      have h1 : (1 : Int) = sumListInt (List.range p) (fun x => if x = 0 then (1 : Int) else 0) :=
        (sumListInt_single (List.range p) 0 1 (List.mem_range.mpr hp0) List.nodup_range).symm
      rw [h1, ← sumListInt_add, ← sumListInt_add]
      have hall1 : ∀ x ∈ List.range p,
          (if x = 0 then (1 : Int) else 0) + ((if H.mem x then 1 else 0 : Nat) : Int) +
            ((if isN x then 1 else 0 : Nat) : Int) = 1 := by
        intro x _
        by_cases hx0 : x = 0
        · subst hx0; simp [isN, H.zero_not_mem]
        · have hxp : 0 < x := by omega
          cases hHx : H.mem x <;> simp [isN, hx0, hxp, hHx]
      rw [sumListInt_congr hall1, sumListInt_const, List.length_range]; omega
    rw [hHdef] at hidx2 ⊢
    omega
  -- Step 2: Index-2 closure: product of two non-residues lies in `H`!
  have hmul_nonmem : ∀ a b, 0 < a → a < p → 0 < b → b < p →
      H.mem a = false → H.mem b = false → H.mem ((a * b) % p) = true := by
    intro a b ha0 hap hb0 hbp hna hnb
    have ha' := H.inv_lt a ha0 hap
    have hna' := hinv_nonmem a ha0 hap hna
    -- Sum `S1 := ∑_{y < p} [isN y ∧ H.mem ((a * y) % p)] = |H| = S2 := ∑_{y < p} [isN y]`!
    have hS1 : sumRangeNat p (fun y => if isN y && H.mem ((a * y) % p) then 1 else 0) = H.card := by
      unfold PrimeMultSubgroup.card cardMod sumRangeNat
      have hint : (sumListNat (List.range p) (fun y => if isN y && H.mem ((a * y) % p) then 1 else 0) : Int) =
          (sumListNat (List.range p) (fun x => if H.mem x then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat]
        apply sumListInt_bij (List.range p) (List.range p)
          (fun y => (a * y) % p) (fun x => (H.inv a * x) % p)
        · exact List.nodup_range
        · exact List.nodup_range
        · intro y _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro y hy
          have hylt := List.mem_range.mp hy
          rw [Nat.mul_comm (H.inv a)]; exact H.mul_inv_cancel ha0 hap hylt
        · intro x hx
          have hxlt := List.mem_range.mp hx
          rw [Nat.mul_comm a]; exact H.inv_mul_cancel ha0 hap hxlt
        · intro y hy
          have hylt := List.mem_range.mp hy
          cases hHay : H.mem ((a * y) % p) with
          | false => simp
          | true =>
            have hy0 : 0 < y := by
              by_cases hz : y = 0
              · subst hz; rw [Nat.mul_zero, Nat.zero_mod, H.zero_not_mem] at hHay; cases hHay
              · omega
            have hny : H.mem y = false := by
              cases hHy : H.mem y with
              | false => rfl
              | true =>
                have hiy := H.inv_closed y hy0 hylt hHy
                have hp_in := H.mul_closed _ _ (Nat.mod_lt _ hp0) (H.inv_lt y hy0 hylt).2 hHay hiy
                have hcan : ((a * y) % p * H.inv y) % p = a := by
                  rw [Nat.mul_comm a y]; exact H.mul_inv_cancel hy0 hylt hap
                rw [hcan, hna] at hp_in; cases hp_in
            simp [isN, hy0, hny]
      omega
    cases hHab : H.mem ((a * b) % p) with
    | true => rfl
    | false =>
      exfalso
      -- Strict inequality `S1 + 1 ≤ S2 = H.card` contradicting `S1 = H.card`!
      have hlt : sumRangeNat p (fun y => if isN y && H.mem ((a * y) % p) then 1 else 0) + 1 ≤ cardMod p isN := by
        unfold cardMod sumRangeNat
        have hint : (sumListNat (List.range p) (fun y => if isN y && H.mem ((a * y) % p) then 1 else 0) : Int) + 1 ≤
            (sumListNat (List.range p) (fun y => if isN y then 1 else 0) : Int) := by
          rw [← sumListInt_ofNat, ← sumListInt_ofNat]
          have h1 : (1 : Int) = sumListInt (List.range p) (fun y => if y = b then 1 else 0) :=
            (sumListInt_single (List.range p) b 1 (List.mem_range.mpr hbp) List.nodup_range).symm
          rw [h1, ← sumListInt_add]
          apply sumListInt_le; intro y _
          by_cases hyb : y = b
          · subst hyb; simp [isN, hb0, hnb, hHab]
          · cases isN y <;> cases H.mem ((a * y) % p) <;> simp [hyb]
        omega
      omega
  -- Step 3: Exact strongly-regular intersection formula `2 * C_H(d)` for every `0 < d < p`!
  let C_H (d : Nat) : Nat := sumRangeNat p (fun w => if H.mem w && H.mem ((w + d) % p) then 1 else 0)
  have hCH_exact : ∀ d, 0 < d → d < p →
      2 * (C_H d : Int) = (H.card : Int) - 2 * (if H.mem d then (1 : Int) else 0) := by
    intro d hd0 hdp
    let C_N : Nat := sumRangeNat p (fun w => if isN w && isN ((w + d) % p) then 1 else 0)
    let M_HN : Nat := sumRangeNat p (fun w => if H.mem w && isN ((w + d) % p) then 1 else 0)
    let M_NH : Nat := sumRangeNat p (fun w => if isN w && H.mem ((w + d) % p) then 1 else 0)
    -- (a) `C_H d + C_N = H.card - 1` via `sameCoset_shift_count_eq`!
    have hsum_CN : C_H d + C_N = H.card - 1 := by
      have heq : C_H d + C_N = sumRangeNat p (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) := by
        dsimp only [C_H, C_N]; unfold sumRangeNat
        have hint : (sumListNat (List.range p) (fun w => if H.mem w && H.mem ((w + d) % p) then 1 else 0) : Int) +
            (sumListNat (List.range p) (fun w => if isN w && isN ((w + d) % p) then 1 else 0) : Int) =
            (sumListNat (List.range p) (fun w => if sameCoset H ((w + d) % p) w then 1 else 0) : Int) := by
          rw [← sumListInt_ofNat, ← sumListInt_ofNat, ← sumListInt_ofNat, ← sumListInt_add]
          apply sumListInt_congr; intro w hw
          have hwlt := List.mem_range.mp hw
          let u := (w + d) % p
          have hult : u < p := Nat.mod_lt _ hp0
          change ((if H.mem w && H.mem u then 1 else 0 : Nat) : Int) +
            ((if isN w && isN u then 1 else 0 : Nat) : Int) =
            ((if sameCoset H u w then 1 else 0 : Nat) : Int)
          by_cases hw0 : w = 0
          · subst hw0; simp [isN, sameCoset, H.zero_not_mem]
          · by_cases hu0 : u = 0
            · rw [hu0]; simp [isN, sameCoset, H.zero_not_mem]
            · have hwp : 0 < w := by omega
              have hup : 0 < u := by omega
              have hiw := H.inv_lt w hwp hwlt
              cases hHw : H.mem w with
              | true =>
                cases hHu : H.mem u with
                | true =>
                  have hp_in := H.mul_closed u (H.inv w) hult hiw.2 hHu (H.inv_closed w hwp hwlt hHw)
                  simp [isN, sameCoset, hwp, hup, hHw, hHu, hp_in]
                | false =>
                  have hp_out : H.mem ((u * H.inv w) % p) = false := by
                    cases h : H.mem ((u * H.inv w) % p) with
                    | false => rfl
                    | true =>
                      have hb := H.mul_closed _ w (Nat.mod_lt _ hp0) hwlt h hHw
                      have hc : ((u * H.inv w) % p * w) % p = u := by
                        rw [Nat.mul_comm u]; exact H.inv_mul_cancel hwp hwlt hult
                      rw [hc, hHu] at hb; cases hb
                  simp [isN, sameCoset, hwp, hup, hHw, hHu, hp_out]
              | false =>
                have hniw := hinv_nonmem w hwp hwlt hHw
                cases hHu : H.mem u with
                | true =>
                  have hp_out : H.mem ((u * H.inv w) % p) = false := by
                    cases h : H.mem ((u * H.inv w) % p) with
                    | false => rfl
                    | true =>
                      have hb := H.mul_closed _ (H.inv u) (Nat.mod_lt _ hp0) (H.inv_lt u hup hult).2 h (H.inv_closed u hup hult hHu)
                      have hc : ((u * H.inv w) % p * H.inv u) % p = H.inv w :=
                        H.mul_inv_cancel hup hult hiw.2
                      rw [hc, hniw] at hb; cases hb
                  simp [isN, sameCoset, hwp, hup, hHw, hHu, hp_out]
                | false =>
                  have hp_in := hmul_nonmem u (H.inv w) hup hult hiw.1 hiw.2 hHu hniw
                  simp [isN, sameCoset, hwp, hup, hHw, hHu, hp_in]
        omega
      rw [heq]; exact sameCoset_shift_count_eq H d hd0 hdp
    -- (b) Partition `H` and `N` by `(w + d) % p ∈ {0}, H, N` (only `w = p - d` hits `0`)!
    have hpartH : C_H d + M_HN + (if H.mem d then 1 else 0) = H.card := by
      dsimp only [C_H, M_HN]; unfold PrimeMultSubgroup.card cardMod sumRangeNat
      have hint : (sumListNat (List.range p) (fun w => if H.mem w && H.mem ((w + d) % p) then 1 else 0) : Int) +
          (sumListNat (List.range p) (fun w => if H.mem w && isN ((w + d) % p) then 1 else 0) : Int) +
          ((if H.mem d then 1 else 0 : Nat) : Int) =
          (sumListNat (List.range p) (fun w => if H.mem w then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat, ← sumListInt_ofNat]
        have hpd : ((if H.mem d then 1 else 0 : Nat) : Int) =
            sumListInt (List.range p) (fun w => if w = p - d then ((if H.mem d then 1 else 0 : Nat) : Int) else 0) :=
          (sumListInt_single (List.range p) (p - d) _ (List.mem_range.mpr (by omega)) List.nodup_range).symm
        rw [hpd, ← sumListInt_add, ← sumListInt_add]
        apply sumListInt_congr; intro w hw
        have hwlt := List.mem_range.mp hw
        by_cases hwd : w = p - d
        · subst hwd
          have h0 : (p - d + d) % p = 0 := by
            have : p - d + d = p := by omega
            rw [this, Nat.mod_self]
          rw [h0, hsymm_iff d hd0 hdp]
          cases H.mem d <;> simp [isN, H.zero_not_mem]
        · have hpos : 0 < (w + d) % p := by
            by_cases hsum : w + d < p
            · rw [Nat.mod_eq_of_lt hsum]; omega
            · rw [add_mod_sub_of_ge hwlt hdp hsum]; omega
          cases H.mem w <;> cases h2 : H.mem ((w + d) % p) <;> simp [isN, hwd, hpos, h2]
      omega
    have hpartN : C_N + M_NH + (if H.mem d then 0 else 1) = H.card := by
      rw [← hN_card]; dsimp only [C_N, M_NH]; unfold cardMod sumRangeNat
      have hint : (sumListNat (List.range p) (fun w => if isN w && isN ((w + d) % p) then 1 else 0) : Int) +
          (sumListNat (List.range p) (fun w => if isN w && H.mem ((w + d) % p) then 1 else 0) : Int) +
          ((if H.mem d then 0 else 1 : Nat) : Int) =
          (sumListNat (List.range p) (fun w => if isN w then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat, ← sumListInt_ofNat]
        have hpd : ((if H.mem d then 0 else 1 : Nat) : Int) =
            sumListInt (List.range p) (fun w => if w = p - d then ((if H.mem d then 0 else 1 : Nat) : Int) else 0) :=
          (sumListInt_single (List.range p) (p - d) _ (List.mem_range.mpr (by omega)) List.nodup_range).symm
        rw [hpd, ← sumListInt_add, ← sumListInt_add]
        apply sumListInt_congr; intro w hw
        have hwlt := List.mem_range.mp hw
        by_cases hwd : w = p - d
        · subst hwd
          have h0 : (p - d + d) % p = 0 := by
            have : p - d + d = p := by omega
            rw [this, Nat.mod_self]
          rw [h0]
          have hpd_pos : 0 < p - d := by omega
          have hsym := hsymm_iff d hd0 hdp
          cases hHd : H.mem d <;> simp [isN, hpd_pos, hsym, hHd, H.zero_not_mem]
        · have hpos : 0 < (w + d) % p := by
            by_cases hsum : w + d < p
            · rw [Nat.mod_eq_of_lt hsum]; omega
            · rw [add_mod_sub_of_ge hwlt hdp hsum]; omega
          cases isN w <;> cases h2 : H.mem ((w + d) % p) <;> simp [isN, hwd, hpos, h2]
      omega
    -- (c) Involution `w ↦ cyclicDiff p (p - d) w` proves `M_HN = M_NH`!
    have hM_eq : M_HN = M_NH := by
      dsimp only [M_HN, M_NH]; unfold sumRangeNat
      have hint : (sumListNat (List.range p) (fun w => if H.mem w && isN ((w + d) % p) then 1 else 0) : Int) =
          (sumListNat (List.range p) (fun w => if isN w && H.mem ((w + d) % p) then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat]
        let invW (w : Nat) : Nat := cyclicDiff p (p - d) w
        have hinv_invol : ∀ w < p, invW (invW w) = w := by
          intro w hw
          dsimp only [invW]; unfold cyclicDiff
          rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
          by_cases hle : w ≤ p - d
          · have h1 : (p - d + p - w) % p = p - d - w := by
              have : p - d + p - w = (p - d - w) + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have h2 : p - d + p - (p - d - w) = w + p := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
          · have h1 : (p - d + p - w) % p = p - d + p - w := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : p - d + p - (p - d + p - w) = w := by omega
            rw [h2, Nat.mod_eq_of_lt hw]
        apply sumListInt_bij (List.range p) (List.range p) invW invW
        · exact List.nodup_range
        · exact List.nodup_range
        · intro w _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro w _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
        · intro w hw; exact hinv_invol w (List.mem_range.mp hw)
        · intro w hw; exact hinv_invol w (List.mem_range.mp hw)
        · intro w hw
          have hwlt := List.mem_range.mp hw
          have h1 : invW w = (p - (w + d) % p) % p := by
            dsimp only [invW]; unfold cyclicDiff; rw [Nat.mod_eq_of_lt hwlt]
            by_cases hsum : w + d < p
            · rw [Nat.mod_eq_of_lt hsum]
              have ha : p - d + p - w = (p - (w + d)) + p := by omega
              rw [ha, Nat.add_mod_right]
            · rw [add_mod_sub_of_ge hwlt hdp hsum]
              have ha : p - d + p - w = p - (w + d - p) := by omega
              rw [ha]
          have h2 : (invW w + d) % p = (p - w) % p := by
            dsimp only [invW]; unfold cyclicDiff; rw [Nat.mod_eq_of_lt hwlt]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have ha : p - d + p - w + d = (p - w) + p := by omega
            rw [ha, Nat.add_mod_right]
          have hH_neg : ∀ x < p, H.mem ((p - x) % p) = H.mem x := by
            intro x hx
            by_cases hx0 : x = 0
            · subst hx0; simp [Nat.sub_zero, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega)]; exact hsymm_iff x (by omega) hx
          have hisN_neg : ∀ x < p, isN ((p - x) % p) = isN x := by
            intro x hx
            by_cases hx0 : x = 0
            · subst hx0; simp [isN, Nat.sub_zero, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega)]
              simp [isN, (by omega : 0 < p - x), (by omega : 0 < x), hsymm_iff x (by omega) hx]
          rw [h2, h1, hH_neg w hwlt, hisN_neg ((w + d) % p) (Nat.mod_lt _ hp0), Bool.and_comm]
      omega
    -- Combine (a), (b), (c)!
    cases hHd : H.mem d <;> simp only [hHd, ite_true, Bool.false_eq_true, ite_false] at hpartH hpartN ⊢ <;> omega
  -- Step 4: Exact zero-mean operator identity `‖(2 M_H + I) v‖² = p · ‖v‖²`!
  have hpaley_norm : ∀ v : Nat → Int, sumRangeInt p v = 0 →
      let Mv (x : Nat) : Int := sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)
      sumRangeInt p (fun x => (2 * Mv x + v x) * (2 * Mv x + v x)) =
      (p : Int) * sumRangeInt p (fun x => v x * v x) := by
    intro v hmean Mv
    -- Expand `2 * ∑_x Mv(x)² = ∑_{y,z} v(y) v(z) · (2 * #{x : x - y ∈ H ∧ x - z ∈ H})`,
    -- where `2 * #{x : ...} = |H| + |H|·1_{y=z} - 2·1_{y-z ∈ H}`!
    have h4Mv : 4 * sumRangeInt p (fun x => Mv x * Mv x) =
        2 * (H.card : Int) * sumRangeInt p (fun x => v x * v x) -
        4 * sumRangeInt p (fun x => v x * Mv x) := by
      let cnt (y z : Nat) : Nat :=
        sumRangeNat p (fun x => if H.mem (cyclicDiff p x y) && H.mem (cyclicDiff p x z) then 1 else 0)
      have hcnt_eval : ∀ y < p, ∀ z < p,
          2 * (cnt y z : Int) =
          (H.card : Int) + (if z = y then (H.card : Int) else 0) -
            2 * (if H.mem (cyclicDiff p y z) then (1 : Int) else 0) := by
        intro y hy z hz
        by_cases hyz : y = z
        · subst hyz
          simp only [ite_true, cyclicDiff_self p y hp0 hy, H.zero_not_mem, Bool.false_eq_true, ite_false,
              Int.mul_zero, Int.sub_zero]
          have hself : cnt y y = H.card := by
            dsimp only [cnt]; unfold PrimeMultSubgroup.card cardMod sumRangeNat
            have hint : (sumListNat (List.range p) (fun x => if H.mem (cyclicDiff p x y) && H.mem (cyclicDiff p x y) then 1 else 0) : Int) =
                (sumListNat (List.range p) (fun d => if H.mem d then 1 else 0) : Int) := by
              rw [← sumListInt_ofNat, ← sumListInt_ofNat]
              have h1 : ∀ x ∈ List.range p,
                  ((if H.mem (cyclicDiff p x y) && H.mem (cyclicDiff p x y) then 1 else 0 : Nat) : Int) =
                  ((if H.mem (cyclicDiff p x y) then 1 else 0 : Nat) : Int) := by
                intro x _; cases H.mem (cyclicDiff p x y) <;> rfl
              rw [sumListInt_congr h1]
              exact sum_cyclicDiff_col p y hp0 hy (fun d => ((if H.mem d then 1 else 0 : Nat) : Int))
            omega
          rw [hself]; omega
        · have hzy : z ≠ y := fun h => hyz h.symm
          simp only [hzy, ite_false, Int.add_zero]
          let d := cyclicDiff p z y
          have hd0 : 0 < d := Nat.pos_of_ne_zero (cyclicDiff_ne_zero hz hy hzy)
          have hdp : d < p := Nat.mod_lt _ hp0
          have hcnt_eq_CH : cnt y z = C_H d := by
            dsimp only [cnt, C_H]; unfold sumRangeNat
            have hint : (sumListNat (List.range p) (fun x => if H.mem (cyclicDiff p x y) && H.mem (cyclicDiff p x z) then 1 else 0) : Int) =
                (sumListNat (List.range p) (fun w => if H.mem w && H.mem ((w + d) % p) then 1 else 0) : Int) := by
              rw [← sumListInt_ofNat, ← sumListInt_ofNat]
              apply sumListInt_bij (List.range p) (List.range p)
                (fun x => cyclicDiff p x z) (fun w => (w + z) % p)
              · exact List.nodup_range
              · exact List.nodup_range
              · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
              · intro w _; exact List.mem_range.mpr (Nat.mod_lt _ hp0)
              · intro x hx
                have hxlt := List.mem_range.mp hx
                unfold cyclicDiff; rw [Nat.mod_eq_of_lt hz]
                have h1 : ((x + p - z) % p + z) % p = (x + p - z + z) % p := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have h2 : x + p - z + z = x + p := by omega
                rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
              · intro w hw
                have hwlt := List.mem_range.mp hw
                unfold cyclicDiff; rw [Nat.mod_eq_of_lt hz]
                by_cases hsum : w + z < p
                · rw [Nat.mod_eq_of_lt hsum]
                  have h1 : w + z + p - z = w + p := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
                · rw [add_mod_sub_of_ge hwlt hz hsum]
                  have h1 : w + z - p + p - z = w := by omega
                  rw [h1, Nat.mod_eq_of_lt hwlt]
              · intro x _
                have hxy : cyclicDiff p x y = (cyclicDiff p x z + d) % p := by
                  dsimp only [d]; unfold cyclicDiff; rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
                  have h1 : ((x + p - z) % p + (z + p - y) % p) % p = ((x + p - z) + (z + p - y)) % p := by
                    rw [← Nat.add_mod]
                  have h2 : (x + p - z) + (z + p - y) = (x + p - y) + p := by omega
                  rw [h1, h2, Nat.add_mod_right]
                rw [hxy, Bool.and_comm]
            omega
          have hsym_yz : H.mem d = H.mem (cyclicDiff p y z) := by
            have hrev : cyclicDiff p y z = p - d := by
              dsimp only [d]; unfold cyclicDiff; rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
              by_cases hlt : y < z
              · have h1 : (z + p - y) % p = z - y := by
                  have : z + p - y = (z - y) + p := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have h2 : (y + p - z) % p = y + p - z := Nat.mod_eq_of_lt (by omega)
                rw [h1, h2]; omega
              · have h1 : (z + p - y) % p = z + p - y := Nat.mod_eq_of_lt (by omega)
                have h2 : (y + p - z) % p = y - z := by
                  have : y + p - z = (y - z) + p := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, h2]; omega
            rw [hrev, hsymm_iff d hd0 hdp]
          rw [hcnt_eq_CH, ← hsym_yz]
          exact hCH_exact d hd0 hdp
      -- Now expand `4 * ∑_x Mv(x)² = ∑_{y,z} v(y) v(z) * (4 * cnt y z)`!
      have hexp : 4 * sumRangeInt p (fun x => Mv x * Mv x) =
          sumRangeInt p (fun y => sumRangeInt p (fun z => v y * v z * (2 * (2 * (cnt y z : Int))))) := by
        dsimp only [Mv, cnt]; unfold sumRangeInt
        rw [← sumListInt_mul_left]
        have h1 : ∀ x ∈ List.range p,
            4 * (sumListInt (List.range p) (fun y => if H.mem (cyclicDiff p x y) then v y else 0) *
                 sumListInt (List.range p) (fun z => if H.mem (cyclicDiff p x z) then v z else 0)) =
            sumListInt (List.range p) (fun y => sumListInt (List.range p) (fun z =>
              v y * v z * (4 * ((if H.mem (cyclicDiff p x y) && H.mem (cyclicDiff p x z) then 1 else 0 : Nat) : Int)))) := by
          intro x _
          rw [← sumListInt_mul_right, ← sumListInt_mul_left]
          apply sumListInt_congr; intro y _
          rw [← sumListInt_mul_left, ← sumListInt_mul_left]
          apply sumListInt_congr; intro z _
          cases H.mem (cyclicDiff p x y) <;> cases H.mem (cyclicDiff p x z) <;> simp [Int.mul_comm, Int.mul_assoc]
        rw [sumListInt_congr h1, sumListInt_swap]
        apply sumListInt_congr; intro y _
        rw [sumListInt_swap]
        apply sumListInt_congr; intro z _
        rw [sumListInt_mul_left]
        congr 1
        unfold sumRangeNat
        rw [← sumListInt_ofNat, ← sumListInt_mul_left, ← sumListInt_mul_left]
        apply sumListInt_congr; intro x _; omega
      rw [hexp]
      unfold sumRangeInt
      have hpt : ∀ y ∈ List.range p, ∀ z ∈ List.range p,
          v y * v z * (2 * (2 * (cnt y z : Int))) =
          (2 * (H.card : Int)) * (v y * v z) +
          (2 * (H.card : Int)) * (if z = y then v y * v y else 0) -
          4 * (v y * (if H.mem (cyclicDiff p y z) then v z else 0)) := by
        intro y hy z hz
        rw [hcnt_eval y (List.mem_range.mp hy) z (List.mem_range.mp hz)]
        by_cases hzy : z = y
        · subst hzy
          simp only [ite_true, cyclicDiff_self p z hp0 (List.mem_range.mp hz), H.zero_not_mem,
              Bool.false_eq_true, ite_false, Int.mul_zero, Int.sub_zero]
          rw [Int.mul_comm (v z * v z), Int.mul_add, Int.add_mul]
        · simp only [hzy, ite_false, Int.add_zero, Int.mul_zero]
          cases H.mem (cyclicDiff p y z) with
          | false =>
            simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.sub_zero]
            rw [Int.mul_comm (v y * v z)]
          | true =>
            simp only [ite_true, Int.mul_one]
            rw [Int.mul_comm (v y * v z), Int.mul_sub, Int.sub_mul]
            have h4 : (2 * 2 : Int) * (v y * v z) = 4 * (v y * v z) := rfl
            rw [h4]
      rw [sumListInt_congr (fun y hy => sumListInt_congr (fun z hz => hpt y hy z hz))]
      have hrow : ∀ y ∈ List.range p,
          sumListInt (List.range p) (fun z =>
            (2 * (H.card : Int)) * (v y * v z) +
            (2 * (H.card : Int)) * (if z = y then v y * v y else 0) -
            4 * (v y * (if H.mem (cyclicDiff p y z) then v z else 0))) =
          (2 * (H.card : Int)) * (v y * v y) - 4 * (v y * Mv y) := by
        intro y hy
        rw [sumListInt_sub, sumListInt_add, sumListInt_mul_left, sumListInt_mul_left,
            sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left,
            sumListInt_single (List.range p) y (v y * v y) hy List.nodup_range]
        have hz : sumListInt (List.range p) v = 0 := hmean
        rw [hz]; simp only [Int.mul_zero, Int.zero_add]; rfl
      rw [sumListInt_congr hrow, sumListInt_sub, sumListInt_mul_left, sumListInt_mul_left]
    -- Now expand `‖2 Mv + v‖² = 4 ‖Mv‖² + 4 (v^T Mv) + ‖v‖² = (2|H| + 1) ‖v‖² = p ‖v‖²`!
    unfold sumRangeInt
    have hexp2 : ∀ x ∈ List.range p,
        (2 * Mv x + v x) * (2 * Mv x + v x) =
        4 * (Mv x * Mv x) + 4 * (v x * Mv x) + v x * v x := by
      intro x _
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : 2 * Mv x * (2 * Mv x) = 4 * (Mv x * Mv x) := by
        rw [Int.mul_assoc, Int.mul_left_comm (Mv x) 2 (Mv x), ← Int.mul_assoc]; rfl
      have h2 : 2 * Mv x * v x + v x * (2 * Mv x) = 4 * (v x * Mv x) := by
        have ha : 2 * Mv x * v x = 2 * (v x * Mv x) := by
          rw [Int.mul_assoc, Int.mul_comm (Mv x) (v x)]
        have hb : v x * (2 * Mv x) = 2 * (v x * Mv x) := by
          rw [Int.mul_left_comm]
        rw [ha, hb]; omega
      omega
    rw [sumListInt_congr hexp2, sumListInt_add, sumListInt_add, sumListInt_mul_left, sumListInt_mul_left]
    change 4 * sumRangeInt p (fun x => Mv x * Mv x) + 4 * sumRangeInt p (fun x => v x * Mv x) +
        sumRangeInt p (fun x => v x * v x) = (p : Int) * sumRangeInt p (fun x => v x * v x)
    rw [h4Mv]
    have hp_cast : (p : Int) = 2 * (H.card : Int) + 1 := by omega
    rw [hp_cast, Int.add_mul, Int.one_mul]; omega
  -- Step 5: Apply Cauchy–Schwarz to `v = p·1_A - |A|` and `w = 2 M_H v + v`, cancel `p³ a² (p - 1)`!
  by_cases hA0 : cardMod p A = 0
  · simp [hA0]
  · have hA_le : cardMod p A ≤ p := by
      unfold cardMod sumRangeNat
      have hle := sumListNat_le (xs := List.range p) (f := fun x => if A x then 1 else 0) (g := fun _ => 1)
        (fun x _ => by cases A x <;> simp)
      rw [sumListNat_const, List.length_range, Nat.mul_one] at hle; exact hle
    let a : Int := (cardMod p A : Int)
    let v : Nat → Int := fun x => (p : Int) * (if A x then 1 else 0) - a
    let Mv (x : Nat) : Int := sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then v y else 0)
    let w : Nat → Int := fun x => 2 * Mv x + v x
    have hmean : sumRangeInt p v = 0 := by
      unfold sumRangeInt
      rw [sumListInt_sub, sumListInt_mul_left, sumListInt_const, List.length_range]
      have hcard : sumListInt (List.range p) (fun x => if A x then (1 : Int) else 0) = a := by
        dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro x _; cases A x <;> rfl
      rw [hcard, Int.mul_comm]; omega
    have hv_norm : sumRangeInt p (fun x => v x * v x) = (p : Int) * a * ((p : Int) - a) := by
      unfold sumRangeInt
      have hpt : ∀ x ∈ List.range p,
          v x * v x = ((p : Int) * (p : Int) - 2 * (p : Int) * a) * (if A x then (1 : Int) else 0) + a * a := by
        intro x _; dsimp [v]
        cases A x with
        | false => simp [Int.neg_mul_neg]
        | true =>
          simp only [ite_true, Int.mul_one]
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have h2 : 2 * (p : Int) * a = (p : Int) * a + a * (p : Int) := by
            rw [Int.mul_comm a (p : Int), Int.mul_assoc]; omega
          rw [h2]; omega
      rw [sumListInt_congr hpt, sumListInt_add, sumListInt_mul_left, sumListInt_const, List.length_range]
      have hcard : sumListInt (List.range p) (fun x => if A x then (1 : Int) else 0) = a := by
        dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
        apply sumListInt_congr; intro x _; cases A x <;> rfl
      rw [hcard, Int.sub_mul, Int.mul_sub, Int.mul_assoc (p : Int) a (p : Int), Int.mul_comm a (p : Int),
          ← Int.mul_assoc (p : Int) (p : Int) a, Int.mul_assoc (p : Int) a a]
      have h2a : 2 * (p : Int) * a * a = (p : Int) * (a * a) + (p : Int) * (a * a) := by
        rw [Int.mul_assoc (2 * (p : Int)) a a, Int.mul_assoc 2 (p : Int) (a * a)]; omega
      rw [h2a]; omega
    have hinner_M : sumRangeInt p (fun x => v x * Mv x) = -(p : Int) * a * a * (H.card : Int) := by
      have hA_zero : sumRangeInt p (fun x => sumRangeInt p (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
          (if H.mem (cyclicDiff p x y) then (1 : Int) else 0))) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro x hx
        apply sumListInt_eq_zero_of_all_zero; intro y hy
        cases hAx : A x with
        | false => simp
        | true =>
          cases hAy : A y with
          | false => simp
          | true =>
            by_cases hxy : x = y
            · subst hxy; simp [cyclicDiff_self p x hp0 (List.mem_range.mp hx), H.zero_not_mem]
            · simp [hfree x (List.mem_range.mp hx) y (List.mem_range.mp hy) hAx hAy hxy]
      have hHsum : sumRangeInt p (fun d => if H.mem d then (1 : Int) else 0) = (H.card : Int) := by
        dsimp [PrimeMultSubgroup.card, cardMod, sumRangeNat, sumRangeInt]
        rw [← sumListInt_ofNat]; apply sumListInt_congr; intro d _; cases H.mem d <;> rfl
      have hMv_eq : ∀ x < p,
          Mv x = (p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
            a * (H.card : Int) := by
        intro x hx; unfold Mv sumRangeInt
        have hpt : ∀ y ∈ List.range p,
            (if H.mem (cyclicDiff p x y) then v y else 0) =
            (p : Int) * (if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
            a * (if H.mem (cyclicDiff p x y) then (1 : Int) else 0) := by
          intro y _; dsimp [v]; cases H.mem (cyclicDiff p x y) <;> simp
        rw [sumListInt_congr hpt, sumListInt_sub, sumListInt_mul_left, sumListInt_mul_left]
        have hrow : sumListInt (List.range p) (fun y => if H.mem (cyclicDiff p x y) then (1 : Int) else 0) = (H.card : Int) :=
          (sum_cyclicDiff_row p x hp0 hx (fun d => if H.mem d then (1 : Int) else 0)).trans hHsum
        rw [hrow]
      unfold sumRangeInt
      rw [sumListInt_congr (fun x hx => by rw [hMv_eq x (List.mem_range.mp hx)])]
      have hpt2 : ∀ x ∈ List.range p,
          v x * ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) - a * (H.card : Int)) =
          ((p : Int) * (p : Int)) * sumRangeInt p (fun y =>
            (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
            (if H.mem (cyclicDiff p x y) then (1 : Int) else 0)) -
          ((p : Int) * a) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) -
          (a * (H.card : Int)) * v x := by
        intro x _
        have h1 : v x * ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) - a * (H.card : Int)) =
            ((p : Int) * (if A x then (1 : Int) else 0) - a) *
              ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) -
            (a * (H.card : Int)) * v x := by
          rw [Int.mul_sub, Int.mul_comm (v x) (a * (H.card : Int))]
        rw [h1, Int.sub_mul]; congr 1; congr 1
        · have hpull : (p : Int) * (if A x then (1 : Int) else 0) *
              ((p : Int) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) =
              ((p : Int) * (p : Int)) *
              ((if A x then (1 : Int) else 0) * sumRangeInt p (fun y => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) := by
            cases A x <;> simp [Int.mul_assoc]
          rw [hpull]; congr 1; unfold sumRangeInt; rw [← sumListInt_mul_left]
          apply sumListInt_congr; intro y _; cases A x <;> cases A y <;> cases H.mem (cyclicDiff p x y) <;> simp
        · rw [← Int.mul_assoc, Int.mul_comm a (p : Int)]
      rw [sumListInt_congr hpt2, sumListInt_sub, sumListInt_sub,
          sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left]
      have hmid : sumListInt (List.range p) (fun x => sumRangeInt p (fun y =>
          if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0)) = a * (H.card : Int) := by
        unfold sumRangeInt; rw [sumListInt_swap]
        have hc : ∀ y ∈ List.range p,
            sumListInt (List.range p) (fun x => if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) =
            (if A y then (1 : Int) else 0) * (H.card : Int) := by
          intro y hy
          have hpt : ∀ x ∈ List.range p,
              (if H.mem (cyclicDiff p x y) then (if A y then (1 : Int) else 0) else 0) =
              (if A y then (1 : Int) else 0) * (if H.mem (cyclicDiff p x y) then (1 : Int) else 0) := by
            intro x _; cases A y <;> cases H.mem (cyclicDiff p x y) <;> simp
          have hcol : sumListInt (List.range p) (fun x => if H.mem (cyclicDiff p x y) then (1 : Int) else 0) = (H.card : Int) :=
            (sum_cyclicDiff_col p y hp0 (List.mem_range.mp hy) (fun d => if H.mem d then (1 : Int) else 0)).trans hHsum
          rw [sumListInt_congr hpt, sumListInt_mul_left, hcol]
        rw [sumListInt_congr hc, sumListInt_mul_right]
        have hcard : sumListInt (List.range p) (fun y => if A y then (1 : Int) else 0) = a := by
          dsimp [a, cardMod, sumRangeNat]; rw [← sumListInt_ofNat]
          apply sumListInt_congr; intro y _; cases A y <;> rfl
        rw [hcard]
      have hz0 : sumListInt (List.range p) (fun x => sumRangeInt p (fun y =>
          (if A x then (1 : Int) else 0) * (if A y then (1 : Int) else 0) *
          (if H.mem (cyclicDiff p x y) then (1 : Int) else 0))) = 0 := hA_zero
      have hv0 : sumListInt (List.range p) v = 0 := hmean
      rw [hz0, hmid, hv0]
      simp only [Int.mul_zero, Int.zero_sub, Int.sub_zero]
      rw [← Int.neg_mul, ← Int.neg_mul, ← Int.mul_assoc]
    -- Compute `v^T w = 2 (v^T Mv) + ‖v‖² = -p² a (a - 1)`!
    have hinner_w : sumRangeInt p (fun x => v x * w x) = -((p : Int) * (p : Int) * a * (a - 1)) := by
      have hsplit : sumRangeInt p (fun x => v x * w x) =
          2 * sumRangeInt p (fun x => v x * Mv x) + sumRangeInt p (fun x => v x * v x) := by
        unfold sumRangeInt
        have hpt : ∀ x ∈ List.range p, v x * w x = 2 * (v x * Mv x) + v x * v x := by
          intro x _; dsimp [w]; rw [Int.mul_add, Int.mul_left_comm]
        rw [sumListInt_congr hpt, sumListInt_add, sumListInt_mul_left]
      rw [hsplit, hinner_M, hv_norm]
      have h2H : 2 * (H.card : Int) = (p : Int) - 1 := by omega
      calc 2 * (-(p : Int) * a * a * (H.card : Int)) + (p : Int) * a * ((p : Int) - a)
          = -(p : Int) * a * a * (2 * (H.card : Int)) + (p : Int) * a * ((p : Int) - a) := by
            rw [Int.mul_comm 2, Int.mul_assoc (-(p : Int) * a * a), Int.mul_comm (H.card : Int) 2]
        _ = -(p : Int) * a * a * ((p : Int) - 1) + (p : Int) * a * ((p : Int) - a) := by rw [h2H]
        _ = -((p : Int) * (p : Int) * a * (a - 1)) := by
            rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one,
                Int.neg_sub]
            have h1 : (p : Int) * a * (p : Int) = (p : Int) * (p : Int) * a := by
              rw [Int.mul_assoc, Int.mul_comm a (p : Int), ← Int.mul_assoc]
            have h2 : (p : Int) * a * a = (p : Int) * a * a := rfl
            have h3 : -(p : Int) * a * a * (p : Int) = -((p : Int) * (p : Int) * a * a) := by
              rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
              congr 1
              calc (p : Int) * a * a * (p : Int)
                  = (p : Int) * (a * a) * (p : Int) := by rw [Int.mul_assoc (p : Int) a a]
                _ = (p : Int) * ((a * a) * (p : Int)) := Int.mul_assoc _ _ _
                _ = (p : Int) * ((p : Int) * (a * a)) := by rw [Int.mul_comm (a * a) (p : Int)]
                _ = (p : Int) * (p : Int) * (a * a) := (Int.mul_assoc _ _ _).symm
                _ = (p : Int) * (p : Int) * a * a := (Int.mul_assoc _ _ _).symm
            have h4 : -(p : Int) * a * a = -((p : Int) * a * a) := by
              rw [Int.neg_mul, Int.neg_mul]
            rw [h1, h3, h4]; omega
    -- Apply Cauchy–Schwarz: `(v^T w)² ≤ ‖v‖² · ‖w‖² = p · ‖v‖⁴`!
    have hCS := cauchy_schwarz_int (List.range p) v w
    have hwn := hpaley_norm v hmean
    change (sumRangeInt p (fun x => v x * w x)) ^ 2 ≤
        sumRangeInt p (fun x => v x * v x) * sumRangeInt p (fun x => w x * w x) at hCS
    rw [hinner_w, hwn, hv_norm] at hCS
    -- Factor out `p³ * a² > 0` from `p⁴ a² (a - 1)² ≤ p³ a² (p - a)²`!
    have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
    rw [hsq, Int.neg_mul_neg] at hCS
    have hLHS : ((p : Int) * (p : Int) * a * (a - 1)) * ((p : Int) * (p : Int) * a * (a - 1)) =
        ((p : Int) * (p : Int) * (p : Int) * (a * a)) * ((p : Int) * ((a - 1) * (a - 1))) := by
      have h4 : ∀ u x : Int, (u * x) * (u * x) = (u * u) * (x * x) := fun u x => by
        rw [Int.mul_assoc, Int.mul_left_comm x u x, ← Int.mul_assoc]
      rw [h4 ((p : Int) * (p : Int) * a) (a - 1), h4 ((p : Int) * (p : Int)) a]
      calc ((p : Int) * (p : Int) * ((p : Int) * (p : Int))) * (a * a) * ((a - 1) * (a - 1))
          = ((p : Int) * (p : Int) * (p : Int)) * (p : Int) * (a * a) * ((a - 1) * (a - 1)) := by
            rw [← Int.mul_assoc ((p : Int) * (p : Int)) (p : Int) (p : Int)]
        _ = ((p : Int) * (p : Int) * (p : Int) * (a * a)) * ((p : Int) * ((a - 1) * (a - 1))) := by
            rw [Int.mul_assoc ((p : Int) * (p : Int) * (p : Int)) (p : Int) (a * a),
                Int.mul_comm (p : Int) (a * a),
                ← Int.mul_assoc ((p : Int) * (p : Int) * (p : Int)) (a * a) (p : Int),
                Int.mul_assoc]
    have hRHS : (p : Int) * a * ((p : Int) - a) * ((p : Int) * ((p : Int) * a * ((p : Int) - a))) =
        ((p : Int) * (p : Int) * (p : Int) * (a * a)) * (((p : Int) - a) * ((p : Int) - a)) := by
      have h4 : ∀ u x : Int, (u * x) * (u * x) = (u * u) * (x * x) := fun u x => by
        rw [Int.mul_assoc, Int.mul_left_comm x u x, ← Int.mul_assoc]
      rw [Int.mul_left_comm ((p : Int) * a * ((p : Int) - a)) (p : Int),
          h4 ((p : Int) * a) ((p : Int) - a), h4 (p : Int) a]
      rw [← Int.mul_assoc, ← Int.mul_assoc (p : Int) ((p : Int) * (p : Int)) (a * a),
          Int.mul_assoc (p : Int) (p : Int) (p : Int)]
    rw [hLHS, hRHS] at hCS
    have hfac_pos : (0 : Int) < (p : Int) * (p : Int) * (p : Int) * (a * a) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
        (Int.mul_pos (by dsimp [a]; omega) (by dsimp [a]; omega))
    have hred : (p : Int) * ((a - 1) * (a - 1)) ≤ ((p : Int) - a) * ((p : Int) - a) := by
      by_cases hok : (p : Int) * ((a - 1) * (a - 1)) ≤ ((p : Int) - a) * ((p : Int) - a)
      · exact hok
      · exfalso
        have hneg : ((p : Int) - a) * ((p : Int) - a) - (p : Int) * ((a - 1) * (a - 1)) < 0 := by omega
        have hprod := Int.mul_neg_of_pos_of_neg hfac_pos hneg
        rw [Int.mul_sub] at hprod; omega
    -- Expand `p(a - 1)² ≤ (p - a)²` into `(p - 1) * a² ≤ (p - 1) * p`, then cancel `p - 1 > 0`!
    have hexp_L : (p : Int) * ((a - 1) * (a - 1)) = (p : Int) * (a * a) - 2 * (p : Int) * a + (p : Int) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_one]
      have : 2 * (p : Int) * a = (p : Int) * a + (p : Int) * a := by rw [Int.mul_assoc 2]; omega
      rw [this]; omega
    have hexp_R : ((p : Int) - a) * ((p : Int) - a) = (p : Int) * (p : Int) - 2 * (p : Int) * a + a * a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : 2 * (p : Int) * a = (p : Int) * a + a * (p : Int) := by
        rw [Int.mul_comm a (p : Int), Int.mul_assoc 2]; omega
      rw [this]; omega
    rw [hexp_L, hexp_R] at hred
    have hfac2 : ((p : Int) - 1) * (a * a) ≤ ((p : Int) - 1) * (p : Int) := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]; omega
    have ha2_le_p : a * a ≤ (p : Int) := by
      by_cases hok : a * a ≤ (p : Int)
      · exact hok
      · exfalso
        have hpm1 : (0 : Int) < (p : Int) - 1 := by have := H.hp; omega
        have hneg : (p : Int) - a * a < 0 := by omega
        have hprod := Int.mul_neg_of_pos_of_neg hpm1 hneg
        rw [Int.mul_sub] at hprod; omega
    have hnat : ((cardMod p A ^ 2 : Nat) : Int) ≤ (p : Int) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul]
      exact ha2_le_p
    omega

/-- **Complete Square-Difference Collapse for `p ≡ 3 (mod 4)`:**
    Whenever every nonzero residue `d` has either `d ∈ QR` or `p - d ∈ QR`, every
    square-difference-free subset `A ⊆ 𝔽_p` has size `|A| ≤ 1`! -/
theorem square_diff_free_le_one_of_minus_one_nonsquare (p : Nat) (QR A : Nat → Bool)
    (hcover : ∀ d, 0 < d → d < p → QR d = true ∨ QR (p - d) = true)
    (hfree : IsDiffFreeMod p QR A) :
    cardMod p A ≤ 1 := by
  -- Any two distinct elements `x, y ∈ A` yield `d = cyclicDiff p x y` and `p - d = cyclicDiff p y x`!
  have huniq : ∀ x < p, ∀ y < p, A x = true → A y = true → x = y := by
    intro x hx y hy hAx hAy
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hne0 := cyclicDiff_ne_zero hx hy hxy
      have hdlt : cyclicDiff p x y < p := Nat.mod_lt _ (by omega)
      have hrev : cyclicDiff p y x = p - cyclicDiff p x y := by
        unfold cyclicDiff
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        by_cases hlt : y < x
        · have h1 : (x + p - y) % p = x - y := by
            have : x + p - y = (x - y) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (y + p - x) % p = y + p - x := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]; omega
        · have h1 : (x + p - y) % p = x + p - y := Nat.mod_eq_of_lt (by omega)
          have h2 : (y + p - x) % p = y - x := by
            have : y + p - x = (y - x) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]; omega
      rcases hcover (cyclicDiff p x y) (Nat.pos_of_ne_zero hne0) hdlt with h1 | h2
      · have := hfree x hx y hy hAx hAy hxy; rw [h1] at this; cases this
      · have := hfree y hy x hx hAy hAx (fun h => hxy h.symm)
        rw [hrev, h2] at this; cases this
  -- Therefore `cardMod p A ≤ 1`!
  unfold cardMod sumRangeNat
  have haux : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < p) →
      sumListNat l (fun x => if A x then 1 else 0) ≤ 1 := by
    intro l hnd hlt
    induction l with
    | nil => simp [sumListNat]
    | cons x xs ih =>
      simp only [sumListNat]
      have hnd' := List.nodup_cons.mp hnd
      cases hAx : A x with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        exact ih hnd'.2 (fun y hy => hlt y (List.Mem.tail _ hy))
      | true =>
        simp only [ite_true]
        have hrest0 : sumListNat xs (fun y => if A y then 1 else 0) = 0 := by
          have hz : ∀ y ∈ xs, (if A y then 1 else 0) = 0 := by
            intro y hy
            cases hAy : A y with
            | false => rfl
            | true =>
              have heq := huniq x (hlt x (List.Mem.head _)) y (hlt y (List.Mem.tail _ hy)) hAx hAy
              exact absurd (heq ▸ hy) hnd'.1
          rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero]
        omega
  exact haux (List.range p) List.nodup_range (fun x hx => List.mem_range.mp hx)

/-! ### Part 3: Prime-Power Ring Constant-Density `k`-th Power Sárközy Obstruction
    In `ℤ/p^kℤ` (`k ≥ 2`, prime `p`), the subgroup `pℤ/p^kℤ` of size `p^{k-1}` (density `1/p`!)
    contains ZERO nonzero `k`-th powers, contrasting the `O(p^{-1/2})` power-saving over `𝔽_p`! -/

/-- Prime predicate (clean elementary definition). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Indicator of nonzero `k`-th powers modulo `N`: `∃ x < N, x^k ≡ d (mod N)` and `d ≠ 0`. -/
def isKthPowerMod (N k d : Nat) : Bool :=
  decide (d ≠ 0) && (List.range N).any (fun x => x ^ k % N == d)

/-- Euclid's lemma (prime divides product implies prime divides factor, zero Mathlib). -/
theorem prime_dvd_mul_of_prime {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hg_dvd_p with h1 | hp'
      · exact h1
      · exfalso
        have hg_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [hp'] at hg_dvd_a
        exact hpa hg_dvd_a
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem prime_dvd_of_dvd_pow {p x k : Nat} (hp : IsPrime p) (hdvd : p ∣ x ^ k) : p ∣ x := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hdvd
    rcases prime_dvd_mul_of_prime hp hdvd with h1 | h2
    · exact ih h1
    · exact h2

/-- **Prime-Power Constant-Density `k`-th Power Sárközy Obstruction (All Primes `p`, All `k ≥ 2`):**
    In `ℤ/p^kℤ`, the ideal `A_p := {x < p^k : p ∣ x}` has exact cardinality `p^{k-1}` (constant
    density `1/p`, independent of `k`!), yet is `k`-th-power-difference-free! -/
theorem prime_power_ring_constant_density_kth_power_free (p k : Nat) (hp : IsPrime p) (hk : 2 ≤ k) :
    let N := p ^ k
    let A : Nat → Bool := fun x => (x % p == 0)
    cardMod N A = p ^ (k - 1) ∧
    IsDiffFreeMod N (isKthPowerMod N k) A := by
  intro N A
  have hp0 : 0 < p := by have := hp.1; omega
  have hN_eq : N = p ^ (k - 1) * p := by
    dsimp [N]
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; simp
  refine ⟨?_, ?_⟩
  · -- Exact count `cardMod (p^{k-1} * p) (fun x => x % p == 0) = p^{k-1}`!
    unfold cardMod sumRangeNat
    rw [hN_eq]
    have hsplit : ∀ m : Nat,
        sumListNat (List.range (m * p)) (fun x => if A x then 1 else 0) = m := by
      intro m
      induction m with
      | zero => simp [sumListNat]
      | succ m ih =>
        rw [Nat.add_mul, Nat.one_mul, List.range_add, sumListNat_append, ih, sumListNat_map]
        have hblock : sumListNat (List.range p) (fun r => if A (m * p + r) then 1 else 0) = 1 := by
          have hint : (sumListNat (List.range p) (fun r => if A (m * p + r) then 1 else 0) : Int) = 1 := by
            rw [← sumListInt_ofNat]
            have hpt : ∀ r ∈ List.range p,
                ((if A (m * p + r) then 1 else 0 : Nat) : Int) = if r = 0 then 1 else 0 := by
              intro r hr
              have hrlt := List.mem_range.mp hr
              have hmod : (m * p + r) % p = r := by
                rw [Nat.mul_comm m p, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
              have hA_eq : A (m * p + r) = (r == 0) := by dsimp [A]; rw [hmod]
              rw [hA_eq]
              by_cases hr0 : r = 0
              · subst hr0; simp
              · simp [hr0]
            rw [sumListInt_congr hpt]
            exact sumListInt_single (List.range p) 0 1 (List.mem_range.mpr hp0) List.nodup_range
          omega
        rw [hblock]
    exact hsplit (p ^ (k - 1))
  · -- Proof that no nonzero multiple of `p` is a `k`-th power mod `p^k`!
    intro x hx y hy hAx hAy hxy
    have hpx : x % p = 0 := by simpa [A] using hAx
    have hpy : y % p = 0 := by simpa [A] using hAy
    have hdnz : cyclicDiff N x y ≠ 0 := cyclicDiff_ne_zero hx hy hxy
    -- Since `p ∣ x`, `p ∣ y`, and `p ∣ N = p^k`, we have `p ∣ cyclicDiff N x y`!
    have hp_dvd_N : p ∣ N := by rw [hN_eq]; exact Nat.dvd_mul_left p _
    have hp_dvd_d : p ∣ cyclicDiff N x y := by
      unfold cyclicDiff
      rw [Nat.mod_eq_of_lt hy]
      have h1 : p ∣ (x + N - y) := by
        have hdx : p ∣ x := Nat.dvd_of_mod_eq_zero hpx
        have hdy : p ∣ y := Nat.dvd_of_mod_eq_zero hpy
        rcases hdx with ⟨qx, rfl⟩
        rcases hdy with ⟨qy, rfl⟩
        rcases hp_dvd_N with ⟨qN, hqN⟩
        have hle : p * qy ≤ p * qx + N := by omega
        rw [hqN] at hle ⊢
        refine ⟨qx + qN - qy, ?_⟩
        rw [Nat.mul_sub, Nat.mul_add]
      -- If `p ∣ m` and `p ∣ N`, then `p ∣ m % N`!
      have hdiv : N * ((x + N - y) / N) + (x + N - y) % N = x + N - y := Nat.div_add_mod (x + N - y) N
      have hp_dvd_qN : p ∣ N * ((x + N - y) / N) := Nat.dvd_trans hp_dvd_N (Nat.dvd_mul_right N _)
      rw [← hdiv] at h1
      exact (Nat.dvd_add_right hp_dvd_qN).mp h1
    -- If `isKthPowerMod N k d = true`, then `∃ z < N, z^k ≡ d (mod N)`, so `p ∣ z^k`, so `p ∣ z`,
    -- so `N = p^k ∣ z^k`, hence `d = z^k % N = 0`, contradicting `hdnz`!
    unfold isKthPowerMod
    cases h : (decide (cyclicDiff N x y ≠ 0) && (List.range N).any (fun z => z ^ k % N == cyclicDiff N x y)) with
    | false => rfl
    | true =>
      exfalso
      have hp_and := (Bool.and_eq_true _ _).mp h
      rcases List.any_eq_true.mp hp_and.2 with ⟨z, _, hz_eq⟩
      have hzk_mod : z ^ k % N = cyclicDiff N x y := by simpa using hz_eq
      have hp_dvd_zk : p ∣ z ^ k := by
        have hdiv := Nat.div_add_mod (z ^ k) N
        rw [← hdiv, hzk_mod]
        exact Nat.dvd_add (Nat.dvd_trans hp_dvd_N (Nat.dvd_mul_right N _)) hp_dvd_d
      have hp_dvd_z : p ∣ z := prime_dvd_of_dvd_pow hp hp_dvd_zk
      rcases hp_dvd_z with ⟨qz, rfl⟩
      have hN_dvd_zk : N ∣ (p * qz) ^ k := by
        rw [Nat.mul_pow]; exact Nat.dvd_mul_right N (qz ^ k)
      have hz0 : (p * qz) ^ k % N = 0 := Nat.mod_eq_zero_of_dvd hN_dvd_zk
      rw [hz0] at hzk_mod
      exact hdnz hzk_mod.symm

/-! ### Part 4: Pure-Kernel Exact Cyclic Cubic-Sárközy Extremals (`0 native_decide`, `0 Classical.choice`) -/

/-- Exact indicator of nonzero cubes modulo `N` (`a - b ≡ x^3 ≢ 0 (mod N)`). -/
def isCubicDiff (N d : Nat) : Bool := isKthPowerMod N 3 d

/-- Exact cubic-Sárközy extremal predicate: `r_cube(ℤ/Nℤ) = m`. -/
def ExactCubicExtremal (N m : Nat) : Prop :=
  (∃ A : Nat → Bool, cardMod N A = m ∧ IsDiffFreeMod N (isCubicDiff N) A) ∧
  (∀ A : Nat → Bool, IsDiffFreeMod N (isCubicDiff N) A → cardMod N A ≤ m)

/-- Exact `N`-bit mask of non-neighbors of `v` under `isCubicDiff N` (excluding `v` itself). -/
def cubeNonAdjMask (N v : Nat) : Nat :=
  (List.range N).foldl (fun acc u =>
    if u != v && !isCubicDiff N (cyclicDiff N u v) && !isCubicDiff N (cyclicDiff N v u) then
      acc ||| (1 <<< u)
    else acc) 0

/-- Pure-kernel bitmask population count on bits `0..N-1`. -/
def maskPopcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (m % 2) + maskPopcount n (m / 2)

/-- Pure-kernel certified independent-set upper bound via exact branch-and-bound over bitmasks
    (`0 native_decide`, `0 Classical.choice`, universally proved sound in `bnb_no_indep_gt_sound`).
    Returns `true` iff EVERY independent subset of `cand` (with vertices `< N` and non-neighbor
    masks `nonAdj`) has cardinality `≤ budget`. -/
def bnbNoIndepGt (N : Nat) (nonAdj : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, budget, cand =>
    if maskPopcount N cand ≤ budget then true
    else if budget == 0 then false
    else
      match (List.range N).find? (fun v => cand.testBit v) with
      | none => true
      | some v =>
        let candWithoutV := cand ^^^ (1 <<< v)
        let candWithV := candWithoutV &&& nonAdj v
        bnbNoIndepGt N nonAdj fuel (budget - 1) candWithV &&
        bnbNoIndepGt N nonAdj fuel budget candWithoutV

/-- Subset containment of `A : Nat → Bool` inside bitmask `cand` on `[0, N)`. -/
def SubsetOfMask (N : Nat) (A : Nat → Bool) (cand : Nat) : Prop :=
  ∀ x < N, A x = true → cand.testBit x = true

theorem maskPopcount_ge_card (N : Nat) (A : Nat → Bool) (cand : Nat)
    (hsub : SubsetOfMask N A cand) :
    cardMod N A ≤ maskPopcount N cand := by
  have haux : ∀ (m : Nat) (A' : Nat → Bool) (c : Nat),
      (∀ x < m, A' x = true → c.testBit x = true) →
      sumRangeNat m (fun x => if A' x then 1 else 0) ≤ maskPopcount m c := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [sumRangeNat, sumListNat, maskPopcount]
    | succ m ih =>
      intro A' c hs
      unfold sumRangeNat
      have hr : List.range (m + 1) = 0 :: (List.range m).map Nat.succ := List.range_succ_eq_map
      rw [hr, sumListNat_cons, sumListNat_map]
      simp only [maskPopcount]
      have h0 : (if A' 0 then 1 else 0) ≤ c % 2 := by
        cases hA0 : A' 0 with
        | false => simp
        | true =>
          have htb := hs 0 (by omega) hA0
          rw [testBit_zero_eq_mod_two] at htb
          have : c % 2 = 1 := by simpa using htb
          simp [this]
      have htail : sumListNat (List.range m) (fun x => if A' x.succ then 1 else 0) ≤ maskPopcount m (c / 2) := by
        apply ih (fun x => A' x.succ) (c / 2)
        intro x hx hAx
        have htb := hs (x + 1) (by omega) hAx
        have hdiv : (c / 2).testBit x = c.testBit (x + 1) := by
          have : c / 2 = c >>> 1 := by simp [Nat.shiftRight_eq_div_pow]
          rw [this, Nat.testBit_shiftRight, Nat.add_comm]
        rw [hdiv]; exact htb
      omega
  exact haux N A cand hsub

theorem testBit_one_shiftLeft (u x : Nat) : (1 <<< u).testBit x = decide (x = u) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hle : u ≤ x
    · have hpos : 0 < x - u := by omega
      have htb1 : Nat.testBit 1 (x - u) = false := by
        match hm : x - u with
        | 0 => omega
        | k + 1 =>
          have hlt : 1 < 2 ^ (k + 1) := by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
            rw [Nat.pow_succ]; omega
          exact Nat.testBit_lt_two_pow hlt
      simp [hxu, hle, htb1]
    · simp [hxu, hle]

theorem foldl_or_shiftLeft_testBit (l : List Nat) (P : Nat → Bool) (init : Nat) (x : Nat) :
    (l.foldl (fun acc u => if P u then acc ||| (1 <<< u) else acc) init).testBit x =
    (init.testBit x || (decide (x ∈ l) && P x)) := by
  induction l generalizing init with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons]
    cases hPu : P u with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih init]
      by_cases hxu : x = u
      · subst hxu; simp [hPu]
      · simp [hxu]
    | true =>
      simp only [ite_true]
      rw [ih (init ||| (1 <<< u)), Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hxu : x = u
      · subst hxu; simp [hPu]
      · simp [hxu]

theorem cubeNonAdjMask_testBit (N v x : Nat) (hx : x < N) :
    (cubeNonAdjMask N v).testBit x =
    (decide (x ≠ v) && !isCubicDiff N (cyclicDiff N x v) && !isCubicDiff N (cyclicDiff N v x)) := by
  unfold cubeNonAdjMask
  rw [foldl_or_shiftLeft_testBit]
  have hmem : x ∈ List.range N := List.mem_range.mpr hx
  simp only [Nat.zero_testBit, Bool.false_or, hmem, decide_true, Bool.true_and]
  by_cases hxv : x = v
  · subst hxv; simp
  · have hne : (x != v) = true := bne_iff_ne.mpr hxv
    simp [hxv, hne]

theorem cardMod_remove_one (N v : Nat) (hv : v < N) (A : Nat → Bool) (hAv : A v = true) :
    cardMod N (fun x => if x == v then false else A x) + 1 = cardMod N A := by
  unfold cardMod sumRangeNat
  have hint :
      (sumListNat (List.range N) (fun x => if (if x == v then false else A x) then 1 else 0) : Int) + 1 =
      (sumListNat (List.range N) (fun x => if A x then 1 else 0) : Int) := by
    rw [← sumListInt_ofNat, ← sumListInt_ofNat]
    have h1 : (1 : Int) = sumListInt (List.range N) (fun x => if x = v then 1 else 0) :=
      (sumListInt_single (List.range N) v 1 (List.mem_range.mpr hv) List.nodup_range).symm
    rw [h1, ← sumListInt_add]
    apply sumListInt_congr; intro x _
    by_cases hxv : x = v
    · subst hxv; simp [hAv]
    · cases A x <;> simp [hxv]
  dsimp only at hint ⊢
  omega

theorem cardMod_eq_zero_of_no_bit (N cand : Nat) (A : Nat → Bool)
    (hsub : SubsetOfMask N A cand)
    (hno : ∀ v < N, cand.testBit v = false) :
    cardMod N A = 0 := by
  unfold cardMod sumRangeNat
  have hz : ∀ x ∈ List.range N, (if A x then 1 else 0) = 0 := by
    intro x hx
    cases hAx : A x with
    | false => rfl
    | true =>
      have htb := hsub x (List.mem_range.mp hx) hAx
      rw [hno x (List.mem_range.mp hx)] at htb; cases htb
  rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero]

/-- **Universal Soundness Theorem for Pure-Kernel Branch-and-Bound Certification (`0 native_decide`):** -/
theorem bnb_no_indep_gt_sound (N : Nat) (nonAdj : Nat → Nat)
    (hnonAdj : ∀ A : Nat → Bool, IsDiffFreeMod N (isCubicDiff N) A →
      ∀ v < N, A v = true → ∀ x < N, A x = true → x ≠ v → (nonAdj v).testBit x = true) :
    ∀ (fuel budget cand : Nat),
      bnbNoIndepGt N nonAdj fuel budget cand = true →
      ∀ A : Nat → Bool, IsDiffFreeMod N (isCubicDiff N) A →
        SubsetOfMask N A cand → cardMod N A ≤ budget := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro budget cand hbnb A hfree hsub
    simp only [bnbNoIndepGt] at hbnb
    by_cases hpop : maskPopcount N cand ≤ budget
    · exact Nat.le_trans (maskPopcount_ge_card N A cand hsub) hpop
    · simp only [hpop, ite_false] at hbnb
      by_cases hb0 : budget = 0
      · simp [hb0] at hbnb
      · have hb0_f : (budget == 0) = false := beq_false_of_ne hb0
        simp only [hb0_f, Bool.false_eq_true, ite_false] at hbnb
        cases hfind : (List.range N).find? (fun v => cand.testBit v) with
        | none =>
          have h0 : cardMod N A = 0 := by
            apply cardMod_eq_zero_of_no_bit N cand A hsub
            intro v hv
            have hnf := List.find?_eq_none.mp hfind v (List.mem_range.mpr hv)
            cases htb : cand.testBit v <;> simp_all
          omega
        | some v =>
          rw [hfind] at hbnb
          have hv_tb : cand.testBit v = true := by have := List.find?_some hfind; exact this
          have hv_mem : v ∈ List.range N := List.mem_of_find?_eq_some hfind
          have hv_lt : v < N := List.mem_range.mp hv_mem
          have hand := (Bool.and_eq_true _ _).mp hbnb
          cases hAv : A v with
          | false =>
            -- Branch 2: `v ∉ A`, so `A ⊆ cand ^^^ (1 <<< v)`!
            apply ih budget (cand ^^^ (1 <<< v)) hand.2 A hfree
            intro x hx hAx
            have hne : x ≠ v := fun h => by rw [h, hAv] at hAx; cases hAx
            rw [Nat.testBit_xor, testBit_one_shiftLeft, hsub x hx hAx]
            simp [hne]
          | true =>
            -- Branch 1: `v ∈ A`, so `A' := A \ {v}` lies inside `(cand ^^^ (1 <<< v)) &&& nonAdj v`!
            let A' : Nat → Bool := fun x => if x == v then false else A x
            have hfree' : IsDiffFreeMod N (isCubicDiff N) A' := by
              intro x hx y hy hAx hAy hxy
              have hAx' : A x = true := by
                dsimp [A'] at hAx; by_cases h : x = v <;> simp_all
              have hAy' : A y = true := by
                dsimp [A'] at hAy; by_cases h : y = v <;> simp_all
              exact hfree x hx y hy hAx' hAy' hxy
            have hsub' : SubsetOfMask N A' ((cand ^^^ (1 <<< v)) &&& nonAdj v) := by
              intro x hx hAx'
              have hne : x ≠ v := fun h => by subst h; simp [A'] at hAx'
              have hAx : A x = true := by dsimp [A'] at hAx'; simp [hne] at hAx'; exact hAx'
              rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft,
                  hsub x hx hAx, hnonAdj A hfree v hv_lt hAv x hx hAx hne]
              simp [hne]
            have hrec := ih (budget - 1) ((cand ^^^ (1 <<< v)) &&& nonAdj v) hand.1 A' hfree' hsub'
            have hrem := cardMod_remove_one N v hv_lt A hAv
            dsimp only [A'] at hrec
            omega

/-- Translation-invariance wrapper: to prove `cardMod N A ≤ m` (`m ≥ 1`) for EVERY
    cubic-difference-free subset `A ⊆ ℤ/Nℤ`, it suffices to check `bnbNoIndepGt` starting
    at `0 ∈ A` with remaining budget `m - 1` and candidate mask `cubeNonAdjMask N 0`! -/
theorem cubic_upper_bound_of_bnb (N m fuel : Nat) (hN : 0 < N) (hm : 1 ≤ m)
    (hcert : bnbNoIndepGt N (cubeNonAdjMask N) fuel (m - 1) (cubeNonAdjMask N 0) = true) :
    ∀ A : Nat → Bool, IsDiffFreeMod N (isCubicDiff N) A → cardMod N A ≤ m := by
  intro A hfree
  by_cases hemp : (List.range N).any A = false
  · -- `A` is empty on `[0, N)`, so `cardMod N A = 0 ≤ m`!
    have h0 : cardMod N A = 0 := by
      unfold cardMod sumRangeNat
      have hz : ∀ x ∈ List.range N, (if A x then 1 else 0) = 0 := by
        intro x hx
        cases hAx : A x with
        | false => rfl
        | true =>
          have := List.any_eq_true.mpr ⟨x, hx, hAx⟩
          rw [hemp] at this; cases this
      rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero]
    omega
  · -- `A` is nonempty: pick `a0 < N` with `A a0 = true` and shift `B(x) := A((x + a0) % N)`!
    have hany : (List.range N).any A = true := by
      cases h : (List.range N).any A <;> simp_all
    rcases List.any_eq_true.mp hany with ⟨a0, ha0_mem, ha0_true⟩
    have ha0 : a0 < N := List.mem_range.mp ha0_mem
    let B : Nat → Bool := fun x => A ((x + a0) % N)
    have hB_card : cardMod N B = cardMod N A := by
      unfold cardMod sumRangeNat
      have hint : (sumListNat (List.range N) (fun x => if B x then 1 else 0) : Int) =
          (sumListNat (List.range N) (fun x => if A x then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat]
        apply sumListInt_bij (List.range N) (List.range N)
          (fun x => (x + a0) % N) (fun y => cyclicDiff N y a0)
        · exact List.nodup_range
        · exact List.nodup_range
        · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
        · intro y _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
        · intro x hx
          have hxlt := List.mem_range.mp hx
          unfold cyclicDiff; rw [Nat.mod_eq_of_lt ha0]
          by_cases hsum : x + a0 < N
          · rw [Nat.mod_eq_of_lt hsum]
            have : x + a0 + N - a0 = x + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
          · rw [add_mod_sub_of_ge hxlt ha0 hsum]
            have : x + a0 - N + N - a0 = x := by omega
            rw [this, Nat.mod_eq_of_lt hxlt]
        · intro y hy
          have hylt := List.mem_range.mp hy
          unfold cyclicDiff; rw [Nat.mod_eq_of_lt ha0]
          have h1 : ((y + N - a0) % N + a0) % N = (y + N - a0 + a0) % N := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : y + N - a0 + a0 = y + N := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
        · intro x _; rfl
      omega
    have hB_free : IsDiffFreeMod N (isCubicDiff N) B := by
      intro x hx y hy hBx hBy hxy
      have hne_sh : (x + a0) % N ≠ (y + a0) % N := by
        intro heq
        have hcd := cyclicDiff_ne_zero hx hy hxy
        -- Both shifts equal mod N implies `x = y` since `x, y < N`
        have h1 : ((x + a0) % N + (N - a0)) % N = x := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : x + a0 + (N - a0) = x + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have h2 : ((y + a0) % N + (N - a0)) % N = y := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : y + a0 + (N - a0) = y + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        rw [heq] at h1; exact hxy (h1.symm.trans h2)
      have hdiff_eq : cyclicDiff N ((x + a0) % N) ((y + a0) % N) = cyclicDiff N x y := by
        unfold cyclicDiff
        rw [Nat.mod_mod, Nat.mod_eq_of_lt hy]
        -- Compare `(x + a0) % N + N - (y + a0) % N` mod `N` with `x + N - y` mod `N`
        have hcase : ∀ u < N, (u + a0) % N = if u + a0 < N then u + a0 else u + a0 - N := by
          intro u hu; split
          · next h => exact Nat.mod_eq_of_lt h
          · next h => exact add_mod_sub_of_ge hu ha0 h
        rw [hcase x hx, hcase y hy]
        by_cases h1 : x + a0 < N <;> by_cases h2 : y + a0 < N
        · simp only [h1, h2, ite_true]
          have : x + a0 + N - (y + a0) = x + N - y := by omega
          rw [this]
        · simp only [h1, h2, ite_true, ite_false]
          have : x + a0 + N - (y + a0 - N) = (x + N - y) + N := by omega
          rw [this, Nat.add_mod_right]
        · simp only [h1, h2, ite_true, ite_false]
          have : (x + a0 - N) + N - (y + a0) + N = x + N - y := by omega
          have hge : y + a0 ≤ (x + a0 - N) + N := by omega
          have hsub : x + N - y = ((x + a0 - N) + N - (y + a0)) + N := by omega
          rw [hsub, Nat.add_mod_right]
        · simp only [h1, h2, ite_false]
          have : x + a0 - N + N - (y + a0 - N) = x + N - y := by omega
          rw [this]
      rw [← hdiff_eq]
      exact hfree ((x + a0) % N) (Nat.mod_lt _ hN) ((y + a0) % N) (Nat.mod_lt _ hN) hBx hBy hne_sh
    have hB0 : B 0 = true := by dsimp [B]; rw [Nat.zero_add, Nat.mod_eq_of_lt ha0]; exact ha0_true
    let B' : Nat → Bool := fun x => if x == 0 then false else B x
    have hB'_free : IsDiffFreeMod N (isCubicDiff N) B' := by
      intro x hx y hy hBx hBy hxy
      have hBx' : B x = true := by dsimp [B'] at hBx; by_cases h : x = 0 <;> simp_all
      have hBy' : B y = true := by dsimp [B'] at hBy; by_cases h : y = 0 <;> simp_all
      exact hB_free x hx y hy hBx' hBy' hxy
    have hnonAdj_ok : ∀ C : Nat → Bool, IsDiffFreeMod N (isCubicDiff N) C →
        ∀ v < N, C v = true → ∀ x < N, C x = true → x ≠ v → (cubeNonAdjMask N v).testBit x = true := by
      intro C hCf v hv hCv x hx hCx hne
      rw [cubeNonAdjMask_testBit N v x hx]
      have h1 := hCf x hx v hv hCx hCv hne
      have h2 := hCf v hv x hx hCv hCx (fun h => hne h.symm)
      simp [hne, h1, h2]
    have hB'_sub : SubsetOfMask N B' (cubeNonAdjMask N 0) := by
      intro x hx hBx'
      have hne0 : x ≠ 0 := fun h => by subst h; simp [B'] at hBx'
      have hBx : B x = true := by dsimp [B'] at hBx'; simp [hne0] at hBx'; exact hBx'
      exact hnonAdj_ok B hB_free 0 hN hB0 x hx hBx hne0
    have hbound := bnb_no_indep_gt_sound N (cubeNonAdjMask N) hnonAdj_ok fuel (m - 1)
      (cubeNonAdjMask N 0) hcert B' hB'_free hB'_sub
    have hrem := cardMod_remove_one N 0 hN B hB0
    dsimp only [B'] at hbound
    omega

/-- Pure-kernel witness verifier: checks a concrete list `W` has `cardMod N (· ∈ W) = m`
    and `IsDiffFreeMod N (isCubicDiff N) (· ∈ W)`. -/
def isDiffFreeListCheck (N : Nat) (W : List Nat) : Bool :=
  W.all (fun x => decide (x < N)) &&
  W.all (fun x => W.all (fun y => if x == y then true else !isCubicDiff N (cyclicDiff N x y)))

theorem isDiffFreeListCheck_sound (N : Nat) (W : List Nat)
    (hok : isDiffFreeListCheck N W = true) :
    IsDiffFreeMod N (isCubicDiff N) (fun x => W.contains x) := by
  intro x _ y _ hAx hAy hxy
  have hp := (Bool.and_eq_true _ _).mp hok
  have hx_mem : x ∈ W := List.contains_iff_mem.mp hAx
  have hy_mem : y ∈ W := List.contains_iff_mem.mp hAy
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hp.2 x hx_mem) y hy_mem
  have hne_b : (x == y) = false := beq_false_of_ne hxy
  rw [hne_b] at hall
  simp only [Bool.false_eq_true, ite_false] at hall
  cases hc : isCubicDiff N (cyclicDiff N x y) <;> simp_all

/-- Helper: when every nonzero residue `< N` IS a cube mod `N`, `r_cube(ℤ/Nℤ) = 1`! -/
theorem exact_cubic_eq_one_of_all_cubes (N : Nat) (hN : 1 ≤ N)
    (hall : (List.range N).all (fun d => if d == 0 then true else isCubicDiff N d) = true) :
    ExactCubicExtremal N 1 := by
  refine ⟨⟨fun x => x == 0, ?_, ?_⟩, ?_⟩
  · unfold cardMod sumRangeNat
    have hint : (sumListNat (List.range N) (fun x => if (x == 0) = true then 1 else 0) : Int) = 1 := by
      rw [← sumListInt_ofNat]
      have hpt : ∀ x ∈ List.range N, ((if (x == 0) = true then 1 else 0 : Nat) : Int) =
          if x = 0 then 1 else 0 := by
        intro x _; by_cases hx : x = 0 <;> simp [hx]
      rw [sumListInt_congr hpt]
      exact sumListInt_single (List.range N) 0 1 (List.mem_range.mpr hN) List.nodup_range
    dsimp only at hint ⊢
    omega
  · intro x _ y _ hAx hAy hxy
    have hx0 : x = 0 := by simpa using hAx
    have hy0 : y = 0 := by simpa using hAy
    exact absurd (hx0.trans hy0.symm) hxy
  · intro A hfree
    apply square_diff_free_le_one_of_minus_one_nonsquare N (isCubicDiff N) A _ hfree
    intro d hd0 hdN
    left
    have h1 := List.all_eq_true.mp hall d (List.mem_range.mpr hdN)
    have hne : (d == 0) = false := beq_false_of_ne (by omega)
    rw [hne] at h1; simpa using h1

/-- Pure-kernel exact cubic-Sárközy extremals for the first four primes `p ≡ 1 (mod 3)`:
    `r_cube(𝔽_7) = 3`, `r_cube(𝔽_13) = 4`, `r_cube(𝔽_19) = 4`, and `r_cube(𝔽_31) = 6`
    (the first prime where the extremal witness `[0, 3, 6, 12, 17, 24]` is non-AP!). -/
theorem exact_cubic_p7 : ExactCubicExtremal 7 3 :=
  ⟨⟨fun x => [0, 2, 4].contains x, by decide,
    isDiffFreeListCheck_sound 7 [0, 2, 4] (by decide)⟩,
   cubic_upper_bound_of_bnb 7 3 8 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_p13 : ExactCubicExtremal 13 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 13 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 13 4 14 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_p19 : ExactCubicExtremal 19 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 19 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 19 4 20 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_p31 : ExactCubicExtremal 31 6 :=
  ⟨⟨fun x => [0, 3, 6, 12, 17, 24].contains x, by decide,
    isDiffFreeListCheck_sound 31 [0, 3, 6, 12, 17, 24] (by decide)⟩,
   cubic_upper_bound_of_bnb 31 6 32 (by omega) (by omega) (by decide)⟩

/-- Pure-kernel exact cyclic cubic-Sárközy phase-transition table across `N = 8..18` and `N = 25`:
    proving sharp oscillations `4, 4, 1, 1, 2, 4, 3, 1, 4, 1, 4` and the prime-square jump `r_cube(ℤ/25ℤ) = 5`! -/
theorem exact_cubic_N8 : ExactCubicExtremal 8 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 8 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 8 4 9 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N9 : ExactCubicExtremal 9 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 9 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 9 4 10 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N10 : ExactCubicExtremal 10 1 :=
  exact_cubic_eq_one_of_all_cubes 10 (by omega) (by decide)

theorem exact_cubic_N11 : ExactCubicExtremal 11 1 :=
  exact_cubic_eq_one_of_all_cubes 11 (by omega) (by decide)

theorem exact_cubic_N12 : ExactCubicExtremal 12 2 :=
  ⟨⟨fun x => [0, 2].contains x, by decide,
    isDiffFreeListCheck_sound 12 [0, 2] (by decide)⟩,
   cubic_upper_bound_of_bnb 12 2 13 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N14 : ExactCubicExtremal 14 3 :=
  ⟨⟨fun x => [0, 2, 4].contains x, by decide,
    isDiffFreeListCheck_sound 14 [0, 2, 4] (by decide)⟩,
   cubic_upper_bound_of_bnb 14 3 15 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N15 : ExactCubicExtremal 15 1 :=
  exact_cubic_eq_one_of_all_cubes 15 (by omega) (by decide)

theorem exact_cubic_N16 : ExactCubicExtremal 16 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 16 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 16 4 17 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N17 : ExactCubicExtremal 17 1 :=
  exact_cubic_eq_one_of_all_cubes 17 (by omega) (by decide)

theorem exact_cubic_N18 : ExactCubicExtremal 18 4 :=
  ⟨⟨fun x => [0, 2, 4, 6].contains x, by decide,
    isDiffFreeListCheck_sound 18 [0, 2, 4, 6] (by decide)⟩,
   cubic_upper_bound_of_bnb 18 4 19 (by omega) (by omega) (by decide)⟩

theorem exact_cubic_N25 : ExactCubicExtremal 25 5 :=
  ⟨⟨fun x => [0, 5, 10, 15, 20].contains x, by decide,
    isDiffFreeListCheck_sound 25 [0, 5, 10, 15, 20] (by decide)⟩,
   cubic_upper_bound_of_bnb 25 5 26 (by omega) (by omega) (by decide)⟩

/-- Bundled exact cubic-Sárközy classification across all 15 moduli (`N = 7..19`, `25`, `31`). -/
theorem exact_cubic_sarkozy_15_moduli :
    ExactCubicExtremal 7 3 ∧ ExactCubicExtremal 8 4 ∧ ExactCubicExtremal 9 4 ∧
    ExactCubicExtremal 10 1 ∧ ExactCubicExtremal 11 1 ∧ ExactCubicExtremal 12 2 ∧
    ExactCubicExtremal 13 4 ∧ ExactCubicExtremal 14 3 ∧ ExactCubicExtremal 15 1 ∧
    ExactCubicExtremal 16 4 ∧ ExactCubicExtremal 17 1 ∧ ExactCubicExtremal 18 4 ∧
    ExactCubicExtremal 19 4 ∧ ExactCubicExtremal 25 5 ∧ ExactCubicExtremal 31 6 :=
  ⟨exact_cubic_p7, exact_cubic_N8, exact_cubic_N9, exact_cubic_N10, exact_cubic_N11,
   exact_cubic_N12, exact_cubic_p13, exact_cubic_N14, exact_cubic_N15, exact_cubic_N16,
   exact_cubic_N17, exact_cubic_N18, exact_cubic_p19, exact_cubic_N25, exact_cubic_p31⟩

end OmniFrontier.BochnerDelsarte
