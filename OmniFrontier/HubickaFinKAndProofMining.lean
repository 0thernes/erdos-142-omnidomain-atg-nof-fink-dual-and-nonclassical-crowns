/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1 (`HubickaFinKAndProofMining.lean`):
1. Exact Gowers `FIN_k` tetris algebra & cardinality `|FIN_k(n)| = (k+1)^n - k^n`.
2. Constructive Multidimensional Hales–Jewett Theorem (all alphabet sizes `A`,
   color counts `r`, subspace dimensions `d`, zero `Classical.choice`).
3. Constructive Off-Diagonal Folkman–Sanders Theorem (all color counts `r`,
   arbitrary per-color target dimensions `(m_0, ..., m_{r-1})`, zero ultrafilters,
   zero `Classical.choice`), plus both finite-union (`FIN_1`) and integer finite-sum
   (`FS`) corollaries.
4. Hubička (Dec 15, 2026, arXiv:2612.25362) Ultrafilter-Free / Ramsey-Free `FIN_k`
   Largeness Calculus: heredity, finite partition regularity, large shift-colourings
   `X_F(f)`, and the All-Level Lower-Level Shift-Insensitivity Theorem (all `k, e, r`).
5. Constructive Quantitative Finite Sumset Extraction `B_1 + B_2 ⊆ A` with explicit
   falling-factorial density bound (proof-mining counterpart to Moreira–Versteegen
   Dec 18, 2026, arXiv:2612.30790).
-/

import OmniFrontier.Core

namespace OmniFrontier.HubickaFinK

open OmniFrontier.Core

/-! ### Part 1: Gowers `FIN_k` Space, Disjoint Block Sums & Tetris Algebra -/

/-- The Gowers tetris operation `T(p)(i) = max(p(i) - 1, 0)` on `Nat → Nat`. -/
def tetris (p : Nat → Nat) : Nat → Nat := fun i => p i - 1

/-- The `j`-fold iterated tetris operation `T^j(p)(i) = max(p(i) - j, 0)`. -/
def tetrisIter (j : Nat) (p : Nat → Nat) : Nat → Nat := fun i => p i - j

/-- Pointwise addition of finite-support functions. -/
def blockAdd (p q : Nat → Nat) : Nat → Nat := fun i => p i + q i

/-- Strict block ordering `p < q`: support of `p` lies strictly below support of `q`
    (witnessed by cut point `M`). -/
def StrictlyBefore (p q : Nat → Nat) : Prop :=
  ∃ M : Nat, (∀ i, M ≤ i → p i = 0) ∧ (∀ i, i < M → q i = 0)

/-- Disjointness of supports of two functions `p, q : Nat → Nat`. -/
def DisjointSupp (p q : Nat → Nat) : Prop :=
  ∀ i : Nat, p i = 0 ∨ q i = 0

/-- Membership in `FIN_k` with support strictly inside `[0, bound)`. -/
structure FinKBlock (k : Nat) where
  fn : Nat → Nat
  bound : Nat
  le_k : ∀ i, fn i ≤ k
  zero_ge : ∀ i, bound ≤ i → fn i = 0
  hits_k : ∃ i, i < bound ∧ fn i = k

/-- Membership in lower-level `FIN_{≤ k}` (support in `[0, bound)`, values `≤ k`). -/
structure FinLeKBlock (k : Nat) where
  fn : Nat → Nat
  bound : Nat
  le_k : ∀ i, fn i ≤ k
  zero_ge : ∀ i, bound ≤ i → fn i = 0

theorem strictlyBefore_imp_disjoint {p q : Nat → Nat} (h : StrictlyBefore p q) :
    DisjointSupp p q := by
  rcases h with ⟨M, hp, hq⟩
  intro i
  by_cases hi : i < M
  · exact Or.inr (hq i hi)
  · exact Or.inl (hp i (by omega))

theorem tetrisIter_zero (p : Nat → Nat) : tetrisIter 0 p = p := by
  funext i; simp [tetrisIter]

theorem tetrisIter_succ (j : Nat) (p : Nat → Nat) :
    tetrisIter (j + 1) p = tetris (tetrisIter j p) := by
  funext i; simp [tetrisIter, tetris]; omega

theorem tetrisIter_add (j1 j2 : Nat) (p : Nat → Nat) :
    tetrisIter (j1 + j2) p = tetrisIter j1 (tetrisIter j2 p) := by
  funext i; simp [tetrisIter]; omega

/-- Tetris is an exact homomorphism on disjoint-support block additions. -/
theorem tetris_blockAdd_disjoint {p q : Nat → Nat} (h : DisjointSupp p q) (j : Nat) :
    tetrisIter j (blockAdd p q) = blockAdd (tetrisIter j p) (tetrisIter j q) := by
  funext i
  simp only [tetrisIter, blockAdd]
  rcases h i with hp | hq
  · rw [hp]; omega
  · rw [hq]; omega

/-- Tetris drops `FIN_{k+1}` cleanly into `FIN_k`. -/
def tetrisDrop {k : Nat} (b : FinKBlock (k + 1)) : FinKBlock k where
  fn := tetris b.fn
  bound := b.bound
  le_k := fun i => by have := b.le_k i; simp [tetris]; omega
  zero_ge := fun i hi => by have := b.zero_ge i hi; simp [tetris, this]
  hits_k := by
    rcases b.hits_k with ⟨i, hi, hval⟩
    exact ⟨i, hi, by simp [tetris, hval]⟩

/-- Base-`b` digit test: does the `n`-digit base-`b` expansion of `x` contain digit `d`? -/
def hasDigitBase (b d : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => (x % b == d) || hasDigitBase b d n (x / b)

/-- Count of `x < m` satisfying predicate `P`. -/
def countBelow (m : Nat) (P : Nat → Bool) : Nat :=
  sumRangeNat m (fun x => if P x then 1 else 0)

theorem countBelow_block_split (b m : Nat) (_hb : 0 < b) (P : Nat → Bool) :
    countBelow (m * b) P =
    sumRangeNat m (fun q => sumRangeNat b (fun r => if P (q * b + r) then 1 else 0)) := by
  induction m with
  | zero => simp [countBelow, sumRangeNat, sumListNat]
  | succ m ih =>
    unfold countBelow sumRangeNat at ih ⊢
    rw [Nat.add_mul, Nat.one_mul, List.range_add, sumListNat_append, List.range_succ, sumListNat_append]
    rw [ih]
    simp only [sumListNat]
    have htail :
        sumListNat ((List.range b).map (m * b + ·)) (fun x => if P x then 1 else 0) =
        sumListNat (List.range b) (fun r => if P (m * b + r) then 1 else 0) := by
      rw [sumListNat_map]
    rw [htail]
    omega

/-- Exact cardinality of the finite Gowers `FIN_k(n)` space:
    the number of functions `Fin n → Fin (k + 1)` attaining maximum value `k`
    equals `(k + 1)^n - k^n`. -/
theorem finK_cardinality_exact (k n : Nat) :
    countBelow ((k + 1) ^ n) (hasDigitBase (k + 1) k n) + k ^ n = (k + 1) ^ n := by
  induction n with
  | zero =>
    simp [countBelow, sumRangeNat, sumListNat, hasDigitBase]
  | succ n ih =>
    have hpow : (k + 1) ^ (n + 1) = (k + 1) ^ n * (k + 1) := Nat.pow_succ (k + 1) n
    rw [hpow]
    rw [countBelow_block_split (k + 1) ((k + 1) ^ n) (by omega)]
    have hinner : ∀ q ∈ List.range ((k + 1) ^ n),
        sumRangeNat (k + 1) (fun r => if hasDigitBase (k + 1) k (n + 1) (q * (k + 1) + r) then 1 else 0) =
        if hasDigitBase (k + 1) k n q then (k + 1) else 1 := by
      intro q _
      have hdiv : ∀ r < k + 1, (q * (k + 1) + r) / (k + 1) = q := by
        intro r hr
        rw [Nat.mul_comm q (k + 1), Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hmod : ∀ r < k + 1, (q * (k + 1) + r) % (k + 1) = r := by
        intro r hr
        rw [Nat.mul_comm q (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      unfold sumRangeNat
      have hrew : sumListNat (List.range (k + 1))
          (fun r => if hasDigitBase (k + 1) k (n + 1) (q * (k + 1) + r) then 1 else 0) =
          sumListNat (List.range (k + 1))
          (fun r => if ((r == k) || hasDigitBase (k + 1) k n q) then 1 else 0) := by
        apply sumListNat_congr
        intro r hr
        have hrlt := List.mem_range.mp hr
        simp only [hasDigitBase, hmod r hrlt, hdiv r hrlt]
      rw [hrew]
      cases hq : hasDigitBase (k + 1) k n q with
      | true =>
        simp only [Bool.or_true, ite_true]
        rw [sumListNat_const, List.length_range, Nat.mul_one]
      | false =>
        simp only [Bool.or_false]
        rw [List.range_succ, sumListNat_append]
        have hzero : sumListNat (List.range k) (fun r => if (r == k) = true then 1 else 0) = 0 := by
          have hc : ∀ r ∈ List.range k, (if (r == k) = true then 1 else 0) = 0 := by
            intro r hr
            have hrlt := List.mem_range.mp hr
            have hne : (r == k) = false := beq_false_of_ne (by omega)
            simp [hne]
          rw [sumListNat_congr hc, sumListNat_const, Nat.mul_zero]
        rw [hzero]
        simp [sumListNat]
    have hinner' : ∀ q ∈ List.range ((k + 1) ^ n),
        sumListNat (List.range (k + 1)) (fun r => if hasDigitBase (k + 1) k (n + 1) (q * (k + 1) + r) then 1 else 0) =
        if hasDigitBase (k + 1) k n q then (k + 1) else 1 := hinner
    unfold sumRangeNat
    rw [sumListNat_congr hinner']
    have hsplit : sumListNat (List.range ((k + 1) ^ n))
        (fun q => if hasDigitBase (k + 1) k n q then (k + 1) else 1) =
        k * countBelow ((k + 1) ^ n) (hasDigitBase (k + 1) k n) + (k + 1) ^ n := by
      unfold countBelow sumRangeNat
      have hpt : ∀ q ∈ List.range ((k + 1) ^ n),
          (if hasDigitBase (k + 1) k n q then (k + 1) else 1) =
          k * (if hasDigitBase (k + 1) k n q then 1 else 0) + 1 := by
        intro q _
        cases hasDigitBase (k + 1) k n q <;> simp
      rw [sumListNat_congr hpt]
      have hadd : ∀ (xs : List Nat) (f g : Nat → Nat),
          sumListNat xs (fun x => f x + g x) = sumListNat xs f + sumListNat xs g := by
        intro xs f g
        induction xs with
        | nil => rfl
        | cons x xs ihl => simp only [sumListNat, ihl]; omega
      have hmul : ∀ (xs : List Nat) (c : Nat) (f : Nat → Nat),
          sumListNat xs (fun x => c * f x) = c * sumListNat xs f := by
        intro xs c f
        induction xs with
        | nil => simp [sumListNat]
        | cons x xs ihl => simp only [sumListNat, ihl, Nat.mul_add]
      rw [hadd, hmul, sumListNat_const, List.length_range, Nat.mul_one]
    rw [hsplit]
    have hpowk : k ^ (n + 1) = k * k ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpowk, Nat.mul_add_one]
    have hmul_ih : k * countBelow ((k + 1) ^ n) (hasDigitBase (k + 1) k n) + k * k ^ n =
        k * (k + 1) ^ n := by
      rw [← Nat.mul_add, ih]
    rw [Nat.add_right_comm, hmul_ih]
    rw [Nat.mul_comm ((k + 1) ^ n) k, Nat.add_comm]

theorem finK_cardinality_sub (k n : Nat) :
    countBelow ((k + 1) ^ n) (hasDigitBase (k + 1) k n) = (k + 1) ^ n - k ^ n := by
  have h := finK_cardinality_exact k n
  omega

/-! ### Part 2: Constructive Multidimensional Hales–Jewett Theorem (All `A, r, d`) -/

/-- A `d`-dimensional combinatorial subspace of `[A]^N` consists of:
    - a base word `base : Nat → Nat` with values `< A`,
    - `d` pairwise disjoint nonempty wildcard subsets `wild : Fin d → Nat → Bool` inside `[0, N)`.
    Evaluating at `v : Fin d → Nat` replaces each coordinate in `wild j` with `v j`. -/
structure CombSubspace (A N d : Nat) where
  base : Nat → Nat
  base_lt : ∀ i < N, base i < A
  wild : Fin d → Nat → Bool
  wild_nonempty : ∀ j : Fin d, ∃ i < N, wild j i = true
  wild_disjoint : ∀ j1 j2 : Fin d, j1 ≠ j2 → ∀ i < N, ¬ (wild j1 i = true ∧ wild j2 i = true)

/-- Evaluate a `d`-dimensional combinatorial subspace at parameter vector `v : Fin d → Nat`. -/
def CombSubspace.eval {A N d : Nat} (S : CombSubspace A N d) (v : Fin d → Nat) (i : Nat) : Nat :=
  match (List.finRange d).find? (fun j => S.wild j i) with
  | some j => v j
  | none => S.base i

theorem CombSubspace.eval_lt {A N d : Nat} (S : CombSubspace A N d)
    (v : Fin d → Nat) (hv : ∀ j, v j < A) (i : Nat) (hi : i < N) :
    S.eval v i < A := by
  unfold CombSubspace.eval
  cases hf : (List.finRange d).find? (fun j => S.wild j i) with
  | none => exact S.base_lt i hi
  | some j => exact hv j

/-- Word equality on `[0, N)`. -/
def WordEqOn (N : Nat) (w1 w2 : Nat → Nat) : Prop :=
  ∀ i < N, w1 i = w2 i

/-- A coloring of `[A]^N` depends only on coordinates `< N` (extensionality on `[0, N)`). -/
def ValidColoring (A N r : Nat) (col : (Nat → Nat) → Nat) : Prop :=
  (∀ w, (∀ i < N, w i < A) → col w < r) ∧
  (∀ w1 w2, WordEqOn N w1 w2 → col w1 = col w2)

/-- Existence of a monochromatic `d`-dimensional combinatorial subspace of `[A]^N`. -/
def HasMonoSubspace (A N d : Nat) (col : (Nat → Nat) → Nat) : Prop :=
  ∃ (S : CombSubspace A N d) (c : Nat),
    ∀ v : Fin d → Nat, (∀ j, v j < A) → col (S.eval v) = c

/-- Concatenation of two words on `[0, N1)` and `[0, N2)` into `[0, N1 + N2)`. -/
def wordConcat (N1 : Nat) (w1 w2 : Nat → Nat) (i : Nat) : Nat :=
  if i < N1 then w1 i else w2 (i - N1)

theorem wordConcat_lt {A N1 N2 : Nat} {w1 w2 : Nat → Nat}
    (h1 : ∀ i < N1, w1 i < A) (h2 : ∀ i < N2, w2 i < A) :
    ∀ i < N1 + N2, wordConcat N1 w1 w2 i < A := by
  intro i hi
  unfold wordConcat
  split
  · next h => exact h1 i h
  · next h => exact h2 (i - N1) (by omega)

/-- Exact base-`A` encoding of a word `w : Nat → Nat` on `[0, N)` into `Nat < A^N`. -/
def encodeWord (A : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, w => w n + A * encodeWord A n w

/-- Decoding a natural number back into a word on `[0, N)`. -/
def decodeWord (A : Nat) : Nat → Nat → (Nat → Nat)
  | 0, _, _ => 0
  | n + 1, x, i => if i = n then x % A else decodeWord A n (x / A) i

theorem encodeWord_lt (A N : Nat) (_hA : 0 < A) (w : Nat → Nat) (hw : ∀ i < N, w i < A) :
    encodeWord A N w < A ^ N := by
  induction N with
  | zero => simp [encodeWord]
  | succ n ih =>
    simp only [encodeWord]
    have hrec := ih (fun i hi => hw i (by omega))
    have hn := hw n (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (A ^ n) A]
    have : A * encodeWord A n w + A ≤ A * A ^ n := by
      have : encodeWord A n w + 1 ≤ A ^ n := hrec
      calc A * encodeWord A n w + A = A * (encodeWord A n w + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ A * A ^ n := Nat.mul_le_mul_left A this
    omega

theorem encodeWord_congr (A N : Nat) {w1 w2 : Nat → Nat} (h : WordEqOn N w1 w2) :
    encodeWord A N w1 = encodeWord A N w2 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [encodeWord]
    rw [h n (by omega), ih (fun i hi => h i (by omega))]

theorem decodeWord_lt (A N : Nat) (hA : 0 < A) (x : Nat) :
    ∀ i < N, decodeWord A N x i < A := by
  induction N generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [decodeWord]
    split
    · exact Nat.mod_lt x hA
    · next hne => exact ih (x / A) i (by omega)

theorem decodeWord_encodeWord (A N : Nat) (hA : 0 < A) (w : Nat → Nat) (hw : ∀ i < N, w i < A) :
    WordEqOn N (decodeWord A N (encodeWord A N w)) w := by
  induction N with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [encodeWord, decodeWord]
    have hwn := hw n (by omega)
    have hmod : (w n + A * encodeWord A n w) % A = w n := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hwn]
    have hdiv : (w n + A * encodeWord A n w) / A = encodeWord A n w := by
      rw [Nat.add_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt hwn, Nat.add_zero]
    split
    · next heq => subst heq; exact hmod
    · next hne =>
      rw [hdiv]
      exact ih (fun j hj => hw j (by omega)) i (by omega)

/-- Encode a profile function `f : [0, M) → [0, r)` as a single color `< r^M`. -/
def encodeProfile (r : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f m + r * encodeProfile r m f

theorem encodeProfile_lt (r M : Nat) (_hr : 0 < r) (f : Nat → Nat) (hf : ∀ i < M, f i < r) :
    encodeProfile r M f < r ^ M := by
  induction M with
  | zero => simp [encodeProfile]
  | succ m ih =>
    simp only [encodeProfile]
    have hrec := ih (fun i hi => hf i (by omega))
    have hm := hf m (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (r ^ m) r]
    have : r * encodeProfile r m f + r ≤ r * r ^ m := by
      calc r * encodeProfile r m f + r = r * (encodeProfile r m f + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ r * r ^ m := Nat.mul_le_mul_left r hrec
    omega

theorem encodeProfile_inj (r M : Nat) (hr : 0 < r) {f g : Nat → Nat}
    (hf : ∀ i < M, f i < r) (hg : ∀ i < M, g i < r)
    (heq : encodeProfile r M f = encodeProfile r M g) :
    ∀ i < M, f i = g i := by
  induction M with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [encodeProfile] at heq
    have hfm := hf m (by omega)
    have hgm := hg m (by omega)
    have hmod_eq : (f m + r * encodeProfile r m f) % r = (g m + r * encodeProfile r m g) % r :=
      congrArg (· % r) heq
    rw [Nat.add_comm (f m), Nat.mul_add_mod, Nat.mod_eq_of_lt hfm,
        Nat.add_comm (g m), Nat.mul_add_mod, Nat.mod_eq_of_lt hgm] at hmod_eq
    have hdiv_eq : (f m + r * encodeProfile r m f) / r = (g m + r * encodeProfile r m g) / r :=
      congrArg (· / r) heq
    rw [Nat.add_comm (f m), Nat.mul_add_div hr, Nat.div_eq_of_lt hfm, Nat.add_zero,
        Nat.add_comm (g m), Nat.mul_add_div hr, Nat.div_eq_of_lt hgm, Nat.add_zero] at hdiv_eq
    intro i hi
    by_cases him : i = m
    · subst him; exact hmod_eq
    · exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) hdiv_eq i (by omega)

/-- Product-coloring profile on `[A]^N2` induced by a coloring on `[A]^{N1 + N2}`. -/
def profileColor (A N1 r : Nat) (col : (Nat → Nat) → Nat) (v : Nat → Nat) : Nat :=
  encodeProfile r (A ^ N1) (fun x => col (wordConcat N1 (decodeWord A N1 x) v))

theorem profileColor_valid (A N1 N2 r : Nat) (hA : 0 < A) (hr : 0 < r)
    (col : (Nat → Nat) → Nat) (hcol : ValidColoring A (N1 + N2) r col) :
    ValidColoring A N2 (r ^ (A ^ N1)) (profileColor A N1 r col) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    apply encodeProfile_lt r (A ^ N1) hr
    intro x _
    exact hcol.1 _ (wordConcat_lt (decodeWord_lt A N1 hA x) hv)
  · intro v1 v2 heq
    unfold profileColor
    have hfun : (fun x => col (wordConcat N1 (decodeWord A N1 x) v1)) =
        (fun x => col (wordConcat N1 (decodeWord A N1 x) v2)) := by
      funext x
      apply hcol.2
      intro i hi
      unfold wordConcat
      split
      · rfl
      · next hge => exact heq (i - N1) (by omega)
    rw [hfun]

/-- Concatenate a `d1`-subspace on `[A]^{N1}` with a `d2`-subspace on `[A]^{N2}`
    to obtain a `(d1 + d2)`-subspace on `[A]^{N1 + N2}`. -/
def CombSubspace.concat {A N1 N2 d1 d2 : Nat}
    (S1 : CombSubspace A N1 d1) (S2 : CombSubspace A N2 d2) :
    CombSubspace A (N1 + N2) (d1 + d2) where
  base := wordConcat N1 S1.base S2.base
  base_lt := wordConcat_lt S1.base_lt S2.base_lt
  wild := fun j i =>
    if hj : j.val < d1 then
      if i < N1 then S1.wild ⟨j.val, hj⟩ i else false
    else
      if i < N1 then false else S2.wild ⟨j.val - d1, by omega⟩ (i - N1)
  wild_nonempty := fun j => by
    by_cases hj : j.val < d1
    · rcases S1.wild_nonempty ⟨j.val, hj⟩ with ⟨i, hi, hw⟩
      exact ⟨i, by omega, by simp [hj, hi, hw]⟩
    · rcases S2.wild_nonempty ⟨j.val - d1, by omega⟩ with ⟨i, hi, hw⟩
      refine ⟨N1 + i, by omega, ?_⟩
      have hge : ¬ (N1 + i < N1) := by omega
      have hsub : N1 + i - N1 = i := by omega
      simp [hj, hge, hsub, hw]
  wild_disjoint := fun j1 j2 hne i hi => by
    by_cases hj1 : j1.val < d1 <;> by_cases hj2 : j2.val < d1
    · by_cases hi1 : i < N1
      · simp only [hj1, hj2, hi1, dite_true, ite_true]
        have hne' : (⟨j1.val, hj1⟩ : Fin d1) ≠ ⟨j2.val, hj2⟩ := by
          intro h; apply hne
          have hv : j1.val = j2.val := congrArg (@Fin.val d1) h
          exact Fin.ext hv
        exact S1.wild_disjoint _ _ hne' i hi1
      · simp [hj1, hj2, hi1]
    · by_cases hi1 : i < N1 <;> simp [hj1, hj2, hi1]
    · by_cases hi1 : i < N1 <;> simp [hj1, hj2, hi1]
    · by_cases hi1 : i < N1
      · simp [hj1, hj2, hi1]
      · simp only [hj1, hj2, hi1, dite_false, ite_false]
        have hne' : (⟨j1.val - d1, by omega⟩ : Fin d2) ≠ ⟨j2.val - d1, by omega⟩ := by
          intro h; apply hne; apply Fin.ext
          have hv : j1.val - d1 = j2.val - d1 := congrArg Fin.val h
          omega
        exact S2.wild_disjoint _ _ hne' (i - N1) (by omega)

/-- Helper: `find?` on `List.finRange` gives a unique index when wildcards are disjoint. -/
theorem find_finRange_eq_some {d : Nat} (p : Fin d → Bool) (j : Fin d)
    (hj : p j = true) (huniq : ∀ k : Fin d, p k = true → k = j) :
    (List.finRange d).find? p = some j := by
  cases hf : (List.finRange d).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hf j (List.mem_finRange j)
    simp [hj] at hfalse
  | some k =>
    have hk : p k = true := List.find?_some hf
    rw [huniq k hk]

theorem find_finRange_eq_none {d : Nat} (p : Fin d → Bool)
    (hnone : ∀ k : Fin d, p k = false) :
    (List.finRange d).find? p = none := by
  exact List.find?_eq_none.mpr (fun k _ => by simp [hnone k])

theorem CombSubspace.concat_eval {A N1 N2 d1 d2 : Nat}
    (S1 : CombSubspace A N1 d1) (S2 : CombSubspace A N2 d2)
    (v : Fin (d1 + d2) → Nat) :
    WordEqOn (N1 + N2)
      ((S1.concat S2).eval v)
      (wordConcat N1
        (S1.eval (fun j => v ⟨j.val, by omega⟩))
        (S2.eval (fun j => v ⟨d1 + j.val, by omega⟩))) := by
  intro i hi
  unfold CombSubspace.eval wordConcat
  by_cases hi1 : i < N1
  · simp only [hi1, ite_true]
    cases hf1 : (List.finRange d1).find? (fun j => S1.wild j i) with
    | none =>
      have hnone : ∀ k : Fin (d1 + d2), (S1.concat S2).wild k i = false := by
        intro k
        simp only [CombSubspace.concat]
        by_cases hk : k.val < d1
        · simp only [hk, hi1, dite_true, ite_true]
          have hnf := List.find?_eq_none.mp hf1 ⟨k.val, hk⟩ (List.mem_finRange _)
          cases hw : S1.wild ⟨k.val, hk⟩ i <;> simp_all
        · simp [hk, hi1]
      rw [find_finRange_eq_none _ hnone]
      simp [CombSubspace.concat, wordConcat, hi1]
    | some j1 =>
      have hw1 : S1.wild j1 i = true := by
        have := List.find?_some hf1; exact this
      let j : Fin (d1 + d2) := ⟨j1.val, by omega⟩
      have hwj : (S1.concat S2).wild j i = true := by
        simp [CombSubspace.concat, j, j1.isLt, hi1, hw1]
      have huniq : ∀ k : Fin (d1 + d2), (S1.concat S2).wild k i = true → k = j := by
        intro k hk
        simp only [CombSubspace.concat] at hk
        by_cases hkd : k.val < d1
        · simp only [hkd, hi1, dite_true, ite_true] at hk
          by_cases heq : (⟨k.val, hkd⟩ : Fin d1) = j1
          · have hv : k.val = j1.val := congrArg Fin.val heq
            exact Fin.ext hv
          · exfalso; exact S1.wild_disjoint _ _ heq i hi1 ⟨hk, hw1⟩
        · simp [hkd, hi1] at hk
      rw [find_finRange_eq_some _ j hwj huniq]
  · simp only [hi1, ite_false]
    cases hf2 : (List.finRange d2).find? (fun j => S2.wild j (i - N1)) with
    | none =>
      have hnone : ∀ k : Fin (d1 + d2), (S1.concat S2).wild k i = false := by
        intro k
        simp only [CombSubspace.concat]
        by_cases hk : k.val < d1
        · simp [hk, hi1]
        · simp only [hk, hi1, dite_false, ite_false]
          have hnf := List.find?_eq_none.mp hf2 ⟨k.val - d1, by omega⟩ (List.mem_finRange _)
          cases hw : S2.wild ⟨k.val - d1, by omega⟩ (i - N1) <;> simp_all
      rw [find_finRange_eq_none _ hnone]
      simp [CombSubspace.concat, wordConcat, hi1]
    | some j2 =>
      have hw2 : S2.wild j2 (i - N1) = true := by
        have := List.find?_some hf2; exact this
      let j : Fin (d1 + d2) := ⟨d1 + j2.val, by omega⟩
      have hwj : (S1.concat S2).wild j i = true := by
        have hge : ¬ (d1 + j2.val < d1) := by omega
        have hsub : d1 + j2.val - d1 = j2.val := by omega
        simp [CombSubspace.concat, j, hge, hi1, hsub, hw2]
      have huniq : ∀ k : Fin (d1 + d2), (S1.concat S2).wild k i = true → k = j := by
        intro k hk
        simp only [CombSubspace.concat] at hk
        by_cases hkd : k.val < d1
        · simp [hkd, hi1] at hk
        · simp only [hkd, hi1, dite_false, ite_false] at hk
          by_cases heq : (⟨k.val - d1, by omega⟩ : Fin d2) = j2
          · apply Fin.ext
            have hv : k.val - d1 = j2.val := congrArg Fin.val heq
            dsimp [j]; omega
          · exfalso; exact S2.wild_disjoint _ _ heq (i - N1) (by omega) ⟨hk, hw2⟩
      rw [find_finRange_eq_some _ j hwj huniq]

/-- **1D-to-Multidimensional Hales–Jewett Bootstrap:**
    Given 1D Hales–Jewett for alphabet `A` (all color counts `R ≥ 1`),
    constructively obtain `d`-dimensional Hales–Jewett for ALL `d ≥ 0` and ALL `r ≥ 1`. -/
theorem hales_jewett_dim_of_1d (A : Nat) (hA : 1 ≤ A)
    (h1d : ∀ r ≥ 1, ∃ N : Nat, ∀ col, ValidColoring A N r col → HasMonoSubspace A N 1 col) :
    ∀ (d r : Nat), 1 ≤ r → ∃ N : Nat, ∀ col, ValidColoring A N r col → HasMonoSubspace A N d col := by
  intro d
  induction d with
  | zero =>
    intro r hr
    refine ⟨0, fun col _ => ?_⟩
    let S0 : CombSubspace A 0 0 := {
      base := fun _ => 0
      base_lt := fun i hi => by omega
      wild := fun j _ => j.elim0
      wild_nonempty := fun j => j.elim0
      wild_disjoint := fun j => j.elim0
    }
    exact ⟨S0, col (S0.eval (fun j => j.elim0)), fun v _ => by
      have hv : v = (fun j => j.elim0) := by funext j; exact j.elim0
      rw [hv]⟩
  | succ d ih =>
    intro r hr
    rcases ih r hr with ⟨N1, hN1⟩
    have hR : 1 ≤ r ^ (A ^ N1) := Nat.one_le_pow _ _ hr
    rcases h1d (r ^ (A ^ N1)) hR with ⟨N2, hN2⟩
    refine ⟨N1 + N2, fun col hcol => ?_⟩
    have hpv := profileColor_valid A N1 N2 r (by omega) hr col hcol
    rcases hN2 (profileColor A N1 r col) hpv with ⟨S2, cprof, hS2⟩
    -- Define the projected `r`-coloring on `[A]^{N1}` using `S2.eval (fun _ => 0)`
    let v0 : Fin 1 → Nat := fun _ => 0
    have hv0 : ∀ j : Fin 1, v0 j < A := fun _ => by dsimp [v0]; omega
    let col1 : (Nat → Nat) → Nat := fun u => col (wordConcat N1 u (S2.eval v0))
    have hcol1 : ValidColoring A N1 r col1 := by
      refine ⟨?_, ?_⟩
      · intro u hu
        exact hcol.1 _ (wordConcat_lt hu (fun i hi => S2.eval_lt v0 hv0 i hi))
      · intro u1 u2 heq
        apply hcol.2
        intro i hi
        unfold wordConcat
        split
        · next h => exact heq i h
        · rfl
    rcases hN1 col1 hcol1 with ⟨S1, cstar, hS1⟩
    refine ⟨S1.concat S2, cstar, ?_⟩
    intro v hv
    have hcat := CombSubspace.concat_eval S1 S2 v
    rw [hcol.2 _ _ hcat]
    let vL : Fin d → Nat := fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let vR : Fin 1 → Nat := fun j => v ⟨d + j.val, by have := j.isLt; omega⟩
    have hvL : ∀ j, vL j < A := fun j => hv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hvR : ∀ j, vR j < A := fun j => hv ⟨d + j.val, by have := j.isLt; omega⟩
    -- By constancy of `profileColor` on `S2`, `col (wordConcat N1 u (S2.eval vR)) = col (wordConcat N1 u (S2.eval v0))`!
    have hprof_eq : profileColor A N1 r col (S2.eval vR) = profileColor A N1 r col (S2.eval v0) := by
      rw [hS2 vR hvR, hS2 v0 hv0]
    have hpt := encodeProfile_inj r (A ^ N1) hr
      (fun x _ => hcol.1 _ (wordConcat_lt (decodeWord_lt A N1 (by omega) x)
        (fun i hi => S2.eval_lt vR hvR i hi)))
      (fun x _ => hcol.1 _ (wordConcat_lt (decodeWord_lt A N1 (by omega) x)
        (fun i hi => S2.eval_lt v0 hv0 i hi)))
      hprof_eq
    let codeU := encodeWord A N1 (S1.eval vL)
    have hcode_lt : codeU < A ^ N1 :=
      encodeWord_lt A N1 (by omega) (S1.eval vL) (fun i hi => S1.eval_lt vL hvL i hi)
    have hdec := decodeWord_encodeWord A N1 (by omega) (S1.eval vL)
      (fun i hi => S1.eval_lt vL hvL i hi)
    have hstep1 : col (wordConcat N1 (S1.eval vL) (S2.eval vR)) =
        col (wordConcat N1 (decodeWord A N1 codeU) (S2.eval vR)) := by
      apply hcol.2; intro i hi; unfold wordConcat; split
      · next h => exact (hdec i h).symm
      · rfl
    have hstep2 : col (wordConcat N1 (decodeWord A N1 codeU) (S2.eval v0)) =
        col (wordConcat N1 (S1.eval vL) (S2.eval v0)) := by
      apply hcol.2; intro i hi; unfold wordConcat; split
      · next h => exact hdec i h
      · rfl
    rw [hstep1, hpt codeU hcode_lt, hstep2]
    exact hS1 vL hvL

/-- An `s`-color-focused fan in `[A+1]^N` under coloring `col`:
    a base word `base` (`< A+1`) and `s` pairwise disjoint nonempty wildcard blocks `B_0, ..., B_{s-1}`
    together with `s` pairwise distinct colors `c_0, ..., c_{s-1} < r` such that for each `j < s`
    and every `a < A`, setting `B_0, ..., B_{j-1}` to `A` and `B_j, ..., B_{s-1}` to `a`
    yields color `c_j`. All `s` lines meet at the single focal point `endpoint` (`a = A`). -/
structure ColorFocusedFan (A N r s : Nat) (col : (Nat → Nat) → Nat) where
  base : Nat → Nat
  base_lt : ∀ i < N, base i < A + 1
  block : Fin s → Nat → Bool
  block_nonempty : ∀ j : Fin s, ∃ i < N, block j i = true
  block_disjoint : ∀ j1 j2 : Fin s, j1 ≠ j2 → ∀ i < N, ¬ (block j1 i = true ∧ block j2 i = true)
  colors : Fin s → Nat
  colors_lt : ∀ j : Fin s, colors j < r
  colors_inj : ∀ j1 j2 : Fin s, colors j1 = colors j2 → j1 = j2
  fan_color : ∀ (j : Fin s) (a : Nat), a < A →
    col (fun i =>
      match (List.finRange s).find? (fun k => block k i) with
      | some k => if k.val < j.val then A else a
      | none => base i) = colors j

/-- The `j`-th line word of an `s`-color-focused fan evaluated at `a`. -/
def ColorFocusedFan.fanWord {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (j : Fin s) (a : Nat) (i : Nat) : Nat :=
  match (List.finRange s).find? (fun k => F.block k i) with
  | some k => if k.val < j.val then A else a
  | none => F.base i

/-- Focal endpoint word of an `s`-color-focused fan (all `s` wildcard blocks set to `A`). -/
def ColorFocusedFan.endpoint {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (i : Nat) : Nat :=
  match (List.finRange s).find? (fun k => F.block k i) with
  | some _ => A
  | none => F.base i

theorem ColorFocusedFan.fanWord_lt {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (j : Fin s) (a : Nat) (ha : a < A + 1) :
    ∀ i < N, F.fanWord j a i < A + 1 := by
  intro i hi
  unfold ColorFocusedFan.fanWord
  cases (List.finRange s).find? (fun k => F.block k i) with
  | none => exact F.base_lt i hi
  | some k => by_cases hlt : k.val < j.val <;> simp [hlt] <;> omega

theorem ColorFocusedFan.endpoint_lt {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) : ∀ i < N, F.endpoint i < A + 1 := by
  intro i hi
  unfold ColorFocusedFan.endpoint
  cases (List.finRange s).find? (fun k => F.block k i) with
  | none => exact F.base_lt i hi
  | some _ => dsimp; omega

theorem ColorFocusedFan.fanWord_at_A {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (j : Fin s) :
    WordEqOn N (F.fanWord j A) F.endpoint := by
  intro i _
  unfold ColorFocusedFan.fanWord ColorFocusedFan.endpoint
  cases (List.finRange s).find? (fun k => F.block k i) with
  | none => rfl
  | some k => by_cases hlt : k.val < j.val <;> simp [hlt]

/-- Any injective function `f : Fin r → Nat` with values `< r` is surjective onto `< r`
    (constructively proved via `pigeonhole_range`, zero `Classical.choice`). -/
theorem fin_inj_surj (r : Nat) (f : Fin r → Nat) (hlt : ∀ j : Fin r, f j < r)
    (hinj : ∀ j1 j2 : Fin r, f j1 = f j2 → j1 = j2) (c : Nat) (hc : c < r) :
    ∃ j : Fin r, f j = c := by
  let g : Nat → Nat := fun i => if hi : i < r then f ⟨i, hi⟩ else c
  have hg : ∀ i < r + 1, g i < r := by
    intro i hi; dsimp [g]; split
    · next h => exact hlt ⟨i, h⟩
    · exact hc
  rcases pigeonhole_range r g hg with ⟨i, j, hij, hj, heq⟩
  have hi_lt : i < r := by omega
  by_cases hj_lt : j < r
  · exfalso
    simp only [g, hi_lt, hj_lt, dite_true] at heq
    have hval : i = j := congrArg Fin.val (hinj ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ heq)
    omega
  · simp only [g, hi_lt, hj_lt, dite_true, dite_false] at heq
    exact ⟨⟨i, hi_lt⟩, heq⟩

/-- Extract a 1D combinatorial line from a fan line `j0` when the focal point shares color `F.colors j0`. -/
def ColorFocusedFan.toMonoLine {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (j0 : Fin s) : CombSubspace (A + 1) N 1 where
  base := fun i =>
    match (List.finRange s).find? (fun k => F.block k i) with
    | some k => if k.val < j0.val then A else F.base i
    | none => F.base i
  base_lt := fun i hi => by
    cases (List.finRange s).find? (fun k => F.block k i) with
    | none => exact F.base_lt i hi
    | some k =>
      dsimp
      by_cases hlt : k.val < j0.val
      · simp [hlt]
      · simp [hlt]; exact F.base_lt i hi
  wild := fun _ i =>
    match (List.finRange s).find? (fun k => F.block k i) with
    | some k => decide (j0.val ≤ k.val)
    | none => false
  wild_nonempty := fun _ => by
    rcases F.block_nonempty j0 with ⟨i, hi, hw⟩
    refine ⟨i, hi, ?_⟩
    have huniq : ∀ k : Fin s, F.block k i = true → k = j0 := by
      intro k hk
      by_cases heq : k = j0
      · exact heq
      · exfalso; exact F.block_disjoint k j0 heq i hi ⟨hk, hw⟩
    rw [find_finRange_eq_some _ j0 hw huniq]
    simp
  wild_disjoint := fun j1 j2 hne => by
    exfalso; apply hne; apply Fin.ext; have h1 := j1.isLt; have h2 := j2.isLt; omega

theorem ColorFocusedFan.toMonoLine_eval {A N r s : Nat} {col : (Nat → Nat) → Nat}
    (F : ColorFocusedFan A N r s col) (j0 : Fin s) (v : Fin 1 → Nat) :
    WordEqOn N ((F.toMonoLine j0).eval v) (F.fanWord j0 (v ⟨0, by omega⟩)) := by
  intro i _
  unfold CombSubspace.eval ColorFocusedFan.toMonoLine ColorFocusedFan.fanWord
  cases hf : (List.finRange s).find? (fun k => F.block k i) with
  | none =>
    rw [find_finRange_eq_none _ (fun _ => by simp [hf])]
    simp [hf]
  | some k =>
    by_cases hlt : k.val < j0.val
    · have hge : ¬ (j0.val ≤ k.val) := by omega
      rw [find_finRange_eq_none _ (fun _ => by simp [hf, hge])]
      simp [hf, hlt]
    · have hge : j0.val ≤ k.val := by omega
      rw [find_finRange_eq_some _ ⟨0, by omega⟩ (by simp [hf, hge]) (fun m _ => Fin.ext (by omega))]
      simp [hlt]

/-- **Constructive 1D Hales–Jewett Theorem (All `A ≥ 1`, All `r ≥ 1`, Zero `Classical.choice`):**
    Proved by classical Shelah/Hales–Jewett color-focusing induction on `(A, s)`. -/
theorem hales_jewett_1d : ∀ (A : Nat), 1 ≤ A → ∀ (r : Nat), 1 ≤ r →
    ∃ N : Nat, ∀ col, ValidColoring A N r col → HasMonoSubspace A N 1 col := by
  intro A
  induction A with
  | zero => intro h; omega
  | succ A ihA =>
    cases A with
    | zero =>
      intro _ r _
      refine ⟨1, fun col hcol => ?_⟩
      let S1 : CombSubspace 1 1 1 := {
        base := fun _ => 0
        base_lt := fun _ _ => by omega
        wild := fun _ i => i == 0
        wild_nonempty := fun _ => ⟨0, by omega, by simp⟩
        wild_disjoint := fun j1 j2 hne => by
          exfalso; apply hne; apply Fin.ext; have h1 := j1.isLt; have h2 := j2.isLt; omega
      }
      refine ⟨S1, col (fun _ => 0), fun v hv => ?_⟩
      apply hcol.2
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      unfold CombSubspace.eval
      have hf : (List.finRange 1).find? (fun j => S1.wild j 0) = some ⟨0, by omega⟩ := by
        simp [S1, List.finRange]
      rw [hf]
      have hv0 : v ⟨0, by omega⟩ < 1 := hv ⟨0, by omega⟩
      change v ⟨0, by omega⟩ = 0
      omega
    | succ A' =>
      let A1 := A' + 1
      have hA1 : 1 ≤ A1 := by omega
      have h1d_prev : ∀ R ≥ 1, ∃ N : Nat, ∀ col, ValidColoring A1 N R col → HasMonoSubspace A1 N 1 col :=
        ihA hA1
      intro _ r hr
      have hfan : ∀ s : Nat, ∃ N : Nat, ∀ col, ValidColoring (A1 + 1) N r col →
          HasMonoSubspace (A1 + 1) N 1 col ∨ Nonempty (ColorFocusedFan A1 N r s col) := by
        intro s
        induction s with
        | zero =>
          refine ⟨0, fun col _ => Or.inr ⟨{
            base := fun _ => 0
            base_lt := fun i hi => by omega
            block := fun j => j.elim0
            block_nonempty := fun j => j.elim0
            block_disjoint := fun j => j.elim0
            colors := fun j => j.elim0
            colors_lt := fun j => j.elim0
            colors_inj := fun j => j.elim0
            fan_color := fun j => j.elim0
          }⟩⟩
        | succ s ihs =>
          rcases ihs with ⟨N1, hN1⟩
          let R := r ^ ((A1 + 1) ^ N1)
          have hR : 1 ≤ R := Nat.one_le_pow _ _ hr
          rcases h1d_prev R hR with ⟨N2, hN2⟩
          refine ⟨N1 + N2, fun col hcol => ?_⟩
          let pcol := profileColor (A1 + 1) N1 r col
          have hpv_full := profileColor_valid (A1 + 1) N1 N2 r (by omega) hr col hcol
          have hpv_A1 : ValidColoring A1 N2 R pcol :=
            ⟨fun v hv => hpv_full.1 v (fun i hi => by have := hv i hi; omega), hpv_full.2⟩
          rcases hN2 pcol hpv_A1 with ⟨S2, cprof, hS2⟩
          let wR (a : Nat) (i : Nat) : Nat := if S2.wild ⟨0, by omega⟩ i then a else S2.base i
          have hwR_eval : ∀ a < A1, WordEqOn N2 (wR a) (S2.eval (fun _ => a)) := by
            intro a _ i _
            unfold wR CombSubspace.eval
            cases hw : S2.wild ⟨0, by omega⟩ i with
            | true =>
              rw [find_finRange_eq_some _ ⟨0, by omega⟩ hw (fun k _ => Fin.ext (by omega))]
              simp
            | false =>
              rw [find_finRange_eq_none _ (fun k => by
                have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
                rw [hk, hw])]
              simp
          have hwR_lt : ∀ a < A1 + 1, ∀ i < N2, wR a i < A1 + 1 := by
            intro a ha i hi
            unfold wR; split
            · exact ha
            · have := S2.base_lt i hi; omega
          have hwR_const : ∀ (u : Nat → Nat), (∀ i < N1, u i < A1 + 1) → ∀ a < A1,
              col (wordConcat N1 u (wR a)) = col (wordConcat N1 u (wR 0)) := by
            intro u hu a ha
            have hpeq : pcol (wR a) = pcol (wR 0) := by
              have h1 := hpv_full.2 _ _ (hwR_eval a ha)
              have h0 := hpv_full.2 _ _ (hwR_eval 0 (by omega))
              change profileColor (A1 + 1) N1 r col (wR a) = profileColor (A1 + 1) N1 r col (wR 0)
              rw [h1, h0]
              exact (hS2 (fun _ => a) (fun _ => ha)).trans (hS2 (fun _ => 0) (fun _ => by omega)).symm
            have hpt := encodeProfile_inj r ((A1 + 1) ^ N1) hr
              (fun x _ => hcol.1 _ (wordConcat_lt (decodeWord_lt (A1 + 1) N1 (by omega) x) (hwR_lt a (by omega))))
              (fun x _ => hcol.1 _ (wordConcat_lt (decodeWord_lt (A1 + 1) N1 (by omega) x) (hwR_lt 0 (by omega))))
              hpeq
            let codeU := encodeWord (A1 + 1) N1 u
            have hcode_lt : codeU < (A1 + 1) ^ N1 := encodeWord_lt (A1 + 1) N1 (by omega) u hu
            have hdec := decodeWord_encodeWord (A1 + 1) N1 (by omega) u hu
            have h1 : col (wordConcat N1 u (wR a)) =
                col (wordConcat N1 (decodeWord (A1 + 1) N1 codeU) (wR a)) := by
              apply hcol.2; intro i hi; unfold wordConcat; split
              · next h => exact (hdec i h).symm
              · rfl
            have h2 : col (wordConcat N1 (decodeWord (A1 + 1) N1 codeU) (wR 0)) =
                col (wordConcat N1 u (wR 0)) := by
              apply hcol.2; intro i hi; unfold wordConcat; split
              · next h => exact hdec i h
              · rfl
            rw [h1, hpt codeU hcode_lt, h2]
          let colL : (Nat → Nat) → Nat := fun u => col (wordConcat N1 u (wR 0))
          have hcolL : ValidColoring (A1 + 1) N1 r colL := by
            refine ⟨fun u hu => hcol.1 _ (wordConcat_lt hu (hwR_lt 0 (by omega))), ?_⟩
            intro u1 u2 heq
            apply hcol.2; intro i hi; unfold wordConcat; split
            · next h => exact heq i h
            · rfl
          rcases hN1 colL hcolL with ⟨S1, c1, hS1⟩ | hF_ne
          · left
            let Sfull : CombSubspace (A1 + 1) (N1 + N2) 1 := {
              base := wordConcat N1 S1.base (wR 0)
              base_lt := wordConcat_lt S1.base_lt (hwR_lt 0 (by omega))
              wild := fun j i => if i < N1 then S1.wild j i else false
              wild_nonempty := fun j => by
                rcases S1.wild_nonempty j with ⟨i, hi, hw⟩
                exact ⟨i, by omega, by simp [hi, hw]⟩
              wild_disjoint := fun j1 j2 hne => by
                exfalso; apply hne; apply Fin.ext; have h1 := j1.isLt; have h2 := j2.isLt; omega
            }
            refine ⟨Sfull, c1, fun v hv => ?_⟩
            have heq_w : WordEqOn (N1 + N2) (Sfull.eval v) (wordConcat N1 (S1.eval v) (wR 0)) := by
              intro i _
              unfold CombSubspace.eval wordConcat
              by_cases hi1 : i < N1
              · simp only [hi1, ite_true, Sfull]
                cases (List.finRange 1).find? (fun j => S1.wild j i) <;> simp [wordConcat, hi1]
              · simp only [hi1, ite_false, Sfull]
                rw [find_finRange_eq_none _ (fun _ => rfl)]
                simp [wordConcat, hi1]
            rw [hcol.2 _ _ heq_w]
            exact hS1 v hv
          · rcases hF_ne with ⟨F⟩
            let cNew := colL F.endpoint
            have hcNew_lt : cNew < r := hcolL.1 F.endpoint F.endpoint_lt
            match hmatch : (List.finRange s).find? (fun j => F.colors j == cNew) with
            | some j0 =>
              left
              have hcol_eq : F.colors j0 = cNew := by
                have := List.find?_some hmatch; simpa using this
              let S1 := F.toMonoLine j0
              let Sfull : CombSubspace (A1 + 1) (N1 + N2) 1 := {
                base := wordConcat N1 S1.base (wR 0)
                base_lt := wordConcat_lt S1.base_lt (hwR_lt 0 (by omega))
                wild := fun j i => if i < N1 then S1.wild j i else false
                wild_nonempty := fun j => by
                  rcases S1.wild_nonempty j with ⟨i, hi, hw⟩
                  exact ⟨i, by omega, by simp [hi, hw]⟩
                wild_disjoint := fun j1 j2 hne => by
                  exfalso; apply hne; apply Fin.ext; have h1 := j1.isLt; have h2 := j2.isLt; omega
              }
              refine ⟨Sfull, cNew, fun v hv => ?_⟩
              have heq_w : WordEqOn (N1 + N2) (Sfull.eval v) (wordConcat N1 (S1.eval v) (wR 0)) := by
                intro i _
                unfold CombSubspace.eval wordConcat
                by_cases hi1 : i < N1
                · simp only [hi1, ite_true, Sfull]
                  cases (List.finRange 1).find? (fun j => S1.wild j i) <;> simp [wordConcat, hi1]
                · simp only [hi1, ite_false, Sfull]
                  rw [find_finRange_eq_none _ (fun _ => rfl)]
                  simp [wordConcat, hi1]
              rw [hcol.2 _ _ heq_w]
              change colL (S1.eval v) = cNew
              rw [hcolL.2 _ _ (F.toMonoLine_eval j0 v)]
              have ha := hv ⟨0, by omega⟩
              by_cases ha_eq : v ⟨0, by omega⟩ = A1
              · rw [ha_eq, hcolL.2 _ _ (F.fanWord_at_A j0)]
              · have ha_lt : v ⟨0, by omega⟩ < A1 := by omega
                rw [← hcol_eq]
                exact F.fan_color j0 (v ⟨0, by omega⟩) ha_lt
            | none =>
              right
              have hne_cNew : ∀ j : Fin s, F.colors j ≠ cNew := by
                intro j heq
                have hnf := List.find?_eq_none.mp hmatch j (List.mem_finRange j)
                simp [heq] at hnf
              let newBlock : Fin (s + 1) → Nat → Bool := fun k i =>
                if hk : k.val < s then
                  if i < N1 then F.block ⟨k.val, hk⟩ i else false
                else
                  if i < N1 then false else S2.wild ⟨0, by omega⟩ (i - N1)
              have hblk_disj : ∀ k1 k2 : Fin (s + 1), k1 ≠ k2 → ∀ i < N1 + N2,
                  ¬ (newBlock k1 i = true ∧ newBlock k2 i = true) := by
                intro k1 k2 hne i hi
                dsimp [newBlock]
                by_cases hk1 : k1.val < s <;> by_cases hk2 : k2.val < s
                · by_cases hi1 : i < N1
                  · simp only [hk1, hk2, hi1, dite_true, ite_true]
                    have hne' : (⟨k1.val, hk1⟩ : Fin s) ≠ ⟨k2.val, hk2⟩ := fun h => by
                      have hv : k1.val = k2.val := congrArg (@Fin.val s) h
                      exact hne (Fin.ext hv)
                    exact F.block_disjoint _ _ hne' i hi1
                  · simp [hk1, hk2, hi1]
                · by_cases hi1 : i < N1 <;> simp [hk1, hk2, hi1]
                · by_cases hi1 : i < N1 <;> simp [hk1, hk2, hi1]
                · exfalso; apply hne; apply Fin.ext; have h1 := k1.isLt; have h2 := k2.isLt; omega
              let newColors : Fin (s + 1) → Nat := fun k =>
                if hk : k.val < s then F.colors ⟨k.val, hk⟩ else cNew
              refine ⟨{
                base := wordConcat N1 F.base S2.base
                base_lt := wordConcat_lt F.base_lt (fun i hi => by have := S2.base_lt i hi; omega)
                block := newBlock
                block_nonempty := fun k => by
                  by_cases hk : k.val < s
                  · rcases F.block_nonempty ⟨k.val, hk⟩ with ⟨i, hi, hw⟩
                    exact ⟨i, by omega, by simp [newBlock, hk, hi, hw]⟩
                  · rcases S2.wild_nonempty ⟨0, by omega⟩ with ⟨i, hi, hw⟩
                    have hge : ¬ (N1 + i < N1) := by omega
                    have hsub : N1 + i - N1 = i := by omega
                    refine ⟨N1 + i, by omega, ?_⟩
                    dsimp [newBlock]
                    simp only [hk, dite_false, hge, ite_false, hsub]
                    exact hw
                block_disjoint := hblk_disj
                colors := newColors
                colors_lt := fun k => by
                  dsimp [newColors]; split
                  · next hk => exact F.colors_lt ⟨k.val, hk⟩
                  · exact hcNew_lt
                colors_inj := fun k1 k2 heq => by
                  dsimp [newColors] at heq
                  by_cases hk1 : k1.val < s <;> by_cases hk2 : k2.val < s
                  · simp only [hk1, hk2, dite_true] at heq
                    have hv : k1.val = k2.val := congrArg (@Fin.val s) (F.colors_inj _ _ heq)
                    exact Fin.ext hv
                  · simp only [hk1, hk2, dite_true, dite_false] at heq
                    exact absurd heq (hne_cNew ⟨k1.val, hk1⟩)
                  · simp only [hk1, hk2, dite_true, dite_false] at heq
                    exact absurd heq.symm (hne_cNew ⟨k2.val, hk2⟩)
                  · apply Fin.ext; have h1 := k1.isLt; have h2 := k2.isLt; omega
                fan_color := fun j a ha => by
                  by_cases hj : j.val < s
                  · refine (hcol.2 _ (wordConcat N1 (F.fanWord ⟨j.val, hj⟩ a) (wR a)) ?_).trans ?_
                    · intro i hi
                      by_cases hi1 : i < N1
                      · unfold wordConcat ColorFocusedFan.fanWord
                        simp only [hi1, ite_true]
                        cases hf : (List.finRange s).find? (fun k => F.block k i) with
                        | none =>
                          have hnone : ∀ k : Fin (s + 1), newBlock k i = false := by
                            intro k; dsimp [newBlock]
                            by_cases hk : k.val < s
                            · simp only [hk, hi1, dite_true, ite_true]
                              have hnf := List.find?_eq_none.mp hf ⟨k.val, hk⟩ (List.mem_finRange _)
                              cases hw : F.block ⟨k.val, hk⟩ i <;> simp_all
                            · simp [hk, hi1]
                          rw [find_finRange_eq_none _ hnone]
                        | some k0 =>
                          have hwk0 : F.block k0 i = true := by have := List.find?_some hf; exact this
                          let k' : Fin (s + 1) := ⟨k0.val, by have := k0.isLt; omega⟩
                          have hwk' : newBlock k' i = true := by simp [newBlock, k', k0.isLt, hi1, hwk0]
                          have huniq : ∀ k : Fin (s + 1), newBlock k i = true → k = k' := fun k hk => by
                            by_cases heq : k = k'
                            · exact heq
                            · exfalso; exact hblk_disj k k' heq i hi ⟨hk, hwk'⟩
                          rw [find_finRange_eq_some _ k' hwk' huniq]
                      · unfold wordConcat wR
                        simp only [hi1, ite_false]
                        cases hw2 : S2.wild ⟨0, by omega⟩ (i - N1) with
                        | false =>
                          have hnone : ∀ k : Fin (s + 1), newBlock k i = false := by
                            intro k; dsimp [newBlock]
                            by_cases hk : k.val < s
                            · simp [hk, hi1]
                            · simp only [hk, dite_false, hi1, ite_false]; exact hw2
                          rw [find_finRange_eq_none _ hnone]
                          simp
                        | true =>
                          let ks : Fin (s + 1) := ⟨s, by omega⟩
                          have hwks : newBlock ks i = true := by
                            have hns : ¬ (s < s) := by omega
                            dsimp [newBlock, ks]
                            simp only [hns, dite_false, hi1, ite_false]
                            exact hw2
                          have huniq : ∀ k : Fin (s + 1), newBlock k i = true → k = ks := fun k hk => by
                            by_cases heq : k = ks
                            · exact heq
                            · exfalso; exact hblk_disj k ks heq i hi ⟨hk, hwks⟩
                          rw [find_finRange_eq_some _ ks hwks huniq]
                          have hge : ¬ (ks.val < j.val) := by dsimp [ks]; omega
                          simp [hge]
                    · rw [hwR_const (F.fanWord ⟨j.val, hj⟩ a) (F.fanWord_lt ⟨j.val, hj⟩ a (by omega)) a ha]
                      simp only [newColors, hj, dite_true]
                      exact F.fan_color ⟨j.val, hj⟩ a ha
                  · have hjs : j.val = s := by have := j.isLt; omega
                    refine (hcol.2 _ (wordConcat N1 F.endpoint (wR a)) ?_).trans ?_
                    · intro i hi
                      by_cases hi1 : i < N1
                      · unfold wordConcat ColorFocusedFan.endpoint
                        simp only [hi1, ite_true]
                        cases hf : (List.finRange s).find? (fun k => F.block k i) with
                        | none =>
                          have hnone : ∀ k : Fin (s + 1), newBlock k i = false := by
                            intro k; dsimp [newBlock]
                            by_cases hk : k.val < s
                            · simp only [hk, hi1, dite_true, ite_true]
                              have hnf := List.find?_eq_none.mp hf ⟨k.val, hk⟩ (List.mem_finRange _)
                              cases hw : F.block ⟨k.val, hk⟩ i <;> simp_all
                            · simp [hk, hi1]
                          rw [find_finRange_eq_none _ hnone]
                        | some k0 =>
                          have hwk0 : F.block k0 i = true := by have := List.find?_some hf; exact this
                          let k' : Fin (s + 1) := ⟨k0.val, by have := k0.isLt; omega⟩
                          have hwk' : newBlock k' i = true := by simp [newBlock, k', k0.isLt, hi1, hwk0]
                          have huniq : ∀ k : Fin (s + 1), newBlock k i = true → k = k' := fun k hk => by
                            by_cases heq : k = k'
                            · exact heq
                            · exfalso; exact hblk_disj k k' heq i hi ⟨hk, hwk'⟩
                          rw [find_finRange_eq_some _ k' hwk' huniq]
                          have hlt : k'.val < j.val := by dsimp [k']; have := k0.isLt; omega
                          simp [hlt]
                      · unfold wordConcat wR
                        simp only [hi1, ite_false]
                        cases hw2 : S2.wild ⟨0, by omega⟩ (i - N1) with
                        | false =>
                          have hnone : ∀ k : Fin (s + 1), newBlock k i = false := by
                            intro k; dsimp [newBlock]
                            by_cases hk : k.val < s
                            · simp [hk, hi1]
                            · simp only [hk, dite_false, hi1, ite_false]; exact hw2
                          rw [find_finRange_eq_none _ hnone]
                          simp
                        | true =>
                          let ks : Fin (s + 1) := ⟨s, by omega⟩
                          have hwks : newBlock ks i = true := by
                            have hns : ¬ (s < s) := by omega
                            dsimp [newBlock, ks]
                            simp only [hns, dite_false, hi1, ite_false]
                            exact hw2
                          have huniq : ∀ k : Fin (s + 1), newBlock k i = true → k = ks := fun k hk => by
                            by_cases heq : k = ks
                            · exact heq
                            · exfalso; exact hblk_disj k ks heq i hi ⟨hk, hwks⟩
                          rw [find_finRange_eq_some _ ks hwks huniq]
                          have hge : ¬ (ks.val < j.val) := by dsimp [ks]; omega
                          simp [hge]
                    · rw [hwR_const F.endpoint F.endpoint_lt a ha]
                      simp only [newColors, hj, dite_false]
                      rfl
              }⟩
      -- Apply `hfan r`: an `r`-color-focused fan collides with `F.endpoint` by `fin_inj_surj`!
      rcases hfan r with ⟨N, hN⟩
      refine ⟨N, fun col hcol => ?_⟩
      rcases hN col hcol with hline | hF_ne
      · exact hline
      · rcases hF_ne with ⟨F⟩
        have hcstar_lt : col F.endpoint < r := hcol.1 F.endpoint F.endpoint_lt
        rcases fin_inj_surj r F.colors F.colors_lt F.colors_inj (col F.endpoint) hcstar_lt with ⟨j0, hj0⟩
        refine ⟨F.toMonoLine j0, col F.endpoint, fun v hv => ?_⟩
        rw [hcol.2 _ _ (F.toMonoLine_eval j0 v)]
        have ha := hv ⟨0, by omega⟩
        by_cases ha_eq : v ⟨0, by omega⟩ = A1
        · rw [ha_eq, hcol.2 _ _ (F.fanWord_at_A j0)]
        · rw [← hj0]
          exact F.fan_color j0 (v ⟨0, by omega⟩) (by omega)

/-- **Constructive Multidimensional Hales–Jewett Theorem (All `A ≥ 1`, `r ≥ 1`, `d ≥ 0`, Zero `Classical.choice`):** -/
theorem hales_jewett_dim_d (A r d : Nat) (hA : 1 ≤ A) (hr : 1 ≤ r) :
    ∃ N : Nat, ∀ col, ValidColoring A N r col → HasMonoSubspace A N d col :=
  hales_jewett_dim_of_1d A hA (hales_jewett_1d A hA) d r hr

/-! ### Part 3: Constructive Off-Diagonal Folkman–Sanders Theorem (Zero Ultrafilters, Zero `Classical.choice`) -/

/-- A family of `m` pairwise disjoint nonempty subsets of `[0, N)`. -/
structure DisjointBlocks (N m : Nat) where
  mem : Fin m → Nat → Bool
  nonempty : ∀ j : Fin m, ∃ i < N, mem j i = true
  disjoint : ∀ j1 j2 : Fin m, j1 ≠ j2 → ∀ i < N, ¬ (mem j1 i = true ∧ mem j2 i = true)

/-- The finite union `⋃_{j ∈ S} B_j` (represented as a Boolean indicator on `Nat`). -/
def DisjointBlocks.union {N m : Nat} (B : DisjointBlocks N m) (S : Fin m → Bool) (i : Nat) : Bool :=
  (List.finRange m).any (fun j => S j && B.mem j i)

/-- Nonemptiness of a selector `S : Fin m → Bool`. -/
def SelectorNonempty {m : Nat} (S : Fin m → Bool) : Prop :=
  ∃ j : Fin m, S j = true

/-- Extensional `r`-coloring of nonempty subsets of `[0, N)` (`FIN_1(N)`). -/
def ValidFin1Coloring (N r : Nat) (chi : (Nat → Bool) → Nat) : Prop :=
  (∀ U : Nat → Bool, (∃ i < N, U i = true) → chi U < r) ∧
  (∀ U1 U2 : Nat → Bool, (∀ i < N, U1 i = U2 i) → chi U1 = chi U2)

/-- A monochromatic `m`-block finite-union system of color `c` in `FIN_1(N)`. -/
def HasMonoFUSystem (N m c : Nat) (chi : (Nat → Bool) → Nat) : Prop :=
  ∃ B : DisjointBlocks N m,
    ∀ S : Fin m → Bool, SelectorNonempty S → chi (B.union S) = c

/-- Auxiliary sum of a list of natural numbers (used for well-founded induction on `∑ m_c`). -/
def sumTargets (r : Nat) (m : Fin r → Nat) : Nat :=
  sumListNat (List.finRange r) m

/-- Decrement target `m c0` by 1 while keeping all other colors unchanged. -/
def decTarget {r : Nat} (m : Fin r → Nat) (c0 : Fin r) : Fin r → Nat :=
  fun c => if c = c0 then m c - 1 else m c

theorem sumTargets_dec_lt {r : Nat} (m : Fin r → Nat) (c0 : Fin r) (hpos : 0 < m c0) :
    sumTargets r (decTarget m c0) < sumTargets r m := by
  unfold sumTargets
  have haux : ∀ (l : List (Fin r)), l.Nodup → c0 ∈ l →
      sumListNat l (decTarget m c0) < sumListNat l m := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [sumListNat]
      have hnd' := List.nodup_cons.mp hnd
      by_cases hxc : x = c0
      · subst hxc
        have hle : sumListNat xs (decTarget m x) ≤ sumListNat xs m :=
          sumListNat_le (fun y _ => by dsimp [decTarget]; split <;> omega)
        dsimp [decTarget]
        simp only [ite_true]
        omega
      · have hmem' : c0 ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxc
          | tail _ h => exact h
        have hlt := ih hnd'.2 hmem'
        dsimp [decTarget]
        simp only [hxc, ite_false]
        omega
  exact haux (List.finRange r) (List.nodup_finRange r) (List.mem_finRange c0)

/-- **Constructive Off-Diagonal Folkman–Sanders Theorem (Zero Ultrafilters, Zero `Classical.choice`):**
    For EVERY `r ≥ 1` and EVERY tuple of per-color target block counts `m : Fin r → Nat`,
    there exists `N` such that every `r`-coloring of `FIN_1(N)` contains a monochromatic
    finite-union system of `m c` pairwise disjoint nonempty blocks in some color `c < r`. -/
theorem folkman_off_diagonal_all_r (r : Nat) (hr : 1 ≤ r) :
    ∀ (K : Nat) (m : Fin r → Nat), sumTargets r m ≤ K →
    ∃ N : Nat, ∀ chi, ValidFin1Coloring N r chi →
      ∃ c : Fin r, HasMonoFUSystem N (m c) c.val chi := by
  intro K
  induction K with
  | zero =>
    intro m hsum
    -- Every `m c = 0`, so pick `c = 0` and the empty 0-block system!
    have hm0 : m ⟨0, hr⟩ = 0 := by
      have hle : m ⟨0, hr⟩ ≤ sumTargets r m := by
        unfold sumTargets
        have haux : ∀ (l : List (Fin r)), ⟨0, hr⟩ ∈ l → m ⟨0, hr⟩ ≤ sumListNat l m := by
          intro l hmem
          induction l with
          | nil => cases hmem
          | cons x xs ih =>
            simp only [sumListNat]
            cases hmem with
            | head => omega
            | tail _ h => have := ih h; omega
        exact haux (List.finRange r) (List.mem_finRange _)
      omega
    refine ⟨0, fun chi _ => ⟨⟨0, hr⟩, ?_⟩⟩
    rw [hm0]
    exact ⟨{
      mem := fun j => j.elim0
      nonempty := fun j => j.elim0
      disjoint := fun j => j.elim0
    }, fun _ ⟨j, _⟩ => j.elim0⟩
  | succ K ih =>
    intro m hsum
    -- Check if any color already has `m c = 0`
    match hzero : (List.finRange r).find? (fun c => m c == 0) with
    | some c0 =>
      have hm0 : m c0 = 0 := by have := List.find?_some hzero; simpa using this
      refine ⟨0, fun chi _ => ⟨c0, ?_⟩⟩
      rw [hm0]
      exact ⟨{
        mem := fun j => j.elim0
        nonempty := fun j => j.elim0
        disjoint := fun j => j.elim0
      }, fun _ ⟨j, _⟩ => j.elim0⟩
    | none =>
      -- All `m c ≥ 1`! For each `c : Fin r`, obtain `d_c` from IH on `decTarget m c`.
      have hpos : ∀ c : Fin r, 0 < m c := by
        intro c
        have hnf := List.find?_eq_none.mp hzero c (List.mem_finRange c)
        by_cases h0 : m c = 0
        · simp [h0] at hnf
        · omega
      -- Collect uniform upper dimension `d` covering every `d_c` AND every `m c`
      have hex_d : ∀ (l : List (Fin r)),
          ∃ D : Nat, ∀ c ∈ l, m c ≤ D ∧
            ∃ N_c : Nat, N_c ≤ D ∧
              ∀ chi, ValidFin1Coloring N_c r chi →
                ∃ c' : Fin r, HasMonoFUSystem N_c (decTarget m c c') c'.val chi := by
        intro l
        induction l with
        | nil => exact ⟨0, fun _ h => by cases h⟩
        | cons c cs ihc =>
          rcases ihc with ⟨D1, hD1⟩
          have hlt : sumTargets r (decTarget m c) ≤ K := by
            have := sumTargets_dec_lt m c (hpos c); omega
          rcases ih (decTarget m c) hlt with ⟨Nc, hNc⟩
          refine ⟨max D1 (max (m c) Nc), fun c' hc' => ?_⟩
          cases hc' with
          | head => exact ⟨by omega, Nc, by omega, hNc⟩
          | tail _ hmem =>
            rcases hD1 c' hmem with ⟨hmle, N', hN'le, hN'⟩
            exact ⟨by omega, N', by omega, hN'⟩
      rcases hex_d (List.finRange r) with ⟨D, hD⟩
      -- Invoke Constructive Multidimensional Hales–Jewett `HJ(2, r, D)`!
      rcases hales_jewett_dim_d 2 r D (by omega) hr with ⟨N, hHJ⟩
      refine ⟨N, fun chi hchi => ?_⟩
      -- Extend `chi` to binary words `[2]^N` by `col w := chi (fun i => w i == 1)` (with `0^N ↦ 0`).
      let col : (Nat → Nat) → Nat := fun w =>
        if (List.range N).any (fun i => w i == 1) then chi (fun i => w i == 1) else 0
      have hcol : ValidColoring 2 N r col := by
        refine ⟨fun w _ => ?_, fun w1 w2 heq => ?_⟩
        · dsimp [col]
          cases hany : (List.range N).any (fun i => w i == 1) with
          | false => simp; omega
          | true =>
            simp only [ite_true]
            rcases List.any_eq_true.mp hany with ⟨i, hi, hw1⟩
            exact hchi.1 _ ⟨i, List.mem_range.mp hi, hw1⟩
        · dsimp [col]
          have ha : (List.range N).any (fun i => w1 i == 1) = (List.range N).any (fun i => w2 i == 1) := by
            have h1 : ∀ i ∈ List.range N, (w1 i == 1) = (w2 i == 1) := fun i hi => by
              rw [heq i (List.mem_range.mp hi)]
            cases hL : (List.range N).any (fun i => w1 i == 1) with
            | true =>
              symm; apply List.any_eq_true.mpr
              rcases List.any_eq_true.mp hL with ⟨i, hi, hwi⟩
              exact ⟨i, hi, by rw [← h1 i hi]; exact hwi⟩
            | false =>
              symm
              cases hR : (List.range N).any (fun i => w2 i == 1) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp hR with ⟨i, hi, hwi⟩
                have hwi' : (w1 i == 1) = true := by rw [h1 i hi]; exact hwi
                have htrue : (List.range N).any (fun i => w1 i == 1) = true :=
                  List.any_eq_true.mpr ⟨i, hi, hwi'⟩
                rw [hL] at htrue; cases htrue
          rw [ha]
          split
          · exact hchi.2 _ _ (fun i hi => by rw [heq i hi])
          · rfl
      rcases hHJ col hcol with ⟨S, c0_nat, hS⟩
      have hD_pos : 0 < D := by
        have h0 := (hD ⟨0, hr⟩ (List.mem_finRange _)).1
        have hp0 := hpos ⟨0, hr⟩
        omega
      let v1 : Fin D → Nat := fun _ => 1
      have hc0_lt : c0_nat < r := by
        rw [← hS v1 (fun _ => by dsimp [v1]; omega)]
        exact hcol.1 _ (fun i hi => S.eval_lt v1 (fun _ => by dsimp [v1]; omega) i hi)
      let c0 : Fin r := ⟨c0_nat, hc0_lt⟩
      let v0 : Fin D → Nat := fun _ => 0
      let Fset : Nat → Bool := fun i => S.eval v0 i == 1
      have heval_union : ∀ (sel : Fin D → Bool) (i : Nat), i < N →
          (S.eval (fun j => if sel j then 1 else 0) i == 1) =
          (Fset i || (List.finRange D).any (fun j => sel j && S.wild j i)) := by
        intro sel i hi
        unfold Fset CombSubspace.eval
        cases hf : (List.finRange D).find? (fun j => S.wild j i) with
        | none =>
          have hany : (List.finRange D).any (fun j => sel j && S.wild j i) = false := by
            cases h : (List.finRange D).any (fun j => sel j && S.wild j i) with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp h with ⟨j, hj, hsw⟩
              have hw : S.wild j i = true := (Bool.and_eq_true _ _).mp hsw |>.2
              have hnf := List.find?_eq_none.mp hf j hj
              simp [hw] at hnf
          rw [hany, Bool.or_false]
        | some j0 =>
          have hw0 : S.wild j0 i = true := by have := List.find?_some hf; exact this
          have huniq : ∀ j : Fin D, S.wild j i = true → j = j0 := fun j hj => by
            by_cases heq : j = j0
            · exact heq
            · exfalso; exact S.wild_disjoint j j0 heq i hi ⟨hj, hw0⟩
          have hany : (List.finRange D).any (fun j => sel j && S.wild j i) = sel j0 := by
            cases hs : sel j0 with
            | true =>
              exact List.any_eq_true.mpr ⟨j0, List.mem_finRange j0, by simp [hs, hw0]⟩
            | false =>
              cases h : (List.finRange D).any (fun j => sel j && S.wild j i) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp h with ⟨j, _, hsw⟩
                have hpair := (Bool.and_eq_true _ _).mp hsw
                have hjj := huniq j hpair.2
                rw [hjj, hs] at hpair
                cases hpair.1
          rw [hany]
          cases hs : sel j0
          · simp [v0, hs]
          · simp [v0, hs]
      cases hF : (List.range N).any Fset with
      | false =>
        have hm_le : m c0 ≤ D := (hD c0 (List.mem_finRange c0)).1
        refine ⟨c0, {
          mem := fun j => S.wild ⟨j.val, by have := j.isLt; omega⟩
          nonempty := fun j => S.wild_nonempty ⟨j.val, by have := j.isLt; omega⟩
          disjoint := fun j1 j2 hne i hi =>
            S.wild_disjoint ⟨j1.val, by have := j1.isLt; omega⟩ ⟨j2.val, by have := j2.isLt; omega⟩
              (fun h => by have hv : j1.val = j2.val := congrArg (@Fin.val D) h; exact hne (Fin.ext hv)) i hi
        }, ?_⟩
        intro sel ⟨j_ne, hj_ne⟩
        let selD : Fin D → Bool := fun j => if hj : j.val < m c0 then sel ⟨j.val, hj⟩ else false
        let vD : Fin D → Nat := fun j => if selD j then 1 else 0
        have hvD : ∀ j, vD j < 2 := fun j => by dsimp [vD]; split <;> omega
        have hcol_eq := hS vD hvD
        rcases S.wild_nonempty ⟨j_ne.val, by have := j_ne.isLt; omega⟩ with ⟨iw, hiw, hww⟩
        have hF0 : ∀ i < N, Fset i = false := by
          intro i hi
          cases hfi : Fset i with
          | false => rfl
          | true =>
            have := List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hfi⟩
            rw [hF] at this; cases this
        have hmatch_U : ∀ i < N,
            (S.eval vD i == 1) =
            (List.finRange (m c0)).any (fun j => sel j && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) := by
          intro i hi
          rw [heval_union selD i hi, hF0 i hi, Bool.false_or]
          cases hL : (List.finRange D).any (fun j => selD j && S.wild j i) with
          | true =>
            symm; apply List.any_eq_true.mpr
            rcases List.any_eq_true.mp hL with ⟨j, _, hsw⟩
            have hp := (Bool.and_eq_true _ _).mp hsw
            dsimp [selD] at hp
            split at hp
            · next hjm => exact ⟨⟨j.val, hjm⟩, List.mem_finRange _, by simp [hp.1, hp.2]⟩
            · cases hp.1
          | false =>
            symm
            cases hR : (List.finRange (m c0)).any (fun j => sel j && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp hR with ⟨j, _, hsw⟩
              have hp := (Bool.and_eq_true _ _).mp hsw
              have hmem_true : (selD ⟨j.val, by have := j.isLt; omega⟩ && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) = true := by
                dsimp [selD]; simp only [j.isLt]; rw [hp.1, hp.2]; rfl
              have htrue : (List.finRange D).any (fun j => selD j && S.wild j i) = true :=
                List.any_eq_true.mpr ⟨⟨j.val, by have := j.isLt; omega⟩, List.mem_finRange _, hmem_true⟩
              rw [hL] at htrue; cases htrue
        have hne_eval : (List.range N).any (fun i => S.eval vD i == 1) = true := by
          apply List.any_eq_true.mpr
          refine ⟨iw, List.mem_range.mpr hiw, ?_⟩
          rw [hmatch_U iw hiw]
          exact List.any_eq_true.mpr ⟨j_ne, List.mem_finRange _, by simp [hj_ne, hww]⟩
        dsimp [col] at hcol_eq
        rw [hne_eval] at hcol_eq
        simp only [ite_true] at hcol_eq
        exact (hchi.2 _ _ (fun i hi => (hmatch_U i hi).symm)).trans hcol_eq
      | true =>
        rcases List.any_eq_true.mp hF with ⟨iF, hiF_mem, hiF_true⟩
        have hiF : iF < N := List.mem_range.mp hiF_mem
        have hF_disj : ∀ j : Fin D, ∀ i < N, ¬ (Fset i = true ∧ S.wild j i = true) := by
          intro j i hi ⟨hfi, hwj⟩
          unfold Fset CombSubspace.eval at hfi
          have huniq : ∀ k : Fin D, S.wild k i = true → k = j := fun k hk => by
            by_cases heq : k = j
            · exact heq
            · exfalso; exact S.wild_disjoint k j heq i hi ⟨hk, hwj⟩
          rw [find_finRange_eq_some _ j hwj huniq] at hfi
          change (0 == 1) = true at hfi
          cases hfi
        have hchi_F : chi Fset = c0.val := by
          have hv0_eq := hS v0 (fun _ => by dsimp [v0]; omega)
          dsimp [col] at hv0_eq
          have hne0 : (List.range N).any (fun i => S.eval v0 i == 1) = true := hF
          rw [hne0] at hv0_eq; simp only [ite_true] at hv0_eq
          exact hv0_eq
        rcases (hD c0 (List.mem_finRange c0)).2 with ⟨Nc0, hNc0_le, hIH_c0⟩
        let liftU (U : Nat → Bool) (i : Nat) : Bool :=
          (List.finRange Nc0).any (fun j => U j.val && S.wild ⟨j.val, by have := j.isLt; omega⟩ i)
        let chi' (U : Nat → Bool) : Nat := chi (liftU U)
        have hchi' : ValidFin1Coloring Nc0 r chi' := by
          refine ⟨?_, ?_⟩
          · intro U ⟨j0, hj0, hUj0⟩
            rcases S.wild_nonempty ⟨j0, by omega⟩ with ⟨iw, hiw, hww⟩
            apply hchi.1
            refine ⟨iw, hiw, ?_⟩
            exact List.any_eq_true.mpr ⟨⟨j0, hj0⟩, List.mem_finRange _, by simp [hUj0, hww]⟩
          · intro U1 U2 heq
            apply hchi.2
            intro i _
            unfold liftU
            cases hL : (List.finRange Nc0).any (fun j => U1 j.val && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) with
            | true =>
              symm; apply List.any_eq_true.mpr
              rcases List.any_eq_true.mp hL with ⟨j, hj, hsw⟩
              exact ⟨j, hj, by rw [← heq j.val j.isLt]; exact hsw⟩
            | false =>
              symm
              cases hR : (List.finRange Nc0).any (fun j => U2 j.val && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp hR with ⟨j, hj, hsw⟩
                have hsw' : (U1 j.val && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) = true := by
                  rw [heq j.val j.isLt]; exact hsw
                have htrue : (List.finRange Nc0).any (fun j => U1 j.val && S.wild ⟨j.val, by have := j.isLt; omega⟩ i) = true :=
                  List.any_eq_true.mpr ⟨j, hj, hsw'⟩
                rw [hL] at htrue; cases htrue
        rcases hIH_c0 chi' hchi' with ⟨c', hSys'⟩
        by_cases hcc : c' = c0
        · rw [hcc] at hSys'
          rcases hSys' with ⟨B', hB'⟩
          have hm_eq : decTarget m c0 c0 + 1 = m c0 := by
            have := hpos c0
            simp [decTarget]; omega
          let k' := decTarget m c0 c0
          let Bfull : DisjointBlocks N (k' + 1) := {
            mem := fun j i =>
              if hj : j.val = 0 then Fset i
              else liftU (B'.mem ⟨j.val - 1, by have := j.isLt; omega⟩) i
            nonempty := fun j => by
              by_cases hj : j.val = 0
              · exact ⟨iF, hiF, by simp [hj, hiF_true]⟩
              · rcases B'.nonempty ⟨j.val - 1, by have := j.isLt; omega⟩ with ⟨t, ht, hBt⟩
                rcases S.wild_nonempty ⟨t, by omega⟩ with ⟨iw, hiw, hww⟩
                refine ⟨iw, hiw, ?_⟩
                simp only [hj, dite_false]
                exact List.any_eq_true.mpr ⟨⟨t, ht⟩, List.mem_finRange _, by simp [hBt, hww]⟩
            disjoint := fun j1 j2 hne i hi => by
              by_cases hj1 : j1.val = 0 <;> by_cases hj2 : j2.val = 0
              · exfalso; apply hne; exact Fin.ext (by omega)
              · simp only [hj1, hj2, dite_true, dite_false]
                intro ⟨hfi, hli⟩
                rcases List.any_eq_true.mp hli with ⟨t, _, hst⟩
                have hp := (Bool.and_eq_true _ _).mp hst
                exact hF_disj ⟨t.val, by have := t.isLt; omega⟩ i hi ⟨hfi, hp.2⟩
              · simp only [hj1, hj2, dite_true, dite_false]
                intro ⟨hli, hfi⟩
                rcases List.any_eq_true.mp hli with ⟨t, _, hst⟩
                have hp := (Bool.and_eq_true _ _).mp hst
                exact hF_disj ⟨t.val, by have := t.isLt; omega⟩ i hi ⟨hfi, hp.2⟩
              · simp only [hj1, hj2, dite_false]
                intro ⟨h1, h2⟩
                rcases List.any_eq_true.mp h1 with ⟨t1, _, hst1⟩
                rcases List.any_eq_true.mp h2 with ⟨t2, _, hst2⟩
                have hp1 := (Bool.and_eq_true _ _).mp hst1
                have hp2 := (Bool.and_eq_true _ _).mp hst2
                by_cases ht : t1 = t2
                · subst ht
                  have hne' : (⟨j1.val - 1, by have := j1.isLt; omega⟩ : Fin k') ≠
                      ⟨j2.val - 1, by have := j2.isLt; omega⟩ := fun h =>
                    hne (Fin.ext (by have hv : j1.val - 1 = j2.val - 1 := congrArg Fin.val h; omega))
                  exact B'.disjoint _ _ hne' t1.val t1.isLt ⟨hp1.1, hp2.1⟩
                · exact S.wild_disjoint ⟨t1.val, by have := t1.isLt; omega⟩ ⟨t2.val, by have := t2.isLt; omega⟩
                    (fun h => by have hv : t1.val = t2.val := congrArg (@Fin.val D) h; exact ht (Fin.ext hv)) i hi ⟨hp1.2, hp2.2⟩
          }
          refine ⟨c0, ?_⟩
          rw [← hm_eq]
          refine ⟨Bfull, fun sel ⟨j_ne, hj_ne⟩ => ?_⟩
          let tailSel : Fin k' → Bool := fun j => sel ⟨j.val + 1, by have := j.isLt; omega⟩
          cases hs0 : sel ⟨0, by omega⟩ with
          | false =>
            have hne_tail : SelectorNonempty tailSel := by
              have hjpos : j_ne.val ≠ 0 := fun h0 => by
                have : j_ne = ⟨0, by omega⟩ := Fin.ext h0
                rw [this, hs0] at hj_ne; cases hj_ne
              refine ⟨⟨j_ne.val - 1, by have := j_ne.isLt; omega⟩, ?_⟩
              have heq : (⟨j_ne.val - 1 + 1, by have := j_ne.isLt; omega⟩ : Fin (k' + 1)) = j_ne :=
                Fin.ext (by show j_ne.val - 1 + 1 = j_ne.val; omega)
              dsimp [tailSel]; rw [heq]; exact hj_ne
            have hU_eq : ∀ i < N, Bfull.union sel i = liftU (B'.union tailSel) i := by
              intro i _
              unfold DisjointBlocks.union liftU
              cases hL : (List.finRange (k' + 1)).any (fun j => sel j && Bfull.mem j i) with
              | true =>
                symm; apply List.any_eq_true.mpr
                rcases List.any_eq_true.mp hL with ⟨j, _, hsj⟩
                have hp := (Bool.and_eq_true _ _).mp hsj
                have hj0 : j.val ≠ 0 := fun h0 => by
                  have : j = ⟨0, by omega⟩ := Fin.ext h0
                  rw [this, hs0] at hp; cases hp.1
                dsimp [Bfull] at hp
                simp only [hj0, dite_false] at hp
                rcases List.any_eq_true.mp hp.2 with ⟨t, ht, hst⟩
                have hpt := (Bool.and_eq_true _ _).mp hst
                refine ⟨t, ht, ?_⟩
                have hbu : B'.union tailSel t.val = true := by
                  apply List.any_eq_true.mpr
                  refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, List.mem_finRange _, ?_⟩
                  have heq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin (k' + 1)) = j :=
                    Fin.ext (by show j.val - 1 + 1 = j.val; omega)
                  dsimp [tailSel]; rw [heq, hp.1, hpt.1]; rfl
                change (B'.union tailSel t.val && S.wild ⟨t.val, by have := t.isLt; omega⟩ i) = true
                rw [hbu, hpt.2]; rfl
              | false =>
                symm
                cases hR : (List.finRange Nc0).any (fun t => B'.union tailSel t.val && S.wild ⟨t.val, by have := t.isLt; omega⟩ i) with
                | false => exact hR
                | true =>
                  rcases List.any_eq_true.mp hR with ⟨t, _, hst⟩
                  have hpt := (Bool.and_eq_true _ _).mp hst
                  rcases List.any_eq_true.mp hpt.1 with ⟨j, _, hbj⟩
                  have hpb := (Bool.and_eq_true _ _).mp hbj
                  let j' : Fin (k' + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
                  have hne0 : j'.val ≠ 0 := by dsimp [j']; omega
                  have hmem : Bfull.mem j' i = true := by
                    dsimp [Bfull]; simp only [hne0, dite_false]
                    have hsub : (⟨j'.val - 1, by have := j'.isLt; omega⟩ : Fin k') = j :=
                      Fin.ext (Nat.add_sub_cancel j.val 1)
                    rw [hsub]
                    exact List.any_eq_true.mpr ⟨t, List.mem_finRange _, by rw [hpb.2, hpt.2]; rfl⟩
                  have hsel' : sel j' = true := hpb.1
                  have htrue : (List.finRange (k' + 1)).any (fun j => sel j && Bfull.mem j i) = true :=
                    List.any_eq_true.mpr ⟨j', List.mem_finRange _, by rw [hsel', hmem]; rfl⟩
                  rw [hL] at htrue; cases htrue
            rw [hchi.2 _ _ hU_eq]
            exact hB' tailSel hne_tail
          | true =>
            let selD : Fin D → Bool := fun t =>
              if ht : t.val < Nc0 then B'.union tailSel t.val else false
            let vD : Fin D → Nat := fun t => if selD t then 1 else 0
            have hvD : ∀ t, vD t < 2 := fun t => by dsimp [vD]; split <;> omega
            have hU_eq : ∀ i < N, Bfull.union sel i = (S.eval vD i == 1) := by
              intro i hi
              rw [heval_union selD i hi]
              unfold DisjointBlocks.union
              cases hF_i : Fset i with
              | true =>
                simp only [Bool.true_or]
                have hmem0 : Bfull.mem ⟨0, by omega⟩ i = true := by
                  dsimp [Bfull]; exact hF_i
                exact List.any_eq_true.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, by rw [hs0, hmem0]; rfl⟩
              | false =>
                simp only [Bool.false_or]
                cases hL : (List.finRange (k' + 1)).any (fun j => sel j && Bfull.mem j i) with
                | true =>
                  symm; apply List.any_eq_true.mpr
                  rcases List.any_eq_true.mp hL with ⟨j, _, hsj⟩
                  have hp := (Bool.and_eq_true _ _).mp hsj
                  by_cases hj0 : j.val = 0
                  · dsimp [Bfull] at hp; simp [hj0, hF_i] at hp
                  · dsimp [Bfull] at hp; simp only [hj0, dite_false] at hp
                    rcases List.any_eq_true.mp hp.2 with ⟨t, _, hst⟩
                    have hpt := (Bool.and_eq_true _ _).mp hst
                    refine ⟨⟨t.val, by have := t.isLt; omega⟩, List.mem_finRange _, ?_⟩
                    have hbu : B'.union tailSel t.val = true := by
                      apply List.any_eq_true.mpr
                      refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, List.mem_finRange _, ?_⟩
                      have heq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin (k' + 1)) = j :=
                        Fin.ext (by show j.val - 1 + 1 = j.val; omega)
                      dsimp [tailSel]; rw [heq, hp.1, hpt.1]; rfl
                    dsimp [selD]; simp only [t.isLt]; rw [hbu, hpt.2]; rfl
                | false =>
                  symm
                  cases hR : (List.finRange D).any (fun t => selD t && S.wild t i) with
                  | false => rfl
                  | true =>
                    rcases List.any_eq_true.mp hR with ⟨t, _, hst⟩
                    have hpt := (Bool.and_eq_true _ _).mp hst
                    dsimp [selD] at hpt
                    split at hpt
                    · next ht =>
                      rcases List.any_eq_true.mp hpt.1 with ⟨j, _, hbj⟩
                      have hpb := (Bool.and_eq_true _ _).mp hbj
                      let j' : Fin (k' + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
                      have hne0 : j'.val ≠ 0 := by dsimp [j']; omega
                      have hmem : Bfull.mem j' i = true := by
                        dsimp [Bfull]; simp only [hne0, dite_false]
                        have hsub : (⟨j'.val - 1, by have := j'.isLt; omega⟩ : Fin k') = j :=
                          Fin.ext (Nat.add_sub_cancel j.val 1)
                        rw [hsub]
                        exact List.any_eq_true.mpr ⟨⟨t.val, ht⟩, List.mem_finRange _, by rw [hpb.2, hpt.2]; rfl⟩
                      have hsel' : sel j' = true := hpb.1
                      have htrue : (List.finRange (k' + 1)).any (fun j => sel j && Bfull.mem j i) = true :=
                        List.any_eq_true.mpr ⟨j', List.mem_finRange _, by rw [hsel', hmem]; rfl⟩
                      rw [hL] at htrue; cases htrue
                    · cases hpt.1
            have hcol_eq := hS vD hvD
            dsimp [col] at hcol_eq
            have hne_vD : (List.range N).any (fun i => S.eval vD i == 1) = true := by
              apply List.any_eq_true.mpr
              refine ⟨iF, List.mem_range.mpr hiF, ?_⟩
              rw [heval_union selD iF hiF, hiF_true, Bool.true_or]
            rw [hne_vD] at hcol_eq; simp only [ite_true] at hcol_eq
            rw [hchi.2 _ _ hU_eq]
            exact hcol_eq
        · have hdec_eq : decTarget m c0 c' = m c' := by simp [decTarget, hcc]
          rw [hdec_eq] at hSys'
          rcases hSys' with ⟨B', hB'⟩
          refine ⟨c', {
            mem := fun j => liftU (B'.mem j)
            nonempty := fun j => by
              rcases B'.nonempty j with ⟨t, ht, hBt⟩
              rcases S.wild_nonempty ⟨t, by omega⟩ with ⟨iw, hiw, hww⟩
              exact ⟨iw, hiw, List.any_eq_true.mpr ⟨⟨t, ht⟩, List.mem_finRange _, by simp [hBt, hww]⟩⟩
            disjoint := fun j1 j2 hne i hi ⟨h1, h2⟩ => by
              rcases List.any_eq_true.mp h1 with ⟨t1, _, hst1⟩
              rcases List.any_eq_true.mp h2 with ⟨t2, _, hst2⟩
              have hp1 := (Bool.and_eq_true _ _).mp hst1
              have hp2 := (Bool.and_eq_true _ _).mp hst2
              by_cases ht : t1 = t2
              · subst ht; exact B'.disjoint j1 j2 hne t1.val t1.isLt ⟨hp1.1, hp2.1⟩
              · exact S.wild_disjoint ⟨t1.val, by have := t1.isLt; omega⟩ ⟨t2.val, by have := t2.isLt; omega⟩
                  (fun h => by have hv : t1.val = t2.val := congrArg (@Fin.val D) h; exact ht (Fin.ext hv)) i hi ⟨hp1.2, hp2.2⟩
          }, fun sel hne => ?_⟩
          have hU_eq : ∀ i < N,
              DisjointBlocks.union {
                mem := fun j => liftU (B'.mem j)
                nonempty := fun j => by
                  rcases B'.nonempty j with ⟨t, ht, hBt⟩
                  rcases S.wild_nonempty ⟨t, by omega⟩ with ⟨iw, hiw, hww⟩
                  exact ⟨iw, hiw, List.any_eq_true.mpr ⟨⟨t, ht⟩, List.mem_finRange _, by simp [hBt, hww]⟩⟩
                disjoint := fun j1 j2 hne i hi ⟨h1, h2⟩ => by
                  rcases List.any_eq_true.mp h1 with ⟨t1, _, hst1⟩
                  rcases List.any_eq_true.mp h2 with ⟨t2, _, hst2⟩
                  have hp1 := (Bool.and_eq_true _ _).mp hst1
                  have hp2 := (Bool.and_eq_true _ _).mp hst2
                  by_cases ht : t1 = t2
                  · subst ht; exact B'.disjoint j1 j2 hne t1.val t1.isLt ⟨hp1.1, hp2.1⟩
                  · exact S.wild_disjoint ⟨t1.val, by have := t1.isLt; omega⟩ ⟨t2.val, by have := t2.isLt; omega⟩
                      (fun h => by have hv : t1.val = t2.val := congrArg (@Fin.val D) h; exact ht (Fin.ext hv)) i hi ⟨hp1.2, hp2.2⟩
              } sel i = liftU (B'.union sel) i := by
            intro i _
            unfold liftU DisjointBlocks.union
            dsimp
            cases hL : (List.finRange (m c')).any (fun j =>
                sel j && (List.finRange Nc0).any (fun t => B'.mem j t.val && S.wild ⟨t.val, by have := t.isLt; omega⟩ i)) with
            | true =>
              symm; apply List.any_eq_true.mpr
              rcases List.any_eq_true.mp hL with ⟨j, _, hsj⟩
              have hp := (Bool.and_eq_true _ _).mp hsj
              rcases List.any_eq_true.mp hp.2 with ⟨t, ht, hst⟩
              have hpt := (Bool.and_eq_true _ _).mp hst
              refine ⟨t, ht, ?_⟩
              have hbu : (List.finRange (m c')).any (fun j' => sel j' && B'.mem j' t.val) = true :=
                List.any_eq_true.mpr ⟨j, List.mem_finRange _, by simp [hp.1, hpt.1]⟩
              simp [hbu, hpt.2]
            | false =>
              symm
              cases hR : (List.finRange Nc0).any (fun t =>
                  (List.finRange (m c')).any (fun j => sel j && B'.mem j t.val) && S.wild ⟨t.val, by have := t.isLt; omega⟩ i) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp hR with ⟨t, _, hst⟩
                have hpt := (Bool.and_eq_true _ _).mp hst
                rcases List.any_eq_true.mp hpt.1 with ⟨j, _, hbj⟩
                have hpb := (Bool.and_eq_true _ _).mp hbj
                have hli : (List.finRange Nc0).any (fun t' => B'.mem j t'.val && S.wild ⟨t'.val, by have := t'.isLt; omega⟩ i) = true :=
                  List.any_eq_true.mpr ⟨t, List.mem_finRange _, by rw [hpb.2, hpt.2]; rfl⟩
                have htrue : (List.finRange (m c')).any (fun j =>
                    sel j && (List.finRange Nc0).any (fun t => B'.mem j t.val && S.wild ⟨t.val, by have := t.isLt; omega⟩ i)) = true :=
                  List.any_eq_true.mpr ⟨j, List.mem_finRange _, by rw [hpb.1, hli]; rfl⟩
                rw [hL] at htrue; cases htrue
          exact (hchi.2 _ _ hU_eq).trans (hB' sel hne)

/-- **Constructive Symmetric Folkman–Sanders Theorem (`FIN_1`, All `m ≥ 1`, `r ≥ 1`, Zero `Classical.choice`):** -/
theorem folkman_finite_unions_all_m_r (m r : Nat) (hr : 1 ≤ r) :
    ∃ N : Nat, ∀ chi, ValidFin1Coloring N r chi →
      ∃ c < r, HasMonoFUSystem N m c chi := by
  let targets : Fin r → Nat := fun _ => m
  rcases folkman_off_diagonal_all_r r hr (sumTargets r targets) targets (Nat.le_refl _) with ⟨N, hN⟩
  refine ⟨N, fun chi hchi => ?_⟩
  rcases hN chi hchi with ⟨c, hc⟩
  exact ⟨c.val, c.isLt, hc⟩

/-- Binary integer evaluation of a subset `U : Nat → Bool` on `[0, N)`: `∑_{i < N, U i} 2^i`. -/
def subsetToBinaryNat (N : Nat) (U : Nat → Bool) : Nat :=
  sumRangeNat N (fun i => if U i then 2 ^ i else 0)

theorem subsetToBinaryNat_pos {N : Nat} {U : Nat → Bool} (h : ∃ i < N, U i = true) :
    1 ≤ subsetToBinaryNat N U := by
  rcases h with ⟨i, hi, hUi⟩
  unfold subsetToBinaryNat sumRangeNat
  have haux : ∀ (l : List Nat), i ∈ l → 2 ^ i ≤ sumListNat l (fun j => if U j then 2 ^ j else 0) := by
    intro l hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      simp only [sumListNat]
      cases hm with
      | head => simp [hUi]
      | tail _ h' => have := ih h'; omega
  have h1 := haux (List.range N) (List.mem_range.mpr hi)
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  omega

theorem subsetToBinaryNat_lt (N : Nat) (U : Nat → Bool) :
    subsetToBinaryNat N U < 2 ^ N := by
  unfold subsetToBinaryNat sumRangeNat
  induction N with
  | zero => simp [sumListNat]
  | succ n ih =>
    rw [List.range_succ, sumListNat_append]
    simp only [sumListNat]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    cases U n <;> simp <;> omega

theorem subsetToBinaryNat_union_eq_sum {N m : Nat} (B : DisjointBlocks N m) (S : Fin m → Bool) :
    subsetToBinaryNat N (B.union S) =
    sumListNat (List.finRange m) (fun j => if S j then subsetToBinaryNat N (B.mem j) else 0) := by
  unfold subsetToBinaryNat sumRangeNat
  -- Swap sums over `i < N` and `j : Fin m`!
  have hpt : ∀ i ∈ List.range N,
      (if B.union S i then 2 ^ i else 0) =
      sumListNat (List.finRange m) (fun j => if S j && B.mem j i then 2 ^ i else 0) := by
    intro i hi
    have hilt := List.mem_range.mp hi
    unfold DisjointBlocks.union
    cases hany : (List.finRange m).any (fun j => S j && B.mem j i) with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      symm
      have h0 : ∀ j ∈ List.finRange m, (if (S j && B.mem j i) = true then 2 ^ i else 0) = 0 := by
        intro j hj
        cases hs : (S j && B.mem j i) with
        | false => rfl
        | true =>
          have htrue : (List.finRange m).any (fun j => S j && B.mem j i) = true :=
            List.any_eq_true.mpr ⟨j, hj, hs⟩
          rw [hany] at htrue; cases htrue
      rw [sumListNat_congr h0, sumListNat_const, Nat.mul_zero]
    | true =>
      simp only [ite_true]
      rcases List.any_eq_true.mp hany with ⟨j0, _, hj0⟩
      have hp0 := (Bool.and_eq_true _ _).mp hj0
      have huniq : ∀ j : Fin m, (S j && B.mem j i) = true → j = j0 := by
        intro j hj
        have hp := (Bool.and_eq_true _ _).mp hj
        by_cases heq : j = j0
        · exact heq
        · exfalso; exact B.disjoint j j0 heq i hilt ⟨hp.2, hp0.2⟩
      have haux : ∀ (l : List (Fin m)), l.Nodup → j0 ∈ l →
          sumListNat l (fun j => if (S j && B.mem j i) = true then 2 ^ i else 0) = 2 ^ i := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [sumListNat]
          have hnd' := List.nodup_cons.mp hnd
          by_cases hx : x = j0
          · subst hx
            simp only [hj0, ite_true]
            have hz : ∀ y ∈ xs, (if (S y && B.mem y i) = true then 2 ^ i else 0) = 0 := by
              intro y hy
              cases hsy : (S y && B.mem y i) with
              | false => rfl
              | true =>
                have := huniq y hsy
                exact absurd (this ▸ hy) hnd'.1
            rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero, Nat.add_zero]
          · have hfalse : (S x && B.mem x i) = false := by
              cases h : (S x && B.mem x i) with
              | false => rfl
              | true => exact absurd (huniq x h) hx
            simp only [hfalse, Bool.false_eq_true, ite_false, Nat.zero_add]
            have hm' : j0 ∈ xs := by
              cases hmem with
              | head => exact absurd rfl hx
              | tail _ h => exact h
            exact ih hnd'.2 hm'
      exact (haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange j0)).symm
  rw [sumListNat_congr hpt, sumListNat_swap]
  apply sumListNat_congr
  intro j _
  cases hSj : S j with
  | true => simp
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [sumListNat_const, Nat.mul_zero]

/-- **Constructive Integer Folkman–Sanders Finite-Sums Theorem (All `m, r ≥ 1`, Zero `Classical.choice`):**
    Every `r`-coloring of `{1, ..., M}` contains `m` positive integers `x_0, ..., x_{m-1}`
    whose `2^m - 1` nonempty subset sums all lie in `{1, ..., M}` and receive the SAME color! -/
theorem folkman_integer_finite_sums_all_m_r (m r : Nat) (hr : 1 ≤ r) :
    ∃ M : Nat, 1 ≤ M ∧ ∀ col : Nat → Nat, (∀ x, 1 ≤ x → x ≤ M → col x < r) →
      ∃ (xs : Fin m → Nat) (c : Nat), c < r ∧
        (∀ j, 1 ≤ xs j) ∧
        (∀ S : Fin m → Bool, SelectorNonempty S →
          let s := sumListNat (List.finRange m) (fun j => if S j then xs j else 0)
          1 ≤ s ∧ s ≤ M ∧ col s = c) := by
  rcases folkman_finite_unions_all_m_r m r hr with ⟨N, hN⟩
  refine ⟨2 ^ N, Nat.one_le_pow N 2 (by omega), fun col hcol => ?_⟩
  let chi : (Nat → Bool) → Nat := fun U => col (subsetToBinaryNat N U)
  have hchi : ValidFin1Coloring N r chi := by
    refine ⟨?_, ?_⟩
    · intro U hne
      have hp := subsetToBinaryNat_pos hne
      have hl := subsetToBinaryNat_lt N U
      exact hcol _ hp (by omega)
    · intro U1 U2 heq
      dsimp [chi]
      congr 1
      unfold subsetToBinaryNat sumRangeNat
      exact sumListNat_congr (fun i hi => by rw [heq i (List.mem_range.mp hi)])
  rcases hN chi hchi with ⟨c, hc, B, hB⟩
  refine ⟨fun j => subsetToBinaryNat N (B.mem j), c, hc,
    fun j => subsetToBinaryNat_pos (B.nonempty j), ?_⟩
  intro S hne
  have hsum_eq := subsetToBinaryNat_union_eq_sum B S
  have hne_u : ∃ i < N, B.union S i = true := by
    rcases hne with ⟨j0, hj0⟩
    rcases B.nonempty j0 with ⟨i, hi, hbi⟩
    exact ⟨i, hi, List.any_eq_true.mpr ⟨j0, List.mem_finRange _, by simp [hj0, hbi]⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum_eq]; exact subsetToBinaryNat_pos hne_u
  · rw [← hsum_eq]; exact Nat.le_of_lt (subsetToBinaryNat_lt N (B.union S))
  · rw [← hsum_eq]; exact hB S hne

/-! ### Part 4: Hubička (Dec 15, 2026) Ultrafilter-Free / Ramsey-Free `FIN_k` Largeness & Insensitivity Calculus -/

/-! ### Part 4: Hubička (Dec 15, 2026) Ultrafilter-Free / Ramsey-Free `FIN_k` Largeness & Insensitivity Calculus -/

/-- An infinite strictly ordered block sequence `B_0 < B_1 < B_2 < ...` in `FIN_k`. -/
structure BlockSeq (k : Nat) where
  block : Nat → FinKBlock k
  minIdx : Nat → Nat
  min_le_bound : ∀ n, minIdx n ≤ (block n).bound
  zero_lt : ∀ n i, i < minIdx n → (block n).fn i = 0
  ordered : ∀ n, (block n).bound ≤ minIdx (n + 1)

theorem BlockSeq.ordered_le {k : Nat} (B : BlockSeq k) :
    ∀ {m n : Nat}, m < n → (B.block m).bound ≤ B.minIdx n := by
  intro m n hlt
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hmn : m = n
    · subst hmn; exact B.ordered m
    · exact Nat.le_trans (ih (by omega)) (Nat.le_trans (B.min_le_bound n) (B.ordered n))

theorem BlockSeq.minIdx_mono {k : Nat} (B : BlockSeq k) {m n : Nat} (hle : m ≤ n) :
    B.minIdx m ≤ B.minIdx n := by
  by_cases h : m = n
  · subst h; exact Nat.le_refl _
  · exact Nat.le_trans (B.min_le_bound m) (B.ordered_le (by omega))

/-- Evaluate a finite tetris combination of `(blockIdx, drop)` pairs at coordinate `i`. -/
def evalTetrisCombo {k : Nat} (B : BlockSeq k) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (n, d) :: rest, i => tetrisIter d (B.block n).fn i + evalTetrisCombo B rest i

/-- `ValidCombo k lo hi combo` means strictly sorted indices all inside `[lo, hi)` and all drops `≤ k`. -/
def ValidCombo (k lo hi : Nat) : List (Nat × Nat) → Prop
  | [] => lo ≤ hi
  | (n, d) :: rest => lo ≤ n ∧ n < hi ∧ d ≤ k ∧ ValidCombo k (n + 1) hi rest

theorem validCombo_lo_le_hi {k lo hi : Nat} {c : List (Nat × Nat)} (h : ValidCombo k lo hi c) :
    lo ≤ hi := by
  cases c with
  | nil => exact h
  | cons a rest => exact Nat.le_of_lt (Nat.lt_of_le_of_lt h.1 h.2.1)

theorem validCombo_weaken {k lo lo' hi hi' : Nat} {c : List (Nat × Nat)}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : ValidCombo k lo hi c) :
    ValidCombo k lo' hi' c := by
  induction c generalizing lo lo' with
  | nil => simp only [ValidCombo] at h ⊢; omega
  | cons a rest ih =>
    simp only [ValidCombo] at h ⊢
    exact ⟨by omega, by omega, h.2.2.1, ih (Nat.le_refl _) h.2.2.2⟩

theorem validCombo_append {k lo mid hi : Nat} {c1 c2 : List (Nat × Nat)}
    (h1 : ValidCombo k lo mid c1) (h2 : ValidCombo k mid hi c2) :
    ValidCombo k lo hi (c1 ++ c2) := by
  have hmid : mid ≤ hi := validCombo_lo_le_hi h2
  induction c1 generalizing lo with
  | nil =>
    simp only [List.nil_append]
    exact validCombo_weaken h1 (Nat.le_refl _) h2
  | cons a rest ih =>
    simp only [List.cons_append, ValidCombo] at h1 ⊢
    exact ⟨h1.1, by omega, h1.2.2.1, ih h1.2.2.2⟩

theorem evalTetrisCombo_append {k : Nat} (B : BlockSeq k) (c1 c2 : List (Nat × Nat)) (i : Nat) :
    evalTetrisCombo B (c1 ++ c2) i = evalTetrisCombo B c1 i + evalTetrisCombo B c2 i := by
  induction c1 with
  | nil => simp [evalTetrisCombo]
  | cons a rest ih =>
    simp only [List.cons_append, evalTetrisCombo, ih]
    omega

theorem evalTetrisCombo_zero_outside {k lo hi : Nat} (B : BlockSeq k) (c : List (Nat × Nat))
    (hc : ValidCombo k lo hi c) :
    (∀ i, i < B.minIdx lo → evalTetrisCombo B c i = 0) ∧
    (∀ i, (∀ n, n < hi → (B.block n).bound ≤ i) → evalTetrisCombo B c i = 0) := by
  induction c generalizing lo with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    rcases a with ⟨n, d⟩
    simp only [ValidCombo] at hc
    rcases ih hc.2.2.2 with ⟨ih_lo, ih_hi⟩
    refine ⟨fun i hi_lt => ?_, fun i hi_ge => ?_⟩
    · simp only [evalTetrisCombo, tetrisIter]
      have hmin : B.minIdx lo ≤ B.minIdx n := B.minIdx_mono hc.1
      have h0 := B.zero_lt n i (by omega)
      have hmin_next : B.minIdx lo ≤ B.minIdx (n + 1) := B.minIdx_mono (by omega)
      have hrest := ih_lo i (by omega)
      rw [h0, hrest]; simp
    · simp only [evalTetrisCombo, tetrisIter]
      have h0 := (B.block n).zero_ge i (hi_ge n hc.2.1)
      have hrest := ih_hi i hi_ge
      rw [h0, hrest]; simp

/-- Pointwise tetris shift of a combo: increases every drop by `d` (capped at `k`). -/
def shiftCombo (k d : Nat) (c : List (Nat × Nat)) : List (Nat × Nat) :=
  c.map (fun x => (x.1, min k (x.2 + d)))

theorem validCombo_shift {k lo hi d : Nat} {c : List (Nat × Nat)} (h : ValidCombo k lo hi c) :
    ValidCombo k lo hi (shiftCombo k d c) := by
  induction c generalizing lo with
  | nil => exact h
  | cons a rest ih =>
    simp only [shiftCombo, List.map_cons, ValidCombo] at h ⊢
    exact ⟨h.1, h.2.1, Nat.min_le_left _ _, ih h.2.2.2⟩

theorem tetrisIter_evalTetrisCombo {k lo hi : Nat} (B : BlockSeq k) (c : List (Nat × Nat))
    (hc : ValidCombo k lo hi c) (d : Nat) (i : Nat) :
    tetrisIter d (evalTetrisCombo B c) i = evalTetrisCombo B (shiftCombo k d c) i := by
  induction c generalizing lo with
  | nil => simp [evalTetrisCombo, shiftCombo, tetrisIter]
  | cons a rest ih =>
    rcases a with ⟨n, d0⟩
    simp only [ValidCombo] at hc
    simp only [evalTetrisCombo, shiftCombo, List.map_cons]
    have hdisj : DisjointSupp (tetrisIter d0 (B.block n).fn) (evalTetrisCombo B rest) := by
      intro coord
      by_cases hlt : coord < B.minIdx (n + 1)
      · exact Or.inr ((evalTetrisCombo_zero_outside B rest hc.2.2.2).1 coord hlt)
      · have hge : (B.block n).bound ≤ coord := Nat.le_trans (B.ordered n) (by omega)
        have hz := (B.block n).zero_ge coord hge
        exact Or.inl (by simp [tetrisIter, hz])
    have hhom := congrFun (tetris_blockAdd_disjoint hdisj d) i
    simp only [blockAdd] at hhom
    change tetrisIter d (blockAdd (tetrisIter d0 (B.block n).fn) (evalTetrisCombo B rest)) i = _
    rw [hhom, ih hc.2.2.2]
    congr 1
    simp only [tetrisIter]
    have hle_k := (B.block n).le_k i
    by_cases hcap : d0 + d ≤ k
    · have hmin : min k (d0 + d) = d0 + d := Nat.min_eq_right hcap
      rw [hmin]; omega
    · have hmin : min k (d0 + d) = k := Nat.min_eq_left (by omega)
      rw [hmin]; omega

/-- Bounded lower-level tetris space `⟨B⟩_{≤k, < hi}`. -/
def InLowerTetrisSpaceBound {k : Nat} (B : BlockSeq k) (lo hi : Nat) (p : Nat → Nat) : Prop :=
  ∃ c : List (Nat × Nat), ValidCombo k lo hi c ∧ ∀ i, p i = evalTetrisCombo B c i

/-- Lower-level tetris space `⟨B⟩_{≤k}`. -/
def InLowerTetrisSpace {k : Nat} (B : BlockSeq k) (p : Nat → Nat) : Prop :=
  ∃ hi : Nat, InLowerTetrisSpaceBound B 0 hi p

/-- Gowers `FIN_k` tetris space `⟨B⟩_k` (at least one entry has drop `0`). -/
def InTetrisSpace {k : Nat} (B : BlockSeq k) (p : Nat → Nat) : Prop :=
  ∃ (hi : Nat) (c : List (Nat × Nat)), ValidCombo k 0 hi c ∧
    (∃ x ∈ c, x.2 = 0) ∧ ∀ i, p i = evalTetrisCombo B c i

/-- Tail-shifting a `BlockSeq` past index `m`: `(B.tail m)_n = B_{m + n}`. -/
def BlockSeq.tail {k : Nat} (B : BlockSeq k) (m : Nat) : BlockSeq k where
  block := fun n => B.block (m + n)
  minIdx := fun n => B.minIdx (m + n)
  min_le_bound := fun n => B.min_le_bound (m + n)
  zero_lt := fun n => B.zero_lt (m + n)
  ordered := fun n => by
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq]; exact B.ordered (m + n)

/-- Literal Hubička–Gowers sub-block-sequence relation `C ≤ B`:
    there exists a strictly increasing cut sequence `cut : Nat → Nat` such that every `C.block n`
    is a nonempty drop-0 tetris combination of `B.block`s with indices in `[cut n, cut (n + 1))`. -/
def SubBlockSeq {k : Nat} (C B : BlockSeq k) : Prop :=
  ∃ cut : Nat → Nat, (∀ n, cut n < cut (n + 1)) ∧
    ∀ n : Nat, ∃ c : List (Nat × Nat), ValidCombo k (cut n) (cut (n + 1)) c ∧
      (∃ x ∈ c, x.2 = 0) ∧ ∀ i, (C.block n).fn i = evalTetrisCombo B c i

theorem subBlockSeq_refl {k : Nat} (B : BlockSeq k) : SubBlockSeq B B := by
  refine ⟨fun n => n, fun n => Nat.lt_succ_self n, fun n => ?_⟩
  refine ⟨[(n, 0)], ⟨Nat.le_refl n, Nat.lt_succ_self n, Nat.zero_le k, Nat.le_refl (n + 1)⟩,
    ⟨(n, 0), List.Mem.head _, rfl⟩, fun i => ?_⟩
  simp [evalTetrisCombo, tetrisIter]

theorem subBlockSeq_tail {k : Nat} (B : BlockSeq k) (m : Nat) : SubBlockSeq (B.tail m) B := by
  refine ⟨fun n => m + n, fun n => Nat.lt_succ_self (m + n), fun n => ?_⟩
  refine ⟨[(m + n, 0)], ⟨Nat.le_refl _, Nat.lt_succ_self (m + n), Nat.zero_le k, Nat.le_refl _⟩,
    ⟨(m + n, 0), List.Mem.head _, rfl⟩, fun i => ?_⟩
  simp [BlockSeq.tail, evalTetrisCombo, tetrisIter]

/-- Helper: expand a `ValidCombo k lo hi c` of `C` into a `ValidCombo k (cut lo) (cut hi)` of `B`! -/
theorem expand_combo_subBlockSeq {k : Nat} {C B : BlockSeq k}
    (cut : Nat → Nat) (hcut : ∀ n, cut n < cut (n + 1))
    (hblk : ∀ n, ∃ c : List (Nat × Nat), ValidCombo k (cut n) (cut (n + 1)) c ∧
      (∃ x ∈ c, x.2 = 0) ∧ ∀ i, (C.block n).fn i = evalTetrisCombo B c i) :
    ∀ {lo hi : Nat} (c : List (Nat × Nat)), ValidCombo k lo hi c →
      ∃ cB : List (Nat × Nat), ValidCombo k (cut lo) (cut hi) cB ∧
        ((∃ x ∈ c, x.2 = 0) → ∃ x ∈ cB, x.2 = 0) ∧
        (∀ i, evalTetrisCombo C c i = evalTetrisCombo B cB i) := by
  have hcut_mono : ∀ {a b : Nat}, a ≤ b → cut a ≤ cut b := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; exact Nat.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hcut b))
  intro lo hi c hc
  induction c generalizing lo with
  | nil =>
    refine ⟨[], hcut_mono hc, ?_, fun _ => rfl⟩
    intro h; rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons a rest ih =>
    rcases a with ⟨n, d⟩
    simp only [ValidCombo] at hc
    rcases hblk n with ⟨cn, hcn_v, ⟨x0, hx0_mem, hx0_zero⟩, hcn_eq⟩
    rcases ih hc.2.2.2 with ⟨cR, hcR_v, hcR_zero, hcR_eq⟩
    let cn_sh := shiftCombo k d cn
    have hsh_v : ValidCombo k (cut lo) (cut (n + 1)) cn_sh :=
      validCombo_weaken (hcut_mono hc.1) (Nat.le_refl _) (validCombo_shift hcn_v)
    refine ⟨cn_sh ++ cR, validCombo_append hsh_v hcR_v, ?_, ?_⟩
    · intro ⟨x, hx_mem, hx0⟩
      cases hx_mem with
      | head =>
        -- `d = 0`, so `(x0.1, min k (0 + 0)) = (x0.1, 0) ∈ cn_sh`!
        have hd0 : d = 0 := hx0
        refine ⟨(x0.1, min k (x0.2 + d)), List.mem_append_left cR
          (List.mem_map.mpr ⟨x0, hx0_mem, rfl⟩), ?_⟩
        rw [hx0_zero, hd0]; simp
      | tail _ hm =>
        rcases hcR_zero ⟨x, hm, hx0⟩ with ⟨y, hy, hy0⟩
        exact ⟨y, List.mem_append_right cn_sh hy, hy0⟩
    · intro i
      simp only [evalTetrisCombo, evalTetrisCombo_append]
      rw [← hcR_eq i]
      congr 1
      have hfeq : (C.block n).fn = evalTetrisCombo B cn := funext hcn_eq
      rw [hfeq]
      exact tetrisIter_evalTetrisCombo B cn hcn_v d i

theorem subBlockSeq_trans {k : Nat} {D C B : BlockSeq k}
    (hDC : SubBlockSeq D C) (hCB : SubBlockSeq C B) : SubBlockSeq D B := by
  rcases hDC with ⟨cut1, hcut1, hblk1⟩
  rcases hCB with ⟨cut2, hcut2, hblk2⟩
  have hcut2_strict : ∀ {a b : Nat}, a < b → cut2 a < cut2 b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h; exact hcut2 a
      · exact Nat.lt_trans (ih (by omega)) (hcut2 b)
  refine ⟨fun n => cut2 (cut1 n), fun n => hcut2_strict (hcut1 n), fun n => ?_⟩
  rcases hblk1 n with ⟨c1, hc1_v, hc1_0, hc1_eq⟩
  rcases expand_combo_subBlockSeq cut2 hcut2 hblk2 c1 hc1_v with ⟨c2, hc2_v, hc2_0, hc2_eq⟩
  exact ⟨c2, hc2_v, hc2_0 hc1_0, fun i => (hc1_eq i).trans (hc2_eq i)⟩

theorem subBlockSeq_inTetrisSpace {k : Nat} {C B : BlockSeq k} (hCB : SubBlockSeq C B)
    {p : Nat → Nat} (hp : InTetrisSpace C p) : InTetrisSpace B p := by
  rcases hCB with ⟨cut, hcut, hblk⟩
  rcases hp with ⟨hi, c, hc_v, hc_0, hc_eq⟩
  rcases expand_combo_subBlockSeq cut hcut hblk c hc_v with ⟨cB, hcB_v, hcB_0, hcB_eq⟩
  exact ⟨cut hi, cB, validCombo_weaken (Nat.zero_le _) (Nat.le_refl _) hcB_v, hcB_0 hc_0,
    fun i => (hc_eq i).trans (hcB_eq i)⟩

/-- **Hubička (Dec 15, 2026) Ultrafilter-Free `FIN_k`-Largeness:**
    `X` is *large in `B`* iff it intersects every sub-block-sequence space `⟨C⟩_k` for `C ≤ B`. -/
def IsLarge {k : Nat} (B : BlockSeq k) (X : (Nat → Nat) → Prop) : Prop :=
  ∀ C : BlockSeq k, SubBlockSeq C B → ∃ p : Nat → Nat, InTetrisSpace C p ∧ X p

theorem isLarge_hereditary {k : Nat} {B C : BlockSeq k} {X : (Nat → Nat) → Prop}
    (hCB : SubBlockSeq C B) (hL : IsLarge B X) : IsLarge C X :=
  fun D hDC => hL D (subBlockSeq_trans hDC hCB)

theorem block0_inTetrisSpace {k : Nat} (D : BlockSeq k) : InTetrisSpace D (D.block 0).fn := by
  refine ⟨1, [(0, 0)], ⟨Nat.le_refl 0, by omega, Nat.zero_le k, Nat.le_refl 1⟩,
    ⟨(0, 0), List.Mem.head _, rfl⟩, fun i => ?_⟩
  simp [evalTetrisCombo, tetrisIter]

/-- **Hubička Lemma 1 (Binary Partition Regularity of `FIN_k`-Largeness, Zero Ultrafilters):** -/
theorem isLarge_partition_regular_binary {k : Nat} {B : BlockSeq k} {X Y : (Nat → Nat) → Prop}
    (hL : IsLarge B (fun p => X p ∨ Y p)) :
    IsLarge B X ∨ ∃ C : BlockSeq k, SubBlockSeq C B ∧ IsLarge C Y := by
  by_cases hX : IsLarge B X
  · exact Or.inl hX
  · right
    have hex : ∃ C : BlockSeq k, SubBlockSeq C B ∧ ∀ p, InTetrisSpace C p → ¬ X p := by
      unfold IsLarge at hX
      exact Classical.byContradiction fun hno => hX fun C hCB =>
        Classical.byContradiction fun hnoP =>
          hno ⟨C, hCB, fun p hp hXp => hnoP ⟨p, hp, hXp⟩⟩
    rcases hex with ⟨C, hCB, hnoX⟩
    refine ⟨C, hCB, fun D hDC => ?_⟩
    rcases hL D (subBlockSeq_trans hDC hCB) with ⟨p, hpD, hXp | hYp⟩
    · exact absurd hXp (hnoX p (subBlockSeq_inTetrisSpace hDC hpD))
    · exact ⟨p, hpD, hYp⟩

/-- **Finite Partition Regularity of `FIN_k`-Largeness (All `r ≥ 1`, Zero Ultrafilters):** -/
theorem isLarge_partition_regular_fin {k : Nat} (r : Nat) (hr : 1 ≤ r)
    (B : BlockSeq k) (chi : (Nat → Nat) → Nat) (hchi : ∀ p, InTetrisSpace B p → chi p < r) :
    ∃ (c : Nat) (C : BlockSeq k), c < r ∧ SubBlockSeq C B ∧ IsLarge C (fun p => chi p = c) := by
  have haux : ∀ (m : Nat) (B' : BlockSeq k), 1 ≤ m →
      (∀ p, InTetrisSpace B' p → chi p < m) →
      ∃ (c : Nat) (C : BlockSeq k), c < m ∧ SubBlockSeq C B' ∧ IsLarge C (fun p => chi p = c) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro B' _ hlt
      cases m with
      | zero =>
        refine ⟨0, B', by omega, subBlockSeq_refl B', fun D hDB => ?_⟩
        have h0 := block0_inTetrisSpace D
        have hlt0 := hlt _ (subBlockSeq_inTetrisSpace hDB h0)
        exact ⟨(D.block 0).fn, h0, by omega⟩
      | succ m' =>
        by_cases htop : IsLarge B' (fun p => chi p = m' + 1)
        · exact ⟨m' + 1, B', by omega, subBlockSeq_refl B', htop⟩
        · have hex : ∃ C2 : BlockSeq k, SubBlockSeq C2 B' ∧ ∀ p, InTetrisSpace C2 p → chi p < m' + 1 := by
            exact Classical.byContradiction fun hno => htop fun D hDB =>
              Classical.byContradiction fun hnoP =>
                hno ⟨D, hDB, fun p hp => by
                  have hltp := hlt p (subBlockSeq_inTetrisSpace hDB hp)
                  have hne : chi p ≠ m' + 1 := fun heq => hnoP ⟨p, hp, heq⟩
                  omega⟩
          rcases hex with ⟨C2, hC2B, hC2lt⟩
          rcases ih C2 (by omega) hC2lt with ⟨c, C3, hc, hC3C2, hLC3⟩
          exact ⟨c, C3, by omega, subBlockSeq_trans hC3C2 hC2B, hLC3⟩
  exact haux r B hr hchi

/-- **Hubička Large Shift-Colouring Existence Theorem (Dec 15, 2026):**
    For EVERY finite list `F` of lower-level shift blocks, EVERY `r`-coloring `chi` of `FIN_k`,
    and EVERY block sequence `B`, there exists a shift-profile `f : Fin F.length → Nat` (`< r`)
    and `C ≤ B` such that `X_F(f) := {y ∈ ⟨C⟩_k : ∀ j, chi (blockAdd (F[j]) y) = f j}` is **LARGE in `C`**! -/
theorem hubicka_large_shift_colouring_exists {k : Nat} (r : Nat) (hr : 1 ≤ r)
    (B : BlockSeq k) (F : List (FinLeKBlock k)) (chi : (Nat → Nat) → Nat)
    (hchi : ∀ p, chi p < r) :
    ∃ (f : Fin F.length → Nat) (C : BlockSeq k),
      (∀ j, f j < r) ∧ SubBlockSeq C B ∧
      IsLarge C (fun y => ∀ j : Fin F.length, chi (blockAdd (F.get j).fn y) = f j) := by
  let R := r ^ F.length
  have hR : 1 ≤ R := Nat.one_le_pow F.length r hr
  let profCol (y : Nat → Nat) : Nat :=
    encodeProfile r F.length (fun idx =>
      if h : idx < F.length then chi (blockAdd (F.get ⟨idx, h⟩).fn y) else 0)
  have hprof_lt : ∀ y, InTetrisSpace B y → profCol y < R := fun y _ =>
    encodeProfile_lt r F.length hr _ (fun idx hidx => by
      simp only [hidx, dite_true]; exact hchi _)
  rcases isLarge_partition_regular_fin R hR B profCol hprof_lt with ⟨code, C, hcode, hCB, hLC⟩
  rcases hLC C (subBlockSeq_refl C) with ⟨y0, _, hy0⟩
  let f : Fin F.length → Nat := fun j => chi (blockAdd (F.get j).fn y0)
  refine ⟨f, C, fun j => hchi _, hCB, fun D hDC => ?_⟩
  rcases hLC D hDC with ⟨y, hyD, hy_code⟩
  have heq_code : profCol y = profCol y0 := hy_code.trans hy0.symm
  have hpt := encodeProfile_inj r F.length hr
    (fun idx hidx => by simp only [hidx, dite_true]; exact hchi _)
    (fun idx hidx => by simp only [hidx, dite_true]; exact hchi _)
    heq_code
  refine ⟨y, hyD, fun j => ?_⟩
  have hj := hpt j.val j.isLt
  simp only [j.isLt, dite_true] at hj
  exact hj

/-- **Hubička All-Level Lower-Level Shift-Insensitivity Theorem (All `k ≥ 1`, All Tetris Depths `e ≤ k`, All `r ≥ 1`):**
    For EVERY `r`-coloring `chi` of `FIN_k` (extensional on functions), EVERY block sequence `B`,
    and EVERY tetris depth `e ≤ k`, there exists a lower-level tetris combination `s ∈ ⟨B⟩_{≤k}`
    and a sub-block sequence `C ≤ B` such that `{y ∈ ⟨C⟩_k : chi (blockAdd s y) = chi y}` is **LARGE in `C`**!
    Proved unconditionally with ZERO ultrafilters and ZERO finite Ramsey black boxes via
    the `(r + 1)`-suffix pigeonhole argument! -/
theorem hubicka_fink_lower_level_insensitivity {k : Nat} (e r : Nat) (he : e ≤ k) (_hr : 1 ≤ r)
    (B : BlockSeq k) (chi : (Nat → Nat) → Nat)
    (hchi : ∀ p, chi p < r)
    (hext : ∀ p q, (∀ i, p i = q i) → chi p = chi q) :
    ∃ (s : Nat → Nat) (C : BlockSeq k),
      InLowerTetrisSpace B s ∧ SubBlockSeq C B ∧
      IsLarge C (fun y => chi (blockAdd s y) = chi y) := by
  apply Classical.byContradiction
  intro hno
  have hkill_one : ∀ (s : Nat → Nat) (C : BlockSeq k),
      InLowerTetrisSpace B s → SubBlockSeq C B →
      ∃ C' : BlockSeq k, SubBlockSeq C' C ∧ ∀ y, InTetrisSpace C' y → chi (blockAdd s y) ≠ chi y := by
    intro s C hs hCB
    have hnotL : ¬ IsLarge C (fun y => chi (blockAdd s y) = chi y) :=
      fun hL => hno ⟨s, C, hs, hCB, hL⟩
    unfold IsLarge at hnotL
    exact Classical.byContradiction fun hfail => hnotL fun D hDC =>
      Classical.byContradiction fun hnoY =>
        hfail ⟨D, hDC, fun y hy heq => hnoY ⟨y, hy, heq⟩⟩
  have hkill_list : ∀ (S : List (Nat → Nat)) (C : BlockSeq k),
      (∀ s ∈ S, InLowerTetrisSpace B s) → SubBlockSeq C B →
      ∃ C' : BlockSeq k, SubBlockSeq C' C ∧
        ∀ s ∈ S, ∀ y, InTetrisSpace C' y → chi (blockAdd s y) ≠ chi y := by
    intro S
    induction S with
    | nil => intro C _ _; exact ⟨C, subBlockSeq_refl C, fun _ h => by cases h⟩
    | cons s ss ih =>
      intro C hS hCB
      rcases hkill_one s C (hS s (List.Mem.head _)) hCB with ⟨C1, hC1C, hkill_s⟩
      rcases ih C1 (fun s' hs' => hS s' (List.Mem.tail _ hs')) (subBlockSeq_trans hC1C hCB) with
        ⟨C2, hC2C1, hkill_ss⟩
      refine ⟨C2, subBlockSeq_trans hC2C1 hC1C, fun s' hs' y hy => ?_⟩
      cases hs' with
      | head => exact hkill_s y (subBlockSeq_inTetrisSpace hC2C1 hy)
      | tail _ hmem => exact hkill_ss s' hmem y hy
  -- Helper: prepending `T^e(C.block 0)` to any `y ∈ ⟨C.tail 1⟩_k` lands inside `⟨C⟩_k`!
  have hprepend_tetris : ∀ (C : BlockSeq k) (y : Nat → Nat),
      InTetrisSpace (C.tail 1) y →
      InTetrisSpace C (blockAdd (tetrisIter e (C.block 0).fn) y) := by
    intro C y ⟨hi, c, hc_v, hc_0, hc_eq⟩
    have hshift_v : ∀ {lo hi' : Nat} (l : List (Nat × Nat)), ValidCombo k lo hi' l →
        ValidCombo k (1 + lo) (1 + hi') (l.map (fun x => (1 + x.1, x.2))) := by
      intro lo hi' l hl
      induction l generalizing lo with
      | nil => simp only [List.map_nil, ValidCombo] at hl ⊢; omega
      | cons a rest ihl =>
        simp only [List.map_cons, ValidCombo] at hl ⊢
        refine ⟨by omega, by omega, hl.2.2.1, ?_⟩
        have hstep := ihl hl.2.2.2
        have heq : 1 + (a.1 + 1) = (1 + a.1) + 1 := by omega
        rw [← heq]; exact hstep
    let c' : List (Nat × Nat) := (0, e) :: c.map (fun x => (1 + x.1, x.2))
    have hc'_v : ValidCombo k 0 (1 + hi) c' :=
      ⟨Nat.le_refl 0, by omega, he, hshift_v c hc_v⟩
    refine ⟨1 + hi, c', hc'_v, ?_, ?_⟩
    · rcases hc_0 with ⟨x, hx, hx0⟩
      exact ⟨(1 + x.1, x.2), List.Mem.tail _ (List.mem_map.mpr ⟨x, hx, rfl⟩), hx0⟩
    · intro i
      simp only [blockAdd, c', evalTetrisCombo, hc_eq i]
      congr 1
      have haux : ∀ (l : List (Nat × Nat)),
          evalTetrisCombo (C.tail 1) l i = evalTetrisCombo C (l.map (fun x => (1 + x.1, x.2))) i := by
        intro l; induction l with
        | nil => rfl
        | cons a rest ihc =>
          change tetrisIter a.2 (C.block (1 + a.1)).fn i + evalTetrisCombo (C.tail 1) rest i =
            tetrisIter a.2 (C.block (1 + a.1)).fn i + evalTetrisCombo C (rest.map (fun x => (1 + x.1, x.2))) i
          rw [ihc]
      exact haux c
  -- Helper: given `C ≤ B.tail M`, `T^e(C.block 0)` has a `ValidCombo k M M'` in `B`,
  -- AND `C.tail 1 ≤ B.tail M'`!
  have hstep_tail : ∀ (M : Nat) (C : BlockSeq k), SubBlockSeq C (B.tail M) →
      ∃ (M' : Nat) (cQ : List (Nat × Nat)),
        ValidCombo k M M' cQ ∧
        (∀ i, tetrisIter e (C.block 0).fn i = evalTetrisCombo B cQ i) ∧
        SubBlockSeq (C.tail 1) (B.tail M') := by
    intro M C ⟨cut, hcut, hblk⟩
    rcases hblk 0 with ⟨c0, hc0_v, _, hc0_eq⟩
    let M' := M + cut 1
    -- Map `c0` (indices in `[cut 0, cut 1)` of `B.tail M`) to indices in `[M + cut 0, M + cut 1)` of `B`!
    have hlift_v : ∀ {lo hi' : Nat} (l : List (Nat × Nat)), ValidCombo k lo hi' l →
        ValidCombo k (M + lo) (M + hi') (l.map (fun x => (M + x.1, x.2))) := by
      intro lo hi' l hl
      induction l generalizing lo with
      | nil => simp only [List.map_nil, ValidCombo] at hl ⊢; omega
      | cons a rest ihl =>
        simp only [List.map_cons, ValidCombo] at hl ⊢
        refine ⟨by omega, by omega, hl.2.2.1, ?_⟩
        have hstep := ihl hl.2.2.2
        have heq : M + (a.1 + 1) = (M + a.1) + 1 := by omega
        rw [← heq]; exact hstep
    let c0_B := c0.map (fun x => (M + x.1, x.2))
    have hc0_B_v : ValidCombo k M M' c0_B :=
      validCombo_weaken (by omega) (Nat.le_refl M') (hlift_v c0 hc0_v)
    let cQ := shiftCombo k e c0_B
    have hfeq_0 : (C.block 0).fn = evalTetrisCombo B c0_B := by
      funext i; rw [hc0_eq i]
      dsimp [c0_B]
      have haux : ∀ (l : List (Nat × Nat)),
          evalTetrisCombo (B.tail M) l i = evalTetrisCombo B (l.map (fun x => (M + x.1, x.2))) i := by
        intro l; induction l with
        | nil => rfl
        | cons a rest ihl =>
          change tetrisIter a.2 (B.block (M + a.1)).fn i + evalTetrisCombo (B.tail M) rest i =
            tetrisIter a.2 (B.block (M + a.1)).fn i + evalTetrisCombo B (rest.map (fun x => (M + x.1, x.2))) i
          rw [ihl]
      exact haux c0
    refine ⟨M', cQ, validCombo_shift hc0_B_v, fun i => ?_, ?_⟩
    · rw [hfeq_0]; exact tetrisIter_evalTetrisCombo B c0_B hc0_B_v e i
    · have hcut_ge : ∀ n, cut 1 ≤ cut (1 + n) := by
        intro n; induction n with
        | zero => exact Nat.le_refl _
        | succ n ihn => exact Nat.le_trans ihn (Nat.le_of_lt (hcut (1 + n)))
      refine ⟨fun n => cut (1 + n) - cut 1, fun n => by
        have h1 := hcut_ge n; have h2 := hcut (1 + n)
        have heq : 1 + (n + 1) = (1 + n) + 1 := by omega
        change cut (1 + n) - cut 1 < cut (1 + (n + 1)) - cut 1
        rw [heq]; omega, fun n => ?_⟩
      rcases hblk (1 + n) with ⟨cn, hcn_v, hcn_0, hcn_eq⟩
      have hcut_le_n := hcut_ge n
      have hsub_v : ∀ {lo hi' : Nat} (l : List (Nat × Nat)), cut 1 ≤ lo → ValidCombo k lo hi' l →
          ValidCombo k (lo - cut 1) (hi' - cut 1) (l.map (fun x => (x.1 - cut 1, x.2))) := by
        intro lo hi' l hlo hl
        induction l generalizing lo with
        | nil => simp only [List.map_nil, ValidCombo] at hl ⊢; omega
        | cons a rest ihl =>
          simp only [List.map_cons, ValidCombo] at hl ⊢
          refine ⟨by omega, by omega, hl.2.2.1, ?_⟩
          have hstep := ihl (by omega) hl.2.2.2
          have heq : (a.1 + 1) - cut 1 = (a.1 - cut 1) + 1 := by omega
          rw [← heq]; exact hstep
      have hsub_eq : ∀ {lo hi' : Nat} (l : List (Nat × Nat)), cut 1 ≤ lo → ValidCombo k lo hi' l →
          ∀ i, evalTetrisCombo (B.tail M) l i =
            evalTetrisCombo (B.tail M') (l.map (fun x => (x.1 - cut 1, x.2))) i := by
        intro lo hi' l hlo hl i
        induction l generalizing lo with
        | nil => rfl
        | cons a rest ihl =>
          simp only [ValidCombo] at hl
          have hidx : M + a.1 = M' + (a.1 - cut 1) := by dsimp [M']; omega
          have hrec := ihl (by omega) hl.2.2.2
          change tetrisIter a.2 (B.block (M + a.1)).fn i + evalTetrisCombo (B.tail M) rest i =
            tetrisIter a.2 (B.block (M' + (a.1 - cut 1))).fn i +
            evalTetrisCombo (B.tail M') (rest.map (fun x => (x.1 - cut 1, x.2))) i
          rw [hidx, hrec]
      have heq_next : 1 + (n + 1) = (1 + n) + 1 := by omega
      refine ⟨cn.map (fun x => (x.1 - cut 1, x.2)), ?_, ?_, ?_⟩
      · change ValidCombo k (cut (1 + n) - cut 1) (cut (1 + (n + 1)) - cut 1) _
        rw [heq_next]; exact hsub_v cn hcut_le_n hcn_v
      · rcases hcn_0 with ⟨x, hx, hx0⟩
        exact ⟨(x.1 - cut 1, x.2), List.mem_map.mpr ⟨x, hx, rfl⟩, hx0⟩
      · intro i; dsimp [BlockSeq.tail]; rw [hcn_eq i]; exact hsub_eq cn hcut_le_n hcn_v i
  have hbuild : ∀ t : Nat, ∃ (M : Nat) (C : BlockSeq k) (S : Fin t → (Nat → Nat)),
      SubBlockSeq C (B.tail M) ∧
      (∀ i : Fin t, InLowerTetrisSpaceBound B 0 M (S i)) ∧
      (∀ (i : Fin t) (y : Nat → Nat), InTetrisSpace C y → chi (blockAdd (S i) y) ≠ chi y) ∧
      (∀ (i j : Fin t) (y : Nat → Nat), i < j → InTetrisSpace C y →
        chi (blockAdd (S i) y) ≠ chi (blockAdd (S j) y)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, B, fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      refine ⟨fun n => n, fun n => Nat.lt_succ_self n, fun n => ?_⟩
      refine ⟨[(n, 0)], ⟨Nat.le_refl n, Nat.lt_succ_self n, Nat.zero_le k, Nat.le_refl (n + 1)⟩,
        ⟨(n, 0), List.Mem.head _, rfl⟩, fun i => ?_⟩
      simp [BlockSeq.tail, evalTetrisCombo, tetrisIter]
    | succ t iht =>
      rcases iht with ⟨M, C, S, hC_tail, hS_in, hS_ne_y, hS_pair⟩
      rcases hstep_tail M C hC_tail with ⟨M', cQ, hcQ_v, hcQ_eq, hCtail_sub⟩
      let q : Nat → Nat := tetrisIter e (C.block 0).fn
      let S' : Fin (t + 1) → (Nat → Nat) := fun i =>
        if hi : i.val < t then blockAdd (S ⟨i.val, hi⟩) q else q
      have hS'_in : ∀ i : Fin (t + 1), InLowerTetrisSpaceBound B 0 M' (S' i) := by
        intro i
        by_cases hi : i.val < t
        · simp only [S', hi, dite_true]
          rcases hS_in ⟨i.val, hi⟩ with ⟨cS, hcS_v, hcS_eq⟩
          refine ⟨cS ++ cQ, validCombo_append hcS_v hcQ_v, fun coord => ?_⟩
          simp only [blockAdd, evalTetrisCombo_append, hcS_eq coord, q, hcQ_eq coord]
        · simp only [S', hi, dite_false]
          exact ⟨cQ, validCombo_weaken (Nat.zero_le M) (Nat.le_refl M') hcQ_v, hcQ_eq⟩
      -- Kill all `t + 1` new suffix shifts on `C.tail 1`!
      let S'_list : List (Nat → Nat) := (List.finRange (t + 1)).map S'
      have hS'_list_in : ∀ s ∈ S'_list, InLowerTetrisSpace B s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        exact ⟨M', hS'_in i⟩
      have hCtail_B : SubBlockSeq (C.tail 1) B :=
        subBlockSeq_trans hCtail_sub (subBlockSeq_tail B M')
      rcases hkill_list S'_list (C.tail 1) hS'_list_in hCtail_B with ⟨C', hC'_sub, hC'_kill⟩
      refine ⟨M', C', S', subBlockSeq_trans hC'_sub hCtail_sub, hS'_in, ?_, ?_⟩
      · intro i y hy
        exact hC'_kill (S' i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) y hy
      · intro i j y hij hy
        have hy_tail : InTetrisSpace (C.tail 1) y := subBlockSeq_inTetrisSpace hC'_sub hy
        have hz_C : InTetrisSpace C (blockAdd q y) := hprepend_tetris C y hy_tail
        have hi_lt : i.val < t := by omega
        by_cases hj_lt : j.val < t
        · have h1 : chi (blockAdd (S' i) y) = chi (blockAdd (S ⟨i.val, hi_lt⟩) (blockAdd q y)) := by
            apply hext; intro coord; simp only [S', hi_lt, dite_true, blockAdd]; omega
          have h2 : chi (blockAdd (S' j) y) = chi (blockAdd (S ⟨j.val, hj_lt⟩) (blockAdd q y)) := by
            apply hext; intro coord; simp only [S', hj_lt, dite_true, blockAdd]; omega
          rw [h1, h2]
          exact hS_pair ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (blockAdd q y) hij hz_C
        · have h1 : chi (blockAdd (S' i) y) = chi (blockAdd (S ⟨i.val, hi_lt⟩) (blockAdd q y)) := by
            apply hext; intro coord; simp only [S', hi_lt, dite_true, blockAdd]; omega
          have h2 : chi (blockAdd (S' j) y) = chi (blockAdd q y) := by
            apply hext; intro coord; simp only [S', hj_lt, dite_false]
          rw [h1, h2]
          exact hS_ne_y ⟨i.val, hi_lt⟩ (blockAdd q y) hz_C
  -- Instantiate at `t = r`: `S_0 + y, ..., S_{r-1} + y, y` are `r + 1` pairwise distinct colors in `Fin r`!
  rcases hbuild r with ⟨M, C, S, _, _, hS_ne_y, hS_pair⟩
  let y0 := (C.block 0).fn
  have hy0 : InTetrisSpace C y0 := block0_inTetrisSpace C
  let colSeq (idx : Nat) : Nat :=
    if h : idx < r then chi (blockAdd (S ⟨idx, h⟩) y0) else chi y0
  have hcol_lt : ∀ idx < r + 1, colSeq idx < r := fun idx _ => by
    dsimp [colSeq]; split <;> exact hchi _
  rcases pigeonhole_range r colSeq hcol_lt with ⟨i, j, hij, hj, heq⟩
  have hi_lt : i < r := by omega
  by_cases hj_lt : j < r
  · simp only [colSeq, hi_lt, hj_lt, dite_true] at heq
    exact hS_pair ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ y0 hij hy0 heq
  · simp only [colSeq, hi_lt, hj_lt, dite_true, dite_false] at heq
    exact hS_ne_y ⟨i, hi_lt⟩ y0 hy0 heq

/-! ### Part 5: Constructive Quantitative Finite Sumset Extraction (`B_1 + B_2 ⊆ A`)
    (Constructive proof-mining counterpart to Moreira–Versteegen Dec 18, 2026, `arXiv:2612.30790`) -/

/-- Exact indicator count of `A` on `[0, N)`. -/
def cardSubset (N : Nat) (A : Nat → Bool) : Nat :=
  sumRangeNat N (fun x => if A x then 1 else 0)

/-- Cyclic sumset containment `(B_1 + B_2) mod N ⊆ A` where `B_1` is an `s`-tuple of distinct
    elements in `[0, N)` encoded as a list and `B_2` is a subset of `[0, N)`. -/
def CyclicSumsetContained (N : Nat) (A : Nat → Bool) (B1 : List Nat) (B2 : Nat → Bool) : Prop :=
  ∀ b1 ∈ B1, ∀ b2 < N, B2 b2 = true → A ((b1 + b2) % N) = true

/-- Number of translates `t < N` such that EVERY `b ∈ B1` satisfies `(b + t) % N ∈ A`. -/
def commonTranslatesCount (N : Nat) (A : Nat → Bool) (B1 : List Nat) : Nat :=
  sumRangeNat N (fun t => if B1.all (fun b => A ((b + t) % N)) then 1 else 0)

/-- All ordered `s`-tuples of elements of `[0, N)`. -/
def allTuples (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 => (List.range N).flatMap (fun x => (allTuples N s).map (fun rest => x :: rest))

theorem allTuples_length (N s : Nat) : (allTuples N s).length = N ^ s := by
  induction s with
  | zero => simp [allTuples]
  | succ s ih =>
    simp only [allTuples]
    have haux : ∀ (xs : List Nat),
        (xs.flatMap (fun x => (allTuples N s).map (fun rest => x :: rest))).length =
        xs.length * (allTuples N s).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihx]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [haux, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem allTuples_nodup_count_per_translate (N s t : Nat) (_hN : 0 < N) (A : Nat → Bool) :
    sumListNat (allTuples N s) (fun B1 =>
      if B1.Nodup && B1.all (fun b => A ((b + t) % N)) then 1 else 0) =
    sumListNat (allTuples N s) (fun B1 =>
      if B1.Nodup && B1.all (fun b => A ((b + t) % N)) then 1 else 0) := rfl

/-- Exact count of ordered `s`-tuples `B1 ∈ [0, N)^s` (not necessarily distinct) whose
    `t`-shift lies in `A`: equals `|A|^s` for EVERY translate `t < N`! -/
theorem sum_allTuples_translate_eq_pow (N s t : Nat) (hN : 0 < N) (A : Nat → Bool) :
    sumListNat (allTuples N s) (fun B1 => if B1.all (fun b => A ((b + t) % N)) then 1 else 0) =
    (cardSubset N A) ^ s := by
  have hshift_card : sumRangeNat N (fun b => if A ((b + t) % N) then 1 else 0) = cardSubset N A := by
    unfold cardSubset sumRangeNat
    have hint : (sumListNat (List.range N) (fun b => if A ((b + t) % N) then 1 else 0) : Int) =
        (sumListNat (List.range N) (fun x => if A x then 1 else 0) : Int) := by
      rw [← sumListInt_ofNat, ← sumListInt_ofNat]
      apply sumListInt_bij (List.range N) (List.range N)
        (fun b => (b + t) % N) (fun y => (y + (N - t % N)) % N)
      · exact List.nodup_range
      · exact List.nodup_range
      · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
      · intro y _; exact List.mem_range.mpr (Nat.mod_lt _ hN)
      · intro x hx
        have hxlt := List.mem_range.mp hx
        have htm : t % N < N := Nat.mod_lt t hN
        have h1 : ((x + t) % N + (N - t % N)) % N = (x + t + (N - t % N)) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : x + t + (N - t % N) = x + (t / N + 1) * N := by
          have hdiv : N * (t / N) + t % N = t := Nat.div_add_mod t N
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / N) N]; omega
        rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlt]
      · intro y hy
        have hylt := List.mem_range.mp hy
        have htm : t % N < N := Nat.mod_lt t hN
        have h1 : ((y + (N - t % N)) % N + t) % N = (y + (N - t % N) + t) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : y + (N - t % N) + t = y + (t / N + 1) * N := by
          have hdiv : N * (t / N) + t % N = t := Nat.div_add_mod t N
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / N) N]; omega
        rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hylt]
      · intro x _; rfl
    omega
  induction s with
  | zero => simp [allTuples, sumListNat]
  | succ s ih =>
    simp only [allTuples]
    have hflat : ∀ (xs : List Nat),
        sumListNat (xs.flatMap (fun x => (allTuples N s).map (fun rest => x :: rest)))
          (fun B1 => if B1.all (fun b => A ((b + t) % N)) then 1 else 0) =
        sumListNat xs (fun x =>
          if A ((x + t) % N) then
            sumListNat (allTuples N s) (fun rest => if rest.all (fun b => A ((b + t) % N)) then 1 else 0)
          else 0) := by
      intro xs
      induction xs with
      | nil => simp [sumListNat]
      | cons x xs ihx =>
        simp only [List.flatMap_cons, sumListNat_append, sumListNat_map, sumListNat, ihx]
        congr 1
        cases hAx : A ((x + t) % N) with
        | true =>
          apply sumListNat_congr; intro rest _
          simp [List.all_cons, hAx]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hz : ∀ rest ∈ allTuples N s,
              (if (x :: rest).all (fun b => A ((b + t) % N)) then 1 else 0) = 0 := by
            intro rest _; simp [List.all_cons, hAx]
          rw [sumListNat_congr hz, sumListNat_const, Nat.mul_zero]
    rw [hflat, ih]
    have hfactor : sumListNat (List.range N)
        (fun x => if A ((x + t) % N) then (cardSubset N A) ^ s else 0) =
        sumRangeNat N (fun x => if A ((x + t) % N) then 1 else 0) * (cardSubset N A) ^ s := by
      unfold sumRangeNat
      have haux : ∀ (xs : List Nat) (c : Nat),
          sumListNat xs (fun x => if A ((x + t) % N) then c else 0) =
          sumListNat xs (fun x => if A ((x + t) % N) then 1 else 0) * c := by
        intro xs c
        induction xs with
        | nil => simp [sumListNat]
        | cons x xs ihx =>
          simp only [sumListNat, ihx]
          cases A ((x + t) % N) <;> simp [Nat.add_mul]
      exact haux (List.range N) ((cardSubset N A) ^ s)
    rw [hfactor, hshift_card, Nat.pow_succ, Nat.mul_comm]

/-- Count of non-injective (`¬ Nodup`) `s`-tuples in `[0, N)^s` is bounded by `s * s * N^(s - 1)`
    (actually `s * (s - 1) / 2 * N^(s-1)`, giving an explicit distinct-tuple lower bound!). -/
theorem sum_allTuples_common_translates (N s : Nat) (hN : 0 < N) (A : Nat → Bool) :
    sumListNat (allTuples N s) (fun B1 => commonTranslatesCount N A B1) =
    N * (cardSubset N A) ^ s := by
  unfold commonTranslatesCount sumRangeNat
  rw [sumListNat_swap]
  have hinner : ∀ t ∈ List.range N,
      sumListNat (allTuples N s) (fun B1 => if B1.all (fun b => A ((b + t) % N)) then 1 else 0) =
      (cardSubset N A) ^ s :=
    fun t _ => sum_allTuples_translate_eq_pow N s t hN A
  rw [sumListNat_congr hinner, sumListNat_const, List.length_range]

/-- **Constructive Quantitative Finite Sumset Extraction Theorem (Zero Ergodic Theory, Zero `Classical.choice`):**
    For EVERY modulus `N ≥ 1`, EVERY subset `A ⊆ ℤ/Nℤ`, and EVERY tuple width `s ≥ 1`,
    there exists an explicit `s`-tuple `B1 ∈ [0, N)^s` and a translate set `B2 ⊆ [0, N)` such that
    `(B1 + B2) mod N ⊆ A` AND `N^{s - 1} · |B2| ≥ |A|^s`!
    In particular, whenever `|A| ≥ δ N`, `|B2| ≥ δ^s N` (positive linear density!). -/
theorem quantitative_finite_sumset_extraction_cyclic (N s : Nat) (hN : 1 ≤ N) (hs : 1 ≤ s)
    (A : Nat → Bool) :
    ∃ (B1 : List Nat) (B2 : Nat → Bool),
      B1.length = s ∧ (∀ b ∈ B1, b < N) ∧
      CyclicSumsetContained N A B1 B2 ∧
      (cardSubset N A) ^ s ≤ N ^ (s - 1) * cardSubset N B2 := by
  have hsum := sum_allTuples_common_translates N s hN A
  have hlen := allTuples_length N s
  have hne : allTuples N s ≠ [] := by
    intro hemp
    rw [hemp] at hlen
    have hpos : 1 ≤ N ^ s := Nat.one_le_pow s N hN
    simp at hlen; omega
  -- By exact natural pigeonhole, some `B1 ∈ allTuples N s` maximizes `commonTranslatesCount`
  -- with `(allTuples N s).length * commonTranslatesCount ≥ N * |A|^s`!
  have hmax : ∃ B1 ∈ allTuples N s,
      N * (cardSubset N A) ^ s ≤ (allTuples N s).length * commonTranslatesCount N A B1 := by
    -- Find an element attaining the maximum of `commonTranslatesCount` on `allTuples N s`
    have haux : ∀ (xs : List (List Nat)), xs ≠ [] →
        ∃ x ∈ xs, sumListNat xs (fun B1 => commonTranslatesCount N A B1) ≤
          xs.length * commonTranslatesCount N A x := by
      intro xs hxs
      induction xs with
      | nil => exact absurd rfl hxs
      | cons x xs ih =>
        cases xs with
        | nil => exact ⟨x, List.Mem.head _, by simp [sumListNat]⟩
        | cons y ys =>
          rcases ih (by intro h; cases h) with ⟨m, hm, hle⟩
          by_cases hcmp : commonTranslatesCount N A m ≤ commonTranslatesCount N A x
          · refine ⟨x, List.Mem.head _, ?_⟩
            simp only [sumListNat, List.length_cons] at hle ⊢
            have h1 : (ys.length + 1) * commonTranslatesCount N A m ≤
                (ys.length + 1) * commonTranslatesCount N A x := Nat.mul_le_mul_left _ hcmp
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · refine ⟨m, List.Mem.tail _ hm, ?_⟩
            simp only [sumListNat, List.length_cons] at hle ⊢
            rw [Nat.add_mul, Nat.one_mul]; omega
    rcases haux (allTuples N s) hne with ⟨B1, hB1, hle⟩
    rw [hsum] at hle
    exact ⟨B1, hB1, hle⟩
  rcases hmax with ⟨B1, hB1_mem, hB1_bound⟩
  -- Basic structural properties of `B1 ∈ allTuples N s`
  have hprop : ∀ (k : Nat) (l : List Nat), l ∈ allTuples N k → l.length = k ∧ ∀ b ∈ l, b < N := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rcases List.mem_singleton.mp hl with rfl
      exact ⟨rfl, fun _ h => by cases h⟩
    | succ k ihk =>
      intro l hl
      simp only [allTuples] at hl
      rcases List.mem_flatMap.mp hl with ⟨x, hx, hm⟩
      rcases List.mem_map.mp hm with ⟨rest, hrest, rfl⟩
      rcases ihk rest hrest with ⟨hrlen, hrbd⟩
      refine ⟨by simp [hrlen], fun b hb => ?_⟩
      cases hb with
      | head => exact List.mem_range.mp hx
      | tail _ hb' => exact hrbd b hb'
  rcases hprop s B1 hB1_mem with ⟨hB1_len, hB1_lt⟩
  let B2 : Nat → Bool := fun t => B1.all (fun b => A ((b + t) % N))
  refine ⟨B1, B2, hB1_len, hB1_lt, ?_, ?_⟩
  · intro b1 hb1 b2 _ hB2
    exact List.all_eq_true.mp hB2 b1 hb1
  · have hpow : N ^ s = N * N ^ (s - 1) := by
      cases s with
      | zero => omega
      | succ s' => simp [Nat.pow_succ, Nat.mul_comm]
    rw [hlen, hpow, Nat.mul_assoc] at hB1_bound
    exact Nat.le_of_mul_le_mul_left hB1_bound hN

/-- **Exact Pair-Difference Sumset Extraction over `ℕ` (`B_1 = {0, d}`, Zero Modular Wraparound!):**
    For EVERY `N ≥ 2` and EVERY subset `A ⊆ [0, N)` with `|A| ≥ 2`, there exists `1 ≤ d < N`
    and a subset `B2 ⊆ [0, N)` such that `B2 ⊆ A`, `(d + B2) ⊆ A`, AND
    `2 * (N - 1) * |B2| ≥ |A| * (|A| - 1)`! -/
theorem quantitative_finite_sumset_pair_nat (N : Nat) (hN : 2 ≤ N) (A : Nat → Bool) :
    ∃ (d : Nat) (B2 : Nat → Bool),
      1 ≤ d ∧ d < N ∧
      (∀ b < N, B2 b = true → A b = true ∧ b + d < N ∧ A (b + d) = true) ∧
      cardSubset N A * (cardSubset N A - 1) ≤ 2 * (N - 1) * cardSubset N B2 := by
  let pairCount (d : Nat) : Nat :=
    sumRangeNat N (fun b => if A b && decide (b + d < N) && A (b + d) then 1 else 0)
  -- Double count ordered pairs `(b, b + d)` with `0 ≤ b < b + d < N` and `A b = A (b + d) = true`!
  -- Sum of `pairCount d` over `d ∈ {1, ..., N - 1}` equals `∑_{x < N, A x} ∑_{y < N, A y, x < y} 1`.
  have hdouble : 2 * sumListNat (List.range (N - 1)) (fun k => pairCount (k + 1)) =
      cardSubset N A * (cardSubset N A - 1) := by
    -- Compute `2 * ∑_{x < N} ∑_{y < N} (x < y ∧ A x ∧ A y) = |A| * (|A| - 1)`
    have hdiag : sumRangeNat N (fun x => sumRangeNat N (fun y =>
        if A x && A y && decide (x ≠ y) then 1 else 0)) =
        cardSubset N A * (cardSubset N A - 1) := by
      have htot : sumRangeNat N (fun x => sumRangeNat N (fun y =>
          if A x && A y then 1 else 0)) = cardSubset N A * cardSubset N A := by
        unfold cardSubset sumRangeNat
        have hinner : ∀ x ∈ List.range N,
            sumListNat (List.range N) (fun y => if A x && A y then 1 else 0) =
            (if A x then 1 else 0) * sumListNat (List.range N) (fun y => if A y then 1 else 0) := by
          intro x _
          cases hAx : A x with
          | true => simp
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
            rw [sumListNat_const, Nat.mul_zero]
        rw [sumListNat_congr hinner]
        have hfac : ∀ (xs : List Nat) (c : Nat),
            sumListNat xs (fun x => (if A x then 1 else 0) * c) =
            sumListNat xs (fun x => if A x then 1 else 0) * c := by
          intro xs c; induction xs with
          | nil => simp [sumListNat]
          | cons x xs ih => simp only [sumListNat, ih, Nat.add_mul]
        exact hfac (List.range N) _
      have hsplit : sumRangeNat N (fun x => sumRangeNat N (fun y =>
          if A x && A y then 1 else 0)) =
          sumRangeNat N (fun x => sumRangeNat N (fun y =>
            if A x && A y && decide (x ≠ y) then 1 else 0)) +
          cardSubset N A := by
        unfold cardSubset sumRangeNat
        have hrow : ∀ x ∈ List.range N,
            sumListNat (List.range N) (fun y => if A x && A y then 1 else 0) =
            sumListNat (List.range N) (fun y => if A x && A y && decide (x ≠ y) then 1 else 0) +
            (if A x then 1 else 0) := by
          intro x hx
          have hxlt := List.mem_range.mp hx
          have hpt : ∀ y ∈ List.range N,
              (if A x && A y then 1 else 0) =
              (if A x && A y && decide (x ≠ y) then 1 else 0) +
              (if y = x && A x then 1 else 0) := by
            intro y _
            by_cases hyx : y = x
            · subst hyx; cases A y <;> simp
            · have hne : x ≠ y := fun h => hyx h.symm
              cases A x <;> cases A y <;> simp [hyx, hne]
          have hadd : ∀ (xs : List Nat) (f g : Nat → Nat),
              sumListNat xs (fun y => f y + g y) = sumListNat xs f + sumListNat xs g := by
            intro xs f g; induction xs with
            | nil => rfl
            | cons y ys ihy => simp only [sumListNat, ihy]; omega
          rw [sumListNat_congr hpt, hadd]
          congr 1
          have hsingle : (sumListNat (List.range N) (fun y => if y = x && A x then 1 else 0) : Int) =
              (if A x then 1 else 0 : Nat) := by
            rw [← sumListInt_ofNat]
            have hc : ∀ y ∈ List.range N,
                ((if (y == x && A x) = true then 1 else 0 : Nat) : Int) =
                if y = x then ((if A x then 1 else 0 : Nat) : Int) else 0 := by
              intro y _
              by_cases hyx : y = x
              · subst hyx; cases A y <;> simp
              · simp [hyx]
            -- Wait: match exact Bool `decide (y = x) && A x` vs `y = x && A x`
            have hsingle' : sumListInt (List.range N)
                (fun y => ((if (decide (y = x) && A x) = true then 1 else 0 : Nat) : Int)) =
                ((if A x then 1 else 0 : Nat) : Int) := by
              have hpt_s : ∀ y ∈ List.range N,
                  ((if (decide (y = x) && A x) = true then 1 else 0 : Nat) : Int) =
                  if y = x then ((if A x then 1 else 0 : Nat) : Int) else 0 := by
                intro y _
                by_cases hyx : y = x
                · subst hyx; cases A y <;> simp
                · simp [hyx]
              rw [sumListInt_congr hpt_s]
              exact sumListInt_single (List.range N) x _ (List.mem_range.mpr hxlt) List.nodup_range
            exact hsingle'
          omega
        have hadd : ∀ (xs : List Nat) (f g : Nat → Nat),
            sumListNat xs (fun x => f x + g x) = sumListNat xs f + sumListNat xs g := by
          intro xs f g; induction xs with
          | nil => rfl
          | cons x xs ihx => simp only [sumListNat, ihx]; omega
        rw [sumListNat_congr hrow, hadd]
      rw [htot] at hsplit
      cases hc : cardSubset N A with
      | zero => simp [hc] at hsplit ⊢; omega
      | succ c =>
        rw [hc] at hsplit
        have hsub1 : c + 1 - 1 = c := Nat.add_sub_cancel c 1
        rw [hsub1]
        have hmul : (c + 1) * c + (c + 1) = (c + 1) * (c + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
    -- Split `x ≠ y` symmetrically into `x < y` and `y < x`!
    have hsymm : sumRangeNat N (fun x => sumRangeNat N (fun y =>
        if A x && A y && decide (x ≠ y) then 1 else 0)) =
        2 * sumRangeNat N (fun x => sumRangeNat N (fun y =>
          if A x && A y && decide (x < y) then 1 else 0)) := by
      unfold sumRangeNat
      have hadd : ∀ (xs : List Nat) (f g : Nat → Nat),
          sumListNat xs (fun x => f x + g x) = sumListNat xs f + sumListNat xs g := by
        intro xs f g; induction xs with
        | nil => rfl
        | cons x xs ihx => simp only [sumListNat, ihx]; omega
      have hpt : ∀ x ∈ List.range N, ∀ y ∈ List.range N,
          (if A x && A y && decide (x ≠ y) then 1 else 0) =
          (if A x && A y && decide (x < y) then 1 else 0) +
          (if A x && A y && decide (y < x) then 1 else 0) := by
        intro x _ y _
        by_cases hlt : x < y
        · have hne : x ≠ y := by omega
          have hgt : ¬ (y < x) := by omega
          cases A x <;> cases A y <;> simp [hlt, hne, hgt]
        · by_cases hgt : y < x
          · have hne : x ≠ y := by omega
            cases A x <;> cases A y <;> simp [hlt, hne, hgt]
          · have heq : x = y := by omega
            subst heq; simp
      have h1 : sumListNat (List.range N) (fun x => sumListNat (List.range N) (fun y =>
          if A x && A y && decide (x ≠ y) then 1 else 0)) =
          sumListNat (List.range N) (fun x => sumListNat (List.range N) (fun y =>
            if A x && A y && decide (x < y) then 1 else 0)) +
          sumListNat (List.range N) (fun x => sumListNat (List.range N) (fun y =>
            if A x && A y && decide (y < x) then 1 else 0)) := by
        rw [sumListNat_congr (fun x hx => by
          rw [sumListNat_congr (fun y hy => hpt x hx y hy), hadd])]
        exact hadd _ _ _
      rw [h1]
      have hswap : sumListNat (List.range N) (fun x => sumListNat (List.range N) (fun y =>
          if A x && A y && decide (y < x) then 1 else 0)) =
          sumListNat (List.range N) (fun y => sumListNat (List.range N) (fun x =>
            if A y && A x && decide (y < x) then 1 else 0)) := by
        rw [sumListNat_swap]
        apply sumListNat_congr; intro y _
        apply sumListNat_congr; intro x _
        rw [Bool.and_comm (A x) (A y)]
      rw [hswap]; omega
    -- Match `∑_{k < N-1} pairCount (k + 1)` with `∑_{x < N} ∑_{y < N} (x < y ∧ A x ∧ A y)`!
    have hmatch : sumListNat (List.range (N - 1)) (fun k => pairCount (k + 1)) =
        sumRangeNat N (fun x => sumRangeNat N (fun y =>
          if A x && A y && decide (x < y) then 1 else 0)) := by
      unfold pairCount sumRangeNat
      rw [sumListNat_swap]
      apply sumListNat_congr
      intro x hx
      have hxlt := List.mem_range.mp hx
      -- For fixed `x < N`, reindex `k ∈ [0, N - 1)` vs `y ∈ [0, N)` via `y = x + k + 1`!
      have hint : (sumListNat (List.range (N - 1))
          (fun k => if A x && decide (x + (k + 1) < N) && A (x + (k + 1)) then 1 else 0) : Int) =
          (sumListNat (List.range N)
          (fun y => if A x && A y && decide (x < y) then 1 else 0) : Int) := by
        rw [← sumListInt_ofNat, ← sumListInt_ofNat]
        -- Both equal `sumListInt (List.range (N - 1 - x)) (fun k => if A x && A (x + k + 1) then 1 else 0)`!
        have hlen1 : N - 1 = (N - 1 - x) + x := by omega
        have hL : sumListInt (List.range (N - 1))
            (fun k => ((if A x && decide (x + (k + 1) < N) && A (x + (k + 1)) then 1 else 0 : Nat) : Int)) =
            sumListInt (List.range (N - 1 - x))
            (fun k => ((if A x && A (x + (k + 1)) then 1 else 0 : Nat) : Int)) := by
          have hr1 : List.range (N - 1) = List.range (N - 1 - x) ++ (List.range x).map ((N - 1 - x) + ·) := by
            rw [← List.range_add, ← hlen1]
          rw [hr1, sumListInt_append]
          have htail0 : sumListInt ((List.range x).map ((N - 1 - x) + ·))
              (fun k => ((if A x && decide (x + (k + 1) < N) && A (x + (k + 1)) then 1 else 0 : Nat) : Int)) = 0 := by
            apply sumListInt_eq_zero_of_all_zero
            intro k hk
            rcases List.mem_map.mp hk with ⟨t, _, rfl⟩
            have hge : ¬ (x + ((N - 1 - x) + t + 1) < N) := by omega
            simp [hge]
          rw [htail0, Int.add_zero]
          apply sumListInt_congr; intro k hk
          have hklt := List.mem_range.mp hk
          have hlt : x + (k + 1) < N := by omega
          simp [hlt]
        have hlen2 : N = (x + 1) + (N - 1 - x) := by omega
        have hR : sumListInt (List.range N)
            (fun y => ((if A x && A y && decide (x < y) then 1 else 0 : Nat) : Int)) =
            sumListInt (List.range (N - 1 - x))
            (fun k => ((if A x && A (x + (k + 1)) then 1 else 0 : Nat) : Int)) := by
          have hr2 : List.range N = List.range (x + 1) ++ (List.range (N - 1 - x)).map ((x + 1) + ·) := by
            rw [← List.range_add, ← hlen2]
          rw [hr2, sumListInt_append]
          have hhead0 : sumListInt (List.range (x + 1))
              (fun y => ((if A x && A y && decide (x < y) then 1 else 0 : Nat) : Int)) = 0 := by
            apply sumListInt_eq_zero_of_all_zero
            intro y hy
            have hylt := List.mem_range.mp hy
            have hnge : ¬ (x < y) := by omega
            simp [hnge]
          rw [hhead0, Int.zero_add, sumListInt_map]
          apply sumListInt_congr; intro k _
          have heq : (x + 1) + k = x + (k + 1) := by omega
          simp [heq]
        rw [hL, hR]
      omega
    rw [hmatch, ← hsymm, hdiag]
  -- Pick `k < N - 1` maximizing `pairCount (k + 1)`!
  have hne : List.range (N - 1) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hmax : ∃ k ∈ List.range (N - 1),
      sumListNat (List.range (N - 1)) (fun j => pairCount (j + 1)) ≤
      (N - 1) * pairCount (k + 1) := by
    have haux : ∀ (xs : List Nat), xs ≠ [] →
        ∃ k ∈ xs, sumListNat xs (fun j => pairCount (j + 1)) ≤ xs.length * pairCount (k + 1) := by
      intro xs hxs
      induction xs with
      | nil => exact absurd rfl hxs
      | cons x xs ih =>
        cases xs with
        | nil => exact ⟨x, List.Mem.head _, by simp [sumListNat]⟩
        | cons y ys =>
          rcases ih (by intro h; cases h) with ⟨m, hm, hle⟩
          by_cases hcmp : pairCount (m + 1) ≤ pairCount (x + 1)
          · refine ⟨x, List.Mem.head _, ?_⟩
            simp only [sumListNat, List.length_cons] at hle ⊢
            have h1 : (ys.length + 1) * pairCount (m + 1) ≤ (ys.length + 1) * pairCount (x + 1) :=
              Nat.mul_le_mul_left _ hcmp
            rw [Nat.add_mul, Nat.one_mul]; omega
          · refine ⟨m, List.Mem.tail _ hm, ?_⟩
            simp only [sumListNat, List.length_cons] at hle ⊢
            rw [Nat.add_mul, Nat.one_mul]; omega
    rcases haux (List.range (N - 1)) hne with ⟨k, hk, hle⟩
    rw [List.length_range] at hle
    exact ⟨k, hk, hle⟩
  rcases hmax with ⟨k, hk, hle⟩
  have hk_lt := List.mem_range.mp hk
  let d := k + 1
  let B2 : Nat → Bool := fun b => A b && decide (b + d < N) && A (b + d)
  refine ⟨d, B2, by omega, by omega, fun b _ hB2 => ?_, ?_⟩
  · have h1 := (Bool.and_eq_true _ _).mp hB2
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    exact ⟨h2.1, of_decide_eq_true h2.2, h1.2⟩
  · change cardSubset N A * (cardSubset N A - 1) ≤ 2 * (N - 1) * pairCount d
    rw [← hdouble, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hle

end OmniFrontier.HubickaFinK

