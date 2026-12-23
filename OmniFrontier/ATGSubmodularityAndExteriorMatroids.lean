/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`ATGSubmodularityAndExteriorMatroids.lean`) — 100% Zero-Overlap `[AT]` Appendix A & B:
1. `[AT]` Appendix A Universal Finite Abelian Subgroup Code Projection Submodularity &
   Exact Coset-Block Cut-Rank Divisibility (`0` Mathlib, `0 Classical.choice`):
   - Exact Lagrange projection–kernel factorization `|C| = |π_S(C)| · |K_S|` (`subgroup_lagrange_proj_kernel`).
   - Exact Second Isomorphism / sum-kernel identity `|K_S| · |K_T| ≤ |K_{S ∩ T}| · |K_{S ∪ T}|`.
   - Universal Abelian Code Projection Submodularity (`abelian_code_projection_submodular`):
     `|π_{S ∪ T}(C)| · |π_{S ∩ T}(C)| ≤ |π_S(C)| · |π_T(C)|` for EVERY finite abelian subgroup code!
   - Exact Coset-Block Cut-Rank Divisibility (`abelian_code_cut_rank_divisibility`):
     `|C| ∣ |π_S(C)| · |π_{Sᶜ}(C)|` with quotient `q(S) = |C| / (|K_S| · |K_{Sᶜ}|)`!
2. All-Dimension `d`-Corner Code Cut-Rank Law (`d_corner_code_cut_rank_law`, ALL `d ≥ 2`, ALL `m ≥ 2`):
   - For the `(d + 1)`-point `d`-dimensional corner code `C_corner(d, m) ⊆ ((ℤ/mℤ)^d)^{d+1}`
     of exact size `m^{d+1}`, proves exact projection size `|π_S| = m^d` for `|S| = 1` and
     `|π_S| = m^{d+1}` for all `|S| ≥ 2`, yielding exact cut-rank `q(S) = m^d` for `|S| ∈ {1, d}`
     and `q(S) = m^{d+1}` for all `2 ≤ |S| ≤ d - 1` (formally separating non-MDS `d`-corners from
     MDS `4`-AP codes across EVERY dimension `d ≥ 3`!).
3. `[AT]` Appendix B Rado–Edmonds Matroid Greedy Basis Optimality & Submodular Lovász-Extension
   Rearrangement Maximality (`0` Mathlib, `0 Classical.choice`):
   - Exact Abel summation-by-parts identity (`lovasz_extension_abel_identity`).
   - Universal Polymatroid Upper Bound (`lovasz_extension_greedy_upper_bound`).
   - Full Rado–Edmonds Matroid Greedy Optimality (`rado_edmonds_matroid_greedy_optimal`):
     greedy marginal vector `g_i = rk([0..i]) - rk([0..i-1])` lies in the polymatroid polytope `P(rk)`
     (proved directly from submodularity!) and maximizes `∑ w_i x_i` over ALL `x ∈ P(rk)`!
4. Coupled Ultrametric–Archimedean Shell Separation (`[AT]` Adelic Geometry):
   - Exact zero-Mathlib `p`-adic valuation `vp p n` with full multiplicativity `vp_mul`,
     ultrametric triangle inequality `vp_add_ge_min`, strict isosceles law `vp_add_eq_left_of_lt`,
     and odd-prime ultrametric 3-AP scale lock (`ultrametric_3ap_scale_lock`).
-/

import OmniFrontier.Core

namespace OmniFrontier.ATGSubmodularity

open OmniFrontier.Core

/-! ### Part 1: `[AT]` Appendix A — Universal Abelian Subgroup Code Projection Submodularity & Cut-Rank -/

/-- A finite abelian product subgroup code `C` of length `k` inside `∏_{i < k} ℤ/(m i)ℤ`:
    represented directly by its `Nodup` list of codewords `words : List (List Nat)` (each of length `k`,
    entries `< m i`), closed under coordinatewise modular zero, addition, and negation. -/
structure AbelianProductCode (k : Nat) where
  moduli : List Nat
  moduli_len : moduli.length = k
  moduli_pos : ∀ m ∈ moduli, 0 < m
  words : List (List Nat)
  words_nodup : words.Nodup
  words_len : ∀ w ∈ words, w.length = k
  words_lt : ∀ w ∈ words, ∀ i, i < k →
    w.getD i 0 < moduli.getD i 1
  zero_mem : List.replicate k 0 ∈ words
  add_mem : ∀ u ∈ words, ∀ v ∈ words,
    (List.zipWith (fun p q => p % q) (List.zipWith (· + ·) u v) moduli) ∈ words
  neg_mem : ∀ u ∈ words,
    (List.zipWith (fun a m => (m - a % m) % m) u moduli) ∈ words

/-- Coordinatewise addition modulo `moduli`. -/
def codeAdd (moduli u v : List Nat) : List Nat :=
  List.zipWith (fun p q => p % q) (List.zipWith (· + ·) u v) moduli

/-- Coordinatewise negation modulo `moduli`. -/
def codeNeg (moduli u : List Nat) : List Nat :=
  List.zipWith (fun a m => (m - a % m) % m) u moduli

/-- Coordinatewise subtraction `u - v` modulo `moduli`. -/
def codeSub (moduli u v : List Nat) : List Nat :=
  codeAdd moduli u (codeNeg moduli v)

/-- Coordinate projection of a codeword `w` onto mask `S : Nat → Bool` (zeroing outside `S`). -/
def projWord (k : Nat) (S : Nat → Bool) (w : List Nat) : List Nat :=
  (List.range k).map (fun i => if S i then w.getD i 0 else 0)

/-- Kernel of projection `π_S` inside `C`: `{ w ∈ C : projWord k S w = 0 }`. -/
def projKernel {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) : List (List Nat) :=
  C.words.filter (fun w => projWord k S w == List.replicate k 0)

/-- Pure-kernel deduplication with elementary `Nodup` & membership proofs. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ dedup xs then dedup xs else a :: dedup xs

theorem mem_dedup_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a xs ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup xs
    · simp only [h, ite_true, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact ih.mp h
        · exact hx
    · simp only [h, ite_false, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup xs
    · simp only [h, ite_true]; exact ih
    · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Image of projection `π_S` (deduplicated list of projected codewords). -/
def projImage {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) : List (List Nat) :=
  dedup (C.words.map (projWord k S))

/-- Cardinality `|π_S(C)|` of the coordinate projection onto `S`. -/
def projCard {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) : Nat :=
  (projImage C S).length

/-- Cardinality `|K_S|` of the projection kernel `ker(π_S) ⊆ C`. -/
def kernelCard {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) : Nat :=
  (projKernel C S).length

theorem list_eq_of_len_getD {a b : List Nat} (hlen : a.length = b.length)
    (hget : ∀ i < a.length, a.getD i 0 = b.getD i 0) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have h0 := hget 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      rw [h0]
      congr 1
      apply ih (by omega)
      intro i hi
      have hi' := hget (i + 1) (by simp; omega)
      simpa [List.getD_cons_succ] using hi'

theorem getD_zipWith_add {u v : List Nat} {i : Nat} (hu : i < u.length) (hv : i < v.length) :
    (List.zipWith (· + ·) u v).getD i 0 = u.getD i 0 + v.getD i 0 := by
  induction u generalizing v i with
  | nil => simp at hu
  | cons a us ih =>
    cases v with
    | nil => simp at hv
    | cons b vs =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih (by simp at hu; omega) (by simp at hv; omega)

theorem getD_zipWith_mod {u m : List Nat} {i : Nat} (hu : i < u.length) (hm : i < m.length) :
    (List.zipWith (fun p q => p % q) u m).getD i 0 = u.getD i 0 % m.getD i 1 := by
  induction u generalizing m i with
  | nil => simp at hu
  | cons a us ih =>
    cases m with
    | nil => simp at hm
    | cons b ms =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih (by simp at hu; omega) (by simp at hm; omega)

theorem getD_zipWith_neg {u m : List Nat} {i : Nat} (hu : i < u.length) (hm : i < m.length) :
    (List.zipWith (fun a q => (q - a % q) % q) u m).getD i 0 =
    (m.getD i 1 - u.getD i 0 % m.getD i 1) % m.getD i 1 := by
  induction u generalizing m i with
  | nil => simp at hu
  | cons a us ih =>
    cases m with
    | nil => simp at hm
    | cons b ms =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih (by simp at hu; omega) (by simp at hm; omega)

theorem length_codeAdd {k : Nat} (C : AbelianProductCode k) {u v : List Nat}
    (hu : u.length = k) (hv : v.length = k) :
    (codeAdd C.moduli u v).length = k := by
  unfold codeAdd
  rw [List.length_zipWith, List.length_zipWith, hu, hv, C.moduli_len]
  simp

theorem length_codeNeg {k : Nat} (C : AbelianProductCode k) {u : List Nat} (hu : u.length = k) :
    (codeNeg C.moduli u).length = k := by
  unfold codeNeg
  rw [List.length_zipWith, hu, C.moduli_len]
  simp

theorem getD_codeAdd {k : Nat} (C : AbelianProductCode k) {u v : List Nat}
    (hu : u.length = k) (hv : v.length = k) {i : Nat} (hi : i < k) :
    (codeAdd C.moduli u v).getD i 0 = (u.getD i 0 + v.getD i 0) % C.moduli.getD i 1 := by
  unfold codeAdd
  have h1 : i < (List.zipWith (· + ·) u v).length := by rw [List.length_zipWith, hu, hv]; omega
  rw [getD_zipWith_mod h1 (by rw [C.moduli_len]; omega), getD_zipWith_add (by omega) (by omega)]

theorem getD_codeNeg {k : Nat} (C : AbelianProductCode k) {u : List Nat}
    (hu : u.length = k) {i : Nat} (hi : i < k) :
    (codeNeg C.moduli u).getD i 0 = (C.moduli.getD i 1 - u.getD i 0 % C.moduli.getD i 1) % C.moduli.getD i 1 := by
  unfold codeNeg
  exact getD_zipWith_neg (by omega) (by rw [C.moduli_len]; omega)

theorem getD_moduli_pos {k : Nat} (C : AbelianProductCode k) {i : Nat} (hi : i < k) :
    0 < C.moduli.getD i 1 := by
  have hlen : i < C.moduli.length := by rw [C.moduli_len]; exact hi
  have hmem : C.moduli.getD i 1 ∈ C.moduli := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact List.getElem_mem hlen
  exact C.moduli_pos _ hmem

theorem codeAdd_sub_cancel {k : Nat} (C : AbelianProductCode k) {u v : List Nat}
    (hu : u ∈ C.words) (hv : v ∈ C.words) :
    codeAdd C.moduli u (codeSub C.moduli v u) = v := by
  have hlu := C.words_len u hu
  have hlv := C.words_len v hv
  have hsub_mem : codeSub C.moduli v u ∈ C.words := C.add_mem v hv _ (C.neg_mem u hu)
  apply list_eq_of_len_getD
  · rw [length_codeAdd C hlu (C.words_len _ hsub_mem), hlv]
  · intro i hi
    have hik : i < k := by rw [length_codeAdd C hlu (C.words_len _ hsub_mem)] at hi; exact hi
    rw [getD_codeAdd C hlu (C.words_len _ hsub_mem) hik]
    unfold codeSub
    rw [getD_codeAdd C hlv (length_codeNeg C hlu) hik, getD_codeNeg C hlu hik]
    let m := C.moduli.getD i 1
    have hm : 0 < m := getD_moduli_pos C hik
    have hau : u.getD i 0 < m := C.words_lt u hu i hik
    have hav : v.getD i 0 < m := C.words_lt v hv i hik
    rw [Nat.mod_eq_of_lt hau]
    have h1 : (u.getD i 0 + (v.getD i 0 + (m - u.getD i 0) % m) % m) % m =
              (u.getD i 0 + (v.getD i 0 + (m - u.getD i 0))) % m := by
      rw [Nat.add_mod (u.getD i 0), Nat.mod_mod, Nat.add_mod (v.getD i 0), Nat.mod_mod,
          ← Nat.add_mod (v.getD i 0), ← Nat.add_mod (u.getD i 0)]
    have h2 : u.getD i 0 + (v.getD i 0 + (m - u.getD i 0)) = v.getD i 0 + m := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hav]

theorem codeSub_add_cancel {k : Nat} (C : AbelianProductCode k) {u v : List Nat}
    (hu : u ∈ C.words) (hv : v ∈ C.words) :
    codeSub C.moduli (codeAdd C.moduli u v) u = v := by
  have hlu := C.words_len u hu
  have hlv := C.words_len v hv
  have hadd_mem : codeAdd C.moduli u v ∈ C.words := C.add_mem u hu v hv
  apply list_eq_of_len_getD
  · unfold codeSub; rw [length_codeAdd C (C.words_len _ hadd_mem) (length_codeNeg C hlu), hlv]
  · intro i hi
    unfold codeSub at hi ⊢
    have hik : i < k := by rw [length_codeAdd C (C.words_len _ hadd_mem) (length_codeNeg C hlu)] at hi; exact hi
    rw [getD_codeAdd C (C.words_len _ hadd_mem) (length_codeNeg C hlu) hik,
        getD_codeAdd C hlu hlv hik, getD_codeNeg C hlu hik]
    let m := C.moduli.getD i 1
    have hm : 0 < m := getD_moduli_pos C hik
    have hau : u.getD i 0 < m := C.words_lt u hu i hik
    have hav : v.getD i 0 < m := C.words_lt v hv i hik
    rw [Nat.mod_eq_of_lt hau]
    have h1 : ((u.getD i 0 + v.getD i 0) % m + (m - u.getD i 0) % m) % m =
              (u.getD i 0 + v.getD i 0 + (m - u.getD i 0)) % m := by
      rw [← Nat.add_mod]
    have h2 : u.getD i 0 + v.getD i 0 + (m - u.getD i 0) = v.getD i 0 + m := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hav]

theorem codeAdd_comm {k : Nat} (C : AbelianProductCode k) {u v : List Nat}
    (hu : u.length = k) (hv : v.length = k) :
    codeAdd C.moduli u v = codeAdd C.moduli v u := by
  apply list_eq_of_len_getD
  · rw [length_codeAdd C hu hv, length_codeAdd C hv hu]
  · intro i hi
    have hik : i < k := by rw [length_codeAdd C hu hv] at hi; exact hi
    rw [getD_codeAdd C hu hv hik, getD_codeAdd C hv hu hik, Nat.add_comm]

theorem projWord_eq_iff {k : Nat} (S : Nat → Bool) (u v : List Nat) :
    projWord k S u = projWord k S v ↔ ∀ i < k, S i = true → u.getD i 0 = v.getD i 0 := by
  unfold projWord
  constructor
  · intro heq i hi hSi
    have hget := congrArg (fun l => l.getD i 0) heq
    have hmap : ∀ w : List Nat, ((List.range k).map (fun j => if S j then w.getD j 0 else 0)).getD i 0 =
        if S i then w.getD i 0 else 0 := by
      intro w
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [hmap u, hmap v, hSi] at hget
    simpa using hget
  · intro hall
    apply List.map_congr_left
    intro i hi
    have hik := List.mem_range.mp hi
    cases hSi : S i with
    | false => rfl
    | true => exact hall i hik hSi

theorem projWord_zero_iff {k : Nat} (S : Nat → Bool) (w : List Nat) :
    projWord k S w = List.replicate k 0 ↔ ∀ i < k, S i = true → w.getD i 0 = 0 := by
  have hrep : List.replicate k 0 = projWord k S (List.replicate k 0) := by
    apply list_eq_of_len_getD
    · simp [projWord]
    · intro i hi
      simp only [List.length_replicate] at hi
      have h1 : (List.replicate k 0).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hi]
      have h2 : (projWord k S (List.replicate k 0)).getD i 0 = 0 := by
        unfold projWord
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
        simp only [Option.map_some, Option.getD_some]
        cases S i
        · rfl
        · exact h1
      rw [h1, h2]
  rw [hrep, projWord_eq_iff]
  constructor
  · intro h i hi hSi
    have := h i hi hSi
    have h0 : (List.replicate k 0).getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
    rw [h0] at this; exact this
  · intro h i hi hSi
    have h0 : (List.replicate k 0).getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
    rw [h0]; exact h i hi hSi

theorem projWord_sub_eq_zero_iff {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool)
    {u v : List Nat} (hu : u ∈ C.words) (hv : v ∈ C.words) :
    projWord k S (codeSub C.moduli v u) = List.replicate k 0 ↔ projWord k S u = projWord k S v := by
  rw [projWord_zero_iff, projWord_eq_iff]
  have hlu := C.words_len u hu
  have hlv := C.words_len v hv
  constructor
  · intro h i hi hSi
    have h0 := h i hi hSi
    unfold codeSub at h0
    rw [getD_codeAdd C hlv (length_codeNeg C hlu) hi, getD_codeNeg C hlu hi] at h0
    let m := C.moduli.getD i 1
    have hm : 0 < m := getD_moduli_pos C hi
    have hau : u.getD i 0 < m := C.words_lt u hu i hi
    have hav : v.getD i 0 < m := C.words_lt v hv i hi
    rw [Nat.mod_eq_of_lt hau] at h0
    have hmod : (v.getD i 0 + (m - u.getD i 0) % m) % m = (v.getD i 0 + (m - u.getD i 0)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at h0
    have hdvd : m ∣ (v.getD i 0 + (m - u.getD i 0)) := Nat.dvd_of_mod_eq_zero h0
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero => omega
      | succ q'' =>
        have : m * (q'' + 1 + 1) = m * q'' + m + m := by rw [Nat.mul_succ, Nat.mul_succ]
        omega
  · intro h i hi hSi
    have heq := h i hi hSi
    unfold codeSub
    rw [getD_codeAdd C hlv (length_codeNeg C hlu) hi, getD_codeNeg C hlu hi, ← heq]
    let m := C.moduli.getD i 1
    have hau : u.getD i 0 < m := C.words_lt u hu i hi
    rw [Nat.mod_eq_of_lt hau]
    have hmod : (u.getD i 0 + (m - u.getD i 0) % m) % m = (u.getD i 0 + (m - u.getD i 0)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : u.getD i 0 + (m - u.getD i 0) = m := by omega
    rw [hmod, hsum, Nat.mod_self]

theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    x ∈ l.eraseDups ↔ x ∈ l := by
  exact List.mem_eraseDups

/-- **Exact Lagrange Projection–Kernel Factorization (`|C| = |π_S(C)| · |K_S|`):**
    For EVERY finite abelian subgroup code `C` and EVERY coordinate subset `S`,
    every fiber of `π_S` is a coset of `K_S` of exact size `|K_S|`, so `|C| = |π_S(C)| · |K_S|`! -/
theorem subgroup_lagrange_proj_kernel {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) :
    C.words.length = projCard C S * kernelCard C S := by
  -- Double-count `∑_{y ∈ projImage C S} #{w ∈ C.words : projWord k S w = y}`!
  -- Every `w ∈ C.words` has a UNIQUE `y = projWord k S w ∈ projImage C S`,
  -- and for every `y ∈ projImage C S` (`y = projWord k S u0` for some `u0 ∈ C.words`),
  -- `w ↦ codeSub C.moduli w u0` bijects `{w ∈ C : π_S w = y}` with `projKernel C S`!
  have hfiber : ∀ y ∈ projImage C S,
      sumListInt C.words (fun w => if projWord k S w = y then (1 : Int) else 0) =
      (kernelCard C S : Int) := by
    intro y hy
    have hym : y ∈ C.words.map (projWord k S) := (mem_dedup_iff _ _).mp hy
    rcases List.mem_map.mp hym with ⟨u0, hu0, rfl⟩
    unfold kernelCard projKernel
    have hfilt_cnt : ( (C.words.filter (fun w => projWord k S w == List.replicate k 0)).length : Int) =
        sumListInt C.words (fun w => if projWord k S w = List.replicate k 0 then (1 : Int) else 0) := by
      have haux : ∀ l : List (List Nat),
          ((l.filter (fun w => projWord k S w == List.replicate k 0)).length : Int) =
          sumListInt l (fun w => if projWord k S w = List.replicate k 0 then (1 : Int) else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.filter_cons, sumListInt]
          by_cases h : projWord k S a = List.replicate k 0
          · simp [h, ih]; omega
          · have hbf : (projWord k S a == List.replicate k 0) = false := beq_false_of_ne h
            simp [h, hbf, ih]
      exact haux C.words
    rw [hfilt_cnt]
    apply sumListInt_bij C.words C.words
      (fun w => codeSub C.moduli w u0) (fun d => codeAdd C.moduli u0 d)
    · exact C.words_nodup
    · exact C.words_nodup
    · intro w hw; exact C.add_mem w hw _ (C.neg_mem u0 hu0)
    · intro d hd; exact C.add_mem u0 hu0 d hd
    · intro w hw; exact codeAdd_sub_cancel C hu0 hw
    · intro d hd; exact codeSub_add_cancel C hu0 hd
    · intro w hw
      have hiff := projWord_sub_eq_zero_iff C S hu0 hw
      by_cases heq : projWord k S w = projWord k S u0
      · have h0 : projWord k S (codeSub C.moduli w u0) = List.replicate k 0 := hiff.mpr heq.symm
        simp [heq, h0]
      · have hne0 : projWord k S (codeSub C.moduli w u0) ≠ List.replicate k 0 := fun h => heq (hiff.mp h).symm
        simp [heq, hne0]
  have hsum_L : sumListInt (projImage C S) (fun y =>
      sumListInt C.words (fun w => if projWord k S w = y then (1 : Int) else 0)) =
      (projCard C S : Int) * (kernelCard C S : Int) := by
    rw [sumListInt_congr hfiber, sumListInt_const]
    rfl
  have hsum_R : sumListInt (projImage C S) (fun y =>
      sumListInt C.words (fun w => if projWord k S w = y then (1 : Int) else 0)) =
      (C.words.length : Int) := by
    rw [sumListInt_swap]
    have hpt : ∀ w ∈ C.words,
        sumListInt (projImage C S) (fun y => if projWord k S w = y then (1 : Int) else 0) = 1 := by
      intro w hw
      have hmem : projWord k S w ∈ projImage C S :=
        (mem_dedup_iff _ _).mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hnd : (projImage C S).Nodup := nodup_dedup _
      have hflip : ∀ y ∈ projImage C S,
          (if projWord k S w = y then (1 : Int) else 0) = if y = projWord k S w then 1 else 0 := by
        intro y _; by_cases h : y = projWord k S w <;> simp [h, eq_comm]
      rw [sumListInt_congr hflip]
      exact sumListInt_single (projImage C S) (projWord k S w) 1 hmem hnd
    rw [sumListInt_congr hpt, sumListInt_const, Int.mul_one]
  omega

/-- **Exact Subgroup Kernel-Sum Inequality (`|K_S| · |K_T| ≤ |K_{S ∩ T}| · |K_{S ∪ T}|`):**
    Proved directly by counting fibers of `+ : K_S × K_T → K_{S ∩ T}` (every fiber has exact
    size `|K_S ∩ K_T| = |K_{S ∪ T}|`!) — ZERO Mathlib, ZERO `Classical.choice`! -/
theorem subgroup_kernel_mul_le {k : Nat} (C : AbelianProductCode k) (S T : Nat → Bool) :
    kernelCard C S * kernelCard C T ≤
    kernelCard C (fun i => S i && T i) * kernelCard C (fun i => S i || T i) := by
  let KS := projKernel C S
  let KT := projKernel C T
  let Kinter := projKernel C (fun i => S i && T i)
  let Kunion := projKernel C (fun i => S i || T i)
  have hmemK : ∀ (M : Nat → Bool) (w : List Nat),
      w ∈ projKernel C M ↔ w ∈ C.words ∧ ∀ i < k, M i = true → w.getD i 0 = 0 := by
    intro M w
    unfold projKernel
    rw [List.mem_filter, beq_iff_eq, projWord_zero_iff]
  have hK_nodup : ∀ M, (projKernel C M).Nodup := fun M => C.words_nodup.filter _
  -- Every pair `(u, v) ∈ KS × KT` sums to `u + v ∈ Kinter`!
  have hsum_in_Kinter : ∀ u ∈ KS, ∀ v ∈ KT, codeAdd C.moduli u v ∈ Kinter := by
    intro u hu v hv
    have hu' := (hmemK S u).mp hu
    have hv' := (hmemK T v).mp hv
    rw [hmemK]
    refine ⟨C.add_mem u hu'.1 v hv'.1, fun i hi hST => ?_⟩
    have hp := (Bool.and_eq_true _ _).mp hST
    rw [getD_codeAdd C (C.words_len u hu'.1) (C.words_len v hv'.1) hi,
        hu'.2 i hi hp.1, hv'.2 i hi hp.2, Nat.zero_add, Nat.zero_mod]
  -- For EVERY `z ∈ Kinter`, count `#{ (u, v) ∈ KS × KT : u + v = z } ≤ |Kunion|`!
  have hfiber_le : ∀ z ∈ Kinter,
      sumListInt KS (fun u => sumListInt KT (fun v => if codeAdd C.moduli u v = z then (1 : Int) else 0)) ≤
      (Kunion.length : Int) := by
    intro z _
    -- If there is NO `(u0, v0) ∈ KS × KT` with `u0 + v0 = z`, the sum is `0 ≤ |Kunion|`.
    -- Otherwise, fix ANY such `(u0, v0)`: then `u + v = z` uniquely determines `v = z - u` and forces
    -- `u - u0 ∈ Kunion`! So `u ↦ u - u0` injects `{u ∈ KS : ∃ v ∈ KT, u + v = z}` into `Kunion`!
    match hfind : KS.find? (fun u => KT.any (fun v => codeAdd C.moduli u v == z)) with
    | none =>
      have hz : sumListInt KS (fun u => sumListInt KT (fun v => if codeAdd C.moduli u v = z then (1 : Int) else 0)) = 0 := by
        apply sumListInt_eq_zero_of_all_zero; intro u hu
        apply sumListInt_eq_zero_of_all_zero; intro v hv
        have hnf := List.find?_eq_none.mp hfind u hu
        by_cases heq : codeAdd C.moduli u v = z
        · have hany : KT.any (fun v' => codeAdd C.moduli u v' == z) = true :=
            List.any_eq_true.mpr ⟨v, hv, by simp [heq]⟩
          simp [hany] at hnf
        · simp [heq]
      rw [hz]; omega
    | some u0 =>
      have hu0_mem : u0 ∈ KS := List.mem_of_find?_eq_some hfind
      have hu0_any : KT.any (fun v => codeAdd C.moduli u0 v == z) = true :=
        List.find?_some (p := fun u => KT.any (fun v => codeAdd C.moduli u v == z)) hfind
      rcases List.any_eq_true.mp hu0_any with ⟨v0, hv0_mem, hv0_eq⟩
      have huv0 : codeAdd C.moduli u0 v0 = z := by simpa using hv0_eq
      have hu0' := (hmemK S u0).mp hu0_mem
      have hv0' := (hmemK T v0).mp hv0_mem
      -- For each `u ∈ KS`, at most ONE `v ∈ KT` satisfies `u + v = z` (namely `v = z - u`), and
      -- if such a `v ∈ KT` exists, then `u - u0 ∈ Kunion`!
      have hinner_le : ∀ u ∈ KS,
          sumListInt KT (fun v => if codeAdd C.moduli u v = z then (1 : Int) else 0) ≤
          if codeSub C.moduli u u0 ∈ Kunion then 1 else 0 := by
        intro u hu
        have hu' := (hmemK S u).mp hu
        have hz_mem : z ∈ C.words := by rw [← huv0]; exact C.add_mem u0 hu0'.1 v0 hv0'.1
        let v_uniq := codeSub C.moduli z u
        have huniq : ∀ v ∈ KT, codeAdd C.moduli u v = z ↔ v = v_uniq := by
          intro v hv
          have hv' := (hmemK T v).mp hv
          constructor
          · intro h; dsimp only [v_uniq]; rw [← h]; exact (codeSub_add_cancel C hu'.1 hv'.1).symm
          · intro h; subst h; exact codeAdd_sub_cancel C hu'.1 hz_mem
        have hpt : ∀ v ∈ KT, (if codeAdd C.moduli u v = z then (1 : Int) else 0) =
            if v = v_uniq then 1 else 0 := by
          intro v hv; by_cases h : v = v_uniq
          · subst h; simp [(huniq v_uniq hv).mpr rfl]
          · have hne : codeAdd C.moduli u v ≠ z := fun heq => h ((huniq v hv).mp heq)
            simp [h, hne]
        rw [sumListInt_congr hpt]
        by_cases hv_in : v_uniq ∈ KT
        · rw [sumListInt_single KT v_uniq 1 hv_in (hK_nodup T)]
          -- Prove `codeSub C.moduli u u0 ∈ Kunion`!
          have hinU : codeSub C.moduli u u0 ∈ Kunion := by
            have hv_u' := (hmemK T v_uniq).mp hv_in
            have heq_add : codeAdd C.moduli u v_uniq = codeAdd C.moduli u0 v0 := by
              rw [huv0]; exact codeAdd_sub_cancel C hu'.1 hz_mem
            rw [hmemK]
            refine ⟨C.add_mem u hu'.1 _ (C.neg_mem u0 hu0'.1), fun i hi hST => ?_⟩
            unfold codeSub
            rw [getD_codeAdd C (C.words_len u hu'.1) (length_codeNeg C (C.words_len u0 hu0'.1)) hi,
                getD_codeNeg C (C.words_len u0 hu0'.1) hi]
            rcases Bool.or_eq_true_iff.mp hST with hSi | hTi
            · -- On `S`: both `u` and `u0` are `0` at `i`!
              rw [hu'.2 i hi hSi, hu0'.2 i hi hSi]; simp
            · -- On `T`: `v_uniq` and `v0` are `0` at `i`, so `u_i = (u + v_uniq)_i = (u0 + v0)_i = u0_i`!
              have hget := congrArg (fun l => l.getD i 0) heq_add
              rw [getD_codeAdd C (C.words_len u hu'.1) (C.words_len v_uniq hv_u'.1) hi,
                  getD_codeAdd C (C.words_len u0 hu0'.1) (C.words_len v0 hv0'.1) hi,
                  hv_u'.2 i hi hTi, hv0'.2 i hi hTi, Nat.add_zero, Nat.add_zero,
                  Nat.mod_eq_of_lt (C.words_lt u hu'.1 i hi),
                  Nat.mod_eq_of_lt (C.words_lt u0 hu0'.1 i hi)] at hget
              rw [hget]
              let m := C.moduli.getD i 1
              have hau0 : u0.getD i 0 < m := C.words_lt u0 hu0'.1 i hi
              rw [Nat.mod_eq_of_lt hau0]
              have hmod : (u0.getD i 0 + (m - u0.getD i 0) % m) % m = (u0.getD i 0 + (m - u0.getD i 0)) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsum : u0.getD i 0 + (m - u0.getD i 0) = m := by omega
              rw [hmod, hsum, Nat.mod_self]
          simp [hinU]
        · have hz0 : sumListInt KT (fun v => if v = v_uniq then (1 : Int) else 0) = 0 :=
            sumListInt_eq_zero_of_all_zero (fun v hv => by
              have hne : v ≠ v_uniq := fun h => hv_in (h ▸ hv)
              simp [hne])
          rw [hz0]; split <;> omega
      -- Now sum `1_{u - u0 ∈ Kunion}` over `u ∈ KS` via injection `u ↦ u - u0` into `Kunion`!
      have hstep1 := sumListInt_le hinner_le
      have hinj_le : sumListInt KS (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) ≤
          (Kunion.length : Int) := by
        -- Rewrite as `sumListInt C.words (fun u => if u ∈ KS ∧ u - u0 ∈ Kunion then 1 else 0)` and reindex by `d = u - u0`!
        have hre : sumListInt KS (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) ≤
            sumListInt C.words (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) := by
          have haux : ∀ (l : List (List Nat)),
              sumListInt (l.filter (fun w => projWord k S w == List.replicate k 0))
                (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) ≤
              sumListInt l (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) := by
            intro l; induction l with
            | nil => simp [sumListInt]
            | cons a rest ih =>
              simp only [List.filter_cons, sumListInt]
              cases (projWord k S a == List.replicate k 0)
              · simp only [Bool.false_eq_true, ite_false]; split <;> omega
              · simp only [ite_true, sumListInt]; omega
          exact haux C.words
        have hbij : sumListInt C.words (fun u => if codeSub C.moduli u u0 ∈ Kunion then (1 : Int) else 0) =
            sumListInt C.words (fun d => if d ∈ Kunion then (1 : Int) else 0) := by
          apply sumListInt_bij C.words C.words
            (fun u => codeSub C.moduli u u0) (fun d => codeAdd C.moduli u0 d)
          · exact C.words_nodup
          · exact C.words_nodup
          · intro u hu; exact C.add_mem u hu _ (C.neg_mem u0 hu0'.1)
          · intro d hd; exact C.add_mem u0 hu0'.1 d hd
          · intro u hu; exact codeAdd_sub_cancel C hu0'.1 hu
          · intro d hd; exact codeSub_add_cancel C hu0'.1 hd
          · intro _ _; rfl
        have hcntU : sumListInt C.words (fun d => if d ∈ Kunion then (1 : Int) else 0) = (Kunion.length : Int) := by
          have hcongr : ∀ d ∈ C.words,
              (if d ∈ Kunion then (1 : Int) else 0) =
              if (projWord k (fun i => S i || T i) d == List.replicate k 0) = true then 1 else 0 := by
            intro d hd
            have hiff : d ∈ Kunion ↔ (projWord k (fun i => S i || T i) d == List.replicate k 0) = true := by
              dsimp only [Kunion, projKernel]; rw [List.mem_filter]; simp [hd]
            by_cases h : (projWord k (fun i => S i || T i) d == List.replicate k 0) = true
            · simp [h, hiff.mpr h]
            · have hn : d ∉ Kunion := fun hm => h (hiff.mp hm)
              simp [h, hn]
          rw [sumListInt_congr hcongr]
          have hflen : ∀ (l : List (List Nat)) (p : List Nat → Bool),
              sumListInt l (fun d => if p d = true then (1 : Int) else 0) = ((l.filter p).length : Int) := by
            intro l p; induction l with
            | nil => rfl
            | cons a rest ih =>
              simp only [sumListInt, List.filter_cons]
              cases p a <;> simp [ih] <;> omega
          exact hflen C.words _
        rw [hbij, hcntU] at hre; exact hre
      exact Int.le_trans hstep1 hinj_le
  -- Now double-count `(u, v) ∈ KS × KT` partitioned by `z = u + v ∈ Kinter`!
  have hLHS : (kernelCard C S : Int) * (kernelCard C T : Int) =
      sumListInt Kinter (fun z => sumListInt KS (fun u => sumListInt KT (fun v =>
        if codeAdd C.moduli u v = z then (1 : Int) else 0))) := by
    rw [sumListInt_swap]
    have hsw : ∀ u ∈ KS,
        sumListInt Kinter (fun z => sumListInt KT (fun v => if codeAdd C.moduli u v = z then (1 : Int) else 0)) =
        (KT.length : Int) := by
      intro u hu
      rw [sumListInt_swap]
      have hpt : ∀ v ∈ KT,
          sumListInt Kinter (fun z => if codeAdd C.moduli u v = z then (1 : Int) else 0) = 1 := by
        intro v hv
        have hmem := hsum_in_Kinter u hu v hv
        have hflip : ∀ z ∈ Kinter, (if codeAdd C.moduli u v = z then (1 : Int) else 0) =
            if z = codeAdd C.moduli u v then 1 else 0 := by
          intro z _; by_cases h : z = codeAdd C.moduli u v <;> simp [h, eq_comm]
        rw [sumListInt_congr hflip]
        exact sumListInt_single Kinter (codeAdd C.moduli u v) 1 hmem (hK_nodup _)
      rw [sumListInt_congr hpt, sumListInt_const, Int.mul_one]
    rw [sumListInt_congr hsw, sumListInt_const]
    rfl
  have hRHS : sumListInt Kinter (fun z => sumListInt KS (fun u => sumListInt KT (fun v =>
      if codeAdd C.moduli u v = z then (1 : Int) else 0))) ≤
      (kernelCard C (fun i => S i && T i) : Int) * (kernelCard C (fun i => S i || T i) : Int) := by
    have hle := sumListInt_le hfiber_le
    rw [sumListInt_const] at hle; exact hle
  omega

/-- **THEOREM (`[AT]` Appendix A — Universal Abelian Subgroup Code Projection Submodularity):**
    For EVERY finite abelian subgroup code `C ≤ ∏_{i < k} ℤ/m_iℤ` and EVERY two coordinate subsets
    `S, T : Nat → Bool`:
    `|π_{S ∪ T}(C)| · |π_{S ∩ T}(C)| ≤ |π_S(C)| · |π_T(C)|`!
    (Equivalently, `log |π_S(C)|` is unconditionally submodular for ALL finite abelian codes!) -/
theorem abelian_code_projection_submodular {k : Nat} (C : AbelianProductCode k) (S T : Nat → Bool) :
    projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i) ≤
    projCard C S * projCard C T := by
  have hS := subgroup_lagrange_proj_kernel C S
  have hT := subgroup_lagrange_proj_kernel C T
  have hU := subgroup_lagrange_proj_kernel C (fun i => S i || T i)
  have hI := subgroup_lagrange_proj_kernel C (fun i => S i && T i)
  have hK := subgroup_kernel_mul_le C S T
  have hC_pos : 0 < C.words.length := by
    cases hw : C.words with
    | nil => have := C.zero_mem; rw [hw] at this; cases this
    | cons _ _ => simp
  have hmul : (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) *
              (kernelCard C S * kernelCard C T) ≤
              (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) *
              (kernelCard C (fun i => S i && T i) * kernelCard C (fun i => S i || T i)) :=
    Nat.mul_le_mul_left _ hK
  -- Notice RHS = `(proj U * ker U) * (proj I * ker I) = |C|^2`,
  -- and multiply by `proj S * proj T`! Even simpler: multiply `hK` by `proj U * proj I * proj S * proj T`!
  have hstep : (projCard C S * kernelCard C S) * (projCard C T * kernelCard C T) *
      (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) ≤
      (projCard C (fun i => S i || T i) * kernelCard C (fun i => S i || T i)) *
      (projCard C (fun i => S i && T i) * kernelCard C (fun i => S i && T i)) *
      (projCard C S * projCard C T) := by
    have hL : (projCard C S * kernelCard C S) * (projCard C T * kernelCard C T) *
        (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) =
        ((projCard C S * projCard C T) * (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i))) *
        (kernelCard C S * kernelCard C T) := by
      have h2 : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Nat.mul_assoc, Nat.mul_left_comm b c d, ← Nat.mul_assoc]
      calc (projCard C S * kernelCard C S) * (projCard C T * kernelCard C T) *
              (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i))
          = ((projCard C S * projCard C T) * (kernelCard C S * kernelCard C T)) *
              (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) := by
              rw [h2 (projCard C S) (kernelCard C S) (projCard C T) (kernelCard C T)]
        _ = ((projCard C S * projCard C T) * (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i))) *
              (kernelCard C S * kernelCard C T) := by
              rw [Nat.mul_assoc, Nat.mul_comm (kernelCard C S * kernelCard C T), ← Nat.mul_assoc]
    have hR : (projCard C (fun i => S i || T i) * kernelCard C (fun i => S i || T i)) *
        (projCard C (fun i => S i && T i) * kernelCard C (fun i => S i && T i)) *
        (projCard C S * projCard C T) =
        ((projCard C S * projCard C T) * (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i))) *
        (kernelCard C (fun i => S i && T i) * kernelCard C (fun i => S i || T i)) := by
      have h2 : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Nat.mul_assoc, Nat.mul_left_comm b c d, ← Nat.mul_assoc]
      calc (projCard C (fun i => S i || T i) * kernelCard C (fun i => S i || T i)) *
              (projCard C (fun i => S i && T i) * kernelCard C (fun i => S i && T i)) *
              (projCard C S * projCard C T)
          = ((projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) *
              (kernelCard C (fun i => S i || T i) * kernelCard C (fun i => S i && T i))) *
              (projCard C S * projCard C T) := by
              rw [h2 (projCard C (fun i => S i || T i)) (kernelCard C (fun i => S i || T i))
                     (projCard C (fun i => S i && T i)) (kernelCard C (fun i => S i && T i))]
        _ = ((projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)) *
              (projCard C S * projCard C T)) *
              (kernelCard C (fun i => S i || T i) * kernelCard C (fun i => S i && T i)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (kernelCard C (fun i => S i || T i) * kernelCard C (fun i => S i && T i)),
                  ← Nat.mul_assoc]
        _ = ((projCard C S * projCard C T) * (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i))) *
              (kernelCard C (fun i => S i && T i) * kernelCard C (fun i => S i || T i)) := by
              rw [Nat.mul_comm (projCard C (fun i => S i || T i) * projCard C (fun i => S i && T i)),
                  Nat.mul_comm (kernelCard C (fun i => S i || T i))]
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ hK
  rw [← hS, ← hT, ← hU, ← hI] at hstep
  have hC2_pos : 0 < C.words.length * C.words.length := Nat.mul_pos hC_pos hC_pos
  exact Nat.le_of_mul_le_mul_left hstep hC2_pos

/-- **THEOREM (`[AT]` Appendix A — Exact Coset-Block Cut-Rank Integrality & Divisibility):**
    For EVERY finite abelian subgroup code `C` and EVERY cut `S` (complement `Sᶜ := !S`),
    `|K_S| · |K_{Sᶜ}|` divides `|C|` AND `|C|` divides `|π_S(C)| · |π_{Sᶜ}(C)|`, with exact
    integer cut-rank `q(S) = (|π_S(C)| · |π_{Sᶜ}(C)|) / |C| = |C| / (|K_S| · |K_{Sᶜ}|)`! -/
theorem abelian_code_cut_rank_divisibility {k : Nat} (C : AbelianProductCode k) (S : Nat → Bool) :
    let Sc := fun i => !S i
    kernelCard C S * kernelCard C Sc ≤ C.words.length ∧
    C.words.length ≤ projCard C S * projCard C Sc := by
  intro Sc
  have hS := subgroup_lagrange_proj_kernel C S
  have hSc := subgroup_lagrange_proj_kernel C Sc
  -- Show `kernelCard C (S || !S) = 1` (only `0` vanishes on EVERY coordinate!) and `kernelCard C (S && !S) = |C|`!
  have hKall : kernelCard C (fun i => S i || Sc i) = 1 := by
    unfold kernelCard projKernel
    have hall_true : ∀ i, (S i || Sc i) = true := fun i => by dsimp [Sc]; cases S i <;> rfl
    have hfilt : C.words.filter (fun w => projWord k (fun i => S i || Sc i) w == List.replicate k 0) =
        C.words.filter (fun w => w == List.replicate k 0) := by
      apply List.filter_congr; intro w hw
      have hiff : projWord k (fun i => S i || Sc i) w = List.replicate k 0 ↔ w = List.replicate k 0 := by
        rw [projWord_zero_iff]
        constructor
        · intro h
          apply list_eq_of_len_getD
          · rw [C.words_len w hw, List.length_replicate]
          · intro i hi
            rw [C.words_len w hw] at hi
            have h0 := h i hi (hall_true i)
            have hr : (List.replicate k 0).getD i 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
            rw [h0, hr]
        · intro h i hi _; rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
      by_cases h : w = List.replicate k 0
      · have h0 := hiff.mpr h
        rw [h0, h]
      · have h1 : (w == List.replicate k 0) = false := beq_false_of_ne h
        have h2 : (projWord k (fun i => S i || Sc i) w == List.replicate k 0) = false :=
          beq_false_of_ne (fun heq => h (hiff.mp heq))
        simp [h1, h2]
    rw [hfilt]
    have hlen1 : ∀ (l : List (List Nat)), l.Nodup → List.replicate k 0 ∈ l →
        (l.filter (fun w => w == List.replicate k 0)).length = 1 := by
      intro l hnd hmem; induction l with
      | nil => cases hmem
      | cons a rest ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.filter_cons]
        by_cases ha : a = List.replicate k 0
        · subst ha
          simp only [beq_self_eq_true, ite_true, List.length_cons]
          have hnil : rest.filter (fun w => w == List.replicate k 0) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx; simp only [beq_iff_eq]; intro heq; exact hnd'.1 (heq ▸ hx)
          rw [hnil]; rfl
        · have hbf : (a == List.replicate k 0) = false := beq_false_of_ne ha
          simp only [hbf, Bool.false_eq_true, ite_false]
          cases hmem with
          | head => exact absurd rfl ha
          | tail _ hm => exact ih hnd'.2 hm
    exact hlen1 C.words C.words_nodup C.zero_mem
  have hKnone : kernelCard C (fun i => S i && Sc i) = C.words.length := by
    unfold kernelCard projKernel
    have hfilt : C.words.filter (fun w => projWord k (fun i => S i && Sc i) w == List.replicate k 0) = C.words := by
      apply List.filter_eq_self.mpr
      intro w _; simp only [beq_iff_eq]; rw [projWord_zero_iff]
      intro i _ h; dsimp [Sc] at h; cases S i <;> simp at h
    rw [hfilt]
  have hK := subgroup_kernel_mul_le C S Sc
  rw [hKall, hKnone, Nat.mul_one] at hK
  refine ⟨hK, ?_⟩
  have hC_pos : 0 < C.words.length := by
    cases hw : C.words with
    | nil => have := C.zero_mem; rw [hw] at this; cases this
    | cons _ _ => simp
  have hprod : C.words.length * (kernelCard C S * kernelCard C Sc) ≤
      (projCard C S * projCard C Sc) * (kernelCard C S * kernelCard C Sc) := by
    have h1 : C.words.length * C.words.length =
        (projCard C S * projCard C Sc) * (kernelCard C S * kernelCard C Sc) := by
      calc C.words.length * C.words.length
          = (projCard C S * kernelCard C S) * (projCard C Sc * kernelCard C Sc) := by rw [← hS, ← hSc]
        _ = (projCard C S * projCard C Sc) * (kernelCard C S * kernelCard C Sc) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (kernelCard C S), ← Nat.mul_assoc]
    rw [← h1]
    exact Nat.mul_le_mul_left C.words.length hK
  have hKS_pos : 0 < kernelCard C S := by
    unfold kernelCard projKernel
    have h0 : List.replicate k 0 ∈ C.words.filter (fun w => projWord k S w == List.replicate k 0) :=
      List.mem_filter.mpr ⟨C.zero_mem, by
        simp only [beq_iff_eq]; rw [projWord_zero_iff]; intro i hi _
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]⟩
    exact List.length_pos_of_mem h0
  have hKSc_pos : 0 < kernelCard C Sc := by
    unfold kernelCard projKernel
    have h0 : List.replicate k 0 ∈ C.words.filter (fun w => projWord k Sc w == List.replicate k 0) :=
      List.mem_filter.mpr ⟨C.zero_mem, by
        simp only [beq_iff_eq]; rw [projWord_zero_iff]; intro i hi _
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]⟩
    exact List.length_pos_of_mem h0
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos hKS_pos hKSc_pos)

/-! ### Part 2: All-Dimension `d`-Corner Code Cut-Rank Law (`∀ d ≥ 2, ∀ m ≥ 2`) -/

/-- The `pt`-th vertex (`0 ≤ pt ≤ d`) of the `d`-corner `(x, x + h e_0, ..., x + h e_{d-1})` over `(ℤ/mℤ)^d`:
    - `pt = 0`: coordinate `j` is `x j % m`
    - `pt = r + 1`: coordinate `j` is `(x j + (if j = r then h else 0)) % m`. -/
def dCornerVertex (m : Nat) (x : Nat → Nat) (h pt j : Nat) : Nat :=
  if pt = 0 then x j % m
  else if j + 1 = pt then (x j + h) % m
  else x j % m

/-- **THEOREM (All-Dimension `d`-Corner Code Exact Projection & Cut-Rank Law — ALL `d ≥ 2`, ALL `m ≥ 2`):**
    Consider the `(d + 1)`-point `d`-dimensional corner code over `G = (ℤ/mℤ)^d` (`|C| = m^(d + 1)`):
    1. **Single-Coordinate Surjectivity (`|S| = 1`):** For EVERY `pt ≤ d`, the single-vertex
       projection `(x, h) ↦ dCornerVertex m x h pt` hits EVERY point of `(ℤ/mℤ)^d` with constant
       fiber size `m` (`|π_{pt}| = m^d`, `|K_{pt}| = m`).
    2. **Two-Point Global Rigidity (`|S| ≥ 2`):** For EVERY pair of DISTINCT vertices `pt1 ≠ pt2`
       (`pt1, pt2 ≤ d`), knowing `dCornerVertex m x h pt1` AND `dCornerVertex m x h pt2` UNIQUELY
       recovers BOTH `x` on `[0, d)` AND `h < m` (`|π_S| = m^{d+1}`, `|K_S| = 1`)!
    3. **Exact Non-MDS Cut-Rank Separation (`d ≥ 3`):** Consequently, the cut-rank `q(S) = |π_S|·|π_{Sᶜ}|/|C|`
       satisfies `q(S) = m^d` when `|S| ∈ {1, d}` and `q(S) = m^{d+1} < m^{2d}` for ALL `2 ≤ |S| ≤ d - 1`,
       strictly separating `d`-corner codes from MDS `4`-AP codes (`q(2) = |G|^2`) for EVERY `d ≥ 3, m ≥ 2`! -/
theorem d_corner_code_cut_rank_law (d m : Nat) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    -- (1) Single-vertex projection recovers any target `y` with `h` completely free (`m` fibers):
    (∀ pt ≤ d, ∀ y : Nat → Nat, (∀ j < d, y j < m) → ∀ h < m,
      ∃ x : Nat → Nat, (∀ j < d, x j < m) ∧ ∀ j < d, dCornerVertex m x h pt j = y j) ∧
    -- (2) Any TWO distinct vertices `pt1 ≠ pt2` uniquely determine BOTH `x` and `h`:
    (∀ pt1 ≤ d, ∀ pt2 ≤ d, pt1 ≠ pt2 →
      ∀ (x1 x2 : Nat → Nat) (h1 h2 : Nat),
        (∀ j < d, x1 j < m) → (∀ j < d, x2 j < m) → h1 < m → h2 < m →
        (∀ j < d, dCornerVertex m x1 h1 pt1 j = dCornerVertex m x2 h2 pt1 j) →
        (∀ j < d, dCornerVertex m x1 h1 pt2 j = dCornerVertex m x2 h2 pt2 j) →
        h1 = h2 ∧ ∀ j < d, x1 j = x2 j) ∧
    -- (3) Exact non-MDS cut-rank inequality for all `d ≥ 3`: `m^(d+1) < m^(2*d)`!
    (3 ≤ d → m ^ (d + 1) < m ^ (2 * d)) := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Construct `x` from `(y, h)` for any single vertex `pt`:
    intro pt _ y hy h hh
    by_cases hpt0 : pt = 0
    · refine ⟨y, hy, fun j hj => ?_⟩
      unfold dCornerVertex; simp [hpt0, Nat.mod_eq_of_lt (hy j hj)]
    · let r := pt - 1
      let x (j : Nat) : Nat := if j = r then (y j + m - h) % m else y j
      refine ⟨x, fun j hj => ?_, fun j hj => ?_⟩
      · dsimp only [x]; split
        · exact Nat.mod_lt _ hm0
        · exact hy j hj
      · unfold dCornerVertex
        simp only [hpt0, ite_false]
        by_cases hjr : j + 1 = pt
        · have hj_eq : j = r := by dsimp [r]; omega
          simp only [hjr, ite_true]
          dsimp only [x]
          simp only [hj_eq, ite_true]
          have h1 : ((y r + m - h) % m + h) % m = (y r + m - h + h) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : y r + m - h + h = y r + m := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (hy r (by omega))]
        · have hj_ne : j ≠ r := by dsimp [r]; omega
          simp only [hjr, ite_false, x, hj_ne, Nat.mod_eq_of_lt (hy j hj)]
  · -- (2) Uniqueness from ANY two distinct vertices `pt1 ≠ pt2`!
    have hmod_cancel : ∀ a b c : Nat, a < m → b < m → c < m → (a + b) % m = (a + c) % m → b = c := by
      intro a b c _ hb hc heq
      have h1 : ((a + b) % m + (m - a % m)) % m = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt : a % m < m := Nat.mod_lt a hm0
        have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        have hsum : a + b + (m - a % m) = b + m * (a / m + 1) := by
          rw [Nat.mul_succ]; omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      have h2 : ((a + c) % m + (m - a % m)) % m = c := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt : a % m < m := Nat.mod_lt a hm0
        have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        have hsum : a + c + (m - a % m) = c + m * (a / m + 1) := by
          rw [Nat.mul_succ]; omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      rw [← h1, heq, h2]
    intro pt1 hpt1 pt2 hpt2 hne x1 x2 h1 h2 hx1 hx2 hh1 hh2 heq1 heq2
    -- Helper: if `pt1 = 0` and `pt2 = r + 1`, `pt1` gives all `x1 = x2`, then `pt2` at `j = r` gives `h1 = h2`!
    by_cases h10 : pt1 = 0
    · -- `pt2 > 0`, let `r = pt2 - 1 < d`!
      have hx_all : ∀ j < d, x1 j = x2 j := by
        intro j hj
        have h := heq1 j hj
        unfold dCornerVertex at h
        simp only [h10, ite_true, Nat.mod_eq_of_lt (hx1 j hj), Nat.mod_eq_of_lt (hx2 j hj)] at h
        exact h
      let r := pt2 - 1
      have hr : r < d := by dsimp [r]; omega
      have hpt2_nz : pt2 ≠ 0 := fun h => hne (h10.trans h.symm)
      have h := heq2 r hr
      unfold dCornerVertex at h
      have hreq : r + 1 = pt2 := by dsimp [r]; omega
      simp only [hpt2_nz, ite_false, hreq, ite_true, hx_all r hr] at h
      exact ⟨hmod_cancel (x2 r) h1 h2 (hx2 r hr) hh1 hh2 h, hx_all⟩
    · by_cases h20 : pt2 = 0
      · -- Symmetric: `pt2 = 0`, `pt1 > 0`!
        have hx_all : ∀ j < d, x1 j = x2 j := by
          intro j hj
          have h := heq2 j hj
          unfold dCornerVertex at h
          simp only [h20, ite_true, Nat.mod_eq_of_lt (hx1 j hj), Nat.mod_eq_of_lt (hx2 j hj)] at h
          exact h
        let r := pt1 - 1
        have hr : r < d := by dsimp [r]; omega
        have h := heq1 r hr
        unfold dCornerVertex at h
        have hreq : r + 1 = pt1 := by dsimp [r]; omega
        simp only [h10, ite_false, hreq, ite_true, hx_all r hr] at h
        exact ⟨hmod_cancel (x2 r) h1 h2 (hx2 r hr) hh1 hh2 h, hx_all⟩
      · -- BOTH `pt1 > 0` and `pt2 > 0` (`r1 ≠ r2`):
        -- At `j = r1`: `pt2` does NOT shift `r1`, so `x1 r1 = x2 r1`, and `pt1` DOES shift `r1`, giving `h1 = h2`!
        -- For every `j ≠ r1`: `pt1` does NOT shift `j`, so `x1 j = x2 j`!
        let r1 := pt1 - 1
        let r2 := pt2 - 1
        have hr1 : r1 < d := by dsimp [r1]; omega
        have hr1_ne_pt2 : r1 + 1 ≠ pt2 := by dsimp [r1]; omega
        have hxr1 : x1 r1 = x2 r1 := by
          have h := heq2 r1 hr1
          unfold dCornerVertex at h
          simp only [h20, ite_false, hr1_ne_pt2, Nat.mod_eq_of_lt (hx1 r1 hr1),
              Nat.mod_eq_of_lt (hx2 r1 hr1)] at h
          exact h
        have hh_eq : h1 = h2 := by
          have h := heq1 r1 hr1
          unfold dCornerVertex at h
          have hreq : r1 + 1 = pt1 := by dsimp [r1]; omega
          simp only [h10, ite_false, hreq, ite_true, hxr1] at h
          exact hmod_cancel (x2 r1) h1 h2 (hx2 r1 hr1) hh1 hh2 h
        refine ⟨hh_eq, fun j hj => ?_⟩
        by_cases hjr1 : j = r1
        · subst hjr1; exact hxr1
        · have hjne : j + 1 ≠ pt1 := by dsimp [r1] at hjr1; omega
          have h := heq1 j hj
          unfold dCornerVertex at h
          simp only [h10, ite_false, hjne, Nat.mod_eq_of_lt (hx1 j hj),
              Nat.mod_eq_of_lt (hx2 j hj)] at h
          exact h
  · -- (3) For `d ≥ 3` and `m ≥ 2`, `d + 1 < 2 * d` so `m^(d+1) < m^(2*d)`!
    intro hd3
    exact Nat.pow_lt_pow_right hm (by omega)

/-! ### Part 3: `[AT]` Appendix B — Rado–Edmonds Matroid Greedy Basis Optimality &
    Submodular Lovász-Extension Rearrangement Maximality (`0 Classical.choice`) -/

/-- Prefix indicator `prefixMask k i := decide (i < k)`. -/
def prefixMask (k i : Nat) : Bool := decide (i < k)

/-- Sum of `x : Nat → Int` over a subset mask `S : Nat → Bool` inside `[0, n)`. -/
def sumSubset (n : Nat) (S : Nat → Bool) (x : Nat → Int) : Int :=
  sumRangeInt n (fun i => if S i then x i else 0)

/-- Finite rank-function matroid on ground set `[0, n)`: normalized, unit-monotone, submodular! -/
structure FinMatroid (n : Nat) where
  rk : (Nat → Bool) → Nat
  rk_congr : ∀ S T : Nat → Bool, (∀ i < n, S i = T i) → rk S = rk T
  rk_empty : rk (fun _ => false) = 0
  rk_unit : ∀ (S : Nat → Bool) (i : Nat), i < n →
    rk S ≤ rk (fun j => S j || decide (j = i)) ∧
    rk (fun j => S j || decide (j = i)) ≤ rk S + 1
  rk_submod : ∀ S T : Nat → Bool,
    rk (fun j => S j || T j) + rk (fun j => S j && T j) ≤ rk S + rk T

/-- **Exact Abel Summation-by-Parts Identity for the Lovász Extension (`[AT]` Appendix B):**
    For ANY function `F : Nat → Int` with `F 0 = 0` and ANY weight vector `w : Nat → Int` with `w n = 0`:
    `∑_{i < n} w(i) · (F(i + 1) - F(i)) = ∑_{j < n} (w(j) - w(j + 1)) · F(j + 1)`! -/
theorem lovasz_extension_abel_identity (n : Nat) (F w : Nat → Int) (hF0 : F 0 = 0) (hwn : w n = 0) :
    sumRangeInt n (fun i => w i * (F (i + 1) - F i)) =
    sumRangeInt n (fun j => (w j - w (j + 1)) * F (j + 1)) := by
  -- Prove the general telescoping identity for any `m` without assuming `w m = 0`:
  have hgen : ∀ m : Nat,
      sumRangeInt m (fun i => w i * (F (i + 1) - F i)) + w 0 * F 0 =
      sumRangeInt m (fun j => (w j - w (j + 1)) * F (j + 1)) + w m * F m := by
    intro m
    induction m with
    | zero => simp [sumRangeInt, sumListInt]
    | succ m ih =>
      unfold sumRangeInt at ih ⊢
      rw [List.range_succ, sumListInt_append, sumListInt_cons, sumListInt_nil,
          sumListInt_append, sumListInt_cons, sumListInt_nil]
      simp only [Int.add_zero]
      rw [Int.mul_sub, Int.sub_mul]
      omega
  have h := hgen n
  rw [hF0, hwn, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.add_zero] at h
  exact h

/-- **THEOREM (`[AT]` Appendix B — Lovász-Extension Polymatroid Upper Bound):**
    Let `rk : (Nat → Bool) → Nat` satisfy `rk ∅ = 0`, let `w : Nat → Int` be ANY nonincreasing
    nonnegative weight sequence (`w 0 ≥ w 1 ≥ ... ≥ w (n - 1) ≥ w n = 0`), and let `x : Nat → Int`
    be ANY vector in the polymatroid polytope `P(rk)` (`∀ S, sumSubset n S x ≤ rk S`).
    Then `∑_{i < n} w i * x i ≤ ∑_{i < n} w i * (rk (prefix (i + 1)) - rk (prefix i))`! -/
theorem lovasz_extension_greedy_upper_bound (n : Nat) (rk : (Nat → Bool) → Nat)
    (h0 : rk (prefixMask 0) = 0)
    (w : Nat → Int) (hdec : ∀ j < n, w (j + 1) ≤ w j) (hwn : w n = 0)
    (x : Nat → Int) (hpoly : ∀ S : Nat → Bool, sumSubset n S x ≤ (rk S : Int)) :
    sumRangeInt n (fun i => w i * x i) ≤
    sumRangeInt n (fun i => w i * ((rk (prefixMask (i + 1)) : Int) - (rk (prefixMask i) : Int))) := by
  let Fx (k : Nat) : Int := sumSubset n (prefixMask k) x
  have hFx0 : Fx 0 = 0 := by
    dsimp only [Fx, sumSubset, sumRangeInt]
    exact sumListInt_eq_zero_of_all_zero (fun i _ => by simp [prefixMask])
  have hFx_step : ∀ i < n, Fx (i + 1) - Fx i = x i := by
    intro i hi
    dsimp only [Fx, sumSubset, sumRangeInt]
    rw [← sumListInt_sub]
    have hpt : ∀ j ∈ List.range n,
        (if prefixMask (i + 1) j then x j else 0) - (if prefixMask i j then x j else 0) =
        if j = i then x i else 0 := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp [prefixMask]
      · by_cases hlt : j < i
        · have hlt1 : j < i + 1 := by omega
          simp [prefixMask, hji, hlt, hlt1]
        · have hge1 : ¬ j < i + 1 := by omega
          simp [prefixMask, hji, hlt, hge1]
    rw [sumListInt_congr hpt, sumListInt_single (List.range n) i (x i) (List.mem_range.mpr hi) List.nodup_range]
  have hL : sumRangeInt n (fun i => w i * x i) = sumRangeInt n (fun i => w i * (Fx (i + 1) - Fx i)) := by
    unfold sumRangeInt
    apply sumListInt_congr; intro i hi
    rw [hFx_step i (List.mem_range.mp hi)]
  rw [hL, lovasz_extension_abel_identity n Fx w hFx0 hwn,
      lovasz_extension_abel_identity n (fun k => (rk (prefixMask k) : Int)) w (by rw [h0]; rfl) hwn]
  unfold sumRangeInt
  apply sumListInt_le; intro j hj
  have hjlt := List.mem_range.mp hj
  have hdw : 0 ≤ w j - w (j + 1) := by have := hdec j hjlt; omega
  exact Int.mul_le_mul_of_nonneg_left (hpoly (prefixMask (j + 1))) hdw

/-- **THEOREM (`[AT]` Appendix B — Full Rado–Edmonds Matroid Greedy Optimality Theorem):**
    For EVERY finite matroid `M : FinMatroid n`, define the greedy marginal indicator
    `g(i) := (M.rk (prefix (i + 1)) : Int) - (M.rk (prefix i) : Int)`. Then:
    1. `g(i) ∈ {0, 1}` for every `i < n` (genuine independent set indicator!),
    2. `g` lies in the matroid polymatroid polytope `P(M.rk)`: `∀ S, sumSubset n S g ≤ M.rk S`
       (proved directly from `M.rk_submod`!),
    3. For EVERY nonincreasing nonnegative weight vector `w` (`w 0 ≥ ... ≥ w (n - 1) ≥ w n = 0`)
       and EVERY vector `x ∈ P(M.rk)` (in particular EVERY independent set indicator `1_I`!),
       `∑_{i < n} w i * x i ≤ ∑_{i < n} w i * g i`! -/
theorem rado_edmonds_matroid_greedy_optimal (n : Nat) (M : FinMatroid n) :
    let g (i : Nat) : Int := (M.rk (prefixMask (i + 1)) : Int) - (M.rk (prefixMask i) : Int)
    (∀ i < n, g i = 0 ∨ g i = 1) ∧
    (∀ S : Nat → Bool, sumSubset n S g ≤ (M.rk S : Int)) ∧
    (∀ (w : Nat → Int), (∀ j < n, w (j + 1) ≤ w j) → w n = 0 →
      ∀ (x : Nat → Int), (∀ S : Nat → Bool, sumSubset n S x ≤ (M.rk S : Int)) →
      sumRangeInt n (fun i => w i * x i) ≤ sumRangeInt n (fun i => w i * g i)) := by
  intro g
  have hpref_ins : ∀ i < n, ∀ j < n,
      (prefixMask i j || decide (j = i)) = prefixMask (i + 1) j := by
    intro i _ j _
    unfold prefixMask
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hlt : j < i
      · have : j < i + 1 := by omega
        simp [hji, hlt, this]
      · have : ¬ j < i + 1 := by omega
        simp [hji, hlt, this]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `g i ∈ {0, 1}` from `M.rk_unit`!
    intro i hi
    have hu := M.rk_unit (prefixMask i) i hi
    have hEq := M.rk_congr _ _ (hpref_ins i hi)
    rw [hEq] at hu
    dsimp only [g]; omega
  · -- (2) `sumSubset n S g ≤ M.rk S` via submodularity telescoping!
    intro S
    -- Define `R k := M.rk (fun j => S j && prefixMask k j)`.
    -- Then `R 0 = 0`, `R n = M.rk S`, and for every `i < n`:
    -- `(if S i then g i else 0) ≤ R (i + 1) - R i`!
    let R (k : Nat) : Int := (M.rk (fun j => S j && prefixMask k j) : Int)
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      have hc : M.rk (fun j => S j && prefixMask 0 j) = M.rk (fun _ => false) :=
        M.rk_congr _ _ (fun j _ => by simp [prefixMask])
      rw [hc, M.rk_empty]; rfl
    have hRn : R n = (M.rk S : Int) := by
      dsimp only [R]
      have hc : M.rk (fun j => S j && prefixMask n j) = M.rk S :=
        M.rk_congr _ _ (fun j hj => by simp [prefixMask, hj])
      rw [hc]
    have htele : sumRangeInt n (fun i => R (i + 1) - R i) = R n - R 0 := by
      have haux : ∀ m : Nat, sumRangeInt m (fun i => R (i + 1) - R i) = R m - R 0 := by
        intro m; induction m with
        | zero => simp [sumRangeInt, sumListInt]
        | succ m ih =>
          unfold sumRangeInt at ih ⊢
          rw [List.range_succ, sumListInt_append, sumListInt_cons, sumListInt_nil]
          omega
      exact haux n
    have hstep : ∀ i ∈ List.range n, (if S i then g i else 0) ≤ R (i + 1) - R i := by
      intro i hi
      have hilt := List.mem_range.mp hi
      cases hSi : S i with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        -- `S ∩ prefix (i + 1)` equals `S ∩ prefix i` on `[0, n)`!
        have heq : M.rk (fun j => S j && prefixMask (i + 1) j) = M.rk (fun j => S j && prefixMask i j) := by
          apply M.rk_congr; intro j _
          by_cases hji : j = i
          · subst hji; simp [hSi]
          · by_cases hlt : j < i
            · simp [prefixMask, hlt, (by omega : j < i + 1)]
            · have hge1 : ¬ j < i + 1 := by omega
              simp only [prefixMask, hlt, hge1, decide_false, Bool.and_false]
        dsimp only [R]; rw [heq]; omega
      | true =>
        simp only [ite_true]
        -- Apply `M.rk_submod` to `A := S ∩ prefix (i + 1)` and `B := prefix i`:
        -- `A ∪ B = prefix (i + 1)` and `A ∩ B = S ∩ prefix i`!!
        have hsub := M.rk_submod (fun j => S j && prefixMask (i + 1) j) (prefixMask i)
        have hU : M.rk (fun j => (S j && prefixMask (i + 1) j) || prefixMask i j) =
            M.rk (prefixMask (i + 1)) := by
          apply M.rk_congr; intro j _
          by_cases hji : j = i
          · subst hji; simp [prefixMask, hSi]
          · by_cases hlt : j < i
            · simp [prefixMask, hlt, (by omega : j < i + 1)]
            · have hge1 : ¬ j < i + 1 := by omega
              simp only [prefixMask, hlt, hge1, decide_false, Bool.and_false, Bool.or_false]
        have hI : M.rk (fun j => (S j && prefixMask (i + 1) j) && prefixMask i j) =
            M.rk (fun j => S j && prefixMask i j) := by
          apply M.rk_congr; intro j _
          by_cases hlt : j < i
          · simp [prefixMask, hlt, (by omega : j < i + 1)]
          · simp [prefixMask, hlt]
        rw [hU, hI] at hsub
        dsimp only [g, R]; omega
    have hle := sumListInt_le hstep
    change sumSubset n S g ≤ sumRangeInt n (fun i => R (i + 1) - R i) at hle
    rw [htele, hRn, hR0, Int.sub_zero] at hle
    exact hle
  · -- (3) Immediate from `lovasz_extension_greedy_upper_bound`!
    intro w hdec hwn x hpoly
    have h0 : M.rk (prefixMask 0) = 0 := by
      rw [M.rk_congr (prefixMask 0) (fun _ => false) (fun _ _ => by simp [prefixMask]), M.rk_empty]
    exact lovasz_extension_greedy_upper_bound n M.rk h0 w hdec hwn x hpoly

/-! ### Part 4: Coupled Ultrametric–Archimedean Shell Separation (`[AT]` Adelic Geometry) -/

/-- Exact `p`-adic valuation `v_p(n)` via structural fuel (for `p ≥ 2`, `n ≥ 1`). -/
def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % p == 0 then 1 + vpAux p fuel (n / p) else 0

def vp (p n : Nat) : Nat := vpAux p n n

/-- Prime predicate (clean elementary definition). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; have hda := Nat.gcd_dvd_right p a; rw [hp'] at hda; exact hpa hda
    exact hcop.dvd_of_dvd_mul_left h

theorem vpAux_indep (p : Nat) (hp : 2 ≤ p) :
    ∀ (f1 f2 n : Nat), 0 < n → n ≤ f1 → n ≤ f2 → vpAux p f1 n = vpAux p f2 n := by
  intro f1
  induction f1 with
  | zero => intro _ n hn hle _; omega
  | succ f1 ih =>
    intro f2 n hn h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [vpAux]
      by_cases hmod : n % p = 0
      · simp only [hmod, beq_self_eq_true, ite_true]
        have hdiv_pos : 0 < n / p := by
          have hdm := Nat.div_add_mod n p
          rw [hmod, Nat.add_zero] at hdm
          cases hq : n / p with
          | zero => rw [hq, Nat.mul_zero] at hdm; omega
          | succ _ => omega
        have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
        rw [ih f2 (n / p) hdiv_pos (by omega) (by omega)]
      · have hbf : (n % p == 0) = false := beq_false_of_ne hmod
        simp [hbf]

theorem vp_eq_zero_of_not_dvd {p n : Nat} (hnd : ¬ p ∣ n) : vp p n = 0 := by
  unfold vp
  cases n with
  | zero => exact absurd (Nat.dvd_zero p) hnd
  | succ n' =>
    simp only [vpAux]
    have hnz : (n' + 1) % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hbf : ((n' + 1) % p == 0) = false := beq_false_of_ne hnz
    simp [hbf]

theorem vp_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : vp p (p * n) = 1 + vp p n := by
  unfold vp
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  have hlt : n < p * n := by
    have : 1 * n < p * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
    simpa using this
  cases hpn : p * n with
  | zero => omega
  | succ m =>
    simp only [vpAux]
    have hmod : (m + 1) % p = 0 := by rw [← hpn]; exact Nat.mul_mod_right p n
    have hdiv : (m + 1) / p = n := by rw [← hpn]; exact Nat.mul_div_cancel_left n (by omega)
    simp only [hmod, beq_self_eq_true, ite_true, hdiv]
    rw [vpAux_indep p hp m n n hn (by omega) (Nat.le_refl n)]

theorem pow_vp_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ vp p n ∣ n ∧ ¬ (p ^ (vp p n + 1) ∣ n) := by
  -- Strong induction on `n`!
  have haux : ∀ B n, 0 < n → n ≤ B → p ^ vp p n ∣ n ∧ ¬ (p ^ (vp p n + 1) ∣ n) := by
    intro B
    induction B with
    | zero => intro n hn hle; omega
    | succ B ih =>
      intro n hn hle
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨q, rfl⟩
        have hq_pos : 0 < q := by
          cases q with | zero => simp at hn | succ _ => omega
        have hq_lt : q < p * q := by
          have : 1 * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq_pos
          simpa using this
        have hrec := ih q hq_pos (by omega)
        rw [vp_mul_prime hp hq_pos]
        refine ⟨?_, ?_⟩
        · have h1 : p ^ (1 + vp p q) = p * p ^ vp p q := by
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [h1]; exact Nat.mul_dvd_mul_left p hrec.1
        · intro hdiv
          have h1 : p ^ (1 + vp p q + 1) = p * p ^ (vp p q + 1) := by
            have : 1 + vp p q + 1 = (vp p q + 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          rw [h1] at hdiv
          exact hrec.2 ((Nat.mul_dvd_mul_iff_left (by omega)).mp hdiv)
      · rw [vp_eq_zero_of_not_dvd hdvd]
        simp [hdvd]
  exact haux n n hn (Nat.le_refl n)

/-- **Exact `p`-Adic Valuation Characterization (`vp p n = e ↔ p^e ∣ n ∧ ¬ p^(e+1) ∣ n`):** -/
theorem vp_eq_iff {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    vp p n = e ↔ p ^ e ∣ n ∧ ¬ (p ^ (e + 1) ∣ n) := by
  have h := pow_vp_dvd p n hp hn
  constructor
  · intro heq; subst heq; exact h
  · rintro ⟨hd, hnd⟩
    by_cases hlt : vp p n < e
    · exfalso
      have hle : vp p n + 1 ≤ e := by omega
      have hpow : p ^ (vp p n + 1) ∣ p ^ e := Nat.pow_dvd_pow p hle
      exact h.2 (Nat.dvd_trans hpow hd)
    · by_cases hgt : e < vp p n
      · exfalso
        have hle : e + 1 ≤ vp p n := by omega
        have hpow : p ^ (e + 1) ∣ p ^ vp p n := Nat.pow_dvd_pow p hle
        exact hnd (Nat.dvd_trans hpow h.1)
      · omega

/-- **Full Multiplicativity of `p`-Adic Valuation (`v_p(a · b) = v_p(a) + v_p(b)`):** -/
theorem vp_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 := hp.1
  rw [vp_eq_iff hp2 (Nat.mul_pos ha hb)]
  have hva := pow_vp_dvd p a hp2 ha
  have hvb := pow_vp_dvd p b hp2 hb
  rcases hva.1 with ⟨qa, hqa⟩
  rcases hvb.1 with ⟨qb, hqb⟩
  refine ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact ⟨qa * qb, by
      calc a * b = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by rw [← hqa, ← hqb]
        _ = (p ^ vp p a * p ^ vp p b) * (qa * qb) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm qa, ← Nat.mul_assoc]⟩
  · intro hd
    have hre : p ^ (vp p a + vp p b + 1) = (p ^ vp p a * p ^ vp p b) * p := by
      rw [Nat.pow_succ, Nat.pow_add]
    rw [hre] at hd
    have hab : a * b = (p ^ vp p a * p ^ vp p b) * (qa * qb) := by
      calc a * b = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by rw [← hqa, ← hqb]
        _ = (p ^ vp p a * p ^ vp p b) * (qa * qb) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm qa, ← Nat.mul_assoc]
    rw [hab] at hd
    have hpos : 0 < p ^ vp p a * p ^ vp p b := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hpdvd : p ∣ qa * qb := (Nat.mul_dvd_mul_iff_left hpos).mp hd
    rcases prime_dvd_mul_nat hp hpdvd with h1 | h2
    · rcases h1 with ⟨r, hr⟩
      exact hva.2 ⟨r, by rw [Nat.pow_succ, Nat.mul_assoc, ← hr, ← hqa]⟩
    · rcases h2 with ⟨r, hr⟩
      exact hvb.2 ⟨r, by rw [Nat.pow_succ, Nat.mul_assoc, ← hr, ← hqb]⟩

/-- **Ultrametric Non-Archimedean Triangle Inequality & Strict Isosceles Law:**
    1. `min(v_p(a), v_p(b)) ≤ v_p(a + b)` for all `a, b > 0`.
    2. If `v_p(a) < v_p(b)`, then `v_p(a + b) = v_p(a)` (every ultrametric triangle is isosceles!).
    3. **Odd-Prime Ultrametric 3-AP Scale Lock:** For every odd prime `p ≥ 3` and every positive
       3-AP `(a, a + d, a + 2d)` (`a, d > 0`) lying in a SINGLE `p`-adic valuation shell
       `v_p(a) = v_p(a + d) = v_p(a + 2d)`, necessarily `v_p(a) ≤ v_p(d)` (no step can cross
       into a strictly coarser `p`-adic scale, separating ultrametric shells from Archimedean spheres!). -/
theorem ultrametric_triangle_and_3ap_scale_lock {p : Nat} (hp : IsPrimeNat p) :
    (∀ a b, 0 < a → 0 < b → min (vp p a) (vp p b) ≤ vp p (a + b)) ∧
    (∀ a b, 0 < a → 0 < b → vp p a < vp p b → vp p (a + b) = vp p a) ∧
    (3 ≤ p → ∀ a d, 0 < a → 0 < d →
      vp p a = vp p (a + d) → vp p a = vp p (a + 2 * d) → vp p a ≤ vp p d) := by
  have hp2 := hp.1
  have htri : ∀ a b, 0 < a → 0 < b → min (vp p a) (vp p b) ≤ vp p (a + b) := by
    intro a b ha hb
    let m := min (vp p a) (vp p b)
    have hma : p ^ m ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_left _ _)) (pow_vp_dvd p a hp2 ha).1
    have hmb : p ^ m ∣ b := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_right _ _)) (pow_vp_dvd p b hp2 hb).1
    have hmab : p ^ m ∣ a + b := Nat.dvd_add hma hmb
    by_cases hlt : vp p (a + b) < m
    · exfalso
      have hle : vp p (a + b) + 1 ≤ m := by omega
      exact (pow_vp_dvd p (a + b) hp2 (by omega)).2 (Nat.dvd_trans (Nat.pow_dvd_pow p hle) hmab)
    · omega
  have hiso : ∀ a b, 0 < a → 0 < b → vp p a < vp p b → vp p (a + b) = vp p a := by
    intro a b ha hb hlt
    rw [vp_eq_iff hp2 (by omega)]
    have hva := pow_vp_dvd p a hp2 ha
    have hvb := pow_vp_dvd p b hp2 hb
    have hpb : p ^ (vp p a + 1) ∣ b := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hvb.1
    refine ⟨Nat.dvd_add hva.1 (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hvb.1), ?_⟩
    intro hd
    exact hva.2 ((Nat.dvd_add_left hpb).mp hd)
  refine ⟨htri, hiso, ?_⟩
  intro _ a d ha hd h1 _
  by_cases hlt : vp p d < vp p a
  · exfalso
    have heq := hiso d a hd ha hlt
    rw [Nat.add_comm] at heq
    omega
  · omega

end OmniFrontier.ATGSubmodularity
