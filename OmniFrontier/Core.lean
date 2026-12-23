/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Core exact-arithmetic and finite-combinatorics infrastructure for
`erdos-142-omnidomain-atg-nof-fink-dual-and-nonclassical-crowns`.
Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`.
-/

namespace OmniFrontier.Core

/-! ### 1. Exact List & Range Integer/Natural Summations -/

def sumListInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

def sumListNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListNat xs f

def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  sumListInt (List.range n) f

def sumRangeNat (n : Nat) (f : Nat → Nat) : Nat :=
  sumListNat (List.range n) f

def sumFinInt (n : Nat) (f : Fin n → Int) : Int :=
  sumListInt (List.finRange n) f

def sumFinNat (n : Nat) (f : Fin n → Nat) : Nat :=
  sumListNat (List.finRange n) f

theorem sumListInt_nil {α : Type} (f : α → Int) : sumListInt [] f = 0 := rfl

theorem sumListInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumListInt (x :: xs) f = f x + sumListInt xs f := rfl

theorem sumListNat_nil {α : Type} (f : α → Nat) : sumListNat [] f = 0 := rfl

theorem sumListNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumListNat (x :: xs) f = f x + sumListNat xs f := rfl

theorem sumListInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumListInt (xs ++ ys) f = sumListInt xs f + sumListInt ys f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih]; omega

theorem sumListNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumListNat (xs ++ ys) f = sumListNat xs f + sumListNat ys f := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih => simp [sumListNat, ih]; omega

theorem sumListInt_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : sumListInt xs f = sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumListNat_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : sumListNat xs f = sumListNat xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListNat]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumListInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt xs (fun x => f x + g x) = sumListInt xs f + sumListInt xs g := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih]; omega

theorem sumListInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt xs (fun x => f x - g x) = sumListInt xs f - sumListInt xs g := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih]; omega

theorem sumListInt_neg {α : Type} (xs : List α) (f : α → Int) :
    sumListInt xs (fun x => -f x) = -sumListInt xs f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumListInt xs (fun x => c * f x) = c * sumListInt xs f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih, Int.mul_add]

theorem sumListInt_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumListInt xs (fun x => f x * c) = sumListInt xs f * c := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp [sumListInt, ih, Int.add_mul]

theorem sumListInt_const {α : Type} (xs : List α) (c : Int) :
    sumListInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    simp only [sumListInt, List.length_cons, ih]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumListNat_const {α : Type} (xs : List α) (c : Nat) :
    sumListNat xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih =>
    simp only [sumListNat, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumListInt_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumListInt xs f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    simp only [sumListInt]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumListInt_le {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumListInt xs f ≤ sumListInt xs g := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    simp only [sumListInt]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumListNat_le {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumListNat xs f ≤ sumListNat xs g := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih =>
    simp only [sumListNat]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumListInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumListInt xs (fun x => sumListInt ys (fun y => f x y)) =
    sumListInt ys (fun y => sumListInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumListInt]
    have h0 : sumListInt ys (fun _ => (0 : Int)) = 0 := by
      rw [sumListInt_const]; omega
    exact h0.symm
  | cons x xs ih =>
    simp only [sumListInt]
    rw [ih, ← sumListInt_add]

theorem sumListNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumListNat xs (fun x => sumListNat ys (fun y => f x y)) =
    sumListNat ys (fun y => sumListNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumListNat]
    have h0 : sumListNat ys (fun _ => (0 : Nat)) = 0 := by
      rw [sumListNat_const]; omega
    exact h0.symm
  | cons x xs ih =>
    simp only [sumListNat]
    rw [ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      simp only [sumListNat]
      omega

theorem sumListInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumListInt (xs.map g) f = sumListInt xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListInt, ih]

theorem sumListNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumListNat (xs.map g) f = sumListNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListNat, ih]

theorem sumListInt_ofNat {α : Type} (xs : List α) (f : α → Nat) :
    sumListInt xs (fun x => (f x : Int)) = (sumListNat xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListInt, sumListNat, ih]

theorem sumListInt_eq_zero_of_all_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : sumListInt xs f = 0 := by
  rw [sumListInt_congr h, sumListInt_const]; omega

theorem sumListInt_single {α : Type} [DecidableEq α] (xs : List α) (a : α) (v : Int)
    (hmem : a ∈ xs) (hnodup : xs.Nodup) :
    sumListInt xs (fun x => if x = a then v else 0) = v := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [sumListInt]
    have hnd := List.nodup_cons.mp hnodup
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have hrest : sumListInt xs (fun y => if y = x then v else 0) = 0 :=
        sumListInt_eq_zero_of_all_zero (fun y hy => by
          have : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [this])
      omega
    · simp only [hxa, ite_false, Int.zero_add]
      have hmem' : a ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      exact ih hmem' hnd.2

theorem sumListInt_perm_aux {α : Type} [DecidableEq α] (xs : List α) (f : α → Int) :
    ∀ ys : List α, (∀ x, xs.count x = ys.count x) → sumListInt xs f = sumListInt ys f := by
  induction xs with
  | nil =>
    intro ys hcnt
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h0 := hcnt y
      simp only [List.count_nil, List.count_cons_self] at h0
      omega
  | cons x xs ih =>
    intro ys hcnt
    have hxmem : x ∈ ys := by
      have hpos : 0 < ys.count x := by
        have := hcnt x
        simp only [List.count_cons_self] at this
        omega
      exact List.count_pos_iff.mp hpos
    have hsplit : ∃ l1 l2, ys = l1 ++ x :: l2 := List.append_of_mem hxmem
    rcases hsplit with ⟨l1, l2, rfl⟩
    rw [sumListInt_append, sumListInt_cons, sumListInt_cons]
    have hcnt' : ∀ z, xs.count z = (l1 ++ l2).count z := by
      intro z
      have hz := hcnt z
      rw [List.count_cons, List.count_append, List.count_cons] at hz
      rw [List.count_append]
      omega
    have hrec := ih (l1 ++ l2) hcnt'
    rw [sumListInt_append] at hrec
    omega

/-- Exact integer bijective reindexing over finite lists (`Nodup` + bijection). -/
theorem sumListInt_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) (e : α → β) (eInv : β → α) (f : α → Int) (g : β → Int)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmap : ∀ x ∈ xs, e x ∈ ys)
    (hinv_mem : ∀ y ∈ ys, eInv y ∈ xs)
    (hleft : ∀ x ∈ xs, eInv (e x) = x)
    (hright : ∀ y ∈ ys, e (eInv y) = y)
    (hval : ∀ x ∈ xs, f x = g (e x)) :
    sumListInt xs f = sumListInt ys g := by
  have h1 : sumListInt xs f = sumListInt (xs.map e) g := by
    rw [sumListInt_map]
    exact sumListInt_congr hval
  rw [h1]
  apply sumListInt_perm_aux
  intro y
  have hnodup_map : (xs.map e).Nodup := by
    have haux : ∀ (l : List α), l.Nodup → (∀ a ∈ l, a ∈ xs) → (l.map e).Nodup := by
      intro l hnd hsub
      induction l with
      | nil => exact List.nodup_nil
      | cons a l ihl =>
        rw [List.map_cons, List.nodup_cons]
        have hnd' := List.nodup_cons.mp hnd
        refine ⟨?_, ihl hnd'.2 (fun b hb => hsub b (List.Mem.tail _ hb))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hab⟩
        have hba : b = a := by
          have := congrArg eInv hab
          rw [hleft b (hsub b (List.Mem.tail _ hb)), hleft a (hsub a (List.Mem.head _))] at this
          exact this
        exact hnd'.1 (hba ▸ hb)
    exact haux xs hxs (fun _ h => h)
  by_cases hy : y ∈ ys
  · have hy' : y ∈ xs.map e := List.mem_map.mpr ⟨eInv y, hinv_mem y hy, hright y hy⟩
    rw [List.Nodup.count hnodup_map, List.Nodup.count hys]
    simp [hy, hy']
  · have hy' : y ∉ xs.map e := by
      intro hm
      rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
      exact hy (hmap x hx)
    rw [List.Nodup.count hnodup_map, List.Nodup.count hys]
    simp [hy, hy']

/-! ### 2. Exact Integer Cauchy–Schwarz Inequality & Pigeonhole -/

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-- Exact integer Cauchy–Schwarz: `(∑ f(x) g(x))² ≤ (∑ f(x)²) (∑ g(x)²)`. -/
theorem cauchy_schwarz_int {α : Type} (xs : List α) (f g : α → Int) :
    (sumListInt xs (fun x => f x * g x)) ^ 2 ≤
    sumListInt xs (fun x => f x * f x) * sumListInt xs (fun x => g x * g x) := by
  have hnn : 0 ≤ sumListInt xs (fun x => sumListInt xs (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) := by
    apply sumListInt_nonneg; intro x _
    apply sumListInt_nonneg; intro y _
    exact int_mul_self_nonneg (f x * g y - f y * g x)
  have hexp : sumListInt xs (fun x => sumListInt xs (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
      2 * (sumListInt xs (fun x => f x * f x) * sumListInt xs (fun y => g y * g y) -
           sumListInt xs (fun x => f x * g x) * sumListInt xs (fun y => f y * g y)) := by
    have hinner : ∀ x, sumListInt xs (fun y =>
        (f x * g y - f y * g x) * (f x * g y - f y * g x)) =
        f x * f x * sumListInt xs (fun y => g y * g y) +
        g x * g x * sumListInt xs (fun y => f y * f y) -
        2 * (f x * g x) * sumListInt xs (fun y => f y * g y) := by
      intro x
      have hpt : ∀ y ∈ xs,
          (f x * g y - f y * g x) * (f x * g y - f y * g x) =
          (f x * f x) * (g y * g y) + (g x * g x) * (f y * f y) -
          (2 * (f x * g x)) * (f y * g y) := by
        intro y _
        have h1 : (f x * g y - f y * g x) * (f x * g y - f y * g x) =
            (f x * g y) * (f x * g y) - (f x * g y) * (f y * g x) -
            (f y * g x) * (f x * g y) + (f y * g x) * (f y * g x) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        have h2 : (f x * g y) * (f x * g y) = (f x * f x) * (g y * g y) := by
          rw [Int.mul_assoc, Int.mul_left_comm (g y) (f x) (g y), ← Int.mul_assoc]
        have h3 : (f y * g x) * (f y * g x) = (g x * g x) * (f y * f y) := by
          rw [Int.mul_comm (f y) (g x), Int.mul_assoc, Int.mul_left_comm (f y) (g x) (f y), ← Int.mul_assoc]
        have h4 : (f x * g y) * (f y * g x) = (f x * g x) * (f y * g y) := by
          calc (f x * g y) * (f y * g x)
              = f x * (g y * (f y * g x)) := Int.mul_assoc _ _ _
            _ = f x * ((f y * g x) * g y) := by rw [Int.mul_comm (g y) (f y * g x)]
            _ = f x * (f y * (g x * g y)) := by rw [Int.mul_assoc (f y) (g x) (g y)]
            _ = f x * (g x * (f y * g y)) := by rw [Int.mul_left_comm (f y) (g x) (g y)]
            _ = (f x * g x) * (f y * g y) := (Int.mul_assoc _ _ _).symm
        have h5 : (f y * g x) * (f x * g y) = (f x * g x) * (f y * g y) := by
          rw [Int.mul_comm (f y * g x) (f x * g y)]; exact h4
        have h6 : (2 * (f x * g x)) * (f y * g y) = 2 * ((f x * g x) * (f y * g y)) :=
          Int.mul_assoc 2 (f x * g x) (f y * g y)
        rw [h1, h2, h3, h4, h5, h6]
        omega
      rw [sumListInt_congr hpt, sumListInt_sub, sumListInt_add,
          sumListInt_mul_left, sumListInt_mul_left, sumListInt_mul_left]
    rw [sumListInt_congr (fun x _ => hinner x), sumListInt_sub, sumListInt_add,
        sumListInt_mul_right, sumListInt_mul_right, sumListInt_mul_right]
    have h2l : sumListInt xs (fun x => 2 * (f x * g x)) = 2 * sumListInt xs (fun x => f x * g x) :=
      sumListInt_mul_left xs 2 (fun x => f x * g x)
    rw [h2l, Int.mul_assoc 2]
    have hc : sumListInt xs (fun x => g x * g x) * sumListInt xs (fun y => f y * f y) =
        sumListInt xs (fun x => f x * f x) * sumListInt xs (fun y => g y * g y) :=
      Int.mul_comm _ _
    rw [hc]
    omega
  rw [hexp] at hnn
  have hsq : (sumListInt xs (fun x => f x * g x)) ^ 2 =
      sumListInt xs (fun x => f x * g x) * sumListInt xs (fun x => f x * g x) := by
    simp [Int.pow_succ]
  rw [hsq]; omega

/-- Special case of Cauchy–Schwarz with `g ≡ 1`: `(∑ f)² ≤ |xs| · ∑ f²`. -/
theorem cauchy_schwarz_ones_int {α : Type} (xs : List α) (f : α → Int) :
    (sumListInt xs f) ^ 2 ≤ (xs.length : Int) * sumListInt xs (fun x => f x * f x) := by
  have h := cauchy_schwarz_int xs f (fun _ => 1)
  have h1 : sumListInt xs (fun x => f x * 1) = sumListInt xs f :=
    sumListInt_congr (fun x _ => Int.mul_one _)
  have h2 : sumListInt xs (fun _ => (1 : Int) * 1) = (xs.length : Int) := by
    rw [sumListInt_const]; omega
  rw [h1, h2, Int.mul_comm] at h
  exact h

/-- Exact natural pigeonhole on finite lists: if `∑ f(x) ≥ k · |xs|` and `xs ≠ []`,
    some element achieves `f(x) ≥ k`. -/
theorem exists_ge_avg_nat {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (hne : xs ≠ []) (hsum : xs.length * k ≤ sumListNat xs f) :
    ∃ x ∈ xs, k ≤ f x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    by_cases hk : k ≤ f x
    · exact ⟨x, List.Mem.head _, hk⟩
    · cases xs with
      | nil =>
        simp only [List.length_cons, List.length_nil, sumListNat] at hsum
        omega
      | cons y ys =>
        have hsum' : (y :: ys).length * k ≤ sumListNat (y :: ys) f := by
          simp only [List.length_cons, sumListNat] at hsum ⊢
          rw [Nat.add_mul, Nat.one_mul] at hsum
          omega
        rcases ih (by intro h; cases h) hsum' with ⟨z, hz, hzk⟩
        exact ⟨z, List.Mem.tail _ hz, hzk⟩

/-- Exact natural pigeonhole (strict lower bound): if `|xs| · k < ∑ f(x)`,
    some element achieves `k < f(x)`. -/
theorem exists_gt_avg_nat {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (hsum : xs.length * k < sumListNat xs f) :
    ∃ x ∈ xs, k < f x := by
  induction xs with
  | nil => simp [sumListNat] at hsum
  | cons x xs ih =>
    by_cases hk : k < f x
    · exact ⟨x, List.Mem.head _, hk⟩
    · have hsum' : xs.length * k < sumListNat xs f := by
        simp only [List.length_cons, sumListNat] at hsum
        rw [Nat.add_mul, Nat.one_mul] at hsum
        omega
      rcases ih hsum' with ⟨z, hz, hzk⟩
      exact ⟨z, List.Mem.tail _ hz, hzk⟩

/-- Pigeonhole principle for `Nat → Nat` colorings on `List.range (r + 1)`. -/
theorem pigeonhole_range (r : Nat) (col : Nat → Nat) (hcol : ∀ i < r + 1, col i < r) :
    ∃ i j, i < j ∧ j < r + 1 ∧ col i = col j := by
  induction r generalizing col with
  | zero =>
    have := hcol 0 (by omega)
    omega
  | succ r ih =>
    -- Check if color `r` appears at most once or at least twice
    let hasColorR (k : Nat) : Bool := col k == r
    -- Find first index in `0..r+1` with color `r` (if any)
    let idxs := (List.range (r + 2)).filter (fun i => col i == r)
    match hidxs : idxs with
    | [] =>
      -- Every index `0..r+1` has color `< r`! Apply IH to `0..r`.
      have hcol' : ∀ i < r + 1, col i < r := by
        intro i hi
        have hlt := hcol i (by omega)
        have hne : col i ≠ r := by
          intro heq
          have hmem : i ∈ idxs := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [heq]⟩
          rw [hidxs] at hmem; cases hmem
        omega
      rcases ih col hcol' with ⟨i, j, hij, hj, heq⟩
      exact ⟨i, j, hij, by omega, heq⟩
    | [k] =>
      -- Only index `k` has color `r`; compress `0..r+1 \ {k}` onto `0..r`
      have hk_mem : k ∈ idxs := by rw [hidxs]; exact List.Mem.head _
      have hk_lt : k < r + 2 := List.mem_range.mp (List.mem_filter.mp hk_mem).1
      let shift (i : Nat) : Nat := if i < k then i else i + 1
      have hcol' : ∀ i < r + 1, col (shift i) < r := by
        intro i hi
        have hlt_s : shift i < r + 2 := by
          dsimp [shift]; split <;> omega
        have hne_k : shift i ≠ k := by
          dsimp [shift]; split <;> omega
        have hlt := hcol (shift i) hlt_s
        have hne_r : col (shift i) ≠ r := by
          intro heq
          have hmem : shift i ∈ idxs :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hlt_s, by simp [heq]⟩
          rw [hidxs] at hmem
          rcases List.mem_singleton.mp hmem with heq'
          exact hne_k heq'
        omega
      rcases ih (fun i => col (shift i)) hcol' with ⟨i, j, hij, hj, heq⟩
      have hsh_lt : shift i < shift j := by
        dsimp [shift]; split <;> split <;> omega
      have hsh_bd : shift j < r + 2 := by
        dsimp [shift]; split <;> omega
      exact ⟨shift i, shift j, hsh_lt, hsh_bd, heq⟩
    | k1 :: k2 :: rest =>
      have hm1 : k1 ∈ idxs := by rw [hidxs]; exact List.Mem.head _
      have hm2 : k2 ∈ idxs := by rw [hidxs]; exact List.Mem.tail _ (List.Mem.head _)
      have h1 := List.mem_filter.mp hm1
      have h2 := List.mem_filter.mp hm2
      have hk1_lt : k1 < r + 2 := List.mem_range.mp h1.1
      have hk2_lt : k2 < r + 2 := List.mem_range.mp h2.1
      have hc1 : col k1 = r := by simpa using h1.2
      have hc2 : col k2 = r := by simpa using h2.2
      -- Since `List.range (r + 2)` is strictly increasing, `idxs` is Nodup so `k1 ≠ k2`
      have hnd : idxs.Nodup := (List.nodup_range).filter _
      rw [hidxs] at hnd
      have hne : k1 ≠ k2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.Mem.head _)
      by_cases hlt : k1 < k2
      · exact ⟨k1, k2, hlt, hk2_lt, hc1.trans hc2.symm⟩
      · exact ⟨k2, k1, by omega, hk1_lt, hc2.trans hc1.symm⟩

/-! ### 3. Bitvector Primitives (`F_2^n`) for Pillars 3 & 4 -/

/-- Bit `i` of `x` as `0` or `1`. -/
def bitAt (x i : Nat) : Nat := (x >>> i) % 2

/-- Hamming weight of `x` on the lowest `n` bits. -/
def hammingWeight : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 2) + hammingWeight n (x / 2)

/-- Mod-2 inner product `⟨x, y⟩` on the lowest `n` bits (as `Nat`). -/
def dotF2 (n x y : Nat) : Nat := hammingWeight n (x &&& y)

/-- `(-1)^k` in `Int`. -/
def negOnePow (k : Nat) : Int := if k % 2 == 0 then 1 else -1

theorem negOnePow_add (a b : Nat) :
    negOnePow (a + b) = negOnePow a * negOnePow b := by
  unfold negOnePow
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem negOnePow_mul_self (a : Nat) : negOnePow a * negOnePow a = 1 := by
  unfold negOnePow
  by_cases h : a % 2 = 0 <;> simp [h]

theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem negOnePow_two_mul (k : Nat) : negOnePow (2 * k) = 1 := by
  unfold negOnePow; simp

theorem div_two_xor (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  have h : ∀ a : Nat, a / 2 = a >>> 1 := fun a => by simp [Nat.shiftRight_eq_div_pow]
  rw [h, h, h, Nat.shiftRight_xor_distrib]

theorem div_two_and (x y : Nat) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  have h : ∀ a : Nat, a / 2 = a >>> 1 := fun a => by simp [Nat.shiftRight_eq_div_pow]
  rw [h, h, h, Nat.shiftRight_and_distrib]

theorem testBit_zero_eq_mod_two (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  simp only [Nat.testBit_zero]
  by_cases h : x % 2 = 1 <;> simp [h]

theorem mod_two_xor (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h0 : (x ^^^ y).testBit 0 = (x.testBit 0 ^^ y.testBit 0) := Nat.testBit_xor x y 0
  rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two, testBit_zero_eq_mod_two] at h0
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxy : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
    simp_all

theorem mod_two_and (x y : Nat) : (x &&& y) % 2 = (x % 2) * (y % 2) := by
  have h0 : (x &&& y).testBit 0 = (x.testBit 0 && y.testBit 0) := Nat.testBit_and x y 0
  rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two, testBit_zero_eq_mod_two] at h0
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxy : (x &&& y) % 2 = 0 ∨ (x &&& y) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
    simp_all

theorem hammingWeight_xor_add (n x y : Nat) :
    hammingWeight n (x ^^^ y) + 2 * hammingWeight n (x &&& y) =
    hammingWeight n x + hammingWeight n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [hammingWeight, div_two_xor, div_two_and, mod_two_xor, mod_two_and]
    have hrec := ih (x / 2) (y / 2)
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy] <;> omega

theorem hammingWeight_and_xor_add (n x y w : Nat) :
    hammingWeight n ((x ^^^ y) &&& w) + 2 * hammingWeight n ((x &&& y) &&& w) =
    hammingWeight n (x &&& w) + hammingWeight n (y &&& w) := by
  have h1 : (x ^^^ y) &&& w = (x &&& w) ^^^ (y &&& w) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp [Nat.testBit_and, Nat.testBit_xor, Bool.and_xor_distrib_right]
  have h2 : (x &&& y) &&& w = (x &&& w) &&& (y &&& w) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases w.testBit i <;> rfl
  rw [h1, h2]
  exact hammingWeight_xor_add n (x &&& w) (y &&& w)

theorem dotF2_xor_left (n x y z : Nat) :
    negOnePow (dotF2 n (x ^^^ y) z) = negOnePow (dotF2 n x z) * negOnePow (dotF2 n y z) := by
  unfold dotF2
  have h := hammingWeight_and_xor_add n x y z
  rw [← negOnePow_add, ← h, negOnePow_add, negOnePow_two_mul, Int.mul_one]

theorem dotF2_xor_right (n x y z : Nat) :
    negOnePow (dotF2 n x (y ^^^ z)) = negOnePow (dotF2 n x y) * negOnePow (dotF2 n x z) := by
  unfold dotF2
  rw [Nat.and_comm x (y ^^^ z), Nat.and_comm x y, Nat.and_comm x z]
  exact dotF2_xor_left n y z x

theorem dotF2_zero_left (n y : Nat) : dotF2 n 0 y = 0 := by
  unfold dotF2
  simp only [Nat.zero_and]
  induction n with
  | zero => rfl
  | succ n ih => simp [hammingWeight, ih]

theorem dotF2_comm (n x y : Nat) : dotF2 n x y = dotF2 n y x := by
  unfold dotF2; rw [Nat.and_comm]

theorem xor_lt_pow2 {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    x ^^^ y < 2 ^ n := Nat.xor_lt_two_pow hx hy

theorem sumRangeInt_xor_shift (n a : Nat) (ha : a < 2 ^ n) (f : Nat → Int) :
    sumRangeInt (2 ^ n) (fun x => f (x ^^^ a)) = sumRangeInt (2 ^ n) f := by
  unfold sumRangeInt
  apply sumListInt_bij (List.range (2 ^ n)) (List.range (2 ^ n))
    (fun x => x ^^^ a) (fun x => x ^^^ a)
  · exact List.nodup_range
  · exact List.nodup_range
  · intro x hx
    exact List.mem_range.mpr (xor_lt_pow2 (List.mem_range.mp hx) ha)
  · intro y hy
    exact List.mem_range.mpr (xor_lt_pow2 (List.mem_range.mp hy) ha)
  · intro x _
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · intro y _
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · intro x _; rfl

/-- Exact Walsh–Hadamard orthogonality on `𝔽₂ⁿ`:
    `∑_{x < 2^n} (-1)^{⟨a, x⟩} = 2^n` if `a = 0`, else `0` (for `a < 2^n`). -/
theorem walsh_orthogonality (n a : Nat) (ha : a < 2 ^ n) :
    sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x)) =
    if a = 0 then ((2 ^ n : Nat) : Int) else 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [ite_true]
    have hc : ∀ x ∈ List.range (2 ^ n), negOnePow (dotF2 n 0 x) = 1 := by
      intro x _; rw [dotF2_zero_left]; rfl
    unfold sumRangeInt
    rw [sumListInt_congr hc, sumListInt_const, List.length_range]
    omega
  · simp only [ha0, ite_false]
    -- Since `a ≠ 0` and `a < 2^n`, there exists a bit `i < n` with `a.testBit i = true`.
    have hex : ∃ i < n, a.testBit i = true := by
      -- Proof by contradiction: if all bits `< n` are false, then `a = 0`.
      -- Constructively scan `List.range n` for the first bit `true`.
      let bits := (List.range n).filter (fun i => a.testBit i)
      match hbits : bits with
      | [] =>
        exfalso
        apply ha0
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.zero_testBit]
        by_cases hin : i < n
        · cases htb : a.testBit i with
          | false => rfl
          | true =>
            have hm : i ∈ bits := List.mem_filter.mpr ⟨List.mem_range.mpr hin, htb⟩
            rw [hbits] at hm; cases hm
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      | i :: _ =>
        have hm : i ∈ bits := by rw [hbits]; exact List.Mem.head _
        have hf := List.mem_filter.mp hm
        exact ⟨i, List.mem_range.mp hf.1, hf.2⟩
    rcases hex with ⟨i, hi, hbi⟩
    let e := 1 <<< i
    have he_lt : e < 2 ^ n := by
      dsimp [e]; rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) hi
    have hdot_e : dotF2 n a e = 1 := by
      unfold dotF2
      have hand : a &&& e = e := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [Nat.testBit_and, e, Nat.testBit_shiftLeft]
        by_cases hj : j = i
        · subst hj; simp [hbi]
        · have : (decide (i ≤ j) && Nat.testBit 1 (j - i)) = false := by
            by_cases hle : i ≤ j
            · have hpos : 0 < j - i := by omega
              have htb1 : Nat.testBit 1 (j - i) = false := by
                match hm : j - i with
                | 0 => omega
                | k + 1 =>
                  have hlt : 1 < 2 ^ (k + 1) := by
                    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
                    rw [Nat.pow_succ]; omega
                  exact Nat.testBit_lt_two_pow hlt
              simp [hle, htb1]
            · simp [hle]
          simp [this]
      rw [hand]
      -- `hammingWeight n (1 <<< i) = 1` for `i < n`
      have hhw : ∀ m k, k < m → hammingWeight m (1 <<< k) = 1 := by
        intro m
        induction m with
        | zero => intro k hk; omega
        | succ m ihm =>
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.shiftLeft_zero, hammingWeight]
            have hz : ∀ t, hammingWeight t 0 = 0 := by
              intro t; induction t with | zero => rfl | succ t ih => simp [hammingWeight, ih]
            simp [hz]
          | succ k =>
            simp only [hammingWeight]
            have hsh : 1 <<< (k + 1) = 2 * (1 <<< k) := by
              simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]
            rw [hsh]
            have hmod : (2 * (1 <<< k)) % 2 = 0 := by omega
            have hdiv : (2 * (1 <<< k)) / 2 = 1 <<< k := by omega
            rw [hmod, hdiv, Nat.zero_add]
            exact ihm k (by omega)
      exact hhw n i hi
    have hshift := sumRangeInt_xor_shift n e he_lt (fun x => negOnePow (dotF2 n a x))
    have hneg : sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a (x ^^^ e))) =
        -sumRangeInt (2 ^ n) (fun x => negOnePow (dotF2 n a x)) := by
      unfold sumRangeInt
      rw [← sumListInt_neg]
      apply sumListInt_congr
      intro x _
      rw [dotF2_xor_right, hdot_e]
      change negOnePow (dotF2 n a x) * (-1) = -negOnePow (dotF2 n a x)
      omega
    omega

end OmniFrontier.Core
