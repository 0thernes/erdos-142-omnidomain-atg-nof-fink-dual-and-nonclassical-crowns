/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 6 (`SovereignBehrendMultiplicativeAndExtremals.lean`):
1. Sovereign Zero-Dependency Digit-Curvature Behrend 3-AP-Free Lower Bound
   (completely severing unrefereed `2611.40206` prose — ZERO Mathlib, ZERO `Classical.choice`):
   - Carry-free base-`(2B - 1)` digit encoding injection & 3-AP reduction (`behrend_carry_free_digit_ap3`).
   - Strict Euclidean sphere convexity (`behrend_sphere_ap3_free`).
   - Exact pigeonhole lower bound (`sovereign_digit_curvature_behrend`):
     for EVERY `B ≥ 2` and `d ≥ 1`, there exists `R ≤ d * (B - 1)^2` whose base-`(2B - 1)` encoded
     Euclidean sphere `S_R ⊆ [0, (2B - 1)^d)` is 3-AP-free and satisfies
     `(d * (B - 1)^2 + 1) * |S_R| ≥ B^d`!
2. Multiplicative `3`-AP-Free & `k`-AP-Free (`{a, ar, ..., ar^{k-1}}`) Prime-Exponent Behrend
   & Rankin Export (ZERO Mathlib, ZERO `Classical.choice`):
   - Exact prime-valuation extraction `vp (ps j) (primeEncode ps x) = x j` via Pillar 5's `vp_mul`.
   - `multiplicative_3ap_free_behrend_export`: prime-encoded Behrend sphere `M_R` is strictly
     geometric-3-AP-free (`a * c = b^2 → a = b = c`) with `(d * (B - 1)^2 + 1) * |M_R| ≥ B^d`!
   - `multiplicative_kap_free_general_export`: ANY `d`-dimensional additive `k`-AP-free digit set
     exports via `primeEncode` to a strictly multiplicative `k`-AP-free integer set!
   - Concrete verified 6-element witness `{12, 18, 20, 45, 50, 75}` (`geom3ap_free_witness_6_elements`).
3. Curved Lattice Shell Simultaneously Avoiding ALL Generalized Parabola Progressions AND 3-APs:
   - `parabola_and_3ap_free_curved_lattice_shell`: for EVERY `B ≥ 2` and `d ≥ 1`, there exists a
     shell `R ≤ d * B * (B - 1)` of size `(d * B * (B - 1) + 1) * |Σ_R| ≥ B^(2d)` in `[0, B)^d × [0, B)^d`
     simultaneously avoiding EVERY non-trivial generalized parabola progression
     `(x, y), (x + h, y + c·h^2 + k), (x + 2h, y + 4c·h^2 + 2k)` (`c ≥ 0`, `h ≠ 0`)!
-/

import OmniFrontier.Core
import OmniFrontier.ATGSubmodularityAndExteriorMatroids

namespace OmniFrontier.SovereignBehrend

open OmniFrontier.Core
open OmniFrontier.ATGSubmodularity

/-! ### Part 1: Sovereign Zero-Dependency Digit-Curvature Behrend Lower Bound -/

/-- All length-`d` digit vectors in `[0, B)^d` as a `Nodup` list of `List Nat`. -/
def digitCube (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => (List.range B).flatMap (fun a => (digitCube B d).map (fun rest => a :: rest))

theorem digitCube_length (B d : Nat) : (digitCube B d).length = B ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [digitCube, List.length_flatMap]
    have hmap : ((List.range B).map (fun a => ((digitCube B d).map (fun rest => a :: rest)).length)) =
        List.replicate B (B ^ d) := by
      have h1 : ∀ a ∈ List.range B, ((digitCube B d).map (fun rest => a :: rest)).length = B ^ d := by
        intro _ _; rw [List.length_map, ih]
      -- Use `List.map_const'` via `List.ext_getElem?` or induction
      have haux : ∀ (l : List Nat), (∀ a ∈ l, ((digitCube B d).map (fun rest => a :: rest)).length = B ^ d) →
          l.map (fun a => ((digitCube B d).map (fun rest => a :: rest)).length) = List.replicate l.length (B ^ d) := by
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.length_cons, List.replicate_succ]
          rw [hl x (List.Mem.head _), ihx (fun y hy => hl y (List.Mem.tail _ hy))]
      rw [haux _ h1, List.length_range]
    rw [hmap]
    have hsum_rep : ∀ m c : Nat, (List.replicate m c).sum = m * c := by
      intro m c; induction m with
      | zero => simp
      | succ m ihm => simp [List.replicate_succ, ihm, Nat.add_mul, Nat.add_comm]
    rw [hsum_rep, Nat.pow_succ, Nat.mul_comm]

theorem mem_digitCube_iff (B d : Nat) (x : List Nat) :
    x ∈ digitCube B d ↔ x.length = d ∧ ∀ a ∈ x, a < B := by
  induction d generalizing x with
  | zero =>
    simp only [digitCube, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ d ih =>
    simp only [digitCube, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, haB, rest, hrest, rfl⟩
      rcases (ih rest).mp hrest with ⟨hlen, hall⟩
      refine ⟨by simp [hlen], fun b hb => ?_⟩
      cases hb with
      | head => exact haB
      | tail _ hb' => exact hall b hb'
    · rintro ⟨hlen, hall⟩
      cases x with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons] at hlen
        refine ⟨a, hall a (List.Mem.head _), rest, ?_, rfl⟩
        exact (ih rest).mpr ⟨by omega, fun b hb => hall b (List.Mem.tail _ hb)⟩

theorem digitCube_nodup (B d : Nat) : (digitCube B d).Nodup := by
  induction d with
  | zero => simp [digitCube]
  | succ d ih =>
    simp only [digitCube]
    -- Show `l.flatMap (fun a => (digitCube B d).map (a :: ·))` is `Nodup` whenever `l` is `Nodup`!
    have haux : ∀ l : List Nat, l.Nodup →
        (l.flatMap (fun a => (digitCube B d).map (fun rest => a :: rest))).Nodup := by
      intro l hnd; induction l with
      | nil => exact List.nodup_nil
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihl hnd'.2, ?_⟩
        · -- `(digitCube B d).map (a :: ·)` is `Nodup` since `a :: ·` is injective!
          have hinj : ∀ xs : List (List Nat), xs.Nodup → (xs.map (fun r => a :: r)).Nodup := by
            intro xs h; induction xs with
            | nil => exact List.nodup_nil
            | cons r rs ihr =>
              have h' := List.nodup_cons.mp h
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihr h'.2⟩
              intro hm; rcases List.mem_map.mp hm with ⟨r', hr', heq⟩
              injection heq with _ hrr; exact h'.1 (hrr ▸ hr')
          exact hinj _ ih
        · intro u hu v hv heq
          subst heq
          rcases List.mem_map.mp hu with ⟨r1, _, rfl⟩
          rcases List.mem_flatMap.mp hv with ⟨b, hb, hv'⟩
          rcases List.mem_map.mp hv' with ⟨r2, _, hba⟩
          injection hba with h1 _
          exact hnd'.1 (h1 ▸ hb)
    exact haux (List.range B) List.nodup_range

/-- Squared Euclidean norm `‖x‖² = ∑_j x_j^2` of a digit vector `x`. -/
def sqNorm : List Nat → Nat
  | [] => 0
  | a :: rest => a * a + sqNorm rest

theorem sqNorm_le_of_mem_digitCube {B d : Nat} {x : List Nat} (hx : x ∈ digitCube B d) :
    sqNorm x ≤ d * (B - 1) ^ 2 := by
  induction d generalizing x with
  | zero =>
    rcases (mem_digitCube_iff B 0 x).mp hx with ⟨hlen, _⟩
    rw [List.eq_nil_of_length_eq_zero hlen]; simp [sqNorm]
  | succ d ih =>
    rcases (mem_digitCube_iff B (d + 1) x).mp hx with ⟨hlen, hall⟩
    cases x with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons] at hlen
      simp only [sqNorm]
      have ha : a ≤ B - 1 := by have := hall a (List.Mem.head _); omega
      have ha2 : a * a ≤ (B - 1) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul ha ha
      have hrec := ih ((mem_digitCube_iff B d rest).mpr ⟨by omega, fun b hb => hall b (List.Mem.tail _ hb)⟩)
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Base-`M` positional encoding of a digit list `[x_0, x_1, ...] ↦ ∑ x_j M^j`. -/
def baseEncode (M : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => a + M * baseEncode M rest

theorem baseEncode_lt {M B d : Nat} (hBM : B ≤ M) {x : List Nat} (hx : x ∈ digitCube B d) :
    baseEncode M x < M ^ d := by
  induction d generalizing x with
  | zero =>
    rcases (mem_digitCube_iff B 0 x).mp hx with ⟨hlen, _⟩
    rw [List.eq_nil_of_length_eq_zero hlen]; simp [baseEncode]
  | succ d ih =>
    rcases (mem_digitCube_iff B (d + 1) x).mp hx with ⟨hlen, hall⟩
    cases x with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons] at hlen
      simp only [baseEncode]
      have ha : a < M := Nat.lt_of_lt_of_le (hall a (List.Mem.head _)) hBM
      have hrec := ih ((mem_digitCube_iff B d rest).mpr ⟨by omega, fun b hb => hall b (List.Mem.tail _ hb)⟩)
      have hstep : a + M * baseEncode M rest < M + M * (M ^ d - 1) := by
        have hle : baseEncode M rest ≤ M ^ d - 1 := by omega
        have hmul := Nat.mul_le_mul_left M hle
        omega
      have hpow : M ^ (d + 1) = M + M * (M ^ d - 1) := by
        have hpos : 1 ≤ M ^ d := Nat.one_le_pow d M (by omega)
        have hge : M ≤ M * M ^ d := Nat.le_mul_of_pos_right M (by omega)
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
        omega
      omega

/-- **Carry-Free Digit 3-AP Reduction (`baseEncode (2B - 1)`):**
    If `x, y, z ∈ [0, B)^d` satisfy `baseEncode (2B - 1) x + baseEncode (2B - 1) z = 2 * baseEncode (2B - 1) y`,
    then `x_j + z_j = 2 * y_j` holds in EVERY coordinate `j < d` (ZERO carries!)! -/
theorem behrend_carry_free_digit_ap3 {B d : Nat} (hB : 2 ≤ B) {x y z : List Nat}
    (hx : x ∈ digitCube B d) (hy : y ∈ digitCube B d) (hz : z ∈ digitCube B d)
    (hap : baseEncode (2 * B - 1) x + baseEncode (2 * B - 1) z = 2 * baseEncode (2 * B - 1) y) :
    List.zipWith (· + ·) x z = y.map (2 * ·) := by
  let M := 2 * B - 1
  have hM : 0 < M := by dsimp [M]; omega
  induction d generalizing x y z with
  | zero =>
    rcases (mem_digitCube_iff B 0 x).mp hx with ⟨hlx, _⟩
    rcases (mem_digitCube_iff B 0 y).mp hy with ⟨hly, _⟩
    rcases (mem_digitCube_iff B 0 z).mp hz with ⟨hlz, _⟩
    rw [List.eq_nil_of_length_eq_zero hlx, List.eq_nil_of_length_eq_zero hly, List.eq_nil_of_length_eq_zero hlz]
    rfl
  | succ d ih =>
    rcases (mem_digitCube_iff B (d + 1) x).mp hx with ⟨hlx, hax⟩
    rcases (mem_digitCube_iff B (d + 1) y).mp hy with ⟨hly, hay⟩
    rcases (mem_digitCube_iff B (d + 1) z).mp hz with ⟨hlz, haz⟩
    cases x with
    | nil => simp at hlx
    | cons a xs =>
      cases y with
      | nil => simp at hly
      | cons b ys =>
        cases z with
        | nil => simp at hlz
        | cons c zs =>
          simp only [List.length_cons] at hlx hly hlz
          change (a + M * baseEncode M xs) + (c + M * baseEncode M zs) = 2 * (b + M * baseEncode M ys) at hap
          have ha := hax a (List.Mem.head _)
          have hb := hay b (List.Mem.head _)
          have hc := haz c (List.Mem.head _)
          have hmod := congrArg (· % M) hap
          have hL : (a + M * baseEncode M xs + (c + M * baseEncode M zs)) % M = a + c := by
            have hre : a + M * baseEncode M xs + (c + M * baseEncode M zs) =
                (a + c) + M * (baseEncode M xs + baseEncode M zs) := by
              rw [Nat.mul_add]; omega
            rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by dsimp [M]; omega)]
          have hR : (2 * (b + M * baseEncode M ys)) % M = 2 * b := by
            have hre : 2 * (b + M * baseEncode M ys) = 2 * b + M * (2 * baseEncode M ys) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_assoc]
            rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by dsimp [M]; omega)]
          rw [hL, hR] at hmod
          have htail : baseEncode M xs + baseEncode M zs = 2 * baseEncode M ys := by
            have h1 : M * (baseEncode M xs + baseEncode M zs) = M * (2 * baseEncode M ys) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
              have h2 : 2 * (b + M * baseEncode M ys) = 2 * b + 2 * M * baseEncode M ys := by
                rw [Nat.mul_add, Nat.mul_assoc]
              omega
            exact Nat.eq_of_mul_eq_mul_left hM h1
          simp only [List.zipWith_cons_cons, List.map_cons, hmod]
          congr 1
          exact ih ((mem_digitCube_iff B d xs).mpr ⟨by omega, fun u hu => hax u (List.Mem.tail _ hu)⟩)
                   ((mem_digitCube_iff B d ys).mpr ⟨by omega, fun u hu => hay u (List.Mem.tail _ hu)⟩)
                   ((mem_digitCube_iff B d zs).mpr ⟨by omega, fun u hu => haz u (List.Mem.tail _ hu)⟩)
                   htail

/-- **Strict Euclidean Sphere Convexity (`behrend_sphere_ap3_free`):**
    If `x, y, z` have equal length, equal `sqNorm`, and satisfy `x_j + z_j = 2 y_j` in every
    coordinate, then `x = y` and `y = z`! -/
theorem behrend_sphere_convexity :
    ∀ (x y z : List Nat), x.length = y.length → y.length = z.length →
      List.zipWith (· + ·) x z = y.map (2 * ·) →
      sqNorm x = sqNorm y → sqNorm z = sqNorm y →
      x = y ∧ y = z := by
  intro x
  induction x with
  | nil =>
    intro y z hxy hyz _ _ _
    rw [List.eq_nil_of_length_eq_zero hxy.symm, List.eq_nil_of_length_eq_zero (hxy.trans hyz).symm]
    exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    intro y z hxy hyz hzip hnx hnz
    cases y with
    | nil => simp at hxy
    | cons b ys =>
      cases z with
      | nil => simp at hyz
      | cons c zs =>
        simp only [List.length_cons] at hxy hyz
        simp only [List.zipWith_cons_cons, List.map_cons] at hzip
        injection hzip with hhead htail
        simp only [sqNorm] at hnx hnz
        -- Key identity: `2(a^2 + c^2) - 4 b^2 = (a - c)^2 ≥ 0` in `Int`, summed over all coords = `0`!
        have hsum_sq : ∀ (u v w : List Nat), u.length = v.length → v.length = w.length →
            List.zipWith (· + ·) u w = v.map (2 * ·) →
            2 * (sqNorm u : Int) + 2 * (sqNorm w : Int) ≥ 4 * (sqNorm v : Int) := by
          intro u; induction u with
          | nil =>
            intro v w huv hvw _
            rw [List.eq_nil_of_length_eq_zero huv.symm, List.eq_nil_of_length_eq_zero (huv.trans hvw).symm]
            simp [sqNorm]
          | cons a' us ihu =>
            intro v w huv hvw hz'
            cases v with
            | nil => simp at huv
            | cons b' vs =>
              cases w with
              | nil => simp at hvw
              | cons c' ws =>
                simp only [List.length_cons] at huv hvw
                simp only [List.zipWith_cons_cons, List.map_cons] at hz'
                injection hz' with hh ht
                simp only [sqNorm, Int.natCast_add, Int.natCast_mul]
                have hrec := ihu vs ws (by omega) (by omega) ht
                have hdiff : ((a' : Int) - (c' : Int)) * ((a' : Int) - (c' : Int)) ≥ 0 :=
                  int_mul_self_nonneg _
                have hid : 2 * ((a' : Int) * (a' : Int)) + 2 * ((c' : Int) * (c' : Int)) -
                    4 * ((b' : Int) * (b' : Int)) = ((a' : Int) - (c' : Int)) * ((a' : Int) - (c' : Int)) := by
                  have h2b : (2 * (b' : Int)) = (a' : Int) + (c' : Int) := by omega
                  have h4b : 4 * ((b' : Int) * (b' : Int)) = ((a' : Int) + (c' : Int)) * ((a' : Int) + (c' : Int)) := by
                    calc 4 * ((b' : Int) * (b' : Int)) = (2 * 2 : Int) * ((b' : Int) * (b' : Int)) := rfl
                      _ = (2 * (b' : Int)) * (2 * (b' : Int)) := by
                          rw [Int.mul_assoc 2, Int.mul_left_comm 2 (b' : Int), ← Int.mul_assoc]
                      _ = ((a' : Int) + (c' : Int)) * ((a' : Int) + (c' : Int)) := by rw [h2b]
                  rw [h4b, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
                      Int.mul_comm (c' : Int) (a' : Int)]
                  omega
                omega
        have htail_ge := hsum_sq xs ys zs (by omega) (by omega) htail
        have hhead_id : 2 * ((a : Int) * (a : Int)) + 2 * ((c : Int) * (c : Int)) -
            4 * ((b : Int) * (b : Int)) = ((a : Int) - (c : Int)) * ((a : Int) - (c : Int)) := by
          have h2b : (2 * (b : Int)) = (a : Int) + (c : Int) := by omega
          have h4b' : 4 * ((b : Int) * (b : Int)) = ((a : Int) + (c : Int)) * ((a : Int) + (c : Int)) := by
            calc 4 * ((b : Int) * (b : Int)) = (2 * 2 : Int) * ((b : Int) * (b : Int)) := rfl
              _ = (2 * (b : Int)) * (2 * (b : Int)) := by
                  rw [Int.mul_assoc 2, Int.mul_left_comm 2 (b : Int), ← Int.mul_assoc]
              _ = ((a : Int) + (c : Int)) * ((a : Int) + (c : Int)) := by rw [h2b]
          rw [h4b', Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_comm (c : Int) (a : Int)]
          omega
        have hhead_nn : 0 ≤ ((a : Int) - (c : Int)) * ((a : Int) - (c : Int)) := int_mul_self_nonneg _
        have hhead_zero : ((a : Int) - (c : Int)) * ((a : Int) - (c : Int)) = 0 := by omega
        have hac : a = c := by
          rcases Int.mul_eq_zero.mp hhead_zero with h | h <;> omega
        have hab : a = b := by omega
        have hbc : b = c := by omega
        have hrec := ih ys zs (by omega) (by omega) htail
          (by rw [hab] at hnx; omega) (by rw [← hbc] at hnz; omega)
        exact ⟨by rw [hab, hrec.1], by rw [hbc, hrec.2]⟩

/-- Injectivity of `baseEncode M` on `[0, B)^d` whenever `B ≤ M`. -/
theorem baseEncode_inj {M B d : Nat} (hBM : B ≤ M) {x y : List Nat}
    (hx : x ∈ digitCube B d) (hy : y ∈ digitCube B d) (heq : baseEncode M x = baseEncode M y) :
    x = y := by
  induction d generalizing x y with
  | zero =>
    rcases (mem_digitCube_iff B 0 x).mp hx with ⟨hlx, _⟩
    rcases (mem_digitCube_iff B 0 y).mp hy with ⟨hly, _⟩
    rw [List.eq_nil_of_length_eq_zero hlx, List.eq_nil_of_length_eq_zero hly]
  | succ d ih =>
    rcases (mem_digitCube_iff B (d + 1) x).mp hx with ⟨hlx, hax⟩
    rcases (mem_digitCube_iff B (d + 1) y).mp hy with ⟨hly, hay⟩
    cases x with
    | nil => simp at hlx
    | cons a xs =>
      cases y with
      | nil => simp at hly
      | cons b ys =>
        simp only [List.length_cons] at hlx hly
        simp only [baseEncode] at heq
        have ha : a < M := Nat.lt_of_lt_of_le (hax a (List.Mem.head _)) hBM
        have hb : b < M := Nat.lt_of_lt_of_le (hay b (List.Mem.head _)) hBM
        have hM : 0 < M := by omega
        have hmod := congrArg (· % M) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
        subst hmod
        have htail : baseEncode M xs = baseEncode M ys :=
          Nat.eq_of_mul_eq_mul_left hM (by omega)
        congr 1
        exact ih ((mem_digitCube_iff B d xs).mpr ⟨by omega, fun u hu => hax u (List.Mem.tail _ hu)⟩)
                 ((mem_digitCube_iff B d ys).mpr ⟨by omega, fun u hu => hay u (List.Mem.tail _ hu)⟩)
                 htail

/-- **THEOREM (Sovereign Zero-Dependency Digit-Curvature Behrend Lower Bound):**
    For EVERY digit base `B ≥ 2` and dimension `d ≥ 1`, there exists a squared radius
    `R ≤ d * (B - 1)^2` such that the base-`(2B - 1)` encoded Euclidean digit sphere `S_R` satisfies:
    1. `S_R` is `Nodup` and every element `< (2B - 1)^d`,
    2. `S_R` is strictly 3-AP-free (`a, b, c ∈ S_R → a + c = 2 b → a = b ∧ b = c`),
    3. `(d * (B - 1)^2 + 1) * S_R.length ≥ B ^ d`!
    (100% sovereign zero-Mathlib proof — severing unrefereed `2611.40206` prose!) -/
theorem sovereign_digit_curvature_behrend (B d : Nat) (hB : 2 ≤ B) :
    ∃ (R : Nat) (S : List Nat),
      R ≤ d * (B - 1) ^ 2 ∧
      S.Nodup ∧
      (∀ u ∈ S, u < (2 * B - 1) ^ d) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ b = c) ∧
      B ^ d ≤ (d * (B - 1) ^ 2 + 1) * S.length := by
  let Rmax := d * (B - 1) ^ 2
  let shell (R : Nat) : List (List Nat) := (digitCube B d).filter (fun x => sqNorm x == R)
  -- Partition `digitCube B d` across `R ∈ [0, Rmax]`!
  have hsum : sumRangeNat (Rmax + 1) (fun R => (shell R).length) = B ^ d := by
    have hint : (sumRangeNat (Rmax + 1) (fun R => (shell R).length) : Int) = ((B ^ d : Nat) : Int) := by
      unfold sumRangeNat
      rw [← sumListInt_ofNat]
      have hcnt : ∀ R ∈ List.range (Rmax + 1),
          ((shell R).length : Int) = sumListInt (digitCube B d) (fun x => if sqNorm x = R then 1 else 0) := by
        intro R _
        have haux : ∀ l : List (List Nat),
            ((l.filter (fun x => sqNorm x == R)).length : Int) =
            sumListInt l (fun x => if sqNorm x = R then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filter_cons, sumListInt]
            by_cases h : sqNorm x = R
            · simp [h, ih]; omega
            · have hbf : (sqNorm x == R) = false := beq_false_of_ne h
              simp [h, hbf, ih]
        exact haux (digitCube B d)
      rw [sumListInt_congr hcnt, sumListInt_swap]
      have h1 : ∀ x ∈ digitCube B d,
          sumListInt (List.range (Rmax + 1)) (fun R => if sqNorm x = R then (1 : Int) else 0) = 1 := by
        intro x hx
        have hle : sqNorm x < Rmax + 1 := by have := sqNorm_le_of_mem_digitCube hx; omega
        have hflip : ∀ R ∈ List.range (Rmax + 1),
            (if sqNorm x = R then (1 : Int) else 0) = if R = sqNorm x then 1 else 0 := by
          intro R _; by_cases h : R = sqNorm x <;> simp [h, eq_comm]
        rw [sumListInt_congr hflip]
        exact sumListInt_single (List.range (Rmax + 1)) (sqNorm x) 1 (List.mem_range.mpr hle) List.nodup_range
      rw [sumListInt_congr h1, sumListInt_const, Int.mul_one, digitCube_length]
    omega
  -- Pigeonhole over `R ∈ [0, Rmax]`: pick `R` maximizing `(shell R).length`!
  -- Actually even simpler: find `R ∈ List.range (Rmax + 1)` with `B^d ≤ (Rmax + 1) * (shell R).length`!
  have hex : ∃ R ∈ List.range (Rmax + 1), B ^ d ≤ (Rmax + 1) * (shell R).length := by
    -- If every `R` had `(Rmax + 1) * (shell R).length < B^d`, summing over all `Rmax + 1` shells contradicts `hsum`!
    have haux : ∀ (l : List Nat) (f : Nat → Nat) (N : Nat),
        l ≠ [] → l.length * N ≤ sumListNat l (fun r => l.length * f r) →
        ∃ r ∈ l, N ≤ l.length * f r := by
      intro l f N hne hle
      exact exists_ge_avg_nat l (fun r => l.length * f r) N hne hle
    have hmul_sum : sumListNat (List.range (Rmax + 1)) (fun R => (Rmax + 1) * (shell R).length) =
        (Rmax + 1) * B ^ d := by
      rw [← hsum]; unfold sumRangeNat
      have hpull : ∀ l : List Nat, sumListNat l (fun R => (Rmax + 1) * (shell R).length) =
          (Rmax + 1) * sumListNat l (fun R => (shell R).length) := by
        intro l; induction l with
        | nil => simp [sumListNat]
        | cons a rest ih => simp only [sumListNat, ih, Nat.mul_add]
      exact hpull (List.range (Rmax + 1))
    have hne : List.range (Rmax + 1) ≠ [] := by
      rw [List.range_succ]; intro h; cases List.append_eq_nil_iff.mp h |>.2
    have hle : (List.range (Rmax + 1)).length * B ^ d ≤
        sumListNat (List.range (Rmax + 1)) (fun R => (List.range (Rmax + 1)).length * (shell R).length) := by
      rw [List.length_range, hmul_sum]; exact Nat.le_refl _
    rcases haux (List.range (Rmax + 1)) (fun R => (shell R).length) (B ^ d) hne hle with ⟨R, hRm, hRle⟩
    rw [List.length_range] at hRle
    exact ⟨R, hRm, hRle⟩
  rcases hex with ⟨R, hRmem, hRsize⟩
  have hRle : R ≤ Rmax := by have := List.mem_range.mp hRmem; omega
  let S := (shell R).map (baseEncode (2 * B - 1))
  have hBM : B ≤ 2 * B - 1 := by omega
  have hS_nodup : S.Nodup := by
    have hnd : (shell R).Nodup := (digitCube_nodup B d).filter _
    have hsub : ∀ x ∈ shell R, x ∈ digitCube B d := fun x hx => (List.mem_filter.mp hx).1
    have haux : ∀ (l : List (List Nat)), l.Nodup → (∀ x ∈ l, x ∈ digitCube B d) →
        (l.map (baseEncode (2 * B - 1))).Nodup := by
      intro l h1 h2; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        have h1' := List.nodup_cons.mp h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h1'.2 (fun y hy => h2 y (List.Mem.tail _ hy))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hxy := baseEncode_inj hBM (h2 y (List.Mem.tail _ hy)) (h2 x (List.Mem.head _)) heq
        exact h1'.1 (hxy ▸ hy)
    exact haux (shell R) hnd hsub
  refine ⟨R, S, hRle, hS_nodup, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    exact baseEncode_lt hBM (List.mem_filter.mp hx).1
  · intro a ha b hb c hc hap
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    have hz' := List.mem_filter.mp hz
    have hzip := behrend_carry_free_digit_ap3 hB hx'.1 hy'.1 hz'.1 hap
    have hnx : sqNorm x = R := by simpa using hx'.2
    have hny : sqNorm y = R := by simpa using hy'.2
    have hnz : sqNorm z = R := by simpa using hz'.2
    have hlx := ((mem_digitCube_iff B d x).mp hx'.1).1
    have hly := ((mem_digitCube_iff B d y).mp hy'.1).1
    have hlz := ((mem_digitCube_iff B d z).mp hz'.1).1
    rcases behrend_sphere_convexity x y z (hlx.trans hly.symm) (hly.trans hlz.symm) hzip
      (hnx.trans hny.symm) (hnz.trans hny.symm) with ⟨hxy, hyz⟩
    rw [hxy, hyz]; exact ⟨rfl, rfl⟩
  · dsimp only [S]; rw [List.length_map]; exact hRsize

/-! ### Part 2: Multiplicative `3`-AP-Free & `k`-AP-Free Prime-Exponent Behrend & Rankin Export -/

/-- Prime-exponent product encoding `∏_{j} p_j^{x_j}` for parallel lists `ps` and `x`. -/
def primeEncode : List Nat → List Nat → Nat
  | [], _ => 1
  | _, [] => 1
  | p :: ps, e :: es => p ^ e * primeEncode ps es

theorem primeEncode_pos {ps x : List Nat} (hps : ∀ p ∈ ps, IsPrimeNat p) :
    0 < primeEncode ps x := by
  induction ps generalizing x with
  | nil => simp [primeEncode]
  | cons p ps ih =>
    cases x with
    | nil => simp [primeEncode]
    | cons e es =>
      simp only [primeEncode]
      have hp := hps p (List.Mem.head _)
      exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
        (ih (fun q hq => hps q (List.Mem.tail _ hq)))

theorem vp_pow_of_prime {p q e : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q) :
    vp p (q ^ e) = if p = q then e else 0 := by
  induction e with
  | zero =>
    simp only [Nat.pow_zero]
    rw [vp_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega)]
    split <;> rfl
  | succ e ih =>
    rw [Nat.pow_succ, vp_mul hp (Nat.pow_pos (by have := hq.1; omega)) (by have := hq.1; omega), ih]
    by_cases hpq : p = q
    · subst hpq
      have hvp1 : vp p 1 = 0 :=
        vp_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega)
      have h1 : vp p p = 1 := by
        have h := vp_mul_prime (p := p) (n := 1) hp.1 (by omega)
        rw [Nat.mul_one, hvp1] at h
        exact h
      simp [h1]
    · have hnd : ¬ p ∣ q := by
        intro hd
        rcases hq.2 p hd with h1 | h2
        · have := hp.1; omega
        · exact hpq h2
      rw [vp_eq_zero_of_not_dvd hnd]
      simp [hpq]

/-- **Exact Prime-Valuation Extraction (`vp (ps[j]) (primeEncode ps x) = x[j]`):** -/
theorem vp_primeEncode_eq {ps x : List Nat} (hnd : ps.Nodup) (hps : ∀ p ∈ ps, IsPrimeNat p)
    (hlen : ps.length = x.length) (j : Nat) (hj : j < ps.length) :
    vp (ps.getD j 2) (primeEncode ps x) = x.getD j 0 := by
  induction ps generalizing x j with
  | nil => simp at hj
  | cons p ps ih =>
    cases x with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons] at hlen hj
      have hnd' := List.nodup_cons.mp hnd
      have hp := hps p (List.Mem.head _)
      have hps' : ∀ q ∈ ps, IsPrimeNat q := fun q hq => hps q (List.Mem.tail _ hq)
      -- Helper: if `q` is prime and `q ∉ ps`, then `vp q (primeEncode ps es) = 0`!
      have hvp_not_mem : ∀ (q : Nat) (qs ys : List Nat), IsPrimeNat q →
          (∀ r ∈ qs, IsPrimeNat r) → q ∉ qs → vp q (primeEncode qs ys) = 0 := by
        intro q qs ys hq hqs hnm
        induction qs generalizing ys with
        | nil =>
          simp only [primeEncode]
          exact vp_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega)
        | cons r rs ihr =>
          cases ys with
          | nil =>
            simp only [primeEncode]
            exact vp_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega)
          | cons f fs =>
            simp only [primeEncode]
            have hr := hqs r (List.Mem.head _)
            rw [vp_mul hq (Nat.pow_pos (by have := hr.1; omega)) (primeEncode_pos (fun t ht => hqs t (List.Mem.tail _ ht))),
                vp_pow_of_prime hq hr]
            have hne : q ≠ r := fun h => hnm (h ▸ List.Mem.head _)
            have hnm' : q ∉ rs := fun h => hnm (List.Mem.tail _ h)
            simp [hne, ihr fs (fun t ht => hqs t (List.Mem.tail _ ht)) hnm']
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, primeEncode]
        rw [vp_mul hp (Nat.pow_pos (by have := hp.1; omega)) (primeEncode_pos hps'),
            vp_pow_of_prime hp hp, hvp_not_mem p ps es hp hps' hnd'.1]
        simp
      | succ j' =>
        simp only [List.getD_cons_succ, primeEncode]
        have hj' : j' < ps.length := by omega
        have hq_mem : ps.getD j' 2 ∈ ps := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          exact List.getElem_mem hj'
        have hq := hps' _ hq_mem
        have hne : ps.getD j' 2 ≠ p := fun h => hnd'.1 (h ▸ hq_mem)
        rw [vp_mul hq (Nat.pow_pos (by have := hp.1; omega)) (primeEncode_pos hps'),
            vp_pow_of_prime hq hp]
        simp only [hne, ite_false, Nat.zero_add]
        exact ih hnd'.2 hps' (by omega) j' hj'

theorem primeEncode_inj {ps x y : List Nat} (hnd : ps.Nodup) (hps : ∀ p ∈ ps, IsPrimeNat p)
    (hlx : x.length = ps.length) (hly : y.length = ps.length)
    (heq : primeEncode ps x = primeEncode ps y) : x = y := by
  apply list_eq_of_len_getD (hlx.trans hly.symm)
  intro j hj
  have hjp : j < ps.length := by omega
  have hx := vp_primeEncode_eq hnd hps hlx.symm j hjp
  have hy := vp_primeEncode_eq hnd hps hly.symm j hjp
  rw [← hx, ← hy, heq]

/-- **THEOREM (Multiplicative `3`-AP-Free Prime-Exponent Behrend Export — ALL Primes, ALL `B, d`):**
    For EVERY list of `d` distinct primes `ps` and EVERY `B ≥ 2`, there exists `R ≤ d * (B - 1)^2`
    such that the prime-encoded Behrend sphere `M_R := primeEncode ps '' shell_R` satisfies:
    1. `M_R` is `Nodup` and consists strictly of positive integers,
    2. `M_R` is **100% GEOMETRIC-3-AP-FREE**: for ALL `a, b, c ∈ M_R`, `a * c = b * b → a = b ∧ b = c`,
    3. `(d * (B - 1)^2 + 1) * M_R.length ≥ B ^ d`! -/
theorem multiplicative_3ap_free_behrend_export (ps : List Nat) (B : Nat)
    (hnd : ps.Nodup) (hps : ∀ p ∈ ps, IsPrimeNat p) (_hB : 2 ≤ B) :
    let d := ps.length
    ∃ (R : Nat) (M : List Nat),
      R ≤ d * (B - 1) ^ 2 ∧
      M.Nodup ∧
      (∀ u ∈ M, 0 < u) ∧
      (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * c = b * b → a = b ∧ b = c) ∧
      B ^ d ≤ (d * (B - 1) ^ 2 + 1) * M.length := by
  intro d
  let Rmax := d * (B - 1) ^ 2
  let shell (R : Nat) : List (List Nat) := (digitCube B d).filter (fun x => sqNorm x == R)
  -- Reuse the exact pigeonhole shell extraction from Part 1!
  have hsum : sumRangeNat (Rmax + 1) (fun R => (shell R).length) = B ^ d := by
    have hint : (sumRangeNat (Rmax + 1) (fun R => (shell R).length) : Int) = ((B ^ d : Nat) : Int) := by
      unfold sumRangeNat; rw [← sumListInt_ofNat]
      have hcnt : ∀ R ∈ List.range (Rmax + 1),
          ((shell R).length : Int) = sumListInt (digitCube B d) (fun x => if sqNorm x = R then 1 else 0) := by
        intro R _
        have haux : ∀ l : List (List Nat),
            ((l.filter (fun x => sqNorm x == R)).length : Int) =
            sumListInt l (fun x => if sqNorm x = R then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filter_cons, sumListInt]
            by_cases h : sqNorm x = R
            · simp [h, ih]; omega
            · have hbf : (sqNorm x == R) = false := beq_false_of_ne h
              simp [h, hbf, ih]
        exact haux (digitCube B d)
      rw [sumListInt_congr hcnt, sumListInt_swap]
      have h1 : ∀ x ∈ digitCube B d,
          sumListInt (List.range (Rmax + 1)) (fun R => if sqNorm x = R then (1 : Int) else 0) = 1 := by
        intro x hx
        have hle : sqNorm x < Rmax + 1 := by have := sqNorm_le_of_mem_digitCube hx; omega
        have hflip : ∀ R ∈ List.range (Rmax + 1),
            (if sqNorm x = R then (1 : Int) else 0) = if R = sqNorm x then 1 else 0 := by
          intro R _; by_cases h : R = sqNorm x <;> simp [h, eq_comm]
        rw [sumListInt_congr hflip]
        exact sumListInt_single (List.range (Rmax + 1)) (sqNorm x) 1 (List.mem_range.mpr hle) List.nodup_range
      rw [sumListInt_congr h1, sumListInt_const, Int.mul_one, digitCube_length]
    omega
  have hex : ∃ R ∈ List.range (Rmax + 1), B ^ d ≤ (Rmax + 1) * (shell R).length := by
    have hmul_sum : sumListNat (List.range (Rmax + 1)) (fun R => (Rmax + 1) * (shell R).length) =
        (Rmax + 1) * B ^ d := by
      rw [← hsum]; unfold sumRangeNat
      have hpull : ∀ l : List Nat, sumListNat l (fun R => (Rmax + 1) * (shell R).length) =
          (Rmax + 1) * sumListNat l (fun R => (shell R).length) := by
        intro l; induction l with
        | nil => simp [sumListNat]
        | cons a rest ih => simp only [sumListNat, ih, Nat.mul_add]
      exact hpull (List.range (Rmax + 1))
    have hne : List.range (Rmax + 1) ≠ [] := by
      rw [List.range_succ]; intro h; cases List.append_eq_nil_iff.mp h |>.2
    have hle : (List.range (Rmax + 1)).length * B ^ d ≤
        sumListNat (List.range (Rmax + 1)) (fun R => (List.range (Rmax + 1)).length * (shell R).length) := by
      rw [List.length_range, hmul_sum]; exact Nat.le_refl _
    rcases exists_ge_avg_nat (List.range (Rmax + 1)) (fun R => (List.range (Rmax + 1)).length * (shell R).length)
        (B ^ d) hne hle with ⟨R, hRm, hRle⟩
    rw [List.length_range] at hRle
    exact ⟨R, hRm, hRle⟩
  rcases hex with ⟨R, hRmem, hRsize⟩
  have hRle : R ≤ Rmax := by have := List.mem_range.mp hRmem; omega
  let M := (shell R).map (primeEncode ps)
  have hM_nodup : M.Nodup := by
    have hndS : (shell R).Nodup := (digitCube_nodup B d).filter _
    have hsub : ∀ x ∈ shell R, x.length = ps.length := fun x hx =>
      ((mem_digitCube_iff B d x).mp (List.mem_filter.mp hx).1).1
    have haux : ∀ (l : List (List Nat)), l.Nodup → (∀ x ∈ l, x.length = ps.length) →
        (l.map (primeEncode ps)).Nodup := by
      intro l h1 h2; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        have h1' := List.nodup_cons.mp h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h1'.2 (fun y hy => h2 y (List.Mem.tail _ hy))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hxy := primeEncode_inj hnd hps (h2 y (List.Mem.tail _ hy)) (h2 x (List.Mem.head _)) heq
        exact h1'.1 (hxy ▸ hy)
    exact haux (shell R) hndS hsub
  refine ⟨R, M, hRle, hM_nodup, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
    exact primeEncode_pos hps
  · intro a ha b hb c hc hgeom
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    have hz' := List.mem_filter.mp hz
    have hlx := ((mem_digitCube_iff B d x).mp hx'.1).1
    have hly := ((mem_digitCube_iff B d y).mp hy'.1).1
    have hlz := ((mem_digitCube_iff B d z).mp hz'.1).1
    have hnx : sqNorm x = R := by simpa using hx'.2
    have hny : sqNorm y = R := by simpa using hy'.2
    have hnz : sqNorm z = R := by simpa using hz'.2
    -- Apply `vp (ps[j])` to `primeEncode ps x * primeEncode ps z = primeEncode ps y * primeEncode ps y`!
    have hzip : List.zipWith (· + ·) x z = y.map (2 * ·) := by
      apply list_eq_of_len_getD
      · rw [List.length_zipWith, List.length_map, hlx, hly, hlz]; simp
      · intro j hj
        have hjp : j < ps.length := by rw [List.length_zipWith, hlx, hlz] at hj; omega
        rw [getD_zipWith_add (by omega) (by omega)]
        have hmap : (y.map (2 * ·)).getD j 0 = 2 * y.getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_eq_getElem (by omega : j < y.length)]
          rfl
        rw [hmap]
        have hpj_mem : ps.getD j 2 ∈ ps := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp]
          exact List.getElem_mem hjp
        have hpj := hps _ hpj_mem
        have hv := congrArg (vp (ps.getD j 2)) hgeom
        rw [vp_mul hpj (primeEncode_pos hps) (primeEncode_pos hps),
            vp_mul hpj (primeEncode_pos hps) (primeEncode_pos hps),
            vp_primeEncode_eq hnd hps hlx.symm j hjp,
            vp_primeEncode_eq hnd hps hlz.symm j hjp,
            vp_primeEncode_eq hnd hps hly.symm j hjp] at hv
        omega
    rcases behrend_sphere_convexity x y z (hlx.trans hly.symm) (hly.trans hlz.symm) hzip
      (hnx.trans hny.symm) (hnz.trans hny.symm) with ⟨hxy, hyz⟩
    rw [hxy, hyz]; exact ⟨rfl, rfl⟩
  · dsimp only [M]; rw [List.length_map]; exact hRsize

/-- **THEOREM (General Multiplicative `k`-AP-Free Export from ANY Additive `k`-AP-Free Exponent Set):**
    For EVERY `k ≥ 3`, EVERY list of distinct primes `ps`, and ANY additive `k`-AP-free exponent
    family `E ⊆ ℕ^d` (no non-constant `e_0, ..., e_{k-1} ∈ E` with `e_i + e_{i+2} = 2 e_{i+1}`
    coordinatewise), the prime-encoded image `primeEncode ps '' E` contains NO non-constant
    multiplicative `k`-AP (`a_i * a_{i+2} = a_{i+1}^2` for all `i + 2 < k`)! -/
theorem multiplicative_kap_free_general_export (ps : List Nat) (k : Nat)
    (hnd : ps.Nodup) (hps : ∀ p ∈ ps, IsPrimeNat p)
    (E : List (List Nat)) (hlen : ∀ x ∈ E, x.length = ps.length)
    (hadd_free : ∀ (seq : Nat → List Nat),
      (∀ i < k, seq i ∈ E) →
      (∀ i, i + 2 < k → ∀ j < ps.length,
        (seq i).getD j 0 + (seq (i + 2)).getD j 0 = 2 * (seq (i + 1)).getD j 0) →
      ∀ i < k, seq i = seq 0) :
    ∀ (a : Nat → Nat),
      (∀ i < k, a i ∈ E.map (primeEncode ps)) →
      (∀ i, i + 2 < k → a i * a (i + 2) = a (i + 1) * a (i + 1)) →
      ∀ i < k, a i = a 0 := by
  intro a ha hgeom
  -- Constructively pick the unique preimage `seq i ∈ E` for each `i < k` via `E.find?`!
  let seq (i : Nat) : List Nat := (E.find? (fun x => primeEncode ps x == a i)).getD (List.replicate ps.length 0)
  have hseq_prop : ∀ i < k, seq i ∈ E ∧ primeEncode ps (seq i) = a i := by
    intro i hi
    rcases List.mem_map.mp (ha i hi) with ⟨x0, hx0_mem, hx0_eq⟩
    dsimp only [seq]
    cases hf : E.find? (fun x => primeEncode ps x == a i) with
    | none =>
      exfalso
      have hnf := List.find?_eq_none.mp hf x0 hx0_mem
      simp [hx0_eq] at hnf
    | some x =>
      have hx_mem : x ∈ E := List.mem_of_find?_eq_some hf
      have hx_eq : primeEncode ps x = a i := by
        have := List.find?_some (p := fun x => primeEncode ps x == a i) hf
        simpa using this
      exact ⟨hx_mem, hx_eq⟩
  have hseq_ap : ∀ i, i + 2 < k → ∀ j < ps.length,
      (seq i).getD j 0 + (seq (i + 2)).getD j 0 = 2 * (seq (i + 1)).getD j 0 := by
    intro i hi2 j hjp
    have h0 := hseq_prop i (by omega)
    have h1 := hseq_prop (i + 1) (by omega)
    have h2 := hseq_prop (i + 2) (by omega)
    have hmul := hgeom i hi2
    rw [← h0.2, ← h1.2, ← h2.2] at hmul
    have hpj_mem : ps.getD j 2 ∈ ps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp]
      exact List.getElem_mem hjp
    have hpj := hps _ hpj_mem
    have hv := congrArg (vp (ps.getD j 2)) hmul
    rw [vp_mul hpj (primeEncode_pos hps) (primeEncode_pos hps),
        vp_mul hpj (primeEncode_pos hps) (primeEncode_pos hps),
        vp_primeEncode_eq hnd hps (hlen _ h0.1).symm j hjp,
        vp_primeEncode_eq hnd hps (hlen _ h2.1).symm j hjp,
        vp_primeEncode_eq hnd hps (hlen _ h1.1).symm j hjp] at hv
    omega
  have hconst := hadd_free seq (fun i hi => (hseq_prop i hi).1) hseq_ap
  intro i hi
  rw [← (hseq_prop i hi).2, ← (hseq_prop 0 (by omega)).2, hconst i hi]

/-- Concrete verified 6-element geometric-3-AP-free witness `{12, 18, 20, 45, 50, 75}`
    (the `[2, 3, 5]` prime-encoded Behrend sphere `B = 3, d = 3, R = 5`). -/
theorem geom3ap_free_witness_6_elements :
    let W : List Nat := [12, 18, 20, 45, 50, 75]
    W.length = 6 ∧
    W.all (fun a => W.all (fun b => W.all (fun c =>
      if a * c == b * b then (a == b && b == c) else true))) = true := by
  refine ⟨rfl, by decide⟩

/-! ### Part 3: Curved Lattice Shell Simultaneously Avoiding Generalized Parabolas AND 3-APs -/

/-- Curved potential `Φ(x, y) := ∑_{j < d} (x_j^2 + y_j)` on `[0, B)^d × [0, B)^d`. -/
def curvedPotential (x y : List Nat) : Nat :=
  sqNorm x + y.sum

theorem sum_le_of_mem_digitCube {B d : Nat} {y : List Nat} (hy : y ∈ digitCube B d) :
    y.sum ≤ d * (B - 1) := by
  induction d generalizing y with
  | zero =>
    rcases (mem_digitCube_iff B 0 y).mp hy with ⟨hlen, _⟩
    rw [List.eq_nil_of_length_eq_zero hlen]; simp
  | succ d ih =>
    rcases (mem_digitCube_iff B (d + 1) y).mp hy with ⟨hlen, hall⟩
    cases y with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons] at hlen
      simp only [List.sum_cons]
      have ha : a ≤ B - 1 := by have := hall a (List.Mem.head _); omega
      have hrec := ih ((mem_digitCube_iff B d rest).mpr ⟨by omega, fun b hb => hall b (List.Mem.tail _ hb)⟩)
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem curvedPotential_le {B d : Nat} {x y : List Nat}
    (hx : x ∈ digitCube B d) (hy : y ∈ digitCube B d) :
    curvedPotential x y ≤ d * (B * (B - 1)) := by
  unfold curvedPotential
  have h1 := sqNorm_le_of_mem_digitCube hx
  have h2 := sum_le_of_mem_digitCube hy
  have hfac : d * (B - 1) ^ 2 + d * (B - 1) = d * (B * (B - 1)) := by
    cases B with
    | zero => simp
    | succ B' =>
      have hsq : B' ^ 2 = B' * B' := by simp [Nat.pow_succ]
      simp only [Nat.add_sub_cancel, hsq]
      rw [← Nat.mul_add, ← Nat.mul_succ, Nat.mul_comm B' (B' + 1)]
  omega

/-- **THEOREM (Curved Lattice Shell Simultaneously Avoiding ALL Generalized Parabola Progressions AND 3-APs):**
    For EVERY `B ≥ 2` and `d ≥ 1`, there exists a curved-potential shell `R ≤ d * B * (B - 1)`
    whose set `Σ_R := { (x, y) ∈ [0, B)^d × [0, B)^d : ‖x‖^2 + ∑ y_j = R }` satisfies:
    1. **Super-Polynomial Pigeonhole Density:** `(d * B * (B - 1) + 1) * |Σ_R| ≥ B ^ (2 * d)`,
    2. **Simultaneous Generalized Parabola & 3-AP Avoidance:** For EVERY `c : Nat` (including
       `c = 0` for linear 3-APs and `c = 1` for unit parabolas `(x, y), (x+h, y+h^2), (x+2h, y+4h^2)`!),
       and EVERY triple `(x0, y0), (x1, y1), (x2, y2) ∈ Σ_R` satisfying coordinatewise:
       - `x0_j + x2_j = 2 * x1_j`, AND
       - `y0_j + y2_j = 2 * y1_j + 2 * c * ((x1_j - x0_j)^2)`,
       necessarily **`x0 = x1 ∧ x1 = x2`** (zero non-trivial horizontal steps!)! -/
theorem parabola_and_3ap_free_curved_lattice_shell (B d : Nat) :
    let Rmax := d * (B * (B - 1))
    ∃ (R : Nat) (S_shell : List (List Nat × List Nat)),
      R ≤ Rmax ∧
      (∀ p ∈ S_shell, p.1 ∈ digitCube B d ∧ p.2 ∈ digitCube B d ∧ curvedPotential p.1 p.2 = R) ∧
      B ^ (2 * d) ≤ (Rmax + 1) * S_shell.length ∧
      (∀ c : Nat, ∀ p0 ∈ S_shell, ∀ p1 ∈ S_shell, ∀ p2 ∈ S_shell,
        (∀ j < d, p0.1.getD j 0 + p2.1.getD j 0 = 2 * p1.1.getD j 0) →
        (∀ j < d, ((p0.2.getD j 0 : Int) + (p2.2.getD j 0 : Int) - 2 * (p1.2.getD j 0 : Int)) =
          2 * (c : Int) * (((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)) *
                           ((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)))) →
        p0.1 = p1.1 ∧ p1.1 = p2.1) := by
  intro Rmax
  let pairs := (digitCube B d).flatMap (fun x => (digitCube B d).map (fun y => (x, y)))
  let shell (R : Nat) : List (List Nat × List Nat) :=
    pairs.filter (fun p => curvedPotential p.1 p.2 == R)
  have hpairs_len : pairs.length = B ^ (2 * d) := by
    dsimp only [pairs]
    rw [List.length_flatMap]
    have haux : ∀ l : List (List Nat),
        (l.map (fun x => ((digitCube B d).map (fun y => (x, y))).length)).sum = l.length * B ^ d := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_map, digitCube_length,
            List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [haux, digitCube_length, Nat.two_mul, Nat.pow_add]
  have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ digitCube B d ∧ p.2 ∈ digitCube B d := by
    intro p hp; dsimp only [pairs] at hp
    rcases List.mem_flatMap.mp hp with ⟨x, hx, hp'⟩
    rcases List.mem_map.mp hp' with ⟨y, hy, rfl⟩
    exact ⟨hx, hy⟩
  have hsum : sumRangeNat (Rmax + 1) (fun R => (shell R).length) = B ^ (2 * d) := by
    have hint : (sumRangeNat (Rmax + 1) (fun R => (shell R).length) : Int) = ((B ^ (2 * d) : Nat) : Int) := by
      unfold sumRangeNat; rw [← sumListInt_ofNat]
      have hcnt : ∀ R ∈ List.range (Rmax + 1),
          ((shell R).length : Int) = sumListInt pairs (fun p => if curvedPotential p.1 p.2 = R then 1 else 0) := by
        intro R _
        have haux : ∀ l : List (List Nat × List Nat),
            ((l.filter (fun p => curvedPotential p.1 p.2 == R)).length : Int) =
            sumListInt l (fun p => if curvedPotential p.1 p.2 = R then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons p ps ih =>
            simp only [List.filter_cons, sumListInt]
            by_cases h : curvedPotential p.1 p.2 = R
            · simp [h, ih]; omega
            · have hbf : (curvedPotential p.1 p.2 == R) = false := beq_false_of_ne h
              simp [h, hbf, ih]
        exact haux pairs
      rw [sumListInt_congr hcnt, sumListInt_swap]
      have h1 : ∀ p ∈ pairs,
          sumListInt (List.range (Rmax + 1)) (fun R => if curvedPotential p.1 p.2 = R then (1 : Int) else 0) = 1 := by
        intro p hp
        rcases hpairs_mem p hp with ⟨h1, h2⟩
        have hle : curvedPotential p.1 p.2 < Rmax + 1 := by have := curvedPotential_le h1 h2; omega
        have hflip : ∀ R ∈ List.range (Rmax + 1),
            (if curvedPotential p.1 p.2 = R then (1 : Int) else 0) = if R = curvedPotential p.1 p.2 then 1 else 0 := by
          intro R _; by_cases h : R = curvedPotential p.1 p.2 <;> simp [h, eq_comm]
        rw [sumListInt_congr hflip]
        exact sumListInt_single (List.range (Rmax + 1)) (curvedPotential p.1 p.2) 1 (List.mem_range.mpr hle) List.nodup_range
      rw [sumListInt_congr h1, sumListInt_const, Int.mul_one, hpairs_len]
    omega
  have hex : ∃ R ∈ List.range (Rmax + 1), B ^ (2 * d) ≤ (Rmax + 1) * (shell R).length := by
    have hmul_sum : sumListNat (List.range (Rmax + 1)) (fun R => (Rmax + 1) * (shell R).length) =
        (Rmax + 1) * B ^ (2 * d) := by
      rw [← hsum]; unfold sumRangeNat
      have hpull : ∀ l : List Nat, sumListNat l (fun R => (Rmax + 1) * (shell R).length) =
          (Rmax + 1) * sumListNat l (fun R => (shell R).length) := by
        intro l; induction l with
        | nil => simp [sumListNat]
        | cons a rest ih => simp only [sumListNat, ih, Nat.mul_add]
      exact hpull (List.range (Rmax + 1))
    have hne : List.range (Rmax + 1) ≠ [] := by
      rw [List.range_succ]; intro h; cases List.append_eq_nil_iff.mp h |>.2
    have hle : (List.range (Rmax + 1)).length * B ^ (2 * d) ≤
        sumListNat (List.range (Rmax + 1)) (fun R => (List.range (Rmax + 1)).length * (shell R).length) := by
      rw [List.length_range, hmul_sum]; exact Nat.le_refl _
    rcases exists_ge_avg_nat (List.range (Rmax + 1))
        (fun R => (List.range (Rmax + 1)).length * (shell R).length) (B ^ (2 * d)) hne hle with ⟨R, hRm, hRle⟩
    rw [List.length_range] at hRle
    exact ⟨R, hRm, hRle⟩
  rcases hex with ⟨R, hRmem, hRsize⟩
  refine ⟨R, shell R, by have := List.mem_range.mp hRmem; omega, ?_, hRsize, ?_⟩
  · intro p hp
    have hf := List.mem_filter.mp hp
    rcases hpairs_mem p hf.1 with ⟨h1, h2⟩
    exact ⟨h1, h2, by simpa using hf.2⟩
  · -- Simultaneous generalized parabola & 3-AP avoidance via 2nd-difference curvature!
    intro c p0 hp0 p1 hp1 p2 hp2 hx_ap hy_parab
    have h0 := List.mem_filter.mp hp0
    have h1 := List.mem_filter.mp hp1
    have h2 := List.mem_filter.mp hp2
    rcases hpairs_mem p0 h0.1 with ⟨h0x, h0y⟩
    rcases hpairs_mem p1 h1.1 with ⟨h1x, h1y⟩
    rcases hpairs_mem p2 h2.1 with ⟨h2x, h2y⟩
    have hl0x := ((mem_digitCube_iff B d p0.1).mp h0x).1
    have hl1x := ((mem_digitCube_iff B d p1.1).mp h1x).1
    have hl2x := ((mem_digitCube_iff B d p2.1).mp h2x).1
    have hl0y := ((mem_digitCube_iff B d p0.2).mp h0y).1
    have hl1y := ((mem_digitCube_iff B d p1.2).mp h1y).1
    have hl2y := ((mem_digitCube_iff B d p2.2).mp h2y).1
    have hR0 : curvedPotential p0.1 p0.2 = R := by simpa using h0.2
    have hR1 : curvedPotential p1.1 p1.2 = R := by simpa using h1.2
    have hR2 : curvedPotential p2.1 p2.2 = R := by simpa using h2.2
    -- Express `sqNorm` and `List.sum` as `sumRangeInt d`!
    have hsq_sum : ∀ l : List Nat, l.length = d →
        (sqNorm l : Int) = sumRangeInt d (fun j => (l.getD j 0 : Int) * (l.getD j 0 : Int)) := by
      intro l hl
      have haux : ∀ (m : Nat) (xs : List Nat), xs.length = m →
          (sqNorm xs : Int) = sumRangeInt m (fun j => (xs.getD j 0 : Int) * (xs.getD j 0 : Int)) := by
        intro m; induction m with
        | zero => intro xs h; rw [List.eq_nil_of_length_eq_zero h]; simp [sqNorm, sumRangeInt, sumListInt]
        | succ m ihm =>
          intro xs h; cases xs with
          | nil => simp at h
          | cons a rest =>
            simp only [List.length_cons] at h
            unfold sumRangeInt
            rw [List.range_succ_eq_map, sumListInt_cons, sumListInt_map]
            simp only [sqNorm, Int.natCast_add, Int.natCast_mul, List.getD_cons_zero]
            have hrec := ihm rest (by omega)
            unfold sumRangeInt at hrec; rw [hrec]; rfl
      exact haux d l hl
    have hlin_sum : ∀ l : List Nat, l.length = d →
        (l.sum : Int) = sumRangeInt d (fun j => (l.getD j 0 : Int)) := by
      intro l hl
      have haux : ∀ (m : Nat) (xs : List Nat), xs.length = m →
          (xs.sum : Int) = sumRangeInt m (fun j => (xs.getD j 0 : Int)) := by
        intro m; induction m with
        | zero => intro xs h; rw [List.eq_nil_of_length_eq_zero h]; simp [sumRangeInt, sumListInt]
        | succ m ihm =>
          intro xs h; cases xs with
          | nil => simp at h
          | cons a rest =>
            simp only [List.length_cons] at h
            unfold sumRangeInt
            rw [List.range_succ_eq_map, sumListInt_cons, sumListInt_map]
            simp only [List.sum_cons, Int.natCast_add, List.getD_cons_zero]
            have hrec := ihm rest (by omega)
            unfold sumRangeInt at hrec; rw [hrec]; rfl
      exact haux d l hl
    -- Total 2nd difference of `curvedPotential` = `0`, AND equals `∑_{j < d} (2 + 2c) (x1_j - x0_j)^2`!
    have hzero : sumRangeInt d (fun j =>
        (2 + 2 * (c : Int)) * (((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)) *
                               ((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)))) = 0 := by
      have htot : (curvedPotential p0.1 p0.2 : Int) + (curvedPotential p2.1 p2.2 : Int) -
          2 * (curvedPotential p1.1 p1.2 : Int) = 0 := by rw [hR0, hR1, hR2]; omega
      unfold curvedPotential at htot
      simp only [Int.natCast_add] at htot
      rw [hsq_sum _ hl0x, hsq_sum _ hl1x, hsq_sum _ hl2x,
          hlin_sum _ hl0y, hlin_sum _ hl1y, hlin_sum _ hl2y] at htot
      unfold sumRangeInt at htot ⊢
      rw [← htot]
      -- Combine the 6 sums into one `sumListInt (List.range d)`!
      have hcomb :
          (sumListInt (List.range d) (fun j => (p0.1.getD j 0 : Int) * (p0.1.getD j 0 : Int)) +
           sumListInt (List.range d) (fun j => (p0.2.getD j 0 : Int))) +
          (sumListInt (List.range d) (fun j => (p2.1.getD j 0 : Int) * (p2.1.getD j 0 : Int)) +
           sumListInt (List.range d) (fun j => (p2.2.getD j 0 : Int))) -
          2 * (sumListInt (List.range d) (fun j => (p1.1.getD j 0 : Int) * (p1.1.getD j 0 : Int)) +
               sumListInt (List.range d) (fun j => (p1.2.getD j 0 : Int))) =
          sumListInt (List.range d) (fun j =>
            ((p0.1.getD j 0 : Int) * (p0.1.getD j 0 : Int) + (p2.1.getD j 0 : Int) * (p2.1.getD j 0 : Int) -
             2 * ((p1.1.getD j 0 : Int) * (p1.1.getD j 0 : Int))) +
            ((p0.2.getD j 0 : Int) + (p2.2.getD j 0 : Int) - 2 * (p1.2.getD j 0 : Int))) := by
        rw [← sumListInt_add, ← sumListInt_add, ← sumListInt_add, ← sumListInt_add,
            ← sumListInt_mul_left, ← sumListInt_sub]
        apply sumListInt_congr; intro j _; omega
      rw [hcomb]
      apply sumListInt_congr; intro j hj
      have hjlt := List.mem_range.mp hj
      rw [hy_parab j hjlt]
      have hxap := hx_ap j hjlt
      let a : Int := (p0.1.getD j 0 : Int)
      let b : Int := (p1.1.getD j 0 : Int)
      let e : Int := (p2.1.getD j 0 : Int)
      have he : e = 2 * b - a := by dsimp [a, b, e]; omega
      have hsq_id : a * a + e * e - 2 * (b * b) = 2 * ((b - a) * (b - a)) := by
        rw [he, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm a (2 * b), Int.mul_comm a b]
        have h4 : (2 * b) * (2 * b) = 4 * (b * b) := by
          calc (2 * b) * (2 * b) = (2 * 2) * (b * b) := by
                rw [Int.mul_assoc, Int.mul_left_comm b 2 b, ← Int.mul_assoc]
            _ = 4 * (b * b) := rfl
        have h2ba : 2 * b * a = 2 * (b * a) := Int.mul_assoc 2 b a
        rw [h4, h2ba]; omega
      change (2 + 2 * (c : Int)) * ((b - a) * (b - a)) = (a * a + e * e - 2 * (b * b)) + 2 * (c : Int) * ((b - a) * (b - a))
      rw [hsq_id, Int.add_mul]
    -- Since every summand is `≥ 0` and `(2 + 2c) ≥ 2 > 0`, every `p1.1[j] = p0.1[j]`!
    have hterm_zero : ∀ j < d, p0.1.getD j 0 = p1.1.getD j 0 := by
      intro j hj
      by_cases heq : p0.1.getD j 0 = p1.1.getD j 0
      · exact heq
      · exfalso
        have hdiff_nz : (p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int) ≠ 0 := by omega
        have hsq_ge1 : 1 ≤ ((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)) *
                           ((p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)) := by
          let t := (p1.1.getD j 0 : Int) - (p0.1.getD j 0 : Int)
          by_cases hp : 0 < t
          · exact Int.le_trans (by omega : (1 : Int) ≤ 1 * 1)
              (Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (by omega))
                            (Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ t) (by omega)))
          · have hn : 1 ≤ -t := by omega
            have hneg : (-t) * (-t) = t * t := Int.neg_mul_neg _ _
            rw [← hneg]
            exact Int.le_trans (by omega : (1 : Int) ≤ 1 * 1)
              (Int.le_trans (Int.mul_le_mul_of_nonneg_left hn (by omega))
                            (Int.mul_le_mul_of_nonneg_right hn (by omega)))
        have hpt : ∀ i ∈ List.range d,
            (if i = j then (1 : Int) else 0) ≤
            (2 + 2 * (c : Int)) * (((p1.1.getD i 0 : Int) - (p0.1.getD i 0 : Int)) *
                                   ((p1.1.getD i 0 : Int) - (p0.1.getD i 0 : Int))) := by
          intro i _
          by_cases hij : i = j
          · subst hij; simp only [ite_true]
            exact Int.le_trans (by omega : (1 : Int) ≤ (2 + 2 * (c : Int)) * 1)
              (Int.mul_le_mul_of_nonneg_left hsq_ge1 (by omega))
          · simp only [hij, ite_false]
            exact Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
        have hle := sumListInt_le hpt
        rw [sumListInt_single (List.range d) j 1 (List.mem_range.mpr hj) List.nodup_range] at hle
        unfold sumRangeInt at hzero
        omega
    have h01 : p0.1 = p1.1 := list_eq_of_len_getD (hl0x.trans hl1x.symm)
      (fun j hj => hterm_zero j (by omega))
    have h12 : p1.1 = p2.1 := list_eq_of_len_getD (hl1x.trans hl2x.symm) (fun j hj => by
      have hjlt : j < d := by omega
      have h0j := hterm_zero j hjlt
      have hap := hx_ap j hjlt
      omega)
    exact ⟨h01, h12⟩

end OmniFrontier.SovereignBehrend
