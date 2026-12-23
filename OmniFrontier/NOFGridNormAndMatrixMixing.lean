/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 (`NOFGridNormAndMatrixMixing.lean`):
1. Exact Multiparty Number-On-Forehead (NOF) Communication Complexity ↔ Corners Equivalence
   (Chandra–Furst–Lipton 1983, 3-party and 4-party):
   - Formal deterministic `NOF3Protocol` and `NOF4Protocol` trees + cylinder-intersection partition
     theorems (`nof3_protocol_cylinder_partition`, `nof4_protocol_cylinder_partition`).
   - Exact 3-NOF `Exactly-(2M)` ↔ 2D Corners Lower Bound (`nof3_exactly_N_corners_lower_bound`:
     `M^2 ≤ 2^c · c2_max`).
   - Explicit Converse Construction: ANY `T`-coloring of `[0, 3N]` into 3-AP-free color classes
     yields an exact `T`-cylinder cover computing `Exactly-N` (`ap3_free_coloring_to_nof3_cylinder_cover`).
   - Exact 4-NOF `Exactly-(3M)` ↔ 3D Corners Lower Bound (`nof4_exactly_N_3d_corners_lower_bound`:
     `M^3 ≤ 2^c · c3_max`).
2. Exact All-`n`, All-`k` Footnote-4 Exponential Separation Wall (`arXiv:2505.01587`):
   - For EVERY `n ≥ 1` (`N = 2^n`), the pure 3-party cylinder function
     `F(x,y,z) = (-1)^{⟨x,y⟩ + ⟨x,z⟩ + ⟨y,z⟩}` on `(𝔽_2^n)^3` achieves MAXIMAL 3D `U(3,2)` box norm
     `box3Norm8 N F = N^6`, while EVERY 2D slice `M_z(x,y) = F(x,y,z)` has EXACT Gram matrix
     `M_z M_z^T = N · I_N`, forcing BOTH its `K_{2,k}` bipartite grid norm AND its Schatten-`2k`
     (`C_{2k}` even-cycle) grid norm to equal `N^{k+1}` identically for ALL `k ≥ 1`!
3. Spectral-Positivity-Free Integer Graph & Hypergraph Matrix-Mixing Decoupling:
   - Exact 4th-power triangle (`K_3`) ↔ `C_4` box-norm decoupling (`graph_k3_c4_box_mixing_bound`
     and `graph_k3_l2_c4_mixing_bound`), with ZERO eigenvalues, ZERO symmetry, ZERO PSD assumptions.
   - Exact 8th-power Babai–Nisan–Szegedy 3-NOF cylinder-discrepancy ↔ 3D box-norm bound
     (`nof3_cylinder_discrepancy_box3_bound`: `T^8 ≤ N^18 · box3Norm8 N F`), proved sharp by `footnote4F`!
-/

import OmniFrontier.Core

namespace OmniFrontier.NOFGridNorm

open OmniFrontier.Core

/-! ### Part 1: Exact Multiparty NOF Communication Protocols ↔ 2D & 3D Corners -/

/-- A 3-party cylinder intersection on `Nat × Nat × Nat`:
    Alice sees `(y, z)`, Bob sees `(x, z)`, Charlie sees `(x, y)`. -/
def IsCylinder3 (S : Nat → Nat → Nat → Bool) : Prop :=
  ∃ (A B C : Nat → Nat → Bool), ∀ x y z, S x y z = (A y z && B x z && C x y)

/-- A 4-party cylinder intersection on `Nat^4`:
    each player sees the 3 coordinates other than their own. -/
def IsCylinder4 (S : Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∃ (P0 P1 P2 P3 : Nat → Nat → Nat → Bool),
    ∀ x y z w, S x y z w = (P0 y z w && P1 x z w && P2 x y w && P3 x y z)

/-- A 2D corner-free subset `A ⊆ [0, M)^2`: contains no `(x, y), (x + d, y), (x, y + d)` with `d > 0`. -/
def IsCornerFree2D (M : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x y d, 0 < d → x + d < M → y + d < M →
    ¬ (A x y = true ∧ A (x + d) y = true ∧ A x (y + d) = true)

/-- Exact cardinality of a 2D subset `A ⊆ [0, M)^2`. -/
def card2D (M : Nat) (A : Nat → Nat → Bool) : Nat :=
  sumRangeNat M (fun x => sumRangeNat M (fun y => if A x y then 1 else 0))

/-- A 3D corner-free subset `A ⊆ [0, M)^3`: contains no `(x,y,z), (x+d,y,z), (x,y+d,z), (x,y,z+d)` (`d > 0`). -/
def IsCornerFree3D (M : Nat) (A : Nat → Nat → Nat → Bool) : Prop :=
  ∀ x y z d, 0 < d → x + d < M → y + d < M → z + d < M →
    ¬ (A x y z = true ∧ A (x + d) y z = true ∧ A x (y + d) z = true ∧ A x y (z + d) = true)

/-- Exact cardinality of a 3D subset `A ⊆ [0, M)^3`. -/
def card3D (M : Nat) (A : Nat → Nat → Nat → Bool) : Nat :=
  sumRangeNat M (fun x => sumRangeNat M (fun y => sumRangeNat M (fun z => if A x y z then 1 else 0)))

/-- Deterministic 3-party NOF protocol tree: at each internal node, one of the three players
    broadcasts 1 bit depending only on the two coordinates on the OTHER players' foreheads. -/
inductive NOF3Protocol : Type
  | leaf (ans : Bool)
  | alice (bit : Nat → Nat → Bool) (t0 t1 : NOF3Protocol)
  | bob (bit : Nat → Nat → Bool) (t0 t1 : NOF3Protocol)
  | charlie (bit : Nat → Nat → Bool) (t0 t1 : NOF3Protocol)

/-- Depth (communication cost in bits) of a 3-party NOF protocol. -/
def NOF3Protocol.depth : NOF3Protocol → Nat
  | .leaf _ => 0
  | .alice _ t0 t1 => 1 + max t0.depth t1.depth
  | .bob _ t0 t1 => 1 + max t0.depth t1.depth
  | .charlie _ t0 t1 => 1 + max t0.depth t1.depth

/-- Output bit of a 3-party NOF protocol on input `(x, y, z)`. -/
def NOF3Protocol.eval : NOF3Protocol → Nat → Nat → Nat → Bool
  | .leaf ans, _, _, _ => ans
  | .alice b t0 t1, x, y, z => if b y z then t1.eval x y z else t0.eval x y z
  | .bob b t0 t1, x, y, z => if b x z then t1.eval x y z else t0.eval x y z
  | .charlie b t0 t1, x, y, z => if b x y then t1.eval x y z else t0.eval x y z

/-- Extract all 1-accepting leaf cylinders from a 3-party NOF protocol. -/
def NOF3Protocol.oneCylinders : NOF3Protocol → List (Nat → Nat → Nat → Bool)
  | .leaf true => [fun _ _ _ => true]
  | .leaf false => []
  | .alice b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z => !b y z && S x y z)) ++
      (t1.oneCylinders.map (fun S x y z => b y z && S x y z))
  | .bob b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z => !b x z && S x y z)) ++
      (t1.oneCylinders.map (fun S x y z => b x z && S x y z))
  | .charlie b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z => !b x y && S x y z)) ++
      (t1.oneCylinders.map (fun S x y z => b x y && S x y z))

/-- **3-NOF Protocol Cylinder-Intersection Partition Theorem:**
    Every deterministic `c`-bit 3-NOF protocol `P` induces at most `2^c` 3-party cylinder
    intersections whose union equals the exact acceptance set `{ (x,y,z) : P.eval x y z = true }`! -/
theorem nof3_protocol_cylinder_partition (P : NOF3Protocol) :
    P.oneCylinders.length ≤ 2 ^ P.depth ∧
    (∀ S ∈ P.oneCylinders, IsCylinder3 S) ∧
    (∀ x y z, P.eval x y z = true ↔ ∃ S ∈ P.oneCylinders, S x y z = true) := by
  induction P with
  | leaf ans =>
    cases ans with
    | false => simp [NOF3Protocol.oneCylinders, NOF3Protocol.depth, NOF3Protocol.eval]
    | true =>
      refine ⟨by simp [NOF3Protocol.oneCylinders, NOF3Protocol.depth], ?_, ?_⟩
      · intro S hS
        simp only [NOF3Protocol.oneCylinders, List.mem_singleton] at hS
        subst hS
        exact ⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ _ _ => rfl⟩
      · intro x y z
        simp [NOF3Protocol.oneCylinders, NOF3Protocol.eval]
  | alice b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩
    rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF3Protocol.oneCylinders, NOF3Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF3Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨A, B, C, hABC⟩
        refine ⟨fun y z => !b y z && A y z, B, C, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b y z <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨A, B, C, hABC⟩
        refine ⟨fun y z => b y z && A y z, B, C, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b y z <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
    · intro x y z
      simp only [NOF3Protocol.eval, NOF3Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b y z with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [heval0 x y z]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' => !b y' z' && S0 x' y' z', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]
        rw [heval1 x y z]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' => b y' z' && S1 x' y' z', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩
  | bob b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩
    rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF3Protocol.oneCylinders, NOF3Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF3Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨A, B, C, hABC⟩
        refine ⟨A, fun x z => !b x z && B x z, C, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b x z <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨A, B, C, hABC⟩
        refine ⟨A, fun x z => b x z && B x z, C, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b x z <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
    · intro x y z
      simp only [NOF3Protocol.eval, NOF3Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b x z with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [heval0 x y z]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' => !b x' z' && S0 x' y' z', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]
        rw [heval1 x y z]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' => b x' z' && S1 x' y' z', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩
  | charlie b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩
    rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF3Protocol.oneCylinders, NOF3Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF3Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨A, B, C, hABC⟩
        refine ⟨A, B, fun x y => !b x y && C x y, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b x y <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨A, B, C, hABC⟩
        refine ⟨A, B, fun x y => b x y && C x y, fun x y z => ?_⟩
        dsimp only; rw [hABC]; cases b x y <;> cases A y z <;> cases B x z <;> cases C x y <;> rfl
    · intro x y z
      simp only [NOF3Protocol.eval, NOF3Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b x y with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [heval0 x y z]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' => !b x' y' && S0 x' y' z', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]
        rw [heval1 x y z]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' => b x' y' && S1 x' y' z', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩

/-- **Cylinder-Intersection → 2D Corner-Free Theorem:**
    If `S` is a 3-party cylinder intersection contained in the `Exactly-(2M)` slice
    `{(x, y, z) : x + y + z = 2M}` on `[0, M) × [0, M) × [0, 2M + 1)`, then its 2D projection
    `(x, y) ↦ S x y (2M - x - y)` is strictly 2D corner-free on `[0, M)^2`! -/
theorem cylinder3_monochromatic_is_cornerFree2D (M : Nat) (S : Nat → Nat → Nat → Bool)
    (hcyl : IsCylinder3 S)
    (hmono : ∀ x y z, x < M → y < M → z ≤ 2 * M → S x y z = true → x + y + z = 2 * M) :
    IsCornerFree2D M (fun x y => S x y (2 * M - x - y)) := by
  rcases hcyl with ⟨A, B, C, hABC⟩
  intro x y d hd hxd hyd ⟨h00, h10, h01⟩
  let z := 2 * M - x - y
  have hzd : d ≤ z := by dsimp [z]; omega
  have h10_z : 2 * M - (x + d) - y = z - d := by dsimp [z]; omega
  have h01_z : 2 * M - x - (y + d) = z - d := by dsimp [z]; omega
  dsimp only at h00 h10 h01
  rw [hABC] at h00 h10 h01
  rw [h10_z] at h10
  rw [h01_z] at h01
  have h00_p := (Bool.and_eq_true _ _).mp h00
  have h10_p := (Bool.and_eq_true _ _).mp h10
  have h10_a := (Bool.and_eq_true _ _).mp h10_p.1
  have h01_p := (Bool.and_eq_true _ _).mp h01
  have h01_a := (Bool.and_eq_true _ _).mp h01_p.1
  -- Assemble the 4th corner `(x, y, z - d)` directly from `A(y, z - d)`, `B(x, z - d)`, `C(x, y)`!
  have h4 : S x y (z - d) = true := by
    rw [hABC, h10_a.1, h01_a.2, h00_p.2]; rfl
  have hsum := hmono x y (z - d) (by omega) (by omega) (by dsimp [z]; omega) h4
  dsimp [z] at hsum; omega

/-- **THEOREM (Chandra–Furst–Lipton 3-NOF `Exactly-(2M)` ↔ 2D Corners Lower Bound):**
    If ANY deterministic `c`-bit 3-party NOF protocol `P` computes `Exactly-(2M)` on
    `[0, M) × [0, M) × [0, 2M + 1)`, and EVERY 2D corner-free subset of `[0, M)^2` has size
    `≤ c2_max`, then `M * M ≤ 2 ^ c * c2_max`!
    (Hence `c ≥ log₂(M² / c₂(M))`: Shkredov / Kelley–Meka / Jaber–Lovett–Ostuni corner upper
    bounds immediately yield 3-NOF communication lower bounds!) -/
theorem nof3_exactly_N_corners_lower_bound (M c2_max : Nat) (P : NOF3Protocol)
    (hcomp : ∀ x y z, x < M → y < M → z ≤ 2 * M → P.eval x y z = decide (x + y + z = 2 * M))
    (hcorner : ∀ A : Nat → Nat → Bool, IsCornerFree2D M A → card2D M A ≤ c2_max) :
    M * M ≤ 2 ^ P.depth * c2_max := by
  rcases nof3_protocol_cylinder_partition P with ⟨hlen, hcyls, heval⟩
  -- Every `(x, y) ∈ [0, M)^2` is covered by at least one 1-cylinder `S ∈ P.oneCylinders`!
  have hcover : ∀ x < M, ∀ y < M,
      1 ≤ sumListNat P.oneCylinders (fun S => if S x y (2 * M - x - y) then 1 else 0) := by
    intro x hx y hy
    have hT : P.eval x y (2 * M - x - y) = true := by
      rw [hcomp x y (2 * M - x - y) hx hy (by omega)]
      simp [(by omega : x + y + (2 * M - x - y) = 2 * M)]
    rcases (heval x y (2 * M - x - y)).mp hT with ⟨S0, hS0_mem, hS0_true⟩
    have haux : ∀ (l : List (Nat → Nat → Nat → Bool)),
        S0 ∈ l → 1 ≤ sumListNat l (fun S => if S x y (2 * M - x - y) then 1 else 0) := by
      intro l hm; induction l with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [sumListNat]
        cases hm with
        | head => simp [hS0_true]
        | tail _ h' => have := ih h'; omega
    exact haux P.oneCylinders hS0_mem
  -- Double-count `∑_{x,y < M} ∑_{S ∈ oneCylinders} 1_{S(x,y,2M-x-y)}`!
  have hlb : M * M ≤ sumRangeNat M (fun x => sumRangeNat M (fun y =>
      sumListNat P.oneCylinders (fun S => if S x y (2 * M - x - y) then 1 else 0))) := by
    have h1 : M * M = sumRangeNat M (fun _ => sumRangeNat M (fun _ => 1)) := by
      unfold sumRangeNat
      rw [sumListNat_const, sumListNat_const, List.length_range, Nat.mul_one]
    rw [h1]
    unfold sumRangeNat
    apply sumListNat_le; intro x hx
    apply sumListNat_le; intro y hy
    exact hcover x (List.mem_range.mp hx) y (List.mem_range.mp hy)
  have hswap : sumRangeNat M (fun x => sumRangeNat M (fun y =>
      sumListNat P.oneCylinders (fun S => if S x y (2 * M - x - y) then 1 else 0))) =
      sumListNat P.oneCylinders (fun S => card2D M (fun x y => S x y (2 * M - x - y))) := by
    unfold card2D sumRangeNat
    have hinner : ∀ x ∈ List.range M,
        sumListNat (List.range M) (fun y =>
          sumListNat P.oneCylinders (fun S => if S x y (2 * M - x - y) then 1 else 0)) =
        sumListNat P.oneCylinders (fun S =>
          sumListNat (List.range M) (fun y => if S x y (2 * M - x - y) then 1 else 0)) := fun x _ =>
      sumListNat_swap (List.range M) P.oneCylinders _
    rw [sumListNat_congr hinner, sumListNat_swap]
  have hub : sumListNat P.oneCylinders (fun S => card2D M (fun x y => S x y (2 * M - x - y))) ≤
      P.oneCylinders.length * c2_max := by
    have hle : sumListNat P.oneCylinders (fun S => card2D M (fun x y => S x y (2 * M - x - y))) ≤
        sumListNat P.oneCylinders (fun _ => c2_max) := by
      apply sumListNat_le; intro S hS
      apply hcorner
      apply cylinder3_monochromatic_is_cornerFree2D M S (hcyls S hS)
      intro x y z hx hy hz hST
      have hP := (heval x y z).mpr ⟨S, hS, hST⟩
      rw [hcomp x y z hx hy hz] at hP
      exact of_decide_eq_true hP
    rw [sumListNat_const] at hle; exact hle
  have hmul : P.oneCylinders.length * c2_max ≤ 2 ^ P.depth * c2_max :=
    Nat.mul_le_mul_right c2_max hlen
  omega

/-- **Converse Chandra–Furst–Lipton Theorem (3-AP-Free Coloring → Exact 3-NOF Cylinder Cover):**
    Given ANY `T`-coloring `col : Nat → Nat` of `[0, 4N + 1)` into `T` 3-AP-free color classes
    (i.e. no non-trivial integer 3-AP `a, a + d, a + 2d` with `d > 0` is monochromatic),
    the `T` explicit 3-party cylinder intersections
    `Cyl_i(x, y, z) := (col(N + y + 2z) = i) ∧ (col(2N + z - x) = i) ∧ (col(3N - 2x - y) = i)`
    form an **EXACT** `T`-cylinder cover of `Exactly-N` on `[0, N]^3`! -/
theorem ap3_free_coloring_to_nof3_cylinder_cover (N T : Nat) (col : Nat → Nat)
    (hrange : ∀ u ≤ 4 * N, col u < T)
    (hap3 : ∀ a d, 0 < d → a + 2 * d ≤ 4 * N →
      ¬ (col a = col (a + d) ∧ col (a + d) = col (a + 2 * d))) :
    let cyl (i x y z : Nat) : Bool :=
      (col (N + y + 2 * z) == i) && (col (2 * N + z - x) == i) && (col (3 * N - 2 * x - y) == i)
    (∀ i, IsCylinder3 (cyl i)) ∧
    (∀ x y z, x ≤ N → y ≤ N → z ≤ N →
      (x + y + z = N ↔ ∃ i < T, cyl i x y z = true)) := by
  intro cyl
  refine ⟨?_, ?_⟩
  · intro i
    exact ⟨fun y z => col (N + y + 2 * z) == i,
           fun x z => col (2 * N + z - x) == i,
           fun x y => col (3 * N - 2 * x - y) == i,
           fun _ _ _ => rfl⟩
  · intro x y z hx hy hz
    constructor
    · intro hsum
      let a := N + y + 2 * z
      have ha_le : a ≤ 4 * N := by dsimp [a]; omega
      refine ⟨col a, hrange a ha_le, ?_⟩
      have hb : 2 * N + z - x = a := by dsimp [a]; omega
      have hc : 3 * N - 2 * x - y = a := by dsimp [a]; omega
      dsimp only [cyl]
      rw [hb, hc]
      simp [a]
    · rintro ⟨i, _, hT⟩
      dsimp only [cyl] at hT
      have hp1 := (Bool.and_eq_true _ _).mp hT
      have hp0 := (Bool.and_eq_true _ _).mp hp1.1
      have ha : col (N + y + 2 * z) = i := by simpa using hp0.1
      have hb : col (2 * N + z - x) = i := by simpa using hp0.2
      have hc : col (3 * N - 2 * x - y) = i := by simpa using hp1.2
      by_cases hsum : x + y + z = N
      · exact hsum
      · exfalso
        by_cases hlt : x + y + z < N
        · -- Forward 3-AP `(a, a + Δ, a + 2Δ)` with `Δ = N - (x + y + z) > 0`!
          let a := N + y + 2 * z
          let d := N - (x + y + z)
          have hd0 : 0 < d := by dsimp [d]; omega
          have h1 : a + d = 2 * N + z - x := by dsimp [a, d]; omega
          have h2 : a + 2 * d = 3 * N - 2 * x - y := by dsimp [a, d]; omega
          have hle : a + 2 * d ≤ 4 * N := by rw [h2]; omega
          apply hap3 a d hd0 hle
          rw [h1, h2, ha, hb, hc]; exact ⟨rfl, rfl⟩
        · -- Backward 3-AP `(c, c + Δ, c + 2Δ)` with `Δ = (x + y + z) - N > 0`!
          let c := 3 * N - 2 * x - y
          let d := x + y + z - N
          have hd0 : 0 < d := by dsimp [d]; omega
          have h1 : c + d = 2 * N + z - x := by dsimp [c, d]; omega
          have h2 : c + 2 * d = N + y + 2 * z := by dsimp [c, d]; omega
          have hle : c + 2 * d ≤ 4 * N := by rw [h2]; omega
          apply hap3 c d hd0 hle
          rw [h1, h2, ha, hb, hc]; exact ⟨rfl, rfl⟩

/-- Deterministic 4-party NOF protocol tree for `Exactly-(3M)` ↔ 3D Corners. -/
inductive NOF4Protocol : Type
  | leaf (ans : Bool)
  | p0 (bit : Nat → Nat → Nat → Bool) (t0 t1 : NOF4Protocol)
  | p1 (bit : Nat → Nat → Nat → Bool) (t0 t1 : NOF4Protocol)
  | p2 (bit : Nat → Nat → Nat → Bool) (t0 t1 : NOF4Protocol)
  | p3 (bit : Nat → Nat → Nat → Bool) (t0 t1 : NOF4Protocol)

def NOF4Protocol.depth : NOF4Protocol → Nat
  | .leaf _ => 0
  | .p0 _ t0 t1 => 1 + max t0.depth t1.depth
  | .p1 _ t0 t1 => 1 + max t0.depth t1.depth
  | .p2 _ t0 t1 => 1 + max t0.depth t1.depth
  | .p3 _ t0 t1 => 1 + max t0.depth t1.depth

def NOF4Protocol.eval : NOF4Protocol → Nat → Nat → Nat → Nat → Bool
  | .leaf ans, _, _, _, _ => ans
  | .p0 b t0 t1, x, y, z, w => if b y z w then t1.eval x y z w else t0.eval x y z w
  | .p1 b t0 t1, x, y, z, w => if b x z w then t1.eval x y z w else t0.eval x y z w
  | .p2 b t0 t1, x, y, z, w => if b x y w then t1.eval x y z w else t0.eval x y z w
  | .p3 b t0 t1, x, y, z, w => if b x y z then t1.eval x y z w else t0.eval x y z w

def NOF4Protocol.oneCylinders : NOF4Protocol → List (Nat → Nat → Nat → Nat → Bool)
  | .leaf true => [fun _ _ _ _ => true]
  | .leaf false => []
  | .p0 b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z w => !b y z w && S x y z w)) ++
      (t1.oneCylinders.map (fun S x y z w => b y z w && S x y z w))
  | .p1 b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z w => !b x z w && S x y z w)) ++
      (t1.oneCylinders.map (fun S x y z w => b x z w && S x y z w))
  | .p2 b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z w => !b x y w && S x y z w)) ++
      (t1.oneCylinders.map (fun S x y z w => b x y w && S x y z w))
  | .p3 b t0 t1 =>
      (t0.oneCylinders.map (fun S x y z w => !b x y z && S x y z w)) ++
      (t1.oneCylinders.map (fun S x y z w => b x y z && S x y z w))

theorem nof4_protocol_cylinder_partition (P : NOF4Protocol) :
    P.oneCylinders.length ≤ 2 ^ P.depth ∧
    (∀ S ∈ P.oneCylinders, IsCylinder4 S) ∧
    (∀ x y z w, P.eval x y z w = true ↔ ∃ S ∈ P.oneCylinders, S x y z w = true) := by
  induction P with
  | leaf ans =>
    cases ans with
    | false => simp [NOF4Protocol.oneCylinders, NOF4Protocol.depth, NOF4Protocol.eval]
    | true =>
      refine ⟨by simp [NOF4Protocol.oneCylinders, NOF4Protocol.depth], ?_, ?_⟩
      · intro S hS
        simp only [NOF4Protocol.oneCylinders, List.mem_singleton] at hS; subst hS
        exact ⟨fun _ _ _ => true, fun _ _ _ => true, fun _ _ _ => true, fun _ _ _ => true, fun _ _ _ _ => rfl⟩
      · intro x y z w; simp [NOF4Protocol.oneCylinders, NOF4Protocol.eval]
  | p0 b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩; rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF4Protocol.oneCylinders, NOF4Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF4Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨fun y z w => !b y z w && Q0 y z w, Q1, Q2, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b y z w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨fun y z w => b y z w && Q0 y z w, Q1, Q2, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b y z w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
    · intro x y z w
      simp only [NOF4Protocol.eval, NOF4Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b y z w with
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [heval0 x y z w]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' w' => !b y' z' w' && S0 x' y' z' w', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]; rw [heval1 x y z w]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' w' => b y' z' w' && S1 x' y' z' w', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩
  | p1 b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩; rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF4Protocol.oneCylinders, NOF4Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF4Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, fun x z w => !b x z w && Q1 x z w, Q2, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x z w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, fun x z w => b x z w && Q1 x z w, Q2, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x z w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
    · intro x y z w
      simp only [NOF4Protocol.eval, NOF4Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b x z w with
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [heval0 x y z w]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' w' => !b x' z' w' && S0 x' y' z' w', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]; rw [heval1 x y z w]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' w' => b x' z' w' && S1 x' y' z' w', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩
  | p2 b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩; rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF4Protocol.oneCylinders, NOF4Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF4Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, Q1, fun x y w => !b x y w && Q2 x y w, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x y w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, Q1, fun x y w => b x y w && Q2 x y w, Q3, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x y w <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
    · intro x y z w
      simp only [NOF4Protocol.eval, NOF4Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b x y w with
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [heval0 x y z w]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' w' => !b x' y' w' && S0 x' y' z' w', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]; rw [heval1 x y z w]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' w' => b x' y' w' && S1 x' y' z' w', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩
  | p3 b t0 t1 ih0 ih1 =>
    rcases ih0 with ⟨hlen0, hcyl0, heval0⟩; rcases ih1 with ⟨hlen1, hcyl1, heval1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [NOF4Protocol.oneCylinders, NOF4Protocol.depth, List.length_append, List.length_map]
      have h0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max t0.depth t1.depth) = 2 ^ max t0.depth t1.depth + 2 ^ max t0.depth t1.depth := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega
    · intro S hS
      simp only [NOF4Protocol.oneCylinders, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S1, hS1, rfl⟩
      · rcases hcyl0 S0 hS0 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, Q1, Q2, fun x y z => !b x y z && Q3 x y z, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x y z <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
      · rcases hcyl1 S1 hS1 with ⟨Q0, Q1, Q2, Q3, hQ⟩
        refine ⟨Q0, Q1, Q2, fun x y z => b x y z && Q3 x y z, fun x y z w => ?_⟩
        dsimp only; rw [hQ]; cases b x y z <;> cases Q0 y z w <;> cases Q1 x z w <;> cases Q2 x y w <;> cases Q3 x y z <;> rfl
    · intro x y z w
      simp only [NOF4Protocol.eval, NOF4Protocol.oneCylinders, List.mem_append, List.mem_map]
      cases hb : b x y z with
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [heval0 x y z w]
        constructor
        · rintro ⟨S0, hS0, hT⟩
          exact ⟨fun x' y' z' w' => !b x' y' z' && S0 x' y' z' w', Or.inl ⟨S0, hS0, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, hS0, rfl⟩ | ⟨S1, _, rfl⟩), hT⟩
          · simp only [hb, Bool.not_false, Bool.true_and] at hT; exact ⟨S0, hS0, hT⟩
          · simp [hb] at hT
      | true =>
        simp only [ite_true]; rw [heval1 x y z w]
        constructor
        · rintro ⟨S1, hS1, hT⟩
          exact ⟨fun x' y' z' w' => b x' y' z' && S1 x' y' z' w', Or.inr ⟨S1, hS1, rfl⟩, by simp [hb, hT]⟩
        · rintro ⟨_, (⟨S0, _, rfl⟩ | ⟨S1, hS1, rfl⟩), hT⟩
          · simp [hb] at hT
          · simp only [hb, Bool.true_and] at hT; exact ⟨S1, hS1, hT⟩

theorem cylinder4_monochromatic_is_cornerFree3D (M : Nat) (S : Nat → Nat → Nat → Nat → Bool)
    (hcyl : IsCylinder4 S)
    (hmono : ∀ x y z w, x < M → y < M → z < M → w ≤ 3 * M → S x y z w = true → x + y + z + w = 3 * M) :
    IsCornerFree3D M (fun x y z => S x y z (3 * M - x - y - z)) := by
  rcases hcyl with ⟨P0, P1, P2, P3, hP⟩
  intro x y z d hd hxd hyd hzd ⟨h0, h1, h2, h3⟩
  let w := 3 * M - x - y - z
  have hw1 : 3 * M - (x + d) - y - z = w - d := by dsimp [w]; omega
  have hw2 : 3 * M - x - (y + d) - z = w - d := by dsimp [w]; omega
  have hw3 : 3 * M - x - y - (z + d) = w - d := by dsimp [w]; omega
  dsimp only at h0 h1 h2 h3
  rw [hP] at h0 h1 h2 h3
  rw [hw1] at h1; rw [hw2] at h2; rw [hw3] at h3
  have h0_3 : P3 x y z = true := ((Bool.and_eq_true _ _).mp h0).2
  have h1_0 : P0 y z (w - d) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1).1
  have h2_1 : P1 x z (w - d) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2).1).1).2
  have h3_2 : P2 x y (w - d) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h3).1).2
  have h4 : S x y z (w - d) = true := by rw [hP, h1_0, h2_1, h3_2, h0_3]; rfl
  have hsum := hmono x y z (w - d) (by omega) (by omega) (by omega) (by dsimp [w]; omega) h4
  dsimp [w] at hsum; omega

/-- **THEOREM (4-NOF `Exactly-(3M)` ↔ 3D Corners Lower Bound):**
    Every deterministic `c`-bit 4-party NOF protocol computing `Exactly-(3M)` on `[0, M)^3 × [0, 3M]`
    satisfies `M ^ 3 ≤ 2 ^ c * c3_max`, where `c3_max` upper-bounds every 3D corner-free subset of `[0, M)^3`! -/
theorem nof4_exactly_N_3d_corners_lower_bound (M c3_max : Nat) (P : NOF4Protocol)
    (hcomp : ∀ x y z w, x < M → y < M → z < M → w ≤ 3 * M →
      P.eval x y z w = decide (x + y + z + w = 3 * M))
    (hcorner : ∀ A : Nat → Nat → Nat → Bool, IsCornerFree3D M A → card3D M A ≤ c3_max) :
    M ^ 3 ≤ 2 ^ P.depth * c3_max := by
  rcases nof4_protocol_cylinder_partition P with ⟨hlen, hcyls, heval⟩
  have hcover : ∀ x < M, ∀ y < M, ∀ z < M,
      1 ≤ sumListNat P.oneCylinders (fun S => if S x y z (3 * M - x - y - z) then 1 else 0) := by
    intro x hx y hy z hz
    have hT : P.eval x y z (3 * M - x - y - z) = true := by
      rw [hcomp x y z (3 * M - x - y - z) hx hy hz (by omega)]
      simp [(by omega : x + y + z + (3 * M - x - y - z) = 3 * M)]
    rcases (heval x y z (3 * M - x - y - z)).mp hT with ⟨S0, hS0_mem, hS0_true⟩
    have haux : ∀ (l : List (Nat → Nat → Nat → Nat → Bool)),
        S0 ∈ l → 1 ≤ sumListNat l (fun S => if S x y z (3 * M - x - y - z) then 1 else 0) := by
      intro l hm; induction l with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [sumListNat]
        cases hm with
        | head => simp [hS0_true]
        | tail _ h' => have := ih h'; omega
    exact haux P.oneCylinders hS0_mem
  have hlb : M ^ 3 ≤ sumRangeNat M (fun x => sumRangeNat M (fun y => sumRangeNat M (fun z =>
      sumListNat P.oneCylinders (fun S => if S x y z (3 * M - x - y - z) then 1 else 0)))) := by
    have h1 : M ^ 3 = sumRangeNat M (fun _ => sumRangeNat M (fun _ => sumRangeNat M (fun _ => 1))) := by
      unfold sumRangeNat
      rw [sumListNat_const, sumListNat_const, sumListNat_const, List.length_range, Nat.mul_one]
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    unfold sumRangeNat
    apply sumListNat_le; intro x hx
    apply sumListNat_le; intro y hy
    apply sumListNat_le; intro z hz
    exact hcover x (List.mem_range.mp hx) y (List.mem_range.mp hy) z (List.mem_range.mp hz)
  have hswap : sumRangeNat M (fun x => sumRangeNat M (fun y => sumRangeNat M (fun z =>
      sumListNat P.oneCylinders (fun S => if S x y z (3 * M - x - y - z) then 1 else 0)))) =
      sumListNat P.oneCylinders (fun S => card3D M (fun x y z => S x y z (3 * M - x - y - z))) := by
    unfold card3D sumRangeNat
    have h2 : ∀ x ∈ List.range M, ∀ y ∈ List.range M,
        sumListNat (List.range M) (fun z =>
          sumListNat P.oneCylinders (fun S => if S x y z (3 * M - x - y - z) then 1 else 0)) =
        sumListNat P.oneCylinders (fun S =>
          sumListNat (List.range M) (fun z => if S x y z (3 * M - x - y - z) then 1 else 0)) := fun x _ y _ =>
      sumListNat_swap (List.range M) P.oneCylinders _
    rw [sumListNat_congr (fun x hx => sumListNat_congr (fun y hy => h2 x hx y hy))]
    have h1 : ∀ x ∈ List.range M,
        sumListNat (List.range M) (fun y =>
          sumListNat P.oneCylinders (fun S =>
            sumListNat (List.range M) (fun z => if S x y z (3 * M - x - y - z) then 1 else 0))) =
        sumListNat P.oneCylinders (fun S =>
          sumListNat (List.range M) (fun y =>
            sumListNat (List.range M) (fun z => if S x y z (3 * M - x - y - z) then 1 else 0))) := fun x _ =>
      sumListNat_swap (List.range M) P.oneCylinders _
    rw [sumListNat_congr h1, sumListNat_swap]
  have hub : sumListNat P.oneCylinders (fun S => card3D M (fun x y z => S x y z (3 * M - x - y - z))) ≤
      P.oneCylinders.length * c3_max := by
    have hle : sumListNat P.oneCylinders (fun S => card3D M (fun x y z => S x y z (3 * M - x - y - z))) ≤
        sumListNat P.oneCylinders (fun _ => c3_max) := by
      apply sumListNat_le; intro S hS
      apply hcorner
      apply cylinder4_monochromatic_is_cornerFree3D M S (hcyls S hS)
      intro x y z w hx hy hz hw hST
      have hP := (heval x y z w).mpr ⟨S, hS, hST⟩
      rw [hcomp x y z w hx hy hz hw] at hP
      exact of_decide_eq_true hP
    rw [sumListNat_const] at hle; exact hle
  have hmul : P.oneCylinders.length * c3_max ≤ 2 ^ P.depth * c3_max :=
    Nat.mul_le_mul_right c3_max hlen
  omega

/-! ### Part 2: Exact All-`n`, All-`k` Footnote-4 Exponential Separation Wall (`arXiv:2505.01587`)
    3D `U(3,2)` Box Norm vs. 2D `K_{2,k}` & Schatten-`2k` (`C_{2k}`) Grid Norms! -/

/-- The pure 3-party cylinder witness of Footnote 4 (`arXiv:2505.01587`):
    `F_n(x, y, z) := (-1)^{⟨x, y⟩_n + ⟨x, z⟩_n + ⟨y, z⟩_n}` on `(𝔽_2^n)^3`. -/
def footnote4F (n x y z : Nat) : Int :=
  negOnePow (dotF2 n x y + dotF2 n x z + dotF2 n y z)

/-- Unnormalized 3D `U(3, 2)` box (octahedral) norm:
    `‖F‖_{U(3,2)}^8 = ∑_{x0,x1,y0,y1,z0,z1 < N} ∏_{i,j,k ∈ {0,1}} F(x_i, y_j, z_k)`. -/
def box3Norm8 (N : Nat) (F : Nat → Nat → Nat → Int) : Int :=
  sumRangeInt N (fun x0 => sumRangeInt N (fun x1 =>
    sumRangeInt N (fun y0 => sumRangeInt N (fun y1 =>
      (sumRangeInt N (fun z =>
        F x0 y0 z * F x0 y1 z * F x1 y0 z * F x1 y1 z)) ^ 2))))

/-- Unnormalized 2D `K_{2,k}` grid norm (`∑_{x0,x1 < N} (∑_{y < N} M(x0, y) M(x1, y))^k`). -/
def gridNormK2k (N k : Nat) (M : Nat → Nat → Int) : Int :=
  sumRangeInt N (fun x0 => sumRangeInt N (fun x1 =>
    (sumRangeInt N (fun y => M x0 y * M x1 y)) ^ k))

/-- Matrix multiplication `(A * B)(x, z) = ∑_{y < N} A(x, y) B(y, z)` over `ℤ`. -/
def matMul (N : Nat) (A B : Nat → Nat → Int) (x z : Nat) : Int :=
  sumRangeInt N (fun y => A x y * B y z)

/-- Integer matrix power `G^k` on `[0, N) × [0, N)`. -/
def matPow (N : Nat) (G : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => fun x y => if x = y then 1 else 0
  | k + 1 => matMul N G (matPow N G k)

/-- Unnormalized Schatten-`2k` (`C_{2k}` even-cycle) grid norm `Tr((M M^T)^k)` of a 2D matrix `M`. -/
def gridNormSchatten2k (N k : Nat) (M : Nat → Nat → Int) : Int :=
  let G (x0 x1 : Nat) : Int := sumRangeInt N (fun y => M x0 y * M x1 y)
  sumRangeInt N (fun x => matPow N G k x x)

theorem negOnePow_even_mul (k : Nat) : negOnePow (k + k) = 1 := by
  unfold negOnePow
  have : (k + k) % 2 = 0 := by omega
  simp [this]

/-- For EVERY `x0, x1, y0, y1, z`, the 4-term `(x, y)`-rectangle product of `footnote4F n` equals
    `(-1)^{⟨x0 ⊕ x1, y0 ⊕ y1⟩}`, completely INDEPENDENT of `z`! -/
theorem footnote4F_rect_indep_z (n x0 x1 y0 y1 z : Nat) :
    footnote4F n x0 y0 z * footnote4F n x0 y1 z * footnote4F n x1 y0 z * footnote4F n x1 y1 z =
    negOnePow (dotF2 n x0 y0 + dotF2 n x0 y1 + dotF2 n x1 y0 + dotF2 n x1 y1) := by
  unfold footnote4F
  rw [← negOnePow_add, ← negOnePow_add, ← negOnePow_add]
  have hsum :
      dotF2 n x0 y0 + dotF2 n x0 z + dotF2 n y0 z +
      (dotF2 n x0 y1 + dotF2 n x0 z + dotF2 n y1 z) +
      (dotF2 n x1 y0 + dotF2 n x1 z + dotF2 n y0 z) +
      (dotF2 n x1 y1 + dotF2 n x1 z + dotF2 n y1 z) =
      (dotF2 n x0 y0 + dotF2 n x0 y1 + dotF2 n x1 y0 + dotF2 n x1 y1) +
      2 * (dotF2 n x0 z + dotF2 n x1 z + dotF2 n y0 z + dotF2 n y1 z) := by omega
  rw [hsum, negOnePow_add, negOnePow_two_mul, Int.mul_one]

/-- Exact Gram matrix of EVERY 2D slice `M_z(x, y) := footnote4F n x y z`:
    `∑_{y < 2^n} M_z(x0, y) M_z(x1, y) = 2^n · δ_{x0, x1}`! -/
theorem footnote4F_slice_gram_exact (n z x0 x1 : Nat) (hx0 : x0 < 2 ^ n) (hx1 : x1 < 2 ^ n) :
    sumRangeInt (2 ^ n) (fun y => footnote4F n x0 y z * footnote4F n x1 y z) =
    if x0 = x1 then ((2 ^ n : Nat) : Int) else 0 := by
  unfold footnote4F
  have hpt : ∀ y ∈ List.range (2 ^ n),
      negOnePow (dotF2 n x0 y + dotF2 n x0 z + dotF2 n y z) *
      negOnePow (dotF2 n x1 y + dotF2 n x1 z + dotF2 n y z) =
      negOnePow (dotF2 n x0 z + dotF2 n x1 z) * negOnePow (dotF2 n (x0 ^^^ x1) y) := by
    intro y _
    rw [← negOnePow_add]
    have hre : dotF2 n x0 y + dotF2 n x0 z + dotF2 n y z + (dotF2 n x1 y + dotF2 n x1 z + dotF2 n y z) =
        (dotF2 n x0 z + dotF2 n x1 z) + (dotF2 n x0 y + dotF2 n x1 y) + 2 * dotF2 n y z := by omega
    rw [hre, negOnePow_add, negOnePow_two_mul, Int.mul_one, negOnePow_add,
        negOnePow_add (dotF2 n x0 y), ← dotF2_xor_left n x0 x1 y]
  unfold sumRangeInt
  rw [sumListInt_congr hpt, sumListInt_mul_left]
  have hxor_lt : x0 ^^^ x1 < 2 ^ n := Nat.xor_lt_two_pow hx0 hx1
  have horth := walsh_orthogonality n (x0 ^^^ x1) hxor_lt
  change negOnePow (dotF2 n x0 z + dotF2 n x1 z) *
      sumRangeInt (2 ^ n) (fun y => negOnePow (dotF2 n (x0 ^^^ x1) y)) = _
  rw [horth]
  by_cases heq : x0 = x1
  · subst heq
    have hx00 : x0 ^^^ x0 = 0 := Nat.xor_self x0
    rw [hx00]; simp only [ite_true]
    rw [negOnePow_even_mul, Int.one_mul]
  · have hne0 : x0 ^^^ x1 ≠ 0 := by
      intro h0
      have := congrArg (· ^^^ x1) h0
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
      exact heq this
    simp [heq, hne0]

/-- **THEOREM (Footnote-4 `arXiv:2505.01587` Exponential `U(3,2)` vs. `U(2,k)` Separation Wall):**
    For EVERY dimension `n ≥ 1` (`N = 2^n`) and EVERY grid order `k ≥ 1`:
    1. `footnote4F n` is a pure 3-party cylinder product `(-1)^{⟨y,z⟩} · (-1)^{⟨x,z⟩} · (-1)^{⟨x,y⟩}`.
    2. Its 3D `U(3,2)` box norm is **MAXIMAL**: `box3Norm8 N (footnote4F n) = N ^ 6` (normalized `= 1`).
    3. Simultaneously, for EVERY fixed `z < N`, the 2D slice `M_z(x, y) := footnote4F n x y z` has:
       - Exact `K_{2,k}` bipartite grid norm `= N ^ (k + 1)` (normalized `N^{-1}`), AND
       - Exact Schatten-`2k` (`C_{2k}`) grid norm `= N ^ (k + 1)` (normalized `N^{-(k-1)} = 2^{-(k-1)n}`)! -/
theorem footnote4_u3_vs_u2k_exponential_separation (n k : Nat) (hk : 1 ≤ k) :
    let N := 2 ^ n
    (∀ x y z, footnote4F n x y z =
      negOnePow (dotF2 n y z) * negOnePow (dotF2 n x z) * negOnePow (dotF2 n x y)) ∧
    box3Norm8 N (footnote4F n) = (N : Int) ^ 6 ∧
    (∀ z < N, gridNormK2k N k (fun x y => footnote4F n x y z) = (N : Int) ^ (k + 1)) ∧
    (∀ z < N, gridNormSchatten2k N k (fun x y => footnote4F n x y z) = (N : Int) ^ (k + 1)) := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pure 3-party cylinder factorization!
    intro x y z
    unfold footnote4F
    rw [← negOnePow_add, ← negOnePow_add]
    have hre : dotF2 n x y + dotF2 n x z + dotF2 n y z = dotF2 n y z + dotF2 n x z + dotF2 n x y := by omega
    rw [hre]
  · -- (2) Maximal 3D box norm `box3Norm8 N (footnote4F n) = N^6`!
    unfold box3Norm8 sumRangeInt
    have hinner : ∀ x0 ∈ List.range N, ∀ x1 ∈ List.range N,
        ∀ y0 ∈ List.range N, ∀ y1 ∈ List.range N,
        (sumListInt (List.range N) (fun z =>
          footnote4F n x0 y0 z * footnote4F n x0 y1 z * footnote4F n x1 y0 z * footnote4F n x1 y1 z)) ^ 2 =
        (N : Int) * (N : Int) := by
      intro x0 _ x1 _ y0 _ y1 _
      rw [sumListInt_congr (fun z _ => footnote4F_rect_indep_z n x0 x1 y0 y1 z),
          sumListInt_const, List.length_range]
      have hsq : ∀ a : Int, a ^ 2 = a * a := fun a => by simp [Int.pow_succ]
      rw [hsq]
      have hpm : negOnePow (dotF2 n x0 y0 + dotF2 n x0 y1 + dotF2 n x1 y0 + dotF2 n x1 y1) *
          negOnePow (dotF2 n x0 y0 + dotF2 n x0 y1 + dotF2 n x1 y0 + dotF2 n x1 y1) = 1 :=
        negOnePow_mul_self _
      calc ((N : Int) * negOnePow _) * ((N : Int) * negOnePow _)
          = ((N : Int) * (N : Int)) * (negOnePow _ * negOnePow _) := by
            rw [Int.mul_assoc, Int.mul_left_comm (negOnePow _) (N : Int), ← Int.mul_assoc]
        _ = (N : Int) * (N : Int) := by rw [hpm, Int.mul_one]
    rw [sumListInt_congr (fun x0 hx0 =>
          sumListInt_congr (fun x1 hx1 =>
            sumListInt_congr (fun y0 hy0 =>
              sumListInt_congr (fun y1 hy1 => hinner x0 hx0 x1 hx1 y0 hy0 y1 hy1))))]
    rw [sumListInt_const, sumListInt_const, sumListInt_const, sumListInt_const, List.length_range]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  · -- (3) Exact 2D `K_{2,k}` grid norm `= N^{k+1}`!
    intro z _
    unfold gridNormK2k sumRangeInt
    have hrow : ∀ x0 ∈ List.range N,
        sumListInt (List.range N) (fun x1 =>
          (sumListInt (List.range N) (fun y => footnote4F n x0 y z * footnote4F n x1 y z)) ^ k) =
        (N : Int) ^ k := by
      intro x0 hx0
      have hx0lt := List.mem_range.mp hx0
      have hpt : ∀ x1 ∈ List.range N,
          (sumListInt (List.range N) (fun y => footnote4F n x0 y z * footnote4F n x1 y z)) ^ k =
          if x1 = x0 then (N : Int) ^ k else 0 := by
        intro x1 hx1
        have hx1lt := List.mem_range.mp hx1
        have hgram := footnote4F_slice_gram_exact n z x0 x1 hx0lt hx1lt
        change (sumRangeInt (2 ^ n) (fun y => footnote4F n x0 y z * footnote4F n x1 y z)) ^ k = _
        rw [hgram]
        by_cases heq : x1 = x0
        · subst heq; simp [N]
        · have hne : x0 ≠ x1 := fun h => heq h.symm
          simp only [heq, hne, ite_false]
          cases k with
          | zero => omega
          | succ k' => simp [Int.pow_succ]
      rw [sumListInt_congr hpt]
      exact sumListInt_single (List.range N) x0 ((N : Int) ^ k) hx0 List.nodup_range
    rw [sumListInt_congr hrow, sumListInt_const, List.length_range, Int.pow_succ, Int.mul_comm]
  · -- (4) Exact Schatten-`2k` (`C_{2k}`) grid norm `= N^{k+1}`!
    intro z _
    unfold gridNormSchatten2k
    dsimp only
    let G (x0 x1 : Nat) : Int := sumRangeInt N (fun y => footnote4F n x0 y z * footnote4F n x1 y z)
    have hpowG : ∀ m : Nat, ∀ x0 < N, ∀ x1 < N,
        matPow N G m x0 x1 = if x0 = x1 then (N : Int) ^ m else 0 := by
      intro m
      induction m with
      | zero =>
        intro x0 _ x1 _; simp [matPow]
      | succ m ih =>
        intro x0 hx0 x1 hx1
        unfold matPow matMul sumRangeInt
        have hpt : ∀ y ∈ List.range N,
            G x0 y * matPow N G m y x1 =
            if y = x0 then (N : Int) * (if x0 = x1 then (N : Int) ^ m else 0) else 0 := by
          intro y hy
          have hylt := List.mem_range.mp hy
          have hg : G x0 y = if x0 = y then (N : Int) else 0 :=
            footnote4F_slice_gram_exact n z x0 y hx0 hylt
          rw [hg, ih y hylt x1 hx1]
          by_cases hyx : y = x0
          · subst hyx; simp
          · have hne : x0 ≠ y := fun h => hyx h.symm
            simp [hyx, hne]
        rw [sumListInt_congr hpt,
            sumListInt_single (List.range N) x0 _ (List.mem_range.mpr hx0) List.nodup_range]
        by_cases heq : x0 = x1
        · subst heq; simp [Int.pow_succ, Int.mul_comm]
        · simp [heq]
    change sumRangeInt N (fun x => matPow N G k x x) = (N : Int) ^ (k + 1)
    unfold sumRangeInt
    have hdiag : ∀ x ∈ List.range N, matPow N G k x x = (N : Int) ^ k := by
      intro x hx
      rw [hpowG k x (List.mem_range.mp hx) x (List.mem_range.mp hx)]
      simp
    rw [sumListInt_congr hdiag, sumListInt_const, List.length_range, Int.pow_succ, Int.mul_comm]

/-! ### Part 3: Spectral-Positivity-Free Integer Graph & Hypergraph Matrix-Mixing Decoupling -/

/-- Exact integer triangle / 3-matrix trace `∑_{x,y,z < N} f(x,y) g(y,z) h(x,z)`. -/
def triCount (N : Nat) (f g h : Nat → Nat → Int) : Int :=
  sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => f x y * g y z * h x z)))

/-- Exact integer 2D `C_4` (4-cycle / box) norm `∑_{x0,x1,y0,y1 < N} h(x0,y0) h(x0,y1) h(x1,y0) h(x1,y1)`. -/
def box2Norm4 (N : Nat) (h : Nat → Nat → Int) : Int :=
  sumRangeInt N (fun z0 => sumRangeInt N (fun z1 =>
    (sumRangeInt N (fun x => h x z0 * h x z1)) ^ 2))

/-- Exact `L^2` squared Frobenius norm `∑_{x,y < N} f(x,y)^2` of a 2D weight matrix. -/
def frobNorm2 (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRangeInt N (fun x => sumRangeInt N (fun y => f x y * f x y))

/-- Helper: double-sum Cauchy–Schwarz `(∑_{x,y < N} A(x,y) B(x,y))^2 ≤ (∑_{x,y} A^2) (∑_{x,y} B^2)`. -/
theorem cauchy_schwarz_2d (N : Nat) (A B : Nat → Nat → Int) :
    (sumRangeInt N (fun x => sumRangeInt N (fun y => A x y * B x y))) ^ 2 ≤
    sumRangeInt N (fun x => sumRangeInt N (fun y => A x y * A x y)) *
    sumRangeInt N (fun x => sumRangeInt N (fun y => B x y * B x y)) := by
  -- Flatten `List.range N × List.range N` into a single list of pairs `Nat × Nat`!
  let pairs := (List.range N).flatMap (fun x => (List.range N).map (fun y => (x, y)))
  have hflat : ∀ (F : Nat → Nat → Int),
      sumListInt pairs (fun p => F p.1 p.2) =
      sumRangeInt N (fun x => sumRangeInt N (fun y => F x y)) := by
    intro F
    unfold sumRangeInt
    dsimp only [pairs]
    have haux : ∀ (l : List Nat),
        sumListInt (l.flatMap (fun x => (List.range N).map (fun y => (x, y)))) (fun p => F p.1 p.2) =
        sumListInt l (fun x => sumListInt (List.range N) (fun y => F x y)) := by
      intro l
      induction l with
      | nil => simp [sumListInt]
      | cons x xs ih =>
        rw [List.flatMap_cons, sumListInt_append, sumListInt_map, ih, sumListInt_cons]
    exact haux (List.range N)
  have hCS := cauchy_schwarz_int pairs (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  rw [hflat (fun x y => A x y * B x y), hflat (fun x y => A x y * A x y),
      hflat (fun x y => B x y * B x y)] at hCS
  exact hCS

/-- Helper: triple-sum Cauchy–Schwarz over `[0, N)^3`. -/
theorem cauchy_schwarz_3d (N : Nat) (A B : Nat → Nat → Nat → Int) :
    (sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => A x y z * B x y z)))) ^ 2 ≤
    sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => A x y z * A x y z))) *
    sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => B x y z * B x y z))) := by
  let triples := (List.range N).flatMap (fun x =>
    (List.range N).flatMap (fun y => (List.range N).map (fun z => (x, (y, z)))))
  have hflat : ∀ (F : Nat → Nat → Nat → Int),
      sumListInt triples (fun p => F p.1 p.2.1 p.2.2) =
      sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z => F x y z))) := by
    intro F; unfold sumRangeInt; dsimp only [triples]
    have h2 : ∀ (x : Nat) (ly : List Nat),
        sumListInt (ly.flatMap (fun y => (List.range N).map (fun z => (x, (y, z)))))
          (fun p => F p.1 p.2.1 p.2.2) =
        sumListInt ly (fun y => sumListInt (List.range N) (fun z => F x y z)) := by
      intro x ly; induction ly with
      | nil => simp [sumListInt]
      | cons y ys ih => rw [List.flatMap_cons, sumListInt_append, sumListInt_map, ih, sumListInt_cons]
    have h1 : ∀ (lx : List Nat),
        sumListInt (lx.flatMap (fun x => (List.range N).flatMap (fun y => (List.range N).map (fun z => (x, (y, z))))))
          (fun p => F p.1 p.2.1 p.2.2) =
        sumListInt lx (fun x => sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z => F x y z))) := by
      intro lx; induction lx with
      | nil => simp [sumListInt]
      | cons x xs ih => rw [List.flatMap_cons, sumListInt_append, h2 x (List.range N), ih, sumListInt_cons]
    exact h1 (List.range N)
  have hCS := cauchy_schwarz_int triples (fun p => A p.1 p.2.1 p.2.2) (fun p => B p.1 p.2.1 p.2.2)
  rw [hflat (fun x y z => A x y z * B x y z), hflat (fun x y z => A x y z * A x y z),
      hflat (fun x y z => B x y z * B x y z)] at hCS
  exact hCS

/-- Helper: 4-fold sum Cauchy–Schwarz over `[0, N)^4`. -/
theorem cauchy_schwarz_4d (N : Nat) (A B : Nat → Nat → Nat → Nat → Int) :
    (sumRangeInt N (fun a => sumRangeInt N (fun b => sumRangeInt N (fun c => sumRangeInt N (fun d =>
      A a b c d * B a b c d))))) ^ 2 ≤
    sumRangeInt N (fun a => sumRangeInt N (fun b => sumRangeInt N (fun c => sumRangeInt N (fun d =>
      A a b c d * A a b c d)))) *
    sumRangeInt N (fun a => sumRangeInt N (fun b => sumRangeInt N (fun c => sumRangeInt N (fun d =>
      B a b c d * B a b c d)))) := by
  let quads := (List.range N).flatMap (fun a =>
    (List.range N).flatMap (fun b =>
      (List.range N).flatMap (fun c => (List.range N).map (fun d => (a, (b, (c, d)))))))
  have hflat : ∀ (F : Nat → Nat → Nat → Nat → Int),
      sumListInt quads (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) =
      sumRangeInt N (fun a => sumRangeInt N (fun b => sumRangeInt N (fun c => sumRangeInt N (fun d => F a b c d)))) := by
    intro F; unfold sumRangeInt; dsimp only [quads]
    have h3 : ∀ (a b : Nat) (lc : List Nat),
        sumListInt (lc.flatMap (fun c => (List.range N).map (fun d => (a, (b, (c, d))))))
          (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) =
        sumListInt lc (fun c => sumListInt (List.range N) (fun d => F a b c d)) := by
      intro a b lc; induction lc with
      | nil => simp [sumListInt]
      | cons c cs ih => rw [List.flatMap_cons, sumListInt_append, sumListInt_map, ih, sumListInt_cons]
    have h2 : ∀ (a : Nat) (lb : List Nat),
        sumListInt (lb.flatMap (fun b => (List.range N).flatMap (fun c => (List.range N).map (fun d => (a, (b, (c, d)))))))
          (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) =
        sumListInt lb (fun b => sumListInt (List.range N) (fun c => sumListInt (List.range N) (fun d => F a b c d))) := by
      intro a lb; induction lb with
      | nil => simp [sumListInt]
      | cons b bs ih => rw [List.flatMap_cons, sumListInt_append, h3 a b (List.range N), ih, sumListInt_cons]
    have h1 : ∀ (la : List Nat),
        sumListInt (la.flatMap (fun a => (List.range N).flatMap (fun b => (List.range N).flatMap (fun c => (List.range N).map (fun d => (a, (b, (c, d))))))))
          (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) =
        sumListInt la (fun a => sumListInt (List.range N) (fun b => sumListInt (List.range N) (fun c => sumListInt (List.range N) (fun d => F a b c d)))) := by
      intro la; induction la with
      | nil => simp [sumListInt]
      | cons a as ih => rw [List.flatMap_cons, sumListInt_append, h2 a (List.range N), ih, sumListInt_cons]
    exact h1 (List.range N)
  have hCS := cauchy_schwarz_int quads (fun p => A p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => B p.1 p.2.1 p.2.2.1 p.2.2.2)
  rw [hflat (fun a b c d => A a b c d * B a b c d), hflat (fun a b c d => A a b c d * A a b c d),
      hflat (fun a b c d => B a b c d * B a b c d)] at hCS
  exact hCS

/-- **THEOREM (Spectral-Positivity-Free Integer Triangle `K_3` ↔ `C_4` Box-Norm Decoupling):**
    For ANY integer matrices `f, g, h : Nat → Nat → Int` (zero symmetry, zero PSD, zero eigenvalues,
    zero boundedness assumption!):
    `(triCount N f g h) ^ 4 ≤ (frobNorm2 N f) ^ 2 * box2Norm4 N g * box2Norm4 N h`! -/
theorem graph_k3_c4_box_mixing_bound (N : Nat) (f g h : Nat → Nat → Int) :
    (triCount N f g h) ^ 4 ≤ (frobNorm2 N f) ^ 2 * box2Norm4 N g * box2Norm4 N h := by
  let S (x y : Nat) : Int := sumRangeInt N (fun z => g y z * h x z)
  have hT_eq : triCount N f g h = sumRangeInt N (fun x => sumRangeInt N (fun y => f x y * S x y)) := by
    unfold triCount sumRangeInt
    apply sumListInt_congr; intro x _
    apply sumListInt_congr; intro y _
    dsimp only [S]; unfold sumRangeInt
    rw [← sumListInt_mul_left]
    apply sumListInt_congr; intro z _
    rw [Int.mul_assoc]
  -- Step 1: CS over `(x, y)` gives `T^2 ≤ frobNorm2 f * ∑_{x,y} S(x,y)^2`!
  have hstep1 : (triCount N f g h) ^ 2 ≤
      frobNorm2 N f * sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y)) := by
    rw [hT_eq]; exact cauchy_schwarz_2d N f S
  -- Step 2: Expand `∑_{x,y} S(x,y)^2 = ∑_{z0,z1} (∑_y g(y,z0) g(y,z1)) * (∑_x h(x,z0) h(x,z1))`!
  let Gg (z0 z1 : Nat) : Int := sumRangeInt N (fun y => g y z0 * g y z1)
  let Gh (z0 z1 : Nat) : Int := sumRangeInt N (fun x => h x z0 * h x z1)
  have hS_exp : sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y)) =
      sumRangeInt N (fun z0 => sumRangeInt N (fun z1 => Gg z0 z1 * Gh z0 z1)) := by
    dsimp only [S, Gg, Gh]; unfold sumRangeInt
    have hexp : ∀ x ∈ List.range N, ∀ y ∈ List.range N,
        sumListInt (List.range N) (fun z0 => g y z0 * h x z0) *
        sumListInt (List.range N) (fun z1 => g y z1 * h x z1) =
        sumListInt (List.range N) (fun z0 => sumListInt (List.range N) (fun z1 =>
          (g y z0 * g y z1) * (h x z0 * h x z1))) := by
      intro x _ y _
      rw [← sumListInt_mul_right]
      apply sumListInt_congr; intro z0 _
      rw [← sumListInt_mul_left]
      apply sumListInt_congr; intro z1 _
      calc (g y z0 * h x z0) * (g y z1 * h x z1)
          = g y z0 * (h x z0 * (g y z1 * h x z1)) := Int.mul_assoc _ _ _
        _ = g y z0 * (g y z1 * (h x z0 * h x z1)) := by rw [Int.mul_left_comm (h x z0)]
        _ = (g y z0 * g y z1) * (h x z0 * h x z1) := (Int.mul_assoc _ _ _).symm
    rw [sumListInt_congr (fun x hx => sumListInt_congr (fun y hy => hexp x hx y hy))]
    -- Swap `(x, y)` inside `(z0, z1)`!
    have hsw1 : ∀ x ∈ List.range N,
        sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z0 =>
          sumListInt (List.range N) (fun z1 => (g y z0 * g y z1) * (h x z0 * h x z1)))) =
        sumListInt (List.range N) (fun z0 => sumListInt (List.range N) (fun z1 =>
          sumListInt (List.range N) (fun y => g y z0 * g y z1) * (h x z0 * h x z1))) := by
      intro x _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro z0 _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro z1 _
      rw [sumListInt_mul_right]
    rw [sumListInt_congr hsw1, sumListInt_swap]
    apply sumListInt_congr; intro z0 _
    rw [sumListInt_swap]
    apply sumListInt_congr; intro z1 _
    rw [sumListInt_mul_left]
  -- Step 3: CS over `(z0, z1)` gives `(∑_{x,y} S^2)^2 ≤ box2Norm4 g * box2Norm4 h`!
  have hstep2 : (sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y))) ^ 2 ≤
      box2Norm4 N g * box2Norm4 N h := by
    rw [hS_exp]
    have hCS := cauchy_schwarz_2d N Gg Gh
    have hsq : ∀ (F : Nat → Nat → Int),
        sumRangeInt N (fun z0 => sumRangeInt N (fun z1 => F z0 z1 * F z0 z1)) =
        sumRangeInt N (fun z0 => sumRangeInt N (fun z1 => (F z0 z1) ^ 2)) := by
      intro F; unfold sumRangeInt
      apply sumListInt_congr; intro z0 _; apply sumListInt_congr; intro z1 _
      simp [Int.pow_succ]
    rw [hsq Gg, hsq Gh] at hCS
    exact hCS
  -- Square Step 1 and combine with Step 2!
  have hT2_nn : 0 ≤ (triCount N f g h) ^ 2 := by
    have : (triCount N f g h) ^ 2 = triCount N f g h * triCount N f g h := by simp [Int.pow_succ]
    rw [this]; exact int_mul_self_nonneg _
  have hF_nn : 0 ≤ frobNorm2 N f :=
    sumListInt_nonneg (fun x _ => sumListInt_nonneg (fun y _ => int_mul_self_nonneg _))
  have hF2_nn : 0 ≤ (frobNorm2 N f) ^ 2 := by
    have : (frobNorm2 N f) ^ 2 = frobNorm2 N f * frobNorm2 N f := by simp [Int.pow_succ]
    rw [this]; exact int_mul_self_nonneg _
  have hS2_nn : 0 ≤ sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y)) :=
    sumListInt_nonneg (fun x _ => sumListInt_nonneg (fun y _ => int_mul_self_nonneg _))
  have hRHS1_nn : 0 ≤ frobNorm2 N f * sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y)) :=
    Int.mul_nonneg hF_nn hS2_nn
  have hsq1 : (triCount N f g h) ^ 4 ≤
      (frobNorm2 N f) ^ 2 * (sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y))) ^ 2 := by
    have hmul := Int.le_trans (Int.mul_le_mul_of_nonneg_left hstep1 hT2_nn)
                              (Int.mul_le_mul_of_nonneg_right hstep1 hRHS1_nn)
    have hL : (triCount N f g h) ^ 2 * (triCount N f g h) ^ 2 = (triCount N f g h) ^ 4 := by
      simp [Int.pow_succ, Int.mul_assoc]
    have hR : (frobNorm2 N f * sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y))) *
        (frobNorm2 N f * sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y))) =
        (frobNorm2 N f) ^ 2 * (sumRangeInt N (fun x => sumRangeInt N (fun y => S x y * S x y))) ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.mul_assoc, Int.mul_left_comm (sumRangeInt N _) (frobNorm2 N f), ← Int.mul_assoc]
    rw [hL, hR] at hmul; exact hmul
  have hstep3 := Int.mul_le_mul_of_nonneg_left hstep2 hF2_nn
  rw [← Int.mul_assoc] at hstep3
  exact Int.le_trans hsq1 hstep3

/-- Universal comparison `box2Norm4 N g ≤ (frobNorm2 N g) ^ 2` (1-line Cauchy–Schwarz). -/
theorem box2Norm4_le_frobNorm2_sq (N : Nat) (g : Nat → Nat → Int) :
    box2Norm4 N g ≤ (frobNorm2 N g) ^ 2 := by
  unfold box2Norm4 frobNorm2
  have hle : sumRangeInt N (fun z0 => sumRangeInt N (fun z1 =>
      (sumRangeInt N (fun y => g y z0 * g y z1)) ^ 2)) ≤
      sumRangeInt N (fun z0 => sumRangeInt N (fun z1 =>
        sumRangeInt N (fun y => g y z0 * g y z0) * sumRangeInt N (fun y => g y z1 * g y z1))) := by
    unfold sumRangeInt
    apply sumListInt_le; intro z0 _
    apply sumListInt_le; intro z1 _
    exact cauchy_schwarz_int (List.range N) (fun y => g y z0) (fun y => g y z1)
  have hfac : sumRangeInt N (fun z0 => sumRangeInt N (fun z1 =>
      sumRangeInt N (fun y => g y z0 * g y z0) * sumRangeInt N (fun y => g y z1 * g y z1))) =
      (sumRangeInt N (fun x => sumRangeInt N (fun y => g x y * g x y))) ^ 2 := by
    unfold sumRangeInt
    have hsw : sumListInt (List.range N) (fun z0 => sumListInt (List.range N) (fun y => g y z0 * g y z0)) =
        sumListInt (List.range N) (fun x => sumListInt (List.range N) (fun y => g x y * g x y)) :=
      sumListInt_swap (List.range N) (List.range N) (fun z0 y => g y z0 * g y z0)
    have h1 : ∀ z0 ∈ List.range N,
        sumListInt (List.range N) (fun z1 =>
          sumListInt (List.range N) (fun y => g y z0 * g y z0) *
          sumListInt (List.range N) (fun y => g y z1 * g y z1)) =
        sumListInt (List.range N) (fun y => g y z0 * g y z0) *
          sumListInt (List.range N) (fun z1 => sumListInt (List.range N) (fun y => g y z1 * g y z1)) :=
      fun z0 _ => sumListInt_mul_left _ _ _
    rw [sumListInt_congr h1, sumListInt_mul_right, hsw]
    simp [Int.pow_succ]
  rw [← hfac]; exact hle

/-- Corollary: `L^2` × `C_4` single-kernel graph triangle mixing bound (ZERO eigenvalues!). -/
theorem graph_k3_l2_c4_mixing_bound (N : Nat) (f g h : Nat → Nat → Int) :
    (triCount N f g h) ^ 4 ≤ (frobNorm2 N f) ^ 2 * (frobNorm2 N g) ^ 2 * box2Norm4 N h := by
  have h1 := graph_k3_c4_box_mixing_bound N f g h
  have h2 := box2Norm4_le_frobNorm2_sq N g
  have hF2_nn : 0 ≤ (frobNorm2 N f) ^ 2 := by
    have : (frobNorm2 N f) ^ 2 = frobNorm2 N f * frobNorm2 N f := by simp [Int.pow_succ]
    rw [this]; exact int_mul_self_nonneg _
  have hB_nn : 0 ≤ box2Norm4 N h :=
    sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ => by
      have : ∀ a : Int, a ^ 2 = a * a := fun a => by simp [Int.pow_succ]
      rw [this]; exact int_mul_self_nonneg _))
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h2 hF2_nn) hB_nn
  exact Int.le_trans h1 h3

/-- **THEOREM (Babai–Nisan–Szegedy 3-NOF Cylinder Discrepancy ↔ 3D `U(3,2)` Box-Norm Bound):**
    For ANY 3-tensor `F : Nat → Nat → Nat → Int` and ANY 2D cylinder faces `a, b, c : Nat → Nat → Int`
    satisfying `a(y,z)^2 ≤ 1`, `b(x,z)^2 ≤ 1`, `c(x,y)^2 ≤ 1`:
    `(∑_{x,y,z < N} F(x, y, z) · a(y, z) · b(x, z) · c(x, y)) ^ 8 ≤ N ^ 18 · box3Norm8 N F`!
    (Sharp equality holds for `footnote4F` at EVERY `n ≥ 1`!) -/
theorem nof3_cylinder_discrepancy_box3_bound (N : Nat)
    (F : Nat → Nat → Nat → Int) (a b c : Nat → Nat → Int)
    (ha : ∀ y < N, ∀ z < N, a y z * a y z ≤ 1)
    (hb : ∀ x < N, ∀ z < N, b x z * b x z ≤ 1)
    (hc : ∀ x < N, ∀ y < N, c x y * c x y ≤ 1) :
    (sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z =>
      F x y z * a y z * b x z * c x y)))) ^ 8 ≤
    (N : Int) ^ 18 * box3Norm8 N F := by
  let T := sumRangeInt N (fun x => sumRangeInt N (fun y => sumRangeInt N (fun z =>
    F x y z * a y z * b x z * c x y)))
  let S1 (y z : Nat) : Int := sumRangeInt N (fun x => F x y z * b x z * c x y)
  let S2 (x0 x1 z : Nat) : Int := sumRangeInt N (fun y =>
    F x0 y z * F x1 y z * c x0 y * c x1 y)
  let S3 (x0 x1 y0 y1 : Nat) : Int := sumRangeInt N (fun z =>
    F x0 y0 z * F x0 y1 z * F x1 y0 z * F x1 y1 z)
  have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by simp [Int.pow_succ]
  -- Step 1: Eliminate `a(y, z)` by 2D Cauchy–Schwarz over `(y, z)`!
  have h1 : T ^ 2 ≤ (N : Int) ^ 2 * sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)) := by
    have hT_re : T = sumRangeInt N (fun y => sumRangeInt N (fun z => a y z * S1 y z)) := by
      dsimp only [T, S1]; unfold sumRangeInt
      rw [sumListInt_swap]
      apply sumListInt_congr; intro y _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro z _
      rw [← sumListInt_mul_left]
      apply sumListInt_congr; intro x _
      calc F x y z * a y z * b x z * c x y
          = (F x y z * a y z) * (b x z * c x y) := Int.mul_assoc _ _ _
        _ = (a y z * F x y z) * (b x z * c x y) := by rw [Int.mul_comm (F x y z) (a y z)]
        _ = a y z * (F x y z * (b x z * c x y)) := Int.mul_assoc _ _ _
        _ = a y z * (F x y z * b x z * c x y) := by rw [← Int.mul_assoc (F x y z)]
    rw [hT_re]
    have hCS := cauchy_schwarz_2d N a S1
    have ha_le : sumRangeInt N (fun y => sumRangeInt N (fun z => a y z * a y z)) ≤ (N : Int) ^ 2 := by
      unfold sumRangeInt
      have hle : sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun z => a y z * a y z)) ≤
          sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ => (1 : Int))) :=
        sumListInt_le (fun y hy => sumListInt_le (fun z hz => ha y (List.mem_range.mp hy) z (List.mem_range.mp hz)))
      rw [sumListInt_const, sumListInt_const, List.length_range, Int.mul_one] at hle
      simpa [Int.pow_succ] using hle
    have hS1_nn : 0 ≤ sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)) :=
      sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ => int_mul_self_nonneg _))
    exact Int.le_trans hCS (Int.mul_le_mul_of_nonneg_right ha_le hS1_nn)
  -- Step 2: Expand `∑_{y,z} S1(y,z)^2 = ∑_{x0,x1,z} (b(x0,z) b(x1,z)) * S2(x0,x1,z)` and eliminate `b` by 3D CS!
  have h2 : (sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) ^ 2 ≤
      (N : Int) ^ 3 * sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
        S2 x0 x1 z * S2 x0 x1 z))) := by
    have hexp : sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)) =
        sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
          (b x0 z * b x1 z) * S2 x0 x1 z))) := by
      dsimp only [S1, S2]; unfold sumRangeInt
      have hpt : ∀ y ∈ List.range N, ∀ z ∈ List.range N,
          sumListInt (List.range N) (fun x0 => F x0 y z * b x0 z * c x0 y) *
          sumListInt (List.range N) (fun x1 => F x1 y z * b x1 z * c x1 y) =
          sumListInt (List.range N) (fun x0 => sumListInt (List.range N) (fun x1 =>
            (b x0 z * b x1 z) * (F x0 y z * F x1 y z * c x0 y * c x1 y))) := by
        intro y _ z _
        rw [← sumListInt_mul_right]
        apply sumListInt_congr; intro x0 _
        rw [← sumListInt_mul_left]
        apply sumListInt_congr; intro x1 _
        -- Commutative/associative regrouping of 6 factors
        have hre : (F x0 y z * b x0 z * c x0 y) * (F x1 y z * b x1 z * c x1 y) =
            (b x0 z * b x1 z) * (F x0 y z * F x1 y z * c x0 y * c x1 y) := by
          calc (F x0 y z * b x0 z * c x0 y) * (F x1 y z * b x1 z * c x1 y)
              = (b x0 z * (F x0 y z * c x0 y)) * (b x1 z * (F x1 y z * c x1 y)) := by
                congr 1
                · rw [Int.mul_comm (F x0 y z) (b x0 z), Int.mul_assoc]
                · rw [Int.mul_comm (F x1 y z) (b x1 z), Int.mul_assoc]
            _ = (b x0 z * b x1 z) * ((F x0 y z * c x0 y) * (F x1 y z * c x1 y)) := by
                rw [Int.mul_assoc, Int.mul_left_comm (F x0 y z * c x0 y) (b x1 z), ← Int.mul_assoc]
            _ = (b x0 z * b x1 z) * (F x0 y z * F x1 y z * c x0 y * c x1 y) := by
                congr 1
                calc (F x0 y z * c x0 y) * (F x1 y z * c x1 y)
                    = (F x0 y z * F x1 y z) * (c x0 y * c x1 y) := by
                      rw [Int.mul_assoc, Int.mul_left_comm (c x0 y) (F x1 y z), ← Int.mul_assoc]
                  _ = F x0 y z * F x1 y z * c x0 y * c x1 y := (Int.mul_assoc _ _ _).symm
        exact hre
      rw [sumListInt_congr (fun y hy => sumListInt_congr (fun z hz => hpt y hy z hz))]
      -- Swap `y` all the way inside `(x0, x1, z)`!
      rw [sumListInt_swap]
      have hsw_z : ∀ z ∈ List.range N,
          sumListInt (List.range N) (fun y => sumListInt (List.range N) (fun x0 =>
            sumListInt (List.range N) (fun x1 => (b x0 z * b x1 z) * (F x0 y z * F x1 y z * c x0 y * c x1 y)))) =
          sumListInt (List.range N) (fun x0 => sumListInt (List.range N) (fun x1 =>
            (b x0 z * b x1 z) * sumListInt (List.range N) (fun y => F x0 y z * F x1 y z * c x0 y * c x1 y))) := by
        intro z _
        rw [sumListInt_swap]
        apply sumListInt_congr; intro x0 _
        rw [sumListInt_swap]
        apply sumListInt_congr; intro x1 _
        rw [sumListInt_mul_left]
      rw [sumListInt_congr hsw_z, sumListInt_swap]
      apply sumListInt_congr; intro x0 _
      rw [sumListInt_swap]
    rw [hexp]
    have hCS := cauchy_schwarz_3d N (fun x0 x1 z => b x0 z * b x1 z) S2
    have hb_le : sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
        (b x0 z * b x1 z) * (b x0 z * b x1 z)))) ≤ (N : Int) ^ 3 := by
      unfold sumRangeInt
      have hle : sumListInt (List.range N) (fun x0 => sumListInt (List.range N) (fun x1 =>
          sumListInt (List.range N) (fun z => (b x0 z * b x1 z) * (b x0 z * b x1 z)))) ≤
          sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ =>
            sumListInt (List.range N) (fun _ => (1 : Int)))) := by
        apply sumListInt_le; intro x0 hx0
        apply sumListInt_le; intro x1 hx1
        apply sumListInt_le; intro z hz
        have hre : (b x0 z * b x1 z) * (b x0 z * b x1 z) = (b x0 z * b x0 z) * (b x1 z * b x1 z) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b x1 z) (b x0 z), ← Int.mul_assoc]
        rw [hre]
        have h0 := hb x0 (List.mem_range.mp hx0) z (List.mem_range.mp hz)
        have h1 := hb x1 (List.mem_range.mp hx1) z (List.mem_range.mp hz)
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 (int_mul_self_nonneg _)) (by omega)
      rw [sumListInt_const, sumListInt_const, sumListInt_const, List.length_range, Int.mul_one] at hle
      simpa [Int.pow_succ, Int.mul_assoc] using hle
    have hS2_nn : 0 ≤ sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z => S2 x0 x1 z * S2 x0 x1 z))) :=
      sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ => int_mul_self_nonneg _)))
    exact Int.le_trans hCS (Int.mul_le_mul_of_nonneg_right hb_le hS2_nn)
  -- Step 3: Expand `∑_{x0,x1,z} S2(x0,x1,z)^2 = ∑_{x0,x1,y0,y1} (c00 c01 c10 c11) * S3(x0,x1,y0,y1)`
  -- and eliminate `c` by 4D Cauchy–Schwarz!
  have h3 : (sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
      S2 x0 x1 z * S2 x0 x1 z)))) ^ 2 ≤ (N : Int) ^ 4 * box3Norm8 N F := by
    have hexp : sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
        S2 x0 x1 z * S2 x0 x1 z))) =
        sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun y0 => sumRangeInt N (fun y1 =>
          (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) * S3 x0 x1 y0 y1)))) := by
      dsimp only [S2, S3]; unfold sumRangeInt
      apply sumListInt_congr; intro x0 _
      apply sumListInt_congr; intro x1 _
      have hpt : ∀ z ∈ List.range N,
          sumListInt (List.range N) (fun y0 => F x0 y0 z * F x1 y0 z * c x0 y0 * c x1 y0) *
          sumListInt (List.range N) (fun y1 => F x0 y1 z * F x1 y1 z * c x0 y1 * c x1 y1) =
          sumListInt (List.range N) (fun y0 => sumListInt (List.range N) (fun y1 =>
            (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) * (F x0 y0 z * F x0 y1 z * F x1 y0 z * F x1 y1 z))) := by
        intro z _
        rw [← sumListInt_mul_right]
        apply sumListInt_congr; intro y0 _
        rw [← sumListInt_mul_left]
        apply sumListInt_congr; intro y1 _
        calc (F x0 y0 z * F x1 y0 z * c x0 y0 * c x1 y0) * (F x0 y1 z * F x1 y1 z * c x0 y1 * c x1 y1)
            = ((F x0 y0 z * F x1 y0 z) * (c x0 y0 * c x1 y0)) *
              ((F x0 y1 z * F x1 y1 z) * (c x0 y1 * c x1 y1)) := by
              rw [Int.mul_assoc (F x0 y0 z * F x1 y0 z), Int.mul_assoc (F x0 y1 z * F x1 y1 z)]
          _ = ((F x0 y0 z * F x1 y0 z) * (F x0 y1 z * F x1 y1 z)) *
              ((c x0 y0 * c x1 y0) * (c x0 y1 * c x1 y1)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (c x0 y0 * c x1 y0) (F x0 y1 z * F x1 y1 z), ← Int.mul_assoc]
          _ = (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) * (F x0 y0 z * F x0 y1 z * F x1 y0 z * F x1 y1 z) := by
              rw [Int.mul_comm]
              congr 1
              · rw [← Int.mul_assoc]
              · calc (F x0 y0 z * F x1 y0 z) * (F x0 y1 z * F x1 y1 z)
                    = (F x0 y0 z * F x0 y1 z) * (F x1 y0 z * F x1 y1 z) := by
                      rw [Int.mul_assoc, Int.mul_left_comm (F x1 y0 z) (F x0 y1 z), ← Int.mul_assoc]
                  _ = F x0 y0 z * F x0 y1 z * F x1 y0 z * F x1 y1 z := (Int.mul_assoc _ _ _).symm
      rw [sumListInt_congr hpt, sumListInt_swap]
      apply sumListInt_congr; intro y0 _
      rw [sumListInt_swap]
      apply sumListInt_congr; intro y1 _
      rw [sumListInt_mul_left]
    rw [hexp]
    have hCS := cauchy_schwarz_4d N (fun x0 x1 y0 y1 => c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) S3
    have hc_le : sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun y0 => sumRangeInt N (fun y1 =>
        (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) * (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1))))) ≤ (N : Int) ^ 4 := by
      unfold sumRangeInt
      have hle : sumListInt (List.range N) (fun x0 => sumListInt (List.range N) (fun x1 =>
          sumListInt (List.range N) (fun y0 => sumListInt (List.range N) (fun y1 =>
            (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1) * (c x0 y0 * c x1 y0 * c x0 y1 * c x1 y1))))) ≤
          sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ =>
            sumListInt (List.range N) (fun _ => sumListInt (List.range N) (fun _ => (1 : Int))))) := by
        apply sumListInt_le; intro x0 hx0
        apply sumListInt_le; intro x1 hx1
        apply sumListInt_le; intro y0 hy0
        apply sumListInt_le; intro y1 hy1
        have h4sq : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by
          rw [Int.mul_assoc, Int.mul_left_comm v u v, ← Int.mul_assoc]
        rw [h4sq, h4sq, h4sq]
        have h00 := hc x0 (List.mem_range.mp hx0) y0 (List.mem_range.mp hy0)
        have h10 := hc x1 (List.mem_range.mp hx1) y0 (List.mem_range.mp hy0)
        have h01 := hc x0 (List.mem_range.mp hx0) y1 (List.mem_range.mp hy1)
        have h11 := hc x1 (List.mem_range.mp hx1) y1 (List.mem_range.mp hy1)
        have hnn00 := int_mul_self_nonneg (c x0 y0)
        have hnn10 := int_mul_self_nonneg (c x1 y0)
        have hnn01 := int_mul_self_nonneg (c x0 y1)
        have hp1 : (c x0 y0 * c x0 y0) * (c x1 y0 * c x1 y0) ≤ 1 :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left h10 hnn00) (by omega)
        have hp1_nn : 0 ≤ (c x0 y0 * c x0 y0) * (c x1 y0 * c x1 y0) := Int.mul_nonneg hnn00 hnn10
        have hp2 : ((c x0 y0 * c x0 y0) * (c x1 y0 * c x1 y0)) * (c x0 y1 * c x0 y1) ≤ 1 :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left h01 hp1_nn) (by omega)
        have hp2_nn : 0 ≤ ((c x0 y0 * c x0 y0) * (c x1 y0 * c x1 y0)) * (c x0 y1 * c x0 y1) :=
          Int.mul_nonneg hp1_nn hnn01
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h11 hp2_nn) (by omega)
      rw [sumListInt_const, sumListInt_const, sumListInt_const, sumListInt_const,
          List.length_range, Int.mul_one] at hle
      simpa [Int.pow_succ, Int.mul_assoc] using hle
    have hB_eq : sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun y0 => sumRangeInt N (fun y1 =>
        S3 x0 x1 y0 y1 * S3 x0 x1 y0 y1)))) = box3Norm8 N F := by
      unfold box3Norm8 sumRangeInt
      apply sumListInt_congr; intro x0 _; apply sumListInt_congr; intro x1 _
      apply sumListInt_congr; intro y0 _; apply sumListInt_congr; intro y1 _
      rw [hsq]; rfl
    rw [hB_eq] at hCS
    have hB_nn : 0 ≤ box3Norm8 N F :=
      sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ =>
        sumListInt_nonneg (fun _ _ => sumListInt_nonneg (fun _ _ => by rw [hsq]; exact int_mul_self_nonneg _))))
    exact Int.le_trans hCS (Int.mul_le_mul_of_nonneg_right hc_le hB_nn)
  -- Chain Step 1 (`^4`), Step 2 (`^2`), and Step 3 (`^1`): `T^8 ≤ N^8 · (N^3)^2 · N^4 · box3Norm8 = N^18 · box3Norm8`!
  have hN_nn : (0 : Int) ≤ (N : Int) := by omega
  have hpow_nn : ∀ m : Nat, (0 : Int) ≤ (N : Int) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hN_nn
  have hsq_mono : ∀ x y : Int, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun x y hx hxy => by
    rw [hsq, hsq]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hx)
                       (Int.mul_le_mul_of_nonneg_right hxy (Int.le_trans hx hxy))
  have hT2_nn : 0 ≤ T ^ 2 := by rw [hsq]; exact int_mul_self_nonneg _
  -- `T^4 ≤ N^4 · (∑ S1^2)^2 ≤ N^7 · (∑ S2^2)`!
  have hT4 : T ^ 4 ≤ (N : Int) ^ 7 * sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z =>
      S2 x0 x1 z * S2 x0 x1 z))) := by
    have h1sq := hsq_mono _ _ hT2_nn h1
    have hL : (T ^ 2) ^ 2 = T ^ 4 := by simp [Int.pow_succ, Int.mul_assoc]
    have hR : ((N : Int) ^ 2 * sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) ^ 2 =
        (N : Int) ^ 4 * (sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) ^ 2 := by
      rw [hsq, hsq, hsq]
      calc ((N : Int) * (N : Int) * sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) *
           ((N : Int) * (N : Int) * sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)))
          = ((N : Int) * (N : Int) * ((N : Int) * (N : Int))) *
            (sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)) *
             sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) := by
            rw [Int.mul_assoc, Int.mul_left_comm (sumRangeInt N _) ((N : Int) * (N : Int)), ← Int.mul_assoc]
        _ = (N : Int) ^ 4 * (sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z)) *
             sumRangeInt N (fun y => sumRangeInt N (fun z => S1 y z * S1 y z))) := by
            simp [Int.pow_succ, Int.mul_assoc]
    rw [hL, hR] at h1sq
    have hcomb := Int.le_trans h1sq (Int.mul_le_mul_of_nonneg_left h2 (hpow_nn 4))
    have h7 : (N : Int) ^ 4 * ((N : Int) ^ 3 * sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z => S2 x0 x1 z * S2 x0 x1 z)))) =
        (N : Int) ^ 7 * sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z => S2 x0 x1 z * S2 x0 x1 z))) := by
      rw [← Int.mul_assoc, ← Int.pow_add]
    rw [h7] at hcomb; exact hcomb
  -- `T^8 ≤ N^14 · (∑ S2^2)^2 ≤ N^18 · box3Norm8 N F`!
  have hT4_nn : 0 ≤ T ^ 4 := by
    have : T ^ 4 = (T ^ 2) ^ 2 := by simp [Int.pow_succ, Int.mul_assoc]
    rw [this, hsq]; exact int_mul_self_nonneg _
  have hT8_1 := hsq_mono _ _ hT4_nn hT4
  have hL8 : (T ^ 4) ^ 2 = T ^ 8 := by simp [Int.pow_succ, Int.mul_assoc]
  have hR8 : ((N : Int) ^ 7 * sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z => S2 x0 x1 z * S2 x0 x1 z)))) ^ 2 =
      (N : Int) ^ 14 * (sumRangeInt N (fun x0 => sumRangeInt N (fun x1 => sumRangeInt N (fun z => S2 x0 x1 z * S2 x0 x1 z)))) ^ 2 := by
    rw [hsq, hsq]
    have h14 : (N : Int) ^ 7 * (N : Int) ^ 7 = (N : Int) ^ 14 := by rw [← Int.pow_add]
    rw [Int.mul_assoc, Int.mul_left_comm (sumRangeInt N _) ((N : Int) ^ 7), ← Int.mul_assoc, h14]
  rw [hL8, hR8] at hT8_1
  have hT8_2 := Int.le_trans hT8_1 (Int.mul_le_mul_of_nonneg_left h3 (hpow_nn 14))
  have h18 : (N : Int) ^ 14 * ((N : Int) ^ 4 * box3Norm8 N F) = (N : Int) ^ 18 * box3Norm8 N F := by
    rw [← Int.mul_assoc, ← Int.pow_add]
  rw [h18] at hT8_2
  exact hT8_2

end OmniFrontier.NOFGridNorm
