import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational definitions for complete positivity and equilibrium realizations

Core finite-state CTMC definitions (conservative row generators, stationarity, detailed balance,
reciprocity, entropy production, Dirichlet forms) and cone definitions (completely positive
matrices `CP_m`, copositive matrices `COP_m`, deletion deficit `Δ_cp`, weak duality) following
Sections 2--4 of Samuil Petkov, *Complete positivity and equilibrium realizations of reversible
observations* (Hexagon 2611.00658v1).
-/

namespace CompletePositivityRealizations

open scoped BigOperators

section FinSumHelpers

lemma sum_fin2 {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

lemma sum_fin3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + f 2) = f 0 + f 1 + f 2
  simp only [add_assoc]

lemma sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + f 3)) = f 0 + f 1 + f 2 + f 3
  simp only [add_assoc]

lemma sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = f 0 + f 1 + f 2 + f 3 + f 4
  simp only [add_assoc]

lemma sum_fin6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  simp only [add_assoc]

lemma sum_fin8 {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
  simp only [add_assoc]

lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9
  simp only [add_assoc]

end FinSumHelpers

section CTMC

/-- A conservative continuous-time Markov chain row generator on a finite state space `Ω`. -/
def IsRowGenerator {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, ∑ j : Ω, Q i j = 0)

/-- Stationarity of a probability distribution `π` for a row generator `Q`. -/
def IsStationary {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) (π : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i : Ω, π i = 1) ∧ (∀ j, ∑ i : Ω, π i * Q i j = 0)

/-- Ordinary detailed balance of `(Q, π)`. -/
def IsDetailedBalance {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) (π : Ω → ℝ) : Prop :=
  ∀ i j, π i * Q i j = π j * Q j i

/-- Reciprocal transition support: `q_{ij} > 0 ↔ q_{ji} > 0` for `i ≠ j`. -/
def IsReciprocal {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) : Prop :=
  ∀ i j, i ≠ j → (0 < Q i j ↔ 0 < Q j i)

/-- Matrix-vector action `(Q f)_i = ∑_j Q_{ij} f_j` on column functions. -/
def matVec {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) (f : Ω → ℝ) (i : Ω) : ℝ :=
  ∑ j : Ω, Q i j * f j

/-- Stationary inner product `⟨f, g⟩_π = ∑_i π_i f_i g_i`. -/
def piInner {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) : ℝ :=
  ∑ i : Ω, π i * f i * g i

/-- Entropy production rate `σ(Q)` of a finite CTMC (eq. `eq:sigma`), written as half the
ordered-pair sum so each unordered supported pair contributes `(π_i q_{ij} - π_j q_{ji}) log(...)`. -/
noncomputable def entropyProduction {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) (π : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Ω, ∑ j : Ω,
    if 0 < π i * Q i j ∧ 0 < π j * Q j i then
      (π i * Q i j - π j * Q j i) * Real.log ((π i * Q i j) / (π j * Q j i))
    else 0

lemma piInner_symm {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) :
    piInner π f g = piInner π g f := by
  unfold piInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma piInner_self_nonneg {Ω : Type*} [Fintype Ω] {π : Ω → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (f : Ω → ℝ) : 0 ≤ piInner π f f := by
  unfold piInner
  refine Finset.sum_nonneg fun i _ => ?_
  have hsq : 0 ≤ f i * f i := mul_self_nonneg (f i)
  have hrew : π i * f i * f i = π i * (f i * f i) := by ring
  rw [hrew]
  exact mul_nonneg (hπ i) hsq

lemma isStationary_of_db {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hQ : IsRowGenerator Q) (hdb : IsDetailedBalance Q π)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Ω, π i = 1) :
    IsStationary Q π := by
  refine ⟨hπ_nonneg, hπ_sum, fun j => ?_⟩
  have h1 : ∑ i : Ω, π i * Q i j = ∑ i : Ω, π j * Q j i :=
    Finset.sum_congr rfl fun i _ => hdb i j
  rw [h1, ← Finset.mul_sum, hQ.2 j, mul_zero]

lemma db_selfAdjoint {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hdb : IsDetailedBalance Q π) (f g : Ω → ℝ) :
    piInner π f (matVec Q g) = piInner π (matVec Q f) g := by
  unfold piInner matVec
  calc ∑ i : Ω, π i * f i * ∑ j : Ω, Q i j * g j
      = ∑ i : Ω, ∑ j : Ω, (π i * Q i j) * (f i * g j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ i : Ω, ∑ j : Ω, (π j * Q j i) * (f i * g j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hdb i j]
    _ = ∑ j : Ω, ∑ i : Ω, (π j * Q j i) * (f i * g j) := Finset.sum_comm
    _ = ∑ j : Ω, π j * (∑ i : Ω, Q j i * f i) * g j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- Detailed-balance Dirichlet form identity:
`-⟨f, Q f⟩_π = (1/2) ∑_{i,j} π_i Q_{ij} (f_i - f_j)^2`. -/
lemma db_dirichlet_form {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hQ : IsRowGenerator Q) (hdb : IsDetailedBalance Q π) (f : Ω → ℝ) :
    -piInner π f (matVec Q f) =
      (1 / 2 : ℝ) * ∑ i : Ω, ∑ j : Ω, π i * Q i j * (f i - f j) ^ 2 := by
  have hA : ∑ i : Ω, ∑ j : Ω, π i * Q i j * f i ^ 2 = 0 := by
    calc ∑ i : Ω, ∑ j : Ω, π i * Q i j * f i ^ 2
        = ∑ i : Ω, (π i * f i ^ 2) * ∑ j : Ω, Q i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i : Ω, (π i * f i ^ 2) * 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hQ.2 i]
      _ = 0 := by simp only [mul_zero, Finset.sum_const_zero]
  have hB : ∑ i : Ω, ∑ j : Ω, π i * Q i j * f j ^ 2 = 0 := by
    calc ∑ i : Ω, ∑ j : Ω, π i * Q i j * f j ^ 2
        = ∑ i : Ω, ∑ j : Ω, π j * Q j i * f j ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hdb i j]
      _ = ∑ j : Ω, ∑ i : Ω, π j * Q j i * f j ^ 2 := Finset.sum_comm
      _ = 0 := hA
  have hC : ∑ i : Ω, ∑ j : Ω, π i * Q i j * (f i * f j) = piInner π f (matVec Q f) := by
    unfold piInner matVec
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hExp : ∑ i : Ω, ∑ j : Ω, π i * Q i j * (f i - f j) ^ 2 =
      (∑ i : Ω, ∑ j : Ω, π i * Q i j * f i ^ 2)
      - 2 * (∑ i : Ω, ∑ j : Ω, π i * Q i j * (f i * f j))
      + (∑ i : Ω, ∑ j : Ω, π i * Q i j * f j ^ 2) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hExp, hA, hB, hC]
  ring

lemma db_dirichlet_nonneg {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hQ : IsRowGenerator Q) (hdb : IsDetailedBalance Q π) (hπ : ∀ i, 0 ≤ π i) (f : Ω → ℝ) :
    0 ≤ -piInner π f (matVec Q f) := by
  rw [db_dirichlet_form hQ hdb f]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      le_refl]
  · exact mul_nonneg (mul_nonneg (hπ i) (hQ.1 i j hij)) (sq_nonneg _)

/-- Any `Q`-harmonic function for a positive-mass detailed-balance generator is constant across
every positive-rate edge. -/
lemma db_harmonic_eq_on_edge {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hQ : IsRowGenerator Q) (hdb : IsDetailedBalance Q π) (hπ : ∀ i, 0 < π i)
    {f : Ω → ℝ} (hf : ∀ i, matVec Q f i = 0) {i j : Ω} (hij : 0 < Q i j) :
    f i = f j := by
  have hzero : ∑ a : Ω, ∑ b : Ω, π a * Q a b * (f a - f b) ^ 2 = 0 := by
    have hinner : piInner π f (matVec Q f) = 0 := by
      unfold piInner
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hf a, mul_zero]
    have hdir := db_dirichlet_form hQ hdb f
    rw [hinner, neg_zero] at hdir
    linarith
  have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset Ω),
      0 ≤ ∑ b : Ω, π a * Q a b * (f a - f b) ^ 2 := fun a _ =>
    Finset.sum_nonneg fun b _ => by
      by_cases hab : a = b
      · subst hab; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, le_refl]
      · exact mul_nonneg (mul_nonneg (le_of_lt (hπ a)) (hQ.1 a b hab)) (sq_nonneg _)
  have hi_zero : ∑ b : Ω, π i * Q i b * (f i - f b) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero i (Finset.mem_univ i)
  have hinner_nonneg : ∀ b ∈ (Finset.univ : Finset Ω),
      0 ≤ π i * Q i b * (f i - f b) ^ 2 := fun b _ => by
    by_cases hib : i = b
    · subst hib; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, le_refl]
    · exact mul_nonneg (mul_nonneg (le_of_lt (hπ i)) (hQ.1 i b hib)) (sq_nonneg _)
  have hij_zero : π i * Q i j * (f i - f j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hi_zero j (Finset.mem_univ j)
  have hpos : 0 < π i * Q i j := mul_pos (hπ i) hij
  have hsq : (f i - f j) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hij_zero with h | h
    · linarith
    · exact h
  have hsub : f i - f j = 0 := sq_eq_zero_iff.mp hsq
  linarith

lemma sub_mul_log_div_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases le_total b a with hba | hab
  · have h1 : 1 ≤ a / b := (one_le_div hb).mpr hba
    exact mul_nonneg (sub_nonneg.mpr hba) (Real.log_nonneg h1)
  · have h1 : a / b ≤ 1 := (div_le_one hb).mpr hab
    have hlog : Real.log (a / b) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos ha hb)) h1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) hlog

lemma entropyProduction_nonneg {Ω : Type*} [Fintype Ω] (Q : Ω → Ω → ℝ) (π : Ω → ℝ) :
    0 ≤ entropyProduction Q π := by
  unfold entropyProduction
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs with h
  · exact sub_mul_log_div_nonneg h.1 h.2
  · exact le_refl 0

lemma entropyProduction_eq_zero_of_db {Ω : Type*} [Fintype Ω] {Q : Ω → Ω → ℝ} {π : Ω → ℝ}
    (hdb : IsDetailedBalance Q π) : entropyProduction Q π = 0 := by
  unfold entropyProduction
  have hsum : ∑ i : Ω, ∑ j : Ω,
      (if 0 < π i * Q i j ∧ 0 < π j * Q j i then
        (π i * Q i j - π j * Q j i) * Real.log ((π i * Q i j) / (π j * Q j i))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rw [hdb i j, sub_self, zero_mul]
    · rfl
  rw [hsum, mul_zero]

end CTMC

section Cones

/-- Symmetry of a real `m × m` matrix. -/
def IsSymmetric {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, M i j = M j i

/-- Entrywise nonnegativity of a real `m × m` matrix. -/
def IsEntrywiseNonneg {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Completely positive matrix cone `CP_m = { ∑_r u_r u_r^T : u_r ≥ 0 }` (Section 4). -/
def IsCompletelyPositive {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → Fin m → ℝ),
    (∀ r i, 0 ≤ u r i) ∧ ∀ i j, M i j = ∑ r : Fin k, u r i * u r j

/-- Copositive matrix cone `COP_m = { W = W^T : u^T W u ≥ 0 ∀ u ≥ 0 }` (Section 4). -/
def IsCopositive {m : ℕ} (W : Fin m → Fin m → ℝ) : Prop :=
  IsSymmetric W ∧ ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, u i * W i j * u j

/-- Frobenius inner product `⟨A, B⟩ = ∑_{i,j} A_{ij} B_{ij}` over ordered pairs. -/
def matInner {m : ℕ} (A B : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j * B i j

/-- Total entry sum `1^T M 1 = ∑_{i,j} M_{ij}`. -/
def totalMass {m : ℕ} (M : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, M i j

/-- Set of total masses of feasible completely positive minorants `0 ≤ G ≤ S`. -/
def cpMinorantMassSet {m : ℕ} (S : Fin m → Fin m → ℝ) : Set ℝ :=
  { t : ℝ | ∃ G : Fin m → Fin m → ℝ,
      IsCompletelyPositive G ∧ (∀ i j, 0 ≤ G i j) ∧ (∀ i j, G i j ≤ S i j) ∧ t = totalMass G }

/-- Completely positive deletion deficit `Δ_cp(S)` (eq. `eq:deletion`). -/
noncomputable def deletionDeficit {m : ℕ} (S : Fin m → Fin m → ℝ) : ℝ :=
  1 - sSup (cpMinorantMassSet S)

lemma IsCompletelyPositive.symm {m : ℕ} {M : Fin m → Fin m → ℝ}
    (h : IsCompletelyPositive M) : IsSymmetric M := by
  rcases h with ⟨k, u, _, hM⟩
  intro i j
  rw [hM i j, hM j i]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma IsCompletelyPositive.nonneg {m : ℕ} {M : Fin m → Fin m → ℝ}
    (h : IsCompletelyPositive M) : IsEntrywiseNonneg M := by
  rcases h with ⟨k, u, hu, hM⟩
  intro i j
  rw [hM i j]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hu r i) (hu r j)

lemma IsCompletelyPositive.zero (m : ℕ) :
    IsCompletelyPositive (fun (_ _ : Fin m) => (0 : ℝ)) := by
  refine ⟨0, fun r _ => Fin.elim0 r, fun r _ => Fin.elim0 r, fun i j => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

lemma IsCompletelyPositive.rankOne {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsCompletelyPositive (fun i j => v i * v j) := by
  refine ⟨1, fun _ => v, fun _ i => hv i, fun i j => ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]

lemma IsCompletelyPositive.smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Fin m → Fin m → ℝ}
    (h : IsCompletelyPositive M) : IsCompletelyPositive (fun i j => c * M i j) := by
  rcases h with ⟨k, u, hu, hM⟩
  refine ⟨k, fun r i => Real.sqrt c * u r i, fun r i => mul_nonneg (Real.sqrt_nonneg c) (hu r i),
    fun i j => ?_⟩
  dsimp only
  rw [hM i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc c * (u r i * u r j) = (Real.sqrt c * Real.sqrt c) * (u r i * u r j) := by rw [hsq]
    _ = (Real.sqrt c * u r i) * (Real.sqrt c * u r j) := by ring

lemma IsCompletelyPositive.add {m : ℕ} {A B : Fin m → Fin m → ℝ}
    (hA : IsCompletelyPositive A) (hB : IsCompletelyPositive B) :
    IsCompletelyPositive (fun i j => A i j + B i j) := by
  rcases hA with ⟨k₁, u₁, hu₁, hM₁⟩
  rcases hB with ⟨k₂, u₂, hu₂, hM₂⟩
  let u : Fin (k₁ + k₂) → Fin m → ℝ := fun r i =>
    if h : r.val < k₁ then u₁ ⟨r.val, h⟩ i else u₂ ⟨r.val - k₁, by omega⟩ i
  refine ⟨k₁ + k₂, u, fun r i => ?_, fun i j => ?_⟩
  · dsimp only [u]
    split_ifs with h
    · exact hu₁ ⟨r.val, h⟩ i
    · exact hu₂ ⟨r.val - k₁, by omega⟩ i
  · change A i j + B i j = ∑ r : Fin (k₁ + k₂), u r i * u r j
    rw [Fin.sum_univ_add, hM₁ i j, hM₂ i j]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [u]
      have hr : (Fin.castAdd k₂ r).val < k₁ := by
        rw [Fin.val_castAdd]
        exact r.isLt
      rw [dif_pos hr, dif_pos hr]
      have hfin : (⟨(Fin.castAdd k₂ r).val, hr⟩ : Fin k₁) = r := Fin.ext (Fin.val_castAdd k₂ r)
      rw [hfin]
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [u]
      have hr : ¬ (Fin.natAdd k₁ r).val < k₁ := by
        rw [Fin.val_natAdd]
        omega
      rw [dif_neg hr, dif_neg hr]
      have hsub : (Fin.natAdd k₁ r).val - k₁ = r.val := by
        rw [Fin.val_natAdd]
        omega
      have hlt : (Fin.natAdd k₁ r).val - k₁ < k₂ := by
        rw [Fin.val_natAdd]
        omega
      have hfin : (⟨(Fin.natAdd k₁ r).val - k₁, hlt⟩ : Fin k₂) = r := Fin.ext hsub
      rw [hfin]

lemma IsCompletelyPositive.sum_fin {m n : ℕ} {M : Fin n → Fin m → Fin m → ℝ}
    (hM : ∀ r : Fin n, IsCompletelyPositive (M r)) :
    IsCompletelyPositive (fun i j => ∑ r : Fin n, M r i j) := by
  induction n with
  | zero =>
      simpa only [Fin.sum_univ_zero] using IsCompletelyPositive.zero m
  | succ n ih =>
      have h0 : IsCompletelyPositive (M 0) := hM 0
      have htail : IsCompletelyPositive (fun i j => ∑ r : Fin n, M r.succ i j) :=
        ih (fun r => hM r.succ)
      have hadd := h0.add htail
      simpa only [Fin.sum_univ_succ] using hadd

/-- Nonnegative congruence `K^T G K` preserves complete positivity. -/
lemma IsCompletelyPositive.congruence {m n : ℕ} {G : Fin m → Fin m → ℝ}
    (hG : IsCompletelyPositive G) {K : Fin m → Fin n → ℝ} (hK : ∀ i a, 0 ≤ K i a) :
    IsCompletelyPositive (fun a b => ∑ i : Fin m, ∑ j : Fin m, K i a * G i j * K j b) := by
  rcases hG with ⟨k, u, hu, hGu⟩
  refine ⟨k, fun r a => ∑ i : Fin m, K i a * u r i,
    fun r a => Finset.sum_nonneg fun i _ => mul_nonneg (hK i a) (hu r i), fun a b => ?_⟩
  calc ∑ i : Fin m, ∑ j : Fin m, K i a * G i j * K j b
      = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin k, (K i a * u r i) * (K j b * u r j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hGu i j, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
    _ = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin m, (K i a * u r i) * (K j b * u r j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, (K i a * u r i) * (K j b * u r j) :=
          Finset.sum_comm
    _ = ∑ r : Fin k, (∑ i : Fin m, K i a * u r i) * (∑ j : Fin m, K j b * u r j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

/-- Every completely positive matrix is positive semidefinite. -/
lemma IsCompletelyPositive.psd {m : ℕ} {G : Fin m → Fin m → ℝ}
    (hG : IsCompletelyPositive G) (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * G i j * x j := by
  rcases hG with ⟨k, u, _, hGu⟩
  have hEq : ∑ i : Fin m, ∑ j : Fin m, x i * G i j * x j =
      ∑ r : Fin k, (∑ i : Fin m, x i * u r i) ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, x i * G i j * x j
        = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin k, (x i * u r i) * (x j * u r j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hGu i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
      _ = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin m, (x i * u r i) * (x j * u r j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, (x i * u r i) * (x j * u r j) :=
            Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin m, x i * u r i) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  rw [hEq]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

/-- Entrywise Cauchy--Schwarz for completely positive matrices: `G_{ij}^2 ≤ G_{ii} G_{jj}`. -/
lemma IsCompletelyPositive.entry_sq_le_diag_mul {m : ℕ} {G : Fin m → Fin m → ℝ}
    (hG : IsCompletelyPositive G) (i j : Fin m) :
    G i j ^ 2 ≤ G i i * G j j := by
  rcases hG with ⟨k, u, _, hGu⟩
  rw [hGu i j, hGu i i, hGu j j]
  have hnonneg : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, (u r i * u s j - u s i * u r j) ^ 2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  have hexp : ∑ r : Fin k, ∑ s : Fin k, (u r i * u s j - u s i * u r j) ^ 2 =
      2 * ((∑ r : Fin k, u r i * u r i) * (∑ s : Fin k, u s j * u s j)
        - (∑ r : Fin k, u r i * u r j) ^ 2) := by
    have h1 : (∑ r : Fin k, u r i * u r i) * (∑ s : Fin k, u s j * u s j) =
        ∑ r : Fin k, ∑ s : Fin k, (u r i * u r i) * (u s j * u s j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    have h2 : (∑ r : Fin k, u r i * u r j) ^ 2 =
        ∑ r : Fin k, ∑ s : Fin k, (u r i * u r j) * (u s i * u s j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    have h3 : ∑ r : Fin k, ∑ s : Fin k, (u s i * u s i) * (u r j * u r j) =
        ∑ r : Fin k, ∑ s : Fin k, (u r i * u r i) * (u s j * u s j) := Finset.sum_comm
    have hsplit : ∑ r : Fin k, ∑ s : Fin k, (u r i * u s j - u s i * u r j) ^ 2 =
        (∑ r : Fin k, ∑ s : Fin k, (u r i * u r i) * (u s j * u s j))
        - 2 * (∑ r : Fin k, ∑ s : Fin k, (u r i * u r j) * (u s i * u s j))
        + (∑ r : Fin k, ∑ s : Fin k, (u s i * u s i) * (u r j * u r j)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hsplit, h3, ← h1, ← h2]
    ring
  linarith

lemma IsCompletelyPositive.entry_le_sqrt_diag_mul {m : ℕ} {G : Fin m → Fin m → ℝ}
    (hG : IsCompletelyPositive G) (i j : Fin m) :
    G i j ≤ Real.sqrt (G i i * G j j) := by
  have hnn := hG.nonneg i j
  have hsq := hG.entry_sq_le_diag_mul i j
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma cpMinorantMassSet_nonempty {m : ℕ} {S : Fin m → Fin m → ℝ}
    (hS : IsEntrywiseNonneg S) : (cpMinorantMassSet S).Nonempty := by
  refine ⟨0, fun _ _ => 0, IsCompletelyPositive.zero m, fun _ _ => le_refl 0, hS, ?_⟩
  simp only [totalMass, Finset.sum_const_zero]

lemma cpMinorantMassSet_bddAbove {m : ℕ} (S : Fin m → Fin m → ℝ) :
    BddAbove (cpMinorantMassSet S) := by
  refine ⟨totalMass S, ?_⟩
  rintro t ⟨G, _, _, hGS, rfl⟩
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hGS i j

lemma deletionDeficit_nonneg {m : ℕ} {S : Fin m → Fin m → ℝ}
    (hS : IsEntrywiseNonneg S) (hmass : totalMass S = 1) :
    0 ≤ deletionDeficit S := by
  unfold deletionDeficit
  have hle : sSup (cpMinorantMassSet S) ≤ 1 := by
    refine csSup_le (cpMinorantMassSet_nonempty hS) ?_
    rintro t ⟨G, _, _, hGS, rfl⟩
    calc totalMass G ≤ totalMass S :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hGS i j
      _ = 1 := hmass
  linarith

lemma deletionDeficit_le_of_minorant {m : ℕ} {S G : Fin m → Fin m → ℝ}
    (hG_cp : IsCompletelyPositive G) (hGS : ∀ i j, G i j ≤ S i j) :
    deletionDeficit S ≤ 1 - totalMass G := by
  unfold deletionDeficit
  have hmem : totalMass G ∈ cpMinorantMassSet S :=
    ⟨G, hG_cp, hG_cp.nonneg, hGS, rfl⟩
  have hle : totalMass G ≤ sSup (cpMinorantMassSet S) :=
    le_csSup (cpMinorantMassSet_bddAbove S) hmem
  linarith

lemma deletionDeficit_eq_zero_of_cp {m : ℕ} {S : Fin m → Fin m → ℝ}
    (hS_cp : IsCompletelyPositive S) (hmass : totalMass S = 1) :
    deletionDeficit S = 0 := by
  have h1 : 0 ≤ deletionDeficit S := deletionDeficit_nonneg hS_cp.nonneg hmass
  have h2 : deletionDeficit S ≤ 1 - totalMass S :=
    deletionDeficit_le_of_minorant hS_cp (fun _ _ => le_refl _)
  rw [hmass, sub_self] at h2
  linarith

/-- Pairing of a copositive matrix with a completely positive matrix is nonnegative. -/
lemma matInner_copositive_cp_nonneg {m : ℕ} {W G : Fin m → Fin m → ℝ}
    (hW : IsCopositive W) (hG : IsCompletelyPositive G) :
    0 ≤ matInner W G := by
  rcases hG with ⟨k, u, hu, hGu⟩
  unfold matInner
  have hEq : ∑ i : Fin m, ∑ j : Fin m, W i j * G i j =
      ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, u r i * W i j * u r j := by
    calc ∑ i : Fin m, ∑ j : Fin m, W i j * G i j
        = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin k, u r i * W i j * u r j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hGu i j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
      _ = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin m, u r i * W i j * u r j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, u r i * W i j * u r j :=
            Finset.sum_comm
  rw [hEq]
  exact Finset.sum_nonneg fun r _ => hW.2 (u r) (hu r)

/-- Weak duality for any feasible CP minorant `G ≤ S` and copositive witness `W ≥ -1`
(Theorem 4.1 / Proposition 4.2, eq. `eq:dualbound`). -/
theorem weak_duality_minorant {m : ℕ} {S G W : Fin m → Fin m → ℝ}
    (hW : IsCopositive W) (hW_ge : ∀ i j, -1 ≤ W i j)
    (hG_cp : IsCompletelyPositive G) (hGS : ∀ i j, G i j ≤ S i j)
    (hmass : totalMass S = 1) :
    -matInner W S ≤ 1 - totalMass G := by
  have hWG : 0 ≤ matInner W G := matInner_copositive_cp_nonneg hW hG_cp
  have hdiff : -matInner W S + matInner W G =
      ∑ i : Fin m, ∑ j : Fin m, (-W i j) * (S i j - G i j) := by
    unfold matInner
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbound : ∑ i : Fin m, ∑ j : Fin m, (-W i j) * (S i j - G i j) ≤
      ∑ i : Fin m, ∑ j : Fin m, (S i j - G i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hSG : 0 ≤ S i j - G i j := sub_nonneg.mpr (hGS i j)
    have hnegW : -W i j ≤ 1 := by linarith [hW_ge i j]
    nlinarith
  have hmass_diff : ∑ i : Fin m, ∑ j : Fin m, (S i j - G i j) = 1 - totalMass G := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (S i j - G i j) = totalMass S - totalMass G := by
      unfold totalMass
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sub_distrib]
    rw [h1, hmass]
  linarith

/-- Weak duality for the deletion deficit: `[-⟨W, S⟩]_+ ≤ Δ_cp(S)` (Theorem 4.1 / Prop. 4.2). -/
theorem weak_duality_deletionDeficit {m : ℕ} {S W : Fin m → Fin m → ℝ}
    (hS : IsEntrywiseNonneg S) (hmass : totalMass S = 1)
    (hW : IsCopositive W) (hW_ge : ∀ i j, -1 ≤ W i j) :
    max 0 (-matInner W S) ≤ deletionDeficit S := by
  refine max_le (deletionDeficit_nonneg hS hmass) ?_
  unfold deletionDeficit
  have hsup : sSup (cpMinorantMassSet S) ≤ 1 + matInner W S := by
    refine csSup_le (cpMinorantMassSet_nonempty hS) ?_
    rintro t ⟨G, hG_cp, _, hGS, rfl⟩
    have h := weak_duality_minorant hW hW_ge hG_cp hGS hmass
    linarith
  linarith

/-- Primal-dual certificate for exact equality of `Δ_cp(S)`. -/
theorem deletionDeficit_eq_of_primal_dual {m : ℕ} {S G W : Fin m → Fin m → ℝ}
    (hS : IsEntrywiseNonneg S) (hmass : totalMass S = 1)
    (hG_cp : IsCompletelyPositive G) (hGS : ∀ i j, G i j ≤ S i j)
    (hW : IsCopositive W) (hW_ge : ∀ i j, -1 ≤ W i j)
    (heq : -matInner W S = 1 - totalMass G) :
    deletionDeficit S = 1 - totalMass G := by
  have hle := deletionDeficit_le_of_minorant hG_cp hGS
  have hge := le_trans (le_max_right 0 (-matInner W S))
    (weak_duality_deletionDeficit hS hmass hW hW_ge)
  linarith

end Cones

end CompletePositivityRealizations
