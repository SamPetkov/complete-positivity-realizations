import CompletePositivityRealizations.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Open binary rank-(3,2) problem: hull obstruction, exact 5-state realization,
open neighborhood, compact criterion, and exact 2D elimination (Appendix M)

Formalizes all main results of Appendix M:
- **Lemma M.1 (`square_law_hull_obstruction`):** no discrete probability law on at most `3` points
  of `[-1, 1]^2` has mean `(0, 0)` and covariance `I_2`.
- **Appendix M.2–M.3 (`rank32Q0_structure`, `rank32_exact_five_state_realization`):** the 6-state
  symmetric DB generator `Q_0` (`rank32:eq:Q0`), invisible mode `z = (1,-1,-1,1,0,0)` with
  `Q_0 z = -8 z`, isometry `P` (`P^T P = I_5`, `Q_0 P = P B_0`), rational Cayley block-orthogonal
  matrix `O = diag(O_A, O_B)` from `(x, y, ζ, w) = (-5/12, 1/5, -3/8, -1/12)`, strictly positive
  ground vector `h = O^T v`, strict positive off-diagonals of `H_0 = O^T B_0 O` with exact minimum
  `2756/2827645`, exact 5-state DB realization `(Q'_0, π')` satisfying all four transport equations
  (`rank32:eq:transport`), and exact transformed features `X', Y'` leaving `[-1, 1]^2`.
- **Theorem M.2 (`rank32_open_family`, `rank32:thm:open-family`):** every symmetric `Q` with
  `Q 1 = 0`, `Q z ∈ span{z}`, and `‖Q - Q_*‖_2 < 1/4` (`Q_* = Q_0 + 1 1^T - 6 I_6`) is a strictly
  positive-rate DB generator of complete chronological rank `5` realizing the same fixed map
  `T = D⁻¹ O^T` into a strictly positive-rate 5-state DB generator.
- **Theorem M.3 (`rank32_compact_criterion`, `rank32:thm:compact`):** exact block-orthogonal
  characterization `O ∈ O(3) × O(2)` with `h = O^T v ≥ 0` and `(O^T B O)_{ij} ≥ 0` (`i ≠ j`),
  automatically forcing `h_i > 0` and a connected positive-off-diagonal graph under cyclicity and
  simple kernel, together with the converse from any intertwining 5-state DB isometry.
- **Appendix M.6 (`rank32_rational_ob_elimination`):** exact rational linear/quadratic elimination
  of the 2D rotation `O_B ∈ SO(2)` via `t = tan(θ - α) < 0`.
-/

namespace CompletePositivityRealizations

open scoped BigOperators

noncomputable section

section HullObstruction

/-- Corner signs `(±1, ±1)` indexed by `Fin 4`. -/
private def cornerX : Fin 4 → ℝ | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1
private def cornerY : Fin 4 → ℝ | 0 => -1 | 1 => 1  | 2 => -1 | 3 => 1

/-- **Lemma M.1 (Within-hull obstruction, Appendix M.2):**
No discrete probability distribution on `n < 4` points `(x_k, y_k) ∈ [-1, 1]^2` has mean `(0, 0)`
and full second-moment matrix `I_2`. In particular, no 3-point distribution inside `[-1, 1]^2` can
replace the uniform law on the four corners `(±1, ±1)`. -/
theorem square_law_hull_obstruction {n : ℕ} (hn : n < 4)
    {w x y : Fin n → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin n, w k = 1)
    (hx_bd : ∀ k, -1 ≤ x k ∧ x k ≤ 1) (hy_bd : ∀ k, -1 ≤ y k ∧ y k ≤ 1)
    (hmx : ∑ k : Fin n, w k * x k = 0) (hmy : ∑ k : Fin n, w k * y k = 0)
    (hxx : ∑ k : Fin n, w k * x k ^ 2 = 1) (hyy : ∑ k : Fin n, w k * y k ^ 2 = 1)
    (hxy : ∑ k : Fin n, w k * (x k * y k) = 0) : False := by
  have hx_corner : ∀ k : Fin n, 0 < w k → x k = 1 ∨ x k = -1 := by
    have hsum0 : ∑ k : Fin n, w k * (1 - x k ^ 2) = 0 := by
      have hrew : ∑ k : Fin n, w k * (1 - x k ^ 2) =
          (∑ k : Fin n, w k) - ∑ k : Fin n, w k * x k ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, hw_sum, hxx]; ring
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w k * (1 - x k ^ 2) := fun k _ =>
      mul_nonneg (hw_nn k) (by nlinarith [(hx_bd k).1, (hx_bd k).2])
    intro k hwk
    have hk0 : w k * (1 - x k ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with h0 | h1
    · linarith
    · have hfac : (x k - 1) * (x k + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · left; linarith
      · right; linarith
  have hy_corner : ∀ k : Fin n, 0 < w k → y k = 1 ∨ y k = -1 := by
    have hsum0 : ∑ k : Fin n, w k * (1 - y k ^ 2) = 0 := by
      have hrew : ∑ k : Fin n, w k * (1 - y k ^ 2) =
          (∑ k : Fin n, w k) - ∑ k : Fin n, w k * y k ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, hw_sum, hyy]; ring
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w k * (1 - y k ^ 2) := fun k _ =>
      mul_nonneg (hw_nn k) (by nlinarith [(hy_bd k).1, (hy_bd k).2])
    intro k hwk
    have hk0 : w k * (1 - y k ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with h0 | h1
    · linarith
    · have hfac : (y k - 1) * (y k + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · left; linarith
      · right; linarith
  -- Every corner `(±1, ±1)` carries positive weight `1/4`, so it must occur at some support point
  have hex : ∀ c : Fin 4, ∃ k : Fin n, x k = cornerX c ∧ y k = cornerY c := by
    intro c
    have hcsum : ∑ k : Fin n, w k * ((1 + cornerX c * x k) * (1 + cornerY c * y k) / 4) = 1 / 4 := by
      have hrew : ∑ k : Fin n, w k * ((1 + cornerX c * x k) * (1 + cornerY c * y k) / 4) =
          (1 / 4 : ℝ) * (∑ k : Fin n, w k) +
          (cornerX c / 4) * (∑ k : Fin n, w k * x k) +
          (cornerY c / 4) * (∑ k : Fin n, w k * y k) +
          (cornerX c * cornerY c / 4) * (∑ k : Fin n, w k * (x k * y k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, hw_sum, hmx, hmy, hxy]; ring
    have hex_pos : ∃ k : Fin n, 0 < w k * ((1 + cornerX c * x k) * (1 + cornerY c * y k) / 4) := by
      by_contra hno
      push_neg at hno
      have hle : ∑ k : Fin n, w k * ((1 + cornerX c * x k) * (1 + cornerY c * y k) / 4) ≤ 0 :=
        Finset.sum_nonpos fun k _ => hno k
      linarith
    rcases hex_pos with ⟨k, hk_pos⟩
    have hcx_pm : cornerX c = 1 ∨ cornerX c = -1 := by
      fin_cases c <;> dsimp only [cornerX] <;> [right; right; left; left] <;> rfl
    have hcy_pm : cornerY c = 1 ∨ cornerY c = -1 := by
      fin_cases c <;> dsimp only [cornerY] <;> [right; left; right; left] <;> rfl
    have h1x_nn : 0 ≤ 1 + cornerX c * x k := by
      rcases hcx_pm with h | h <;> rw [h] <;> linarith [(hx_bd k).1, (hx_bd k).2]
    have h1y_nn : 0 ≤ 1 + cornerY c * y k := by
      rcases hcy_pm with h | h <;> rw [h] <;> linarith [(hy_bd k).1, (hy_bd k).2]
    have hwk_pos : 0 < w k := by
      by_contra hle
      have h0 : w k = 0 := le_antisymm (not_lt.mp hle) (hw_nn k)
      rw [h0, zero_mul] at hk_pos
      exact lt_irrefl 0 hk_pos
    have hprod_pos : 0 < (1 + cornerX c * x k) * (1 + cornerY c * y k) := by
      nlinarith
    have h1x_pos : 0 < 1 + cornerX c * x k := by
      by_contra hle
      have h0 : 1 + cornerX c * x k = 0 := le_antisymm (not_lt.mp hle) h1x_nn
      rw [h0, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have h1y_pos : 0 < 1 + cornerY c * y k := by
      by_contra hle
      have h0 : 1 + cornerY c * y k = 0 := le_antisymm (not_lt.mp hle) h1y_nn
      rw [h0, mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    refine ⟨k, ?_, ?_⟩
    · rcases hx_corner k hwk_pos with hx1 | hx1 <;> rcases hcx_pm with hcx1 | hcx1 <;>
        rw [hx1, hcx1] at h1x_pos ⊢ <;> linarith
    · rcases hy_corner k hwk_pos with hy1 | hy1 <;> rcases hcy_pm with hcy1 | hcy1 <;>
        rw [hy1, hcy1] at h1y_pos ⊢ <;> linarith
  let f : Fin 4 → Fin n := fun c => Classical.choose (hex c)
  have hf_inj : Function.Injective f := by
    intro c1 c2 hEq
    have h1 := Classical.choose_spec (hex c1)
    have h2 := Classical.choose_spec (hex c2)
    dsimp only [f] at hEq
    have hfx : cornerX c1 = cornerX c2 := by rw [← h1.1, hEq, h2.1]
    have hfy : cornerY c1 = cornerY c2 := by rw [← h1.2, hEq, h2.2]
    fin_cases c1 <;> fin_cases c2 <;> dsimp only [cornerX, cornerY] at hfx hfy <;>
      first | rfl | (norm_num at hfx; done) | (norm_num at hfy; done)
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

end HullObstruction

section ConcreteFixture

/-- Six-state symmetric conservative DB generator `Q_0` (Appendix M.2, eq. `rank32:eq:Q0`).
States `0..3` carry label `A`; states `4..5` carry label `B`. -/
def rank32Q0 : Fin 6 → Fin 6 → ℝ
  | 0, 0 => -7    | 0, 1 => 1 / 2 | 0, 2 => 1 / 2 | 0, 3 => 0     | 0, 4 => 4  | 0, 5 => 2
  | 1, 0 => 1 / 2 | 1, 1 => -6    | 1, 2 => 0     | 1, 3 => 3 / 2 | 1, 4 => 4  | 1, 5 => 0
  | 2, 0 => 1 / 2 | 2, 1 => 0     | 2, 2 => -5    | 2, 3 => 5 / 2 | 2, 4 => 0  | 2, 5 => 2
  | 3, 0 => 0     | 3, 1 => 3 / 2 | 3, 2 => 5 / 2 | 3, 3 => -4    | 3, 4 => 0  | 3, 5 => 0
  | 4, 0 => 4     | 4, 1 => 4     | 4, 2 => 0     | 4, 3 => 0     | 4, 4 => -9 | 4, 5 => 1
  | 5, 0 => 2     | 5, 1 => 0     | 5, 2 => 2     | 5, 3 => 0     | 5, 4 => 1  | 5, 5 => -5

/-- Invisible mode `z = (1, -1, -1, 1, 0, 0)` on `Fin 6` (Appendix M.2). -/
def rank32Z : Fin 6 → ℝ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 0 | 5 => 0

/-- Isometry `P : ℝ^5 → ℝ^6` onto `W = z^⊥` (Appendix M.3). -/
def rank32P : Fin 6 → Fin 5 → ℝ
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 2  | 0, 2 => 1 / 2  | 0, 3 => 0 | 0, 4 => 0
  | 1, 0 => 1 / 2 | 1, 1 => 1 / 2  | 1, 2 => -1 / 2 | 1, 3 => 0 | 1, 4 => 0
  | 2, 0 => 1 / 2 | 2, 1 => -1 / 2 | 2, 2 => 1 / 2  | 2, 3 => 0 | 2, 4 => 0
  | 3, 0 => 1 / 2 | 3, 1 => -1 / 2 | 3, 2 => -1 / 2 | 3, 3 => 0 | 3, 4 => 0
  | 4, 0 => 0     | 4, 1 => 0      | 4, 2 => 0      | 4, 3 => 1 | 4, 4 => 0
  | 5, 0 => 0     | 5, 1 => 0      | 5, 2 => 0      | 5, 3 => 0 | 5, 4 => 1

/-- Reduced symmetric 5×5 matrix `B_0 = P^T Q_0 P` (Appendix M.3). -/
def rank32B0 : Fin 5 → Fin 5 → ℝ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => 4  | 0, 4 => 2
  | 1, 0 => -2 | 1, 1 => -5 | 1, 2 => 0  | 1, 3 => 4  | 1, 4 => 0
  | 2, 0 => -1 | 2, 1 => 0  | 2, 2 => -6 | 2, 3 => 0  | 2, 4 => 2
  | 3, 0 => 4  | 3, 1 => 4  | 3, 2 => 0  | 3, 3 => -9 | 3, 4 => 1
  | 4, 0 => 2  | 4, 1 => 0  | 4, 2 => 2  | 4, 3 => 1  | 4, 4 => -5

/-- Reduced constant vector `v = P^T 1 = (2, 0, 0, 1, 1)` (Appendix M.3). -/
def rank32V : Fin 5 → ℝ
  | 0 => 2 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1

/-- Label-`A` diagonal projection mask `E_A = diag(1, 1, 1, 0, 0)` on `Fin 5`. -/
def rank32EA : Fin 5 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0

/-- Skew-symmetric Cayley generator `A_0` for `(x, y, ζ) = (-5/12, 1/5, -3/8)` (Appendix M.3). -/
def rank32A0 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0      | 0, 1 => 3 / 8   | 0, 2 => 1 / 5
  | 1, 0 => -3 / 8 | 1, 1 => 0       | 1, 2 => 5 / 12
  | 2, 0 => -1 / 5 | 2, 1 => -5 / 12 | 2, 2 => 0

/-- Rational `SO(3)` Cayley factor `O_A = (I - A_0)⁻¹ (I + A_0)` (Appendix M.3). -/
def rank32OA : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 14299 / 19501  | 0, 1 => 8400 / 19501   | 0, 2 => 10260 / 19501
  | 1, 0 => -13200 / 19501 | 1, 1 => 10451 / 19501  | 1, 2 => 9840 / 19501
  | 2, 0 => -1260 / 19501  | 2, 1 => -14160 / 19501 | 2, 2 => 13349 / 19501

/-- Rational `SO(2)` Cayley factor `O_B` at `w = -1/12` (Appendix M.3). -/
def rank32OB : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 143 / 145 | 0, 1 => 24 / 145
  | 1, 0 => -24 / 145 | 1, 1 => 143 / 145

/-- Block-orthogonal matrix `O = diag(O_A, O_B) ∈ O(3) × O(2)` (Appendix M.3). -/
def rank32O : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 14299 / 19501  | 0, 1 => 8400 / 19501   | 0, 2 => 10260 / 19501  | 0, 3 => 0         | 0, 4 => 0
  | 1, 0 => -13200 / 19501 | 1, 1 => 10451 / 19501  | 1, 2 => 9840 / 19501   | 1, 3 => 0         | 1, 4 => 0
  | 2, 0 => -1260 / 19501  | 2, 1 => -14160 / 19501 | 2, 2 => 13349 / 19501  | 2, 3 => 0         | 2, 4 => 0
  | 3, 0 => 0              | 3, 1 => 0              | 3, 2 => 0              | 3, 3 => 143 / 145 | 3, 4 => 24 / 145
  | 4, 0 => 0              | 4, 1 => 0              | 4, 2 => 0              | 4, 3 => -24 / 145 | 4, 4 => 143 / 145

/-- Ground-state vector `h = O^T v` (Appendix M.3). -/
def rank32H : Fin 5 → ℝ
  | 0 => 28598 / 19501
  | 1 => 16800 / 19501
  | 2 => 20520 / 19501
  | 3 => 119 / 145
  | 4 => 167 / 145

/-- Rotated symmetric generator `H_0 = O^T B_0 O` (Appendix M.3). -/
def rank32H0 (i j : Fin 5) : ℝ :=
  ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b j

/-- Five-state detailed-balance generator `Q'_0 = D⁻¹ H_0 D` (Appendix M.3). -/
def rank32Q'0 (i j : Fin 5) : ℝ :=
  rank32H0 i j * rank32H j / rank32H i

/-- Five-state stationary distribution `π'_i = h_i^2 / 6` (Appendix M.3). -/
def rank32Pi' (i : Fin 5) : ℝ :=
  rank32H i ^ 2 / 6

/-- Intertwining transport matrix `T = D⁻¹ O^T` (Appendix M.3, eq. `rank32:eq:transport`). -/
def rank32T (i j : Fin 5) : ℝ :=
  rank32O j i / rank32H i

/-- **Appendix M.2 verification:** `Q_0` is a symmetric conservative detailed-balance generator at
uniform stationary mass `π_i = 1/6`, `z` is an eigenvector with eigenvalue `-8`, `P^T P = I_5`,
`P^T z = 0`, `Q_0 P = P B_0`, and `P^T 1 = v`. -/
theorem rank32Q0_structure :
    IsRowGenerator rank32Q0 ∧
    IsDetailedBalance rank32Q0 (fun _ => 1 / 6) ∧
    (∀ i : Fin 6, matVec rank32Q0 rank32Z i = -8 * rank32Z i) ∧
    (∀ i j : Fin 5, ∑ k : Fin 6, rank32P k i * rank32P k j = if i = j then 1 else 0) ∧
    (∀ i : Fin 5, ∑ k : Fin 6, rank32P k i * rank32Z k = 0) ∧
    (∀ k : Fin 6, ∀ j : Fin 5,
      ∑ m : Fin 6, rank32Q0 k m * rank32P m j = ∑ m : Fin 5, rank32P k m * rank32B0 m j) ∧
    (∀ i : Fin 5, ∑ k : Fin 6, rank32P k i = rank32V i) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (dsimp only [rank32Q0]; norm_num)
  · intro i; fin_cases i <;> (rw [sum_fin6]; dsimp only [rank32Q0]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp only [rank32Q0] <;> rfl
  · intro i; unfold matVec; fin_cases i <;> (rw [sum_fin6]; dsimp only [rank32Q0, rank32Z]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;> (rw [sum_fin6]; dsimp only [rank32P]; norm_num)
  · intro i; fin_cases i <;> (rw [sum_fin6]; dsimp only [rank32P, rank32Z]; norm_num)
  · intro k j; fin_cases k <;> fin_cases j <;>
      (rw [sum_fin6, sum_fin5]; dsimp only [rank32Q0, rank32P, rank32B0]; norm_num)
  · intro i; fin_cases i <;> (rw [sum_fin6]; dsimp only [rank32P, rank32V]; norm_num)

lemma rank32O_orthog :
    (∀ i j : Fin 5, ∑ k : Fin 5, rank32O k i * rank32O k j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 5, ∑ k : Fin 5, rank32O i k * rank32O j k = if i = j then 1 else 0) := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> (rw [sum_fin5]; dsimp only [rank32O]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;> (rw [sum_fin5]; dsimp only [rank32O]; norm_num)

lemma rank32H_pos : ∀ i : Fin 5, 0 < rank32H i := by
  intro i; fin_cases i <;> (dsimp only [rank32H]; norm_num)

lemma rank32H_eq_OTv : ∀ i : Fin 5, ∑ k : Fin 5, rank32O k i * rank32V k = rank32H i := by
  intro i; fin_cases i <;> (rw [sum_fin5]; dsimp only [rank32O, rank32V, rank32H]; norm_num)

lemma rank32H_norm_sq : ∑ i : Fin 5, rank32H i ^ 2 = 6 := by
  rw [sum_fin5]; dsimp only [rank32H]; norm_num

lemma rank32H0_symm : IsSymmetric rank32H0 := by
  intro i j
  unfold rank32H0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hB : rank32B0 a b = rank32B0 b a := by fin_cases a <;> fin_cases b <;> rfl
  rw [hB]; ring

lemma rank32H0_offdiag_ge :
    (∀ i j : Fin 5, i ≠ j → (2756 / 2827645 : ℝ) ≤ rank32H0 i j) ∧
    rank32H0 0 3 = 2756 / 2827645 := by
  constructor
  · intro i j hij
    unfold rank32H0
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (rw [sum_fin5]; simp only [sum_fin5]; dsimp only [rank32O, rank32B0]; norm_num)
  · unfold rank32H0; rw [sum_fin5]; simp only [sum_fin5]; dsimp only [rank32O, rank32B0]; norm_num

/-- **Appendix M.3 exact five-state realization outside the original hull:**
1. Cayley equations `(I - A_0) O_A = I + A_0`, `O_B = (1 + w^2)⁻¹ [[1 - w^2, -2w], [2w, 1 - w^2]]`
   at `w = -1/12`, orthogonality `O^T O = I_5`, and `h = O^T v > 0`, `‖h‖^2 = 6`.
2. `H_0 = O^T B_0 O` has strictly positive off-diagonals with exact minimum `2756/2827645`.
3. `(Q'_0, π')` is a conservative, strictly positive-off-diagonal, detailed-balance generator.
4. All four transport equations `rank32:eq:transport` hold:
   `Q'_0 T = T B_0`, `T v = 1`, `T E_A = E_A T`, and `T^T diag(π') T = I_5 / 6`.
5. The transformed `A`-features `X' = 2 (T e_1)|_A` and `Y' = 2 (T e_2)|_A` equal the exact
   displayed fractions and exit `[-1, 1]^2` (`|X'_1| = 1493/1200 > 1`). -/
theorem rank32_exact_five_state_realization :
    -- (1) Cayley equations for `O_A` and `O_B`
    (∀ i j : Fin 3,
      ∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - rank32A0 i k) * rank32OA k j =
        (if i = j then 1 else 0) + rank32A0 i j) ∧
    (rank32OB 0 0 = (1 - (-1 / 12 : ℝ) ^ 2) / (1 + (-1 / 12 : ℝ) ^ 2) ∧
     rank32OB 0 1 = -2 * (-1 / 12 : ℝ) / (1 + (-1 / 12 : ℝ) ^ 2) ∧
     rank32OB 1 0 = 2 * (-1 / 12 : ℝ) / (1 + (-1 / 12 : ℝ) ^ 2) ∧
     rank32OB 1 1 = (1 - (-1 / 12 : ℝ) ^ 2) / (1 + (-1 / 12 : ℝ) ^ 2)) ∧
    -- (2) `H_0` minimum off-diagonal
    (∀ i j : Fin 5, i ≠ j → (2756 / 2827645 : ℝ) ≤ rank32H0 i j) ∧
    rank32H0 0 3 = 2756 / 2827645 ∧
    -- (3) `(Q'_0, π')` is a strictly positive-rate DB generator
    IsRowGenerator rank32Q'0 ∧
    (∀ i j : Fin 5, i ≠ j → 0 < rank32Q'0 i j) ∧
    IsStationary rank32Q'0 rank32Pi' ∧
    IsDetailedBalance rank32Q'0 rank32Pi' ∧
    -- (4) Transport equations `rank32:eq:transport`
    (∀ i j : Fin 5, ∑ k : Fin 5, rank32Q'0 i k * rank32T k j = ∑ k : Fin 5, rank32T i k * rank32B0 k j) ∧
    (∀ i : Fin 5, ∑ j : Fin 5, rank32T i j * rank32V j = 1) ∧
    (∀ i j : Fin 5, rank32T i j * rank32EA j = rank32EA i * rank32T i j) ∧
    (∀ i j : Fin 5, ∑ k : Fin 5, rank32T k i * rank32Pi' k * rank32T k j = if i = j then 1 / 6 else 0) ∧
    -- (5) Exact transformed `A`-features leaving `[-1, 1]^2`
    (2 * rank32T 0 1 = -13200 / 14299 ∧ 2 * rank32T 1 1 = 1493 / 1200 ∧ 2 * rank32T 2 1 = 164 / 171 ∧
     2 * rank32T 0 2 = -1260 / 14299 ∧ 2 * rank32T 1 2 = -59 / 35 ∧ 2 * rank32T 2 2 = 13349 / 10260 ∧
     1 < 2 * rank32T 1 1) := by
  have hBv : ∀ i : Fin 5, ∑ j : Fin 5, rank32B0 i j * rank32V j = 0 := by
    intro i; fin_cases i <;> (rw [sum_fin5]; dsimp only [rank32B0, rank32V]; norm_num)
  have hH0h : ∀ i : Fin 5, ∑ j : Fin 5, rank32H0 i j * rank32H j = 0 := by
    intro i
    have h1 : ∑ j : Fin 5, rank32H0 i j * rank32H j =
        ∑ a : Fin 5, rank32O a i * ∑ b : Fin 5, rank32B0 a b *
          (∑ j : Fin 5, rank32O b j * rank32H j) := by
      unfold rank32H0
      calc ∑ j : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b j) * rank32H j
          = ∑ j : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b j * rank32H j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        _ = ∑ a : Fin 5, ∑ j : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b j * rank32H j :=
              Finset.sum_comm
        _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ j : Fin 5, rank32O a i * rank32B0 a b * rank32O b j * rank32H j :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    have hOh : ∀ b : Fin 5, ∑ j : Fin 5, rank32O b j * rank32H j = rank32V b := by
      intro b
      calc ∑ j : Fin 5, rank32O b j * rank32H j
          = ∑ j : Fin 5, rank32O b j * ∑ c : Fin 5, rank32O c j * rank32V c :=
              Finset.sum_congr rfl fun j _ => by rw [rank32H_eq_OTv]
        _ = ∑ c : Fin 5, (∑ j : Fin 5, rank32O b j * rank32O c j) * rank32V c := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ c : Fin 5, (if b = c then (1 : ℝ) else 0) * rank32V c :=
              Finset.sum_congr rfl fun c _ => by rw [rank32O_orthog.2 b c]
        _ = rank32V b := by
              rw [Finset.sum_eq_single b]
              · rw [if_pos rfl, one_mul]
              · intro c _ hcb; rw [if_neg (Ne.symm hcb), zero_mul]
              · intro h; exact (h (Finset.mem_univ b)).elim
    rw [h1]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp_rw [hOh]
    rw [hBv a, mul_zero]
  have hQ'_pos_off : ∀ i j : Fin 5, i ≠ j → 0 < rank32Q'0 i j := by
    intro i j hij
    unfold rank32Q'0
    have hge := rank32H0_offdiag_ge.1 i j hij
    exact div_pos (mul_pos (by linarith) (rank32H_pos j)) (rank32H_pos i)
  have hQ'_gen : IsRowGenerator rank32Q'0 := by
    refine ⟨fun i j hij => le_of_lt (hQ'_pos_off i j hij), fun i => ?_⟩
    unfold rank32Q'0
    rw [← Finset.sum_div, hH0h i, zero_div]
  have hQ'_db : IsDetailedBalance rank32Q'0 rank32Pi' := by
    intro i j
    unfold rank32Q'0 rank32Pi'
    have hi : rank32H i ≠ 0 := ne_of_gt (rank32H_pos i)
    have hj : rank32H j ≠ 0 := ne_of_gt (rank32H_pos j)
    rw [rank32H0_symm i j]
    have hL : rank32H i ^ 2 / 6 * (rank32H0 j i * rank32H j / rank32H i) =
        rank32H0 j i * rank32H i * rank32H j / 6 := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) hi) (by norm_num)]; ring
    have hR : rank32H j ^ 2 / 6 * (rank32H0 j i * rank32H i / rank32H j) =
        rank32H0 j i * rank32H i * rank32H j / 6 := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) hj) (by norm_num)]; ring
    rw [hL, hR]
  have hQ'_stat : IsStationary rank32Q'0 rank32Pi' := by
    refine ⟨fun i => by unfold rank32Pi'; positivity, ?_, ?_⟩
    · unfold rank32Pi'; rw [← Finset.sum_div, rank32H_norm_sq]; norm_num
    · intro j
      have h1 : ∑ i : Fin 5, rank32Pi' i * rank32Q'0 i j = ∑ i : Fin 5, rank32Pi' j * rank32Q'0 j i :=
        Finset.sum_congr rfl fun i _ => hQ'_db i j
      rw [h1, ← Finset.mul_sum, hQ'_gen.2 j, mul_zero]
  refine ⟨?_, ?_, rank32H0_offdiag_ge.1, rank32H0_offdiag_ge.2,
    hQ'_gen, hQ'_pos_off, hQ'_stat, hQ'_db, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      (rw [sum_fin3]; dsimp only [rank32A0, rank32OA]; simp only [Fin.ext_iff]; norm_num)
  · dsimp only [rank32OB]; norm_num
  · -- `Q'_0 T = T B_0`
    intro i j
    have hi : rank32H i ≠ 0 := ne_of_gt (rank32H_pos i)
    unfold rank32Q'0 rank32T
    have hL : ∑ k : Fin 5, rank32H0 i k * rank32H k / rank32H i * (rank32O j k / rank32H k) =
        (∑ k : Fin 5, rank32H0 i k * rank32O j k) / rank32H i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : rank32H k ≠ 0 := ne_of_gt (rank32H_pos k)
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hi hk) hi]; ring
    have hR : ∑ k : Fin 5, rank32O k i / rank32H i * rank32B0 k j =
        (∑ k : Fin 5, rank32O k i * rank32B0 k j) / rank32H i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR]
    congr 1
    -- `H_0 O^T = O^T B_0`
    unfold rank32H0
    calc ∑ k : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b k) * rank32O j k
        = ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b *
            (∑ k : Fin 5, rank32O b k * rank32O j k) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * (if b = j then 1 else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [rank32O_orthog.2 b j]
      _ = ∑ a : Fin 5, rank32O a i * rank32B0 a j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [if_pos rfl, mul_one]
            · intro b _ hbj; rw [if_neg hbj, mul_zero]
            · intro h; exact (h (Finset.mem_univ j)).elim
  · -- `T v = 1`
    intro i
    unfold rank32T
    have h1 : ∑ j : Fin 5, rank32O j i / rank32H i * rank32V j =
        (∑ j : Fin 5, rank32O j i * rank32V j) / rank32H i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, rank32H_eq_OTv i, div_self (ne_of_gt (rank32H_pos i))]
  · -- `T E_A = E_A T`
    intro i j
    unfold rank32T
    fin_cases i <;> fin_cases j <;> dsimp only [rank32O, rank32EA] <;> ring
  · -- `T^T diag(π') T = I_5 / 6`
    intro i j
    unfold rank32T rank32Pi'
    have hterm : ∑ k : Fin 5, rank32O i k / rank32H k * (rank32H k ^ 2 / 6) * (rank32O j k / rank32H k) =
        (∑ k : Fin 5, rank32O i k * rank32O j k) / 6 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : rank32H k ≠ 0 := ne_of_gt (rank32H_pos k)
      have h1 : rank32O i k / rank32H k * (rank32H k ^ 2 / 6) * (rank32O j k / rank32H k) =
          (rank32O i k * rank32H k ^ 2 * rank32O j k) / (rank32H k * 6 * rank32H k) := by
        rw [div_mul_div_comm, div_mul_div_comm]
      rw [h1, div_eq_div_iff (mul_ne_zero (mul_ne_zero hk (by norm_num)) hk) (by norm_num)]
      ring
    rw [hterm, rank32O_orthog.2 i j]
    split_ifs <;> norm_num
  · -- Transformed features `X', Y'`
    unfold rank32T
    dsimp only [rank32O, rank32H]
    norm_num

end ConcreteFixture

section OpenFamily

/-- Rank-1 minus diagonal shift `K = 1 1^T - 6 I_6` (Appendix M.4). -/
def rank32K : Fin 6 → Fin 6 → ℝ
  | 0, 0 => -5 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1  | 0, 5 => 1
  | 1, 0 => 1  | 1, 1 => -5 | 1, 2 => 1  | 1, 3 => 1  | 1, 4 => 1  | 1, 5 => 1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -5 | 2, 3 => 1  | 2, 4 => 1  | 2, 5 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => -5 | 3, 4 => 1  | 3, 5 => 1
  | 4, 0 => 1  | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => 1  | 4, 4 => -5 | 4, 5 => 1
  | 5, 0 => 1  | 5, 1 => 1  | 5, 2 => 1  | 5, 3 => 1  | 5, 4 => 1  | 5, 5 => -5

/-- Shifted center generator `Q_* = Q_0 + (1 1^T - 6 I_6)` (Appendix M.4). -/
def rank32QStar (i j : Fin 6) : ℝ :=
  rank32Q0 i j + rank32K i j

/-- Apply a finite word of operations (`false` = `B`, `true` = `E_A`) to a vector `x : Fin 5 → ℝ`. -/
def wordApply5 (B : Fin 5 → Fin 5 → ℝ) (E : Fin 5 → ℝ) : List Bool → (Fin 5 → ℝ) → (Fin 5 → ℝ)
  | [], x => x
  | false :: rest, x => matVec B (wordApply5 B E rest x)
  | true :: rest, x => fun i => E i * wordApply5 B E rest x i

/-- Cyclicity of `v` under `(B, E)`: the only vector orthogonal to every `(B, E)`-word on `v` is `0`. -/
def IsCyclic5 (B : Fin 5 → Fin 5 → ℝ) (E v : Fin 5 → ℝ) : Prop :=
  ∀ u : Fin 5 → ℝ, (∀ w : List Bool, ∑ i : Fin 5, u i * wordApply5 B E w v i = 0) →
    ∀ i : Fin 5, u i = 0

set_option maxHeartbeats 800000 in
/-- **Theorem M.2 (Open relative family with one fixed compression map, `rank32:thm:open-family`):**
Every real symmetric `Q : Fin 6 → Fin 6 → ℝ` with `Q 1 = 0`, `Q z = λ z`, and operator norm
`‖Q - Q_*‖_2 < 1/4` (expressed directly as `∀ u ≠ 0, ‖(Q - Q_*) u‖_2^2 < (1/4)^2 ‖u‖_2^2`) satisfies:
1. `Q` is a conservative, strictly positive-off-diagonal detailed-balance generator at uniform `π = 1/6`.
2. Reduced matrix `B = P^T Q P` satisfies `Q P = P B`, `B v = 0`, and complete cyclicity of `v`
   under `(B, E_A)` (complete chronological rank `5`).
3. With the fixed matrix `O`, `H = O^T B O` has strictly positive off-diagonals and `H h = 0`.
4. With the fixed map `T = D⁻¹ O^T` and `π'_i = h_i^2 / 6`, `Q' = D⁻¹ H D` is a conservative,
   strictly positive-off-diagonal detailed-balance generator satisfying all four transport equations
   `Q' T = T B`, `T v = 1`, `T E_A = E_A T`, `T^T diag(π') T = I_5 / 6`. -/
theorem rank32_open_family {Q : Fin 6 → Fin 6 → ℝ} {lam : ℝ}
    (hQ_symm : IsSymmetric Q)
    (hQ_row : ∀ i : Fin 6, ∑ j : Fin 6, Q i j = 0)
    (hQ_z : ∀ i : Fin 6, ∑ j : Fin 6, Q i j * rank32Z j = lam * rank32Z i)
    (hE_op : ∀ u : Fin 6 → ℝ, (∃ i : Fin 6, u i ≠ 0) →
      ∑ i : Fin 6, (∑ j : Fin 6, (Q i j - rank32QStar i j) * u j) ^ 2 <
        (1 / 4 : ℝ) ^ 2 * ∑ i : Fin 6, u i ^ 2) :
    let B : Fin 5 → Fin 5 → ℝ := fun a b => ∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b
    let H : Fin 5 → Fin 5 → ℝ := fun i j => ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * B a b * rank32O b j
    let Q' : Fin 5 → Fin 5 → ℝ := fun i j => H i j * rank32H j / rank32H i
    IsRowGenerator Q ∧ (∀ i j : Fin 6, i ≠ j → 0 < Q i j) ∧ IsDetailedBalance Q (fun _ => 1 / 6) ∧
    (∀ k : Fin 6, ∀ j : Fin 5, ∑ m : Fin 6, Q k m * rank32P m j = ∑ m : Fin 5, rank32P k m * B m j) ∧
    IsCyclic5 B rank32EA rank32V ∧
    IsRowGenerator Q' ∧ (∀ i j : Fin 5, i ≠ j → 0 < Q' i j) ∧
    IsStationary Q' rank32Pi' ∧ IsDetailedBalance Q' rank32Pi' ∧
    (∀ i j : Fin 5, ∑ k : Fin 5, Q' i k * rank32T k j = ∑ k : Fin 5, rank32T i k * B k j) ∧
    (∀ i : Fin 5, ∑ j : Fin 5, rank32T i j * rank32V j = 1) ∧
    (∀ i j : Fin 5, rank32T i j * rank32EA j = rank32EA i * rank32T i j) ∧
    (∀ i j : Fin 5, ∑ k : Fin 5, rank32T k i * rank32Pi' k * rank32T k j = if i = j then 1 / 6 else 0) := by
  intro B H Q'
  let E : Fin 6 → Fin 6 → ℝ := fun i j => Q i j - rank32QStar i j
  -- Helper: `P P^T w + (z^T w / 4) z = w` and Bessel inequality `‖P^T w‖^2 ≤ ‖w‖^2`
  have hP_proj : ∀ w : Fin 6 → ℝ, ∀ k : Fin 6,
      (∑ m : Fin 5, rank32P k m * ∑ r : Fin 6, rank32P r m * w r) +
        rank32Z k * (∑ r : Fin 6, rank32Z r * w r) / 4 = w k := by
    intro w k
    fin_cases k <;> (rw [sum_fin5]; simp only [sum_fin6]; dsimp only [rank32P, rank32Z]; ring_nf; rfl)
  have hP_bessel : ∀ w : Fin 6 → ℝ,
      ∑ m : Fin 5, (∑ r : Fin 6, rank32P r m * w r) ^ 2 ≤ ∑ r : Fin 6, w r ^ 2 := by
    intro w
    have hid : ∑ m : Fin 5, (∑ r : Fin 6, rank32P r m * w r) ^ 2 +
        (∑ r : Fin 6, rank32Z r * w r) ^ 2 / 4 = ∑ r : Fin 6, w r ^ 2 := by
      rw [sum_fin5]; simp only [sum_fin6]; dsimp only [rank32P, rank32Z]; ring
    nlinarith [sq_nonneg (∑ r : Fin 6, rank32Z r * w r)]
  have hO_isom : ∀ y : Fin 5 → ℝ,
      ∑ i : Fin 5, (∑ m : Fin 5, rank32O m i * y m) ^ 2 = ∑ m : Fin 5, y m ^ 2 := by
    intro y
    calc ∑ i : Fin 5, (∑ m : Fin 5, rank32O m i * y m) ^ 2
        = ∑ i : Fin 5, (∑ m : Fin 5, rank32O m i * y m) * (∑ n : Fin 5, rank32O n i * y n) :=
            Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ m : Fin 5, ∑ n : Fin 5, y m * y n * (∑ i : Fin 5, rank32O m i * rank32O n i) := by
            have h1 : ∀ i : Fin 5,
                (∑ m : Fin 5, rank32O m i * y m) * (∑ n : Fin 5, rank32O n i * y n) =
                ∑ m : Fin 5, ∑ n : Fin 5, y m * y n * (rank32O m i * rank32O n i) := fun i => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
      _ = ∑ m : Fin 5, ∑ n : Fin 5, y m * y n * (if m = n then 1 else 0) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [rank32O_orthog.2 m n]
      _ = ∑ m : Fin 5, y m ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_eq_single m]
            · rw [if_pos rfl, mul_one, sq]
            · intro n _ hnm; rw [if_neg (Ne.symm hnm), mul_zero]
            · intro h; exact (h (Finset.mem_univ m)).elim
  have hP_isom : ∀ y : Fin 5 → ℝ,
      ∑ r : Fin 6, (∑ m : Fin 5, rank32P r m * y m) ^ 2 = ∑ m : Fin 5, y m ^ 2 := by
    intro y
    rw [sum_fin6, sum_fin5]; simp only [sum_fin5]; dsimp only [rank32P]; ring
  -- (1) Off-diagonal positivity of `Q`
  have hE_entry : ∀ i j : Fin 6, |E i j| < 1 / 4 := by
    intro i j
    let ej : Fin 6 → ℝ := fun k => if k = j then 1 else 0
    have hej_nz : ∃ k : Fin 6, ej k ≠ 0 := ⟨j, by dsimp only [ej]; rw [if_pos rfl]; norm_num⟩
    have hnorm : ∑ k : Fin 6, ej k ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · dsimp only [ej]; rw [if_pos rfl]; norm_num
      · intro k _ hkj; dsimp only [ej]; rw [if_neg hkj]; norm_num
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hlt := hE_op ej hej_nz
    rw [hnorm, mul_one] at hlt
    have hcol : ∀ k : Fin 6, ∑ m : Fin 6, (Q k m - rank32QStar k m) * ej m = E k j := fun k => by
      rw [Finset.sum_eq_single j]
      · dsimp only [ej, E]; rw [if_pos rfl, mul_one]
      · intro m _ hmj; dsimp only [ej]; rw [if_neg hmj, mul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simp_rw [hcol] at hlt
    have hle : E i j ^ 2 ≤ ∑ k : Fin 6, E k j ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (E k j)) (Finset.mem_univ i)
    have hsq : E i j ^ 2 < (1 / 4 : ℝ) ^ 2 := lt_of_le_of_lt hle hlt
    rw [abs_lt]; constructor <;> nlinarith
  have hQ_pos_off : ∀ i j : Fin 6, i ≠ j → 0 < Q i j := by
    intro i j hij
    have hstar : (1 : ℝ) ≤ rank32QStar i j := by
      unfold rank32QStar
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | (dsimp only [rank32Q0, rank32K]; norm_num)
    have habs := abs_lt.mp (hE_entry i j)
    dsimp only [E] at habs
    linarith
  have hQ_gen : IsRowGenerator Q := ⟨fun i j hij => le_of_lt (hQ_pos_off i j hij), hQ_row⟩
  have hQ_db : IsDetailedBalance Q (fun _ => 1 / 6) := fun i j => by rw [hQ_symm i j]
  -- (2) Reduction `Q P = P B`
  have hQP_PB : ∀ k : Fin 6, ∀ j : Fin 5,
      ∑ m : Fin 6, Q k m * rank32P m j = ∑ m : Fin 5, rank32P k m * B m j := by
    intro k j
    have horth : ∑ r : Fin 6, rank32Z r * (∑ m : Fin 6, Q r m * rank32P m j) = 0 := by
      calc ∑ r : Fin 6, rank32Z r * (∑ m : Fin 6, Q r m * rank32P m j)
          = ∑ m : Fin 6, (∑ r : Fin 6, Q m r * rank32Z r) * rank32P m j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => by rw [hQ_symm r m]; ring
        _ = ∑ m : Fin 6, (lam * rank32Z m) * rank32P m j :=
              Finset.sum_congr rfl fun m _ => by rw [hQ_z m]
        _ = lam * ∑ m : Fin 6, rank32P m j * rank32Z m := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
        _ = 0 := by rw [rank32Q0_structure.2.2.2.2.1 j, mul_zero]
    have hproj := hP_proj (fun r => ∑ m : Fin 6, Q r m * rank32P m j) k
    rw [horth, mul_zero, zero_div, add_zero] at hproj
    rw [← hproj]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    dsimp only [B]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hB_symm : IsSymmetric B := by
    intro a b
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by rw [hQ_symm k m]; ring
  have hBv : ∀ a : Fin 5, ∑ b : Fin 5, B a b * rank32V b = 0 := by
    intro a
    have hPv : ∀ m : Fin 6, ∑ b : Fin 5, rank32P m b * rank32V b = 1 := by
      intro m; fin_cases m <;> (rw [sum_fin5]; dsimp only [rank32P, rank32V]; norm_num)
    dsimp only [B]
    calc ∑ b : Fin 5, (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) * rank32V b
        = ∑ k : Fin 6, rank32P k a * ∑ m : Fin 6, Q k m * (∑ b : Fin 5, rank32P m b * rank32V b) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ k : Fin 6, rank32P k a * ∑ m : Fin 6, Q k m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1; exact Finset.sum_congr rfl fun m _ => by rw [hPv m, mul_one]
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hQ_row k, mul_zero]
  -- (3) Center `H_* = O^T P^T Q_* P O = H_0 + h h^T - 6 I_5` and perturbation bound `|H - H_*| < 1/4`
  have hH_star_id : ∀ i j : Fin 5,
      ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i *
        (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) * rank32O b j =
      rank32H0 i j + rank32H i * rank32H j - (if i = j then 6 else 0) := by
    intro i j
    have hBstar : ∀ a b : Fin 5,
        ∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b =
        rank32B0 a b + rank32V a * rank32V b - (if a = b then 6 else 0) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        (rw [sum_fin6]; simp only [sum_fin6]; unfold rank32QStar;
         dsimp only [rank32P, rank32Q0, rank32K, rank32B0, rank32V]; norm_num)
    simp_rw [hBstar]
    have hsplit :
        ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * (rank32B0 a b + rank32V a * rank32V b - (if a = b then 6 else 0)) * rank32O b j =
        (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * rank32B0 a b * rank32O b j) +
        (∑ a : Fin 5, rank32O a i * rank32V a) * (∑ b : Fin 5, rank32O b j * rank32V b) -
        6 * (∑ a : Fin 5, rank32O a i * rank32O a j) := by
      have hmid : (∑ a : Fin 5, rank32O a i * rank32V a) * (∑ b : Fin 5, rank32O b j * rank32V b) =
          ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * (rank32V a * rank32V b) * rank32O b j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      have hdiag : 6 * (∑ a : Fin 5, rank32O a i * rank32O a j) =
          ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * (if a = b then (6 : ℝ) else 0) * rank32O b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [if_pos rfl]; ring
        · intro b _ hba; rw [if_neg (Ne.symm hba)]; ring
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hmid, hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit, rank32H_eq_OTv i, rank32H_eq_OTv j, rank32O_orthog.1 i j]
    unfold rank32H0
    split_ifs <;> ring
  have hH_pert : ∀ i j : Fin 5,
      |H i j - (rank32H0 i j + rank32H i * rank32H j - (if i = j then 6 else 0))| < 1 / 4 := by
    intro i j
    rw [← hH_star_id i j]
    let u : Fin 6 → ℝ := fun m => ∑ b : Fin 5, rank32P m b * rank32O b j
    have hu_norm : ∑ m : Fin 6, u m ^ 2 = 1 := by
      dsimp only [u]
      rw [hP_isom]
      have h1 := rank32O_orthog.1 j j
      rw [if_pos rfl] at h1
      simpa only [sq] using h1
    have hu_nz : ∃ m : Fin 6, u m ≠ 0 := by
      by_contra h0; push_neg at h0
      have : ∑ m : Fin 6, u m ^ 2 = 0 := Finset.sum_eq_zero fun m _ => by rw [h0 m]; ring
      linarith
    let Eu : Fin 6 → ℝ := fun k => ∑ m : Fin 6, (Q k m - rank32QStar k m) * u m
    have hEu_lt : ∑ k : Fin 6, Eu k ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hlt := hE_op u hu_nz
      rw [hu_norm, mul_one] at hlt
      exact hlt
    have hdiff_eq : ∀ r : Fin 5,
        H r j - (∑ a : Fin 5, ∑ b : Fin 5, rank32O a r *
          (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) * rank32O b j) =
        ∑ a : Fin 5, rank32O a r * (∑ k : Fin 6, rank32P k a * Eu k) := by
      intro r
      dsimp only [H, B, Eu, u]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hinner : ∑ b : Fin 5, (rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) * rank32O b j -
          rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) * rank32O b j) =
          ∑ k : Fin 6, rank32O a r * (rank32P k a * ∑ m : Fin 6, (Q k m - rank32QStar k m) * ∑ b : Fin 5, rank32P m b * rank32O b j) := by
        calc ∑ b : Fin 5, (rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) * rank32O b j -
              rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) * rank32O b j)
            = ∑ b : Fin 5, ∑ k : Fin 6, ∑ m : Fin 6,
                rank32O a r * (rank32P k a * ((Q k m - rank32QStar k m) * (rank32P m b * rank32O b j))) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hsub :
                    (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) -
                    (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) =
                    ∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * (Q k m - rank32QStar k m) * rank32P m b := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun m _ => by ring
                have hfac :
                    rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) * rank32O b j -
                    rank32O a r * (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b) * rank32O b j =
                    rank32O a r * ((∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * Q k m * rank32P m b) -
                      (∑ k : Fin 6, ∑ m : Fin 6, rank32P k a * rank32QStar k m * rank32P m b)) * rank32O b j := by ring
                rw [hfac, hsub, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ k : Fin 6, ∑ b : Fin 5, ∑ m : Fin 6,
                rank32O a r * (rank32P k a * ((Q k m - rank32QStar k m) * (rank32P m b * rank32O b j))) := Finset.sum_comm
          _ = ∑ k : Fin 6, ∑ m : Fin 6, ∑ b : Fin 5,
                rank32O a r * (rank32P k a * ((Q k m - rank32QStar k m) * (rank32P m b * rank32O b j))) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact hinner
    have hsq_le : (∑ a : Fin 5, rank32O a i * (∑ k : Fin 6, rank32P k a * Eu k)) ^ 2 ≤
        ∑ k : Fin 6, Eu k ^ 2 := by
      calc (∑ a : Fin 5, rank32O a i * (∑ k : Fin 6, rank32P k a * Eu k)) ^ 2
          ≤ ∑ r : Fin 5, (∑ a : Fin 5, rank32O a r * (∑ k : Fin 6, rank32P k a * Eu k)) ^ 2 :=
              Finset.single_le_sum (f := fun r => (∑ a : Fin 5, rank32O a r * (∑ k : Fin 6, rank32P k a * Eu k)) ^ 2)
                (fun r _ => sq_nonneg _) (Finset.mem_univ i)
        _ = ∑ a : Fin 5, (∑ k : Fin 6, rank32P k a * Eu k) ^ 2 := hO_isom _
        _ ≤ ∑ k : Fin 6, Eu k ^ 2 := hP_bessel Eu
    rw [hdiff_eq i, abs_lt]
    have hsq : (∑ a : Fin 5, rank32O a i * (∑ k : Fin 6, rank32P k a * Eu k)) ^ 2 < (1 / 4 : ℝ) ^ 2 :=
      lt_of_le_of_lt hsq_le hEu_lt
    constructor <;> nlinarith
  have hH_off_pos : ∀ i j : Fin 5, i ≠ j → 0 < H i j := by
    intro i j hij
    have hpert := abs_lt.mp (hH_pert i j)
    rw [if_neg hij, sub_zero] at hpert
    have hH0_ge := rank32H0_offdiag_ge.1 i j hij
    have hmin : ∀ r : Fin 5, (119 / 145 : ℝ) ≤ rank32H r := by
      intro r; fin_cases r <;> (dsimp only [rank32H]; norm_num)
    have hhh : (119 / 145 : ℝ) ^ 2 ≤ rank32H i * rank32H j := by
      nlinarith [hmin i, hmin j]
    linarith
  -- (4) `H` symmetry, `H h = 0`, and properties of `Q'` and `T`
  have hH_symm : IsSymmetric H := by
    intro i j
    dsimp only [H]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hB_symm a b]; ring
  have hHh : ∀ i : Fin 5, ∑ j : Fin 5, H i j * rank32H j = 0 := by
    intro i
    have hOh : ∀ b : Fin 5, ∑ j : Fin 5, rank32O b j * rank32H j = rank32V b := by
      intro b
      calc ∑ j : Fin 5, rank32O b j * rank32H j
          = ∑ j : Fin 5, rank32O b j * ∑ c : Fin 5, rank32O c j * rank32V c :=
              Finset.sum_congr rfl fun j _ => by rw [rank32H_eq_OTv]
        _ = ∑ c : Fin 5, (∑ j : Fin 5, rank32O b j * rank32O c j) * rank32V c := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ c : Fin 5, (if b = c then (1 : ℝ) else 0) * rank32V c :=
              Finset.sum_congr rfl fun c _ => by rw [rank32O_orthog.2 b c]
        _ = rank32V b := by
              rw [Finset.sum_eq_single b]
              · rw [if_pos rfl, one_mul]
              · intro c _ hcb; rw [if_neg (Ne.symm hcb), zero_mul]
              · intro h; exact (h (Finset.mem_univ b)).elim
    dsimp only [H]
    have hstep : ∀ (M : Fin 5 → Fin 5 → ℝ),
        ∑ j : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b j) * rank32H j =
        ∑ a : Fin 5, rank32O a i * ∑ b : Fin 5, M a b * (∑ j : Fin 5, rank32O b j * rank32H j) := by
      intro M
      calc ∑ j : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b j) * rank32H j
          = ∑ j : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b j * rank32H j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        _ = ∑ a : Fin 5, ∑ j : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b j * rank32H j :=
              Finset.sum_comm
        _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ j : Fin 5, rank32O a i * M a b * rank32O b j * rank32H j :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin 5, rank32O a i * ∑ b : Fin 5, M a b * (∑ j : Fin 5, rank32O b j * rank32H j) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    calc ∑ j : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * B a b * rank32O b j) * rank32H j
        = ∑ a : Fin 5, rank32O a i * ∑ b : Fin 5, B a b * (∑ j : Fin 5, rank32O b j * rank32H j) := hstep B
      _ = ∑ a : Fin 5, rank32O a i * ∑ b : Fin 5, B a b * rank32V b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; exact Finset.sum_congr rfl fun b _ => by rw [hOh b]
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hBv a, mul_zero]
  have hQ'_pos_off : ∀ i j : Fin 5, i ≠ j → 0 < Q' i j := fun i j hij =>
    div_pos (mul_pos (hH_off_pos i j hij) (rank32H_pos j)) (rank32H_pos i)
  have hQ'_gen : IsRowGenerator Q' := by
    refine ⟨fun i j hij => le_of_lt (hQ'_pos_off i j hij), fun i => ?_⟩
    dsimp only [Q']; rw [← Finset.sum_div, hHh i, zero_div]
  have hQ'_db : IsDetailedBalance Q' rank32Pi' := by
    intro i j
    dsimp only [Q']; unfold rank32Pi'
    have hi : rank32H i ≠ 0 := ne_of_gt (rank32H_pos i)
    have hj : rank32H j ≠ 0 := ne_of_gt (rank32H_pos j)
    rw [hH_symm i j]
    have hL : rank32H i ^ 2 / 6 * (H j i * rank32H j / rank32H i) =
        H j i * rank32H i * rank32H j / 6 := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) hi) (by norm_num)]; ring
    have hR : rank32H j ^ 2 / 6 * (H j i * rank32H i / rank32H j) =
        H j i * rank32H i * rank32H j / 6 := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) hj) (by norm_num)]; ring
    rw [hL, hR]
  have hQ'_stat : IsStationary Q' rank32Pi' := by
    refine ⟨fun i => by unfold rank32Pi'; positivity, ?_, ?_⟩
    · unfold rank32Pi'; rw [← Finset.sum_div, rank32H_norm_sq]; norm_num
    · intro j
      have h1 : ∑ i : Fin 5, rank32Pi' i * Q' i j = ∑ i : Fin 5, rank32Pi' j * Q' j i :=
        Finset.sum_congr rfl fun i _ => hQ'_db i j
      rw [h1, ← Finset.mul_sum, hQ'_gen.2 j, mul_zero]
  have hQ'T_TB : ∀ i j : Fin 5,
      ∑ k : Fin 5, Q' i k * rank32T k j = ∑ k : Fin 5, rank32T i k * B k j := by
    intro i j
    have hi : rank32H i ≠ 0 := ne_of_gt (rank32H_pos i)
    dsimp only [Q']; unfold rank32T
    have hL : ∑ k : Fin 5, H i k * rank32H k / rank32H i * (rank32O j k / rank32H k) =
        (∑ k : Fin 5, H i k * rank32O j k) / rank32H i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : rank32H k ≠ 0 := ne_of_gt (rank32H_pos k)
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hi hk) hi]; ring
    have hR : ∑ k : Fin 5, rank32O k i / rank32H i * B k j =
        (∑ k : Fin 5, rank32O k i * B k j) / rank32H i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR]; congr 1
    dsimp only [H]
    have hstep : ∀ (M : Fin 5 → Fin 5 → ℝ),
        ∑ k : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b k) * rank32O j k =
        ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * (∑ k : Fin 5, rank32O b k * rank32O j k) := by
      intro M
      calc ∑ k : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b k) * rank32O j k
          = ∑ k : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b k * rank32O j k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        _ = ∑ a : Fin 5, ∑ k : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * rank32O b k * rank32O j k :=
              Finset.sum_comm
        _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 5, rank32O a i * M a b * rank32O b k * rank32O j k :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * M a b * (∑ k : Fin 5, rank32O b k * rank32O j k) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ k : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * B a b * rank32O b k) * rank32O j k
        = ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * B a b * (∑ k : Fin 5, rank32O b k * rank32O j k) := hstep B
      _ = ∑ a : Fin 5, ∑ b : Fin 5, rank32O a i * B a b * (if b = j then 1 else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [rank32O_orthog.2 b j]
      _ = ∑ a : Fin 5, rank32O a i * B a j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [if_pos rfl, mul_one]
            · intro b _ hbj; rw [if_neg hbj, mul_zero]
            · intro h; exact (h (Finset.mem_univ j)).elim
  -- (5) Complete cyclicity of `v` under `(B, E_A)`
  have hcyc : IsCyclic5 B rank32EA rank32V := by
    intro u hu
    have hw_nil := hu []
    have hw_t := hu [true]
    have hw_ft := hu [false, true]
    have hw_tft := hu [true, false, true]
    have hw_fft := hu [false, false, true]
    have hw_ftft := hu [false, true, false, true]
    dsimp only [wordApply5] at hw_nil hw_t hw_ft hw_tft hw_fft hw_ftft
    -- Step A: `u 0 = 0` and `u 3 + u 4 = 0`
    have hu0 : u 0 = 0 := by
      rw [sum_fin5] at hw_t; dsimp only [rank32EA, rank32V] at hw_t; linarith
    have hu34 : u 3 + u 4 = 0 := by
      rw [sum_fin5] at hw_nil; dsimp only [rank32V] at hw_nil; linarith
    -- Step B: `B (E_A v)` on `B`-block has distinct coordinates `d4 ≠ d5`, forcing `u 3 = u 4 = 0`
    set d4 := B 3 0 * 2
    set d5 := B 4 0 * 2
    have hBeav : ∀ i : Fin 5, matVec B (fun j => rank32EA j * rank32V j) i = B i 0 * 2 := by
      intro i; unfold matVec; rw [sum_fin5]; dsimp only [rank32EA, rank32V]; ring
    have hd_diff : d4 ≠ d5 := by
      -- `d4 = (Q 1_A)_4`, `d5 = (Q 1_A)_5`; at `Q_*`, `(Q_* 1_A)_4 = 12`, `(Q_* 1_A)_5 = 8`
      let oneA : Fin 6 → ℝ := fun
        | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0
      have honeA_nz : ∃ k : Fin 6, oneA k ≠ 0 := ⟨0, by dsimp only [oneA]; norm_num⟩
      have honeA_norm : ∑ k : Fin 6, oneA k ^ 2 = 4 := by
        rw [sum_fin6]; dsimp only [oneA]; norm_num
      have hlt := hE_op oneA honeA_nz
      rw [honeA_norm] at hlt
      set e4 := ∑ j : Fin 6, (Q 4 j - rank32QStar 4 j) * oneA j
      set e5 := ∑ j : Fin 6, (Q 5 j - rank32QStar 5 j) * oneA j
      have hd4_eq : d4 = 12 + e4 := by
        dsimp only [d4, e4, B]; rw [sum_fin6]; simp only [sum_fin6]
        unfold rank32QStar; dsimp only [rank32P, rank32Q0, rank32K, oneA]; ring
      have hd5_eq : d5 = 8 + e5 := by
        dsimp only [d5, e5, B]; rw [sum_fin6]; simp only [sum_fin6]
        unfold rank32QStar; dsimp only [rank32P, rank32Q0, rank32K, oneA]; ring
      have hle45 : e4 ^ 2 + e5 ^ 2 ≤ ∑ i : Fin 6, (∑ j : Fin 6, (Q i j - rank32QStar i j) * oneA j) ^ 2 := by
        rw [sum_fin6]
        have he4_def : ∑ j : Fin 6, (Q 4 j - rank32QStar 4 j) * oneA j = e4 := rfl
        have he5_def : ∑ j : Fin 6, (Q 5 j - rank32QStar 5 j) * oneA j = e5 := rfl
        rw [he4_def, he5_def]
        linarith only [sq_nonneg (∑ j : Fin 6, (Q 0 j - rank32QStar 0 j) * oneA j),
          sq_nonneg (∑ j : Fin 6, (Q 1 j - rank32QStar 1 j) * oneA j),
          sq_nonneg (∑ j : Fin 6, (Q 2 j - rank32QStar 2 j) * oneA j),
          sq_nonneg (∑ j : Fin 6, (Q 3 j - rank32QStar 3 j) * oneA j)]
      intro heq
      have hdiff4 : e4 - e5 = -4 := by linarith only [hd4_eq, hd5_eq, heq]
      have hsum_lt : e4 ^ 2 + e5 ^ 2 < 1 / 4 := by
        have hlt' : ∑ i : Fin 6, (∑ j : Fin 6, (Q i j - rank32QStar i j) * oneA j) ^ 2 < 1 / 4 := by
          linarith only [hlt]
        linarith only [hle45, hlt']
      nlinarith only [hdiff4, hsum_lt, sq_nonneg (e4 + e5)]
    have hu3 : u 3 = 0 := by
      have hsub : ∑ i : Fin 5, u i * ((1 - rank32EA i) * matVec B (fun j => rank32EA j * rank32V j) i) = 0 := by
        have h1 : ∑ i : Fin 5, u i * ((1 - rank32EA i) * matVec B (fun j => rank32EA j * rank32V j) i) =
            (∑ i : Fin 5, u i * matVec B (fun j => rank32EA j * rank32V j) i) -
            (∑ i : Fin 5, u i * (rank32EA i * matVec B (fun j => rank32EA j * rank32V j) i)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hw_ft, hw_tft, sub_self]
      simp_rw [hBeav] at hsub
      rw [sum_fin5] at hsub
      dsimp only [rank32EA] at hsub
      ring_nf at hsub
      have hmul : u 3 * (d4 - d5) = 0 := by
        have hu4_eq : u 4 = -u 3 := by linarith only [hu34]
        rw [hu4_eq] at hsub
        calc u 3 * (d4 - d5) = u 3 * (B 3 0 * 2) + -u 3 * (B 4 0 * 2) := by
              dsimp only [d4, d5]; ring
          _ = 0 := by linarith only [hsub]
      rcases mul_eq_zero.mp hmul with h0 | hd0
      · exact h0
      · exact (hd_diff (by linarith only [hd0])).elim
    have hu4 : u 4 = 0 := by linarith only [hu34, hu3]
    -- Step C: `⟨u, B e_3⟩ = 0` and `⟨u, B e_4⟩ = 0`, forcing `u 1 = u 2 = 0` via `‖E w_A‖_2 < (1/4) ‖w_A‖_2`
    have huB34_sum : u 1 * (B 1 3 + B 1 4) + u 2 * (B 2 3 + B 2 4) = 0 := by
      have h1 : ∀ i : Fin 5, B i 0 * 2 + B i 3 + B i 4 = 0 := by
        intro i; have h := hBv i; rw [sum_fin5] at h; dsimp only [rank32V] at h; linarith only [h]
      simp_rw [hBeav] at hw_ft
      rw [sum_fin5] at hw_ft
      have h1' : B 1 0 * 2 = -(B 1 3 + B 1 4) := by linarith only [h1 1]
      have h2' : B 2 0 * 2 = -(B 2 3 + B 2 4) := by linarith only [h1 2]
      rw [hu0, hu3, hu4, h1', h2'] at hw_ft
      linarith only [hw_ft]
    have huB34_wt : u 1 * (B 1 3 * d4 + B 1 4 * d5) + u 2 * (B 2 3 * d4 + B 2 4 * d5) = 0 := by
      have hsub : ∑ i : Fin 5, u i * matVec B (fun j => (1 - rank32EA j) * (B j 0 * 2)) i = 0 := by
        have h1 : ∀ i : Fin 5,
            matVec B (fun j => (1 - rank32EA j) * (B j 0 * 2)) i =
            matVec B (matVec B (fun j => rank32EA j * rank32V j)) i -
            matVec B (fun j => rank32EA j * matVec B (fun k => rank32EA k * rank32V k) j) i := by
          intro i
          change (∑ j : Fin 5, B i j * ((1 - rank32EA j) * (B j 0 * 2))) =
            (∑ j : Fin 5, B i j * matVec B (fun k => rank32EA k * rank32V k) j) -
            (∑ j : Fin 5, B i j * (rank32EA j * matVec B (fun k => rank32EA k * rank32V k) j))
          simp_rw [hBeav]
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        have h2 : ∑ i : Fin 5, u i * (matVec B (matVec B (fun j => rank32EA j * rank32V j)) i -
            matVec B (fun j => rank32EA j * matVec B (fun k => rank32EA k * rank32V k) j) i) =
            (∑ i : Fin 5, u i * matVec B (matVec B (fun j => rank32EA j * rank32V j)) i) -
            (∑ i : Fin 5, u i * matVec B (fun j => rank32EA j * matVec B (fun k => rank32EA k * rank32V k) j) i) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2, hw_fft, hw_ftft, sub_self]
      have heval : ∀ i : Fin 5,
          matVec B (fun j => (1 - rank32EA j) * (B j 0 * 2)) i = B i 3 * d4 + B i 4 * d5 := by
        intro i; unfold matVec; rw [sum_fin5]; dsimp only [rank32EA, d4, d5]; ring
      simp_rw [heval] at hsub
      rw [sum_fin5] at hsub
      rw [hu0, hu3, hu4] at hsub
      linarith only [hsub]
    have huB3 : u 1 * B 1 3 + u 2 * B 2 3 = 0 := by
      have hmul : (d4 - d5) * (u 1 * B 1 3 + u 2 * B 2 3) = 0 := by
        have h1 : (d4 - d5) * (u 1 * B 1 3 + u 2 * B 2 3) =
            (u 1 * (B 1 3 * d4 + B 1 4 * d5) + u 2 * (B 2 3 * d4 + B 2 4 * d5)) -
            d5 * (u 1 * (B 1 3 + B 1 4) + u 2 * (B 2 3 + B 2 4)) := by ring
        rw [h1, huB34_wt, huB34_sum]; ring
      rcases mul_eq_zero.mp hmul with hd0 | h0
      · exact (hd_diff (by linarith only [hd0])).elim
      · exact h0
    have huB4 : u 1 * B 1 4 + u 2 * B 2 4 = 0 := by linarith only [huB34_sum, huB3]
    have hu12 : u 1 = 0 ∧ u 2 = 0 := by
      by_contra hnz
      have hne_sq : u 1 ^ 2 + u 2 ^ 2 ≠ 0 := by
        intro h0
        apply hnz
        exact ⟨by nlinarith [sq_nonneg (u 2)], by nlinarith [sq_nonneg (u 1)]⟩
      let wA : Fin 6 → ℝ := fun k => rank32P k 1 * u 1 + rank32P k 2 * u 2
      have hwA_norm : ∑ k : Fin 6, wA k ^ 2 = u 1 ^ 2 + u 2 ^ 2 := by
        rw [sum_fin6]; dsimp only [wA, rank32P]; ring
      have hwA_nz : ∃ k : Fin 6, wA k ≠ 0 := by
        by_contra h0; push_neg at h0
        have : ∑ k : Fin 6, wA k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by rw [h0 k]; ring
        exact hne_sq (by linarith)
      have hlt := hE_op wA hwA_nz
      rw [hwA_norm] at hlt
      have hrow4 : ∑ j : Fin 6, (Q 4 j - rank32QStar 4 j) * wA j = -4 * u 1 := by
        have hB4 : u 1 * B 1 3 + u 2 * B 2 3 = ∑ j : Fin 6, Q 4 j * wA j := by
          dsimp only [B, wA]
          rw [sum_fin6, sum_fin6, sum_fin6]
          simp only [sum_fin6]
          dsimp only [rank32P]
          rw [hQ_symm 0 4, hQ_symm 1 4, hQ_symm 2 4, hQ_symm 3 4]
          ring
        have hS4 : ∑ j : Fin 6, rank32QStar 4 j * wA j = 4 * u 1 := by
          rw [sum_fin6]; unfold rank32QStar; dsimp only [rank32Q0, rank32K, wA, rank32P]; ring
        have hsub : ∑ j : Fin 6, (Q 4 j - rank32QStar 4 j) * wA j =
            (∑ j : Fin 6, Q 4 j * wA j) - ∑ j : Fin 6, rank32QStar 4 j * wA j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsub, ← hB4, huB3, hS4]; ring
      have hrow5 : ∑ j : Fin 6, (Q 5 j - rank32QStar 5 j) * wA j = -2 * u 2 := by
        have hB5 : u 1 * B 1 4 + u 2 * B 2 4 = ∑ j : Fin 6, Q 5 j * wA j := by
          dsimp only [B, wA]
          rw [sum_fin6, sum_fin6, sum_fin6]
          simp only [sum_fin6]
          dsimp only [rank32P]
          rw [hQ_symm 0 5, hQ_symm 1 5, hQ_symm 2 5, hQ_symm 3 5]
          ring
        have hS5 : ∑ j : Fin 6, rank32QStar 5 j * wA j = 2 * u 2 := by
          rw [sum_fin6]; unfold rank32QStar; dsimp only [rank32Q0, rank32K, wA, rank32P]; ring
        have hsub : ∑ j : Fin 6, (Q 5 j - rank32QStar 5 j) * wA j =
            (∑ j : Fin 6, Q 5 j * wA j) - ∑ j : Fin 6, rank32QStar 5 j * wA j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsub, ← hB5, huB4, hS5]; ring
      have hge : (-4 * u 1) ^ 2 + (-2 * u 2) ^ 2 ≤
          ∑ i : Fin 6, (∑ j : Fin 6, (Q i j - rank32QStar i j) * wA j) ^ 2 := by
        rw [sum_fin6, hrow4, hrow5]
        linarith only [sq_nonneg (∑ j : Fin 6, (Q 0 j - rank32QStar 0 j) * wA j),
          sq_nonneg (∑ j : Fin 6, (Q 1 j - rank32QStar 1 j) * wA j),
          sq_nonneg (∑ j : Fin 6, (Q 2 j - rank32QStar 2 j) * wA j),
          sq_nonneg (∑ j : Fin 6, (Q 3 j - rank32QStar 3 j) * wA j)]
      have hpos_sq : 0 < u 1 ^ 2 + u 2 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne_sq)
      nlinarith only [hge, hlt, hpos_sq, sq_nonneg (u 1), sq_nonneg (u 2)]
    intro i
    fin_cases i
    · exact hu0
    · exact hu12.1
    · exact hu12.2
    · exact hu3
    · exact hu4
  exact ⟨hQ_gen, hQ_pos_off, hQ_db, hQP_PB, hcyc, hQ'_gen, hQ'_pos_off, hQ'_stat, hQ'_db,
    hQ'T_TB, rank32_exact_five_state_realization.2.2.2.2.2.2.2.2.2.1,
    rank32_exact_five_state_realization.2.2.2.2.2.2.2.2.2.2.1,
    rank32_exact_five_state_realization.2.2.2.2.2.2.2.2.2.2.2.1⟩

end OpenFamily

section CompactCriterion

/-- Block-orthogonal membership `O ∈ O(3) × O(2)` on `Fin 5`: `O^T O = I_5`, `O O^T = I_5`,
and `O` preserves the `{0,1,2}` / `{3,4}` label partition (`O E_A = E_A O`). -/
def IsBlockOrthog32 (O : Fin 5 → Fin 5 → ℝ) : Prop :=
  (∀ i j : Fin 5, ∑ k : Fin 5, O k i * O k j = if i = j then 1 else 0) ∧
  (∀ i j : Fin 5, ∑ k : Fin 5, O i k * O j k = if i = j then 1 else 0) ∧
  (∀ i j : Fin 5, O i j * rank32EA j = rank32EA i * O i j)

/-- Graph connectivity (no nontrivial zero-rate cut) for a symmetric matrix `H` on `Fin 5`. -/
def IsConnectedGraph5 (H : Fin 5 → Fin 5 → ℝ) : Prop :=
  ∀ C : Fin 5 → Prop, (∃ i, C i) → (∃ j, ¬ C j) → ∃ i j : Fin 5, C i ∧ ¬ C j ∧ H i j ≠ 0

/-- **Theorem M.3 (Compact feasibility criterion, sufficiency and automatic strictness,
`rank32:thm:compact`, Appendix M.5):**
Let `B` be symmetric on `Fin 5`, `‖v‖^2 = 1`, `B v = 0`, `ker B = span{v}` (simple zero eigenvalue),
and `v` cyclic under `(B, E_A)`.
1. **(Sufficiency + automatic strict positivity and connectivity):** If `O ∈ O(3) × O(2)` satisfies
   `h = O^T v ≥ 0` and `(O^T B O)_{ij} ≥ 0` for `i ≠ j`, then automatically `h_i > 0` for all `i`,
   the positive-off-diagonal graph of `H = O^T B O` is connected, and `Q' = D⁻¹ H D`, `π'_i = h_i^2`,
   `T = D⁻¹ O^T` form a conservative irreducible DB realization satisfying all four transport equations
   `Q' T = T B`, `T v = 1`, `T E_A = E_A T`, `T^T diag(π') T = I_5`.
2. **(Necessity):** Conversely, if `(Q', π')` is any 5-state DB realization with `π' > 0`, `∑ π' = 1`,
   and a bijective intertwining label-preserving isometry `T` (`Q' T = T B`, `T v = 1`, `T E_A = E_A T`,
   `T^T diag(π') T = I_5`, `T T^T = diag(π')⁻¹`), then `O_{ji} = √(π'_i) T_{ij}` lies in `O(3) × O(2)`
   with `O^T v = √π' ≥ 0` and `(O^T B O)_{ij} ≥ 0` for `i ≠ j`. -/
theorem rank32_compact_criterion {B : Fin 5 → Fin 5 → ℝ} {v : Fin 5 → ℝ}
    (hB_symm : IsSymmetric B)
    (hv_norm : ∑ i : Fin 5, v i ^ 2 = 1)
    (hBv : ∀ i : Fin 5, ∑ j : Fin 5, B i j * v j = 0)
    (hker : ∀ w : Fin 5 → ℝ, (∀ i : Fin 5, ∑ j : Fin 5, B i j * w j = 0) →
      ∃ c : ℝ, ∀ i : Fin 5, w i = c * v i)
    (hcyc : IsCyclic5 B rank32EA v) :
    (∀ O : Fin 5 → Fin 5 → ℝ,
      let h : Fin 5 → ℝ := fun i => ∑ k : Fin 5, O k i * v k
      let H : Fin 5 → Fin 5 → ℝ := fun i j => ∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * O b j
      IsBlockOrthog32 O →
      (∀ i : Fin 5, 0 ≤ h i) →
      (∀ i j : Fin 5, i ≠ j → 0 ≤ H i j) →
      (∀ i : Fin 5, 0 < h i) ∧
      IsConnectedGraph5 H ∧
      (let Q' : Fin 5 → Fin 5 → ℝ := fun i j => H i j * h j / h i
       let π' : Fin 5 → ℝ := fun i => h i ^ 2
       let T : Fin 5 → Fin 5 → ℝ := fun i j => O j i / h i
       IsRowGenerator Q' ∧ IsStationary Q' π' ∧ IsDetailedBalance Q' π' ∧
       (∀ i j : Fin 5, ∑ k : Fin 5, Q' i k * T k j = ∑ k : Fin 5, T i k * B k j) ∧
       (∀ i : Fin 5, ∑ j : Fin 5, T i j * v j = 1) ∧
       (∀ i j : Fin 5, T i j * rank32EA j = rank32EA i * T i j) ∧
       (∀ i j : Fin 5, ∑ k : Fin 5, T k i * π' k * T k j = if i = j then 1 else 0))) ∧
    (∀ (Q' : Fin 5 → Fin 5 → ℝ) (π' : Fin 5 → ℝ) (T : Fin 5 → Fin 5 → ℝ),
      IsRowGenerator Q' → IsDetailedBalance Q' π' → (∀ i, 0 < π' i) →
      (∀ i j : Fin 5, ∑ k : Fin 5, Q' i k * T k j = ∑ k : Fin 5, T i k * B k j) →
      (∀ i : Fin 5, ∑ j : Fin 5, T i j * v j = 1) →
      (∀ i j : Fin 5, T i j * rank32EA j = rank32EA i * T i j) →
      (∀ i j : Fin 5, ∑ k : Fin 5, T k i * π' k * T k j = if i = j then 1 else 0) →
      (∀ i j : Fin 5, ∑ k : Fin 5, T i k * T j k = if i = j then (π' i)⁻¹ else 0) →
      ∃ O : Fin 5 → Fin 5 → ℝ,
        IsBlockOrthog32 O ∧
        (∀ i : Fin 5, 0 ≤ ∑ k : Fin 5, O k i * v k) ∧
        (∀ i j : Fin 5, i ≠ j → 0 ≤ ∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * O b j)) := by
  constructor
  · -- Part 1: Sufficiency + automatic strict positivity and connectivity
    intro O h H hO hh_nn hH_off
    have hH_symm : IsSymmetric H := by
      intro i j; dsimp only [H]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hB_symm a b]; ring
    have hOh : ∀ b : Fin 5, ∑ j : Fin 5, O b j * h j = v b := by
      intro b
      calc ∑ j : Fin 5, O b j * h j
          = ∑ c : Fin 5, (∑ j : Fin 5, O b j * O c j) * v c := by
              dsimp only [h]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ c : Fin 5, (if b = c then (1 : ℝ) else 0) * v c :=
              Finset.sum_congr rfl fun c _ => by rw [hO.2.1 b c]
        _ = v b := by
              rw [Finset.sum_eq_single b]
              · rw [if_pos rfl, one_mul]
              · intro c _ hcb; rw [if_neg (Ne.symm hcb), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ b)).elim
    have hHOt : ∀ i j : Fin 5, ∑ k : Fin 5, H i k * O j k = ∑ a : Fin 5, O a i * B a j := by
      intro i j; dsimp only [H]
      calc ∑ k : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * O b k) * O j k
          = ∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * (∑ k : Fin 5, O b k * O j k) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * (if b = j then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hO.2.1 b j]
        _ = ∑ a : Fin 5, O a i * B a j := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single j]
              · rw [if_pos rfl, mul_one]
              · intro b _ hbj; rw [if_neg hbj, mul_zero]
              · intro h'; exact (h' (Finset.mem_univ j)).elim
    have hHh : ∀ i : Fin 5, ∑ j : Fin 5, H i j * h j = 0 := by
      intro i; dsimp only [H]
      calc ∑ j : Fin 5, (∑ a : Fin 5, ∑ b : Fin 5, O a i * B a b * O b j) * h j
          = ∑ a : Fin 5, O a i * ∑ b : Fin 5, B a b * (∑ j : Fin 5, O b j * h j) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ a : Fin 5, O a i * ∑ b : Fin 5, B a b * v b :=
              Finset.sum_congr rfl fun a _ => by congr 1; exact Finset.sum_congr rfl fun b _ => by rw [hOh b]
        _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hBv a, mul_zero]
    -- Intertwining `wordApply5 H E_A w h = O^T (wordApply5 B E_A w v)`
    have hword_trans : ∀ w : List Bool, ∀ i : Fin 5,
        wordApply5 H rank32EA w h i = ∑ k : Fin 5, O k i * wordApply5 B rank32EA w v k := by
      intro w
      induction w with
      | nil => intro i; rfl
      | cons b rest ih =>
          cases b with
          | false =>
              intro i
              dsimp only [wordApply5]; unfold matVec
              simp_rw [ih]
              calc ∑ j : Fin 5, H i j * ∑ k : Fin 5, O k j * wordApply5 B rank32EA rest v k
                  = ∑ k : Fin 5, (∑ j : Fin 5, H i j * O k j) * wordApply5 B rank32EA rest v k := by
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
                _ = ∑ k : Fin 5, (∑ a : Fin 5, O a i * B a k) * wordApply5 B rank32EA rest v k :=
                      Finset.sum_congr rfl fun k _ => by rw [hHOt i k]
                _ = ∑ a : Fin 5, O a i * ∑ k : Fin 5, B a k * wordApply5 B rank32EA rest v k := by
                      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          | true =>
              intro i
              dsimp only [wordApply5]
              rw [ih i, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hcomm := hO.2.2 k i
              calc rank32EA i * (O k i * wordApply5 B rank32EA rest v k)
                  = (O k i * rank32EA i) * wordApply5 B rank32EA rest v k := by ring
                _ = (rank32EA k * O k i) * wordApply5 B rank32EA rest v k := by rw [hcomm]
                _ = O k i * (rank32EA k * wordApply5 B rank32EA rest v k) := by ring
    -- Automatic strict positivity `h i > 0`
    have hh_pos : ∀ i : Fin 5, 0 < h i := by
      intro i
      by_contra hle
      have hi0 : h i = 0 := le_antisymm (not_lt.mp hle) (hh_nn i)
      -- Zero support `{k | h k = 0}` has no `H`-edges to `{j | h j > 0}`
      have hzero_edge : ∀ k j : Fin 5, h k = 0 → h j ≠ 0 → H k j = 0 := by
        intro k j hk0 hj_nz
        have hsum : ∑ r : Fin 5, (if r = k then (0 : ℝ) else H k r * h r) = 0 := by
          have h1 : ∑ r : Fin 5, (if r = k then (0 : ℝ) else H k r * h r) = ∑ r : Fin 5, H k r * h r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hrk : r = k
            · subst hrk; rw [if_pos rfl, hk0, mul_zero]
            · rw [if_neg hrk]
          rw [h1, hHh k]
        have hnn : ∀ r ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ if r = k then (0 : ℝ) else H k r * h r := by
          intro r _
          by_cases hrk : r = k
          · rw [if_pos hrk]
          · rw [if_neg hrk]; exact mul_nonneg (hH_off k r (Ne.symm hrk)) (hh_nn r)
        have hj_eq0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
        have hjk : j ≠ k := fun heq => hj_nz (heq ▸ hk0)
        rw [if_neg hjk] at hj_eq0
        exact (mul_eq_zero.mp hj_eq0).resolve_right hj_nz
      have hsupp : ∀ w : List Bool, ∀ k : Fin 5, h k = 0 → wordApply5 H rank32EA w h k = 0 := by
        intro w
        induction w with
        | nil => intro k hk0; exact hk0
        | cons b rest ih =>
            cases b with
            | false =>
                intro k hk0
                dsimp only [wordApply5]; unfold matVec
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hj : h j = 0
                · rw [ih j hj, mul_zero]
                · rw [hzero_edge k j hk0 hj, zero_mul]
            | true =>
                intro k hk0
                dsimp only [wordApply5]
                rw [ih k hk0, mul_zero]
      -- Column `i` of `O` is orthogonal to every `(B, E_A)`-word on `v`, contradicting cyclicity
      have horth_col : ∀ w : List Bool, ∑ k : Fin 5, O k i * wordApply5 B rank32EA w v k = 0 := fun w => by
        rw [← hword_trans w i]
        exact hsupp w i hi0
      have hcol0 : ∀ k : Fin 5, O k i = 0 := hcyc (fun k => O k i) horth_col
      have hunit := hO.1 i i
      rw [if_pos rfl] at hunit
      have hzero : ∑ k : Fin 5, O k i * O k i = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hcol0 k, mul_zero]
      linarith
    -- Automatic connectivity of the positive-off-diagonal graph of `H`
    have hconn : IsConnectedGraph5 H := by
      intro C ⟨iC, hiC⟩ ⟨jNC, hjNC⟩
      by_contra hno
      push_neg at hno
      classical
      let hC : Fin 5 → ℝ := fun k => if C k then h k else 0
      have hH_hC : ∀ k : Fin 5, ∑ r : Fin 5, H k r * hC r = 0 := by
        intro k
        by_cases hkC : C k
        · have h1 : ∑ r : Fin 5, H k r * hC r = ∑ r : Fin 5, H k r * h r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [hC]
            by_cases hrC : C r
            · rw [if_pos hrC]
            · rw [if_neg hrC, hno k r hkC hrC, zero_mul, zero_mul]
          rw [h1, hHh k]
        · refine Finset.sum_eq_zero fun r _ => ?_
          dsimp only [hC]
          by_cases hrC : C r
          · rw [if_pos hrC, hH_symm k r, hno r k hrC hkC, zero_mul]
          · rw [if_neg hrC, mul_zero]
      -- `B (O hC) = 0`, so by simplicity of `ker B`, `O hC = c • v`, hence `hC = c • h`
      let wC : Fin 5 → ℝ := fun a => ∑ r : Fin 5, O a r * hC r
      have hBwC : ∀ a : Fin 5, ∑ b : Fin 5, B a b * wC b = 0 := by
        intro a
        have h1 : ∑ b : Fin 5, B a b * wC b = ∑ k : Fin 5, O a k * (∑ r : Fin 5, H k r * hC r) := by
          have hOB : ∀ r : Fin 5, ∑ k : Fin 5, O a k * H k r = ∑ b : Fin 5, B a b * O b r := by
            intro r
            calc ∑ k : Fin 5, O a k * H k r
                = ∑ k : Fin 5, H r k * O a k := Finset.sum_congr rfl fun k _ => by rw [hH_symm k r]; ring
              _ = ∑ b : Fin 5, O b r * B b a := hHOt r a
              _ = ∑ b : Fin 5, B a b * O b r := Finset.sum_congr rfl fun b _ => by rw [hB_symm b a]; ring
          calc ∑ b : Fin 5, B a b * wC b
              = ∑ r : Fin 5, (∑ b : Fin 5, B a b * O b r) * hC r := by
                  dsimp only [wC]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ r : Fin 5, (∑ k : Fin 5, O a k * H k r) * hC r :=
                  Finset.sum_congr rfl fun r _ => by rw [hOB r]
            _ = ∑ k : Fin 5, O a k * ∑ r : Fin 5, H k r * hC r := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [h1]
        exact Finset.sum_eq_zero fun k _ => by rw [hH_hC k, mul_zero]
      rcases hker wC hBwC with ⟨c, hc⟩
      have hhC_eq : ∀ k : Fin 5, hC k = c * h k := by
        intro k
        calc hC k = ∑ r : Fin 5, (if k = r then (1 : ℝ) else 0) * hC r := by
                rw [Finset.sum_eq_single k]
                · rw [if_pos rfl, one_mul]
                · intro r _ hrk; rw [if_neg (Ne.symm hrk), zero_mul]
                · intro h'; exact (h' (Finset.mem_univ k)).elim
          _ = ∑ r : Fin 5, (∑ a : Fin 5, O a k * O a r) * hC r :=
                Finset.sum_congr rfl fun r _ => by rw [hO.1 k r]
          _ = ∑ a : Fin 5, O a k * wC a := by
                dsimp only [wC]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ a : Fin 5, O a k * (c * v a) := Finset.sum_congr rfl fun a _ => by rw [hc a]
          _ = c * h k := by
                dsimp only [h]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
      have hc0 : c = 0 := by
        have hj := hhC_eq jNC
        dsimp only [hC] at hj; rw [if_neg hjNC] at hj
        exact (mul_eq_zero.mp hj.symm).resolve_right (ne_of_gt (hh_pos jNC))
      have hi := hhC_eq iC
      dsimp only [hC] at hi; rw [if_pos hiC, hc0, zero_mul] at hi
      linarith [hh_pos iC]
    -- Generator, stationary distribution, detailed balance, and transport equations
    have hh_norm : ∑ i : Fin 5, h i ^ 2 = 1 := by
      calc ∑ i : Fin 5, h i ^ 2
          = ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (∑ i : Fin 5, O a i * O b i) := by
              dsimp only [h]
              have h1 : ∀ i : Fin 5, (∑ a : Fin 5, O a i * v a) ^ 2 =
                  ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (O a i * O b i) := fun i => by
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
              simp_rw [h1]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
        _ = ∑ a : Fin 5, ∑ b : Fin 5, v a * v b * (if a = b then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hO.2.1 a b]
        _ = ∑ a : Fin 5, v a ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single a]
              · rw [if_pos rfl, mul_one, sq]
              · intro b _ hba; rw [if_neg (Ne.symm hba), mul_zero]
              · intro h'; exact (h' (Finset.mem_univ a)).elim
        _ = 1 := hv_norm
    refine ⟨hh_pos, hconn, ?_⟩
    intro Q' π' T
    have hQ'_gen : IsRowGenerator Q' :=
      ⟨fun i j hij => div_nonneg (mul_nonneg (hH_off i j hij) (le_of_lt (hh_pos j))) (le_of_lt (hh_pos i)),
       fun i => by dsimp only [Q']; rw [← Finset.sum_div, hHh i, zero_div]⟩
    have hQ'_db : IsDetailedBalance Q' π' := by
      intro i j; dsimp only [Q', π']
      have hi : h i ≠ 0 := ne_of_gt (hh_pos i)
      have hj : h j ≠ 0 := ne_of_gt (hh_pos j)
      rw [hH_symm i j]
      have hL : h i ^ 2 * (H j i * h j / h i) = H j i * h i * h j := by
        rw [mul_div_assoc', div_eq_iff hi]; ring
      have hR : h j ^ 2 * (H j i * h i / h j) = H j i * h i * h j := by
        rw [mul_div_assoc', div_eq_iff hj]; ring
      rw [hL, hR]
    have hQ'_stat : IsStationary Q' π' := by
      refine ⟨fun i => sq_nonneg (h i), hh_norm, fun j => ?_⟩
      have h1 : ∑ i : Fin 5, π' i * Q' i j = ∑ i : Fin 5, π' j * Q' j i :=
        Finset.sum_congr rfl fun i _ => hQ'_db i j
      rw [h1, ← Finset.mul_sum, hQ'_gen.2 j, mul_zero]
    refine ⟨hQ'_gen, hQ'_stat, hQ'_db, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hi : h i ≠ 0 := ne_of_gt (hh_pos i)
      dsimp only [Q', T]
      have hL : ∑ k : Fin 5, H i k * h k / h i * (O j k / h k) = (∑ k : Fin 5, H i k * O j k) / h i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : h k ≠ 0 := ne_of_gt (hh_pos k)
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hi hk) hi]; ring
      have hR : ∑ k : Fin 5, O k i / h i * B k j = (∑ k : Fin 5, O k i * B k j) / h i := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hL, hR, hHOt i j]
    · intro i
      dsimp only [T]
      have h1 : ∑ j : Fin 5, O j i / h i * v j = (∑ j : Fin 5, O j i * v j) / h i := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      change h i / h i = 1
      exact div_self (ne_of_gt (hh_pos i))
    · intro i j
      dsimp only [T]
      have hcomm := hO.2.2 j i
      calc O j i / h i * rank32EA j = (rank32EA j * O j i) / h i := by ring
        _ = (O j i * rank32EA i) / h i := by rw [← hcomm]
        _ = rank32EA i * (O j i / h i) := by ring
    · intro i j
      dsimp only [T, π']
      have h1 : ∑ k : Fin 5, O i k / h k * h k ^ 2 * (O j k / h k) = ∑ k : Fin 5, O i k * O j k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : h k ≠ 0 := ne_of_gt (hh_pos k)
        have hterm : O i k / h k * h k ^ 2 * (O j k / h k) = (O i k * h k ^ 2 * O j k) / (h k * h k) := by
          rw [div_mul_eq_mul_div, div_mul_div_comm]
        rw [hterm, div_eq_iff (mul_ne_zero hk hk)]; ring
      rw [h1, hO.2.1 i j]
  · -- Part 2: Necessity (weighted physical coordinates `O_{ji} = √(π'_i) T_{ij}`)
    intro Q' π' T hQ'_gen _hQ'_db hπ'_pos hQT hTv hTE hTT1 hTT2
    let O : Fin 5 → Fin 5 → ℝ := fun j i => Real.sqrt (π' i) * T i j
    refine ⟨O, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · -- `O^T O = I_5` from `T T^T = diag(π')⁻¹`
      intro i j
      dsimp only [O]
      have h1 : ∑ k : Fin 5, Real.sqrt (π' i) * T i k * (Real.sqrt (π' j) * T j k) =
          Real.sqrt (π' i) * Real.sqrt (π' j) * ∑ k : Fin 5, T i k * T j k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hTT2 i j]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl, Real.mul_self_sqrt (le_of_lt (hπ'_pos i)),
          mul_inv_cancel₀ (ne_of_gt (hπ'_pos i))]
      · rw [if_neg hij, if_neg hij, mul_zero]
    · -- `O O^T = I_5` from `T^T diag(π') T = I_5`
      intro i j
      dsimp only [O]
      have h1 : ∑ k : Fin 5, Real.sqrt (π' k) * T k i * (Real.sqrt (π' k) * T k j) =
          ∑ k : Fin 5, T k i * π' k * T k j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsq : Real.sqrt (π' k) * Real.sqrt (π' k) = π' k :=
          Real.mul_self_sqrt (le_of_lt (hπ'_pos k))
        calc Real.sqrt (π' k) * T k i * (Real.sqrt (π' k) * T k j)
            = T k i * (Real.sqrt (π' k) * Real.sqrt (π' k)) * T k j := by ring
          _ = T k i * π' k * T k j := by rw [hsq]
      rw [h1, hTT1 i j]
    · -- Block preservation `O E_A = E_A O` from `T E_A = E_A T`
      intro j i
      dsimp only [O]
      calc Real.sqrt (π' i) * T i j * rank32EA i
          = Real.sqrt (π' i) * (rank32EA i * T i j) := by ring
        _ = Real.sqrt (π' i) * (T i j * rank32EA j) := by rw [← hTE i j]
        _ = rank32EA j * (Real.sqrt (π' i) * T i j) := by ring
    · -- `O^T v = √π' ≥ 0`
      intro i
      dsimp only [O]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hTv i, mul_one]
      exact Real.sqrt_nonneg _
    · -- `(O^T B O)_{ij} = √(π'_i / π'_j) Q'_{ij} ≥ 0` for `i ≠ j`
      intro i j hij
      dsimp only [O]
      have hH_eq : ∑ a : Fin 5, ∑ b : Fin 5,
          Real.sqrt (π' i) * T i a * B a b * (Real.sqrt (π' j) * T j b) =
          Real.sqrt (π' i) * Q' i j / Real.sqrt (π' j) := by
        calc ∑ a : Fin 5, ∑ b : Fin 5,
              Real.sqrt (π' i) * T i a * B a b * (Real.sqrt (π' j) * T j b)
            = Real.sqrt (π' i) * Real.sqrt (π' j) *
                ∑ b : Fin 5, (∑ a : Fin 5, T i a * B a b) * T j b := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
          _ = Real.sqrt (π' i) * Real.sqrt (π' j) *
                ∑ b : Fin 5, (∑ k : Fin 5, Q' i k * T k b) * T j b := by
                congr 1; exact Finset.sum_congr rfl fun b _ => by rw [← hQT i b]
          _ = Real.sqrt (π' i) * Real.sqrt (π' j) *
                ∑ k : Fin 5, Q' i k * ∑ b : Fin 5, T k b * T j b := by
                congr 1
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = Real.sqrt (π' i) * Real.sqrt (π' j) *
                ∑ k : Fin 5, Q' i k * (if k = j then (π' k)⁻¹ else 0) := by
                congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hTT2 k j]
          _ = Real.sqrt (π' i) * Real.sqrt (π' j) * (Q' i j * (π' j)⁻¹) := by
                congr 1
                rw [Finset.sum_eq_single j]
                · rw [if_pos rfl]
                · intro k _ hkj; rw [if_neg hkj, mul_zero]
                · intro h'; exact (h' (Finset.mem_univ j)).elim
          _ = Real.sqrt (π' i) * Q' i j / Real.sqrt (π' j) := by
                have hsr_ne : Real.sqrt (π' j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hπ'_pos j))
                have hπ_ne : π' j ≠ 0 := ne_of_gt (hπ'_pos j)
                have hsq : Real.sqrt (π' j) * Real.sqrt (π' j) = π' j :=
                  Real.mul_self_sqrt (le_of_lt (hπ'_pos j))
                rw [eq_div_iff hsr_ne]
                calc Real.sqrt (π' i) * Real.sqrt (π' j) * (Q' i j * (π' j)⁻¹) * Real.sqrt (π' j)
                    = Real.sqrt (π' i) * Q' i j * ((Real.sqrt (π' j) * Real.sqrt (π' j)) * (π' j)⁻¹) := by ring
                  _ = Real.sqrt (π' i) * Q' i j * (π' j * (π' j)⁻¹) := by rw [hsq]
                  _ = Real.sqrt (π' i) * Q' i j := by rw [mul_inv_cancel₀ hπ_ne, mul_one]
      rw [hH_eq]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hQ'_gen.1 i j hij)) (Real.sqrt_nonneg _)

end CompactCriterion

section RationalOBElimination

/-- Relative `SO(2)` rotation `O_B(t) = R_α · (1 + t^2)^{-1/2} [[1, -t], [t, 1]]` aligned to
`v_B = (v1, v2)` (`ℓ = √(v1^2 + v2^2) > 0`, Appendix M.6). -/
noncomputable def rationalOB (v1 v2 t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  let ell := Real.sqrt (v1 ^ 2 + v2 ^ 2)
  let s := Real.sqrt (1 + t ^ 2)
  let c := (v1 - v2 * t) / (ell * s)
  let d := (v2 + v1 * t) / (ell * s)
  fun i j => match i, j with
    | 0, 0 => c | 0, 1 => -d
    | 1, 0 => d | 1, 1 => c

/-- **Appendix M.6 (Exact rational linear/quadratic elimination of the 2D rotation `O_B`):**
For any nonzero `v_B = (v1, v2)` (`ℓ^2 = v1^2 + v2^2 > 0`), symmetric `S : Fin 2 → Fin 2 → ℝ`,
and cross-block rows `c : Fin 3 → Fin 2 → ℝ`, set
- `S'_{00} = (v1^2 S_{00} + 2 v1 v2 S_{01} + v2^2 S_{11}) / ℓ^2`,
- `S'_{01} = (-v1 v2 S_{00} + (v1^2 - v2^2) S_{01} + v1 v2 S_{11}) / ℓ^2`,
- `S'_{11} = (v2^2 S_{00} - 2 v1 v2 S_{01} + v1^2 S_{11}) / ℓ^2`,
- `x_j = c_{j0} v1 + c_{j1} v2`, `y_j = v1 c_{j1} - v2 c_{j0}`.

Then there exists a proper rotation `O_B = [[a, -b], [b, a]]` (`a^2 + b^2 = 1`) satisfying strict
ground positivity `(O_B^T v_B)_0 > 0 ∧ (O_B^T v_B)_1 > 0`, cross-block nonnegativity
`(c_j O_B)_0 ≥ 0 ∧ (c_j O_B)_1 ≥ 0`, and `B`-off-diagonal nonnegativity `(O_B^T S O_B)_{0,1} ≥ 0`
**if and only if** there exists `t : ℝ` such that:
1. `t < 0`,
2. `0 ≤ x_j + y_j * t ∧ 0 ≤ y_j - x_j * t` for all `j : Fin 3`,
3. `0 ≤ S'_{01} * (1 - t ^ 2) + (S'_{11} - S'_{00}) * t`. -/
theorem rank32_rational_ob_elimination {v1 v2 : ℝ} (hv : 0 < v1 ^ 2 + v2 ^ 2)
    {S : Fin 2 → Fin 2 → ℝ} (hS : IsSymmetric S) (c : Fin 3 → Fin 2 → ℝ) :
    let ell2 := v1 ^ 2 + v2 ^ 2
    let S'00 := (v1 ^ 2 * S 0 0 + 2 * v1 * v2 * S 0 1 + v2 ^ 2 * S 1 1) / ell2
    let S'01 := (-v1 * v2 * S 0 0 + (v1 ^ 2 - v2 ^ 2) * S 0 1 + v1 * v2 * S 1 1) / ell2
    let S'11 := (v2 ^ 2 * S 0 0 - 2 * v1 * v2 * S 0 1 + v1 ^ 2 * S 1 1) / ell2
    let x : Fin 3 → ℝ := fun j => c j 0 * v1 + c j 1 * v2
    let y : Fin 3 → ℝ := fun j => v1 * c j 1 - v2 * c j 0
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      let OB : Fin 2 → Fin 2 → ℝ := fun i j => match i, j with
        | 0, 0 => a | 0, 1 => -b | 1, 0 => b | 1, 1 => a
      0 < OB 0 0 * v1 + OB 1 0 * v2 ∧
      0 < OB 0 1 * v1 + OB 1 1 * v2 ∧
      (∀ j : Fin 3, 0 ≤ c j 0 * OB 0 0 + c j 1 * OB 1 0 ∧ 0 ≤ c j 0 * OB 0 1 + c j 1 * OB 1 1) ∧
      0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, OB p 0 * S p q * OB q 1) ↔
    (∃ t : ℝ, t < 0 ∧
      (∀ j : Fin 3, 0 ≤ x j + y j * t ∧ 0 ≤ y j - x j * t) ∧
      0 ≤ S'01 * (1 - t ^ 2) + (S'11 - S'00) * t) := by
  intro ell2 S'00 S'01 S'11 x y
  have hS10 : S 1 0 = S 0 1 := hS 1 0
  have hell_pos : 0 < Real.sqrt ell2 := Real.sqrt_pos.mpr hv
  have hell2_ne : ell2 ≠ 0 := ne_of_gt hv
  have hell_sq : Real.sqrt ell2 ^ 2 = ell2 := Real.sq_sqrt (le_of_lt hv)
  constructor
  · -- `(→)` From `O_B = [[a, -b], [b, a]]` with positive `O_B^T v_B`, extract `t = s' / c' < 0`
    rintro ⟨a, b, _hab, hg0, hg1, hc_nn, hS_nn⟩
    dsimp only at hg0 hg1 hc_nn hS_nn
    set u0 := a * v1 + b * v2
    set u1 := -b * v1 + a * v2
    have hu0_pos : 0 < u0 := hg0
    have hu1_pos : 0 < u1 := hg1
    have hu0_ne : u0 ≠ 0 := ne_of_gt hu0_pos
    let t : ℝ := -u1 / u0
    have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hu0_pos
    refine ⟨t, ht_neg, ?_, ?_⟩
    · intro j
      have h0 : x j + y j * t = ell2 * (c j 0 * a + c j 1 * b) / u0 := by
        rw [eq_div_iff hu0_ne]
        dsimp only [t]
        have h1 : (x j + y j * (-u1 / u0)) * u0 = x j * u0 + y j * (-u1) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu0_ne]
        rw [h1]; dsimp only [x, y, u0, u1, ell2]; ring
      have h1 : y j - x j * t = ell2 * (c j 0 * (-b) + c j 1 * a) / u0 := by
        rw [eq_div_iff hu0_ne]
        dsimp only [t]
        have h2 : (y j - x j * (-u1 / u0)) * u0 = y j * u0 - x j * (-u1) := by
          rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hu0_ne]
        rw [h2]; dsimp only [x, y, u0, u1, ell2]; ring
      rw [h0, h1]
      exact ⟨div_nonneg (mul_nonneg (le_of_lt hv) (hc_nn j).1) (le_of_lt hu0_pos),
             div_nonneg (mul_nonneg (le_of_lt hv) (hc_nn j).2) (le_of_lt hu0_pos)⟩
    · -- Quadratic inequality from `(O_B^T S O_B)_{0,1} ≥ 0`
      rw [sum_fin2] at hS_nn; simp only [sum_fin2] at hS_nn
      have hquad : S'01 * (1 - t ^ 2) + (S'11 - S'00) * t =
          (ell2 / u0 ^ 2) * (a * S 0 0 * (-b) + a * S 0 1 * a + (b * S 1 0 * (-b) + b * S 1 1 * a)) := by
        rw [hS10]
        dsimp only [S'00, S'01, S'11, t]
        have hL :
            (-v1 * v2 * S 0 0 + (v1 ^ 2 - v2 ^ 2) * S 0 1 + v1 * v2 * S 1 1) / ell2 * (1 - (-u1 / u0) ^ 2) +
            ((v2 ^ 2 * S 0 0 - 2 * v1 * v2 * S 0 1 + v1 ^ 2 * S 1 1) / ell2 -
             (v1 ^ 2 * S 0 0 + 2 * v1 * v2 * S 0 1 + v2 ^ 2 * S 1 1) / ell2) * (-u1 / u0) =
            ((-v1 * v2 * S 0 0 + (v1 ^ 2 - v2 ^ 2) * S 0 1 + v1 * v2 * S 1 1) * (u0 ^ 2 - u1 ^ 2) +
             ((v2 ^ 2 - v1 ^ 2) * S 0 0 - 4 * v1 * v2 * S 0 1 + (v1 ^ 2 - v2 ^ 2) * S 1 1) * (-u1 * u0)) /
            (ell2 * u0 ^ 2) := by
          rw [eq_div_iff (mul_ne_zero hell2_ne (pow_ne_zero 2 hu0_ne))]
          have hcancel1 : ∀ A : ℝ, A / ell2 * (1 - (-u1 / u0) ^ 2) * (ell2 * u0 ^ 2) = A * (u0 ^ 2 - u1 ^ 2) := fun A => by
            rw [div_pow]
            have hsub : (1 - (-u1) ^ 2 / u0 ^ 2) * u0 ^ 2 = u0 ^ 2 - u1 ^ 2 := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hu0_ne)]; ring
            calc A / ell2 * (1 - (-u1) ^ 2 / u0 ^ 2) * (ell2 * u0 ^ 2)
                = (A / ell2 * ell2) * ((1 - (-u1) ^ 2 / u0 ^ 2) * u0 ^ 2) := by ring
              _ = A * (u0 ^ 2 - u1 ^ 2) := by rw [div_mul_cancel₀ _ hell2_ne, hsub]
          have hcancel2 : ∀ A B : ℝ, (A / ell2 - B / ell2) * (-u1 / u0) * (ell2 * u0 ^ 2) = (A - B) * (-u1 * u0) := fun A B => by
            have h1 : (A / ell2 - B / ell2) * ell2 = A - B := by
              rw [sub_mul, div_mul_cancel₀ _ hell2_ne, div_mul_cancel₀ _ hell2_ne]
            have h2 : (-u1 / u0) * u0 ^ 2 = -u1 * u0 := by
              rw [sq, ← mul_assoc, div_mul_cancel₀ _ hu0_ne]
            calc (A / ell2 - B / ell2) * (-u1 / u0) * (ell2 * u0 ^ 2)
                = ((A / ell2 - B / ell2) * ell2) * ((-u1 / u0) * u0 ^ 2) := by ring
              _ = (A - B) * (-u1 * u0) := by rw [h1, h2]
          rw [add_mul, hcancel1, hcancel2]; ring
        rw [hL, mul_comm (ell2 / u0 ^ 2), mul_div_assoc',
          div_eq_div_iff (mul_ne_zero hell2_ne (pow_ne_zero 2 hu0_ne)) (pow_ne_zero 2 hu0_ne)]
        -- Polynomial identity in `(v1, v2, a, b, S 0 0, S 0 1, S 1 1)`
        dsimp only [u0, u1, ell2]
        ring
      rw [hquad]
      exact mul_nonneg (div_nonneg (le_of_lt hv) (sq_nonneg u0)) hS_nn
  · -- `(←)` From `t < 0` solving the linear/quadratic system, construct `O_B(t) = rationalOB v1 v2 t`
    rintro ⟨t, ht_neg, hxy_nn, hq_nn⟩
    have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
    set s := Real.sqrt (1 + t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t2_pos
    have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt h1t2_pos)
    set den := Real.sqrt ell2 * s
    have hden_pos : 0 < den := mul_pos hell_pos hs_pos
    have hden_ne : den ≠ 0 := ne_of_gt hden_pos
    have hden_sq : den ^ 2 = ell2 * (1 + t ^ 2) := by
      calc den ^ 2 = Real.sqrt ell2 ^ 2 * s ^ 2 := by dsimp only [den]; ring
        _ = ell2 * (1 + t ^ 2) := by rw [hell_sq, hs_sq]
    let a : ℝ := (v1 - v2 * t) / den
    let b : ℝ := (v2 + v1 * t) / den
    refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
    · -- `a^2 + b^2 = 1`
      dsimp only [a, b]
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hden_ne), one_mul, hden_sq]
      dsimp only [ell2]; ring
    · -- `a v1 + b v2 = ell2 / den > 0`
      dsimp only [a, b]
      have h1 : (v1 - v2 * t) / den * v1 + (v2 + v1 * t) / den * v2 = ell2 / den := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [ell2]; ring
      rw [h1]; exact div_pos hv hden_pos
    · -- `-b v1 + a v2 = (-t * ell2) / den > 0`
      dsimp only [a, b]
      have h1 : -((v2 + v1 * t) / den) * v1 + (v1 - v2 * t) / den * v2 = (-t * ell2) / den := by
        rw [← neg_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [ell2]; ring
      rw [h1]; exact div_pos (mul_pos (by linarith) hv) hden_pos
    · -- Cross-block rows
      intro j
      dsimp only [a, b]
      have h0 : c j 0 * ((v1 - v2 * t) / den) + c j 1 * ((v2 + v1 * t) / den) = (x j + y j * t) / den := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div]; congr 1; dsimp only [x, y]; ring
      have h1 : c j 0 * -((v2 + v1 * t) / den) + c j 1 * ((v1 - v2 * t) / den) = (y j - x j * t) / den := by
        rw [← neg_div, mul_div_assoc', mul_div_assoc', ← add_div]; congr 1; dsimp only [x, y]; ring
      rw [h0, h1]
      exact ⟨div_nonneg (hxy_nn j).1 (le_of_lt hden_pos), div_nonneg (hxy_nn j).2 (le_of_lt hden_pos)⟩
    · -- `B`-off-diagonal entry
      rw [sum_fin2]; simp only [sum_fin2]; rw [hS10]
      dsimp only [a, b]
      have hid : (v1 - v2 * t) / den * S 0 0 * -((v2 + v1 * t) / den) +
          (v1 - v2 * t) / den * S 0 1 * ((v1 - v2 * t) / den) +
          ((v2 + v1 * t) / den * S 0 1 * -((v2 + v1 * t) / den) +
           (v2 + v1 * t) / den * S 1 1 * ((v1 - v2 * t) / den)) =
          (S'01 * (1 - t ^ 2) + (S'11 - S'00) * t) / (1 + t ^ 2) := by
        have hL : (v1 - v2 * t) / den * S 0 0 * -((v2 + v1 * t) / den) +
            (v1 - v2 * t) / den * S 0 1 * ((v1 - v2 * t) / den) +
            ((v2 + v1 * t) / den * S 0 1 * -((v2 + v1 * t) / den) +
             (v2 + v1 * t) / den * S 1 1 * ((v1 - v2 * t) / den)) =
            (-(v1 - v2 * t) * (v2 + v1 * t) * S 0 0 +
             ((v1 - v2 * t) ^ 2 - (v2 + v1 * t) ^ 2) * S 0 1 +
             (v2 + v1 * t) * (v1 - v2 * t) * S 1 1) / (ell2 * (1 + t ^ 2)) := by
          rw [eq_div_iff (mul_ne_zero hell2_ne (ne_of_gt h1t2_pos)), ← hden_sq]
          have h2 : ∀ P Q_ R : ℝ, (P / den) * Q_ * (R / den) * (den ^ 2) = P * Q_ * R := fun P Q_ R => by
            rw [sq]; calc P / den * Q_ * (R / den) * (den * den)
                = (P / den * den) * Q_ * (R / den * den) := by ring
              _ = P * Q_ * R := by rw [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne]
          have h2n : ∀ P Q_ R : ℝ, (P / den) * Q_ * -(R / den) * (den ^ 2) = -(P * Q_ * R) := fun P Q_ R => by
            have : (P / den) * Q_ * -(R / den) * (den ^ 2) = -((P / den) * Q_ * (R / den) * (den ^ 2)) := by ring
            rw [this, h2]
          rw [add_mul, add_mul, add_mul, h2n, h2, h2n, h2]; ring
        rw [hL, div_eq_div_iff (mul_ne_zero hell2_ne (ne_of_gt h1t2_pos)) (ne_of_gt h1t2_pos)]
        dsimp only [S'00, S'01, S'11]
        have hR : ((-v1 * v2 * S 0 0 + (v1 ^ 2 - v2 ^ 2) * S 0 1 + v1 * v2 * S 1 1) / ell2 * (1 - t ^ 2) +
            ((v2 ^ 2 * S 0 0 - 2 * v1 * v2 * S 0 1 + v1 ^ 2 * S 1 1) / ell2 -
             (v1 ^ 2 * S 0 0 + 2 * v1 * v2 * S 0 1 + v2 ^ 2 * S 1 1) / ell2) * t) * (ell2 * (1 + t ^ 2)) =
            ((-v1 * v2 * S 0 0 + (v1 ^ 2 - v2 ^ 2) * S 0 1 + v1 * v2 * S 1 1) * (1 - t ^ 2) +
             ((v2 ^ 2 - v1 ^ 2) * S 0 0 - 4 * v1 * v2 * S 0 1 + (v1 ^ 2 - v2 ^ 2) * S 1 1) * t) * (1 + t ^ 2) := by
          have hc1 : ∀ A B : ℝ, A / ell2 * B * (ell2 * (1 + t ^ 2)) = A * B * (1 + t ^ 2) := fun A B => by
            calc A / ell2 * B * (ell2 * (1 + t ^ 2)) = (A / ell2 * ell2) * B * (1 + t ^ 2) := by ring
              _ = A * B * (1 + t ^ 2) := by rw [div_mul_cancel₀ _ hell2_ne]
          have hc2 : ∀ A B C : ℝ, (A / ell2 - B / ell2) * C * (ell2 * (1 + t ^ 2)) = (A - B) * C * (1 + t ^ 2) := fun A B C => by
            have h1 : (A / ell2 - B / ell2) * ell2 = A - B := by
              rw [sub_mul, div_mul_cancel₀ _ hell2_ne, div_mul_cancel₀ _ hell2_ne]
            calc (A / ell2 - B / ell2) * C * (ell2 * (1 + t ^ 2))
                = ((A / ell2 - B / ell2) * ell2) * C * (1 + t ^ 2) := by ring
              _ = (A - B) * C * (1 + t ^ 2) := by rw [h1]
          rw [add_mul, hc1, hc2]; ring
        rw [hR]; ring
      rw [hid]
      exact div_nonneg hq_nn (le_of_lt h1t2_pos)

end RationalOBElimination

end

end CompletePositivityRealizations
