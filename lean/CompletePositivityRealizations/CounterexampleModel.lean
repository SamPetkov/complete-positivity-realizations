import CompletePositivityRealizations.Basic
import Mathlib.Tactic.FinCases

/-!
# The ten-state, six-label all-window-CP counterexample (Theorem 3.3 / Appendix C)

Formalizes the exact rational ten-state CTMC `(Q_0, π_0)` with six deterministic labels
from Appendix C and Section A of `paper/anc/check_certificate.py`:
- Core vertices `p_0, ..., p_4`, weights `ω`, flows `F`, core generator `R`, and dual
  separating vectors `y_0, ..., y_4` (`eq:polygon-data`--`eq:forbidden-regression`).
- Exact impossibility of symmetric nonnegative conductances (`no_symmetric_conductances`).
- Exact facet characterization and unit-disk vertex rigidity (`polygon_unit_disk_and_vertices`)
  and unique moment recovery of `ω` (`unique_vertex_weights`).
- Ten-state generator `Q_0` (`eq:polygon-generator`): conservative, nonnegative off-diagonal,
  stationary at `π_0`, reciprocal, irreducible (explicit graph reachability), not detailed
  balanced (`π_0(0) Q_0(0,1) - π_0(1) Q_0(1,0) = 11/252`), and `‖Q_0‖_∞ = 10513/420 < 26`.
- Eight-dimensional observable space `W`, basis `Φ`, reduced action `C` (`‖C‖_1 = 288/5`),
  positive-definite metric `M_g`, self-adjointness `M_g C = (M_g C)^T`, and common
  ten-coordinate CP factorization (`common_cp_factorization`, eq. `eq:polygon-commoncp`).
- **Theorem 3.3 (`no_finite_equilibrium_realization`, Appendix C.4):** no finite detailed-balance
  CTMC with deterministic labels on any finite state space `Ω` can intertwine the observable
  space `(M_g, C)` and label masks.
-/

namespace CompletePositivityRealizations

open scoped BigOperators

noncomputable section

section CoreData

/-- `x`-coordinates of the five unit-circle pentagon vertices `p_0, ..., p_4` (eq. `eq:polygon-data`). -/
def vertexX : Fin 5 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => -3 / 5
  | 4 => 3 / 5

/-- `y`-coordinates of the five unit-circle pentagon vertices `p_0, ..., p_4` (eq. `eq:polygon-data`). -/
def vertexY : Fin 5 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -4 / 5
  | 4 => -4 / 5

/-- Stationary core weights `ω = (5, 8, 5, 5, 5) / 28` (eq. `eq:polygon-data`). -/
def omega : Fin 5 → ℝ
  | 0 => 5 / 28
  | 1 => 8 / 28
  | 2 => 5 / 28
  | 3 => 5 / 28
  | 4 => 5 / 28

/-- Directed stationary core flows `F_{ij}` (table in Appendix C.1). -/
def flowF : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 0       | 0, 1 => 11 / 126 | 0, 2 => 0       | 0, 3 => 5 / 126 | 0, 4 => 5 / 72
  | 1, 0 => 0       | 1, 1 => 0        | 1, 2 => 0       | 1, 3 => 25 / 63 | 1, 4 => 25 / 63
  | 2, 0 => 0       | 2, 1 => 11 / 126 | 2, 2 => 0       | 2, 3 => 5 / 72  | 2, 4 => 5 / 126
  | 3, 0 => 0       | 3, 1 => 13 / 42  | 3, 2 => 11 / 56 | 3, 3 => 0       | 3, 4 => 0
  | 4, 0 => 11 / 56 | 4, 1 => 13 / 42  | 4, 2 => 0       | 4, 3 => 0       | 4, 4 => 0

/-- Core generator `R_{ij} = F_{ij}/ω_i + ω_j/10` for `i ≠ j`, `R_{ii} = -∑_{j ≠ i} R_{ij}`
(eq. `eq:polygon-R`). -/
def coreR (i j : Fin 5) : ℝ :=
  if i = j then -(∑ k : Fin 5, if k = i then 0 else flowF i k / omega i + omega k / 10)
  else flowF i j / omega i + omega j / 10

/-- Dual separating vectors `y_0, ..., y_4` (`x`-coordinates, Appendix C.1). -/
def dualX : Fin 5 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => -35 / 3
  | 3 => -21
  | 4 => 0

/-- Dual separating vectors `y_0, ..., y_4` (`y`-coordinates, Appendix C.1). -/
def dualY : Fin 5 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 35 / 3
  | 3 => 7
  | 4 => 0

/-- Facet intercepts `b = (2, 2, 2, 8/5, 2)` (eq. `eq:polygon-facets`). -/
def facetB : Fin 5 → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 8 / 5
  | 4 => 2

/-- Facet normal `x`-components `m_x = (-2, 2, 2, 0, -2)`. -/
def facetMx : Fin 5 → ℝ
  | 0 => -2
  | 1 => 2
  | 2 => 2
  | 3 => 0
  | 4 => -2

/-- Facet normal `y`-components `m_y = (-2, -2, 1, 2, 1)`. -/
def facetMy : Fin 5 → ℝ
  | 0 => -2
  | 1 => -2
  | 2 => 1
  | 3 => 2
  | 4 => 1

/-- Affine facet functions `g_l(x, y) = b_l + m_{l,x} x + m_{l,y} y` (eq. `eq:polygon-facets`). -/
def facetG (l : Fin 5) (x y : ℝ) : ℝ :=
  facetB l + facetMx l * x + facetMy l * y

/-- Core-to-probe total exit rate `λ = 48/5`. -/
def lambdaConst : ℝ := 48 / 5

/-- Eigenvalue parameters `α = 11/10`, `β = 51/10` of `L = diag(-α, -β)`. -/
def alphaRate : ℝ := 11 / 10
def betaRate : ℝ := 51 / 10

lemma vertices_unit_norm (i : Fin 5) : vertexX i ^ 2 + vertexY i ^ 2 = 1 := by
  fin_cases i <;> dsimp only [vertexX, vertexY] <;> norm_num

lemma omega_pos (i : Fin 5) : 0 < omega i := by
  fin_cases i <;> dsimp only [omega] <;> norm_num

lemma omega_sum_one : ∑ i : Fin 5, omega i = 1 := by
  rw [sum_fin5]
  dsimp only [omega]
  norm_num

lemma vertices_mean_zero :
    (∑ i : Fin 5, omega i * vertexX i = 0) ∧ (∑ i : Fin 5, omega i * vertexY i = 0) := by
  constructor <;> (rw [sum_fin5]; dsimp only [omega, vertexX, vertexY]; norm_num)

lemma vertices_covariance :
    (∑ i : Fin 5, omega i * vertexX i ^ 2 = 17 / 35) ∧
    (∑ i : Fin 5, omega i * vertexX i * vertexY i = 0) ∧
    (∑ i : Fin 5, omega i * vertexY i ^ 2 = 18 / 35) := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [sum_fin5]; dsimp only [omega, vertexX, vertexY]; norm_num)

lemma flowF_diag_zero (i : Fin 5) : flowF i i = 0 := by
  fin_cases i <;> rfl

lemma flowF_nonneg (i j : Fin 5) : 0 ≤ flowF i j := by
  fin_cases i <;> fin_cases j <;> dsimp only [flowF] <;> norm_num

lemma flowF_balance (i : Fin 5) : ∑ j : Fin 5, flowF i j = ∑ j : Fin 5, flowF j i := by
  rw [sum_fin5, sum_fin5]
  fin_cases i <;> dsimp only [flowF] <;> norm_num

lemma flowF_drift (i : Fin 5) :
    (∑ j : Fin 5, flowF i j * (vertexX j - vertexX i) = -omega i * vertexX i) ∧
    (∑ j : Fin 5, flowF i j * (vertexY j - vertexY i) = -5 * omega i * vertexY i) := by
  constructor <;> (rw [sum_fin5]; fin_cases i <;> dsimp only [flowF, vertexX, vertexY, omega] <;> norm_num)

lemma coreR_offdiag_pos (i j : Fin 5) (hij : i ≠ j) : 0 < coreR i j := by
  unfold coreR
  rw [if_neg hij]
  have h1 : 0 ≤ flowF i j / omega i := div_nonneg (flowF_nonneg i j) (le_of_lt (omega_pos i))
  have h2 : 0 < omega j / 10 := div_pos (omega_pos j) (by norm_num)
  linarith

lemma coreR_diag_formula (i : Fin 5) :
    coreR i i = -((∑ k : Fin 5, flowF i k) / omega i + (1 - omega i) / 10) := by
  unfold coreR
  rw [if_pos rfl]
  congr 1
  have hsplit : ∑ k : Fin 5, (if k = i then (0 : ℝ) else flowF i k / omega i + omega k / 10) =
      (∑ k : Fin 5, (flowF i k / omega i + omega k / 10)) - (flowF i i / omega i + omega i / 10) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ (fun k => flowF i k / omega i + omega k / 10)
      (Finset.mem_univ i)]
    rw [if_pos rfl, zero_add]
    have hoff : ∑ k ∈ Finset.univ.erase i,
        (if k = i then (0 : ℝ) else flowF i k / omega i + omega k / 10) =
        ∑ k ∈ Finset.univ.erase i, (flowF i k / omega i + omega k / 10) :=
      Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
    rw [hoff]
    ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    omega_sum_one, flowF_diag_zero i]
  ring

lemma coreR_row_sum (i : Fin 5) : ∑ j : Fin 5, coreR i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : coreR i i =
      -(∑ k ∈ Finset.univ.erase i, (flowF i k / omega i + omega k / 10)) := by
    unfold coreR
    rw [if_pos rfl]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
  have hoff : ∑ j ∈ Finset.univ.erase i, coreR i j =
      ∑ j ∈ Finset.univ.erase i, (flowF i j / omega i + omega j / 10) :=
    Finset.sum_congr rfl fun j hj => by
      unfold coreR; exact if_neg (Ne.symm (Finset.ne_of_mem_erase hj))
  rw [hdiag, hoff, neg_add_cancel]

lemma coreR_stationary (j : Fin 5) : ∑ i : Fin 5, omega i * coreR i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hoff : ∑ i ∈ Finset.univ.erase j, omega i * coreR i j =
      ∑ i ∈ Finset.univ.erase j, (flowF i j + omega i * omega j / 10) :=
    Finset.sum_congr rfl fun i hi => by
      unfold coreR
      rw [if_neg (Finset.ne_of_mem_erase hi)]
      have hωi : omega i ≠ 0 := ne_of_gt (omega_pos i)
      calc omega i * (flowF i j / omega i + omega j / 10)
          = (flowF i j / omega i * omega i) + omega i * omega j / 10 := by ring
        _ = flowF i j + omega i * omega j / 10 := by rw [div_mul_cancel₀ _ hωi]
  have htot : ∑ i ∈ Finset.univ.erase j, (flowF i j + omega i * omega j / 10) =
      (∑ i : Fin 5, flowF i j) + (1 - omega j) * omega j / 10 := by
    have h1 : ∑ i : Fin 5, (flowF i j + omega i * omega j / 10) =
        (flowF j j + omega j * omega j / 10) +
        ∑ i ∈ Finset.univ.erase j, (flowF i j + omega i * omega j / 10) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
    have h2 : ∑ i : Fin 5, (flowF i j + omega i * omega j / 10) =
        (∑ i : Fin 5, flowF i j) + omega j / 10 := by
      rw [Finset.sum_add_distrib]
      have h3 : ∑ i : Fin 5, omega i * omega j / 10 = (∑ i : Fin 5, omega i) * omega j / 10 := by
        rw [Finset.sum_mul, Finset.sum_div]
      rw [h3, omega_sum_one, one_mul]
    rw [flowF_diag_zero j] at h1
    linarith
  rw [hoff, htot, coreR_diag_formula j, ← flowF_balance j]
  have hωj : omega j ≠ 0 := ne_of_gt (omega_pos j)
  calc omega j * -((∑ k : Fin 5, flowF j k) / omega j + (1 - omega j) / 10) +
      ((∑ k : Fin 5, flowF j k) + (1 - omega j) * omega j / 10)
      = -((∑ k : Fin 5, flowF j k) / omega j * omega j) + (∑ k : Fin 5, flowF j k) := by ring
    _ = -(∑ k : Fin 5, flowF j k) + (∑ k : Fin 5, flowF j k) := by rw [div_mul_cancel₀ _ hωj]
    _ = 0 := by ring

lemma coreR_drift (i : Fin 5) :
    (∑ j : Fin 5, coreR i j * vertexX j = -alphaRate * vertexX i) ∧
    (∑ j : Fin 5, coreR i j * vertexY j = -betaRate * vertexY i) := by
  have hdiff : ∀ (f : Fin 5 → ℝ),
      ∑ j : Fin 5, coreR i j * f j =
        (∑ j : Fin 5, flowF i j * (f j - f i)) / omega i +
        ((∑ j : Fin 5, omega j * f j) - f i) / 10 := by
    intro f
    have h1 : ∑ j : Fin 5, coreR i j * f j = ∑ j : Fin 5, coreR i j * (f j - f i) := by
      have h0 : ∑ j : Fin 5, coreR i j * (f j - f i) =
          (∑ j : Fin 5, coreR i j * f j) - (∑ j : Fin 5, coreR i j) * f i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h0, coreR_row_sum i, zero_mul, sub_zero]
    rw [h1]
    have h2 : ∑ j : Fin 5, coreR i j * (f j - f i) =
        ∑ j : Fin 5, (flowF i j / omega i + omega j / 10) * (f j - f i) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp only [sub_self, mul_zero]
      · unfold coreR; rw [if_neg hij]
    rw [h2]
    have h3 : ∑ j : Fin 5, (flowF i j / omega i + omega j / 10) * (f j - f i) =
        (∑ j : Fin 5, flowF i j * (f j - f i)) / omega i +
        ((∑ j : Fin 5, omega j * f j) - (∑ j : Fin 5, omega j) * f i) / 10 := by
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h3, omega_sum_one, one_mul]
  have hωi : omega i ≠ 0 := ne_of_gt (omega_pos i)
  refine ⟨?_, ?_⟩
  · rw [hdiff vertexX, (flowF_drift i).1, vertices_mean_zero.1]
    unfold alphaRate
    calc -omega i * vertexX i / omega i + (0 - vertexX i) / 10
        = -(vertexX i * (omega i / omega i)) - vertexX i / 10 := by ring
      _ = -(vertexX i * 1) - vertexX i / 10 := by rw [div_self hωi]
      _ = -(11 / 10) * vertexX i := by ring
  · rw [hdiff vertexY, (flowF_drift i).2, vertices_mean_zero.2]
    unfold betaRate
    calc -5 * omega i * vertexY i / omega i + (0 - vertexY i) / 10
        = -5 * (vertexY i * (omega i / omega i)) - vertexY i / 10 := by ring
      _ = -5 * (vertexY i * 1) - vertexY i / 10 := by rw [div_self hωi]
      _ = -(51 / 10) * vertexY i := by ring

/-- Pairwise dual-field pairings `d_{ij} = (y_i - y_j) · (p_j - p_i)` (Appendix C.1). -/
def dualPairing (i j : Fin 5) : ℝ :=
  (dualX i - dualX j) * (vertexX j - vertexX i) +
  (dualY i - dualY j) * (vertexY j - vertexY i)

lemma dualPairing_nonpos (i j : Fin 5) : dualPairing i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only [dualPairing, dualX, dualY, vertexX, vertexY] <;> norm_num

lemma dualPairing_exact_values :
    dualPairing 0 2 = -70 / 3 ∧
    dualPairing 0 3 = -28 ∧
    dualPairing 2 4 = -28 ∧
    dualPairing 3 4 = -126 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [dualPairing, dualX, dualY, vertexX, vertexY] <;> norm_num

lemma separating_value_eq_one_third :
    ∑ i : Fin 5, omega i *
      (dualX i * (-alphaRate * vertexX i) + dualY i * (-betaRate * vertexY i)) = 1 / 3 := by
  rw [sum_fin5]
  dsimp only [omega, dualX, dualY, alphaRate, betaRate, vertexX, vertexY]
  norm_num

/-- **Exact separating certificate (eq. `eq:forbidden-regression`):**
No symmetric nonnegative conductances `C_{ij} = C_{ji} ≥ 0` on the five pentagon vertices
can realize the linear drift `∑_j C_{ij} (p_j - p_i) = ω_i L p_i`. -/
theorem no_symmetric_conductances (C : Fin 5 → Fin 5 → ℝ)
    (hC_symm : ∀ i j, C i j = C j i)
    (hC_nonneg : ∀ i j, i ≠ j → 0 ≤ C i j)
    (hdriftX : ∀ i : Fin 5,
      ∑ j : Fin 5, C i j * (vertexX j - vertexX i) = omega i * (-alphaRate * vertexX i))
    (hdriftY : ∀ i : Fin 5,
      ∑ j : Fin 5, C i j * (vertexY j - vertexY i) = omega i * (-betaRate * vertexY i)) :
    False := by
  have hLHS : ∑ i : Fin 5,
      (dualX i * (∑ j : Fin 5, C i j * (vertexX j - vertexX i)) +
       dualY i * (∑ j : Fin 5, C i j * (vertexY j - vertexY i))) = 1 / 3 := by
    calc ∑ i : Fin 5,
        (dualX i * (∑ j : Fin 5, C i j * (vertexX j - vertexX i)) +
         dualY i * (∑ j : Fin 5, C i j * (vertexY j - vertexY i)))
        = ∑ i : Fin 5, omega i *
            (dualX i * (-alphaRate * vertexX i) + dualY i * (-betaRate * vertexY i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hdriftX i, hdriftY i]
            ring
      _ = 1 / 3 := separating_value_eq_one_third
  have hRHS : ∑ i : Fin 5,
      (dualX i * (∑ j : Fin 5, C i j * (vertexX j - vertexX i)) +
       dualY i * (∑ j : Fin 5, C i j * (vertexY j - vertexY i))) =
      C 0 2 * (-70 / 3) + C 0 3 * (-28) + C 2 4 * (-28) + C 3 4 * (-126 / 5) := by
    rw [sum_fin5]
    simp only [sum_fin5]
    dsimp only [dualX, dualY, vertexX, vertexY]
    have h20 : C 2 0 = C 0 2 := hC_symm 2 0
    have h30 : C 3 0 = C 0 3 := hC_symm 3 0
    have h32 : C 3 2 = C 2 3 := hC_symm 3 2
    rw [h20, h30, h32]
    ring
  have h02 : 0 ≤ C 0 2 := hC_nonneg 0 2 (by decide)
  have h03 : 0 ≤ C 0 3 := hC_nonneg 0 3 (by decide)
  have h24 : 0 ≤ C 2 4 := hC_nonneg 2 4 (by decide)
  have h34 : 0 ≤ C 3 4 := hC_nonneg 3 4 (by decide)
  linarith

end CoreData

section FacetsAndRigidity

lemma facetG_vertices_nonneg (i l : Fin 5) : 0 ≤ facetG l (vertexX i) (vertexY i) := by
  fin_cases i <;> fin_cases l <;> dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY] <;>
    norm_num

lemma facetG_sum (x y : ℝ) : ∑ l : Fin 5, facetG l x y = lambdaConst := by
  rw [sum_fin5]
  dsimp only [facetG, facetB, facetMx, facetMy, lambdaConst]
  ring

lemma facetG_vanishing_pairs :
    facetG 0 (vertexX 0) (vertexY 0) = 0 ∧ facetG 0 (vertexX 1) (vertexY 1) = 0 ∧
    facetG 1 (vertexX 1) (vertexY 1) = 0 ∧ facetG 1 (vertexX 2) (vertexY 2) = 0 ∧
    facetG 2 (vertexX 2) (vertexY 2) = 0 ∧ facetG 2 (vertexX 3) (vertexY 3) = 0 ∧
    facetG 3 (vertexX 3) (vertexY 3) = 0 ∧ facetG 3 (vertexX 4) (vertexY 4) = 0 ∧
    facetG 4 (vertexX 4) (vertexY 4) = 0 ∧ facetG 4 (vertexX 0) (vertexY 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY] <;> norm_num

/-- **Polygon unit-disk containment and vertex saturation (Appendix C.4):**
Every point `(x, y)` satisfying all five facet inequalities `g_l(x, y) ≥ 0` lies in the closed
unit disk `x^2 + y^2 ≤ 1`, and saturates `x^2 + y^2 = 1` if and only if `(x, y)` is one of
the five pentagon vertices `p_0, ..., p_4`. -/
theorem polygon_unit_disk_and_vertices {x y : ℝ} (hg : ∀ l : Fin 5, 0 ≤ facetG l x y) :
    x ^ 2 + y ^ 2 ≤ 1 ∧
    (x ^ 2 + y ^ 2 = 1 ↔ ∃ i : Fin 5, x = vertexX i ∧ y = vertexY i) := by
  have hg0 : 0 ≤ 2 - 2 * x - 2 * y := by
    have := hg 0; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg1 : 0 ≤ 2 + 2 * x - 2 * y := by
    have := hg 1; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg2 : 0 ≤ 2 + 2 * x + y := by
    have := hg 2; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg3 : 0 ≤ 8 / 5 + 2 * y := by
    have := hg 3; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg4 : 0 ≤ 2 - 2 * x + y := by
    have := hg 4; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hle : x ^ 2 + y ^ 2 ≤ 1 := by
    by_cases hy : 0 ≤ y
    · have hxsq : x ^ 2 ≤ (1 - y) ^ 2 := by nlinarith
      have hy1 : y ≤ 1 := by linarith
      nlinarith
    · push_neg at hy
      have hxsq : x ^ 2 ≤ (1 + y / 2) ^ 2 := by nlinarith
      nlinarith
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq
    by_cases hy : 0 ≤ y
    · have hxsq : x ^ 2 ≤ (1 - y) ^ 2 := by nlinarith
      have hy1 : y ≤ 1 := by linarith
      have hprod : y * (1 - y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with hy0 | hy1'
      · have hx1 : (x - 1) * (x + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hx1 with hxpos | hxneg
        · exact ⟨0, by dsimp only [vertexX]; linarith, by dsimp only [vertexY]; linarith⟩
        · exact ⟨2, by dsimp only [vertexX]; linarith, by dsimp only [vertexY]; linarith⟩
      · have hy_eq : y = 1 := by linarith
        have hx0 : x = 0 := by nlinarith
        exact ⟨1, by dsimp only [vertexX]; linarith, by dsimp only [vertexY]; linarith⟩
    · push_neg at hy
      have hxsq : x ^ 2 ≤ (1 + y / 2) ^ 2 := by nlinarith
      have hprod : y * (y + 4 / 5) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with hy0 | hy45
      · linarith
      · have hy_eq : y = -4 / 5 := by linarith
        have hx35 : (x + 3 / 5) * (x - 3 / 5) = 0 := by nlinarith
        rcases mul_eq_zero.mp hx35 with hxm | hxp
        · exact ⟨3, by dsimp only [vertexX]; linarith, by dsimp only [vertexY]; linarith⟩
        · exact ⟨4, by dsimp only [vertexX]; linarith, by dsimp only [vertexY]; linarith⟩
  · rintro ⟨i, rfl, rfl⟩
    exact vertices_unit_norm i

/-- Moment uniqueness on the five vertices (Appendix C.4): any real weights matching total mass,
means, and covariance `diag(17/35, 18/35)` must equal `ω = (5, 8, 5, 5, 5) / 28`. -/
theorem unique_vertex_weights (w : Fin 5 → ℝ)
    (h1 : ∑ i : Fin 5, w i = 1)
    (hx : ∑ i : Fin 5, w i * vertexX i = 0)
    (hy : ∑ i : Fin 5, w i * vertexY i = 0)
    (hxx : ∑ i : Fin 5, w i * vertexX i ^ 2 = 17 / 35)
    (hxy : ∑ i : Fin 5, w i * vertexX i * vertexY i = 0)
    (hyy : ∑ i : Fin 5, w i * vertexY i ^ 2 = 18 / 35) :
    ∀ i : Fin 5, w i = omega i := by
  rw [sum_fin5] at h1 hx hy hxx hxy hyy
  dsimp only [vertexX, vertexY] at hx hy hxx hxy hyy
  norm_num at hx hy hxx hxy hyy
  intro i
  fin_cases i
  · change w 0 = omega 0; dsimp only [omega]; linarith
  · change w 1 = omega 1; dsimp only [omega]; linarith
  · change w 2 = omega 2; dsimp only [omega]; linarith
  · change w 3 = omega 3; dsimp only [omega]; linarith
  · change w 4 = omega 4; dsimp only [omega]; linarith

end FacetsAndRigidity

section TenStateGenerator

/-- Ten-state rational generator `Q_0` (eq. `eq:polygon-generator`): states `0..4` are core
states `a_0..a_4` with label `a`, states `5..9` are probe states `b_1..b_5`. -/
def Q0 (s t : Fin 10) : ℝ :=
  if hs : s.val < 5 then
    if ht : t.val < 5 then
      if s = t then coreR ⟨s.val, hs⟩ ⟨t.val, ht⟩ - lambdaConst
      else coreR ⟨s.val, hs⟩ ⟨t.val, ht⟩
    else
      facetG ⟨t.val - 5, by omega⟩ (vertexX ⟨s.val, hs⟩) (vertexY ⟨s.val, hs⟩)
  else
    if ht : t.val < 5 then
      5 * facetG ⟨s.val - 5, by omega⟩ (vertexX ⟨t.val, ht⟩) (vertexY ⟨t.val, ht⟩) *
        omega ⟨t.val, ht⟩
    else
      if s = t then -5 * facetB ⟨s.val - 5, by omega⟩ else 0

/-- Stationary distribution `π_0 = (ω/2, 1/10, ..., 1/10)` (eq. `eq:polygon-generator`). -/
def pi0 (s : Fin 10) : ℝ :=
  if hs : s.val < 5 then omega ⟨s.val, hs⟩ / 2 else 1 / 10

lemma Q0_cc (i j : Fin 5) :
    Q0 (Fin.castAdd 5 i) (Fin.castAdd 5 j) =
      if i = j then coreR i j - lambdaConst else coreR i j := by
  unfold Q0
  have hi : (Fin.castAdd 5 i).val < 5 := by rw [Fin.val_castAdd]; exact i.isLt
  have hj : (Fin.castAdd 5 j).val < 5 := by rw [Fin.val_castAdd]; exact j.isLt
  rw [dif_pos hi, dif_pos hj]
  have hfi : (⟨(Fin.castAdd 5 i).val, hi⟩ : Fin 5) = i := Fin.ext (Fin.val_castAdd 5 i)
  have hfj : (⟨(Fin.castAdd 5 j).val, hj⟩ : Fin 5) = j := Fin.ext (Fin.val_castAdd 5 j)
  rw [hfi, hfj]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, if_pos rfl]
  · have hne : Fin.castAdd 5 i ≠ Fin.castAdd 5 j := by
      intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; simpa only [Fin.val_castAdd] using this))
    rw [if_neg hne, if_neg hij]

lemma Q0_cp (i l : Fin 5) :
    Q0 (Fin.castAdd 5 i) (Fin.natAdd 5 l) = facetG l (vertexX i) (vertexY i) := by
  unfold Q0
  have hi : (Fin.castAdd 5 i).val < 5 := by rw [Fin.val_castAdd]; exact i.isLt
  have hl : ¬ (Fin.natAdd 5 l).val < 5 := by rw [Fin.val_natAdd]; omega
  rw [dif_pos hi, dif_neg hl]
  have hfi : (⟨(Fin.castAdd 5 i).val, hi⟩ : Fin 5) = i := Fin.ext (Fin.val_castAdd 5 i)
  have hfl_lt : (Fin.natAdd 5 l).val - 5 < 5 := by rw [Fin.val_natAdd]; omega
  have hfl : (⟨(Fin.natAdd 5 l).val - 5, hfl_lt⟩ : Fin 5) = l :=
    Fin.ext (by dsimp only; rw [Fin.val_natAdd]; omega)
  rw [hfi, hfl]

lemma Q0_pc (l i : Fin 5) :
    Q0 (Fin.natAdd 5 l) (Fin.castAdd 5 i) = 5 * facetG l (vertexX i) (vertexY i) * omega i := by
  unfold Q0
  have hl : ¬ (Fin.natAdd 5 l).val < 5 := by rw [Fin.val_natAdd]; omega
  have hi : (Fin.castAdd 5 i).val < 5 := by rw [Fin.val_castAdd]; exact i.isLt
  rw [dif_neg hl, dif_pos hi]
  have hfi : (⟨(Fin.castAdd 5 i).val, hi⟩ : Fin 5) = i := Fin.ext (Fin.val_castAdd 5 i)
  have hfl_lt : (Fin.natAdd 5 l).val - 5 < 5 := by rw [Fin.val_natAdd]; omega
  have hfl : (⟨(Fin.natAdd 5 l).val - 5, hfl_lt⟩ : Fin 5) = l :=
    Fin.ext (by dsimp only; rw [Fin.val_natAdd]; omega)
  rw [hfi, hfl]

lemma Q0_pp (l k : Fin 5) :
    Q0 (Fin.natAdd 5 l) (Fin.natAdd 5 k) = if l = k then -5 * facetB l else 0 := by
  unfold Q0
  have hl : ¬ (Fin.natAdd 5 l).val < 5 := by rw [Fin.val_natAdd]; omega
  have hk : ¬ (Fin.natAdd 5 k).val < 5 := by rw [Fin.val_natAdd]; omega
  rw [dif_neg hl, dif_neg hk]
  have hfl_lt : (Fin.natAdd 5 l).val - 5 < 5 := by rw [Fin.val_natAdd]; omega
  have hfl : (⟨(Fin.natAdd 5 l).val - 5, hfl_lt⟩ : Fin 5) = l :=
    Fin.ext (by dsimp only; rw [Fin.val_natAdd]; omega)
  by_cases hlk : l = k
  · subst hlk; rw [if_pos rfl, if_pos rfl, hfl]
  · have hne : Fin.natAdd 5 l ≠ Fin.natAdd 5 k := by
      intro h; exact hlk (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_natAdd, Fin.val_natAdd] at this; omega))
    rw [if_neg hne, if_neg hlk]

lemma pi0_c (i : Fin 5) : pi0 (Fin.castAdd 5 i) = omega i / 2 := by
  unfold pi0
  have hi : (Fin.castAdd 5 i).val < 5 := by rw [Fin.val_castAdd]; exact i.isLt
  rw [dif_pos hi]
  have hfi : (⟨(Fin.castAdd 5 i).val, hi⟩ : Fin 5) = i := Fin.ext (Fin.val_castAdd 5 i)
  rw [hfi]

lemma pi0_p (l : Fin 5) : pi0 (Fin.natAdd 5 l) = 1 / 10 := by
  unfold pi0
  have hl : ¬ (Fin.natAdd 5 l).val < 5 := by rw [Fin.val_natAdd]; omega
  rw [dif_neg hl]

/-- Case analysis on `s : Fin 10` as either `Fin.castAdd 5 i` (core) or `Fin.natAdd 5 l` (probe). -/
lemma fin10_cases {P : Fin 10 → Prop}
    (hc : ∀ i : Fin 5, P (Fin.castAdd 5 i)) (hp : ∀ l : Fin 5, P (Fin.natAdd 5 l)) :
    ∀ s : Fin 10, P s := by
  intro s
  by_cases hs : s.val < 5
  · have heq : Fin.castAdd 5 ⟨s.val, hs⟩ = s := Fin.ext (Fin.val_castAdd 5 ⟨s.val, hs⟩)
    rw [← heq]
    exact hc ⟨s.val, hs⟩
  · have hlt : s.val - 5 < 5 := by omega
    have heq : Fin.natAdd 5 ⟨s.val - 5, hlt⟩ = s := Fin.ext (by rw [Fin.val_natAdd]; dsimp only; omega)
    rw [← heq]
    exact hp ⟨s.val - 5, hlt⟩

lemma sum_fin10_split {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ s : Fin 10, f s = (∑ i : Fin 5, f (Fin.castAdd 5 i)) + ∑ l : Fin 5, f (Fin.natAdd 5 l) :=
  Fin.sum_univ_add (a := 5) (b := 5) f

lemma pi0_pos (s : Fin 10) : 0 < pi0 s := by
  revert s
  refine fin10_cases (fun i => ?_) (fun l => ?_)
  · rw [pi0_c]; linarith [omega_pos i]
  · rw [pi0_p]; norm_num

lemma pi0_sum_one : ∑ s : Fin 10, pi0 s = 1 := by
  rw [sum_fin10_split]
  have hc : ∑ i : Fin 5, pi0 (Fin.castAdd 5 i) = 1 / 2 := by
    simp_rw [pi0_c, ← Finset.sum_div, omega_sum_one]
  have hp : ∑ l : Fin 5, pi0 (Fin.natAdd 5 l) = 1 / 2 := by
    simp_rw [pi0_p, sum_fin5]
    norm_num
  rw [hc, hp]
  norm_num

lemma Q0_isRowGenerator : IsRowGenerator Q0 := by
  refine ⟨?_, ?_⟩
  · refine fin10_cases (fun i => fin10_cases (fun j hst => ?_) (fun k _ => ?_))
      (fun l => fin10_cases (fun j _ => ?_) (fun k hst => ?_))
    · rw [Q0_cc]
      have hij : i ≠ j := fun h => hst (by subst h; rfl)
      rw [if_neg hij]
      exact le_of_lt (coreR_offdiag_pos i j hij)
    · rw [Q0_cp]
      exact facetG_vertices_nonneg i k
    · rw [Q0_pc]
      exact mul_nonneg (mul_nonneg (by norm_num) (facetG_vertices_nonneg j l))
        (le_of_lt (omega_pos j))
    · rw [Q0_pp]
      have hlk : l ≠ k := fun h => hst (by subst h; rfl)
      rw [if_neg hlk]
  · refine fin10_cases (fun i => ?_) (fun l => ?_)
    · rw [sum_fin10_split]
      simp_rw [Q0_cc, Q0_cp]
      have h1 : ∑ j : Fin 5, (if i = j then coreR i j - lambdaConst else coreR i j) =
          (∑ j : Fin 5, coreR i j) - lambdaConst := by
        have hsub : ∀ j : Fin 5, (if i = j then coreR i j - lambdaConst else coreR i j) =
            coreR i j - if i = j then lambdaConst else 0 := fun j => by split_ifs <;> ring
        simp_rw [hsub]
        have hsing : ∑ j : Fin 5, (if i = j then lambdaConst else 0) = lambdaConst := by
          rw [Finset.sum_eq_single i]
          · rw [if_pos rfl]
          · intro j _ hji; rw [if_neg (Ne.symm hji)]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [Finset.sum_sub_distrib, hsing]
      rw [h1, coreR_row_sum i, facetG_sum]
      ring
    · rw [sum_fin10_split]
      simp_rw [Q0_pc, Q0_pp]
      have h1 : ∑ j : Fin 5, 5 * facetG l (vertexX j) (vertexY j) * omega j = 5 * facetB l := by
        have hexp : ∑ j : Fin 5, 5 * facetG l (vertexX j) (vertexY j) * omega j =
            5 * facetB l * (∑ j : Fin 5, omega j) +
            5 * facetMx l * (∑ j : Fin 5, omega j * vertexX j) +
            5 * facetMy l * (∑ j : Fin 5, omega j * vertexY j) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by unfold facetG; ring
        rw [hexp, omega_sum_one, vertices_mean_zero.1, vertices_mean_zero.2]
        ring
      have h2 : ∑ k : Fin 5, (if l = k then -5 * facetB l else (0 : ℝ)) = -5 * facetB l := by
        rw [Finset.sum_eq_single l]
        · rw [if_pos rfl]
        · intro k _ hkl; rw [if_neg (Ne.symm hkl)]
        · intro h; exact (h (Finset.mem_univ l)).elim
      rw [h1, h2]
      ring

lemma Q0_isStationary : IsStationary Q0 pi0 := by
  refine ⟨fun s => le_of_lt (pi0_pos s), pi0_sum_one, ?_⟩
  refine fin10_cases (fun j => ?_) (fun k => ?_)
  · rw [sum_fin10_split]
    simp_rw [pi0_c, pi0_p, Q0_cc, Q0_pc]
    have h1 : ∑ i : Fin 5, omega i / 2 * (if i = j then coreR i j - lambdaConst else coreR i j) =
        (∑ i : Fin 5, omega i * coreR i j) / 2 - omega j * lambdaConst / 2 := by
      have hsub : ∀ i : Fin 5,
          omega i / 2 * (if i = j then coreR i j - lambdaConst else coreR i j) =
          omega i * coreR i j / 2 - if i = j then omega j * lambdaConst / 2 else 0 := fun i => by
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg hij, if_neg hij]; ring
      simp_rw [hsub]
      have hsing : ∑ i : Fin 5, (if i = j then omega j * lambdaConst / 2 else 0) =
          omega j * lambdaConst / 2 := by
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl]
        · intro i _ hij; rw [if_neg hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsing]
    have h2 : ∑ l : Fin 5, (1 / 10 : ℝ) * (5 * facetG l (vertexX j) (vertexY j) * omega j) =
        omega j * (∑ l : Fin 5, facetG l (vertexX j) (vertexY j)) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, coreR_stationary j, h2, facetG_sum]
    ring
  · rw [sum_fin10_split]
    simp_rw [pi0_c, pi0_p, Q0_cp, Q0_pp]
    have h1 : ∑ i : Fin 5, omega i / 2 * facetG k (vertexX i) (vertexY i) = facetB k / 2 := by
      have hexp : ∑ i : Fin 5, omega i / 2 * facetG k (vertexX i) (vertexY i) =
          (facetB k / 2) * (∑ i : Fin 5, omega i) +
          (facetMx k / 2) * (∑ i : Fin 5, omega i * vertexX i) +
          (facetMy k / 2) * (∑ i : Fin 5, omega i * vertexY i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by unfold facetG; ring
      rw [hexp, omega_sum_one, vertices_mean_zero.1, vertices_mean_zero.2]
      ring
    have h2 : ∑ l : Fin 5, (1 / 10 : ℝ) * (if l = k then -5 * facetB l else 0) = -(facetB k / 2) := by
      rw [Finset.sum_eq_single k]
      · rw [if_pos rfl]; ring
      · intro l _ hlk; rw [if_neg hlk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [h1, h2]
    ring

lemma Q0_isReciprocal : IsReciprocal Q0 := by
  refine fin10_cases (fun i => fin10_cases (fun j hst => ?_) (fun k _ => ?_))
    (fun l => fin10_cases (fun j _ => ?_) (fun k hst => ?_))
  · have hij : i ≠ j := fun h => hst (by subst h; rfl)
    rw [Q0_cc, Q0_cc, if_neg hij, if_neg (Ne.symm hij)]
    exact iff_of_true (coreR_offdiag_pos i j hij) (coreR_offdiag_pos j i (Ne.symm hij))
  · rw [Q0_cp, Q0_pc]
    constructor
    · intro h; nlinarith [omega_pos i]
    · intro h; nlinarith [omega_pos i]
  · rw [Q0_pc, Q0_cp]
    constructor
    · intro h; nlinarith [omega_pos j]
    · intro h; nlinarith [omega_pos j]
  · have hlk : l ≠ k := fun h => hst (by subst h; rfl)
    rw [Q0_pp, Q0_pp, if_neg hlk, if_neg (Ne.symm hlk)]

/-- Explicit two-step irreducibility of `Q_0`: every state is reachable from state `0` in at most
two positive-rate transitions (core graph is complete and every probe connects to at least one
core state). -/
lemma Q0_irreducible_two_step (s : Fin 10) :
    s = 0 ∨ 0 < Q0 0 s ∨ ∃ u : Fin 10, 0 < Q0 0 u ∧ 0 < Q0 u s := by
  revert s
  refine fin10_cases (fun i => ?_) (fun l => ?_)
  · by_cases hi : i = 0
    · left; subst hi; rfl
    · right; left
      have h0 : (0 : Fin 10) = Fin.castAdd 5 0 := rfl
      rw [h0, Q0_cc, if_neg (Ne.symm hi)]
      exact coreR_offdiag_pos 0 i (Ne.symm hi)
  · right; right
    have hcore_nbr : ∃ i : Fin 5, i ≠ 0 ∧ 0 < facetG l (vertexX i) (vertexY i) := by
      fin_cases l
      · exact ⟨2, by decide, by dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY]; norm_num⟩
      · exact ⟨3, by decide, by dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY]; norm_num⟩
      · exact ⟨1, by decide, by dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY]; norm_num⟩
      · exact ⟨1, by decide, by dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY]; norm_num⟩
      · exact ⟨1, by decide, by dsimp only [facetG, facetB, facetMx, facetMy, vertexX, vertexY]; norm_num⟩
    rcases hcore_nbr with ⟨i, hi0, hgi⟩
    refine ⟨Fin.castAdd 5 i, ?_, ?_⟩
    · have h0 : (0 : Fin 10) = Fin.castAdd 5 0 := rfl
      rw [h0, Q0_cc, if_neg (Ne.symm hi0)]
      exact coreR_offdiag_pos 0 i (Ne.symm hi0)
    · rw [Q0_cp]; exact hgi

/-- Violation of detailed balance across `(a_0, a_1)`: flux difference is `11/252 ≠ 0`. -/
lemma Q0_not_detailed_balance :
    pi0 0 * Q0 0 1 - pi0 1 * Q0 1 0 = 11 / 252 ∧ ¬ IsDetailedBalance Q0 pi0 := by
  have hflux : pi0 0 * Q0 0 1 - pi0 1 * Q0 1 0 = 11 / 252 := by
    have h0 : (0 : Fin 10) = Fin.castAdd 5 0 := rfl
    have h1 : (1 : Fin 10) = Fin.castAdd 5 1 := rfl
    rw [h0, h1, pi0_c, pi0_c, Q0_cc, Q0_cc, if_neg (by decide), if_neg (by decide)]
    unfold coreR
    rw [if_neg (by decide), if_neg (by decide)]
    dsimp only [flowF, omega]
    norm_num
  refine ⟨hflux, fun hdb => ?_⟩
  have h01 := hdb 0 1
  linarith

/-- Sup-norm bound `‖Q_0‖_∞ = 10513/420 < 26` (Appendix E.3 & `check_certificate.py` Section A). -/
lemma Q0_row_abs_sum_le (s : Fin 10) :
    ∑ t : Fin 10, |Q0 s t| ≤ 10513 / 420 ∧ (10513 / 420 : ℝ) < 26 := by
  refine ⟨?_, by norm_num⟩
  have habs : ∑ t : Fin 10, |Q0 s t| = -2 * Q0 s s := by
    have hrow := Q0_isRowGenerator.2 s
    have hsplit : ∑ t : Fin 10, |Q0 s t| =
        |Q0 s s| + ∑ t ∈ Finset.univ.erase s, |Q0 s t| :=
      (Finset.add_sum_erase Finset.univ (fun t => |Q0 s t|) (Finset.mem_univ s)).symm
    have hsplit0 : ∑ t : Fin 10, Q0 s t =
        Q0 s s + ∑ t ∈ Finset.univ.erase s, Q0 s t :=
      (Finset.add_sum_erase Finset.univ (fun t => Q0 s t) (Finset.mem_univ s)).symm
    have hoff_eq : ∑ t ∈ Finset.univ.erase s, |Q0 s t| =
        ∑ t ∈ Finset.univ.erase s, Q0 s t :=
      Finset.sum_congr rfl fun t ht =>
        abs_of_nonneg (Q0_isRowGenerator.1 s t (Ne.symm (Finset.ne_of_mem_erase ht)))
    have hoff_nonneg : 0 ≤ ∑ t ∈ Finset.univ.erase s, Q0 s t :=
      Finset.sum_nonneg fun t ht =>
        Q0_isRowGenerator.1 s t (Ne.symm (Finset.ne_of_mem_erase ht))
    have hdiag_nonpos : Q0 s s ≤ 0 := by linarith
    rw [hsplit, hoff_eq, abs_of_nonpos hdiag_nonpos]
    linarith
  rw [habs]
  revert s
  refine fin10_cases (fun i => ?_) (fun l => ?_)
  · rw [Q0_cc, if_pos rfl, coreR_diag_formula i, sum_fin5]
    fin_cases i <;> dsimp only [flowF, omega, lambdaConst] <;> norm_num
  · rw [Q0_pp, if_pos rfl]
    fin_cases l <;> dsimp only [facetB] <;> norm_num

end TenStateGenerator

section ObservableSpaceAndCommonCP

/-- Eight-dimensional observable basis `Φ = (e, x_0, y_0, e_1, ..., e_5)` on the ten states
(Appendix C.3 & eq. `eq:certificate-finite-action`). -/
def obsPhi (s : Fin 10) (a : Fin 8) : ℝ :=
  if hs : s.val < 5 then
    match a with
    | 0 => 1
    | 1 => vertexX ⟨s.val, hs⟩
    | 2 => vertexY ⟨s.val, hs⟩
    | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  else
    if a = Fin.natAdd 3 (⟨s.val - 5, by omega⟩ : Fin 5) then 1 else 0

/-- Exact `8 × 8` generator action matrix `C` satisfying `Q_0 Φ = Φ C`
(eq. `eq:certificate-finite-action`). -/
def actionC : Fin 8 → Fin 8 → ℝ
  | 0, 0 => -48 / 5           | 0, 1 => 0                  | 0, 2 => 0                  | 0, 3 => 2   | 0, 4 => 2   | 0, 5 => 2   | 0, 6 => 8 / 5 | 0, 7 => 2
  | 1, 0 => 0                 | 1, 1 => -(48 / 5 + 11 / 10) | 1, 2 => 0                 | 1, 3 => -2  | 1, 4 => 2   | 1, 5 => 2   | 1, 6 => 0     | 1, 7 => -2
  | 2, 0 => 0                 | 2, 1 => 0                  | 2, 2 => -(48 / 5 + 51 / 10) | 2, 3 => -2  | 2, 4 => -2  | 2, 5 => 1   | 2, 6 => 2     | 2, 7 => 1
  | 3, 0 => 10                | 3, 1 => -34 / 7            | 3, 2 => -36 / 7            | 3, 3 => -10 | 3, 4 => 0   | 3, 5 => 0   | 3, 6 => 0     | 3, 7 => 0
  | 4, 0 => 10                | 4, 1 => 34 / 7             | 4, 2 => -36 / 7            | 4, 3 => 0   | 4, 4 => -10 | 4, 5 => 0   | 4, 6 => 0     | 4, 7 => 0
  | 5, 0 => 10                | 5, 1 => 34 / 7             | 5, 2 => 18 / 7             | 5, 3 => 0   | 5, 4 => 0   | 5, 5 => -10 | 5, 6 => 0     | 5, 7 => 0
  | 6, 0 => 8                 | 6, 1 => 0                  | 6, 2 => 36 / 7             | 6, 3 => 0   | 6, 4 => 0   | 6, 5 => 0   | 6, 6 => -8    | 6, 7 => 0
  | 7, 0 => 10                | 7, 1 => -34 / 7            | 7, 2 => 18 / 7             | 7, 3 => 0   | 7, 4 => 0   | 7, 5 => 0   | 7, 6 => 0     | 7, 7 => -10

/-- Positive-definite stationary Gram metric `M_g = diag(1/2, 17/70, 18/70, 1/10, ..., 1/10)`
(eq. `eq:polygon-metric`). -/
def metricMg : Fin 8 → Fin 8 → ℝ
  | 0, 0 => 1 / 2  | 0, 1 => 0       | 0, 2 => 0       | 0, 3 => 0      | 0, 4 => 0      | 0, 5 => 0      | 0, 6 => 0      | 0, 7 => 0
  | 1, 0 => 0      | 1, 1 => 17 / 70 | 1, 2 => 0       | 1, 3 => 0      | 1, 4 => 0      | 1, 5 => 0      | 1, 6 => 0      | 1, 7 => 0
  | 2, 0 => 0      | 2, 1 => 0       | 2, 2 => 18 / 70 | 2, 3 => 0      | 2, 4 => 0      | 2, 5 => 0      | 2, 6 => 0      | 2, 7 => 0
  | 3, 0 => 0      | 3, 1 => 0       | 3, 2 => 0       | 3, 3 => 1 / 10 | 3, 4 => 0      | 3, 5 => 0      | 3, 6 => 0      | 3, 7 => 0
  | 4, 0 => 0      | 4, 1 => 0       | 4, 2 => 0       | 4, 3 => 0      | 4, 4 => 1 / 10 | 4, 5 => 0      | 4, 6 => 0      | 4, 7 => 0
  | 5, 0 => 0      | 5, 1 => 0       | 5, 2 => 0       | 5, 3 => 0      | 5, 4 => 0      | 5, 5 => 1 / 10 | 5, 6 => 0      | 5, 7 => 0
  | 6, 0 => 0      | 6, 1 => 0       | 6, 2 => 0       | 6, 3 => 0      | 6, 4 => 0      | 6, 5 => 0      | 6, 6 => 1 / 10 | 6, 7 => 0
  | 7, 0 => 0      | 7, 1 => 0       | 7, 2 => 0       | 7, 3 => 0      | 7, 4 => 0      | 7, 5 => 0      | 7, 6 => 0      | 7, 7 => 1 / 10

lemma obsPhi_c (i : Fin 5) (a : Fin 8) :
    obsPhi (Fin.castAdd 5 i) a =
      match a with
      | 0 => 1
      | 1 => vertexX i
      | 2 => vertexY i
      | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 := by
  unfold obsPhi
  have hi : (Fin.castAdd 5 i).val < 5 := by rw [Fin.val_castAdd]; exact i.isLt
  rw [dif_pos hi]
  have hfi : (⟨(Fin.castAdd 5 i).val, hi⟩ : Fin 5) = i := Fin.ext (Fin.val_castAdd 5 i)
  rw [hfi]

lemma obsPhi_p (l : Fin 5) (a : Fin 8) :
    obsPhi (Fin.natAdd 5 l) a = if a = Fin.natAdd 3 l then 1 else 0 := by
  unfold obsPhi
  have hl : ¬ (Fin.natAdd 5 l).val < 5 := by rw [Fin.val_natAdd]; omega
  rw [dif_neg hl]
  have hlt : (Fin.natAdd 5 l).val - 5 < 5 := by rw [Fin.val_natAdd]; omega
  have hfl : (⟨(Fin.natAdd 5 l).val - 5, hlt⟩ : Fin 5) = l :=
    Fin.ext (by dsimp only; rw [Fin.val_natAdd]; omega)
  rw [hfl]

/-- Exact invariance `Q_0 Φ = Φ C` on all ten states (Appendix C.3). -/
theorem Q0_action_on_obsPhi (s : Fin 10) (j : Fin 8) :
    ∑ t : Fin 10, Q0 s t * obsPhi t j = ∑ a : Fin 8, obsPhi s a * actionC a j := by
  revert s
  refine fin10_cases (fun i => ?_) (fun l => ?_)
  · rw [sum_fin10_split, sum_fin8]
    simp_rw [Q0_cc, Q0_cp, obsPhi_c, obsPhi_p]
    have hcore_const :
        ∑ m : Fin 5, (if i = m then coreR i m - lambdaConst else coreR i m) * (1 : ℝ) =
          -lambdaConst := by
      simp_rw [mul_one]
      have hsub : ∀ m : Fin 5, (if i = m then coreR i m - lambdaConst else coreR i m) =
          coreR i m - if i = m then lambdaConst else 0 := fun m => by split_ifs <;> ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, coreR_row_sum i, Finset.sum_eq_single i]
      · rw [if_pos rfl]; ring
      · intro m _ hmi; rw [if_neg (Ne.symm hmi)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hcore_x :
        ∑ m : Fin 5, (if i = m then coreR i m - lambdaConst else coreR i m) * vertexX m =
          -(lambdaConst + alphaRate) * vertexX i := by
      have hsub : ∀ m : Fin 5,
          (if i = m then coreR i m - lambdaConst else coreR i m) * vertexX m =
          coreR i m * vertexX m - if i = m then lambdaConst * vertexX i else 0 := fun m => by
        by_cases him : i = m
        · subst him; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg him, if_neg him]; ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, (coreR_drift i).1, Finset.sum_eq_single i]
      · rw [if_pos rfl]; ring
      · intro m _ hmi; rw [if_neg (Ne.symm hmi)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hcore_y :
        ∑ m : Fin 5, (if i = m then coreR i m - lambdaConst else coreR i m) * vertexY m =
          -(lambdaConst + betaRate) * vertexY i := by
      have hsub : ∀ m : Fin 5,
          (if i = m then coreR i m - lambdaConst else coreR i m) * vertexY m =
          coreR i m * vertexY m - if i = m then lambdaConst * vertexY i else 0 := fun m => by
        by_cases him : i = m
        · subst him; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg him, if_neg him]; ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, (coreR_drift i).2, Finset.sum_eq_single i]
      · rw [if_pos rfl]; ring
      · intro m _ hmi; rw [if_neg (Ne.symm hmi)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hprobe_zero : ∀ j0 : Fin 8, j0.val < 3 →
        ∑ k : Fin 5, facetG k (vertexX i) (vertexY i) *
          (if j0 = Fin.natAdd 3 k then (1 : ℝ) else 0) = 0 := fun j0 hj0 =>
      Finset.sum_eq_zero fun k _ => by
        rw [if_neg (by intro h; have := congrArg Fin.val h; rw [Fin.val_natAdd] at this; omega),
          mul_zero]
    have hprobe_hit : ∀ (j0 : Fin 8) (k0 : Fin 5), j0.val = 3 + k0.val →
        ∑ k : Fin 5, facetG k (vertexX i) (vertexY i) *
          (if j0 = Fin.natAdd 3 k then (1 : ℝ) else 0) =
        facetG k0 (vertexX i) (vertexY i) := fun j0 k0 hjk => by
      rw [Finset.sum_eq_single k0]
      · rw [if_pos (Fin.ext (by rw [Fin.val_natAdd]; exact hjk)), mul_one]
      · intro k _ hk
        rw [if_neg (fun h => hk (Fin.ext (by
          have := congrArg Fin.val h; rw [Fin.val_natAdd] at this; omega)).symm), mul_zero]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    fin_cases j <;> dsimp only
    · rw [hcore_const, hprobe_zero _ (by dsimp only; omega)]
      dsimp only [actionC, lambdaConst]
      ring
    · rw [hcore_x, hprobe_zero _ (by dsimp only; omega)]
      dsimp only [actionC, lambdaConst, alphaRate]
      ring
    · rw [hcore_y, hprobe_zero _ (by dsimp only; omega)]
      dsimp only [actionC, lambdaConst, betaRate]
      ring
    · simp_rw [mul_zero, Finset.sum_const_zero, zero_add]
      rw [hprobe_hit _ (0 : Fin 5) rfl]
      dsimp only [actionC, facetG, facetB, facetMx, facetMy]
      ring
    · simp_rw [mul_zero, Finset.sum_const_zero, zero_add]
      rw [hprobe_hit _ (1 : Fin 5) rfl]
      dsimp only [actionC, facetG, facetB, facetMx, facetMy]
      ring
    · simp_rw [mul_zero, Finset.sum_const_zero, zero_add]
      rw [hprobe_hit _ (2 : Fin 5) rfl]
      dsimp only [actionC, facetG, facetB, facetMx, facetMy]
      ring
    · simp_rw [mul_zero, Finset.sum_const_zero, zero_add]
      rw [hprobe_hit _ (3 : Fin 5) rfl]
      dsimp only [actionC, facetG, facetB, facetMx, facetMy]
      ring
    · simp_rw [mul_zero, Finset.sum_const_zero, zero_add]
      rw [hprobe_hit _ (4 : Fin 5) rfl]
      dsimp only [actionC, facetG, facetB, facetMx, facetMy]
      ring
  · rw [sum_fin10_split, sum_fin8]
    simp_rw [Q0_pc, Q0_pp, obsPhi_c, obsPhi_p]
    have hRHS_l : ∀ j' : Fin 8,
        (if (0 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 0 j' +
        (if (1 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 1 j' +
        (if (2 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 2 j' +
        (if (3 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 3 j' +
        (if (4 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 4 j' +
        (if (5 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 5 j' +
        (if (6 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 6 j' +
        (if (7 : Fin 8) = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC 7 j' =
        actionC (Fin.natAdd 3 l) j' := by
      intro j'
      rw [← sum_fin8 (fun a : Fin 8 => (if a = Fin.natAdd 3 l then (1 : ℝ) else 0) * actionC a j')]
      rw [Finset.sum_eq_single (Fin.natAdd 3 l)]
      · rw [if_pos rfl, one_mul]
      · intro a _ ha; rw [if_neg ha, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hRHS_l j, sum_fin5]
    have hpp_term : ∑ k : Fin 5, (if l = k then -5 * facetB l else 0) *
        (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) =
        if j = Fin.natAdd 3 l then -5 * facetB l else 0 := by
      rw [Finset.sum_eq_single l]
      · rw [if_pos rfl]; split_ifs <;> ring
      · intro k _ hkl; rw [if_neg (Ne.symm hkl), zero_mul]
      · intro h; exact (h (Finset.mem_univ l)).elim
    have hnat : ∀ l' : Fin 5, Fin.natAdd 3 l' = match l' with
        | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 := fun l' => by fin_cases l' <;> decide
    rw [hpp_term, hnat l]
    fin_cases l <;> fin_cases j <;>
      dsimp only [actionC, facetG, facetB, facetMx, facetMy, vertexX, vertexY, omega] <;>
      first
      | (rw [if_pos (by decide)]; norm_num)
      | (rw [if_neg (by decide)]; norm_num)

/-- Exact stationary Gram matrix `Φ^T diag(π_0) Φ = M_g` (eq. `eq:polygon-metric`). -/
theorem obsPhi_gram_eq_metricMg (a b : Fin 8) :
    piInner pi0 (fun s => obsPhi s a) (fun s => obsPhi s b) = metricMg a b := by
  unfold piInner
  rw [sum_fin10_split]
  simp_rw [pi0_c, pi0_p, obsPhi_c, obsPhi_p]
  have hprobe_sum : ∀ a' b' : Fin 8,
      ∑ l : Fin 5, (1 / 10 : ℝ) *
        (if a' = Fin.natAdd 3 l then (1 : ℝ) else 0) *
        (if b' = Fin.natAdd 3 l then (1 : ℝ) else 0) =
      if a' = b' ∧ 3 ≤ a'.val then 1 / 10 else 0 := by
    intro a' b'
    by_cases h3 : 3 ≤ a'.val
    · let l0 : Fin 5 := ⟨a'.val - 3, by omega⟩
      have hl0 : Fin.natAdd 3 l0 = a' := Fin.ext (by rw [Fin.val_natAdd]; dsimp only [l0]; omega)
      rw [Finset.sum_eq_single l0]
      · rw [hl0, if_pos rfl, mul_one]
        by_cases hab : a' = b'
        · subst hab; rw [if_pos rfl, if_pos ⟨rfl, h3⟩, mul_one]
        · rw [if_neg (Ne.symm hab), if_neg (fun h => hab h.1), mul_zero]
      · intro l _ hl
        have hne : a' ≠ Fin.natAdd 3 l := by
          intro h; apply hl; rw [← hl0] at h
          exact Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_natAdd, Fin.val_natAdd] at this; omega)
        rw [if_neg hne, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ l0)).elim
    · rw [if_neg (fun h => h3 h.2)]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : a' ≠ Fin.natAdd 3 l := by
        intro h; have := congrArg Fin.val h; rw [Fin.val_natAdd] at this; omega
      rw [if_neg hne, mul_zero, zero_mul]
  rw [hprobe_sum a b, sum_fin5]
  fin_cases a <;> fin_cases b <;> dsimp only [metricMg, omega, vertexX, vertexY] <;>
    first
    | (rw [if_pos ⟨rfl, by decide⟩]; norm_num)
    | (rw [if_neg (by decide)]; norm_num)

/-- Self-adjointness of `Q_0|_W` in the stationary `π_0` metric: `M_g C` is symmetric. -/
theorem metricMg_actionC_symm (a b : Fin 8) :
    (∑ k : Fin 8, metricMg a k * actionC k b) = (∑ k : Fin 8, metricMg b k * actionC k a) := by
  rw [sum_fin8, sum_fin8]
  fin_cases a <;> fin_cases b <;> dsimp only [metricMg, actionC] <;> norm_num

/-- Exact column-sum norm `‖C‖_1 = 288/5` (Appendix E.3 & `check_certificate.py` Section A). -/
theorem actionC_norm_one :
    (∀ j : Fin 8, ∑ i : Fin 8, |actionC i j| ≤ 288 / 5) ∧
    (∑ i : Fin 8, |actionC i 0| = 288 / 5) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [sum_fin8]
    fin_cases j <;> dsimp only [actionC] <;> norm_num
  · rw [sum_fin8]
    dsimp only [actionC]
    norm_num

/-- **Common ten-coordinate CP factorization (eq. `eq:polygon-commoncp`):**
For any finite family of nonnegative conditional future-cell vectors `f_k : Fin 10 → ℝ`
(such as conditional classifier probabilities under `Q_0`), the mirrored Gram matrix
`M_{kl} = ⟨f_k, f_l⟩_{π_0}` is completely positive with a common ten-coordinate factorization. -/
theorem common_cp_factorization {m : ℕ} (f : Fin m → Fin 10 → ℝ)
    (hf : ∀ k s, 0 ≤ f k s) :
    IsCompletelyPositive (fun k l => piInner pi0 (f k) (f l)) := by
  refine ⟨10, fun s k => Real.sqrt (pi0 s) * f k s,
    fun s k => mul_nonneg (Real.sqrt_nonneg _) (hf k s), fun k l => ?_⟩
  unfold piInner
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsq : Real.sqrt (pi0 s) * Real.sqrt (pi0 s) = pi0 s :=
    Real.mul_self_sqrt (le_of_lt (pi0_pos s))
  calc pi0 s * f k s * f l s
      = (Real.sqrt (pi0 s) * Real.sqrt (pi0 s)) * f k s * f l s := by rw [hsq]
    _ = (Real.sqrt (pi0 s) * f k s) * (Real.sqrt (pi0 s) * f l s) := by ring

end ObservableSpaceAndCommonCP

section NoFiniteEquilibriumRealization

/-- **Theorem 3.3 (No finite equilibrium realization, Appendix C.4):**
No finite stationary detailed-balance CTMC `(Ω, Q, π)` with deterministic six-label map
`label : Ω → Fin 6` (any finite state count, rates, or topology) can possess an observable
isometry `U : Fin 8 → Ω → ℝ` preserving the stationary Gram metric `M_g`, the label
indicators, and the reduced generator action `Q U = U C` (eq. `eq:polygon-intertwiner`). -/
theorem no_finite_equilibrium_realization {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Ω → Ω → ℝ} {π : Ω → ℝ} {label : Ω → Fin 6} {U : Fin 8 → Ω → ℝ}
    (hQ : IsRowGenerator Q)
    (hπ_pos : ∀ s : Ω, 0 < π s)
    (hdb : IsDetailedBalance Q π)
    (hU0 : ∀ s : Ω, U 0 s = if label s = 0 then 1 else 0)
    (hUp : ∀ (l : Fin 5) (s : Ω),
      U (Fin.natAdd 3 l) s = if label s = l.succ then 1 else 0)
    (hU_core : ∀ s : Ω, label s ≠ 0 → U 1 s = 0 ∧ U 2 s = 0)
    (hisom : ∀ a b : Fin 8, piInner π (U a) (U b) = metricMg a b)
    (hintertwine : ∀ (j : Fin 8) (s : Ω), matVec Q (U j) s = ∑ i : Fin 8, actionC i j * U i s) :
    False := by
  set core : Finset Ω := Finset.univ.filter (fun s : Ω => label s = 0)
  -- Step 1: Every competing core point `ξ_s = (U 1 s, U 2 s)` satisfies all five facet inequalities
  have hfacet_core : ∀ s ∈ core, ∀ l : Fin 5, 0 ≤ facetG l (U 1 s) (U 2 s) := by
    intro s hs l
    have hs0 : label s = 0 := (Finset.mem_filter.mp hs).2
    have hRHS : ∑ i : Fin 8, actionC i (Fin.natAdd 3 l) * U i s =
        facetG l (U 1 s) (U 2 s) := by
      rw [sum_fin8]
      have hUs0 : U 0 s = 1 := by rw [hU0 s, if_pos hs0]
      have hUsp : ∀ k : Fin 5, U (Fin.natAdd 3 k) s = 0 := fun k => by
        rw [hUp k s, if_neg (by rw [hs0]; exact (Fin.succ_ne_zero k).symm)]
      have h3 : U 3 s = 0 := hUsp 0
      have h4 : U 4 s = 0 := hUsp 1
      have h5 : U 5 s = 0 := hUsp 2
      have h6 : U 6 s = 0 := hUsp 3
      have h7 : U 7 s = 0 := hUsp 4
      have hnat : ∀ l' : Fin 5, Fin.natAdd 3 l' = match l' with
          | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 := fun l' => by fin_cases l' <;> decide
      rw [hUs0, h3, h4, h5, h6, h7, hnat l]
      fin_cases l <;>
        dsimp only [actionC, facetG, facetB, facetMx, facetMy] <;> ring
    have hact := hintertwine (Fin.natAdd 3 l) s
    rw [← hRHS, ← hact]
    unfold matVec
    refine Finset.sum_nonneg fun t _ => ?_
    rw [hUp l t]
    split_ifs with ht
    · have hst : s ≠ t := by
        intro h; subst h; rw [hs0] at ht; exact Fin.succ_ne_zero l ht.symm
      rw [mul_one]
      exact hQ.1 s t hst
    · rw [mul_zero]
  -- Step 2: Unit-disk bound and saturation from the reflected Gram metric
  have hdisk : ∀ s ∈ core, U 1 s ^ 2 + U 2 s ^ 2 ≤ 1 := fun s hs =>
    (polygon_unit_disk_and_vertices (hfacet_core s hs)).1
  have hcore_sum_eq : ∀ f : Ω → ℝ, (∀ s : Ω, label s ≠ 0 → f s = 0) →
      ∑ s : Ω, f s = ∑ s ∈ core, f s := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ core)]
    intro s _ hs
    exact hf s (by intro h; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩))
  have hm0 : ∑ s ∈ core, π s = 1 / 2 := by
    have h := hisom 0 0
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 0 s * U 0 s)
      (fun s hs => by rw [hU0 s, if_neg hs]; ring)] at h
    have heq : ∑ s ∈ core, π s * U 0 s * U 0 s = ∑ s ∈ core, π s :=
      Finset.sum_congr rfl fun s hs => by rw [hU0 s, if_pos (Finset.mem_filter.mp hs).2]; ring
    rw [heq] at h
    exact h
  have hm1 : ∑ s ∈ core, π s * U 1 s = 0 := by
    have h := hisom 0 1
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 0 s * U 1 s)
      (fun s hs => by rw [hU0 s, if_neg hs]; ring)] at h
    have heq : ∑ s ∈ core, π s * U 0 s * U 1 s = ∑ s ∈ core, π s * U 1 s :=
      Finset.sum_congr rfl fun s hs => by rw [hU0 s, if_pos (Finset.mem_filter.mp hs).2]; ring
    rw [heq] at h
    exact h
  have hm2 : ∑ s ∈ core, π s * U 2 s = 0 := by
    have h := hisom 0 2
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 0 s * U 2 s)
      (fun s hs => by rw [hU0 s, if_neg hs]; ring)] at h
    have heq : ∑ s ∈ core, π s * U 0 s * U 2 s = ∑ s ∈ core, π s * U 2 s :=
      Finset.sum_congr rfl fun s hs => by rw [hU0 s, if_pos (Finset.mem_filter.mp hs).2]; ring
    rw [heq] at h
    exact h
  have hm11 : ∑ s ∈ core, π s * U 1 s ^ 2 = 17 / 70 := by
    have h := hisom 1 1
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 1 s * U 1 s)
      (fun s hs => by rw [(hU_core s hs).1]; ring)] at h
    have heq : ∑ s ∈ core, π s * U 1 s * U 1 s = ∑ s ∈ core, π s * U 1 s ^ 2 :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [heq] at h
    exact h
  have hm12 : ∑ s ∈ core, π s * U 1 s * U 2 s = 0 := by
    have h := hisom 1 2
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 1 s * U 2 s)
      (fun s hs => by rw [(hU_core s hs).1]; ring)] at h
    exact h
  have hm22 : ∑ s ∈ core, π s * U 2 s ^ 2 = 18 / 70 := by
    have h := hisom 2 2
    unfold piInner at h
    rw [hcore_sum_eq (fun s => π s * U 2 s * U 2 s)
      (fun s hs => by rw [(hU_core s hs).2]; ring)] at h
    have heq : ∑ s ∈ core, π s * U 2 s * U 2 s = ∑ s ∈ core, π s * U 2 s ^ 2 :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [heq] at h
    exact h
  have hsat_sum : ∑ s ∈ core, π s * (1 - (U 1 s ^ 2 + U 2 s ^ 2)) = 0 := by
    have h1 : ∑ s ∈ core, π s * (1 - (U 1 s ^ 2 + U 2 s ^ 2)) =
        (∑ s ∈ core, π s) - (∑ s ∈ core, π s * U 1 s ^ 2) - (∑ s ∈ core, π s * U 2 s ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, hm0, hm11, hm22]
    norm_num
  have hsat : ∀ s ∈ core, U 1 s ^ 2 + U 2 s ^ 2 = 1 := by
    intro s hs
    have hnn : ∀ s' ∈ core, 0 ≤ π s' * (1 - (U 1 s' ^ 2 + U 2 s' ^ 2)) := fun s' hs' =>
      mul_nonneg (le_of_lt (hπ_pos s')) (sub_nonneg.mpr (hdisk s' hs'))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsat_sum s hs
    rcases mul_eq_zero.mp hz with hπz | hsub
    · linarith [hπ_pos s]
    · linarith
  -- Step 3: Assign each core state to its exact pentagon vertex
  have hexists_vtx : ∀ s : Ω, ∃ i : Fin 5, s ∈ core → U 1 s = vertexX i ∧ U 2 s = vertexY i := by
    intro s
    by_cases hs : s ∈ core
    · rcases (polygon_unit_disk_and_vertices (hfacet_core s hs)).2.mp (hsat s hs) with ⟨i, hix, hiy⟩
      exact ⟨i, fun _ => ⟨hix, hiy⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  let vtx : Ω → Fin 5 := fun s => Classical.choose (hexists_vtx s)
  have hvtx_eq : ∀ s ∈ core, U 1 s = vertexX (vtx s) ∧ U 2 s = vertexY (vtx s) := fun s hs =>
    Classical.choose_spec (hexists_vtx s) hs
  -- Step 4: Recover vertex weights `ωhat i = ω i`
  let fiber : Fin 5 → Finset Ω := fun i => core.filter (fun s => vtx s = i)
  let ωhat : Fin 5 → ℝ := fun i => ∑ s ∈ fiber i, 2 * π s
  have hfiber_sum : ∀ f : Ω → ℝ, ∑ i : Fin 5, ∑ s ∈ fiber i, f s = ∑ s ∈ core, f s := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
  have hωhat_eq : ∀ i : Fin 5, ωhat i = omega i := by
    refine unique_vertex_weights ωhat ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 : ∑ i : Fin 5, ωhat i = ∑ s ∈ core, 2 * π s := hfiber_sum (fun s => 2 * π s)
      rw [h1, ← Finset.mul_sum, hm0]; norm_num
    · have h1 : ∑ i : Fin 5, ωhat i * vertexX i = ∑ s ∈ core, 2 * π s * U 1 s := by
        calc ∑ i : Fin 5, ωhat i * vertexX i
            = ∑ i : Fin 5, ∑ s ∈ fiber i, 2 * π s * U 1 s := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [ωhat]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsc : s ∈ core := (Finset.mem_filter.mp hs).1
                have hsv : vtx s = i := (Finset.mem_filter.mp hs).2
                rw [(hvtx_eq s hsc).1, hsv]
          _ = ∑ s ∈ core, 2 * π s * U 1 s := hfiber_sum _
      rw [h1]
      have h2 : ∑ s ∈ core, 2 * π s * U 1 s = 2 * ∑ s ∈ core, π s * U 1 s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, hm1]; norm_num
    · have h1 : ∑ i : Fin 5, ωhat i * vertexY i = ∑ s ∈ core, 2 * π s * U 2 s := by
        calc ∑ i : Fin 5, ωhat i * vertexY i
            = ∑ i : Fin 5, ∑ s ∈ fiber i, 2 * π s * U 2 s := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [ωhat]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsc : s ∈ core := (Finset.mem_filter.mp hs).1
                have hsv : vtx s = i := (Finset.mem_filter.mp hs).2
                rw [(hvtx_eq s hsc).2, hsv]
          _ = ∑ s ∈ core, 2 * π s * U 2 s := hfiber_sum _
      rw [h1]
      have h2 : ∑ s ∈ core, 2 * π s * U 2 s = 2 * ∑ s ∈ core, π s * U 2 s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, hm2]; norm_num
    · have h1 : ∑ i : Fin 5, ωhat i * vertexX i ^ 2 = ∑ s ∈ core, 2 * π s * U 1 s ^ 2 := by
        calc ∑ i : Fin 5, ωhat i * vertexX i ^ 2
            = ∑ i : Fin 5, ∑ s ∈ fiber i, 2 * π s * U 1 s ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [ωhat]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsc : s ∈ core := (Finset.mem_filter.mp hs).1
                have hsv : vtx s = i := (Finset.mem_filter.mp hs).2
                rw [(hvtx_eq s hsc).1, hsv]
          _ = ∑ s ∈ core, 2 * π s * U 1 s ^ 2 := hfiber_sum _
      rw [h1]
      have h2 : ∑ s ∈ core, 2 * π s * U 1 s ^ 2 = 2 * ∑ s ∈ core, π s * U 1 s ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, hm11]; norm_num
    · have h1 : ∑ i : Fin 5, ωhat i * vertexX i * vertexY i =
          ∑ s ∈ core, 2 * π s * U 1 s * U 2 s := by
        calc ∑ i : Fin 5, ωhat i * vertexX i * vertexY i
            = ∑ i : Fin 5, ∑ s ∈ fiber i, 2 * π s * U 1 s * U 2 s := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [ωhat]; rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsc : s ∈ core := (Finset.mem_filter.mp hs).1
                have hsv : vtx s = i := (Finset.mem_filter.mp hs).2
                rw [(hvtx_eq s hsc).1, (hvtx_eq s hsc).2, hsv]
          _ = ∑ s ∈ core, 2 * π s * U 1 s * U 2 s := hfiber_sum _
      rw [h1]
      have h2 : ∑ s ∈ core, 2 * π s * U 1 s * U 2 s = 2 * ∑ s ∈ core, π s * U 1 s * U 2 s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, hm12]; norm_num
    · have h1 : ∑ i : Fin 5, ωhat i * vertexY i ^ 2 = ∑ s ∈ core, 2 * π s * U 2 s ^ 2 := by
        calc ∑ i : Fin 5, ωhat i * vertexY i ^ 2
            = ∑ i : Fin 5, ∑ s ∈ fiber i, 2 * π s * U 2 s ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [ωhat]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsc : s ∈ core := (Finset.mem_filter.mp hs).1
                have hsv : vtx s = i := (Finset.mem_filter.mp hs).2
                rw [(hvtx_eq s hsc).2, hsv]
          _ = ∑ s ∈ core, 2 * π s * U 2 s ^ 2 := hfiber_sum _
      rw [h1]
      have h2 : ∑ s ∈ core, 2 * π s * U 2 s ^ 2 = 2 * ∑ s ∈ core, π s * U 2 s ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, hm22]; norm_num
  -- Step 5: Core-to-core drift identity at every core state `s ∈ core`
  have hcore_exit : ∀ s ∈ core, ∑ t ∈ core, Q s t = -lambdaConst := by
    intro s hs
    have hs0 : label s = 0 := (Finset.mem_filter.mp hs).2
    have hact0 := hintertwine 0 s
    have hLHS : matVec Q (U 0) s = ∑ t ∈ core, Q s t := by
      unfold matVec
      rw [hcore_sum_eq (fun t => Q s t * U 0 t) (fun t ht => by rw [hU0 t, if_neg ht, mul_zero])]
      exact Finset.sum_congr rfl fun t ht => by rw [hU0 t, if_pos (Finset.mem_filter.mp ht).2, mul_one]
    have hRHS : ∑ i : Fin 8, actionC i 0 * U i s = -lambdaConst := by
      rw [sum_fin8]
      have hUs0 : U 0 s = 1 := by rw [hU0 s, if_pos hs0]
      have hUsp : ∀ k : Fin 5, U (Fin.natAdd 3 k) s = 0 := fun k => by
        rw [hUp k s, if_neg (by rw [hs0]; exact (Fin.succ_ne_zero k).symm)]
      have h3 : U 3 s = 0 := hUsp 0
      have h4 : U 4 s = 0 := hUsp 1
      have h5 : U 5 s = 0 := hUsp 2
      have h6 : U 6 s = 0 := hUsp 3
      have h7 : U 7 s = 0 := hUsp 4
      rw [hUs0, h3, h4, h5, h6, h7]
      dsimp only [actionC, lambdaConst]
      ring
    rw [← hLHS, hact0, hRHS]
  have hcore_driftX : ∀ s ∈ core, ∑ t ∈ core, Q s t * (U 1 t - U 1 s) = -alphaRate * U 1 s := by
    intro s hs
    have hs0 : label s = 0 := (Finset.mem_filter.mp hs).2
    have hact1 := hintertwine 1 s
    have hLHS : matVec Q (U 1) s = ∑ t ∈ core, Q s t * U 1 t :=
      hcore_sum_eq (fun t => Q s t * U 1 t) (fun t ht => by rw [(hU_core t ht).1, mul_zero])
    have hRHS : ∑ i : Fin 8, actionC i 1 * U i s = -(lambdaConst + alphaRate) * U 1 s := by
      rw [sum_fin8]
      have hUsp : ∀ k : Fin 5, U (Fin.natAdd 3 k) s = 0 := fun k => by
        rw [hUp k s, if_neg (by rw [hs0]; exact (Fin.succ_ne_zero k).symm)]
      have h3 : U 3 s = 0 := hUsp 0
      have h4 : U 4 s = 0 := hUsp 1
      have h5 : U 5 s = 0 := hUsp 2
      have h6 : U 6 s = 0 := hUsp 3
      have h7 : U 7 s = 0 := hUsp 4
      rw [h3, h4, h5, h6, h7]
      dsimp only [actionC, lambdaConst, alphaRate]
      ring
    have hsplit : ∑ t ∈ core, Q s t * (U 1 t - U 1 s) =
        (∑ t ∈ core, Q s t * U 1 t) - (∑ t ∈ core, Q s t) * U 1 s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, ← hLHS, hact1, hRHS, hcore_exit s hs]
    ring
  have hcore_driftY : ∀ s ∈ core, ∑ t ∈ core, Q s t * (U 2 t - U 2 s) = -betaRate * U 2 s := by
    intro s hs
    have hs0 : label s = 0 := (Finset.mem_filter.mp hs).2
    have hact2 := hintertwine 2 s
    have hLHS : matVec Q (U 2) s = ∑ t ∈ core, Q s t * U 2 t :=
      hcore_sum_eq (fun t => Q s t * U 2 t) (fun t ht => by rw [(hU_core t ht).2, mul_zero])
    have hRHS : ∑ i : Fin 8, actionC i 2 * U i s = -(lambdaConst + betaRate) * U 2 s := by
      rw [sum_fin8]
      have hUsp : ∀ k : Fin 5, U (Fin.natAdd 3 k) s = 0 := fun k => by
        rw [hUp k s, if_neg (by rw [hs0]; exact (Fin.succ_ne_zero k).symm)]
      have h3 : U 3 s = 0 := hUsp 0
      have h4 : U 4 s = 0 := hUsp 1
      have h5 : U 5 s = 0 := hUsp 2
      have h6 : U 6 s = 0 := hUsp 3
      have h7 : U 7 s = 0 := hUsp 4
      rw [h3, h4, h5, h6, h7]
      dsimp only [actionC, lambdaConst, betaRate]
      ring
    have hsplit : ∑ t ∈ core, Q s t * (U 2 t - U 2 s) =
        (∑ t ∈ core, Q s t * U 2 t) - (∑ t ∈ core, Q s t) * U 2 s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, ← hLHS, hact2, hRHS, hcore_exit s hs]
    ring
  -- Step 6: Aggregate symmetric nonnegative conductances between vertex classes and contradict
  let C : Fin 5 → Fin 5 → ℝ := fun i j =>
    if i = j then 0 else ∑ s ∈ fiber i, ∑ t ∈ fiber j, 2 * π s * Q s t
  have hC_symm : ∀ i j : Fin 5, C i j = C j i := by
    intro i j
    dsimp only [C]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
    · rw [if_neg hij, if_neg (Ne.symm hij), Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      have := hdb s t
      linarith
  have hC_nonneg : ∀ i j : Fin 5, i ≠ j → 0 ≤ C i j := by
    intro i j hij
    dsimp only [C]
    rw [if_neg hij]
    refine Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t ht => ?_
    have hst : s ≠ t := by
      intro h; subst h
      have h1 := (Finset.mem_filter.mp hs).2
      have h2 := (Finset.mem_filter.mp ht).2
      exact hij (h1.symm.trans h2)
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hπ_pos s))) (hQ.1 s t hst)
  have haggX : ∀ i : Fin 5,
      ∑ j : Fin 5, C i j * (vertexX j - vertexX i) = omega i * (-alphaRate * vertexX i) := by
    intro i
    calc ∑ j : Fin 5, C i j * (vertexX j - vertexX i)
        = ∑ j : Fin 5, ∑ s ∈ fiber i, ∑ t ∈ fiber j, 2 * π s * Q s t * (U 1 t - U 1 s) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [C]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, zero_mul]
              symm
              refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
              have hsc := (Finset.mem_filter.mp hs).1
              have htc := (Finset.mem_filter.mp ht).1
              have hsv := (Finset.mem_filter.mp hs).2
              have htv := (Finset.mem_filter.mp ht).2
              rw [(hvtx_eq t htc).1, (hvtx_eq s hsc).1, htv, hsv, sub_self, mul_zero]
            · rw [if_neg hij, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hsc := (Finset.mem_filter.mp hs).1
              have htc := (Finset.mem_filter.mp ht).1
              have hsv := (Finset.mem_filter.mp hs).2
              have htv := (Finset.mem_filter.mp ht).2
              rw [(hvtx_eq t htc).1, (hvtx_eq s hsc).1, htv, hsv]
      _ = ∑ s ∈ fiber i, ∑ j : Fin 5, ∑ t ∈ fiber j, 2 * π s * Q s t * (U 1 t - U 1 s) :=
            Finset.sum_comm
      _ = ∑ s ∈ fiber i, ∑ t ∈ core, 2 * π s * Q s t * (U 1 t - U 1 s) :=
            Finset.sum_congr rfl fun s _ => hfiber_sum _
      _ = ∑ s ∈ fiber i, 2 * π s * (∑ t ∈ core, Q s t * (U 1 t - U 1 s)) :=
            Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ s ∈ fiber i, 2 * π s * (-alphaRate * vertexX i) :=
            Finset.sum_congr rfl fun s hs => by
              have hsc := (Finset.mem_filter.mp hs).1
              have hsv := (Finset.mem_filter.mp hs).2
              rw [hcore_driftX s hsc, (hvtx_eq s hsc).1, hsv]
      _ = omega i * (-alphaRate * vertexX i) := by
            rw [← Finset.sum_mul, ← hωhat_eq i]
  have haggY : ∀ i : Fin 5,
      ∑ j : Fin 5, C i j * (vertexY j - vertexY i) = omega i * (-betaRate * vertexY i) := by
    intro i
    calc ∑ j : Fin 5, C i j * (vertexY j - vertexY i)
        = ∑ j : Fin 5, ∑ s ∈ fiber i, ∑ t ∈ fiber j, 2 * π s * Q s t * (U 2 t - U 2 s) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [C]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, zero_mul]
              symm
              refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
              have hsc := (Finset.mem_filter.mp hs).1
              have htc := (Finset.mem_filter.mp ht).1
              have hsv := (Finset.mem_filter.mp hs).2
              have htv := (Finset.mem_filter.mp ht).2
              rw [(hvtx_eq t htc).2, (hvtx_eq s hsc).2, htv, hsv, sub_self, mul_zero]
            · rw [if_neg hij, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hsc := (Finset.mem_filter.mp hs).1
              have htc := (Finset.mem_filter.mp ht).1
              have hsv := (Finset.mem_filter.mp hs).2
              have htv := (Finset.mem_filter.mp ht).2
              rw [(hvtx_eq t htc).2, (hvtx_eq s hsc).2, htv, hsv]
      _ = ∑ s ∈ fiber i, ∑ j : Fin 5, ∑ t ∈ fiber j, 2 * π s * Q s t * (U 2 t - U 2 s) :=
            Finset.sum_comm
      _ = ∑ s ∈ fiber i, ∑ t ∈ core, 2 * π s * Q s t * (U 2 t - U 2 s) :=
            Finset.sum_congr rfl fun s _ => hfiber_sum _
      _ = ∑ s ∈ fiber i, 2 * π s * (∑ t ∈ core, Q s t * (U 2 t - U 2 s)) :=
            Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ s ∈ fiber i, 2 * π s * (-betaRate * vertexY i) :=
            Finset.sum_congr rfl fun s hs => by
              have hsc := (Finset.mem_filter.mp hs).1
              have hsv := (Finset.mem_filter.mp hs).2
              rw [hcore_driftY s hsc, (hvtx_eq s hsc).2, hsv]
      _ = omega i * (-betaRate * vertexY i) := by
            rw [← Finset.sum_mul, ← hωhat_eq i]
  exact no_symmetric_conductances C hC_symm hC_nonneg haggX haggY

end NoFiniteEquilibriumRealization

end

end CompletePositivityRealizations
