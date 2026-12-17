import CompletePositivityRealizations.Basic
import Mathlib.Tactic.FinCases

/-!
# Low-rank equilibrium realization (Theorem 3.1 / Appendix A)

Formalizes the finite-dimensional geometric and algebraic core of Theorem 3.1
(`thm:rank`, Appendix A.4--A.5):
- Dual-cone endpoint inequalities (`dual_cone_endpoints`).
- Two-dimensional endpoint rotation and Metzler sign identity (`rotation_orthonormal_and_metzler`,
  eq. `eq:rotation-rate`).
- Symmetric Metzler to detailed-balance generator construction (`metzler_to_db_generator`,
  eq. `eq:rank-generator`).
- Full block-orthogonal realization at reflected rank `r = d + 1`
  (`low_rank_d_plus_one_realization`).
- The four-state nonrenewal rank-four example (`nonrenewal_rank4_example`, Appendix A.5).
-/

namespace CompletePositivityRealizations

open scoped BigOperators

/-- Projective drift `F(y) = γ + (δ - α) y - γ y^2` of a 2×2 symmetric block
`[[α, γ], [γ, δ]]` (Appendix A.4). -/
def projectiveDrift (α γ δ y : ℝ) : ℝ :=
  γ + (δ - α) * y - γ * y ^ 2

/-- Dual-cone slice endpoints `L = -1 / h`, `U = -1 / l` from an acute primal slice `[l, h]`
satisfying `l < 0 < h` and `1 + l * h ≥ 0` (Appendix A.4). -/
theorem dual_cone_endpoints {l h : ℝ} (hl : l < 0) (hh : 0 < h) (hacute : 0 ≤ 1 + l * h) :
    let L := -1 / h
    let U := -1 / l
    L < 0 ∧ 0 < U ∧ 1 ≤ -(L * U) ∧ L ≤ -1 / U ∧ -1 / U ≤ U := by
  intro L U
  have hL : L < 0 := by
    dsimp only [L]
    exact div_neg_of_neg_of_pos (by norm_num) hh
  have hU : 0 < U := by
    dsimp only [U]
    exact div_pos_of_neg_of_neg (by norm_num) hl
  have hl_ne : l ≠ 0 := ne_of_lt hl
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hLU : 1 ≤ -(L * U) := by
    have hmul : -(L * U) = 1 / (-(l * h)) := by
      dsimp only [L, U]
      have hden : -(l * h) ≠ 0 := by nlinarith
      rw [eq_div_iff hden]
      have hhl : h * l ≠ 0 := mul_ne_zero hh_ne hl_ne
      have hlh : (-1 / h * (-1 / l)) * (l * h) = 1 := by
        rw [div_mul_div_comm]
        calc (-1 * -1) / (h * l) * (l * h) = 1 / (h * l) * (h * l) := by ring
          _ = 1 := div_mul_cancel₀ 1 hhl
      linarith
    rw [hmul]
    have hpos : 0 < -(l * h) := by nlinarith
    rw [le_div_iff₀ hpos]
    linarith
  have hinvU : -1 / U = l := by
    dsimp only [U]
    have hUne : -1 / l ≠ 0 := ne_of_gt hU
    rw [div_eq_iff hUne]
    have : l * (-1 / l) = -1 := by
      rw [mul_div_assoc', mul_neg_one, neg_div, div_self hl_ne]
    linarith
  have hL_le : L ≤ -1 / U := by
    rw [hinvU]
    dsimp only [L]
    rw [div_le_iff₀ hh]
    linarith
  have hinvU_le : -1 / U ≤ U := by
    rw [hinvU]
    linarith
  exact ⟨hL, hU, hLU, hL_le, hinvU_le⟩

/-- Two-dimensional orthogonal rotation `j_- = (U, -1)/k`, `j_+ = (1, U)/k` (`k = √(1 + U^2)`)
turns a dual-cone-invariant 2×2 symmetric block into one with nonnegative off-diagonal entry
(eq. `eq:rotation-rate`). -/
theorem rotation_orthonormal_and_metzler {α γ δ U : ℝ}
    (hFU : projectiveDrift α γ δ U ≤ 0) :
    let k := Real.sqrt (1 + U ^ 2)
    let jM1 := U / k
    let jM2 := -1 / k
    let jP1 := 1 / k
    let jP2 := U / k
    jM1 ^ 2 + jM2 ^ 2 = 1 ∧
    jP1 ^ 2 + jP2 ^ 2 = 1 ∧
    jM1 * jP1 + jM2 * jP2 = 0 ∧
    jM1 * (α * jP1 + γ * jP2) + jM2 * (γ * jP1 + δ * jP2) =
      -projectiveDrift α γ δ U / (1 + U ^ 2) ∧
    0 ≤ jM1 * (α * jP1 + γ * jP2) + jM2 * (γ * jP1 + δ * jP2) := by
  intro k jM1 jM2 jP1 jP2
  have hden_pos : 0 < 1 + U ^ 2 := by positivity
  have hden_ne : 1 + U ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hk_sq : k ^ 2 = 1 + U ^ 2 := Real.sq_sqrt (le_of_lt hden_pos)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hden_pos
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hnormM : jM1 ^ 2 + jM2 ^ 2 = 1 := by
    dsimp only [jM1, jM2]
    rw [div_pow, div_pow, ← add_div, hk_sq]
    rw [div_eq_iff hden_ne]
    ring
  have hnormP : jP1 ^ 2 + jP2 ^ 2 = 1 := by
    dsimp only [jP1, jP2]
    rw [div_pow, div_pow, ← add_div, hk_sq]
    rw [div_eq_iff hden_ne]
    ring
  have horth : jM1 * jP1 + jM2 * jP2 = 0 := by
    dsimp only [jM1, jM2, jP1, jP2]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    have hnum : U * 1 + -1 * U = 0 := by ring
    rw [hnum, zero_div]
  have hrate :
      jM1 * (α * jP1 + γ * jP2) + jM2 * (γ * jP1 + δ * jP2) =
        -projectiveDrift α γ δ U / (1 + U ^ 2) := by
    dsimp only [jM1, jM2, jP1, jP2, projectiveDrift]
    have hkk : k * k = 1 + U ^ 2 := by
      rw [← sq, hk_sq]
    have hlhs :
        U / k * (α * (1 / k) + γ * (U / k)) + -1 / k * (γ * (1 / k) + δ * (U / k)) =
          (U * (α - δ) + γ * (U ^ 2 - 1)) / (k * k) := by
      rw [eq_div_iff (mul_ne_zero hk_ne hk_ne)]
      have h1 : ∀ a b : ℝ, a / k * (b / k) * (k * k) = a * b := fun a b => by
        rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hk_ne hk_ne)]
      calc (U / k * (α * (1 / k) + γ * (U / k)) + -1 / k * (γ * (1 / k) + δ * (U / k))) * (k * k)
          = α * (U / k * (1 / k) * (k * k)) + γ * (U / k * (U / k) * (k * k))
            + γ * (-1 / k * (1 / k) * (k * k)) + δ * (-1 / k * (U / k) * (k * k)) := by ring
        _ = α * (U * 1) + γ * (U * U) + γ * (-1 * 1) + δ * (-1 * U) := by
            rw [h1 U 1, h1 U U, h1 (-1) 1, h1 (-1) U]
        _ = U * (α - δ) + γ * (U ^ 2 - 1) := by ring
    rw [hlhs, hkk]
    congr 1
    ring
  have hnonneg : 0 ≤ jM1 * (α * jP1 + γ * jP2) + jM2 * (γ * jP1 + δ * jP2) := by
    rw [hrate]
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  exact ⟨hnormM, hnormP, horth, hrate, hnonneg⟩

/-- From any symmetric Metzler matrix `B` with a strictly positive unit null vector `w`,
the similarity `Q = D_w⁻¹ B D_w` and stationary weights `π_i = w_i^2` define a conservative
detailed-balance CTMC generator with exact intertwining and isometry (eq. `eq:rank-generator`). -/
theorem metzler_to_db_generator {r : ℕ} {B : Fin r → Fin r → ℝ} {w : Fin r → ℝ}
    (hB_symm : IsSymmetric B) (hB_off : ∀ i j, i ≠ j → 0 ≤ B i j)
    (hw_pos : ∀ i, 0 < w i) (hw_norm : ∑ i : Fin r, w i ^ 2 = 1)
    (hBw : ∀ i, ∑ j : Fin r, B i j * w j = 0) :
    let Q : Fin r → Fin r → ℝ := fun i j => (w i)⁻¹ * B i j * w j
    let π : Fin r → ℝ := fun i => w i ^ 2
    IsRowGenerator Q ∧
    IsStationary Q π ∧
    IsDetailedBalance Q π ∧
    (∀ x : Fin r → ℝ, ∀ i : Fin r,
      matVec Q (fun j => (w j)⁻¹ * x j) i = (w i)⁻¹ * ∑ j : Fin r, B i j * x j) ∧
    (∀ x y : Fin r → ℝ,
      piInner π (fun i => (w i)⁻¹ * x i) (fun i => (w i)⁻¹ * y i) = ∑ i : Fin r, x i * y i) ∧
    ((∀ x : Fin r → ℝ, (∀ i, ∑ j : Fin r, B i j * x j = 0) → ∃ c : ℝ, ∀ i, x i = c * w i) →
      ∀ f : Fin r → ℝ, (∀ i, matVec Q f i = 0) → ∃ c : ℝ, ∀ i, f i = c) := by
  intro Q π
  have hQ_gen : IsRowGenerator Q := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · dsimp only [Q]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (hw_pos i))) (hB_off i j hij))
        (le_of_lt (hw_pos j))
    · dsimp only [Q]
      calc ∑ j : Fin r, (w i)⁻¹ * B i j * w j
          = (w i)⁻¹ * ∑ j : Fin r, B i j * w j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (w i)⁻¹ * 0 := by rw [hBw i]
        _ = 0 := mul_zero _
  have hdb : IsDetailedBalance Q π := by
    intro i j
    dsimp only [Q, π]
    have hi : w i ≠ 0 := ne_of_gt (hw_pos i)
    have hj : w j ≠ 0 := ne_of_gt (hw_pos j)
    have hli : w i ^ 2 * ((w i)⁻¹ * B i j * w j) = w i * B i j * w j := by
      calc w i ^ 2 * ((w i)⁻¹ * B i j * w j)
          = (w i * (w i * (w i)⁻¹)) * B i j * w j := by ring
        _ = (w i * 1) * B i j * w j := by rw [mul_inv_cancel₀ hi]
        _ = w i * B i j * w j := by ring
    have hrj : w j ^ 2 * ((w j)⁻¹ * B j i * w i) = w j * B j i * w i := by
      calc w j ^ 2 * ((w j)⁻¹ * B j i * w i)
          = (w j * (w j * (w j)⁻¹)) * B j i * w i := by ring
        _ = (w j * 1) * B j i * w i := by rw [mul_inv_cancel₀ hj]
        _ = w j * B j i * w i := by ring
    rw [hli, hrj, hB_symm i j]
    ring
  have hstat : IsStationary Q π :=
    isStationary_of_db hQ_gen hdb (fun i => sq_nonneg (w i)) hw_norm
  have hintertwine : ∀ x : Fin r → ℝ, ∀ i : Fin r,
      matVec Q (fun j => (w j)⁻¹ * x j) i = (w i)⁻¹ * ∑ j : Fin r, B i j * x j := by
    intro x i
    unfold matVec
    dsimp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : w j ≠ 0 := ne_of_gt (hw_pos j)
    calc (w i)⁻¹ * B i j * w j * ((w j)⁻¹ * x j)
        = (w i)⁻¹ * B i j * (w j * (w j)⁻¹) * x j := by ring
      _ = (w i)⁻¹ * B i j * 1 * x j := by rw [mul_inv_cancel₀ hj]
      _ = (w i)⁻¹ * (B i j * x j) := by ring
  have hisom : ∀ x y : Fin r → ℝ,
      piInner π (fun i => (w i)⁻¹ * x i) (fun i => (w i)⁻¹ * y i) = ∑ i : Fin r, x i * y i := by
    intro x y
    unfold piInner
    dsimp only [π]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : w i ≠ 0 := ne_of_gt (hw_pos i)
    calc w i ^ 2 * ((w i)⁻¹ * x i) * ((w i)⁻¹ * y i)
        = (w i * (w i)⁻¹) * (w i * (w i)⁻¹) * (x i * y i) := by ring
      _ = 1 * 1 * (x i * y i) := by rw [mul_inv_cancel₀ hi]
      _ = x i * y i := by ring
  have hker :
      (∀ x : Fin r → ℝ, (∀ i, ∑ j : Fin r, B i j * x j = 0) → ∃ c : ℝ, ∀ i, x i = c * w i) →
        ∀ f : Fin r → ℝ, (∀ i, matVec Q f i = 0) → ∃ c : ℝ, ∀ i, f i = c := by
    intro hBker f hf
    let x : Fin r → ℝ := fun j => w j * f j
    have hBx : ∀ i, ∑ j : Fin r, B i j * x j = 0 := by
      intro i
      have hi : w i ≠ 0 := ne_of_gt (hw_pos i)
      have h1 : (w i)⁻¹ * ∑ j : Fin r, B i j * x j = matVec Q f i := by
        have hfx : ∀ j, (w j)⁻¹ * x j = f j := fun j => by
          dsimp only [x]
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hw_pos j)), one_mul]
        have h2 := hintertwine x i
        have hfun : (fun j => (w j)⁻¹ * x j) = f := funext hfx
        rw [hfun] at h2
        exact h2.symm
      rw [hf i] at h1
      rcases mul_eq_zero.mp h1 with hinv | hsum
      · exfalso
        exact inv_ne_zero hi hinv
      · exact hsum
    rcases hBker x hBx with ⟨c, hc⟩
    refine ⟨c, fun i => ?_⟩
    have hci : w i * f i = c * w i := hc i
    have hi : w i ≠ 0 := ne_of_gt (hw_pos i)
    have hmul : w i * f i = w i * c := by linarith
    exact mul_left_cancel₀ hi hmul
  exact ⟨hQ_gen, hstat, hdb, hintertwine, hisom, hker⟩

/-- Block-orthogonal rotation matrix `J` on `Fin (m + 2)` rotating the two-dimensional label-0
block `(0, 1)` by `(j_-, j_+)` with parameter `U` and acting as identity on the `m`
one-dimensional label blocks `2, ..., m + 1` (Appendix A.4). -/
noncomputable def blockRotation {m : ℕ} (U : ℝ) : Fin (m + 2) → Fin (m + 2) → ℝ :=
  fun i j =>
    let k := Real.sqrt (1 + U ^ 2)
    if i.val = 0 ∧ j.val = 0 then U / k
    else if i.val = 0 ∧ j.val = 1 then -1 / k
    else if i.val = 1 ∧ j.val = 0 then 1 / k
    else if i.val = 1 ∧ j.val = 1 then U / k
    else if 2 ≤ i.val ∧ i = j then 1
    else 0

/-- Helper: splitting a sum over `Fin (m + 2)` into indices `0`, `1`, and the tail `Fin m`. -/
lemma sum_fin_add_two {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin (m + 2) → α) :
    ∑ i : Fin (m + 2), f i = f 0 + f 1 + ∑ k : Fin m, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change f 0 + (f 1 + ∑ k : Fin m, f k.succ.succ) = f 0 + f 1 + ∑ k : Fin m, f k.succ.succ
  rw [add_assoc]

/-- Action of `blockRotation U` on a vector `x : Fin (m + 2) → ℝ`. -/
lemma blockRotation_mulVec {m : ℕ} (U : ℝ) (x : Fin (m + 2) → ℝ) :
    let k := Real.sqrt (1 + U ^ 2)
    matVec (blockRotation U) x 0 = (U * x 0 - x 1) / k ∧
    matVec (blockRotation U) x 1 = (x 0 + U * x 1) / k ∧
    ∀ t : Fin m, matVec (blockRotation U) x t.succ.succ = x t.succ.succ := by
  intro k
  have hval0 : (0 : Fin (m + 2)).val = 0 := rfl
  have hval1 : (1 : Fin (m + 2)).val = 1 := by
    change 1 % (m + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hJ00 : blockRotation (m := m) U 0 0 = U / k := by
    unfold blockRotation
    exact if_pos ⟨hval0, hval0⟩
  have hJ01 : blockRotation (m := m) U 0 1 = -1 / k := by
    unfold blockRotation
    rw [if_neg (by rw [hval0, hval1]; omega), if_pos ⟨hval0, hval1⟩]
  have hJ10 : blockRotation (m := m) U 1 0 = 1 / k := by
    unfold blockRotation
    rw [if_neg (by rw [hval1, hval0]; omega), if_neg (by rw [hval1, hval0]; omega),
      if_pos ⟨hval1, hval0⟩]
  have hJ11 : blockRotation (m := m) U 1 1 = U / k := by
    unfold blockRotation
    rw [if_neg (by rw [hval1]; omega), if_neg (by rw [hval1]; omega),
      if_neg (by rw [hval1]; omega), if_pos ⟨hval1, hval1⟩]
  refine ⟨?_, ?_, ?_⟩
  · unfold matVec
    rw [sum_fin_add_two, hJ00, hJ01]
    have htail : ∑ t : Fin m, blockRotation U 0 t.succ.succ * x t.succ.succ = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht : 2 ≤ t.succ.succ.val := by simp only [Fin.val_succ]; omega
      have hJ : blockRotation U 0 t.succ.succ = 0 := by
        unfold blockRotation
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by rw [hval0]; omega)]
      rw [hJ, zero_mul]
    rw [htail, add_zero]
    ring
  · unfold matVec
    rw [sum_fin_add_two, hJ10, hJ11]
    have htail : ∑ t : Fin m, blockRotation U 1 t.succ.succ * x t.succ.succ = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht : 2 ≤ t.succ.succ.val := by simp only [Fin.val_succ]; omega
      have hJ : blockRotation U 1 t.succ.succ = 0 := by
        unfold blockRotation
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by rw [hval1]; omega)]
      rw [hJ, zero_mul]
    rw [htail, add_zero]
    ring
  · intro t
    unfold matVec
    rw [sum_fin_add_two]
    have ht2 : 2 ≤ t.succ.succ.val := by simp only [Fin.val_succ]; omega
    have h0 : blockRotation U t.succ.succ 0 = 0 := by
      have hne : t.succ.succ ≠ 0 := by intro h; have := congrArg Fin.val h; rw [hval0] at this; omega
      unfold blockRotation
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by intro h; exact hne h.2)]
    have h1 : blockRotation U t.succ.succ 1 = 0 := by
      have hne : t.succ.succ ≠ 1 := by intro h; have := congrArg Fin.val h; rw [hval1] at this; omega
      unfold blockRotation
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by intro h; exact hne h.2)]
    rw [h0, h1, zero_mul, zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_single t]
    · have hJtt : blockRotation U t.succ.succ t.succ.succ = 1 := by
        unfold blockRotation
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨ht2, rfl⟩]
      rw [hJtt, one_mul]
    · intro s _ hst
      have hne : t.succ.succ ≠ s.succ.succ := by
        intro h
        exact hst (Fin.succ_injective _ (Fin.succ_injective _ h)).symm
      have hJts : blockRotation U t.succ.succ s.succ.succ = 0 := by
        unfold blockRotation
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by intro h; exact hne h.2)]
      rw [hJts, zero_mul]
    · intro h
      exact (h (Finset.mem_univ t)).elim

/-- Algebraic core of Theorem 3.1 (`thm:rank`) at reflected rank `r = d + 1` (`d = m + 1`,
`r = m + 2`): rotating the unique 2D label space `(0, 1)` by `blockRotation U` produces a
symmetric Metzler matrix `B = J A J^T` with strictly positive null vector `w = J v`, yielding
an exact `r`-state detailed-balance generator `Q = D_w⁻¹ B D_w` preserving every label space,
generator action, and stationary inner product (Appendix A.4). -/
theorem low_rank_d_plus_one_realization {m : ℕ}
    {A : Fin (m + 2) → Fin (m + 2) → ℝ} {v : Fin (m + 2) → ℝ} {L U : ℝ}
    (hA_symm : IsSymmetric A)
    (hv_norm : ∑ i : Fin (m + 2), v i ^ 2 = 1)
    (hv0 : 0 < v 0) (hv1 : v 1 = 0) (hvt : ∀ t : Fin m, 0 < v t.succ.succ)
    (hAv : ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j * v j = 0)
    (hU : 0 < U) (hL_le : L ≤ -1 / U) (hinvU_le : -1 / U ≤ U)
    (hFU : projectiveDrift (A 0 0) (A 0 1) (A 1 1) U ≤ 0)
    (hcross_2d : ∀ t : Fin m, ∀ y : ℝ, L ≤ y → y ≤ U →
      0 ≤ A 0 t.succ.succ + y * A 1 t.succ.succ)
    (hcross_1d : ∀ s t : Fin m, s ≠ t → 0 ≤ A s.succ.succ t.succ.succ) :
    let J := blockRotation U
    let B : Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun i j => ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), J i a * A a b * J j b
    let w : Fin (m + 2) → ℝ := matVec J v
    let Q : Fin (m + 2) → Fin (m + 2) → ℝ := fun i j => (w i)⁻¹ * B i j * w j
    let π : Fin (m + 2) → ℝ := fun i => w i ^ 2
    (∀ i, 0 < w i) ∧
    IsSymmetric B ∧
    (∀ i j, i ≠ j → 0 ≤ B i j) ∧
    IsRowGenerator Q ∧
    IsStationary Q π ∧
    IsDetailedBalance Q π ∧
    (∀ x : Fin (m + 2) → ℝ, ∀ i : Fin (m + 2),
      matVec Q (fun j => (w j)⁻¹ * matVec J x j) i = (w i)⁻¹ * matVec J (matVec A x) i) ∧
    (∀ x y : Fin (m + 2) → ℝ,
      piInner π (fun i => (w i)⁻¹ * matVec J x i) (fun i => (w i)⁻¹ * matVec J y i) =
        ∑ i : Fin (m + 2), x i * y i) := by
  intro J B w Q π
  have hk_pos : 0 < Real.sqrt (1 + U ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hk_sq : Real.sqrt (1 + U ^ 2) ^ 2 = 1 + U ^ 2 := Real.sq_sqrt (by positivity)
  have hw_vals := blockRotation_mulVec U v
  have hw0 : w 0 = U * v 0 / Real.sqrt (1 + U ^ 2) := by
    dsimp only [w]
    rw [hw_vals.1, hv1, sub_zero]
  have hw1 : w 1 = v 0 / Real.sqrt (1 + U ^ 2) := by
    dsimp only [w]
    rw [hw_vals.2.1, hv1, mul_zero, add_zero]
  have hwt : ∀ t : Fin m, w t.succ.succ = v t.succ.succ := hw_vals.2.2
  have hfin1 : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 := by
    apply Fin.ext
    change 0 + 1 = 1 % (m + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  have hw_pos : ∀ i : Fin (m + 2), 0 < w i := by
    intro i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun t => ?_) i') i
    · rw [hw0]; exact div_pos (mul_pos hU hv0) hk_pos
    · rw [hfin1, hw1]; exact div_pos hv0 hk_pos
    · rw [hwt t]; exact hvt t
  have hJ_isom : ∀ x y : Fin (m + 2) → ℝ,
      ∑ i : Fin (m + 2), matVec J x i * matVec J y i = ∑ i : Fin (m + 2), x i * y i := by
    intro x y
    have hx := blockRotation_mulVec U x
    have hy := blockRotation_mulVec U y
    rw [sum_fin_add_two, sum_fin_add_two]
    have htail : ∑ t : Fin m, matVec J x t.succ.succ * matVec J y t.succ.succ =
        ∑ t : Fin m, x t.succ.succ * y t.succ.succ :=
      Finset.sum_congr rfl fun t _ => by rw [hx.2.2 t, hy.2.2 t]
    rw [htail, hx.1, hx.2.1, hy.1, hy.2.1]
    have h2d : (U * x 0 - x 1) / Real.sqrt (1 + U ^ 2) * ((U * y 0 - y 1) / Real.sqrt (1 + U ^ 2))
        + (x 0 + U * x 1) / Real.sqrt (1 + U ^ 2) * ((y 0 + U * y 1) / Real.sqrt (1 + U ^ 2)) =
        x 0 * y 0 + x 1 * y 1 := by
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← sq, hk_sq]
      rw [div_eq_iff (by positivity : 1 + U ^ 2 ≠ 0)]
      ring
    linarith
  have hw_norm : ∑ i : Fin (m + 2), w i ^ 2 = 1 := by
    have h1 : ∑ i : Fin (m + 2), w i ^ 2 = ∑ i : Fin (m + 2), w i * w i :=
      Finset.sum_congr rfl fun i _ => sq (w i)
    have h2 : ∑ i : Fin (m + 2), v i * v i = ∑ i : Fin (m + 2), v i ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq (v i)).symm
    rw [h1, hJ_isom v v, h2, hv_norm]
  have hB_symm : IsSymmetric B := by
    intro i j
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hA_symm a b]
    ring
  -- Key identity: `∑ j, B i j * (J x)_j = (J (A x))_i`
  have hB_mulVec : ∀ x : Fin (m + 2) → ℝ, ∀ i : Fin (m + 2),
      ∑ j : Fin (m + 2), B i j * matVec J x j = matVec J (matVec A x) i := by
    intro x i
    have hJ_col : ∀ b : Fin (m + 2), ∑ j : Fin (m + 2), J j b * matVec J x j = x b := by
      intro b
      let eb : Fin (m + 2) → ℝ := fun a => if a = b then 1 else 0
      have hJeb : ∀ j : Fin (m + 2), matVec J eb j = J j b := by
        intro j
        unfold matVec
        rw [Finset.sum_eq_single b]
        · dsimp only [eb]; rw [if_pos rfl, mul_one]
        · intro a _ hab; dsimp only [eb]; rw [if_neg hab, mul_zero]
        · intro h; exact (h (Finset.mem_univ b)).elim
      have hsum : ∑ j : Fin (m + 2), J j b * matVec J x j =
          ∑ j : Fin (m + 2), matVec J eb j * matVec J x j :=
        Finset.sum_congr rfl fun j _ => by rw [hJeb j]
      rw [hsum, hJ_isom eb x]
      rw [Finset.sum_eq_single b]
      · dsimp only [eb]; rw [if_pos rfl, one_mul]
      · intro a _ hab; dsimp only [eb]; rw [if_neg hab, zero_mul]
      · intro h; exact (h (Finset.mem_univ b)).elim
    dsimp only [B]
    calc ∑ j : Fin (m + 2), (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), J i a * A a b * J j b) * matVec J x j
        = ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), J i a * A a b * (∑ j : Fin (m + 2), J j b * matVec J x j) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), J i a * A a b * x b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hJ_col b]
      _ = matVec J (matVec A x) i := by
            unfold matVec
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hBw : ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), B i j * w j = 0 := by
    intro i
    dsimp only [w]
    rw [hB_mulVec v i]
    unfold matVec
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hAv a, mul_zero]
  -- Helper evaluation of `B i j` by `matVec J`
  have hB_eval : ∀ i j : Fin (m + 2),
      B i j = ∑ a : Fin (m + 2), J i a * matVec J (fun b => A a b) j := by
    intro i j
    dsimp only [B]
    unfold matVec
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hB_eval2 : ∀ i j : Fin (m + 2),
      B i j = matVec J (fun a => matVec J (fun b => A a b) j) i := by
    intro i j
    rw [hB_eval i j]
    rfl
  have hB01 : 0 ≤ B 0 1 := by
    rw [hB_eval2 0 1]
    have houter := (blockRotation_mulVec U (fun a => matVec J (fun b => A a b) 1)).1
    have hinner0 := (blockRotation_mulVec U (fun b => A 0 b)).2.1
    have hinner1 := (blockRotation_mulVec U (fun b => A 1 b)).2.1
    rw [houter, hinner0, hinner1, hA_symm 1 0]
    have hrot := (rotation_orthonormal_and_metzler hFU).2.2.2.2
    have hEq : (U * ((A 0 0 + U * A 0 1) / Real.sqrt (1 + U ^ 2))
        - (A 0 1 + U * A 1 1) / Real.sqrt (1 + U ^ 2)) / Real.sqrt (1 + U ^ 2) =
        U / Real.sqrt (1 + U ^ 2) * (A 0 0 * (1 / Real.sqrt (1 + U ^ 2))
          + A 0 1 * (U / Real.sqrt (1 + U ^ 2)))
        + -1 / Real.sqrt (1 + U ^ 2) * (A 0 1 * (1 / Real.sqrt (1 + U ^ 2))
          + A 1 1 * (U / Real.sqrt (1 + U ^ 2))) := by
      ring
    rw [hEq]
    exact hrot
  have hB0t : ∀ t : Fin m, 0 ≤ B 0 t.succ.succ := by
    intro t
    rw [hB_eval2 0 t.succ.succ]
    rw [(blockRotation_mulVec U (fun a => matVec J (fun b => A a b) t.succ.succ)).1]
    rw [(blockRotation_mulVec U (fun b => A 0 b)).2.2 t]
    rw [(blockRotation_mulVec U (fun b => A 1 b)).2.2 t]
    have hcone := hcross_2d t (-1 / U) hL_le hinvU_le
    have hmul : 0 ≤ U * (A 0 t.succ.succ + (-1 / U) * A 1 t.succ.succ) :=
      mul_nonneg (le_of_lt hU) hcone
    have hsimp : U * (A 0 t.succ.succ + (-1 / U) * A 1 t.succ.succ) =
        U * A 0 t.succ.succ - A 1 t.succ.succ := by
      have hU_ne : U ≠ 0 := ne_of_gt hU
      calc U * (A 0 t.succ.succ + (-1 / U) * A 1 t.succ.succ)
          = U * A 0 t.succ.succ + (U * (-1 / U)) * A 1 t.succ.succ := by ring
        _ = U * A 0 t.succ.succ + (-1) * A 1 t.succ.succ := by
            rw [mul_div_assoc', mul_neg_one, neg_div, div_self hU_ne]
        _ = U * A 0 t.succ.succ - A 1 t.succ.succ := by ring
    rw [hsimp] at hmul
    exact div_nonneg hmul (le_of_lt hk_pos)
  have hB1t : ∀ t : Fin m, 0 ≤ B 1 t.succ.succ := by
    intro t
    rw [hB_eval2 1 t.succ.succ]
    rw [(blockRotation_mulVec U (fun a => matVec J (fun b => A a b) t.succ.succ)).2.1]
    rw [(blockRotation_mulVec U (fun b => A 0 b)).2.2 t]
    rw [(blockRotation_mulVec U (fun b => A 1 b)).2.2 t]
    have hcone := hcross_2d t U (le_trans hL_le hinvU_le) (le_refl U)
    exact div_nonneg hcone (le_of_lt hk_pos)
  have hBst : ∀ s t : Fin m, s ≠ t → 0 ≤ B s.succ.succ t.succ.succ := by
    intro s t hst
    rw [hB_eval2 s.succ.succ t.succ.succ]
    rw [(blockRotation_mulVec U (fun a => matVec J (fun b => A a b) t.succ.succ)).2.2 s]
    rw [(blockRotation_mulVec U (fun b => A s.succ.succ b)).2.2 t]
    exact hcross_1d s t hst
  have hB_off : ∀ i j : Fin (m + 2), i ≠ j → 0 ≤ B i j := by
    intro i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun s => ?_) i') i
    · intro j
      refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun t => ?_) j') j
      · intro hij; exact (hij rfl).elim
      · intro _; rw [hfin1]; exact hB01
      · intro _; exact hB0t t
    · intro j
      refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun t => ?_) j') j
      · intro _; rw [hfin1, hB_symm]; exact hB01
      · intro hij; exact (hij rfl).elim
      · intro _; rw [hfin1]; exact hB1t t
    · intro j
      refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun t => ?_) j') j
      · intro _; rw [hB_symm]; exact hB0t s
      · intro _; rw [hfin1, hB_symm]; exact hB1t s
      · intro hij
        apply hBst s t
        intro hst
        exact hij (by subst hst; rfl)
  have hmain := metzler_to_db_generator hB_symm hB_off hw_pos hw_norm hBw
  refine ⟨hw_pos, hB_symm, hB_off, hmain.1, hmain.2.1, hmain.2.2.1, ?_, ?_⟩
  · intro x i
    rw [hmain.2.2.2.1 (matVec J x) i, hB_mulVec x i]
  · intro x y
    rw [hmain.2.2.2.2.1 (matVec J x) (matVec J y), hJ_isom x y]

/-- Four-state nonrenewal rank-four example with labels `(a, a, b, c)` (Appendix A.5).
Verifies conservative detailed-balance structure, killed `a`-block exit probabilities `(2/3, 1/3)`,
and entrance-dependent next-exit probabilities `7/12 ≠ 5/12`. -/
def nonrenewalQ : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -5 | 0, 1 => 1  | 0, 2 => 3  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -5 | 1, 2 => 1  | 1, 3 => 3
  | 2, 0 => 3  | 2, 1 => 1  | 2, 2 => -6 | 2, 3 => 2
  | 3, 0 => 1  | 3, 1 => 3  | 3, 2 => 2  | 3, 3 => -6

theorem nonrenewal_rank4_example :
    let π : Fin 4 → ℝ := fun _ => 1 / 4
    IsRowGenerator nonrenewalQ ∧
    IsDetailedBalance nonrenewalQ π ∧
    IsStationary nonrenewalQ π ∧
    ((-5 : ℝ) * (2 / 3) + 1 * (1 / 3) = -3 ∧ (1 : ℝ) * (2 / 3) + (-5) * (1 / 3) = -1) ∧
    ((3 / 4 : ℝ) * (2 / 3) + (1 / 4) * (1 / 3) = 7 / 12) ∧
    ((1 / 4 : ℝ) * (2 / 3) + (3 / 4) * (1 / 3) = 5 / 12) ∧
    ((7 / 12 : ℝ) ≠ 5 / 12) := by
  intro π
  have hgen : IsRowGenerator nonrenewalQ := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (dsimp only [nonrenewalQ]; norm_num)
    · rw [sum_fin4]
      fin_cases i <;> dsimp only [nonrenewalQ] <;> norm_num
  have hdb : IsDetailedBalance nonrenewalQ π := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [nonrenewalQ, π]
  have hstat : IsStationary nonrenewalQ π :=
    isStationary_of_db hgen hdb (fun _ => by norm_num) (by rw [sum_fin4]; norm_num)
  refine ⟨hgen, hdb, hstat, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

end CompletePositivityRealizations
