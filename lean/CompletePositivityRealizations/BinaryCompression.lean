import CompletePositivityRealizations.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Minimal binary equilibrium compression (Theorem 3.2 / Appendix B)

Formalizes the complete proof of Theorem 3.2 (`thm:binary-compression`, Appendix B):
any finite irreducible detailed-balance CTMC with two nonempty instantaneous labels `a, b`
whose chronological invariant subspace `V = span{1_a, x, 1_b, y}` has profile `(2, 2)`
admits an exact irreducible four-state detailed-balance realization `(Q', π')` with two states
per label, preserving the stationary inner product, label masks, constant function, and
generator action on `V` (hence all continuous-time cylinder probabilities on the original clock).
-/

namespace CompletePositivityRealizations

open scoped BigOperators

/-- Bilinear cross-label rate kernel `H(x, y) = κ0 + κx x + κy y + κxy x y`
(eq. `eq:binary-kernel`). -/
def binaryKernel (κ0 κx κy κxy x y : ℝ) : ℝ :=
  κ0 + κx * x + κy * y + κxy * x * y

/-- Inner reciprocal interval inclusion `[-1/R, -1/L] ⊆ [L, R]` and `-L R ≥ 1` for a
mean-zero, unit-variance law supported on `[L, R]` with attained extrema
(eq. `eq:binary-inner-intervals`). -/
theorem inner_interval_subset {Ω : Type*} {s : Finset Ω}
    {μ f : Ω → ℝ} (hμ_pos : ∀ i ∈ s, 0 < μ i) (hμ_sum : ∑ i ∈ s, μ i = 1)
    (hmean : ∑ i ∈ s, μ i * f i = 0) (hvar : ∑ i ∈ s, μ i * f i ^ 2 = 1)
    {L R : ℝ} (hmin : ∀ i ∈ s, L ≤ f i) (hmax : ∀ i ∈ s, f i ≤ R) :
    L < 0 ∧ 0 < R ∧ 1 ≤ -(L * R) ∧ L ≤ -1 / R ∧ -1 / R ≤ -1 / L ∧ -1 / L ≤ R := by
  have hL_neg : L < 0 := by
    by_contra h
    push_neg at h
    have hnonneg : ∀ i ∈ s, 0 ≤ μ i * f i := fun i hi =>
      mul_nonneg (le_of_lt (hμ_pos i hi)) (le_trans h (hmin i hi))
    have hall_zero : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmean i hi
      rcases mul_eq_zero.mp hzi with hμz | hfz
      · linarith [hμ_pos i hi]
      · exact hfz
    have hvar0 : ∑ i ∈ s, μ i * f i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall_zero i hi]; ring
    linarith
  have hR_pos : 0 < R := by
    by_contra h
    push_neg at h
    have hnonneg : ∀ i ∈ s, 0 ≤ μ i * (-f i) := fun i hi =>
      mul_nonneg (le_of_lt (hμ_pos i hi)) (by linarith [hmax i hi])
    have hneg_sum : ∑ i ∈ s, μ i * (-f i) = 0 := by
      have : ∑ i ∈ s, μ i * (-f i) = -(∑ i ∈ s, μ i * f i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hmean, neg_zero]
    have hall_zero : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg_sum i hi
      rcases mul_eq_zero.mp hzi with hμz | hfz
      · linarith [hμ_pos i hi]
      · linarith
    have hvar0 : ∑ i ∈ s, μ i * f i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall_zero i hi]; ring
    linarith
  have hquad_nonneg : 0 ≤ ∑ i ∈ s, μ i * ((R - f i) * (f i - L)) :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (hμ_pos i hi))
        (mul_nonneg (sub_nonneg.mpr (hmax i hi)) (sub_nonneg.mpr (hmin i hi)))
  have hquad_eval : ∑ i ∈ s, μ i * ((R - f i) * (f i - L)) = -1 - L * R := by
    have h1 : ∑ i ∈ s, μ i * ((R - f i) * (f i - L)) =
        (R + L) * (∑ i ∈ s, μ i * f i)
        - (∑ i ∈ s, μ i * f i ^ 2)
        - L * R * (∑ i ∈ s, μ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hmean, hvar, hμ_sum]
    ring
  have hLR : 1 ≤ -(L * R) := by linarith
  have hL_le : L ≤ -1 / R := by
    rw [le_div_iff₀ hR_pos]
    linarith
  have hinv_le : -1 / R ≤ -1 / L := by
    have h1 : -1 / R < 0 := div_neg_of_neg_of_pos (by norm_num) hR_pos
    have h2 : 0 < -1 / L := div_pos_of_neg_of_neg (by norm_num) hL_neg
    linarith
  have hle_R : -1 / L ≤ R := by
    have hnegL : 0 < -L := by linarith
    have heq : -1 / L = 1 / (-L) := by
      rw [div_eq_div_iff (ne_of_lt hL_neg) (ne_of_gt hnegL)]
      ring
    rw [heq, div_le_iff₀ hnegL]
    linarith
  exact ⟨hL_neg, hR_pos, hLR, hL_le, hinv_le, hle_R⟩

/-- Affine interpolation on `[a, b]`: if an affine function is nonnegative at `a` and `b`,
it is nonnegative everywhere on `[a, b]`. -/
lemma affine_nonneg_on_interval {c₀ c₁ a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (ha : 0 ≤ c₀ + c₁ * a) (hb : 0 ≤ c₀ + c₁ * b) :
    0 ≤ c₀ + c₁ * x := by
  have hba : 0 < b - a := by linarith
  have hcomb : (b - a) * (c₀ + c₁ * x) =
      (b - x) * (c₀ + c₁ * a) + (x - a) * (c₀ + c₁ * b) := by ring
  have hrhs : 0 ≤ (b - x) * (c₀ + c₁ * a) + (x - a) * (c₀ + c₁ * b) :=
    add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb)
  nlinarith

/-- Strip nonnegativity of the bilinear rate kernel `H(x, y)` on `[L_x, R_x] × [-1/R_y, -1/L_y]`
(eq. `eq:binary-strip-endpoints`). -/
theorem binaryKernel_strip_nonneg_x {κ0 κx κy κxy Lx Rx Ly Ry x y : ℝ}
    (hLxRx : Lx < Rx) (hLy : Ly < 0) (hRy : 0 < Ry)
    (hxL : Lx ≤ x) (hxR : x ≤ Rx)
    (hyL : -1 / Ry ≤ y) (hyR : y ≤ -1 / Ly)
    (hLx_lo : Ly * (κ0 + κx * Lx) ≤ κy + κxy * Lx)
    (hLx_hi : κy + κxy * Lx ≤ Ry * (κ0 + κx * Lx))
    (hRx_lo : Ly * (κ0 + κx * Rx) ≤ κy + κxy * Rx)
    (hRx_hi : κy + κxy * Rx ≤ Ry * (κ0 + κx * Rx)) :
    0 ≤ binaryKernel κ0 κx κy κxy x y := by
  have hlo : Ly * (κ0 + κx * x) ≤ κy + κxy * x := by
    have h1 := affine_nonneg_on_interval (c₀ := κy - Ly * κ0) (c₁ := κxy - Ly * κx)
      hLxRx hxL hxR (by linarith) (by linarith)
    linarith
  have hhi : κy + κxy * x ≤ Ry * (κ0 + κx * x) := by
    have h1 := affine_nonneg_on_interval (c₀ := Ry * κ0 - κy) (c₁ := Ry * κx - κxy)
      hLxRx hxL hxR (by linarith) (by linarith)
    linarith
  have hy_end_lo : 0 ≤ binaryKernel κ0 κx κy κxy x (-1 / Ry) := by
    unfold binaryKernel
    have heq : κ0 + κx * x + κy * (-1 / Ry) + κxy * x * (-1 / Ry) =
        (Ry * (κ0 + κx * x) - (κy + κxy * x)) / Ry := by
      rw [eq_div_iff (ne_of_gt hRy)]
      have hmul : (-1 / Ry) * Ry = -1 := div_mul_cancel₀ (-1) (ne_of_gt hRy)
      calc (κ0 + κx * x + κy * (-1 / Ry) + κxy * x * (-1 / Ry)) * Ry
          = Ry * (κ0 + κx * x) + (κy + κxy * x) * ((-1 / Ry) * Ry) := by ring
        _ = Ry * (κ0 + κx * x) + (κy + κxy * x) * (-1) := by rw [hmul]
        _ = Ry * (κ0 + κx * x) - (κy + κxy * x) := by ring
    rw [heq]
    exact div_nonneg (by linarith) (le_of_lt hRy)
  have hy_end_hi : 0 ≤ binaryKernel κ0 κx κy κxy x (-1 / Ly) := by
    unfold binaryKernel
    have hnegLy : 0 < -Ly := by linarith
    have heq : κ0 + κx * x + κy * (-1 / Ly) + κxy * x * (-1 / Ly) =
        ((κy + κxy * x) - Ly * (κ0 + κx * x)) / (-Ly) := by
      rw [eq_div_iff (ne_of_gt hnegLy)]
      have hmul : (-1 / Ly) * (-Ly) = 1 := by
        have h1 : (-1 / Ly) * Ly = -1 := div_mul_cancel₀ (-1) (ne_of_lt hLy)
        linarith
      calc (κ0 + κx * x + κy * (-1 / Ly) + κxy * x * (-1 / Ly)) * (-Ly)
          = (-Ly) * (κ0 + κx * x) + (κy + κxy * x) * ((-1 / Ly) * (-Ly)) := by ring
        _ = (-Ly) * (κ0 + κx * x) + (κy + κxy * x) * 1 := by rw [hmul]
        _ = (κy + κxy * x) - Ly * (κ0 + κx * x) := by ring
    rw [heq]
    exact div_nonneg (by linarith) (le_of_lt hnegLy)
  have hlt_y : -1 / Ry < -1 / Ly := by
    have h1 : -1 / Ry < 0 := div_neg_of_neg_of_pos (by norm_num) hRy
    have h2 : 0 < -1 / Ly := div_pos_of_neg_of_neg (by norm_num) hLy
    linarith
  have hy_aff := affine_nonneg_on_interval (c₀ := κ0 + κx * x) (c₁ := κy + κxy * x)
    hlt_y hyL hyR (by unfold binaryKernel at hy_end_lo; linarith)
    (by unfold binaryKernel at hy_end_hi; linarith)
  unfold binaryKernel
  linarith

/-- Since `H(0, 0) = κ0 > 0` is a strictly positive convex combination of the four outer corners,
at least one outer corner `(x_*, y_*) ∈ {L_x, R_x} × {L_y, R_y}` has `H(x_*, y_*) > 0`. -/
theorem exists_positive_outer_corner {κ0 κx κy κxy Lx Rx Ly Ry : ℝ}
    (hLx : Lx < 0) (hRx : 0 < Rx) (hLy : Ly < 0) (hRy : 0 < Ry) (hκ0 : 0 < κ0) :
    0 < binaryKernel κ0 κx κy κxy Lx Ly ∨
    0 < binaryKernel κ0 κx κy κxy Lx Ry ∨
    0 < binaryKernel κ0 κx κy κxy Rx Ly ∨
    0 < binaryKernel κ0 κx κy κxy Rx Ry := by
  by_contra hall
  push_neg at hall
  rcases hall with ⟨h1, h2, h3, h4⟩
  have w1 : 0 < Rx * Ry := mul_pos hRx hRy
  have w2 : 0 < Rx * (-Ly) := mul_pos hRx (by linarith)
  have w3 : 0 < (-Lx) * Ry := mul_pos (by linarith) hRy
  have w4 : 0 < (-Lx) * (-Ly) := mul_pos (by linarith) (by linarith)
  have hcomb :
      Rx * Ry * binaryKernel κ0 κx κy κxy Lx Ly +
      Rx * (-Ly) * binaryKernel κ0 κx κy κxy Lx Ry +
      (-Lx) * Ry * binaryKernel κ0 κx κy κxy Rx Ly +
      (-Lx) * (-Ly) * binaryKernel κ0 κx κy κxy Rx Ry =
      (Rx - Lx) * (Ry - Ly) * κ0 := by
    unfold binaryKernel
    ring
  have hle : (Rx - Lx) * (Ry - Ly) * κ0 ≤ 0 := by
    rw [← hcomb]
    have t1 : Rx * Ry * binaryKernel κ0 κx κy κxy Lx Ly ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt w1) h1
    have t2 : Rx * (-Ly) * binaryKernel κ0 κx κy κxy Lx Ry ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt w2) h2
    have t3 : (-Lx) * Ry * binaryKernel κ0 κx κy κxy Rx Ly ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt w3) h3
    have t4 : (-Lx) * (-Ly) * binaryKernel κ0 κx κy κxy Rx Ry ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt w4) h4
    linarith
  have hpos : 0 < (Rx - Lx) * (Ry - Ly) * κ0 :=
    mul_pos (mul_pos (by linarith) (by linarith)) hκ0
  linarith

/-- Two-point reciprocal replacement measure `{x_+, x_-}` with `x_+ > 0`, `x_- = -1 / x_+`,
`μ'_+ = 1 / (1 + x_+^2)`, `μ'_- = x_+^2 / (1 + x_+^2)` matches mass `1`, mean `0`,
and second moment `1` (eq. `eq:binary-replacement-measures`). -/
lemma replacement_pair_moments {xP : ℝ} (hxP : 0 < xP) :
    let xM := -1 / xP
    let wP := 1 / (1 + xP ^ 2)
    let wM := xP ^ 2 / (1 + xP ^ 2)
    xM < 0 ∧ 0 < wP ∧ 0 < wM ∧
    wP + wM = 1 ∧
    wP * xP + wM * xM = 0 ∧
    wP * xP ^ 2 + wM * xM ^ 2 = 1 ∧
    xP * xM = -1 := by
  intro xM wP wM
  have hden : 0 < 1 + xP ^ 2 := by positivity
  have hden_ne : 1 + xP ^ 2 ≠ 0 := ne_of_gt hden
  have hxP_ne : xP ≠ 0 := ne_of_gt hxP
  have hxM_neg : xM < 0 := div_neg_of_neg_of_pos (by norm_num) hxP
  have hwP_pos : 0 < wP := div_pos zero_lt_one hden
  have hwM_pos : 0 < wM := div_pos (sq_pos_of_pos hxP) hden
  have hsum : wP + wM = 1 := by
    dsimp only [wP, wM]
    rw [← add_div, div_self hden_ne]
  have hprod : xP * xM = -1 := by
    dsimp only [xM]
    rw [mul_div_assoc', mul_neg_one, neg_div, div_self hxP_ne]
  have hmean : wP * xP + wM * xM = 0 := by
    dsimp only [wP, wM]
    have h1 : xP ^ 2 / (1 + xP ^ 2) * xM = (xP * (xP * xM)) / (1 + xP ^ 2) := by ring
    rw [h1, hprod]
    rw [div_mul_eq_mul_div, ← add_div]
    have hnum : 1 * xP + xP * -1 = 0 := by ring
    rw [hnum, zero_div]
  have hvar : wP * xP ^ 2 + wM * xM ^ 2 = 1 := by
    dsimp only [wP, wM]
    have h1 : xP ^ 2 * xM ^ 2 = 1 := by
      have : xP ^ 2 * xM ^ 2 = (xP * xM) ^ 2 := by ring
      rw [this, hprod]
      norm_num
    calc 1 / (1 + xP ^ 2) * xP ^ 2 + xP ^ 2 / (1 + xP ^ 2) * xM ^ 2
        = (xP ^ 2 + xP ^ 2 * xM ^ 2) / (1 + xP ^ 2) := by ring
      _ = (xP ^ 2 + 1) / (1 + xP ^ 2) := by rw [h1]
      _ = 1 := by rw [add_comm (xP ^ 2) 1, div_self hden_ne]
  exact ⟨hxM_neg, hwP_pos, hwM_pos, hsum, hmean, hvar, hprod⟩

/-- Four-state detailed-balance generator built from two replacement pairs `(x_+, x_-)` on `a`
and `(y_+, y_-)` on `b`, with weights `α μ'_e, β ν'_f`, internal drifts `D_a, D_b`, and
bilinear cross kernel `H` (eqs. `eq:binary-internal-rates`--`eq:binary-cross-rates`). -/
noncomputable def compressedQ (α β κ0 κx κy κxy ha0 ha1 hb0 hb1 xP yP : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let xM := -1 / xP
  let yM := -1 / yP
  let μP := 1 / (1 + xP ^ 2)
  let μM := xP ^ 2 / (1 + xP ^ 2)
  let νP := 1 / (1 + yP ^ 2)
  let νM := yP ^ 2 / (1 + yP ^ 2)
  let Da := fun t => ha0 + ha1 * t + (κ0 + κx * t) * t
  let Db := fun t => hb0 + hb1 * t + (α / β) * (κ0 + κy * t) * t
  let q01 := -Da xP / (xP - xM)
  let q10 := Da xM / (xP - xM)
  let q23 := -Db yP / (yP - yM)
  let q32 := Db yM / (yP - yM)
  let q02 := νP * binaryKernel κ0 κx κy κxy xP yP
  let q03 := νM * binaryKernel κ0 κx κy κxy xP yM
  let q12 := νP * binaryKernel κ0 κx κy κxy xM yP
  let q13 := νM * binaryKernel κ0 κx κy κxy xM yM
  let q20 := (α / β) * μP * binaryKernel κ0 κx κy κxy xP yP
  let q21 := (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP
  let q30 := (α / β) * μP * binaryKernel κ0 κx κy κxy xP yM
  let q31 := (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM
  fun i j => match i, j with
    | 0, 0 => -(q01 + q02 + q03)
    | 0, 1 => q01
    | 0, 2 => q02
    | 0, 3 => q03
    | 1, 0 => q10
    | 1, 1 => -(q10 + q12 + q13)
    | 1, 2 => q12
    | 1, 3 => q13
    | 2, 0 => q20
    | 2, 1 => q21
    | 2, 2 => -(q20 + q21 + q23)
    | 2, 3 => q23
    | 3, 0 => q30
    | 3, 1 => q31
    | 3, 2 => q32
    | 3, 3 => -(q30 + q31 + q32)

/-- Stationary distribution `π'` of the compressed four-state chain. -/
noncomputable def compressedPi (α β xP yP : ℝ) : Fin 4 → ℝ
  | 0 => α * (1 / (1 + xP ^ 2))
  | 1 => α * (xP ^ 2 / (1 + xP ^ 2))
  | 2 => β * (1 / (1 + yP ^ 2))
  | 3 => β * (yP ^ 2 / (1 + yP ^ 2))

/-- Evaluation map `U` sending `(c_a, u, c_b, v)` to the four-state function
`(c_a + u x_+, c_a + u x_-, c_b + v y_+, c_b + v y_-)`. -/
noncomputable def evalFour (xP yP cA u cB v : ℝ) : Fin 4 → ℝ
  | 0 => cA + u * xP
  | 1 => cA + u * (-1 / xP)
  | 2 => cB + v * yP
  | 3 => cB + v * (-1 / yP)

/-- Core algebraic verification of the four-state compressed chain:
conservative generator, positive stationary distribution, detailed balance, exact intertwining
`Q' U = U (Q|_V)` (eq. `eq:binary-intertwining`), and exact isometry (eq. `eq:binary-isometry`). -/
theorem compressed_four_state_properties
    {α β κ0 κx κy κxy ha0 ha1 hb0 hb1 xP yP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hxP : 0 < xP) (hyP : 0 < yP)
    (hH_pp : 0 ≤ binaryKernel κ0 κx κy κxy xP yP)
    (hH_pm : 0 ≤ binaryKernel κ0 κx κy κxy xP (-1 / yP))
    (hH_mp : 0 ≤ binaryKernel κ0 κx κy κxy (-1 / xP) yP)
    (hH_mm : 0 ≤ binaryKernel κ0 κx κy κxy (-1 / xP) (-1 / yP))
    (hDa_mean : ha0 + κx = 0)
    (hDb_mean : hb0 + (α / β) * κy = 0)
    (hDa_pos : ha0 + ha1 * xP + (κ0 + κx * xP) * xP ≤ 0)
    (hDb_pos : hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP ≤ 0) :
    let Q' := compressedQ α β κ0 κx κy κxy ha0 ha1 hb0 hb1 xP yP
    let π' := compressedPi α β xP yP
    IsRowGenerator Q' ∧
    (∀ i : Fin 4, 0 < π' i) ∧
    (∑ i : Fin 4, π' i = 1) ∧
    IsDetailedBalance Q' π' ∧
    IsStationary Q' π' ∧
    (∀ cA u cB v : ℝ, ∀ i : Fin 4,
      matVec Q' (evalFour xP yP cA u cB v) i =
        evalFour xP yP
          (u * ha0 + (cB - cA) * κ0 + v * κy)
          (u * ha1 + (cB - cA) * κx + v * κxy)
          (v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx))
          (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) i) ∧
    (∀ cA u cB v cA' u' cB' v' : ℝ,
      piInner π' (evalFour xP yP cA u cB v) (evalFour xP yP cA' u' cB' v') =
        α * (cA * cA' + u * u') + β * (cB * cB' + v * v')) := by
  intro Q' π'
  have hx := replacement_pair_moments hxP
  have hy := replacement_pair_moments hyP
  set xM := -1 / xP
  set yM := -1 / yP
  set μP := 1 / (1 + xP ^ 2)
  set μM := xP ^ 2 / (1 + xP ^ 2)
  set νP := 1 / (1 + yP ^ 2)
  set νM := yP ^ 2 / (1 + yP ^ 2)
  have hx_diff : 0 < xP - xM := by linarith [hx.1]
  have hy_diff : 0 < yP - yM := by linarith [hy.1]
  -- Mean zero of internal drifts under `μ'` and `ν'`
  have hDa_bal : μP * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) +
      μM * (ha0 + ha1 * xM + (κ0 + κx * xM) * xM) = 0 := by
    have hexp : μP * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) +
        μM * (ha0 + ha1 * xM + (κ0 + κx * xM) * xM) =
        ha0 * (μP + μM) + (ha1 + κ0) * (μP * xP + μM * xM) +
        κx * (μP * xP ^ 2 + μM * xM ^ 2) := by ring
    rw [hexp, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1]
    linarith
  have hDb_bal : νP * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) +
      νM * (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) = 0 := by
    have hexp : νP * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) +
        νM * (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) =
        hb0 * (νP + νM) + (hb1 + (α / β) * κ0) * (νP * yP + νM * yM) +
        ((α / β) * κy) * (νP * yP ^ 2 + νM * yM ^ 2) := by ring
    rw [hexp, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1]
    linarith
  have hDa_neg : 0 ≤ ha0 + ha1 * xM + (κ0 + κx * xM) * xM := by
    have h1 : μP * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx.2.1) hDa_pos
    nlinarith [hx.2.2.1]
  have hDb_neg : 0 ≤ hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM := by
    have h1 : νP * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hy.2.1) hDb_pos
    nlinarith [hy.2.2.1]
  have hπ_pos : ∀ i : Fin 4, 0 < π' i := by
    intro i
    fin_cases i
    · exact mul_pos hα hx.2.1
    · exact mul_pos hα hx.2.2.1
    · exact mul_pos hβ hy.2.1
    · exact mul_pos hβ hy.2.2.1
  have hπ_sum : ∑ i : Fin 4, π' i = 1 := by
    rw [sum_fin4]
    dsimp only [π', compressedPi]
    have h1 : α * μP + α * μM + β * νP + β * νM = α * (μP + μM) + β * (νP + νM) := by ring
    change α * μP + α * μM + β * νP + β * νM = 1
    rw [h1, hx.2.2.2.1, hy.2.2.2.1]
    linarith
  have hQ_gen : IsRowGenerator Q' := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | (dsimp only [Q', compressedQ]
           first
           | exact div_nonneg (by linarith) (le_of_lt hx_diff)
           | exact div_nonneg (by linarith) (le_of_lt hy_diff)
           | exact mul_nonneg (le_of_lt hy.2.1) hH_pp
           | exact mul_nonneg (le_of_lt hy.2.2.1) hH_pm
           | exact mul_nonneg (le_of_lt hy.2.1) hH_mp
           | exact mul_nonneg (le_of_lt hy.2.2.1) hH_mm
           | exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt hx.2.1)) hH_pp
           | exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt hx.2.2.1)) hH_mp
           | exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt hx.2.1)) hH_pm
           | exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt hx.2.2.1)) hH_mm)
    · rw [sum_fin4]
      fin_cases i <;> (dsimp only [Q', compressedQ]; ring)
  have hdb : IsDetailedBalance Q' π' := by
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hcross : ∀ a b c : ℝ, α * a * (b * c) = β * b * (α / β * a * c) := fun a b c => by
      calc α * a * (b * c) = (α / β * β) * a * (b * c) := by rw [div_mul_cancel₀ α hβ_ne]
        _ = β * b * (α / β * a * c) := by ring
    have hx_diff_ne : xP - xM ≠ 0 := ne_of_gt hx_diff
    have hy_diff_ne : yP - yM ≠ 0 := ne_of_gt hy_diff
    have h01 : α * μP * (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) =
        α * μM * ((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) := by
      have hnum : μP * -(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) =
          μM * (ha0 + ha1 * xM + (κ0 + κx * xM) * xM) := by linarith only [hDa_bal]
      calc α * μP * (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM))
          = α * (μP * -(ha0 + ha1 * xP + (κ0 + κx * xP) * xP)) / (xP - xM) := by ring
        _ = α * (μM * (ha0 + ha1 * xM + (κ0 + κx * xM) * xM)) / (xP - xM) := by rw [hnum]
        _ = α * μM * ((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) := by ring
    have h23 : β * νP * (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) =
        β * νM * ((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) := by
      have hnum : νP * -(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) =
          νM * (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) := by linarith only [hDb_bal]
      calc β * νP * (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM))
          = β * (νP * -(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP)) / (yP - yM) := by ring
        _ = β * (νM * (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM)) / (yP - yM) := by rw [hnum]
        _ = β * νM * ((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) := by ring
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Q', π', compressedQ, compressedPi] <;>
      first
      | rfl
      | exact h01
      | exact h01.symm
      | exact h23
      | exact h23.symm
      | exact hcross _ _ _
      | exact (hcross _ _ _).symm
  have hstat : IsStationary Q' π' :=
    isStationary_of_db hQ_gen hdb (fun i => le_of_lt (hπ_pos i)) hπ_sum
  -- Exact cross-action moment identities
  have hka : ∀ t : ℝ, νP * binaryKernel κ0 κx κy κxy t yP + νM * binaryKernel κ0 κx κy κxy t yM =
      κ0 + κx * t := by
    intro t
    unfold binaryKernel
    have h1 : νP * (κ0 + κx * t + κy * yP + κxy * t * yP) +
        νM * (κ0 + κx * t + κy * yM + κxy * t * yM) =
        (κ0 + κx * t) * (νP + νM) + (κy + κxy * t) * (νP * yP + νM * yM) := by ring
    rw [h1, hy.2.2.2.1, hy.2.2.2.2.1]
    ring
  have hma : ∀ t : ℝ, νP * binaryKernel κ0 κx κy κxy t yP * yP +
      νM * binaryKernel κ0 κx κy κxy t yM * yM = κy + κxy * t := by
    intro t
    unfold binaryKernel
    have h1 : νP * (κ0 + κx * t + κy * yP + κxy * t * yP) * yP +
        νM * (κ0 + κx * t + κy * yM + κxy * t * yM) * yM =
        (κ0 + κx * t) * (νP * yP + νM * yM) + (κy + κxy * t) * (νP * yP ^ 2 + νM * yM ^ 2) := by
      ring
    rw [h1, hy.2.2.2.2.1, hy.2.2.2.2.2.1]
    ring
  have hkb : ∀ s : ℝ, (α / β) * μP * binaryKernel κ0 κx κy κxy xP s +
      (α / β) * μM * binaryKernel κ0 κx κy κxy xM s = (α / β) * (κ0 + κy * s) := by
    intro s
    unfold binaryKernel
    have h1 : (α / β) * μP * (κ0 + κx * xP + κy * s + κxy * xP * s) +
        (α / β) * μM * (κ0 + κx * xM + κy * s + κxy * xM * s) =
        (α / β) * ((κ0 + κy * s) * (μP + μM) + (κx + κxy * s) * (μP * xP + μM * xM)) := by ring
    rw [h1, hx.2.2.2.1, hx.2.2.2.2.1]
    ring
  have hmb : ∀ s : ℝ, (α / β) * μP * binaryKernel κ0 κx κy κxy xP s * xP +
      (α / β) * μM * binaryKernel κ0 κx κy κxy xM s * xM = (α / β) * (κx + κxy * s) := by
    intro s
    unfold binaryKernel
    have h1 : (α / β) * μP * (κ0 + κx * xP + κy * s + κxy * xP * s) * xP +
        (α / β) * μM * (κ0 + κx * xM + κy * s + κxy * xM * s) * xM =
        (α / β) * ((κ0 + κy * s) * (μP * xP + μM * xM) +
          (κx + κxy * s) * (μP * xP ^ 2 + μM * xM ^ 2)) := by ring
    rw [h1, hx.2.2.2.2.1, hx.2.2.2.2.2.1]
    ring
  have hintertwine : ∀ cA u cB v : ℝ, ∀ i : Fin 4,
      matVec Q' (evalFour xP yP cA u cB v) i =
        evalFour xP yP
          (u * ha0 + (cB - cA) * κ0 + v * κy)
          (u * ha1 + (cB - cA) * κx + v * κxy)
          (v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx))
          (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) i := by
    intro cA u cB v i
    unfold matVec
    rw [sum_fin4]
    have hx_diff_ne : xP - xM ≠ 0 := ne_of_gt hx_diff
    have hy_diff_ne : yP - yM ≠ 0 := ne_of_gt hy_diff
    fin_cases i <;> dsimp only [Q', compressedQ, evalFour]
    · have h0 : -( -(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)
          + νP * binaryKernel κ0 κx κy κxy xP yP + νM * binaryKernel κ0 κx κy κxy xP yM) * (cA + u * xP)
          + (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) * (cA + u * xM)
          + νP * binaryKernel κ0 κx κy κxy xP yP * (cB + v * yP)
          + νM * binaryKernel κ0 κx κy κxy xP yM * (cB + v * yM) =
          u * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP)
          + (cB - cA - u * xP) * (νP * binaryKernel κ0 κx κy κxy xP yP + νM * binaryKernel κ0 κx κy κxy xP yM)
          + v * (νP * binaryKernel κ0 κx κy κxy xP yP * yP + νM * binaryKernel κ0 κx κy κxy xP yM * yM) := by
        have hcancel : (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) * (xM - xP) =
            ha0 + ha1 * xP + (κ0 + κx * xP) * xP := by
          have : (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) * (xP - xM) =
              -(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) := div_mul_cancel₀ _ hx_diff_ne
          linarith
        calc _ = u * ((-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) * (xM - xP))
            + (cB - cA - u * xP) * (νP * binaryKernel κ0 κx κy κxy xP yP + νM * binaryKernel κ0 κx κy κxy xP yM)
            + v * (νP * binaryKernel κ0 κx κy κxy xP yP * yP + νM * binaryKernel κ0 κx κy κxy xP yM * yM) := by ring
          _ = _ := by rw [hcancel]
      change -( -(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)
          + νP * binaryKernel κ0 κx κy κxy xP yP + νM * binaryKernel κ0 κx κy κxy xP yM) * (cA + u * xP)
          + (-(ha0 + ha1 * xP + (κ0 + κx * xP) * xP) / (xP - xM)) * (cA + u * xM)
          + νP * binaryKernel κ0 κx κy κxy xP yP * (cB + v * yP)
          + νM * binaryKernel κ0 κx κy κxy xP yM * (cB + v * yM) = _
      rw [h0, hka xP, hma xP]
      ring
    · have h1 : ((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) * (cA + u * xP)
          + -((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)
          + νP * binaryKernel κ0 κx κy κxy xM yP + νM * binaryKernel κ0 κx κy κxy xM yM) * (cA + u * xM)
          + νP * binaryKernel κ0 κx κy κxy xM yP * (cB + v * yP)
          + νM * binaryKernel κ0 κx κy κxy xM yM * (cB + v * yM) =
          u * (ha0 + ha1 * xM + (κ0 + κx * xM) * xM)
          + (cB - cA - u * xM) * (νP * binaryKernel κ0 κx κy κxy xM yP + νM * binaryKernel κ0 κx κy κxy xM yM)
          + v * (νP * binaryKernel κ0 κx κy κxy xM yP * yP + νM * binaryKernel κ0 κx κy κxy xM yM * yM) := by
        have hcancel : ((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) * (xP - xM) =
            ha0 + ha1 * xM + (κ0 + κx * xM) * xM := div_mul_cancel₀ _ hx_diff_ne
        calc _ = u * (((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) * (xP - xM))
            + (cB - cA - u * xM) * (νP * binaryKernel κ0 κx κy κxy xM yP + νM * binaryKernel κ0 κx κy κxy xM yM)
            + v * (νP * binaryKernel κ0 κx κy κxy xM yP * yP + νM * binaryKernel κ0 κx κy κxy xM yM * yM) := by ring
          _ = _ := by rw [hcancel]
      change ((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)) * (cA + u * xP)
          + -((ha0 + ha1 * xM + (κ0 + κx * xM) * xM) / (xP - xM)
          + νP * binaryKernel κ0 κx κy κxy xM yP + νM * binaryKernel κ0 κx κy κxy xM yM) * (cA + u * xM)
          + νP * binaryKernel κ0 κx κy κxy xM yP * (cB + v * yP)
          + νM * binaryKernel κ0 κx κy κxy xM yM * (cB + v * yM) =
          (u * ha0 + (cB - cA) * κ0 + v * κy) + (u * ha1 + (cB - cA) * κx + v * κxy) * xM
      rw [h1, hka xM, hma xM]
      ring
    · have h2 : (α / β) * μP * binaryKernel κ0 κx κy κxy xP yP * (cA + u * xP)
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP * (cA + u * xM)
          + -((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP
          + -(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (cB + v * yP)
          + (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (cB + v * yM) =
          v * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP)
          + (cA - cB - v * yP) * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP
              + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP)
          + u * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP * xP
              + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP * xM) := by
        have hcancel : (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (yM - yP) =
            hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP := by
          have : (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (yP - yM) =
              -(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) := div_mul_cancel₀ _ hy_diff_ne
          linarith
        calc _ = v * ((-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (yM - yP))
            + (cA - cB - v * yP) * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP
                + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP)
            + u * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP * xP
                + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP * xM) := by ring
          _ = _ := by rw [hcancel]
      change (α / β) * μP * binaryKernel κ0 κx κy κxy xP yP * (cA + u * xP)
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP * (cA + u * xM)
          + -((α / β) * μP * binaryKernel κ0 κx κy κxy xP yP
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yP
          + -(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (cB + v * yP)
          + (-(hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) / (yP - yM)) * (cB + v * yM) = _
      rw [h2, hkb yP, hmb yP]
      ring
    · have h3 : (α / β) * μP * binaryKernel κ0 κx κy κxy xP yM * (cA + u * xP)
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM * (cA + u * xM)
          + ((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (cB + v * yP)
          + -((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM
          + (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (cB + v * yM) =
          v * (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM)
          + (cA - cB - v * yM) * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM
              + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM)
          + u * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM * xP
              + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM * xM) := by
        have hcancel : ((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (yP - yM) =
            hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM := div_mul_cancel₀ _ hy_diff_ne
        calc _ = v * (((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (yP - yM))
            + (cA - cB - v * yM) * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM
                + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM)
            + u * ((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM * xP
                + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM * xM) := by ring
          _ = _ := by rw [hcancel]
      change (α / β) * μP * binaryKernel κ0 κx κy κxy xP yM * (cA + u * xP)
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM * (cA + u * xM)
          + ((hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (cB + v * yP)
          + -((α / β) * μP * binaryKernel κ0 κx κy κxy xP yM
          + (α / β) * μM * binaryKernel κ0 κx κy κxy xM yM
          + (hb0 + hb1 * yM + (α / β) * (κ0 + κy * yM) * yM) / (yP - yM)) * (cB + v * yM) =
          (v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx)) +
            (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) * yM
      rw [h3, hkb yM, hmb yM]
      ring
  have hisom : ∀ cA u cB v cA' u' cB' v' : ℝ,
      piInner π' (evalFour xP yP cA u cB v) (evalFour xP yP cA' u' cB' v') =
        α * (cA * cA' + u * u') + β * (cB * cB' + v * v') := by
    intro cA u cB v cA' u' cB' v'
    unfold piInner
    rw [sum_fin4]
    dsimp only [π', compressedPi, evalFour]
    have h1 : α * μP * (cA + u * xP) * (cA' + u' * xP) +
        α * μM * (cA + u * xM) * (cA' + u' * xM) +
        β * νP * (cB + v * yP) * (cB' + v' * yP) +
        β * νM * (cB + v * yM) * (cB' + v' * yM) =
        α * (cA * cA' * (μP + μM) + (cA * u' + u * cA') * (μP * xP + μM * xM)
          + u * u' * (μP * xP ^ 2 + μM * xM ^ 2)) +
        β * (cB * cB' * (νP + νM) + (cB * v' + v * cB') * (νP * yP + νM * yM)
          + v * v' * (νP * yP ^ 2 + νM * yM ^ 2)) := by ring
    change α * μP * (cA + u * xP) * (cA' + u' * xP) +
        α * μM * (cA + u * xM) * (cA' + u' * xM) +
        β * νP * (cB + v * yP) * (cB' + v' * yP) +
        β * νM * (cB + v * yM) * (cB' + v' * yM) = _
    rw [h1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
      hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1]
    ring
  exact ⟨hQ_gen, hπ_pos, hπ_sum, hdb, hstat, hintertwine, hisom⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 3.2 (Minimal binary equilibrium compression, Appendix B).**
Given any finite irreducible detailed-balance CTMC `(Ω, Q, π)` with two nonempty deterministic
labels `a, b` and a `Q`-invariant four-dimensional subspace `V = span{1_a, x, 1_b, y}` where
`x` (on `a`) and `y` (on `b`) have conditional mean `0` and variance `1`, there exists an exact
irreducible four-state detailed-balance realization `(Q', π')` with two states per label
(`0, 1` in `a`; `2, 3` in `b`) that intertwines `Q|_V`, preserves the stationary inner product
on `V`, preserves `1` and both label masks, and has one-dimensional kernel `span{1}`. -/
theorem binary_equilibrium_compression {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Ω → Ω → ℝ} {π : Ω → ℝ} {isA : Ω → Bool} {x y : Ω → ℝ}
    {κ0 κx κy κxy ha0 ha1 hb0 hb1 kb0 kby mb0 mby : ℝ}
    (hQ : IsRowGenerator Q)
    (hπ_pos : ∀ s : Ω, 0 < π s)
    (hπ_sum : ∑ s : Ω, π s = 1)
    (hdb : IsDetailedBalance Q π)
    (hirred : ∀ f : Ω → ℝ, (∀ s : Ω, matVec Q f s = 0) → ∃ c : ℝ, ∀ s : Ω, f s = c)
    (hA_ne : ∃ s : Ω, isA s = true)
    (hB_ne : ∃ s : Ω, isA s = false)
    (hx_supp : ∀ s : Ω, isA s = false → x s = 0)
    (hy_supp : ∀ s : Ω, isA s = true → y s = 0)
    (hx_mean : ∑ s ∈ Finset.univ.filter (fun s => isA s = true), π s * x s = 0)
    (hx_var : ∑ s ∈ Finset.univ.filter (fun s => isA s = true), π s * x s ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s => isA s = true), π s)
    (hy_mean : ∑ s ∈ Finset.univ.filter (fun s => isA s = false), π s * y s = 0)
    (hy_var : ∑ s ∈ Finset.univ.filter (fun s => isA s = false), π s * y s ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s => isA s = false), π s)
    (hka : ∀ s : Ω, isA s = true →
      ∑ t ∈ Finset.univ.filter (fun t => isA t = false), Q s t = κ0 + κx * x s)
    (hma : ∀ s : Ω, isA s = true →
      ∑ t ∈ Finset.univ.filter (fun t => isA t = false), Q s t * y t = κy + κxy * x s)
    (hha : ∀ s : Ω, isA s = true → matVec Q x s = ha0 + ha1 * x s)
    (hkb : ∀ t : Ω, isA t = false →
      ∑ s ∈ Finset.univ.filter (fun s => isA s = true), Q t s = kb0 + kby * y t)
    (hmb : ∀ t : Ω, isA t = false →
      ∑ s ∈ Finset.univ.filter (fun s => isA s = true), Q t s * x s = mb0 + mby * y t)
    (hhb : ∀ t : Ω, isA t = false → matVec Q y t = hb0 + hb1 * y t) :
    ∃ (Q' : Fin 4 → Fin 4 → ℝ) (π' : Fin 4 → ℝ) (xP yP : ℝ),
      0 < xP ∧ 0 < yP ∧
      IsRowGenerator Q' ∧
      (∀ i : Fin 4, 0 < π' i) ∧
      (∑ i : Fin 4, π' i = 1) ∧
      IsDetailedBalance Q' π' ∧
      IsStationary Q' π' ∧
      (∀ cA u cB v : ℝ,
        let f : Ω → ℝ := fun s => if isA s = true then cA + u * x s else cB + v * y s
        let f' := evalFour xP yP cA u cB v
        (∀ i : Fin 4,
          matVec Q' f' i =
            evalFour xP yP
              (u * ha0 + (cB - cA) * κ0 + v * κy)
              (u * ha1 + (cB - cA) * κx + v * κxy)
              (v * hb0 + (cA - cB) * kb0 + u * mb0)
              (v * hb1 + (cA - cB) * kby + u * mby) i) ∧
        (∀ cA' u' cB' v' : ℝ,
          let g : Ω → ℝ := fun s => if isA s = true then cA' + u' * x s else cB' + v' * y s
          piInner π' f' (evalFour xP yP cA' u' cB' v') = piInner π f g)) ∧
      (∀ f' : Fin 4 → ℝ, (∀ i : Fin 4, matVec Q' f' i = 0) → ∃ c : ℝ, ∀ i : Fin 4, f' i = c) := by
  set sA := Finset.univ.filter (fun s : Ω => isA s = true)
  set sB := Finset.univ.filter (fun s : Ω => isA s = false)
  have hsA_ne : sA.Nonempty := by
    rcases hA_ne with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hsB_ne : sB.Nonempty := by
    rcases hB_ne with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  set α := ∑ s ∈ sA, π s
  set β := ∑ s ∈ sB, π s
  have hα : 0 < α := Finset.sum_pos (fun s _ => hπ_pos s) hsA_ne
  have hβ : 0 < β := Finset.sum_pos (fun s _ => hπ_pos s) hsB_ne
  have hαβ : α + β = 1 := by
    have hdisj : Disjoint sA sB := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : sA ∪ sB = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sA, sB]
      cases isA s <;> simp
    dsimp only [α, β]
    rw [← Finset.sum_union hdisj, hunion, hπ_sum]
  -- Partition any sum over `Ω` into `sA` and `sB`
  have hsum_split : ∀ g : Ω → ℝ, ∑ s : Ω, g s = (∑ s ∈ sA, g s) + ∑ s ∈ sB, g s := by
    intro g
    have hdisj : Disjoint sA sB := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : sA ∪ sB = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sA, sB]
      cases isA s <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  -- Conditional probability weights `μ` on `sA` and `ν` on `sB`
  let μ : Ω → ℝ := fun s => π s / α
  let ν : Ω → ℝ := fun t => π t / β
  have hμ_pos : ∀ s ∈ sA, 0 < μ s := fun s _ => div_pos (hπ_pos s) hα
  have hν_pos : ∀ t ∈ sB, 0 < ν t := fun t _ => div_pos (hπ_pos t) hβ
  have hμ_sum : ∑ s ∈ sA, μ s = 1 := by
    dsimp only [μ]
    rw [← Finset.sum_div, div_self (ne_of_gt hα)]
  have hν_sum : ∑ t ∈ sB, ν t = 1 := by
    dsimp only [ν]
    rw [← Finset.sum_div, div_self (ne_of_gt hβ)]
  have hμ_mean : ∑ s ∈ sA, μ s * x s = 0 := by
    have h1 : ∑ s ∈ sA, μ s * x s = (∑ s ∈ sA, π s * x s) / α := by
      dsimp only [μ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, hx_mean, zero_div]
  have hμ_var : ∑ s ∈ sA, μ s * x s ^ 2 = 1 := by
    have h1 : ∑ s ∈ sA, μ s * x s ^ 2 = (∑ s ∈ sA, π s * x s ^ 2) / α := by
      dsimp only [μ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, hx_var, div_self (ne_of_gt hα)]
  have hν_mean : ∑ t ∈ sB, ν t * y t = 0 := by
    have h1 : ∑ t ∈ sB, ν t * y t = (∑ t ∈ sB, π t * y t) / β := by
      dsimp only [ν]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [h1, hy_mean, zero_div]
  have hν_var : ∑ t ∈ sB, ν t * y t ^ 2 = 1 := by
    have h1 : ∑ t ∈ sB, ν t * y t ^ 2 = (∑ t ∈ sB, π t * y t ^ 2) / β := by
      dsimp only [ν]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [h1, hy_var, div_self (ne_of_gt hβ)]
  -- Reverse action identities (eq. `eq:binary-reverse-action`) from detailed balance
  have hcross_sum : ∀ fA fB : Ω → ℝ,
      ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * fA s * fB t =
      ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * fA s * fB t := by
    intro fA fB
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hdb s t]
  have hkb0 : kb0 = (α / β) * κ0 := by
    have hL : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * 1 * 1 = α * κ0 := by
      calc ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * 1 * 1
          = ∑ s ∈ sA, π s * (∑ t ∈ sB, Q s t) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ s ∈ sA, π s * (κ0 + κx * x s) :=
              Finset.sum_congr rfl fun s hs => by rw [hka s (Finset.mem_filter.mp hs).2]
        _ = κ0 * (∑ s ∈ sA, π s) + κx * (∑ s ∈ sA, π s * x s) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * κ0 := by rw [hx_mean]; ring
    have hR : ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * 1 * 1 = β * kb0 := by
      calc ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * 1 * 1
          = ∑ t ∈ sB, π t * (∑ s ∈ sA, Q t s) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ t ∈ sB, π t * (kb0 + kby * y t) :=
              Finset.sum_congr rfl fun t ht => by rw [hkb t (Finset.mem_filter.mp ht).2]
        _ = kb0 * (∑ t ∈ sB, π t) + kby * (∑ t ∈ sB, π t * y t) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = β * kb0 := by rw [hy_mean]; ring
    have heq : α * κ0 = β * kb0 := by rw [← hL, ← hR]; exact hcross_sum (fun _ => 1) (fun _ => 1)
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hβ)]
    linarith
  have hkby : kby = (α / β) * κy := by
    have hL : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * 1 * y t = α * κy := by
      calc ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * 1 * y t
          = ∑ s ∈ sA, π s * (∑ t ∈ sB, Q s t * y t) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ s ∈ sA, π s * (κy + κxy * x s) :=
              Finset.sum_congr rfl fun s hs => by rw [hma s (Finset.mem_filter.mp hs).2]
        _ = κy * (∑ s ∈ sA, π s) + κxy * (∑ s ∈ sA, π s * x s) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * κy := by rw [hx_mean]; ring
    have hR : ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * 1 * y t = β * kby := by
      calc ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * 1 * y t
          = ∑ t ∈ sB, π t * y t * (∑ s ∈ sA, Q t s) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ t ∈ sB, π t * y t * (kb0 + kby * y t) :=
              Finset.sum_congr rfl fun t ht => by rw [hkb t (Finset.mem_filter.mp ht).2]
        _ = kb0 * (∑ t ∈ sB, π t * y t) + kby * (∑ t ∈ sB, π t * y t ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = β * kby := by rw [hy_mean, hy_var]; ring
    have heq : α * κy = β * kby := by rw [← hL, ← hR]; exact hcross_sum (fun _ => 1) y
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hβ)]
    linarith
  have hmb0 : mb0 = (α / β) * κx := by
    have hL : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * x s * 1 = α * κx := by
      calc ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * x s * 1
          = ∑ s ∈ sA, π s * x s * (∑ t ∈ sB, Q s t) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ s ∈ sA, π s * x s * (κ0 + κx * x s) :=
              Finset.sum_congr rfl fun s hs => by rw [hka s (Finset.mem_filter.mp hs).2]
        _ = κ0 * (∑ s ∈ sA, π s * x s) + κx * (∑ s ∈ sA, π s * x s ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * κx := by rw [hx_mean, hx_var]; ring
    have hR : ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * x s * 1 = β * mb0 := by
      calc ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * x s * 1
          = ∑ t ∈ sB, π t * (∑ s ∈ sA, Q t s * x s) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ t ∈ sB, π t * (mb0 + mby * y t) :=
              Finset.sum_congr rfl fun t ht => by rw [hmb t (Finset.mem_filter.mp ht).2]
        _ = mb0 * (∑ t ∈ sB, π t) + mby * (∑ t ∈ sB, π t * y t) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = β * mb0 := by rw [hy_mean]; ring
    have heq : α * κx = β * mb0 := by rw [← hL, ← hR]; exact hcross_sum x (fun _ => 1)
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hβ)]
    linarith
  have hmby : mby = (α / β) * κxy := by
    have hL : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * x s * y t = α * κxy := by
      calc ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t * x s * y t
          = ∑ s ∈ sA, π s * x s * (∑ t ∈ sB, Q s t * y t) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ s ∈ sA, π s * x s * (κy + κxy * x s) :=
              Finset.sum_congr rfl fun s hs => by rw [hma s (Finset.mem_filter.mp hs).2]
        _ = κy * (∑ s ∈ sA, π s * x s) + κxy * (∑ s ∈ sA, π s * x s ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * κxy := by rw [hx_mean, hx_var]; ring
    have hR : ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * x s * y t = β * mby := by
      calc ∑ t ∈ sB, ∑ s ∈ sA, π t * Q t s * x s * y t
          = ∑ t ∈ sB, π t * y t * (∑ s ∈ sA, Q t s * x s) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ t ∈ sB, π t * y t * (mb0 + mby * y t) :=
              Finset.sum_congr rfl fun t ht => by rw [hmb t (Finset.mem_filter.mp ht).2]
        _ = mb0 * (∑ t ∈ sB, π t * y t) + mby * (∑ t ∈ sB, π t * y t ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = β * mby := by rw [hy_mean, hy_var]; ring
    have heq : α * κxy = β * mby := by rw [← hL, ← hR]; exact hcross_sum x y
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hβ)]
    linarith
  -- Positivity of `κ0` from irreducibility
  have hκ0_pos : 0 < κ0 := by
    have hsum_nonneg : 0 ≤ ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t := by
      refine Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t ht => ?_
      have hne : s ≠ t := by
        intro hst; subst hst
        have h1 := (Finset.mem_filter.mp hs).2
        have h2 := (Finset.mem_filter.mp ht).2
        rw [h1] at h2; exact Bool.noConfusion h2
      exact mul_nonneg (le_of_lt (hπ_pos s)) (hQ.1 s t hne)
    have hsum_eq : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t = α * κ0 := by
      calc ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t
          = ∑ s ∈ sA, π s * (∑ t ∈ sB, Q s t) :=
              Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
        _ = ∑ s ∈ sA, π s * (κ0 + κx * x s) :=
              Finset.sum_congr rfl fun s hs => by rw [hka s (Finset.mem_filter.mp hs).2]
        _ = κ0 * (∑ s ∈ sA, π s) + κx * (∑ s ∈ sA, π s * x s) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * κ0 := by rw [hx_mean]; ring
    by_contra hle
    push_neg at hle
    have hzero : ∑ s ∈ sA, ∑ t ∈ sB, π s * Q s t = 0 := by nlinarith
    have hcross0 : ∀ s ∈ sA, ∀ t ∈ sB, Q s t = 0 := by
      intro s hs t ht
      have houter_nn : ∀ s' ∈ sA, 0 ≤ ∑ t' ∈ sB, π s' * Q s' t' := fun s' hs' =>
        Finset.sum_nonneg fun t' ht' => by
          have hne : s' ≠ t' := by
            intro h; subst h
            have h1 := (Finset.mem_filter.mp hs').2
            have h2 := (Finset.mem_filter.mp ht').2
            rw [h1] at h2; exact Bool.noConfusion h2
          exact mul_nonneg (le_of_lt (hπ_pos s')) (hQ.1 s' t' hne)
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg houter_nn).mp hzero s hs
      have hinner_nn : ∀ t' ∈ sB, 0 ≤ π s * Q s t' := fun t' ht' => by
        have hne : s ≠ t' := by
          intro h; subst h
          have h1 := (Finset.mem_filter.mp hs).2
          have h2 := (Finset.mem_filter.mp ht').2
          rw [h1] at h2; exact Bool.noConfusion h2
        exact mul_nonneg (le_of_lt (hπ_pos s)) (hQ.1 s t' hne)
      have hst0 := (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hs0 t ht
      rcases mul_eq_zero.mp hst0 with hπz | hqz
      · linarith [hπ_pos s]
      · exact hqz
    let indA : Ω → ℝ := fun s => if isA s = true then 1 else 0
    have hind_harm : ∀ s : Ω, matVec Q indA s = 0 := by
      intro s
      unfold matVec
      rw [hsum_split]
      have hB_zero : ∑ t ∈ sB, Q s t * indA t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht' : isA t = false := (Finset.mem_filter.mp ht).2
          dsimp only [indA]
          rw [ht']
          simp only [Bool.false_eq_true, ite_false, mul_zero]
      rw [hB_zero, add_zero]
      have hA_eq : ∑ t ∈ sA, Q s t * indA t = ∑ t ∈ sA, Q s t :=
        Finset.sum_congr rfl fun t ht => by
          dsimp only [indA]
          rw [(Finset.mem_filter.mp ht).2, if_pos rfl, mul_one]
      rw [hA_eq]
      cases hs_case : isA s
      · refine Finset.sum_eq_zero fun t ht => ?_
        have hsB : s ∈ sB := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_case⟩
        have hts : Q t s = 0 := hcross0 t ht s hsB
        have hdb_ts : π s * Q s t = 0 := by rw [hdb s t, hts, mul_zero]
        rcases mul_eq_zero.mp hdb_ts with hπz | hqz
        · linarith [hπ_pos s]
        · exact hqz
      · have hsA : s ∈ sA := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_case⟩
        have htot : (∑ t ∈ sA, Q s t) + (∑ t ∈ sB, Q s t) = 0 := by
          rw [← hsum_split (fun t => Q s t), hQ.2 s]
        have hB0 : ∑ t ∈ sB, Q s t = 0 := Finset.sum_eq_zero fun t ht => hcross0 s hsA t ht
        linarith
    rcases hirred indA hind_harm with ⟨c, hc⟩
    rcases hA_ne with ⟨s0, hs0⟩
    rcases hB_ne with ⟨t0, ht0⟩
    have hc1 := hc s0
    have hc2 := hc t0
    dsimp only [indA] at hc1 hc2
    rw [hs0, if_pos rfl] at hc1
    rw [ht0] at hc2
    simp only [Bool.false_eq_true, ite_false] at hc2
    linarith
  -- Attained extrema of `x` on `sA` and `y` on `sB`
  rcases Finset.exists_min_image sA x hsA_ne with ⟨iMin, hiMin, hx_min⟩
  rcases Finset.exists_max_image sA x hsA_ne with ⟨iMax, hiMax, hx_max⟩
  rcases Finset.exists_min_image sB y hsB_ne with ⟨jMin, hjMin, hy_min⟩
  rcases Finset.exists_max_image sB y hsB_ne with ⟨jMax, hjMax, hy_max⟩
  have hx_int := inner_interval_subset hμ_pos hμ_sum hμ_mean hμ_var hx_min hx_max
  have hy_int := inner_interval_subset hν_pos hν_sum hν_mean hν_var hy_min hy_max
  set Lx := x iMin
  set Rx := x iMax
  set Ly := y jMin
  set Ry := y jMax
  -- Pointwise bounds on `m_a(x_i)` and `m_b(y_j)` from nonnegativity of `Q`
  have hma_bounds : ∀ s ∈ sA, Ly * (κ0 + κx * x s) ≤ κy + κxy * x s ∧
      κy + κxy * x s ≤ Ry * (κ0 + κx * x s) := by
    intro s hs
    have hsA' : isA s = true := (Finset.mem_filter.mp hs).2
    rw [← hka s hsA', ← hma s hsA', Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun t ht => ?_, Finset.sum_le_sum fun t ht => ?_⟩
    · have hne : s ≠ t := by
        intro h; subst h
        have hfalse : isA s = false := (Finset.mem_filter.mp ht).2
        rw [hsA'] at hfalse; exact Bool.noConfusion hfalse
      have hq : 0 ≤ Q s t := hQ.1 s t hne
      have hy_le : Ly ≤ y t := hy_min t ht
      calc Ly * Q s t = Q s t * Ly := mul_comm _ _
        _ ≤ Q s t * y t := mul_le_mul_of_nonneg_left hy_le hq
    · have hne : s ≠ t := by
        intro h; subst h
        have hfalse : isA s = false := (Finset.mem_filter.mp ht).2
        rw [hsA'] at hfalse; exact Bool.noConfusion hfalse
      have hq : 0 ≤ Q s t := hQ.1 s t hne
      have hy_le : y t ≤ Ry := hy_max t ht
      calc Q s t * y t ≤ Q s t * Ry := mul_le_mul_of_nonneg_left hy_le hq
        _ = Ry * Q s t := mul_comm _ _
  have hmb_bounds : ∀ t ∈ sB, Lx * (κ0 + κy * y t) ≤ κx + κxy * y t ∧
      κx + κxy * y t ≤ Rx * (κ0 + κy * y t) := by
    intro t ht
    have htB' : isA t = false := (Finset.mem_filter.mp ht).2
    have hαβ_pos : 0 < α / β := div_pos hα hβ
    have hraw_lo : Lx * (kb0 + kby * y t) ≤ mb0 + mby * y t := by
      rw [← hkb t htB', ← hmb t htB', Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hne : t ≠ s := by
        intro h; subst h
        have htrue : isA t = true := (Finset.mem_filter.mp hs).2
        rw [htB'] at htrue; exact Bool.noConfusion htrue
      have hq : 0 ≤ Q t s := hQ.1 t s hne
      have hx_le : Lx ≤ x s := hx_min s hs
      calc Lx * Q t s = Q t s * Lx := mul_comm _ _
        _ ≤ Q t s * x s := mul_le_mul_of_nonneg_left hx_le hq
    have hraw_hi : mb0 + mby * y t ≤ Rx * (kb0 + kby * y t) := by
      rw [← hkb t htB', ← hmb t htB', Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hne : t ≠ s := by
        intro h; subst h
        have htrue : isA t = true := (Finset.mem_filter.mp hs).2
        rw [htB'] at htrue; exact Bool.noConfusion htrue
      have hq : 0 ≤ Q t s := hQ.1 t s hne
      have hx_le : x s ≤ Rx := hx_max s hs
      calc Q t s * x s ≤ Q t s * Rx := mul_le_mul_of_nonneg_left hx_le hq
        _ = Rx * Q t s := mul_comm _ _
    rw [hkb0, hkby, hmb0, hmby] at hraw_lo hraw_hi
    refine ⟨?_, ?_⟩
    · have h1 : (α / β) * (Lx * (κ0 + κy * y t)) ≤ (α / β) * (κx + κxy * y t) := by
        convert hraw_lo using 1 <;> ring
      exact le_of_mul_le_mul_left h1 hαβ_pos
    · have h1 : (α / β) * (κx + κxy * y t) ≤ (α / β) * (Rx * (κ0 + κy * y t)) := by
        convert hraw_hi using 1 <;> ring
      exact le_of_mul_le_mul_left h1 hαβ_pos
  -- Strip nonnegativity on `[Lx, Rx] × Iy` and `Ix × [Ly, Ry]`
  have hstrip_x : ∀ u v : ℝ, Lx ≤ u → u ≤ Rx → -1 / Ry ≤ v → v ≤ -1 / Ly →
      0 ≤ binaryKernel κ0 κx κy κxy u v := fun u v huL huR hvL hvR =>
    binaryKernel_strip_nonneg_x (by linarith [hx_int.1, hx_int.2.1]) hy_int.1 hy_int.2.1
      huL huR hvL hvR (hma_bounds iMin hiMin).1 (hma_bounds iMin hiMin).2
      (hma_bounds iMax hiMax).1 (hma_bounds iMax hiMax).2
  have hstrip_y : ∀ u v : ℝ, -1 / Rx ≤ u → u ≤ -1 / Lx → Ly ≤ v → v ≤ Ry →
      0 ≤ binaryKernel κ0 κx κy κxy u v := by
    intro u v huL huR hvL hvR
    have hsym : binaryKernel κ0 κx κy κxy u v = binaryKernel κ0 κy κx κxy v u := by
      unfold binaryKernel; ring
    rw [hsym]
    exact binaryKernel_strip_nonneg_x (by linarith [hy_int.1, hy_int.2.1]) hx_int.1 hx_int.2.1
      hvL hvR huL huR (hmb_bounds jMin hjMin).1 (hmb_bounds jMin hjMin).2
      (hmb_bounds jMax hjMax).1 (hmb_bounds jMax hjMax).2
  -- Internal drift identities and CTMC maximum principle at extrema (eq. `eq:binary-internal-drift`)
  have hDa_formula : ∀ s ∈ sA, ha0 + ha1 * x s + (κ0 + κx * x s) * x s =
      ∑ t ∈ sA, Q s t * (x t - x s) := by
    intro s hs
    have hsA' : isA s = true := (Finset.mem_filter.mp hs).2
    rw [← hha s hsA', ← hka s hsA']
    unfold matVec
    rw [hsum_split]
    have hB0 : ∑ t ∈ sB, Q s t * x t = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hx_supp t (Finset.mem_filter.mp ht).2, mul_zero]
    rw [hB0, add_zero]
    have hrow : ∑ t ∈ sB, Q s t = -(∑ t ∈ sA, Q s t) := by
      have htot := hQ.2 s
      rw [hsum_split] at htot
      linarith
    rw [hrow]
    calc (∑ t ∈ sA, Q s t * x t) + -(∑ t ∈ sA, Q s t) * x s
        = (∑ t ∈ sA, Q s t * x t) - ∑ t ∈ sA, Q s t * x s := by
            rw [neg_mul, ← sub_eq_add_neg, Finset.sum_mul]
      _ = ∑ t ∈ sA, Q s t * (x t - x s) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
  have hDb_formula : ∀ t ∈ sB, hb0 + hb1 * y t + (α / β) * (κ0 + κy * y t) * y t =
      ∑ s ∈ sB, Q t s * (y s - y t) := by
    intro t ht
    have htB' : isA t = false := (Finset.mem_filter.mp ht).2
    have hkb' : (α / β) * (κ0 + κy * y t) = ∑ s ∈ sA, Q t s := by
      rw [hkb t htB', hkb0, hkby]; ring
    rw [← hhb t htB', hkb']
    unfold matVec
    rw [hsum_split]
    have hA0 : ∑ s ∈ sA, Q t s * y s = 0 :=
      Finset.sum_eq_zero fun s hs => by rw [hy_supp s (Finset.mem_filter.mp hs).2, mul_zero]
    rw [hA0, zero_add]
    have hrow : ∑ s ∈ sA, Q t s = -(∑ s ∈ sB, Q t s) := by
      have htot := hQ.2 t
      rw [hsum_split] at htot
      linarith
    rw [hrow]
    calc (∑ s ∈ sB, Q t s * y s) + -(∑ s ∈ sB, Q t s) * y t
        = (∑ s ∈ sB, Q t s * y s) - ∑ s ∈ sB, Q t s * y t := by
            rw [neg_mul, ← sub_eq_add_neg, Finset.sum_mul]
      _ = ∑ s ∈ sB, Q t s * (y s - y t) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
  have hDa_mean : ha0 + κx = 0 := by
    have h0 : ∑ s ∈ sA, π s * (ha0 + ha1 * x s + (κ0 + κx * x s) * x s) = 0 := by
      have h1 : ∑ s ∈ sA, π s * (ha0 + ha1 * x s + (κ0 + κx * x s) * x s) =
          ∑ s ∈ sA, ∑ t ∈ sA, π s * Q s t * (x t - x s) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hDa_formula s hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1]
      have hswap : ∑ s ∈ sA, ∑ t ∈ sA, π s * Q s t * (x t - x s) =
          -(∑ s ∈ sA, ∑ t ∈ sA, π s * Q s t * (x t - x s)) := by
        calc ∑ s ∈ sA, ∑ t ∈ sA, π s * Q s t * (x t - x s)
            = ∑ s ∈ sA, ∑ t ∈ sA, π t * Q t s * (x t - x s) :=
                Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hdb s t]
          _ = ∑ t ∈ sA, ∑ s ∈ sA, π t * Q t s * (x t - x s) := Finset.sum_comm
          _ = -(∑ t ∈ sA, ∑ s ∈ sA, π t * Q t s * (x s - x t)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun s _ => by ring
      linarith
    have h2 : ∑ s ∈ sA, π s * (ha0 + ha1 * x s + (κ0 + κx * x s) * x s) = α * (ha0 + κx) := by
      calc ∑ s ∈ sA, π s * (ha0 + ha1 * x s + (κ0 + κx * x s) * x s)
          = ha0 * (∑ s ∈ sA, π s) + (ha1 + κ0) * (∑ s ∈ sA, π s * x s) +
            κx * (∑ s ∈ sA, π s * x s ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = α * (ha0 + κx) := by rw [hx_mean, hx_var]; ring
    have hmul0 : α * (ha0 + κx) = 0 := by rw [← h2, h0]
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hα)
  have hDb_mean : hb0 + (α / β) * κy = 0 := by
    have h0 : ∑ t ∈ sB, π t * (hb0 + hb1 * y t + (α / β) * (κ0 + κy * y t) * y t) = 0 := by
      have h1 : ∑ t ∈ sB, π t * (hb0 + hb1 * y t + (α / β) * (κ0 + κy * y t) * y t) =
          ∑ t ∈ sB, ∑ s ∈ sB, π t * Q t s * (y s - y t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hDb_formula t ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1]
      have hswap : ∑ t ∈ sB, ∑ s ∈ sB, π t * Q t s * (y s - y t) =
          -(∑ t ∈ sB, ∑ s ∈ sB, π t * Q t s * (y s - y t)) := by
        calc ∑ t ∈ sB, ∑ s ∈ sB, π t * Q t s * (y s - y t)
            = ∑ t ∈ sB, ∑ s ∈ sB, π s * Q s t * (y s - y t) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by rw [hdb t s]
          _ = ∑ s ∈ sB, ∑ t ∈ sB, π s * Q s t * (y s - y t) := Finset.sum_comm
          _ = -(∑ s ∈ sB, ∑ t ∈ sB, π s * Q s t * (y t - y s)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have h2 : ∑ t ∈ sB, π t * (hb0 + hb1 * y t + (α / β) * (κ0 + κy * y t) * y t) =
        β * (hb0 + (α / β) * κy) := by
      calc ∑ t ∈ sB, π t * (hb0 + hb1 * y t + (α / β) * (κ0 + κy * y t) * y t)
          = hb0 * (∑ t ∈ sB, π t) + (hb1 + (α / β) * κ0) * (∑ t ∈ sB, π t * y t) +
            ((α / β) * κy) * (∑ t ∈ sB, π t * y t ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = β * (hb0 + (α / β) * κy) := by rw [hy_mean, hy_var]; ring
    have hmul0 : β * (hb0 + (α / β) * κy) = 0 := by rw [← h2, h0]
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hβ)
  have hDa_max : ha0 + ha1 * Rx + (κ0 + κx * Rx) * Rx ≤ 0 := by
    rw [hDa_formula iMax hiMax]
    refine Finset.sum_nonpos fun t ht => ?_
    by_cases h : iMax = t
    · subst h; simp only [sub_self, mul_zero, le_refl]
    · exact mul_nonpos_of_nonneg_of_nonpos (hQ.1 iMax t h) (sub_nonpos.mpr (hx_max t ht))
  have hDa_min : 0 ≤ ha0 + ha1 * Lx + (κ0 + κx * Lx) * Lx := by
    rw [hDa_formula iMin hiMin]
    refine Finset.sum_nonneg fun t ht => ?_
    by_cases h : iMin = t
    · subst h; simp only [sub_self, mul_zero, le_refl]
    · exact mul_nonneg (hQ.1 iMin t h) (sub_nonneg.mpr (hx_min t ht))
  have hDb_max : hb0 + hb1 * Ry + (α / β) * (κ0 + κy * Ry) * Ry ≤ 0 := by
    rw [hDb_formula jMax hjMax]
    refine Finset.sum_nonpos fun s hs => ?_
    by_cases h : jMax = s
    · subst h; simp only [sub_self, mul_zero, le_refl]
    · exact mul_nonpos_of_nonneg_of_nonpos (hQ.1 jMax s h) (sub_nonpos.mpr (hy_max s hs))
  have hDb_min : 0 ≤ hb0 + hb1 * Ly + (α / β) * (κ0 + κy * Ly) * Ly := by
    rw [hDb_formula jMin hjMin]
    refine Finset.sum_nonneg fun s hs => ?_
    by_cases h : jMin = s
    · subst h; simp only [sub_self, mul_zero, le_refl]
    · exact mul_nonneg (hQ.1 jMin s h) (sub_nonneg.mpr (hy_min s hs))
  -- Helper: from `x_* ∈ {Lx, Rx}` and `y_* ∈ {Ly, Ry}` with `H(x_*, y_*) ≥ 0`, assemble `(xP, yP)`
  have h_assemble : ∀ xP yP : ℝ, 0 < xP → 0 < yP →
      0 ≤ binaryKernel κ0 κx κy κxy xP yP →
      0 ≤ binaryKernel κ0 κx κy κxy xP (-1 / yP) →
      0 ≤ binaryKernel κ0 κx κy κxy (-1 / xP) yP →
      0 ≤ binaryKernel κ0 κx κy κxy (-1 / xP) (-1 / yP) →
      ha0 + ha1 * xP + (κ0 + κx * xP) * xP ≤ 0 →
      hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP ≤ 0 →
      ∃ (Q' : Fin 4 → Fin 4 → ℝ) (π' : Fin 4 → ℝ) (xP' yP' : ℝ),
        0 < xP' ∧ 0 < yP' ∧
        IsRowGenerator Q' ∧
        (∀ i : Fin 4, 0 < π' i) ∧
        (∑ i : Fin 4, π' i = 1) ∧
        IsDetailedBalance Q' π' ∧
        IsStationary Q' π' ∧
        (∀ cA u cB v : ℝ,
          let f : Ω → ℝ := fun s => if isA s = true then cA + u * x s else cB + v * y s
          let f' := evalFour xP' yP' cA u cB v
          (∀ i : Fin 4,
            matVec Q' f' i =
              evalFour xP' yP'
                (u * ha0 + (cB - cA) * κ0 + v * κy)
                (u * ha1 + (cB - cA) * κx + v * κxy)
                (v * hb0 + (cA - cB) * kb0 + u * mb0)
                (v * hb1 + (cA - cB) * kby + u * mby) i) ∧
          (∀ cA' u' cB' v' : ℝ,
            let g : Ω → ℝ := fun s => if isA s = true then cA' + u' * x s else cB' + v' * y s
            piInner π' f' (evalFour xP' yP' cA' u' cB' v') = piInner π f g)) ∧
        (∀ f' : Fin 4 → ℝ, (∀ i : Fin 4, matVec Q' f' i = 0) →
          ∃ c : ℝ, ∀ i : Fin 4, f' i = c) := by
    intro xP yP hxP hyP hpp hpm hmp hmm hDap hDbp
    have hcore := compressed_four_state_properties hα hβ hαβ hxP hyP hpp hpm hmp hmm
      hDa_mean hDb_mean hDap hDbp
    refine ⟨compressedQ α β κ0 κx κy κxy ha0 ha1 hb0 hb1 xP yP,
      compressedPi α β xP yP, xP, yP, hxP, hyP,
      hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, ?_, ?_⟩
    · intro cA u cB v
      refine ⟨fun i => ?_, fun cA' u' cB' v' => ?_⟩
      · rw [hkb0, hkby, hmb0, hmby]
        exact hcore.2.2.2.2.2.1 cA u cB v i
      · intro g
        dsimp only [g]
        rw [hcore.2.2.2.2.2.2 cA u cB v cA' u' cB' v']
        unfold piInner
        dsimp only
        rw [hsum_split]
        have hA_part : ∑ s ∈ sA, π s * (if isA s = true then cA + u * x s else cB + v * y s) *
            (if isA s = true then cA' + u' * x s else cB' + v' * y s) =
            α * (cA * cA' + u * u') := by
          have h1 : ∑ s ∈ sA, π s * (if isA s = true then cA + u * x s else cB + v * y s) *
              (if isA s = true then cA' + u' * x s else cB' + v' * y s) =
              ∑ s ∈ sA, π s * (cA + u * x s) * (cA' + u' * x s) :=
            Finset.sum_congr rfl fun s hs => by
              rw [(Finset.mem_filter.mp hs).2, if_pos rfl, if_pos rfl]
          rw [h1]
          calc ∑ s ∈ sA, π s * (cA + u * x s) * (cA' + u' * x s)
              = (cA * cA') * (∑ s ∈ sA, π s) + (cA * u' + u * cA') * (∑ s ∈ sA, π s * x s) +
                (u * u') * (∑ s ∈ sA, π s * x s ^ 2) := by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ => by ring
            _ = α * (cA * cA' + u * u') := by rw [hx_mean, hx_var]; ring
        have hB_part : ∑ s ∈ sB, π s * (if isA s = true then cA + u * x s else cB + v * y s) *
            (if isA s = true then cA' + u' * x s else cB' + v' * y s) =
            β * (cB * cB' + v * v') := by
          have h1 : ∑ s ∈ sB, π s * (if isA s = true then cA + u * x s else cB + v * y s) *
              (if isA s = true then cA' + u' * x s else cB' + v' * y s) =
              ∑ s ∈ sB, π s * (cB + v * y s) * (cB' + v' * y s) :=
            Finset.sum_congr rfl fun s hs => by
              have hsf := (Finset.mem_filter.mp hs).2
              rw [hsf]
              simp only [Bool.false_eq_true, ite_false]
          rw [h1]
          calc ∑ s ∈ sB, π s * (cB + v * y s) * (cB' + v' * y s)
              = (cB * cB') * (∑ s ∈ sB, π s) + (cB * v' + v * cB') * (∑ s ∈ sB, π s * y s) +
                (v * v') * (∑ s ∈ sB, π s * y s ^ 2) := by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ => by ring
            _ = β * (cB * cB' + v * v') := by rw [hy_mean, hy_var]; ring
        rw [hA_part, hB_part]
    · -- Irreducibility via bijectivity of `evalFour` and intertwining with `Q`
      intro f' hf'
      have hx_diff : xP - (-1 / xP) ≠ 0 := by
        have : -1 / xP < 0 := div_neg_of_neg_of_pos (by norm_num) hxP
        linarith
      have hy_diff : yP - (-1 / yP) ≠ 0 := by
        have : -1 / yP < 0 := div_neg_of_neg_of_pos (by norm_num) hyP
        linarith
      let u := (f' 0 - f' 1) / (xP - (-1 / xP))
      let cA := f' 0 - u * xP
      let v := (f' 2 - f' 3) / (yP - (-1 / yP))
      let cB := f' 2 - v * yP
      have hf'_eq : f' = evalFour xP yP cA u cB v := by
        ext i
        fin_cases i
        · change f' 0 = cA + u * xP; dsimp only [cA, u]; ring
        · change f' 1 = cA + u * (-1 / xP); dsimp only [cA, u]
          have h1 : (f' 0 - f' 1) / (xP - (-1 / xP)) * (xP - (-1 / xP)) = f' 0 - f' 1 :=
            div_mul_cancel₀ _ hx_diff
          have h2 : f' 0 - (f' 0 - f' 1) / (xP - -1 / xP) * xP +
              (f' 0 - f' 1) / (xP - -1 / xP) * (-1 / xP) =
              f' 0 - (f' 0 - f' 1) / (xP - -1 / xP) * (xP - -1 / xP) := by ring
          linarith only [h1, h2]
        · change f' 2 = cB + v * yP; dsimp only [cB, v]; ring
        · change f' 3 = cB + v * (-1 / yP); dsimp only [cB, v]
          have h1 : (f' 2 - f' 3) / (yP - (-1 / yP)) * (yP - (-1 / yP)) = f' 2 - f' 3 :=
            div_mul_cancel₀ _ hy_diff
          have h2 : f' 2 - (f' 2 - f' 3) / (yP - -1 / yP) * yP +
              (f' 2 - f' 3) / (yP - -1 / yP) * (-1 / yP) =
              f' 2 - (f' 2 - f' 3) / (yP - -1 / yP) * (yP - -1 / yP) := by ring
          linarith only [h1, h2]
      have himg := hcore.2.2.2.2.2.1 cA u cB v
      have h0 : evalFour xP yP
          (u * ha0 + (cB - cA) * κ0 + v * κy)
          (u * ha1 + (cB - cA) * κx + v * κxy)
          (v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx))
          (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) = fun _ => 0 := by
        ext i
        rw [← himg i, ← hf'_eq, hf' i]
      have hc1 : u * ha1 + (cB - cA) * κx + v * κxy = 0 := by
        have e0 := congrFun h0 0
        have e1 := congrFun h0 1
        dsimp only [evalFour] at e0 e1
        have hdiff : (u * ha1 + (cB - cA) * κx + v * κxy) * (xP - (-1 / xP)) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h | h
        · exact h
        · exact (hx_diff h).elim
      have hc0 : u * ha0 + (cB - cA) * κ0 + v * κy = 0 := by
        have e0 := congrFun h0 0
        dsimp only [evalFour] at e0
        rw [hc1, zero_mul, add_zero] at e0
        exact e0
      have hc3 : v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy) = 0 := by
        have e2 := congrFun h0 2
        have e3 := congrFun h0 3
        dsimp only [evalFour] at e2 e3
        have hdiff : (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) *
            (yP - (-1 / yP)) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h | h
        · exact h
        · exact (hy_diff h).elim
      have hc2 : v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx) = 0 := by
        have e2 := congrFun h0 2
        dsimp only [evalFour] at e2
        rw [hc3, zero_mul, add_zero] at e2
        exact e2
      let f : Ω → ℝ := fun s => if isA s = true then cA + u * x s else cB + v * y s
      have hf_harm : ∀ s : Ω, matVec Q f s = 0 := by
        intro s
        unfold matVec
        rw [hsum_split]
        have hA_eval : ∑ t ∈ sA, Q s t * f t = cA * (∑ t ∈ sA, Q s t) + u * (∑ t ∈ sA, Q s t * x t) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only [f]
          rw [(Finset.mem_filter.mp ht).2, if_pos rfl]
          ring
        have hB_eval : ∑ t ∈ sB, Q s t * f t = cB * (∑ t ∈ sB, Q s t) + v * (∑ t ∈ sB, Q s t * y t) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only [f]
          have htf := (Finset.mem_filter.mp ht).2
          rw [htf]
          simp only [Bool.false_eq_true, ite_false]
          ring
        rw [hA_eval, hB_eval]
        have hrow : (∑ t ∈ sA, Q s t) + (∑ t ∈ sB, Q s t) = 0 := by
          rw [← hsum_split (fun t => Q s t), hQ.2 s]
        cases hs : isA s
        · have hQyt : ∑ t ∈ sB, Q s t * y t = hb0 + hb1 * y s := by
            have h1 := hhb s hs
            unfold matVec at h1
            rw [hsum_split] at h1
            have hA0 : ∑ t ∈ sA, Q s t * y t = 0 :=
              Finset.sum_eq_zero fun t ht => by rw [hy_supp t (Finset.mem_filter.mp ht).2, mul_zero]
            linarith
          rw [hQyt, hkb s hs, hmb s hs, hkb0, hkby, hmb0, hmby]
          have hsub : ∑ t ∈ sB, Q s t = -(∑ t ∈ sA, Q s t) := by linarith
          rw [hsub, hkb s hs, hkb0, hkby]
          calc cA * ((α / β) * κ0 + (α / β) * κy * y s) + u * ((α / β) * κx + (α / β) * κxy * y s) +
              (cB * -((α / β) * κ0 + (α / β) * κy * y s) + v * (hb0 + hb1 * y s))
              = (v * hb0 + (cA - cB) * ((α / β) * κ0) + u * ((α / β) * κx)) +
                (v * hb1 + (cA - cB) * ((α / β) * κy) + u * ((α / β) * κxy)) * y s := by ring
            _ = 0 := by rw [hc2, hc3]; ring
        · have hQxs : ∑ t ∈ sA, Q s t * x t = ha0 + ha1 * x s := by
            have h1 := hha s hs
            unfold matVec at h1
            rw [hsum_split] at h1
            have hB0 : ∑ t ∈ sB, Q s t * x t = 0 :=
              Finset.sum_eq_zero fun t ht => by rw [hx_supp t (Finset.mem_filter.mp ht).2, mul_zero]
            linarith
          rw [hQxs, hka s hs, hma s hs]
          have hsub : ∑ t ∈ sA, Q s t = -(∑ t ∈ sB, Q s t) := by linarith
          rw [hsub, hka s hs]
          calc cA * -(κ0 + κx * x s) + u * (ha0 + ha1 * x s) +
              (cB * (κ0 + κx * x s) + v * (κy + κxy * x s))
              = (u * ha0 + (cB - cA) * κ0 + v * κy) +
                (u * ha1 + (cB - cA) * κx + v * κxy) * x s := by ring
            _ = 0 := by rw [hc0, hc1]; ring
      rcases hirred f hf_harm with ⟨c, hc⟩
      have hfu : u = 0 := by
        have h1 := hc iMax
        have h2 := hc iMin
        dsimp only [f] at h1 h2
        rw [(Finset.mem_filter.mp hiMax).2, if_pos rfl] at h1
        rw [(Finset.mem_filter.mp hiMin).2, if_pos rfl] at h2
        have hdiff : Rx - Lx ≠ 0 := by linarith [hx_int.1, hx_int.2.1]
        have hmul : u * (Rx - Lx) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hu | hr
        · exact hu
        · exact (hdiff hr).elim
      have hfv : v = 0 := by
        have h1 := hc jMax
        have h2 := hc jMin
        dsimp only [f] at h1 h2
        rw [(Finset.mem_filter.mp hjMax).2] at h1
        rw [(Finset.mem_filter.mp hjMin).2] at h2
        simp only [Bool.false_eq_true, ite_false] at h1 h2
        have hdiff : Ry - Ly ≠ 0 := by linarith [hy_int.1, hy_int.2.1]
        have hmul : v * (Ry - Ly) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hv | hr
        · exact hv
        · exact (hdiff hr).elim
      have hcA : cA = c := by
        have h1 := hc iMax
        dsimp only [f] at h1
        rw [(Finset.mem_filter.mp hiMax).2, if_pos rfl, hfu, zero_mul, add_zero] at h1
        exact h1
      have hcB : cB = c := by
        have h1 := hc jMax
        dsimp only [f] at h1
        rw [(Finset.mem_filter.mp hjMax).2] at h1
        simp only [Bool.false_eq_true, ite_false, hfv, zero_mul, add_zero] at h1
        exact h1
      refine ⟨c, fun i => ?_⟩
      rw [hf'_eq]
      fin_cases i <;> simp only [evalFour, hfu, hfv, hcA, hcB, zero_mul, add_zero]
  -- Select a positive outer corner `(x_*, y_*)` and build the two reciprocal replacement pairs
  have hDa_from_neg : ∀ xP : ℝ, 0 < xP → -1 / xP = Lx →
      ha0 + ha1 * xP + (κ0 + κx * xP) * xP ≤ 0 := by
    intro xP hxP hLx_eq
    have hmom := replacement_pair_moments hxP
    have hbal : (1 / (1 + xP ^ 2)) * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) +
        (xP ^ 2 / (1 + xP ^ 2)) * (ha0 + ha1 * (-1 / xP) + (κ0 + κx * (-1 / xP)) * (-1 / xP)) = 0 := by
      have hexp : (1 / (1 + xP ^ 2)) * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) +
          (xP ^ 2 / (1 + xP ^ 2)) * (ha0 + ha1 * (-1 / xP) + (κ0 + κx * (-1 / xP)) * (-1 / xP)) =
          ha0 * (1 / (1 + xP ^ 2) + xP ^ 2 / (1 + xP ^ 2)) +
          (ha1 + κ0) * (1 / (1 + xP ^ 2) * xP + xP ^ 2 / (1 + xP ^ 2) * (-1 / xP)) +
          κx * (1 / (1 + xP ^ 2) * xP ^ 2 + xP ^ 2 / (1 + xP ^ 2) * (-1 / xP) ^ 2) := by ring
      rw [hexp, hmom.2.2.2.1, hmom.2.2.2.2.1, hmom.2.2.2.2.2.1]
      linarith
    rw [hLx_eq] at hbal
    have h1 : 0 ≤ (xP ^ 2 / (1 + xP ^ 2)) * (ha0 + ha1 * Lx + (κ0 + κx * Lx) * Lx) :=
      mul_nonneg (le_of_lt hmom.2.2.1) hDa_min
    have h2 : (1 / (1 + xP ^ 2)) * (ha0 + ha1 * xP + (κ0 + κx * xP) * xP) ≤ 0 := by
      linarith only [hbal, h1]
    nlinarith only [hmom.2.1, h2]
  have hDb_from_neg : ∀ yP : ℝ, 0 < yP → -1 / yP = Ly →
      hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP ≤ 0 := by
    intro yP hyP hLy_eq
    have hmom := replacement_pair_moments hyP
    have hbal : (1 / (1 + yP ^ 2)) * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) +
        (yP ^ 2 / (1 + yP ^ 2)) * (hb0 + hb1 * (-1 / yP) + (α / β) * (κ0 + κy * (-1 / yP)) * (-1 / yP)) = 0 := by
      have hexp : (1 / (1 + yP ^ 2)) * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) +
          (yP ^ 2 / (1 + yP ^ 2)) * (hb0 + hb1 * (-1 / yP) + (α / β) * (κ0 + κy * (-1 / yP)) * (-1 / yP)) =
          hb0 * (1 / (1 + yP ^ 2) + yP ^ 2 / (1 + yP ^ 2)) +
          (hb1 + (α / β) * κ0) * (1 / (1 + yP ^ 2) * yP + yP ^ 2 / (1 + yP ^ 2) * (-1 / yP)) +
          ((α / β) * κy) * (1 / (1 + yP ^ 2) * yP ^ 2 + yP ^ 2 / (1 + yP ^ 2) * (-1 / yP) ^ 2) := by ring
      rw [hexp, hmom.2.2.2.1, hmom.2.2.2.2.1, hmom.2.2.2.2.2.1]
      linarith
    rw [hLy_eq] at hbal
    have h1 : 0 ≤ (yP ^ 2 / (1 + yP ^ 2)) * (hb0 + hb1 * Ly + (α / β) * (κ0 + κy * Ly) * Ly) :=
      mul_nonneg (le_of_lt hmom.2.2.1) hDb_min
    have h2 : (1 / (1 + yP ^ 2)) * (hb0 + hb1 * yP + (α / β) * (κ0 + κy * yP) * yP) ≤ 0 := by
      linarith only [hbal, h1]
    nlinarith only [hmom.2.1, h2]
  have hinv_inv : ∀ t : ℝ, t ≠ 0 → -1 / (-1 / t) = t := fun t ht => by
    have hne : -1 / t ≠ 0 := div_ne_zero (by norm_num) ht
    rw [div_eq_iff hne]
    have h1 : t * (-1 / t) = -1 := by rw [mul_div_assoc', mul_neg_one, neg_div, div_self ht]
    linarith
  rcases exists_positive_outer_corner hx_int.1 hx_int.2.1 hy_int.1 hy_int.2.1 hκ0_pos with
    hLL | hLR | hRL | hRR
  · -- Corner `(Lx, Ly)`: take `xP = -1 / Lx > 0`, `yP = -1 / Ly > 0`
    have hxP : 0 < -1 / Lx := div_pos_of_neg_of_neg (by norm_num) hx_int.1
    have hyP : 0 < -1 / Ly := div_pos_of_neg_of_neg (by norm_num) hy_int.1
    have hxM : -1 / (-1 / Lx) = Lx := hinv_inv Lx (ne_of_lt hx_int.1)
    have hyM : -1 / (-1 / Ly) = Ly := hinv_inv Ly (ne_of_lt hy_int.1)
    refine h_assemble (-1 / Lx) (-1 / Ly) hxP hyP ?_ ?_ ?_ ?_
      (hDa_from_neg _ hxP hxM) (hDb_from_neg _ hyP hyM)
    · exact hstrip_x _ _ (le_trans hx_int.2.2.2.1 hx_int.2.2.2.2.1) hx_int.2.2.2.2.2
        hy_int.2.2.2.2.1 (le_refl _)
    · rw [hyM]
      exact hstrip_y _ _ hx_int.2.2.2.2.1 (le_refl _) (le_refl _) (by linarith only [hy_int.1, hy_int.2.1])
    · rw [hxM]
      exact hstrip_x _ _ (le_refl _) (by linarith only [hx_int.1, hx_int.2.1]) hy_int.2.2.2.2.1 (le_refl _)
    · rw [hxM, hyM]; exact le_of_lt hLL
  · -- Corner `(Lx, Ry)`: take `xP = -1 / Lx > 0`, `yP = Ry > 0`
    have hxP : 0 < -1 / Lx := div_pos_of_neg_of_neg (by norm_num) hx_int.1
    have hxM : -1 / (-1 / Lx) = Lx := hinv_inv Lx (ne_of_lt hx_int.1)
    refine h_assemble (-1 / Lx) Ry hxP hy_int.2.1 ?_ ?_ ?_ ?_
      (hDa_from_neg _ hxP hxM) hDb_max
    · exact hstrip_y _ _ hx_int.2.2.2.2.1 (le_refl _) (by linarith only [hy_int.1, hy_int.2.1]) (le_refl _)
    · exact hstrip_x _ _ (le_trans hx_int.2.2.2.1 hx_int.2.2.2.2.1) hx_int.2.2.2.2.2
        (le_refl _) hy_int.2.2.2.2.1
    · rw [hxM]; exact le_of_lt hLR
    · rw [hxM]
      exact hstrip_x _ _ (le_refl _) (by linarith only [hx_int.1, hx_int.2.1]) (le_refl _) hy_int.2.2.2.2.1
  · -- Corner `(Rx, Ly)`: take `xP = Rx > 0`, `yP = -1 / Ly > 0`
    have hyP : 0 < -1 / Ly := div_pos_of_neg_of_neg (by norm_num) hy_int.1
    have hyM : -1 / (-1 / Ly) = Ly := hinv_inv Ly (ne_of_lt hy_int.1)
    refine h_assemble Rx (-1 / Ly) hx_int.2.1 hyP ?_ ?_ ?_ ?_
      hDa_max (hDb_from_neg _ hyP hyM)
    · exact hstrip_x _ _ (by linarith only [hx_int.1, hx_int.2.1]) (le_refl _) hy_int.2.2.2.2.1 (le_refl _)
    · rw [hyM]; exact le_of_lt hRL
    · exact hstrip_y _ _ (le_refl _) hx_int.2.2.2.2.1
        (le_trans hy_int.2.2.2.1 hy_int.2.2.2.2.1) hy_int.2.2.2.2.2
    · rw [hyM]
      exact hstrip_y _ _ (le_refl _) hx_int.2.2.2.2.1 (le_refl _) (by linarith only [hy_int.1, hy_int.2.1])
  · -- Corner `(Rx, Ry)`: take `xP = Rx > 0`, `yP = Ry > 0`
    refine h_assemble Rx Ry hx_int.2.1 hy_int.2.1 ?_ ?_ ?_ ?_ hDa_max hDb_max
    · exact le_of_lt hRR
    · exact hstrip_x _ _ (by linarith only [hx_int.1, hx_int.2.1]) (le_refl _) (le_refl _) hy_int.2.2.2.2.1
    · exact hstrip_y _ _ (le_refl _) hx_int.2.2.2.2.1 (by linarith only [hy_int.1, hy_int.2.1]) (le_refl _)
    · exact hstrip_x _ _ hx_int.2.2.2.1 (le_trans hx_int.2.2.2.2.1 hx_int.2.2.2.2.2)
        (le_refl _) hy_int.2.2.2.2.1

end CompletePositivityRealizations
