import CompletePositivityRealizations.AffinityAndContraction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Horn five-cycle witness, noisy benchmark threshold, catalytic baseline, and copy-switch lift
(Section 5, Appendices I, J, K)

Formalizes:
- Copositivity of the Horn matrix `W = J_5 - 2 A_5` and its six-category censored extension
  (`horn5_copositive`, `horn6_copositive`, `horn6_ge_neg_one`, Appendix I).
- Six-category benchmark motif matrix `M` (`eq:M`): total mass `1`, strict positive definiteness
  for every `q ∈ (0, 1)` (`benchmarkM_posDef`), and **Proposition J.1
  (`exact_noise_deletion`, `prop:exact-noise-deletion`)**:
  `Δ_cp(M_η) = t_τ [(78/25)(1 - η)^2 - 111/50]_+` for all `q ∈ (0, 1)` and `0 ≤ η ≤ 1`,
  together with the exact CP threshold `η_* = 1 - √(37/52)` and noiseless deficit
  `Δ_cp(M) = (9/10) t_τ`.
- Catalytic four-stage cycle exact `2 × 2` deletion deficit (`deletionDeficit_two_by_two`) and
  negative determinant identity (`catalytic_det_neg`, Appendix J.4, eq. `eq:catalytic-deficit`).
- **Theorem K.1 (`thm:lift`, Appendix K):** algebraic structure of the copy-switch lift
  `Q̃_μ` (conservative, stationary at `π̃ = (π, π)/2`, reciprocal, reversal conjugation
  `Q̃_μ^† = S_± Q̃_μ S_±`, exact entropy-production preservation `σ(Q̃_μ) = σ(Q)`),
  the channel Horn pairings (`c_h^T W c_h = 0`, `d_h^T W d_h = 3/37`, `u^2 = 3/37`),
  and monotonicity / uniform lower bound `v_μ ≥ (3/74) β_{μ̄}(τ)^2` (`eq:liftcertificate`).
-/

namespace CompletePositivityRealizations

open scoped BigOperators

noncomputable section

section HornWitness

/-- Classical 5×5 Horn copositive matrix `W = J_5 - 2 A_5` on the cycle `C_5` (Appendix I). -/
def horn5 : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => -1
  | 1, 0 => -1 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 1  | 1, 4 => 1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1 | 2, 4 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1  | 3, 4 => -1
  | 4, 0 => -1 | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => -1 | 4, 4 => 1

/-- Six-category censored Horn witness (`0` on censoring class `0`, `horn5` on active classes `1..5`). -/
def horn6 : Fin 6 → Fin 6 → ℝ
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0
  | 1, 0 => 0 | 1, 1 => horn5 0 0 | 1, 2 => horn5 0 1 | 1, 3 => horn5 0 2 | 1, 4 => horn5 0 3 | 1, 5 => horn5 0 4
  | 2, 0 => 0 | 2, 1 => horn5 1 0 | 2, 2 => horn5 1 1 | 2, 3 => horn5 1 2 | 2, 4 => horn5 1 3 | 2, 5 => horn5 1 4
  | 3, 0 => 0 | 3, 1 => horn5 2 0 | 3, 2 => horn5 2 1 | 3, 3 => horn5 2 2 | 3, 4 => horn5 2 3 | 3, 5 => horn5 2 4
  | 4, 0 => 0 | 4, 1 => horn5 3 0 | 4, 2 => horn5 3 1 | 4, 3 => horn5 3 2 | 4, 4 => horn5 3 3 | 4, 5 => horn5 3 4
  | 5, 0 => 0 | 5, 1 => horn5 4 0 | 5, 2 => horn5 4 1 | 5, 3 => horn5 4 2 | 5, 4 => horn5 4 3 | 5, 5 => horn5 4 4

lemma horn5_symm : IsSymmetric horn5 := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Core shifted-minimum sum-of-squares identity proving copositivity of the Horn quadratic form:
if `a ≤ b, c, d, e` and `0 ≤ a`, then `Q(a, b, c, d, e) ≥ 0`. -/
lemma horn5_quad_nonneg_of_min {a b c d e : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) (hae : a ≤ e) :
    0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2
      - 2 * (a * b + b * c + c * d + d * e + e * a)
      + 2 * (a * c + a * d + b * d + b * e + c * e) := by
  set d1 := b - a
  set d2 := c - a
  set d3 := d - a
  set d4 := e - a
  have h1 : 0 ≤ d1 := sub_nonneg.mpr hab
  have h2 : 0 ≤ d2 := sub_nonneg.mpr hac
  have h3 : 0 ≤ d3 := sub_nonneg.mpr had
  have h4 : 0 ≤ d4 := sub_nonneg.mpr hae
  have hid : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2
      - 2 * (a * b + b * c + c * d + d * e + e * a)
      + 2 * (a * c + a * d + b * d + b * e + c * e) =
      5 * a ^ 2 + 2 * a * (d1 + d2 + d3 + d4) + (d1 - d2 + d3 - d4) ^ 2 + 4 * d1 * d4 := by
    dsimp only [d1, d2, d3, d4]; ring
  rw [hid]
  have hp1 : 0 ≤ 2 * a * (d1 + d2 + d3 + d4) := mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ 4 * d1 * d4 := mul_nonneg (by linarith) h4
  nlinarith [sq_nonneg a, sq_nonneg (d1 - d2 + d3 - d4)]

/-- **Copositivity of the 5×5 Horn matrix `W = J_5 - 2 A_5` (Appendix I).** -/
theorem horn5_copositive : IsCopositive horn5 := by
  refine ⟨horn5_symm, fun u hu => ?_⟩
  rw [sum_fin5]
  simp only [sum_fin5]
  dsimp only [horn5]
  have hrew :
      u 0 * 1 * u 0 + u 0 * (-1) * u 1 + u 0 * 1 * u 2 + u 0 * 1 * u 3 + u 0 * (-1) * u 4 +
      (u 1 * (-1) * u 0 + u 1 * 1 * u 1 + u 1 * (-1) * u 2 + u 1 * 1 * u 3 + u 1 * 1 * u 4) +
      (u 2 * 1 * u 0 + u 2 * (-1) * u 1 + u 2 * 1 * u 2 + u 2 * (-1) * u 3 + u 2 * 1 * u 4) +
      (u 3 * 1 * u 0 + u 3 * 1 * u 1 + u 3 * (-1) * u 2 + u 3 * 1 * u 3 + u 3 * (-1) * u 4) +
      (u 4 * (-1) * u 0 + u 4 * 1 * u 1 + u 4 * 1 * u 2 + u 4 * (-1) * u 3 + u 4 * 1 * u 4) =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2
      - 2 * (u 0 * u 1 + u 1 * u 2 + u 2 * u 3 + u 3 * u 4 + u 4 * u 0)
      + 2 * (u 0 * u 2 + u 0 * u 3 + u 1 * u 3 + u 1 * u 4 + u 2 * u 4) := by ring
  rw [hrew]
  -- Pick the smallest coordinate among `u 0, ..., u 4` and apply cyclic symmetry
  have hmin : (u 0 ≤ u 1 ∧ u 0 ≤ u 2 ∧ u 0 ≤ u 3 ∧ u 0 ≤ u 4) ∨
      (u 1 ≤ u 2 ∧ u 1 ≤ u 3 ∧ u 1 ≤ u 4 ∧ u 1 ≤ u 0) ∨
      (u 2 ≤ u 3 ∧ u 2 ≤ u 4 ∧ u 2 ≤ u 0 ∧ u 2 ≤ u 1) ∨
      (u 3 ≤ u 4 ∧ u 3 ≤ u 0 ∧ u 3 ≤ u 1 ∧ u 3 ≤ u 2) ∨
      (u 4 ≤ u 0 ∧ u 4 ≤ u 1 ∧ u 4 ≤ u 2 ∧ u 4 ≤ u 3) := by
    by_cases h01 : u 0 ≤ u 1
    · by_cases h02 : u 0 ≤ u 2
      · by_cases h03 : u 0 ≤ u 3
        · by_cases h04 : u 0 ≤ u 4
          · left; exact ⟨h01, h02, h03, h04⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases h34 : u 3 ≤ u 4
          · right; right; right; left; exact ⟨h34, by linarith, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · by_cases h23 : u 2 ≤ u 3
        · by_cases h24 : u 2 ≤ u 4
          · right; right; left; exact ⟨h23, h24, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases h34 : u 3 ≤ u 4
          · right; right; right; left; exact ⟨h34, by linarith, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases h12 : u 1 ≤ u 2
      · by_cases h13 : u 1 ≤ u 3
        · by_cases h14 : u 1 ≤ u 4
          · right; left; exact ⟨h12, h13, h14, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases h34 : u 3 ≤ u 4
          · right; right; right; left; exact ⟨h34, by linarith, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · by_cases h23 : u 2 ≤ u 3
        · by_cases h24 : u 2 ≤ u 4
          · right; right; left; exact ⟨h23, h24, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases h34 : u 3 ≤ u 4
          · right; right; right; left; exact ⟨h34, by linarith, by linarith, by linarith⟩
          · right; right; right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases hmin with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact horn5_quad_nonneg_of_min (hu 0) h1 h2 h3 h4
  · linarith [horn5_quad_nonneg_of_min (hu 1) h1 h2 h3 h4]
  · linarith [horn5_quad_nonneg_of_min (hu 2) h1 h2 h3 h4]
  · linarith [horn5_quad_nonneg_of_min (hu 3) h1 h2 h3 h4]
  · linarith [horn5_quad_nonneg_of_min (hu 4) h1 h2 h3 h4]

/-- Copositivity and `≥ -1` lower bound for the six-category censored Horn witness `horn6`. -/
theorem horn6_copositive_and_bounded :
    IsCopositive horn6 ∧ ∀ i j : Fin 6, -1 ≤ horn6 i j := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro u hu
    rw [Fin.sum_univ_succ]
    have hrow0 : ∑ j : Fin 6, u 0 * horn6 0 j * u j = 0 :=
      Finset.sum_eq_zero fun j _ => by fin_cases j <;> dsimp only [horn6] <;> ring
    rw [hrow0, zero_add]
    have hact : ∑ i : Fin 5, ∑ j : Fin 6, u i.succ * horn6 i.succ j * u j =
        ∑ i : Fin 5, ∑ j : Fin 5, u i.succ * horn5 i j * u j.succ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      have hcol0 : u i.succ * horn6 i.succ 0 * u 0 = 0 := by
        have : horn6 i.succ 0 = 0 := by fin_cases i <;> rfl
        rw [this]; ring
      rw [hcol0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : horn6 i.succ j.succ = horn5 i j := by fin_cases i <;> fin_cases j <;> rfl
      rw [heq]
    rw [hact]
    exact horn5_copositive.2 (fun i => u i.succ) (fun i => hu i.succ)
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp only [horn6, horn5] <;> norm_num

end HornWitness

section NoisyBenchmark

/-- Active 5×5 noisy benchmark matrix `R_z = z R + (1 - z) (111/250) J_5` (Appendix J.3),
where `z = (1 - η)^2` and `R = I + (3/5) A_5 + (1/100)(J_5 - I - A_5)`. -/
def benchRz (z : ℝ) : Fin 5 → Fin 5 → ℝ :=
  let α0 : ℝ := 111 / 250
  let dz := z + (1 - z) * α0
  let az := 3 / 5 * z + (1 - z) * α0
  let bz := z / 100 + (1 - z) * α0
  fun i j =>
    match i, j with
    | 0, 0 => dz | 0, 1 => az | 0, 2 => bz | 0, 3 => bz | 0, 4 => az
    | 1, 0 => az | 1, 1 => dz | 1, 2 => az | 1, 3 => bz | 1, 4 => bz
    | 2, 0 => bz | 2, 1 => az | 2, 2 => dz | 2, 3 => az | 2, 4 => bz
    | 3, 0 => bz | 3, 1 => bz | 3, 2 => az | 3, 3 => dz | 3, 4 => az
    | 4, 0 => az | 4, 1 => bz | 4, 2 => bz | 4, 3 => az | 4, 4 => dz

/-- Six-category noisy benchmark motif matrix `M_η` parameterized by `q = e^{-λ τ} ∈ (0, 1)`
and `z = (1 - η)^2 ∈ [0, 1]`, with `λ = 111/5` and `t_τ = (1 - q)^2 / λ`
(eq. `eq:M` and Proposition J.1). -/
def benchM (q z : ℝ) : Fin 6 → Fin 6 → ℝ :=
  let tτ := (1 - q) ^ 2 / (111 / 5)
  let c0 := q * (1 - q) / 10
  fun i j =>
    match i, j with
    | 0, 0 => (1 + q ^ 2) / 2 | 0, 1 => c0 | 0, 2 => c0 | 0, 3 => c0 | 0, 4 => c0 | 0, 5 => c0
    | 1, 0 => c0 | 1, 1 => tτ * benchRz z 0 0 | 1, 2 => tτ * benchRz z 0 1 | 1, 3 => tτ * benchRz z 0 2 | 1, 4 => tτ * benchRz z 0 3 | 1, 5 => tτ * benchRz z 0 4
    | 2, 0 => c0 | 2, 1 => tτ * benchRz z 1 0 | 2, 2 => tτ * benchRz z 1 1 | 2, 3 => tτ * benchRz z 1 2 | 2, 4 => tτ * benchRz z 1 3 | 2, 5 => tτ * benchRz z 1 4
    | 3, 0 => c0 | 3, 1 => tτ * benchRz z 2 0 | 3, 2 => tτ * benchRz z 2 1 | 3, 3 => tτ * benchRz z 2 2 | 3, 4 => tτ * benchRz z 2 3 | 3, 5 => tτ * benchRz z 2 4
    | 4, 0 => c0 | 4, 1 => tτ * benchRz z 3 0 | 4, 2 => tτ * benchRz z 3 1 | 4, 3 => tτ * benchRz z 3 2 | 4, 4 => tτ * benchRz z 3 3 | 4, 5 => tτ * benchRz z 3 4
    | 5, 0 => c0 | 5, 1 => tτ * benchRz z 4 0 | 5, 2 => tτ * benchRz z 4 1 | 5, 3 => tτ * benchRz z 4 2 | 5, 4 => tτ * benchRz z 4 3 | 5, 5 => tτ * benchRz z 4 4

lemma benchM_succ_succ (q z : ℝ) (a b : Fin 5) :
    benchM q z a.succ b.succ = ((1 - q) ^ 2 / (111 / 5)) * benchRz z a b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma benchM_nonneg {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsEntrywiseNonneg (benchM q z) := by
  intro i j
  have ht_nn : 0 ≤ (1 - q) ^ 2 / (111 / 5 : ℝ) := div_nonneg (sq_nonneg _) (by norm_num)
  have hc0_nn : 0 ≤ q * (1 - q) / 10 := by nlinarith
  have hd_nn : 0 ≤ z + (1 - z) * (111 / 250 : ℝ) := by nlinarith
  have ha_nn : 0 ≤ 3 / 5 * z + (1 - z) * (111 / 250 : ℝ) := by nlinarith
  have hb_nn : 0 ≤ z / 100 + (1 - z) * (111 / 250 : ℝ) := by nlinarith
  fin_cases i <;> fin_cases j <;> dsimp only [benchM, benchRz]
  all_goals first
    | (nlinarith [sq_nonneg q])
    | exact hc0_nn
    | exact mul_nonneg ht_nn hd_nn
    | exact mul_nonneg ht_nn ha_nn
    | exact mul_nonneg ht_nn hb_nn

lemma benchM_totalMass (q z : ℝ) : totalMass (benchM q z) = 1 := by
  unfold totalMass
  rw [sum_fin6]
  simp only [sum_fin6]
  dsimp only [benchM, benchRz]
  ring

/-- **Strict positive definiteness of the six-category benchmark matrix `M` (`z = 1`) for every
finite window (`0 < q < 1`, Appendix J.3):** `x^T M x > 0` for every nonzero `x : Fin 6 → ℝ`. -/
theorem benchmarkM_posDef {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : Fin 6 → ℝ}
    (hx : ∃ i : Fin 6, x i ≠ 0) :
    0 < ∑ i : Fin 6, ∑ j : Fin 6, x i * benchM q 1 i j * x j := by
  set tτ := (1 - q) ^ 2 / (111 / 5 : ℝ)
  have ht_pos : 0 < tτ := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  set xbar := (x 1 + x 2 + x 3 + x 4 + x 5) / 5
  set y0 := x 1 - xbar
  set y1 := x 2 - xbar
  set y2 := x 3 - xbar
  set y3 := x 4 - xbar
  set y4 := x 5 - xbar
  -- Exact rational LDL^T sum-of-squares certificate for `(5/3) I_5 + A_5 ⪰ 0`
  have hA5_sos : 0 ≤ 5 / 3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) +
      2 * (y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0) := by
    have hsos :
        5 / 3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) +
        2 * (y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0) =
        5 / 3 * (y0 + 3 / 5 * y1 + 3 / 5 * y4) ^ 2 +
        16 / 15 * (y1 + 15 / 16 * y2 - 9 / 16 * y4) ^ 2 +
        35 / 48 * (y2 + 48 / 35 * y3 + 27 / 35 * y4) ^ 2 +
        31 / 105 * (y3 + 24 / 31 * y4) ^ 2 +
        11 / 93 * y4 ^ 2 := by ring
    rw [hsos]
    positivity
  -- Exact quadratic decomposition `x^T M x = (1/2) x_0^2 + (1/2)(q x_0 + (1-q) xbar)^2 + t_τ y^T R y`
  have hquad_decomp :
      ∑ i : Fin 6, ∑ j : Fin 6, x i * benchM q 1 i j * x j =
      (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 +
      tτ * (99 / 100 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) +
        59 / 100 * (2 * (y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0))) := by
    rw [sum_fin6]
    simp only [sum_fin6]
    dsimp only [benchM, benchRz, tτ, xbar, y0, y1, y2, y3, y4]
    ring
  have hlower :
      (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 +
      tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, x i * benchM q 1 i j * x j := by
    rw [hquad_decomp]
    have hR : 1 / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) ≤
        99 / 100 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) +
        59 / 100 * (2 * (y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hR (le_of_lt ht_pos)
    linarith
  have hpos_lower :
      0 < (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 +
        tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 +
        tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by positivity
    by_contra hle
    have h0 : (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 +
        tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) = 0 := by linarith
    have hterm1_nn : 0 ≤ (1 / 2 : ℝ) * x 0 ^ 2 := by positivity
    have hterm2_nn : 0 ≤ (1 / 2 : ℝ) * (q * x 0 + (1 - q) * xbar) ^ 2 := by positivity
    have hterm3_nn : 0 ≤ tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by positivity
    have hx0 : x 0 = 0 := by
      have h1 : x 0 ^ 2 = 0 := by linarith only [h0, hterm1_nn, hterm2_nn, hterm3_nn]
      exact sq_eq_zero_iff.mp h1
    have hxb : xbar = 0 := by
      have h1 : (q * x 0 + (1 - q) * xbar) ^ 2 = 0 := by
        linarith only [h0, hterm1_nn, hterm2_nn, hterm3_nn]
      have h2 : q * x 0 + (1 - q) * xbar = 0 := sq_eq_zero_iff.mp h1
      rw [hx0, mul_zero, zero_add] at h2
      rcases mul_eq_zero.mp h2 with h1q | hxb'
      · linarith only [hq1, h1q]
      · exact hxb'
    have hysq : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = 0 := by
      have h1 : tτ / 150 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) = 0 := by
        linarith only [h0, hterm1_nn, hterm2_nn, hterm3_nn]
      rcases mul_eq_zero.mp h1 with ht0 | hy0'
      · linarith only [ht_pos, ht0]
      · exact hy0'
    have hy0' : y0 = 0 := sq_eq_zero_iff.mp (by linarith only [hysq, sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4])
    have hy1' : y1 = 0 := sq_eq_zero_iff.mp (by linarith only [hysq, sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4])
    have hy2' : y2 = 0 := sq_eq_zero_iff.mp (by linarith only [hysq, sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4])
    have hy3' : y3 = 0 := sq_eq_zero_iff.mp (by linarith only [hysq, sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4])
    have hy4' : y4 = 0 := sq_eq_zero_iff.mp (by linarith only [hysq, sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4])
    rcases hx with ⟨i, hi⟩
    fin_cases i
    · exact hi (by change x 0 = 0; exact hx0)
    · exact hi (by change x 1 = 0; dsimp only [y0] at hy0'; linarith only [hy0', hxb])
    · exact hi (by change x 2 = 0; dsimp only [y1] at hy1'; linarith only [hy1', hxb])
    · exact hi (by change x 3 = 0; dsimp only [y2] at hy2'; linarith only [hy2', hxb])
    · exact hi (by change x 4 = 0; dsimp only [y3] at hy3'; linarith only [hy3', hxb])
    · exact hi (by change x 5 = 0; dsimp only [y4] at hy4'; linarith only [hy4', hxb])
  linarith

/-- Helper: star vectors `v_i = e_{i-1} + 2 e_i + e_{i+1}` (index `0..4`, sum `4`)
and edge vectors `u_i = e_i + e_{i+1}` (index `0..4`, sum `2`) on `Fin 5` (Appendix J.1). -/
def starVec : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 0
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 1 | 4, 4 => 2

def edgeVec : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 0
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1

/-- Helper: extending a nonnegative active vector `w : Fin 5 → ℝ` with top coordinate `t0 ≥ 0`
yields a nonnegative vector on `Fin 6`. -/
def padTop (t0 : ℝ) (w : Fin 5 → ℝ) : Fin 6 → ℝ
  | 0 => t0
  | 1 => w 0
  | 2 => w 1
  | 3 => w 2
  | 4 => w 3
  | 5 => w 4

lemma padTop_succ (t0 : ℝ) (w : Fin 5 → ℝ) (a : Fin 5) :
    padTop t0 w a.succ = w a := by
  fin_cases a <;> rfl

set_option maxHeartbeats 800000 in
/-- **Proposition J.1 (Exact deletion under uniform motif noise, eq. `eq:exact-noise-deletion`):**
For every `q ∈ (0, 1)` (`t_τ = (1 - q)^2 / (111/5)`) and `0 ≤ η ≤ 1` (`z = (1 - η)^2`):
`Δ_cp(M_η) = t_τ * max(0, (78/25)(1 - η)^2 - 111/50)`.
In particular:
- At `η = 0`, `Δ_cp(M) = (9/10) t_τ`.
- `M_η` is completely positive (`Δ_cp(M_η) = 0`) if and only if `1 - √(37/52) ≤ η`. -/
theorem exact_noise_deletion {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    deletionDeficit (benchM q ((1 - η) ^ 2)) =
      ((1 - q) ^ 2 / (111 / 5 : ℝ)) * max 0 (78 / 25 * (1 - η) ^ 2 - 111 / 50) := by
  set tτ : ℝ := (1 - q) ^ 2 / (111 / 5 : ℝ)
  set z : ℝ := (1 - η) ^ 2
  have hz0 : 0 ≤ z := sq_nonneg _
  have hz1 : z ≤ 1 := by dsimp only [z]; nlinarith
  have ht_pos : 0 < tτ := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have ht_def : (1 - q) ^ 2 / (111 / 5 : ℝ) = tτ := rfl
  have hM_nn : IsEntrywiseNonneg (benchM q z) := benchM_nonneg (le_of_lt hq0) (le_of_lt hq1) hz0 hz1
  have hM_mass : totalMass (benchM q z) = 1 := benchM_totalMass q z
  set c0 := q * (1 - q) / 10
  have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; nlinarith
  -- Compute `-⟨W_Horn, M_η⟩ = t_τ * ((78/25) z - 111/50)`
  have hhorn_val : -matInner horn6 (benchM q z) = tτ * (78 / 25 * z - 111 / 50) := by
    unfold matInner
    rw [sum_fin6]
    simp only [sum_fin6]
    dsimp only [horn6, horn5, benchM, benchRz, tτ]
    ring
  by_cases hz_ge : 37 / 52 ≤ z
  · -- Regime `z ≥ 37/52`: explicit 11-column CP minorant matching the Horn dual
    set α0 : ℝ := 111 / 250
    set dz := z + (1 - z) * α0
    set bz := z / 100 + (1 - z) * α0
    set wStar := tτ * bz
    set wEdge := tτ * ((dz - 6 * bz) / 2)
    set ρz := 2 * dz + 4 * bz
    have hbz_nn : 0 ≤ bz := by dsimp only [bz, α0]; nlinarith
    have hdz6_nn : 0 ≤ (dz - 6 * bz) / 2 := by dsimp only [dz, bz, α0]; nlinarith
    have hwStar_nn : 0 ≤ wStar := mul_nonneg (le_of_lt ht_pos) hbz_nn
    have hwEdge_nn : 0 ≤ wEdge := mul_nonneg (le_of_lt ht_pos) hdz6_nn
    have hρz_ge : 51 / 25 ≤ ρz := by dsimp only [ρz, dz, bz, α0]; nlinarith
    have hρz_pos : 0 < ρz := by linarith
    have hrem_nn : 0 ≤ (1 + q ^ 2) / 2 - 5 * c0 ^ 2 / (tτ * ρz) := by
      have htop_le : 5 * c0 ^ 2 / (tτ * ρz) ≤ 37 * q ^ 2 / 68 := by
        have hden_pos : 0 < tτ * ρz := mul_pos ht_pos hρz_pos
        rw [div_le_iff₀ hden_pos]
        have h1 : 5 * c0 ^ 2 = 37 * q ^ 2 / 68 * (tτ * (51 / 25)) := by
          dsimp only [c0, tτ]; ring
        have h2 : 0 ≤ 37 * q ^ 2 / 68 * tτ := by positivity
        nlinarith
      nlinarith [sq_nonneg q]
    let topS : ℝ := 4 * c0 / (tτ * ρz)
    let topE : ℝ := 2 * c0 / (tτ * ρz)
    let Gstar : Fin 5 → Fin 6 → Fin 6 → ℝ := fun k i j =>
      wStar * (padTop topS (starVec k) i * padTop topS (starVec k) j)
    let Gedge : Fin 5 → Fin 6 → Fin 6 → ℝ := fun k i j =>
      wEdge * (padTop topE (edgeVec k) i * padTop topE (edgeVec k) j)
    let Gdiag : Fin 6 → Fin 6 → ℝ := fun i j =>
      ((1 + q ^ 2) / 2 - 5 * c0 ^ 2 / (tτ * ρz)) *
        ((if i = 0 then (1 : ℝ) else 0) * (if j = 0 then 1 else 0))
    let Gfull : Fin 6 → Fin 6 → ℝ := fun i j =>
      (∑ k : Fin 5, Gstar k i j) + (∑ k : Fin 5, Gedge k i j) + Gdiag i j
    have htopS_nn : 0 ≤ topS := div_nonneg (by linarith) (mul_nonneg (le_of_lt ht_pos) (le_of_lt hρz_pos))
    have htopE_nn : 0 ≤ topE := div_nonneg (by linarith) (mul_nonneg (le_of_lt ht_pos) (le_of_lt hρz_pos))
    have hGfull_cp : IsCompletelyPositive Gfull := by
      have h1 : IsCompletelyPositive (fun i j => ∑ k : Fin 5, Gstar k i j) :=
        IsCompletelyPositive.sum_fin fun k =>
          (IsCompletelyPositive.rankOne fun i => by
            fin_cases i <;> fin_cases k <;> dsimp only [padTop, starVec] <;> first | exact htopS_nn | norm_num).smul hwStar_nn
      have h2 : IsCompletelyPositive (fun i j => ∑ k : Fin 5, Gedge k i j) :=
        IsCompletelyPositive.sum_fin fun k =>
          (IsCompletelyPositive.rankOne fun i => by
            fin_cases i <;> fin_cases k <;> dsimp only [padTop, edgeVec] <;> first | exact htopE_nn | norm_num).smul hwEdge_nn
      have h3 : IsCompletelyPositive Gdiag :=
        (IsCompletelyPositive.rankOne fun i => by split_ifs <;> norm_num).smul hrem_nn
      exact (h1.add h2).add h3
    have htρ_ne : tτ * ρz ≠ 0 := ne_of_gt (mul_pos ht_pos hρz_pos)
    have hG_top : Gfull 0 0 = (1 + q ^ 2) / 2 := by
      dsimp only [Gfull, Gstar, Gedge, Gdiag, padTop, topS, topE]
      rw [sum_fin5, sum_fin5, if_pos rfl]
      have hsum_top : 5 * (wStar * (4 * c0 / (tτ * ρz) * (4 * c0 / (tτ * ρz)))) +
          5 * (wEdge * (2 * c0 / (tτ * ρz) * (2 * c0 / (tτ * ρz)))) = 5 * c0 ^ 2 / (tτ * ρz) := by
        have hcomb : 5 * (wStar * 16) + 5 * (wEdge * 4) = 5 * (tτ * ρz) := by
          dsimp only [wStar, wEdge, ρz]; ring
        rw [eq_div_iff htρ_ne]
        have hcancel : ∀ a : ℝ, a / (tτ * ρz) * (a / (tτ * ρz)) * (tτ * ρz) = a ^ 2 / (tτ * ρz) := fun a => by
          rw [div_mul_div_comm, div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero htρ_ne htρ_ne) htρ_ne]
          ring
        calc (5 * (wStar * (4 * c0 / (tτ * ρz) * (4 * c0 / (tτ * ρz)))) +
              5 * (wEdge * (2 * c0 / (tτ * ρz) * (2 * c0 / (tτ * ρz))))) * (tτ * ρz)
            = (5 * wStar) * ((4 * c0) / (tτ * ρz) * ((4 * c0) / (tτ * ρz)) * (tτ * ρz)) +
              (5 * wEdge) * ((2 * c0) / (tτ * ρz) * ((2 * c0) / (tτ * ρz)) * (tτ * ρz)) := by ring
          _ = (5 * wStar) * ((4 * c0) ^ 2 / (tτ * ρz)) +
              (5 * wEdge) * ((2 * c0) ^ 2 / (tτ * ρz)) := by rw [hcancel, hcancel]
          _ = (5 * (wStar * 16) + 5 * (wEdge * 4)) * c0 ^ 2 / (tτ * ρz) := by ring
          _ = (5 * (tτ * ρz)) * c0 ^ 2 / (tτ * ρz) := by rw [hcomb]
          _ = 5 * c0 ^ 2 := by rw [div_eq_iff htρ_ne]; ring
      linarith [hsum_top]
    have hG_cross : ∀ j : Fin 6, j ≠ 0 → Gfull 0 j = c0 ∧ Gfull j 0 = c0 := by
      have hcross_val : 4 * (wStar * (4 * c0 / (tτ * ρz))) + 2 * (wEdge * (2 * c0 / (tτ * ρz))) = c0 := by
        have hcomb : 16 * wStar + 4 * wEdge = tτ * ρz := by dsimp only [wStar, wEdge, ρz]; ring
        have h1 : 4 * (wStar * (4 * c0 / (tτ * ρz))) + 2 * (wEdge * (2 * c0 / (tτ * ρz))) =
            (16 * wStar + 4 * wEdge) * c0 / (tτ * ρz) := by ring
        rw [h1, hcomb, div_eq_iff htρ_ne]; ring
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      all_goals
        dsimp only at hj
        constructor <;> (
          dsimp only [Gfull, Gstar, Gedge, Gdiag, padTop, topS, topE]
          rw [sum_fin5, sum_fin5]
          dsimp only [starVec, edgeVec]
          first | rw [if_pos rfl, if_neg hj] | rw [if_neg hj, if_pos rfl]
          linarith only [hcross_val])
    have hG_act_eq : ∀ a b : Fin 5,
        Gfull a.succ b.succ =
          wStar * (∑ k : Fin 5, starVec k a * starVec k b) +
          wEdge * (∑ k : Fin 5, edgeVec k a * edgeVec k b) := fun a b => by
      dsimp only [Gfull, Gstar, Gedge, Gdiag]
      simp_rw [padTop_succ]
      rw [if_neg (Fin.succ_ne_zero a), zero_mul, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    have hG_le : ∀ i j : Fin 6, Gfull i j ≤ benchM q z i j := by
      intro i j
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; rw [hG_top]; dsimp only [benchM]; exact le_refl _
        · rw [(hG_cross j hj0).1]
          fin_cases j
          · exact (hj0 rfl).elim
          all_goals dsimp only [benchM]; exact le_refl _
      · by_cases hj0 : j = 0
        · subst hj0
          rw [(hG_cross i hi0).2]
          fin_cases i
          · exact (hi0 rfl).elim
          all_goals dsimp only [benchM]; exact le_refl _
        · have hact : ∀ a b : Fin 5, Gfull a.succ b.succ ≤ benchM q z a.succ b.succ := fun a b => by
            rw [hG_act_eq, benchM_succ_succ, ht_def]
            fin_cases a <;> fin_cases b <;>
              (rw [sum_fin5, sum_fin5]
               dsimp only [starVec, edgeVec, benchRz, wStar, wEdge, dz, bz, α0]
               nlinarith only [ht_pos, hz_ge])
          rw [← Fin.succ_pred i hi0, ← Fin.succ_pred j hj0]
          exact hact (i.pred hi0) (j.pred hj0)
    have hG_mass : 1 - totalMass Gfull = tτ * (78 / 25 * z - 111 / 50) := by
      have htot : totalMass Gfull = (1 + q ^ 2) / 2 + 10 * c0 + 80 * wStar + 20 * wEdge := by
        unfold totalMass
        rw [Fin.sum_univ_succ]
        have hrow0 : ∑ j : Fin 6, Gfull 0 j = (1 + q ^ 2) / 2 + 5 * c0 := by
          rw [Fin.sum_univ_succ, hG_top]
          have h1 : ∑ b : Fin 5, Gfull 0 b.succ = ∑ _ : Fin 5, c0 :=
            Finset.sum_congr rfl fun b _ => (hG_cross b.succ (Fin.succ_ne_zero b)).1
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have hrest : ∑ a : Fin 5, ∑ j : Fin 6, Gfull a.succ j =
            5 * c0 + 80 * wStar + 20 * wEdge := by
          have hrow : ∀ a : Fin 5, ∑ j : Fin 6, Gfull a.succ j =
              c0 + (wStar * 16 + wEdge * 4) := fun a => by
            rw [Fin.sum_univ_succ, (hG_cross a.succ (Fin.succ_ne_zero a)).2]
            congr 1
            simp_rw [hG_act_eq]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hS : ∑ b : Fin 5, ∑ k : Fin 5, starVec k a * starVec k b = 16 := by
              fin_cases a <;> (rw [sum_fin5]; simp only [sum_fin5]; dsimp only [starVec]; norm_num)
            have hE : ∑ b : Fin 5, ∑ k : Fin 5, edgeVec k a * edgeVec k b = 4 := by
              fin_cases a <;> (rw [sum_fin5]; simp only [sum_fin5]; dsimp only [edgeVec]; norm_num)
            rw [hS, hE]
          simp_rw [hrow]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        rw [hrow0, hrest]; ring
      rw [htot]
      dsimp only [wStar, wEdge, dz, bz, α0, c0, tτ]
      ring
    have hmax_pos : max (0 : ℝ) (78 / 25 * z - 111 / 50) = 78 / 25 * z - 111 / 50 :=
      max_eq_right (by linarith)
    rw [hmax_pos]
    have heq := deletionDeficit_eq_of_primal_dual hM_nn hM_mass hGfull_cp hG_le
      horn6_copositive_and_bounded.1 horn6_copositive_and_bounded.2 (by rw [hhorn_val, hG_mass])
    rw [heq, hG_mass]
  · -- Regime `z < 37/52`: `M_η ∈ CP_6` directly via convex combination of `R_{37/52}` and `J_5`
    push_neg at hz_ge
    have hmax_zero : max (0 : ℝ) (78 / 25 * z - 111 / 50) = 0 := max_eq_left (by linarith)
    rw [hmax_zero, mul_zero]
    set zStar : ℝ := 37 / 52
    set α0 : ℝ := 111 / 250
    set lam := z / zStar
    have hlam0 : 0 ≤ lam := div_nonneg hz0 (by dsimp only [zStar]; norm_num)
    have hlam1 : lam ≤ 1 := (div_le_one (by dsimp only [zStar]; norm_num)).mpr (le_of_lt hz_ge)
    set bStar : ℝ := zStar / 100 + (1 - zStar) * α0
    set dStar : ℝ := zStar + (1 - zStar) * α0
    set wStar := tτ * lam * bStar
    set wEdge := tτ * lam * ((dStar - 6 * bStar) / 2)
    set wAll := tτ * (1 - lam) * α0
    have hwStar_nn : 0 ≤ wStar := mul_nonneg (mul_nonneg (le_of_lt ht_pos) hlam0)
      (by dsimp only [bStar, zStar, α0]; norm_num)
    have hwEdge_nn : 0 ≤ wEdge := mul_nonneg (mul_nonneg (le_of_lt ht_pos) hlam0)
      (by dsimp only [dStar, bStar, zStar, α0]; norm_num)
    have hwAll_nn : 0 ≤ wAll := mul_nonneg (mul_nonneg (le_of_lt ht_pos) (by linarith))
      (by dsimp only [α0]; norm_num)
    set ρ0 : ℝ := 111 / 50
    have htρ_pos : 0 < tτ * ρ0 := mul_pos ht_pos (by dsimp only [ρ0]; norm_num)
    have htρ_ne : tτ * ρ0 ≠ 0 := ne_of_gt htρ_pos
    let topS : ℝ := 4 * c0 / (tτ * ρ0)
    let topE : ℝ := 2 * c0 / (tτ * ρ0)
    let topA : ℝ := 5 * c0 / (tτ * ρ0)
    have htopS_nn : 0 ≤ topS := div_nonneg (by linarith) (le_of_lt htρ_pos)
    have htopE_nn : 0 ≤ topE := div_nonneg (by linarith) (le_of_lt htρ_pos)
    have htopA_nn : 0 ≤ topA := div_nonneg (by linarith) (le_of_lt htρ_pos)
    let Gstar : Fin 5 → Fin 6 → Fin 6 → ℝ := fun k i j =>
      wStar * (padTop topS (starVec k) i * padTop topS (starVec k) j)
    let Gedge : Fin 5 → Fin 6 → Fin 6 → ℝ := fun k i j =>
      wEdge * (padTop topE (edgeVec k) i * padTop topE (edgeVec k) j)
    let Gall : Fin 6 → Fin 6 → ℝ := fun i j =>
      wAll * (padTop topA (fun _ => 1) i * padTop topA (fun _ => 1) j)
    let Gdiag : Fin 6 → Fin 6 → ℝ := fun i j =>
      (1 / 2 : ℝ) * ((if i = 0 then (1 : ℝ) else 0) * (if j = 0 then 1 else 0))
    let Gfull : Fin 6 → Fin 6 → ℝ := fun i j =>
      (∑ k : Fin 5, Gstar k i j) + (∑ k : Fin 5, Gedge k i j) + Gall i j + Gdiag i j
    have hGfull_cp : IsCompletelyPositive Gfull := by
      have h1 : IsCompletelyPositive (fun i j => ∑ k : Fin 5, Gstar k i j) :=
        IsCompletelyPositive.sum_fin fun k =>
          (IsCompletelyPositive.rankOne fun i => by
            fin_cases i <;> fin_cases k <;> dsimp only [padTop, starVec] <;> first | exact htopS_nn | norm_num).smul hwStar_nn
      have h2 : IsCompletelyPositive (fun i j => ∑ k : Fin 5, Gedge k i j) :=
        IsCompletelyPositive.sum_fin fun k =>
          (IsCompletelyPositive.rankOne fun i => by
            fin_cases i <;> fin_cases k <;> dsimp only [padTop, edgeVec] <;> first | exact htopE_nn | norm_num).smul hwEdge_nn
      have h3 : IsCompletelyPositive Gall :=
        (IsCompletelyPositive.rankOne fun i => by
          fin_cases i <;> dsimp only [padTop] <;> first | exact htopA_nn | norm_num).smul hwAll_nn
      have h4 : IsCompletelyPositive Gdiag :=
        (IsCompletelyPositive.rankOne fun i => by split_ifs <;> norm_num).smul (by norm_num)
      exact ((h1.add h2).add h3).add h4
    have htop_eq : Gfull 0 0 = (1 + q ^ 2) / 2 := by
      dsimp only [Gfull, Gstar, Gedge, Gall, Gdiag, padTop, topS, topE, topA]
      rw [sum_fin5, sum_fin5, if_pos rfl]
      have hcomb : 5 * (wStar * 16) + 5 * (wEdge * 4) + wAll * 25 = 5 * (tτ * ρ0) := by
        dsimp only [wStar, wEdge, wAll, lam, dStar, bStar, zStar, α0, ρ0]; ring
      have h5c : 5 * c0 ^ 2 / (tτ * ρ0) = q ^ 2 / 2 := by
        rw [div_eq_div_iff htρ_ne (by norm_num)]
        dsimp only [c0, tτ, ρ0]; ring
      have hsum_top : 5 * (wStar * (4 * c0 / (tτ * ρ0) * (4 * c0 / (tτ * ρ0)))) +
          5 * (wEdge * (2 * c0 / (tτ * ρ0) * (2 * c0 / (tτ * ρ0)))) +
          wAll * (5 * c0 / (tτ * ρ0) * (5 * c0 / (tτ * ρ0))) = q ^ 2 / 2 := by
        rw [← h5c, eq_div_iff htρ_ne]
        have hcancel : ∀ a : ℝ, a / (tτ * ρ0) * (a / (tτ * ρ0)) * (tτ * ρ0) = a ^ 2 / (tτ * ρ0) := fun a => by
          rw [div_mul_div_comm, div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero htρ_ne htρ_ne) htρ_ne]
          ring
        calc (5 * (wStar * (4 * c0 / (tτ * ρ0) * (4 * c0 / (tτ * ρ0)))) +
              5 * (wEdge * (2 * c0 / (tτ * ρ0) * (2 * c0 / (tτ * ρ0)))) +
              wAll * (5 * c0 / (tτ * ρ0) * (5 * c0 / (tτ * ρ0)))) * (tτ * ρ0)
            = (5 * wStar) * ((4 * c0) / (tτ * ρ0) * ((4 * c0) / (tτ * ρ0)) * (tτ * ρ0)) +
              (5 * wEdge) * ((2 * c0) / (tτ * ρ0) * ((2 * c0) / (tτ * ρ0)) * (tτ * ρ0)) +
              wAll * ((5 * c0) / (tτ * ρ0) * ((5 * c0) / (tτ * ρ0)) * (tτ * ρ0)) := by ring
          _ = (5 * wStar) * ((4 * c0) ^ 2 / (tτ * ρ0)) +
              (5 * wEdge) * ((2 * c0) ^ 2 / (tτ * ρ0)) +
              wAll * ((5 * c0) ^ 2 / (tτ * ρ0)) := by rw [hcancel, hcancel, hcancel]
          _ = (5 * (wStar * 16) + 5 * (wEdge * 4) + wAll * 25) * c0 ^ 2 / (tτ * ρ0) := by ring
          _ = (5 * (tτ * ρ0)) * c0 ^ 2 / (tτ * ρ0) := by rw [hcomb]
          _ = 5 * c0 ^ 2 := by rw [div_eq_iff htρ_ne]; ring
      linarith [hsum_top]
    have hcross_eq : ∀ j : Fin 6, j ≠ 0 → Gfull 0 j = c0 ∧ Gfull j 0 = c0 := by
      have hval : 4 * (wStar * (4 * c0 / (tτ * ρ0))) + 2 * (wEdge * (2 * c0 / (tτ * ρ0))) +
          wAll * (5 * c0 / (tτ * ρ0)) = c0 := by
        have hcomb : 16 * wStar + 4 * wEdge + 5 * wAll = tτ * ρ0 := by
          dsimp only [wStar, wEdge, wAll, lam, dStar, bStar, zStar, α0, ρ0]; ring
        have h1 : 4 * (wStar * (4 * c0 / (tτ * ρ0))) + 2 * (wEdge * (2 * c0 / (tτ * ρ0))) +
            wAll * (5 * c0 / (tτ * ρ0)) = (16 * wStar + 4 * wEdge + 5 * wAll) * c0 / (tτ * ρ0) := by
          ring
        rw [h1, hcomb, div_eq_iff htρ_ne]; ring
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      all_goals
        dsimp only at hj
        constructor <;> (
          dsimp only [Gfull, Gstar, Gedge, Gall, Gdiag, padTop, topS, topE, topA]
          rw [sum_fin5, sum_fin5]
          dsimp only [starVec, edgeVec]
          first | rw [if_pos rfl, if_neg hj] | rw [if_neg hj, if_pos rfl]
          linarith only [hval])
    have hG_act_eq : ∀ a b : Fin 5,
        Gfull a.succ b.succ =
          wStar * (∑ k : Fin 5, starVec k a * starVec k b) +
          wEdge * (∑ k : Fin 5, edgeVec k a * edgeVec k b) + wAll := fun a b => by
      dsimp only [Gfull, Gstar, Gedge, Gall, Gdiag]
      simp_rw [padTop_succ]
      rw [if_neg (Fin.succ_ne_zero a), zero_mul, mul_zero, add_zero, mul_one, mul_one,
        Finset.mul_sum, Finset.mul_sum]
    have hMeq : benchM q z = Gfull := by
      ext i j
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; exact htop_eq.symm
        · rw [(hcross_eq j hj0).1]
          fin_cases j
          · exact (hj0 rfl).elim
          all_goals rfl
      · by_cases hj0 : j = 0
        · subst hj0
          rw [(hcross_eq i hi0).2]
          fin_cases i
          · exact (hi0 rfl).elim
          all_goals rfl
        · have hact : ∀ a b : Fin 5, benchM q z a.succ b.succ = Gfull a.succ b.succ := fun a b => by
            rw [benchM_succ_succ, hG_act_eq, ht_def]
            fin_cases a <;> fin_cases b <;>
              (rw [sum_fin5, sum_fin5]
               dsimp only [starVec, edgeVec, benchRz, wStar, wEdge, wAll, lam, dStar, bStar, zStar, α0]
               ring)
          rw [← Fin.succ_pred i hi0, ← Fin.succ_pred j hj0]
          exact hact (i.pred hi0) (j.pred hj0)
    rw [hMeq]
    exact deletionDeficit_eq_zero_of_cp hGfull_cp (by rw [← hMeq]; exact hM_mass)

/-- Noiseless benchmark deficit (`η = 0`, `z = 1`): `Δ_cp(M) = (9/10) t_τ` (eq. `eq:M`). -/
theorem benchmark_noiseless_deficit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deletionDeficit (benchM q 1) = (9 / 10 : ℝ) * ((1 - q) ^ 2 / (111 / 5 : ℝ)) := by
  have h := exact_noise_deletion hq0 hq1 (le_refl 0) (by norm_num)
  norm_num at h
  linarith

/-- Exact noise threshold `η_* = 1 - √(37/52)` (eq. `eq:threshold` & Proposition J.1):
for `q ∈ (0, 1)` and `η ∈ [0, 1]`, `Δ_cp(M_η) = 0 ↔ 1 - √(37/52) ≤ η`. -/
theorem benchmark_noise_threshold {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    deletionDeficit (benchM q ((1 - η) ^ 2)) = 0 ↔ 1 - Real.sqrt (37 / 52) ≤ η := by
  rw [exact_noise_deletion hq0 hq1 hη0 hη1]
  have ht_pos : 0 < (1 - q) ^ 2 / (111 / 5 : ℝ) := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have hiff1 : (1 - q) ^ 2 / (111 / 5 : ℝ) * max 0 (78 / 25 * (1 - η) ^ 2 - 111 / 50) = 0 ↔
      78 / 25 * (1 - η) ^ 2 - 111 / 50 ≤ 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.mp h with ht0 | hm0
      · linarith
      · have hle : 78 / 25 * (1 - η) ^ 2 - 111 / 50 ≤ max 0 (78 / 25 * (1 - η) ^ 2 - 111 / 50) :=
          le_max_right _ _
        linarith
    · intro h; rw [max_eq_left h, mul_zero]
  rw [hiff1]
  have hsq : (Real.sqrt (37 / 52)) ^ 2 = 37 / 52 := Real.sq_sqrt (by norm_num)
  have hs_nn : 0 ≤ Real.sqrt (37 / 52) := Real.sqrt_nonneg _
  have h1mη_nn : 0 ≤ 1 - η := by linarith
  constructor
  · intro h
    have hle : (1 - η) ^ 2 ≤ (Real.sqrt (37 / 52)) ^ 2 := by linarith
    have h2 : 1 - η ≤ Real.sqrt (37 / 52) := by nlinarith
    linarith
  · intro h
    have h1 : 1 - η ≤ Real.sqrt (37 / 52) := by linarith
    have h2 : (1 - η) ^ 2 ≤ (Real.sqrt (37 / 52)) ^ 2 := by nlinarith
    linarith

end NoisyBenchmark

section CatalyticBaseline

/-- **Exact `2 × 2` deletion deficit (Appendix J.4, eq. `eq:catalytic-deficit`):**
For any positive symmetric `2 × 2` probability matrix `S = [[p, q], [q, r]]` with `q ≥ √(p r)`,
`Δ_cp(S) = 2 (q - √(p r))`. -/
theorem deletionDeficit_two_by_two {p q r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hq : Real.sqrt (p * r) ≤ q) (hmass : p + 2 * q + r = 1) :
    let S : Fin 2 → Fin 2 → ℝ := fun i j => match i, j with
      | 0, 0 => p | 0, 1 => q | 1, 0 => q | 1, 1 => r
    deletionDeficit S = 2 * (q - Real.sqrt (p * r)) := by
  intro S
  have hq_nn : 0 ≤ q := le_trans (Real.sqrt_nonneg _) hq
  have hS_nn : IsEntrywiseNonneg S := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [S] <;> linarith
  have hS_mass : totalMass S = 1 := by
    unfold totalMass; rw [sum_fin2]; simp only [sum_fin2]; dsimp only [S]; linarith
  let v : Fin 2 → ℝ := fun i => match i with | 0 => Real.sqrt p | 1 => Real.sqrt r
  let G : Fin 2 → Fin 2 → ℝ := fun i j => v i * v j
  have hG_cp : IsCompletelyPositive G := IsCompletelyPositive.rankOne fun i => by
    fin_cases i <;> dsimp only [v] <;> positivity
  have hGS : ∀ i j : Fin 2, G i j ≤ S i j := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [G, v, S]
    · rw [Real.mul_self_sqrt (le_of_lt hp)]
    · rw [← Real.sqrt_mul (le_of_lt hp)]; exact hq
    · rw [mul_comm, ← Real.sqrt_mul (le_of_lt hp)]; exact hq
    · rw [Real.mul_self_sqrt (le_of_lt hr)]
  let W : Fin 2 → Fin 2 → ℝ := fun i j => match i, j with
    | 0, 0 => Real.sqrt (r / p)
    | 0, 1 => -1
    | 1, 0 => -1
    | 1, 1 => Real.sqrt (p / r)
  have hW_cop : IsCopositive W := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun u _ => ?_⟩
    rw [sum_fin2]; simp only [sum_fin2]; dsimp only [W]
    have hprod : Real.sqrt (r / p) * Real.sqrt (p / r) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hr) (le_of_lt hp))]
      have h1 : r / p * (p / r) = 1 := by
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (ne_of_gt hp) (ne_of_gt hr))]; ring
      rw [h1, Real.sqrt_one]
    have hsq : 0 ≤ (Real.sqrt (Real.sqrt (r / p)) * u 0 - Real.sqrt (Real.sqrt (p / r)) * u 1) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt (Real.sqrt (r / p)) * u 0 - Real.sqrt (Real.sqrt (p / r)) * u 1) ^ 2 =
        u 0 * Real.sqrt (r / p) * u 0 + u 0 * (-1) * u 1 +
        (u 1 * (-1) * u 0 + u 1 * Real.sqrt (p / r) * u 1) := by
      have h1 : Real.sqrt (Real.sqrt (r / p)) * Real.sqrt (Real.sqrt (p / r)) = 1 := by
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _), hprod, Real.sqrt_one]
      calc (Real.sqrt (Real.sqrt (r / p)) * u 0 - Real.sqrt (Real.sqrt (p / r)) * u 1) ^ 2
          = (Real.sqrt (Real.sqrt (r / p))) ^ 2 * u 0 ^ 2 +
            (Real.sqrt (Real.sqrt (p / r))) ^ 2 * u 1 ^ 2 -
            2 * (Real.sqrt (Real.sqrt (r / p)) * Real.sqrt (Real.sqrt (p / r))) * (u 0 * u 1) := by ring
        _ = Real.sqrt (r / p) * u 0 ^ 2 + Real.sqrt (p / r) * u 1 ^ 2 - 2 * 1 * (u 0 * u 1) := by
              rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), h1]
        _ = _ := by ring
    linarith
  have hW_ge : ∀ i j : Fin 2, -1 ≤ W i j := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [W] <;> linarith [Real.sqrt_nonneg (r / p), Real.sqrt_nonneg (p / r)]
  have hG_mass : 1 - totalMass G = 2 * (q - Real.sqrt (p * r)) := by
    unfold totalMass
    rw [sum_fin2]; simp only [sum_fin2]; dsimp only [G, v]
    rw [Real.mul_self_sqrt (le_of_lt hp), Real.mul_self_sqrt (le_of_lt hr),
      ← Real.sqrt_mul (le_of_lt hp), mul_comm (Real.sqrt r), ← Real.sqrt_mul (le_of_lt hp)]
    linarith
  have hW_val : -matInner W S = 2 * (q - Real.sqrt (p * r)) := by
    unfold matInner
    rw [sum_fin2]; simp only [sum_fin2]; dsimp only [W, S]
    have h1 : Real.sqrt (r / p) * p = Real.sqrt (p * r) := by
      rw [Real.sqrt_div (le_of_lt hr), div_mul_eq_mul_div]
      have hsp_ne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
      rw [div_eq_iff hsp_ne, Real.sqrt_mul (le_of_lt hp)]
      have hpsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp)
      calc Real.sqrt r * p = Real.sqrt r * (Real.sqrt p * Real.sqrt p) := by rw [hpsq]
        _ = Real.sqrt p * Real.sqrt r * Real.sqrt p := by ring
    have h2 : Real.sqrt (p / r) * r = Real.sqrt (p * r) := by
      rw [Real.sqrt_div (le_of_lt hp), div_mul_eq_mul_div]
      have hsr_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
      rw [div_eq_iff hsr_ne, Real.sqrt_mul (le_of_lt hp)]
      have hrsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
      calc Real.sqrt p * r = Real.sqrt p * (Real.sqrt r * Real.sqrt r) := by rw [hrsq]
        _ = Real.sqrt p * Real.sqrt r * Real.sqrt r := by ring
    linarith
  have h := deletionDeficit_eq_of_primal_dual hS_nn hS_mass hG_cp hGS hW_cop hW_ge
    (by rw [hW_val, hG_mass])
  rw [h, hG_mass]

/-- Determinant identity for the four-stage catalytic cycle persistence matrix `S_τ`
(Appendix J.4, eq. `eq:catalytic-deficit`): `det(S_τ) = -(A_τ - B_τ)^2 / 4`. -/
theorem catalytic_det_neg (A B : ℝ) :
    let s := (A + B) / 2
    (A * B) * (1 - 2 * s + A * B) - (s - A * B) ^ 2 = -((A - B) ^ 2 / 4) := by
  dsimp only
  ring

end CatalyticBaseline

section CopySwitchLift

/-- Stationary reverse generator `Q^†_{xy} = π_y Q_{yx} / π_x`. -/
noncomputable def revGenerator {Ω : Type*} (Q : Ω → Ω → ℝ) (π : Ω → ℝ) (x y : Ω) : ℝ :=
  π y * Q y x / π x

/-- Copy-switch lifted generator `Q̃_μ` on `Ω ⊕ Ω` (Theorem K.1 / eq. `eq:lift`). -/
noncomputable def copySwitchQ {Ω : Type*} [DecidableEq Ω]
    (Q : Ω → Ω → ℝ) (π μ : Ω → ℝ) : (Ω ⊕ Ω) → (Ω ⊕ Ω) → ℝ
  | Sum.inl x, Sum.inl y => Q x y - if x = y then μ x else 0
  | Sum.inl x, Sum.inr y => if x = y then μ x else 0
  | Sum.inr x, Sum.inl y => if x = y then μ x else 0
  | Sum.inr x, Sum.inr y => revGenerator Q π x y - if x = y then μ x else 0

/-- Lifted stationary distribution `π̃ = (π, π) / 2` on `Ω ⊕ Ω`. -/
noncomputable def copySwitchPi {Ω : Type*} (π : Ω → ℝ) : (Ω ⊕ Ω) → ℝ
  | Sum.inl x => π x / 2
  | Sum.inr x => π x / 2

/-- Copy-exchange involution `S_±` swapping `Sum.inl x ↔ Sum.inr x`. -/
def copySwap {Ω : Type*} : (Ω ⊕ Ω) → (Ω ⊕ Ω)
  | Sum.inl x => Sum.inr x
  | Sum.inr x => Sum.inl x

/-- **Theorem K.1 (Generator structure, reversal conjugation, and entropy preservation of the
copy-switch lift `Q̃_μ`, Appendix K):**
For any finite stationary reciprocal CTMC `(Q, π)` with `π > 0` and positive switching rates `μ > 0`:
1. `Q̃_μ` is a conservative, reciprocal row generator stationary at `π̃ = (π, π)/2`.
2. Reversal conjugation: `Q̃_μ^† = S_± Q̃_μ S_±` (yielding exact observed-law reversibility).
3. Exact entropy-production preservation: `σ(Q̃_μ, π̃) = σ(Q, π)`. -/
theorem copySwitch_structure_and_entropy {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Ω → Ω → ℝ} {π μ : Ω → ℝ}
    (hQ : IsRowGenerator Q) (hstat : IsStationary Q π) (hrec : IsReciprocal Q)
    (hπ_pos : ∀ x, 0 < π x) (hμ_pos : ∀ x, 0 < μ x) :
    IsRowGenerator (copySwitchQ Q π μ) ∧
    IsStationary (copySwitchQ Q π μ) (copySwitchPi π) ∧
    IsReciprocal (copySwitchQ Q π μ) ∧
    (∀ u v : Ω ⊕ Ω,
      revGenerator (copySwitchQ Q π μ) (copySwitchPi π) u v =
        copySwitchQ Q π μ (copySwap u) (copySwap v)) ∧
    entropyProduction (copySwitchQ Q π μ) (copySwitchPi π) = entropyProduction Q π := by
  have hQdag_row : ∀ x : Ω, ∑ y : Ω, revGenerator Q π x y = 0 := by
    intro x
    unfold revGenerator
    rw [← Finset.sum_div, hstat.2.2 x, zero_div]
  have hQdag_off : ∀ x y : Ω, x ≠ y → 0 ≤ revGenerator Q π x y := fun x y hxy =>
    div_nonneg (mul_nonneg (le_of_lt (hπ_pos y)) (hQ.1 y x (Ne.symm hxy))) (le_of_lt (hπ_pos x))
  have hgen : IsRowGenerator (copySwitchQ Q π μ) := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      cases u with
      | inl x =>
          cases v with
          | inl y =>
              have hxy : x ≠ y := fun h => huv (by subst h; rfl)
              dsimp only [copySwitchQ]; rw [if_neg hxy, sub_zero]; exact hQ.1 x y hxy
          | inr y =>
              dsimp only [copySwitchQ]; split_ifs <;> linarith [hμ_pos x]
      | inr x =>
          cases v with
          | inl y =>
              dsimp only [copySwitchQ]; split_ifs <;> linarith [hμ_pos x]
          | inr y =>
              have hxy : x ≠ y := fun h => huv (by subst h; rfl)
              dsimp only [copySwitchQ]; rw [if_neg hxy, sub_zero]; exact hQdag_off x y hxy
    · intro u
      rw [Fintype.sum_sum_type]
      cases u with
      | inl x =>
          dsimp only [copySwitchQ]
          rw [Finset.sum_sub_distrib, hQ.2 x, zero_sub, neg_add_cancel]
      | inr x =>
          dsimp only [copySwitchQ]
          rw [Finset.sum_sub_distrib, hQdag_row x, zero_sub, add_neg_cancel]
  have hπ_sum : ∑ u : Ω ⊕ Ω, copySwitchPi π u = 1 := by
    rw [Fintype.sum_sum_type]
    dsimp only [copySwitchPi]
    rw [← Finset.sum_div, hstat.2.1]
    norm_num
  have hstat_lift : IsStationary (copySwitchQ Q π μ) (copySwitchPi π) := by
    refine ⟨fun u => by
      cases u with
      | inl x => dsimp only [copySwitchPi]; linarith [hπ_pos x]
      | inr x => dsimp only [copySwitchPi]; linarith [hπ_pos x], hπ_sum, ?_⟩
    intro v
    rw [Fintype.sum_sum_type]
    cases v with
    | inl y =>
        dsimp only [copySwitchQ, copySwitchPi]
        have h1 : ∑ x : Ω, π x / 2 * (Q x y - if x = y then μ x else 0) =
            (∑ x : Ω, π x * Q x y) / 2 - π y / 2 * μ y := by
          have hsplit : ∑ x : Ω, π x / 2 * (Q x y - if x = y then μ x else 0) =
              (∑ x : Ω, π x * Q x y) / 2 - ∑ x : Ω, π x / 2 * (if x = y then μ x else 0) := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsplit]
          congr 1
          rw [Finset.sum_eq_single y]
          · rw [if_pos rfl]
          · intro x _ hxy; rw [if_neg hxy, mul_zero]
          · intro h; exact (h (Finset.mem_univ y)).elim
        have h2 : ∑ x : Ω, π x / 2 * (if x = y then μ x else 0) = π y / 2 * μ y := by
          rw [Finset.sum_eq_single y]
          · rw [if_pos rfl]
          · intro x _ hxy; rw [if_neg hxy, mul_zero]
          · intro h; exact (h (Finset.mem_univ y)).elim
        rw [h1, h2, hstat.2.2 y]
        ring
    | inr y =>
        dsimp only [copySwitchQ, copySwitchPi]
        have h1 : ∑ x : Ω, π x / 2 * (revGenerator Q π x y - if x = y then μ x else 0) =
            (∑ x : Ω, π y * Q y x) / 2 - π y / 2 * μ y := by
          have hsplit : ∑ x : Ω, π x / 2 * (revGenerator Q π x y - if x = y then μ x else 0) =
              (∑ x : Ω, π x / 2 * revGenerator Q π x y) -
              ∑ x : Ω, π x / 2 * (if x = y then μ x else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsplit]
          congr 1
          · rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold revGenerator
            have hx_ne : π x ≠ 0 := ne_of_gt (hπ_pos x)
            calc π x / 2 * (π y * Q y x / π x) = (π y * Q y x) * (π x / π x) / 2 := by ring
              _ = (π y * Q y x) * 1 / 2 := by rw [div_self hx_ne]
              _ = π y * Q y x / 2 := by ring
          · rw [Finset.sum_eq_single y]
            · rw [if_pos rfl]
            · intro x _ hxy; rw [if_neg hxy, mul_zero]
            · intro h; exact (h (Finset.mem_univ y)).elim
        have h2 : ∑ x : Ω, π x / 2 * (if x = y then μ x else 0) = π y / 2 * μ y := by
          rw [Finset.sum_eq_single y]
          · rw [if_pos rfl]
          · intro x _ hxy; rw [if_neg hxy, mul_zero]
          · intro h; exact (h (Finset.mem_univ y)).elim
        rw [h1, h2, ← Finset.mul_sum, hQ.2 y]
        ring
  have hrec_lift : IsReciprocal (copySwitchQ Q π μ) := by
    intro u v huv
    cases u with
    | inl x =>
        cases v with
        | inl y =>
            have hxy : x ≠ y := fun h => huv (by subst h; rfl)
            dsimp only [copySwitchQ]; rw [if_neg hxy, if_neg (Ne.symm hxy), sub_zero, sub_zero]
            exact hrec x y hxy
        | inr y =>
            dsimp only [copySwitchQ]
            by_cases hxy : x = y
            · subst hxy; rw [if_pos rfl]
            · rw [if_neg hxy, if_neg (Ne.symm hxy)]
    | inr x =>
        cases v with
        | inl y =>
            dsimp only [copySwitchQ]
            by_cases hxy : x = y
            · subst hxy; rw [if_pos rfl]
            · rw [if_neg hxy, if_neg (Ne.symm hxy)]
        | inr y =>
            have hxy : x ≠ y := fun h => huv (by subst h; rfl)
            dsimp only [copySwitchQ]; rw [if_neg hxy, if_neg (Ne.symm hxy), sub_zero, sub_zero]
            unfold revGenerator
            have h1 : 0 < π y * Q y x / π x ↔ 0 < Q y x := by
              rw [div_pos_iff_of_pos_right (hπ_pos x), mul_pos_iff_of_pos_left (hπ_pos y)]
            have h2 : 0 < π x * Q x y / π y ↔ 0 < Q x y := by
              rw [div_pos_iff_of_pos_right (hπ_pos y), mul_pos_iff_of_pos_left (hπ_pos x)]
            rw [h1, h2]
            exact (hrec x y hxy).symm
  have hconj : ∀ u v : Ω ⊕ Ω,
      revGenerator (copySwitchQ Q π μ) (copySwitchPi π) u v =
        copySwitchQ Q π μ (copySwap u) (copySwap v) := by
    intro u v
    cases u with
    | inl x =>
        cases v with
        | inl y =>
            unfold revGenerator
            dsimp only [copySwitchQ, copySwitchPi, copySwap]
            have hx_ne : π x ≠ 0 := ne_of_gt (hπ_pos x)
            have hx2_ne : π x / 2 ≠ 0 := ne_of_gt (by linarith [hπ_pos x])
            by_cases hxy : x = y
            · subst hxy
              rw [if_pos rfl]
              unfold revGenerator
              have h1 : π x / 2 * (Q x x - μ x) / (π x / 2) = Q x x - μ x := by
                rw [div_eq_iff hx2_ne]; ring
              have h2 : π x * Q x x / π x = Q x x := by
                rw [div_eq_iff hx_ne]; ring
              rw [h1, h2]
            · rw [if_neg (Ne.symm hxy), if_neg hxy, sub_zero, sub_zero]
              unfold revGenerator
              rw [div_eq_div_iff hx2_ne hx_ne]; ring
        | inr y =>
            unfold revGenerator
            dsimp only [copySwitchQ, copySwitchPi, copySwap]
            have hx2_ne : π x / 2 ≠ 0 := ne_of_gt (by linarith [hπ_pos x])
            by_cases hxy : x = y
            · subst hxy; rw [if_pos rfl]
              rw [div_eq_iff hx2_ne]; ring
            · rw [if_neg (Ne.symm hxy), if_neg hxy, mul_zero, zero_div]
    | inr x =>
        cases v with
        | inl y =>
            unfold revGenerator
            dsimp only [copySwitchQ, copySwitchPi, copySwap]
            have hx2_ne : π x / 2 ≠ 0 := ne_of_gt (by linarith [hπ_pos x])
            by_cases hxy : x = y
            · subst hxy; rw [if_pos rfl]
              rw [div_eq_iff hx2_ne]; ring
            · rw [if_neg (Ne.symm hxy), if_neg hxy, mul_zero, zero_div]
        | inr y =>
            unfold revGenerator
            dsimp only [copySwitchQ, copySwitchPi, copySwap]
            have hx_ne : π x ≠ 0 := ne_of_gt (hπ_pos x)
            have hx2_ne : π x / 2 ≠ 0 := ne_of_gt (by linarith [hπ_pos x])
            have hy_ne : π y ≠ 0 := ne_of_gt (hπ_pos y)
            by_cases hxy : x = y
            · subst hxy; rw [if_pos rfl]
              unfold revGenerator
              have hq : π x * Q x x / π x = Q x x := by
                rw [div_eq_iff hx_ne]; ring
              rw [hq, div_eq_iff hx2_ne]; ring
            · rw [if_neg (Ne.symm hxy), if_neg hxy, sub_zero, sub_zero]
              unfold revGenerator
              have h1 : π y / 2 * (π x * Q x y / π y) = π x / 2 * Q x y := by
                calc π y / 2 * (π x * Q x y / π y) = (π x / 2 * Q x y) * (π y / π y) := by ring
                  _ = π x / 2 * Q x y := by rw [div_self hy_ne, mul_one]
              rw [h1, div_eq_iff hx2_ne]; ring
  have hentropy : entropyProduction (copySwitchQ Q π μ) (copySwitchPi π) = entropyProduction Q π := by
    unfold entropyProduction
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    -- Cross-layer switch pairs are detailed-balanced, so they contribute zero
    have hlr : ∑ x : Ω, ∑ y : Ω,
        (if 0 < copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inr y) ∧
            0 < copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inl x) then
          (copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inr y) -
           copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inl x)) *
            Real.log ((copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inr y)) /
              (copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inl x)))
        else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        simp only [copySwitchPi, copySwitchQ]
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true]; split_ifs <;> ring
        · simp only [hxy, Ne.symm hxy, ite_false, mul_zero, lt_self_iff_false, false_and]
    have hrl : ∑ x : Ω, ∑ y : Ω,
        (if 0 < copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inl y) ∧
            0 < copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inr x) then
          (copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inl y) -
           copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inr x)) *
            Real.log ((copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inl y)) /
              (copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inr x)))
        else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        simp only [copySwitchPi, copySwitchQ]
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true]; split_ifs <;> ring
        · simp only [hxy, Ne.symm hxy, ite_false, mul_zero, lt_self_iff_false, false_and]
    have hll : ∑ x : Ω, ∑ y : Ω,
        (if 0 < copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inl y) ∧
            0 < copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inl x) then
          (copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inl y) -
           copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inl x)) *
            Real.log ((copySwitchPi π (Sum.inl x) * copySwitchQ Q π μ (Sum.inl x) (Sum.inl y)) /
              (copySwitchPi π (Sum.inl y) * copySwitchQ Q π μ (Sum.inl y) (Sum.inl x)))
        else 0) =
        (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
        (if 0 < π x * Q x y ∧ 0 < π y * Q y x then
          (π x * Q x y - π y * Q y x) * Real.log ((π x * Q x y) / (π y * Q y x))
        else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [copySwitchPi, copySwitchQ]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true]; split_ifs <;> ring
      · simp only [hxy, Ne.symm hxy, ite_false, sub_zero]
        have hiff : (0 < π x / 2 * Q x y ∧ 0 < π y / 2 * Q y x) ↔ (0 < π x * Q x y ∧ 0 < π y * Q y x) := by
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
        by_cases h : 0 < π x * Q x y ∧ 0 < π y * Q y x
        · rw [if_pos (hiff.mpr h), if_pos h]
          have hdiv : (π x / 2 * Q x y) / (π y / 2 * Q y x) = (π x * Q x y) / (π y * Q y x) := by
            rw [div_eq_div_iff (ne_of_gt (by linarith [h.2])) (ne_of_gt h.2)]; ring
          rw [hdiv]; ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    have hrr : ∑ x : Ω, ∑ y : Ω,
        (if 0 < copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inr y) ∧
            0 < copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inr x) then
          (copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inr y) -
           copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inr x)) *
            Real.log ((copySwitchPi π (Sum.inr x) * copySwitchQ Q π μ (Sum.inr x) (Sum.inr y)) /
              (copySwitchPi π (Sum.inr y) * copySwitchQ Q π μ (Sum.inr y) (Sum.inr x)))
        else 0) =
        (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
        (if 0 < π x * Q x y ∧ 0 < π y * Q y x then
          (π x * Q x y - π y * Q y x) * Real.log ((π x * Q x y) / (π y * Q y x))
        else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [copySwitchPi, copySwitchQ]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true]; split_ifs <;> ring
      · simp only [hxy, Ne.symm hxy, ite_false, sub_zero, revGenerator]
        have hfx : π x / 2 * (π y * Q y x / π x) = π y * Q y x / 2 := by
          have hx_ne : π x ≠ 0 := ne_of_gt (hπ_pos x)
          calc π x / 2 * (π y * Q y x / π x) = (π y * Q y x / 2) * (π x / π x) := by ring
            _ = π y * Q y x / 2 := by rw [div_self hx_ne, mul_one]
        have hfy : π y / 2 * (π x * Q x y / π y) = π x * Q x y / 2 := by
          have hy_ne : π y ≠ 0 := ne_of_gt (hπ_pos y)
          calc π y / 2 * (π x * Q x y / π y) = (π x * Q x y / 2) * (π y / π y) := by ring
            _ = π x * Q x y / 2 := by rw [div_self hy_ne, mul_one]
        simp only [hfx, hfy]
        have hiff : (0 < π y * Q y x / 2 ∧ 0 < π x * Q x y / 2) ↔ (0 < π x * Q x y ∧ 0 < π y * Q y x) := by
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
        by_cases h : 0 < π x * Q x y ∧ 0 < π y * Q y x
        · rw [if_pos (hiff.mpr h), if_pos h]
          have hdiv : (π y * Q y x / 2) / (π x * Q x y / 2) = ((π x * Q x y) / (π y * Q y x))⁻¹ := by
            rw [inv_div, div_eq_div_iff (ne_of_gt (by linarith [h.1])) (ne_of_gt h.1)]; ring
          rw [hdiv, Real.log_inv]
          ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlr, hrl, hll, hrr]
    ring
  exact ⟨hgen, hstat_lift, hrec_lift, hconj, hentropy⟩

/-- Exact tilt parameter `u = (r - 1)/(r + 1)` for `r = (20 + √111)/17` satisfies `u^2 = 3/37`,
and both star and edge channels satisfy `c^T W c = 0` and `d^T W d = 3/37` (Appendix K.2). -/
theorem copySwitch_tilt_and_horn_pairings :
    let r := (20 + Real.sqrt 111) / 17
    let u := (r - 1) / (r + 1)
    let cStar : Fin 5 → ℝ := fun i => match i with | 0 => 1/4 | 1 => 1/2 | 2 => 1/4 | _ => 0
    let dStar : Fin 5 → ℝ := fun i => match i with | 0 => u/4 | 1 => -u/2 | 2 => u/4 | _ => 0
    let cEdge : Fin 5 → ℝ := fun i => match i with | 0 => 1/2 | 1 => 1/2 | _ => 0
    let dEdge : Fin 5 → ℝ := fun i => match i with | 0 => -u/2 | 1 => u/2 | _ => 0
    u ^ 2 = 3 / 37 ∧
    (∑ i : Fin 5, ∑ j : Fin 5, cStar i * horn5 i j * cStar j = 0) ∧
    (∑ i : Fin 5, ∑ j : Fin 5, dStar i * horn5 i j * dStar j = 3 / 37) ∧
    (∑ i : Fin 5, ∑ j : Fin 5, cEdge i * horn5 i j * cEdge j = 0) ∧
    (∑ i : Fin 5, ∑ j : Fin 5, dEdge i * horn5 i j * dEdge j = 3 / 37) := by
  intro r u cStar dStar cEdge dEdge
  have hu2 : u ^ 2 = 3 / 37 := by
    have hsq : Real.sqrt 111 ^ 2 = 111 := Real.sq_sqrt (by norm_num)
    have hr1 : 0 < r + 1 := by dsimp only [r]; linarith [Real.sqrt_nonneg 111]
    dsimp only [u]
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 (ne_of_gt hr1)) (by norm_num)]
    dsimp only [r]
    have hnum : (37 : ℝ) * ((20 + Real.sqrt 111) / 17 - 1) ^ 2 =
        (37 / 289 : ℝ) * (9 + 6 * Real.sqrt 111 + Real.sqrt 111 ^ 2) := by ring
    have hden : (3 : ℝ) * ((20 + Real.sqrt 111) / 17 + 1) ^ 2 =
        (3 / 289 : ℝ) * (1369 + 74 * Real.sqrt 111 + Real.sqrt 111 ^ 2) := by ring
    rw [hsq] at hnum hden
    linarith
  have hcS : cStar 0 = 1 / 4 ∧ cStar 1 = 1 / 2 ∧ cStar 2 = 1 / 4 ∧ cStar 3 = 0 ∧ cStar 4 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdS : dStar 0 = u / 4 ∧ dStar 1 = -u / 2 ∧ dStar 2 = u / 4 ∧ dStar 3 = 0 ∧ dStar 4 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcE : cEdge 0 = 1 / 2 ∧ cEdge 1 = 1 / 2 ∧ cEdge 2 = 0 ∧ cEdge 3 = 0 ∧ cEdge 4 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdE : dEdge 0 = -u / 2 ∧ dEdge 1 = u / 2 ∧ dEdge 2 = 0 ∧ dEdge 3 = 0 ∧ dEdge 4 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hu2, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin5]; simp only [sum_fin5]; rw [hcS.1, hcS.2.1, hcS.2.2.1, hcS.2.2.2.1, hcS.2.2.2.2]
    dsimp only [horn5]; norm_num
  · rw [sum_fin5]; simp only [sum_fin5]; rw [hdS.1, hdS.2.1, hdS.2.2.1, hdS.2.2.2.1, hdS.2.2.2.2]
    dsimp only [horn5]
    have h1 : u / 4 * 1 * (u / 4) + u / 4 * -1 * (-u / 2) + u / 4 * 1 * (u / 4) + u / 4 * 1 * 0 + u / 4 * -1 * 0 +
        (-u / 2 * -1 * (u / 4) + -u / 2 * 1 * (-u / 2) + -u / 2 * -1 * (u / 4) + -u / 2 * 1 * 0 + -u / 2 * 1 * 0) +
        (u / 4 * 1 * (u / 4) + u / 4 * -1 * (-u / 2) + u / 4 * 1 * (u / 4) + u / 4 * -1 * 0 + u / 4 * 1 * 0) +
        (0 * 1 * (u / 4) + 0 * 1 * (-u / 2) + 0 * -1 * (u / 4) + 0 * 1 * 0 + 0 * -1 * 0) +
        (0 * -1 * (u / 4) + 0 * 1 * (-u / 2) + 0 * 1 * (u / 4) + 0 * -1 * 0 + 0 * 1 * 0) = u ^ 2 := by ring
    rw [h1, hu2]
  · rw [sum_fin5]; simp only [sum_fin5]; rw [hcE.1, hcE.2.1, hcE.2.2.1, hcE.2.2.2.1, hcE.2.2.2.2]
    dsimp only [horn5]; norm_num
  · rw [sum_fin5]; simp only [sum_fin5]; rw [hdE.1, hdE.2.1, hdE.2.2.1, hdE.2.2.2.1, hdE.2.2.2.2]
    dsimp only [horn5]
    have h1 : -u / 2 * 1 * (-u / 2) + -u / 2 * -1 * (u / 2) + -u / 2 * 1 * 0 + -u / 2 * 1 * 0 + -u / 2 * -1 * 0 +
        (u / 2 * -1 * (-u / 2) + u / 2 * 1 * (u / 2) + u / 2 * -1 * 0 + u / 2 * 1 * 0 + u / 2 * 1 * 0) +
        (0 * 1 * (-u / 2) + 0 * -1 * (u / 2) + 0 * 1 * 0 + 0 * -1 * 0 + 0 * 1 * 0) +
        (0 * 1 * (-u / 2) + 0 * 1 * (u / 2) + 0 * -1 * 0 + 0 * 1 * 0 + 0 * -1 * 0) +
        (0 * -1 * (-u / 2) + 0 * 1 * (u / 2) + 0 * 1 * 0 + 0 * -1 * 0 + 0 * 1 * 0) = u ^ 2 := by ring
    rw [h1, hu2]

/-- Decay factor `β(λ, μ, τ) = (λ / (λ + 2 μ)) (1 - e^{-(λ + 2 μ) τ})` (eq. `eq:beta-lift`). -/
noncomputable def liftBeta (lam μ τ : ℝ) : ℝ :=
  lam / (lam + 2 * μ) * (1 - Real.exp (-(lam + 2 * μ) * τ))

/-- **Uniform score lower bound for the copy-switch lift (Theorem K.1, eq. `eq:liftcertificate`):**
`β(λ, μ, τ)` is strictly positive and antitone in `μ ≥ 0`, so whenever `0 ≤ μ_h ≤ μ̄` on a
hidden set with total stationary mass `∑_h π_h = 1/2`,
`(3/37) ∑_h π_h β(λ, μ_h, τ)^2 ≥ (3/74) β(λ, μ̄, τ)^2 > 0`. -/
theorem copySwitch_uniform_score_bound {H : Type*} [Fintype H]
    {lam τ μbar : ℝ} {π μ : H → ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hπ_nn : ∀ h, 0 ≤ π h) (hπ_sum : ∑ h : H, π h = 1 / 2)
    (hμ_nn : ∀ h, 0 ≤ μ h) (hμ_le : ∀ h, μ h ≤ μbar) :
    0 < liftBeta lam μbar τ ∧
    (3 / 74 : ℝ) * liftBeta lam μbar τ ^ 2 ≤
      (3 / 37 : ℝ) * ∑ h : H, π h * liftBeta lam (μ h) τ ^ 2 := by
  have hβ_pos : ∀ m : ℝ, 0 < lam + 2 * m → 0 < liftBeta lam m τ := by
    intro m hm
    unfold liftBeta
    have hexp_lt : Real.exp (-(lam + 2 * m) * τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    exact mul_pos (div_pos hlam hm) (by linarith)
  -- `g(x) = (1 - e^{-x τ}) / x` is antitone on `x > 0` because `g'(x) = ((1 + x τ) e^{-x τ} - 1)/x^2 ≤ 0`
  have hg_anti : ∀ x1 x2 : ℝ, 0 < x1 → x1 ≤ x2 →
      (1 - Real.exp (-x2 * τ)) / x2 ≤ (1 - Real.exp (-x1 * τ)) / x1 := by
    intro x1 x2 hx1 h12
    let φ : ℝ → ℝ := fun x => -(1 - Real.exp (-x * τ)) / x
    let φ' : ℝ → ℝ := fun x => (1 - (1 + x * τ) * Real.exp (-x * τ)) / x ^ 2
    have hderiv : ∀ x ∈ Set.Icc x1 x2, HasDerivAt φ (φ' x) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hx1 hx.1
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have harg : HasDerivAt (fun y : ℝ => -y * τ) (-τ) x := by
        have h := (hid.neg).mul_const τ
        have hEq : -1 * τ = -τ := by ring
        rw [← hEq]; exact h
      have hexp := harg.exp
      have hnum : HasDerivAt (fun y : ℝ => -(1 - Real.exp (-y * τ)))
          (Real.exp (-x * τ) * (-τ)) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).sub hexp).neg
        have hEq : -(0 - Real.exp (-x * τ) * -τ) = Real.exp (-x * τ) * (-τ) := by ring
        rw [← hEq]; exact h
      have hq := hnum.div hid hx_ne
      have hEq : (Real.exp (-x * τ) * -τ * x - -(1 - Real.exp (-x * τ)) * 1) / x ^ 2 = φ' x := by
        dsimp only [φ']
        rw [div_eq_div_iff (pow_ne_zero 2 hx_ne) (pow_ne_zero 2 hx_ne)]
        ring
      rw [← hEq]; exact hq
    have hle : φ x1 ≤ φ x2 := by
      refine mono_of_hasDerivAt_nonneg (f' := φ') h12 ?_ ?_ ?_
      · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx; exact hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      · intro x _
        dsimp only [φ']
        have hadd := Real.add_one_le_exp (x * τ)
        have hmul : (1 + x * τ) * Real.exp (-x * τ) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_right hadd (le_of_lt (Real.exp_pos (-x * τ)))
          have h2 : Real.exp (x * τ) * Real.exp (-x * τ) = 1 := by
            rw [← Real.exp_add, show x * τ + -x * τ = 0 by ring, Real.exp_zero]
          rw [h2, add_comm (x * τ) 1] at h1
          exact h1
        exact div_nonneg (by linarith) (sq_nonneg x)
    dsimp only [φ] at hle
    have h1 : -(1 - Real.exp (-x1 * τ)) / x1 = -((1 - Real.exp (-x1 * τ)) / x1) := neg_div _ _
    have h2 : -(1 - Real.exp (-x2 * τ)) / x2 = -((1 - Real.exp (-x2 * τ)) / x2) := neg_div _ _
    linarith
  have hμbar_nn : 0 ≤ μbar := by
    by_cases hne : Nonempty H
    · rcases hne with ⟨h0⟩
      exact le_trans (hμ_nn h0) (hμ_le h0)
    · exfalso
      have hzero : ∑ h : H, π h = 0 :=
        Finset.sum_eq_zero fun h _ => (hne ⟨h⟩).elim
      linarith
  have hbar_pos : 0 < liftBeta lam μbar τ := hβ_pos μbar (by linarith)
  refine ⟨hbar_pos, ?_⟩
  have hterm : ∀ h : H, liftBeta lam μbar τ ^ 2 ≤ liftBeta lam (μ h) τ ^ 2 := by
    intro h
    have h1 : liftBeta lam μbar τ ≤ liftBeta lam (μ h) τ := by
      unfold liftBeta
      have hx1 : 0 < lam + 2 * μ h := by linarith [hμ_nn h]
      have h12 : lam + 2 * μ h ≤ lam + 2 * μbar := by linarith [hμ_le h]
      have hga := hg_anti (lam + 2 * μ h) (lam + 2 * μbar) hx1 h12
      have hrew1 : lam / (lam + 2 * μbar) * (1 - Real.exp (-(lam + 2 * μbar) * τ)) =
          lam * ((1 - Real.exp (-(lam + 2 * μbar) * τ)) / (lam + 2 * μbar)) := by ring
      have hrew2 : lam / (lam + 2 * μ h) * (1 - Real.exp (-(lam + 2 * μ h) * τ)) =
          lam * ((1 - Real.exp (-(lam + 2 * μ h) * τ)) / (lam + 2 * μ h)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hga (le_of_lt hlam)
    exact pow_le_pow_left₀ (le_of_lt hbar_pos) h1 2
  have hsum : (1 / 2 : ℝ) * liftBeta lam μbar τ ^ 2 ≤ ∑ h : H, π h * liftBeta lam (μ h) τ ^ 2 := by
    calc (1 / 2 : ℝ) * liftBeta lam μbar τ ^ 2
        = (∑ h : H, π h) * liftBeta lam μbar τ ^ 2 := by rw [hπ_sum]
      _ = ∑ h : H, π h * liftBeta lam μbar τ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ ∑ h : H, π h * liftBeta lam (μ h) τ ^ 2 :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hterm h) (hπ_nn h)
  linarith

end CopySwitchLift

end

end CompletePositivityRealizations
