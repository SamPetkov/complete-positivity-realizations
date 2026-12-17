import CompletePositivityRealizations.CounterexampleModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Polygon rounding geometry, dual-field stability, and equilibrium upper bound (Appendix E.2 & E.6)

Formalizes the geometric and analytic machinery underlying Theorem 3.5 (`thm:closure`):
- Radial projection into the pentagon `K` (`polygon_radial_projection`).
- Explicit barycentric representation of every point in `K` (`pentagon_barycentric_weights`),
  pointwise squared-distance bound (`pointwise_rounding_sq_bound`,
  eq. `eq:certificate-rounding-pointwise`), and first-moment vertex-distance bound
  (`pointwise_rounding_l1_bound`).
- Shifted quadratic facet-violation bounds (`shifted_pos_bounds`).
- **Lemma E.1 (`strict_rounding_exchange`, `strict_rounding_continuous`, `lem:strict-rounding`)**:
  strongly monotone dual-field stability (`2 K D^2` and `K D^2`), plus the weakly monotone
  first-moment work bound (`weak_first_moment_work`, eq. `eq:weak-first-moment-work`).
- **Corollary E.2 (`observed_transition_penalty`, `observed_transition_affine`,
  `cor:observed-transition-penalty`)**: finite-lag transition penalty bounds.
- Quadratic cancellation identity (`quadratic_cancellation_identity`) and **universal
  equilibrium upper bound** `E_{P'} L_obs ≤ 1/96` (`universal_equilibrium_upper_bound`,
  eq. `eq:certificate-equilibrium-bound`).
- **Lemma E.3 (`fractional_secant_bound`, `fractional_transfer_hs`,
  `lem:fractional-prediction-transfer`)**: sharp fractional transfer of a finite prediction action.
-/

namespace CompletePositivityRealizations

open scoped BigOperators

section PolygonRounding

/-- Radial projection into the pentagon `K`: if `g_1, g_2 ≥ 0` and `g_l ≥ -r_l` for `l = 3, 4, 5`,
setting `η_f = max(0, r_3, r_4, r_5)` and `a = 1 + (5/8) η_f` puts `z = ξ / a` inside `K`
(Appendix E.2). -/
theorem polygon_radial_projection {x y r3 r4 r5 : ℝ}
    (hg0 : 0 ≤ facetG 0 x y) (hg1 : 0 ≤ facetG 1 x y)
    (hg2 : -r3 ≤ facetG 2 x y) (hg3 : -r4 ≤ facetG 3 x y) (hg4 : -r5 ≤ facetG 4 x y) :
    let ηf := max 0 (max r3 (max r4 r5))
    let a := 1 + 5 / 8 * ηf
    0 < a ∧ ∀ l : Fin 5, 0 ≤ facetG l (x / a) (y / a) := by
  intro ηf a
  have hη0 : 0 ≤ ηf := le_max_left _ _
  have hη3 : r3 ≤ ηf := le_trans (le_max_left _ _) (le_max_right _ _)
  have hη4 : r4 ≤ ηf := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hη5 : r5 ≤ ηf := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have ha : 0 < a := by dsimp only [a]; linarith
  refine ⟨ha, fun l => ?_⟩
  have hscale : facetG l (x / a) (y / a) =
      (facetG l x y + (a - 1) * facetB l) / a := by
    unfold facetG
    rw [eq_div_iff (ne_of_gt ha)]
    have hx : x / a * a = x := div_mul_cancel₀ x (ne_of_gt ha)
    have hy : y / a * a = y := div_mul_cancel₀ y (ne_of_gt ha)
    calc (facetB l + facetMx l * (x / a) + facetMy l * (y / a)) * a
        = facetB l * a + facetMx l * (x / a * a) + facetMy l * (y / a * a) := by ring
      _ = facetB l * a + facetMx l * x + facetMy l * y := by rw [hx, hy]
      _ = facetB l + facetMx l * x + facetMy l * y + (a - 1) * facetB l := by ring
  rw [hscale]
  refine div_nonneg ?_ (le_of_lt ha)
  have hba : 8 / 5 ≤ facetB l := by
    fin_cases l <;> dsimp only [facetB] <;> norm_num
  have hshift : ηf ≤ (a - 1) * facetB l := by
    have ha1 : a - 1 = 5 / 8 * ηf := by dsimp only [a]; ring
    rw [ha1]
    nlinarith
  have hgl : -ηf ≤ facetG l x y := by
    fin_cases l
    · change -ηf ≤ facetG 0 x y; linarith
    · change -ηf ≤ facetG 1 x y; linarith
    · change -ηf ≤ facetG 2 x y; linarith
    · change -ηf ≤ facetG 3 x y; linarith
    · change -ηf ≤ facetG 4 x y; linarith
  linarith only [hgl, hshift]

/-- Explicit barycentric representation of every point `(zx, zy)` in the pentagon `K`
as a convex combination of `p_0, ..., p_4`. -/
theorem pentagon_barycentric_weights {zx zy : ℝ} (hg : ∀ l : Fin 5, 0 ≤ facetG l zx zy) :
    ∃ t : Fin 5 → ℝ,
      (∀ i : Fin 5, 0 ≤ t i) ∧
      (∑ i : Fin 5, t i = 1) ∧
      (∑ i : Fin 5, t i * vertexX i = zx) ∧
      (∑ i : Fin 5, t i * vertexY i = zy) := by
  have hg0 : 0 ≤ 2 - 2 * zx - 2 * zy := by
    have := hg 0; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg1 : 0 ≤ 2 + 2 * zx - 2 * zy := by
    have := hg 1; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg2 : 0 ≤ 2 + 2 * zx + zy := by
    have := hg 2; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg3 : 0 ≤ 8 / 5 + 2 * zy := by
    have := hg 3; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  have hg4 : 0 ≤ 2 - 2 * zx + zy := by
    have := hg 4; dsimp only [facetG, facetB, facetMx, facetMy] at this; linarith
  by_cases hy : 0 ≤ zy
  · let t : Fin 5 → ℝ
      | 0 => (1 + zx - zy) / 2
      | 1 => zy
      | 2 => (1 - zx - zy) / 2
      | 3 => 0
      | 4 => 0
    refine ⟨t, fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp only [t] <;> linarith
    · rw [sum_fin5]; dsimp only [t]; ring
    · rw [sum_fin5]; dsimp only [t, vertexX]; ring
    · rw [sum_fin5]; dsimp only [t, vertexY]; ring
  · push_neg at hy
    let α := -(5 / 4) * zy
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith
    have hα1 : α ≤ 1 := by dsimp only [α]; linarith
    have hden : 0 < 2 * (2 + zy) := by linarith
    have hden_ne : 2 * (2 + zy) ≠ 0 := ne_of_gt hden
    let β := (2 + 2 * zx + zy) / (2 * (2 + zy))
    have hβ0 : 0 ≤ β := div_nonneg hg2 (le_of_lt hden)
    have hβ1 : β ≤ 1 := by
      dsimp only [β]
      rw [div_le_one hden]
      linarith
    let t : Fin 5 → ℝ
      | 0 => (1 - α) * β
      | 1 => 0
      | 2 => (1 - α) * (1 - β)
      | 3 => α * (1 - β)
      | 4 => α * β
    refine ⟨t, fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp only [t]
      · exact mul_nonneg (by linarith) hβ0
      · exact le_refl 0
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg hα0 (by linarith)
      · exact mul_nonneg hα0 hβ0
    · rw [sum_fin5]; dsimp only [t]; ring
    · rw [sum_fin5]; dsimp only [t, vertexX]
      have h2β : (2 * β - 1) * (2 + zy) = 2 * zx := by
        dsimp only [β]
        have hcancel : (2 + 2 * zx + zy) / (2 * (2 + zy)) * (2 * (2 + zy)) = 2 + 2 * zx + zy :=
          div_mul_cancel₀ _ hden_ne
        calc (2 * ((2 + 2 * zx + zy) / (2 * (2 + zy))) - 1) * (2 + zy)
            = (2 + 2 * zx + zy) / (2 * (2 + zy)) * (2 * (2 + zy)) - (2 + zy) := by ring
          _ = (2 + 2 * zx + zy) - (2 + zy) := by rw [hcancel]
          _ = 2 * zx := by ring
      have h1α : 1 - (2 / 5) * α = (2 + zy) / 2 := by dsimp only [α]; ring
      calc (1 - α) * β * 1 + 0 * 0 + (1 - α) * (1 - β) * (-1)
            + α * (1 - β) * (-3 / 5) + α * β * (3 / 5)
          = (2 * β - 1) * (1 - (2 / 5) * α) := by ring
        _ = (2 * β - 1) * ((2 + zy) / 2) := by rw [h1α]
        _ = ((2 * β - 1) * (2 + zy)) / 2 := by ring
        _ = (2 * zx) / 2 := by rw [h2β]
        _ = zx := by ring
    · rw [sum_fin5]; dsimp only [t, vertexY, α]; ring

/-- Minimum pairwise squared distance between distinct pentagon vertices is `d_*^2 = 4/5`
(Appendix E.2 & `check_certificate.py` Section B). -/
lemma pentagon_min_dist_sq (i j : Fin 5) (hij : i ≠ j) :
    4 / 5 ≤ (vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | (dsimp only [vertexX, vertexY]; norm_num)

/-- Two-dimensional Euclidean triangle inequality for a finite weighted average:
`√((∑ t_j a_j)^2 + (∑ t_j b_j)^2) ≤ ∑ t_j √(a_j^2 + b_j^2)` when `t_j ≥ 0`. -/
lemma weighted_euclid_norm_le {n : ℕ} {t a b : Fin n → ℝ} (ht : ∀ j, 0 ≤ t j) :
    Real.sqrt ((∑ j : Fin n, t j * a j) ^ 2 + (∑ j : Fin n, t j * b j) ^ 2) ≤
      ∑ j : Fin n, t j * Real.sqrt (a j ^ 2 + b j ^ 2) := by
  set X := ∑ j : Fin n, t j * a j
  set Y := ∑ j : Fin n, t j * b j
  set R := Real.sqrt (X ^ 2 + Y ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hRHS_nonneg : 0 ≤ ∑ j : Fin n, t j * Real.sqrt (a j ^ 2 + b j ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (Real.sqrt_nonneg _)
  by_cases hR0 : R = 0
  · rw [hR0]; exact hRHS_nonneg
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    have hcs : ∀ j : Fin n, X * a j + Y * b j ≤ R * Real.sqrt (a j ^ 2 + b j ^ 2) := by
      intro j
      have hsq : (X * a j + Y * b j) ^ 2 ≤ (X ^ 2 + Y ^ 2) * (a j ^ 2 + b j ^ 2) := by
        have hdiff : (X ^ 2 + Y ^ 2) * (a j ^ 2 + b j ^ 2) - (X * a j + Y * b j) ^ 2 =
            (X * b j - Y * a j) ^ 2 := by ring
        nlinarith [sq_nonneg (X * b j - Y * a j)]
      have hprod_nonneg : 0 ≤ R * Real.sqrt (a j ^ 2 + b j ^ 2) :=
        mul_nonneg hR_nonneg (Real.sqrt_nonneg _)
      have hsq_eq : (R * Real.sqrt (a j ^ 2 + b j ^ 2)) ^ 2 =
          (X ^ 2 + Y ^ 2) * (a j ^ 2 + b j ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have hmul : R * R ≤ R * (∑ j : Fin n, t j * Real.sqrt (a j ^ 2 + b j ^ 2)) := by
      have hRsq : R * R = ∑ j : Fin n, t j * (X * a j + Y * b j) := by
        have h1 : R * R = X ^ 2 + Y ^ 2 := by rw [← sq]; exact Real.sq_sqrt (by positivity)
        rw [h1]
        have h2 : ∑ j : Fin n, t j * (X * a j + Y * b j) =
            X * (∑ j : Fin n, t j * a j) + Y * (∑ j : Fin n, t j * b j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        ring
      rw [hRsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hcs j) (ht j)
      linarith
    exact le_of_mul_le_mul_left hmul hR_pos

set_option maxHeartbeats 800000 in
/-- **Pointwise rounding bounds (eq. `eq:certificate-rounding-pointwise` and first-moment bound):**
For any `(x, y)` with `g_1, g_2 ≥ 0`, `g_l ≥ -r_l` (`l = 3, 4, 5`), `η_f = max(0, r_3, r_4, r_5)`,
and any nearest pentagon vertex `v = p_{i*}` (minimizing `|ξ - p_i|^2`):
1. `|ξ - v|^2 ≤ 1 - |ξ|^2 + (5/4) η_f + (25/32) η_f^2`.
2. `|ξ - v| ≤ (9/4)(1 - |ξ|^2) + (55/16) η_f + (225/256) η_f^2`. -/
theorem pointwise_rounding_bounds {x y r3 r4 r5 : ℝ} {vIdx : Fin 5}
    (hg0 : 0 ≤ facetG 0 x y) (hg1 : 0 ≤ facetG 1 x y)
    (hg2 : -r3 ≤ facetG 2 x y) (hg3 : -r4 ≤ facetG 3 x y) (hg4 : -r5 ≤ facetG 4 x y)
    (hnearest : ∀ i : Fin 5,
      (x - vertexX vIdx) ^ 2 + (y - vertexY vIdx) ^ 2 ≤
        (x - vertexX i) ^ 2 + (y - vertexY i) ^ 2) :
    let ηf := max 0 (max r3 (max r4 r5))
    let vx := vertexX vIdx
    let vy := vertexY vIdx
    (x - vx) ^ 2 + (y - vy) ^ 2 ≤ 1 - (x ^ 2 + y ^ 2) + 5 / 4 * ηf + 25 / 32 * ηf ^ 2 ∧
    Real.sqrt ((x - vx) ^ 2 + (y - vy) ^ 2) ≤
      9 / 4 * (1 - (x ^ 2 + y ^ 2)) + 55 / 16 * ηf + 225 / 256 * ηf ^ 2 := by
  intro ηf vx vy
  have hproj := polygon_radial_projection hg0 hg1 hg2 hg3 hg4
  set a := 1 + 5 / 8 * ηf
  have ha : 0 < a := hproj.1
  have hη0 : 0 ≤ ηf := le_max_left _ _
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith
  set zx := x / a
  set zy := y / a
  have hxz : x = a * zx := by dsimp only [zx]; exact (mul_div_cancel₀ x (ne_of_gt ha)).symm
  have hyz : y = a * zy := by dsimp only [zy]; exact (mul_div_cancel₀ y (ne_of_gt ha)).symm
  have hzdisk : zx ^ 2 + zy ^ 2 ≤ 1 := (polygon_unit_disk_and_vertices hproj.2).1
  rcases pentagon_barycentric_weights hproj.2 with ⟨t, ht_nn, ht_sum, htx, hty⟩
  -- `vIdx` maximizes `ξ · p_i`, hence also maximizes `z · p_i` and minimizes `|z - p_i|^2`
  have hz_dot_max : ∀ i : Fin 5, zx * vertexX i + zy * vertexY i ≤ zx * vx + zy * vy := by
    intro i
    have hni := hnearest i
    have hv1 := vertices_unit_norm vIdx
    have hi1 := vertices_unit_norm i
    have hdot_ξ : x * vertexX i + y * vertexY i ≤ x * vx + y * vy := by nlinarith
    rw [hxz, hyz] at hdot_ξ
    have hmul : a * (zx * vertexX i + zy * vertexY i) ≤ a * (zx * vx + zy * vy) := by linarith
    exact le_of_mul_le_mul_left hmul ha
  have hz_nearest : ∀ i : Fin 5,
      (zx - vx) ^ 2 + (zy - vy) ^ 2 ≤ (zx - vertexX i) ^ 2 + (zy - vertexY i) ^ 2 := by
    intro i
    have hv1 := vertices_unit_norm vIdx
    have hi1 := vertices_unit_norm i
    nlinarith [hz_dot_max i]
  have hz_dot_ge_sq : zx ^ 2 + zy ^ 2 ≤ zx * vx + zy * vy := by
    have havg : ∑ i : Fin 5, t i * (zx * vertexX i + zy * vertexY i) = zx ^ 2 + zy ^ 2 := by
      have h1 : ∑ i : Fin 5, t i * (zx * vertexX i + zy * vertexY i) =
          zx * (∑ i : Fin 5, t i * vertexX i) + zy * (∑ i : Fin 5, t i * vertexY i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, htx, hty]
      ring
    have hle : ∑ i : Fin 5, t i * (zx * vertexX i + zy * vertexY i) ≤
        ∑ i : Fin 5, t i * (zx * vx + zy * vy) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz_dot_max i) (ht_nn i)
    rw [havg, ← Finset.sum_mul, ht_sum, one_mul] at hle
    exact hle
  -- Part 1: squared-distance bound
  have hsq_bound : (x - vx) ^ 2 + (y - vy) ^ 2 ≤
      1 - (x ^ 2 + y ^ 2) + 5 / 4 * ηf + 25 / 32 * ηf ^ 2 := by
    have hv1 := vertices_unit_norm vIdx
    have h1 : (x - vx) ^ 2 + (y - vy) ^ 2 = 1 + a ^ 2 * (zx ^ 2 + zy ^ 2) - 2 * a * (zx * vx + zy * vy) := by
      rw [hxz, hyz]
      have : (a * zx - vx) ^ 2 + (a * zy - vy) ^ 2 =
          (vx ^ 2 + vy ^ 2) + a ^ 2 * (zx ^ 2 + zy ^ 2) - 2 * a * (zx * vx + zy * vy) := by ring
      rw [this, hv1]
    have h2 : 1 + a ^ 2 * (zx ^ 2 + zy ^ 2) - 2 * a * (zx * vx + zy * vy) ≤
        1 - a ^ 2 * (zx ^ 2 + zy ^ 2) + 2 * a * (a - 1) * (zx ^ 2 + zy ^ 2) := by
      nlinarith [hz_dot_ge_sq, ha]
    have h3 : 2 * a * (a - 1) * (zx ^ 2 + zy ^ 2) ≤ 2 * a * (a - 1) := by
      have h2a : 0 ≤ 2 * a * (a - 1) := by nlinarith
      nlinarith
    have h4 : 2 * a * (a - 1) = 5 / 4 * ηf + 25 / 32 * ηf ^ 2 := by dsimp only [a]; ring
    have h5 : a ^ 2 * (zx ^ 2 + zy ^ 2) = x ^ 2 + y ^ 2 := by rw [hxz, hyz]; ring
    linarith
  -- Part 2: first-moment bound via barycentric pair energy
  have hz_l1_bound : Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤ 9 / 4 * (1 - (zx ^ 2 + zy ^ 2)) := by
    set dstar := Real.sqrt (4 / 5)
    have hdstar_pos : 0 < dstar := Real.sqrt_pos.mpr (by norm_num)
    have hdstar_sq : dstar ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
    -- Step 2a: `1 - |z|^2 = (1/2) ∑_i ∑_j t_i t_j |p_i - p_j|^2`
    have henergy : 1 - (zx ^ 2 + zy ^ 2) =
        (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5,
          t i * t j * ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) := by
      have h1 : ∑ i : Fin 5, ∑ j : Fin 5,
          t i * t j * ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) =
          2 * (1 - (zx ^ 2 + zy ^ 2)) := by
        have hterm : ∀ i j : Fin 5,
            t i * t j * ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) =
            2 * (t i * t j) - 2 * ((t i * vertexX i) * (t j * vertexX j))
              - 2 * ((t i * vertexY i) * (t j * vertexY j)) := fun i j => by
          have hi := vertices_unit_norm i
          have hj := vertices_unit_norm j
          calc t i * t j * ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2)
              = t i * t j * ((vertexX i ^ 2 + vertexY i ^ 2) + (vertexX j ^ 2 + vertexY j ^ 2)
                  - 2 * vertexX i * vertexX j - 2 * vertexY i * vertexY j) := by ring
            _ = t i * t j * (1 + 1 - 2 * vertexX i * vertexX j - 2 * vertexY i * vertexY j) := by
                  rw [hi, hj]
            _ = _ := by ring
        simp_rw [hterm]
        have hA : ∑ i : Fin 5, ∑ j : Fin 5, 2 * (t i * t j) = 2 := by
          have : ∑ i : Fin 5, ∑ j : Fin 5, 2 * (t i * t j) =
              2 * ((∑ i : Fin 5, t i) * (∑ j : Fin 5, t j)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [this, ht_sum]; ring
        have hB : ∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexX i) * (t j * vertexX j)) =
            2 * zx ^ 2 := by
          have : ∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexX i) * (t j * vertexX j)) =
              2 * ((∑ i : Fin 5, t i * vertexX i) * (∑ j : Fin 5, t j * vertexX j)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [this, htx]; ring
        have hC : ∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexY i) * (t j * vertexY j)) =
            2 * zy ^ 2 := by
          have : ∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexY i) * (t j * vertexY j)) =
              2 * ((∑ i : Fin 5, t i * vertexY i) * (∑ j : Fin 5, t j * vertexY j)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [this, hty]; ring
        have hsplit : ∑ i : Fin 5, ∑ j : Fin 5,
            (2 * (t i * t j) - 2 * ((t i * vertexX i) * (t j * vertexX j))
              - 2 * ((t i * vertexY i) * (t j * vertexY j))) =
            (∑ i : Fin 5, ∑ j : Fin 5, 2 * (t i * t j))
            - (∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexX i) * (t j * vertexX j)))
            - (∑ i : Fin 5, ∑ j : Fin 5, 2 * ((t i * vertexY i) * (t j * vertexY j))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        rw [hsplit, hA, hB, hC]
        ring
      linarith
    -- Step 2b: `|p_i - p_j|^2 ≥ d_* |p_i - p_j|` for all `i, j`
    have hpair_ge : ∀ i j : Fin 5,
        dstar * Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) ≤
          (vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, Real.sqrt_zero, mul_zero, le_refl]
      · have hdist := pentagon_min_dist_sq i j hij
        have hr_ge : dstar ≤ Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) :=
          Real.sqrt_le_sqrt hdist
        have hsq : Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) *
            Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) =
            (vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2 :=
          Real.mul_self_sqrt (by positivity)
        calc dstar * Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2)
            ≤ Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) *
                Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) :=
              mul_le_mul_of_nonneg_right hr_ge (Real.sqrt_nonneg _)
          _ = (vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2 := hsq
    -- Step 2c: Conditional Jensen `∑_j t_j |p_i - p_j| ≥ |p_i - z| ≥ |v - z|`
    have hjensen : ∀ i : Fin 5,
        Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤
          ∑ j : Fin 5, t j * Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) := by
      intro i
      have htri := weighted_euclid_norm_le ht_nn
        (a := fun j => vertexX i - vertexX j) (b := fun j => vertexY i - vertexY j)
      have hx_eq : ∑ j : Fin 5, t j * (vertexX i - vertexX j) = vertexX i - zx := by
        have h1 : ∑ j : Fin 5, t j * (vertexX i - vertexX j) =
            (∑ j : Fin 5, t j) * vertexX i - ∑ j : Fin 5, t j * vertexX j := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ht_sum, one_mul, htx]
      have hy_eq : ∑ j : Fin 5, t j * (vertexY i - vertexY j) = vertexY i - zy := by
        have h1 : ∑ j : Fin 5, t j * (vertexY i - vertexY j) =
            (∑ j : Fin 5, t j) * vertexY i - ∑ j : Fin 5, t j * vertexY j := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ht_sum, one_mul, hty]
      rw [hx_eq, hy_eq] at htri
      have hmin : Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤
          Real.sqrt ((vertexX i - zx) ^ 2 + (vertexY i - zy) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have := hz_nearest i
        linarith [show (vertexX i - zx) ^ 2 + (vertexY i - zy) ^ 2 =
          (zx - vertexX i) ^ 2 + (zy - vertexY i) ^ 2 by ring]
      exact le_trans hmin htri
    have hlower : (dstar / 2) * Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤
        1 - (zx ^ 2 + zy ^ 2) := by
      rw [henergy]
      have h1 : dstar * Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤
          ∑ i : Fin 5, ∑ j : Fin 5,
            t i * t j * ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) := by
        calc dstar * Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2)
            = dstar * ((∑ i : Fin 5, t i) * Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2)) := by
                rw [ht_sum, one_mul]
          _ = ∑ i : Fin 5, t i * (dstar * Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : Fin 5, t i * (dstar * ∑ j : Fin 5, t j *
                Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2)) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hjensen i) (le_of_lt hdstar_pos)) (ht_nn i)
          _ = ∑ i : Fin 5, ∑ j : Fin 5, t i * t j *
                (dstar * Real.sqrt ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, t i * t j *
                ((vertexX i - vertexX j) ^ 2 + (vertexY i - vertexY j) ^ 2) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hpair_ge i j) (mul_nonneg (ht_nn i) (ht_nn j))
      linarith
    have hcoeff : 2 / dstar ≤ 9 / 4 := by
      rw [div_le_iff₀ hdstar_pos]
      have hsq : (2 : ℝ) ^ 2 ≤ (9 / 4 * dstar) ^ 2 := by
        rw [mul_pow, hdstar_sq]
        norm_num
      nlinarith only [hsq, hdstar_pos]
    have hmul : Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) ≤ (2 / dstar) * (1 - (zx ^ 2 + zy ^ 2)) := by
      have h2 : (dstar / 2) * ((2 / dstar) * (1 - (zx ^ 2 + zy ^ 2))) = 1 - (zx ^ 2 + zy ^ 2) := by
        have hne : dstar ≠ 0 := ne_of_gt hdstar_pos
        calc (dstar / 2) * ((2 / dstar) * (1 - (zx ^ 2 + zy ^ 2)))
            = (dstar / dstar) * (1 - (zx ^ 2 + zy ^ 2)) := by ring
          _ = 1 * (1 - (zx ^ 2 + zy ^ 2)) := by rw [div_self hne]
          _ = 1 - (zx ^ 2 + zy ^ 2) := one_mul _
      have hpos : 0 < dstar / 2 := by linarith only [hdstar_pos]
      nlinarith only [hlower, h2, hpos]
    have h1mz : 0 ≤ 1 - (zx ^ 2 + zy ^ 2) := by linarith only [hzdisk]
    nlinarith only [hmul, hcoeff, h1mz]
  -- Step 2d: Rescale `ξ = a z`: `|ξ - v| ≤ (a - 1)|z| + |z - v|`
  have hl1_bound : Real.sqrt ((x - vx) ^ 2 + (y - vy) ^ 2) ≤
      9 / 4 * (1 - (x ^ 2 + y ^ 2)) + 55 / 16 * ηf + 225 / 256 * ηf ^ 2 := by
    have htri : Real.sqrt ((x - vx) ^ 2 + (y - vy) ^ 2) ≤
        (a - 1) * Real.sqrt (zx ^ 2 + zy ^ 2) + Real.sqrt ((zx - vx) ^ 2 + (zy - vy) ^ 2) := by
      -- Two-term triangle inequality `(x - vx, y - vy) = ((a-1) zx, (a-1) zy) + (zx - vx, zy - vy)`
      have h1 : x - vx = (a - 1) * zx + (zx - vx) := by rw [hxz]; ring
      have h2 : y - vy = (a - 1) * zy + (zy - vy) := by rw [hyz]; ring
      rw [h1, h2]
      set u1 := (a - 1) * zx
      set u2 := (a - 1) * zy
      set v1 := zx - vx
      set v2 := zy - vy
      have hcs : u1 * v1 + u2 * v2 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2) := by
        have hsq : (u1 * v1 + u2 * v2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
          have : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2 =
              (u1 * v2 - u2 * v1) ^ 2 := by ring
          linarith only [this, sq_nonneg (u1 * v2 - u2 * v1)]
        have hprod : (Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 2 =
            (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith only [hsq, hprod, mul_nonneg (Real.sqrt_nonneg (u1 ^ 2 + u2 ^ 2)) (Real.sqrt_nonneg (v1 ^ 2 + v2 ^ 2))]
      have hu_norm : Real.sqrt (u1 ^ 2 + u2 ^ 2) = (a - 1) * Real.sqrt (zx ^ 2 + zy ^ 2) := by
        have hfac : u1 ^ 2 + u2 ^ 2 = (a - 1) ^ 2 * (zx ^ 2 + zy ^ 2) := by dsimp only [u1, u2]; ring
        rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [ha1])]
      have hsq_le : (u1 + v1) ^ 2 + (u2 + v2) ^ 2 ≤
          (Real.sqrt (u1 ^ 2 + u2 ^ 2) + Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 2 := by
        have hexp : (Real.sqrt (u1 ^ 2 + u2 ^ 2) + Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 2 =
            (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) +
            2 * (Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2)) := by
          rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        have hlhs : (u1 + v1) ^ 2 + (u2 + v2) ^ 2 =
            (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) + 2 * (u1 * v1 + u2 * v2) := by ring
        linarith only [hexp, hlhs, hcs]
      have hfin := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hu_norm] at hfin
      exact hfin
    have hz_norm_le : Real.sqrt (zx ^ 2 + zy ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hzdisk
    have h1mz_eq : 1 - (zx ^ 2 + zy ^ 2) = 1 - (x ^ 2 + y ^ 2) + (a ^ 2 - 1) * (zx ^ 2 + zy ^ 2) := by
      have : x ^ 2 + y ^ 2 = a ^ 2 * (zx ^ 2 + zy ^ 2) := by rw [hxz, hyz]; ring
      linarith only [this]
    have ha2_nn : 0 ≤ a ^ 2 - 1 := by nlinarith only [ha1]
    have hcoeff_eq : (a - 1) + 9 / 4 * (a ^ 2 - 1) = 55 / 16 * ηf + 225 / 256 * ηf ^ 2 := by
      dsimp only [a]; ring
    nlinarith only [htri, hz_l1_bound, hz_norm_le, h1mz_eq, hzdisk, ha1, ha2_nn, hcoeff_eq]
  exact ⟨hsq_bound, hl1_bound⟩

/-- Shifted quadratic upper bounds for the positive part `r_+ = max(r, 0)` when `c ≥ c_min > 0`
(Appendix E.2). -/
lemma shifted_pos_bounds {r c cmin : ℝ} (hcmin : 0 < cmin) (hc : cmin ≤ c) :
    max r 0 ≤ (r + c) ^ 2 / (4 * cmin) ∧ (max r 0) ^ 2 ≤ (r + c) ^ 2 := by
  by_cases hr : r ≤ 0
  · rw [max_eq_right hr]
    exact ⟨div_nonneg (sq_nonneg _) (by linarith), by nlinarith [sq_nonneg (r + c)]⟩
  · push_neg at hr
    rw [max_eq_left (le_of_lt hr)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have h1 : 4 * c * r ≤ (r + c) ^ 2 := by nlinarith [sq_nonneg (r - c)]
      nlinarith
    · nlinarith

end PolygonRounding

section DualFieldStability

/-- **Lemma E.1 (Strongly monotone dual-field stability — exchange-symmetric pair,
eq. `eq:strict-rounding-exchange`).**
For any finite exchange-symmetric joint law `P(s, t) = P(t, s) ≥ 0` on `Ω × Ω`, core indicator
`e`, coordinates `(ξx, ξy)`, vertex map `v : Ω → Fin N`, and strongly monotone dual field
`(wx, wy)` satisfying `|w_i - w_j|^2 ≤ 4 K A_{ij}` with `A_{ij} > 0` for `i ≠ j`:
`E[w(e_0, v_0) · (ξ_h - ξ_0 e_h)] ≤ 2 K D^2`. -/
theorem strict_rounding_exchange {Ω : Type*} [Fintype Ω] {N : ℕ}
    {P : Ω → Ω → ℝ} {e ξx ξy : Ω → ℝ} {v : Ω → Fin N}
    {px py wx wy : Fin N → ℝ} {K : ℝ}
    (hP_nonneg : ∀ s t, 0 ≤ P s t)
    (hP_symm : ∀ s t, P s t = P t s)
    (hK_nonneg : 0 ≤ K)
    (he_bool : ∀ s, e s = 0 ∨ e s = 1)
    (hξ_supp : ∀ s, e s = 0 → ξx s = 0 ∧ ξy s = 0)
    (hmon : ∀ i j : Fin N, i ≠ j →
      0 < (wx i - wx j) * (px i - px j) + (wy i - wy j) * (py i - py j) ∧
      (wx i - wx j) ^ 2 + (wy i - wy j) ^ 2 ≤
        4 * K * ((wx i - wx j) * (px i - px j) + (wy i - wy j) * (py i - py j))) :
    let ux : Ω → ℝ := fun s => e s * (ξx s - px (v s))
    let uy : Ω → ℝ := fun s => e s * (ξy s - py (v s))
    let D2 : ℝ := ∑ s : Ω, (∑ t : Ω, P s t) * (ux s ^ 2 + uy s ^ 2)
    ∑ s : Ω, ∑ t : Ω, P s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
      wy (v s) * (ξy t - ξy s * e t))) ≤ 2 * K * D2 := by
  intro ux uy D2
  -- Step 1: Symmetrize the integrand on the core-core sector
  have hterm_cc : ∀ s t : Ω,
      e s * (wx (v s) * (ξx t - ξx s * e t) + wy (v s) * (ξy t - ξy s * e t)) =
      e s * e t * (wx (v s) * (ξx t - ξx s) + wy (v s) * (ξy t - ξy s)) := by
    intro s t
    rcases he_bool s with hs0 | hs1 <;> rcases he_bool t with ht0 | ht1
    · rw [hs0, ht0]; ring
    · rw [hs0, ht1]; ring
    · rw [hs1, ht0, (hξ_supp t ht0).1, (hξ_supp t ht0).2]; ring
    · rw [hs1, ht1]; ring
  have hsym_id :
      ∑ s : Ω, ∑ t : Ω, P s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
        wy (v s) * (ξy t - ξy s * e t))) =
      (1 / 2 : ℝ) * ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
        ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
    simp_rw [hterm_cc]
    have hswap : ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
        wy (v s) * (ξy t - ξy s))) =
        ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
          wy (v t) * (ξy t - ξy s))) := by
      calc ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
            wy (v s) * (ξy t - ξy s)))
          = ∑ t : Ω, ∑ s : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
              wy (v s) * (ξy t - ξy s))) := Finset.sum_comm
        _ = ∑ s : Ω, ∑ t : Ω, P t s * (e t * e s * (wx (v t) * (ξx s - ξx t) +
              wy (v t) * (ξy s - ξy t))) := rfl
        _ = ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
              wy (v t) * (ξy t - ξy s))) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [hP_symm t s]; ring
    have hadd : 2 * (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
        wy (v s) * (ξy t - ξy s)))) =
        ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
          ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
      have h2 := congrArg (fun z => (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
        (wx (v s) * (ξx t - ξx s) + wy (v s) * (ξy t - ξy s)))) + z) hswap
      have hcomb : (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
            wy (v s) * (ξy t - ξy s)))) +
          (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
            wy (v t) * (ξy t - ξy s)))) =
          ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
            ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    linarith
  -- Step 2: Pointwise completed-square bound `(1/2) * integrand ≤ (K/2) * |u_t - u_s|^2`
  have hpointwise : ∀ s t : Ω,
      (1 / 2 : ℝ) * (e s * e t *
        ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) ≤
      (K / 2) * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) := by
    intro s t
    rcases he_bool s with hs0 | hs1
    · rw [hs0]; simp only [zero_mul, mul_zero]
      exact mul_nonneg (by linarith) (by positivity)
    · rcases he_bool t with ht0 | ht1
      · rw [ht0]; simp only [zero_mul, mul_zero]
        exact mul_nonneg (by linarith only [hK_nonneg]) (by positivity)
      · have huxs : ux s = ξx s - px (v s) := by dsimp only [ux]; rw [hs1, one_mul]
        have huys : uy s = ξy s - py (v s) := by dsimp only [uy]; rw [hs1, one_mul]
        have huxt : ux t = ξx t - px (v t) := by dsimp only [ux]; rw [ht1, one_mul]
        have huyt : uy t = ξy t - py (v t) := by dsimp only [uy]; rw [ht1, one_mul]
        rw [hs1, ht1, one_mul, one_mul, huxs, huys, huxt, huyt]
        by_cases hvv : v s = v t
        · rw [hvv]
          simp only [sub_self, zero_mul, add_zero, mul_zero]
          exact mul_nonneg (by linarith only [hK_nonneg]) (by positivity)
        · have hA := (hmon (v s) (v t) hvv).1
          have hW := (hmon (v s) (v t) hvv).2
          set A := (wx (v s) - wx (v t)) * (px (v s) - px (v t)) +
            (wy (v s) - wy (v t)) * (py (v s) - py (v t))
          set dx := (ξx t - px (v t)) - (ξx s - px (v s))
          set dy := (ξy t - py (v t)) - (ξy s - py (v s))
          set dwx := wx (v s) - wx (v t)
          set dwy := wy (v s) - wy (v t)
          have hdecomp : dwx * (ξx t - ξx s) + dwy * (ξy t - ξy s) =
              -A + (dwx * dx + dwy * dy) := by
            dsimp only [A, dx, dy, dwx, dwy]; ring
          rw [hdecomp]
          have hcs : (dwx * dx + dwy * dy) ^ 2 ≤ (dwx ^ 2 + dwy ^ 2) * (dx ^ 2 + dy ^ 2) := by
            have : (dwx ^ 2 + dwy ^ 2) * (dx ^ 2 + dy ^ 2) - (dwx * dx + dwy * dy) ^ 2 =
                (dwx * dy - dwy * dx) ^ 2 := by ring
            linarith only [this, sq_nonneg (dwx * dy - dwy * dx)]
          have hcomp : dwx * dx + dwy * dy ≤ A + K * (dx ^ 2 + dy ^ 2) := by
            have h4 : (dwx * dx + dwy * dy) ^ 2 ≤ 4 * A * (K * (dx ^ 2 + dy ^ 2)) := by
              have hmul := mul_le_mul_of_nonneg_right hW (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
              have heq : 4 * K * A * (dx ^ 2 + dy ^ 2) = 4 * A * (K * (dx ^ 2 + dy ^ 2)) := by ring
              linarith only [hcs, hmul, heq]
            have hA_nn : 0 ≤ A := le_of_lt hA
            have hK_nn : 0 ≤ K * (dx ^ 2 + dy ^ 2) :=
              mul_nonneg hK_nonneg (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
            have hsq_le : (dwx * dx + dwy * dy) ^ 2 ≤ (A + K * (dx ^ 2 + dy ^ 2)) ^ 2 := by
              have hid : (A + K * (dx ^ 2 + dy ^ 2)) ^ 2 - 4 * A * (K * (dx ^ 2 + dy ^ 2)) =
                  (A - K * (dx ^ 2 + dy ^ 2)) ^ 2 := by ring
              linarith only [h4, hid, sq_nonneg (A - K * (dx ^ 2 + dy ^ 2))]
            have hsum_nn : 0 ≤ A + K * (dx ^ 2 + dy ^ 2) := add_nonneg hA_nn hK_nn
            have habs : |dwx * dx + dwy * dy| ≤ A + K * (dx ^ 2 + dy ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hsum_nn]
              exact Real.sqrt_le_sqrt hsq_le
            exact le_trans (le_abs_self _) habs
          linarith only [hcomp]
  -- Step 3: `∑_{s,t} P_{st} |u_t - u_s|^2 ≤ 4 D^2`
  have hinc : ∑ s : Ω, ∑ t : Ω, P s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) ≤ 4 * D2 := by
    have hpt : ∀ s t : Ω, (ux t - ux s) ^ 2 + (uy t - uy s) ^ 2 ≤
        2 * (ux s ^ 2 + uy s ^ 2) + 2 * (ux t ^ 2 + uy t ^ 2) := fun s t => by
      nlinarith [sq_nonneg (ux t + ux s), sq_nonneg (uy t + uy s)]
    have hle : ∑ s : Ω, ∑ t : Ω, P s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) ≤
        ∑ s : Ω, ∑ t : Ω, P s t * (2 * (ux s ^ 2 + uy s ^ 2) + 2 * (ux t ^ 2 + uy t ^ 2)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hpt s t) (hP_nonneg s t)
    have hsym_D2 : ∑ s : Ω, ∑ t : Ω, P s t * (ux t ^ 2 + uy t ^ 2) = D2 := by
      calc ∑ s : Ω, ∑ t : Ω, P s t * (ux t ^ 2 + uy t ^ 2)
          = ∑ t : Ω, ∑ s : Ω, P t s * (ux t ^ 2 + uy t ^ 2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by rw [hP_symm s t]
        _ = D2 := by
              dsimp only [D2]
              refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
    have hleft_D2 : ∑ s : Ω, ∑ t : Ω, P s t * (ux s ^ 2 + uy s ^ 2) = D2 := by
      dsimp only [D2]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
    have hexp : ∑ s : Ω, ∑ t : Ω, P s t * (2 * (ux s ^ 2 + uy s ^ 2) + 2 * (ux t ^ 2 + uy t ^ 2)) =
        2 * (∑ s : Ω, ∑ t : Ω, P s t * (ux s ^ 2 + uy s ^ 2)) +
        2 * (∑ s : Ω, ∑ t : Ω, P s t * (ux t ^ 2 + uy t ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hexp, hleft_D2, hsym_D2] at hle
    linarith
  rw [hsym_id]
  have h1 : (1 / 2 : ℝ) * ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
      ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) ≤
      (K / 2) * ∑ s : Ω, ∑ t : Ω, P s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hpt := mul_le_mul_of_nonneg_left (hpointwise s t) (hP_nonneg s t)
    linarith
  nlinarith

/-- **Lemma E.1 (Continuous-time reversible bound, eq. `eq:strict-rounding-continuous`):**
When the joint law `P(s, t) = π_s T_{st}` comes from a reversible positive-semidefinite
Markov operator (`⟨f, T f⟩_π ≥ 0`), the squared increment satisfies `E|u_h - u_0|^2 ≤ 2 D^2`,
tightening `2 K D^2` to `K D^2`. -/
theorem strict_rounding_continuous {Ω : Type*} [Fintype Ω] {N : ℕ}
    {π : Ω → ℝ} {T : Ω → Ω → ℝ} {e ξx ξy : Ω → ℝ} {v : Ω → Fin N}
    {px py wx wy : Fin N → ℝ} {K : ℝ}
    (hπ_nonneg : ∀ s, 0 ≤ π s)
    (hT_nonneg : ∀ s t, 0 ≤ T s t)
    (hT_row : ∀ s, ∑ t : Ω, T s t = 1)
    (hT_rev : ∀ s t, π s * T s t = π t * T t s)
    (hT_psd : ∀ f : Ω → ℝ, 0 ≤ piInner π f (matVec T f))
    (hK_nonneg : 0 ≤ K)
    (he_bool : ∀ s, e s = 0 ∨ e s = 1)
    (hξ_supp : ∀ s, e s = 0 → ξx s = 0 ∧ ξy s = 0)
    (hmon : ∀ i j : Fin N, i ≠ j →
      0 < (wx i - wx j) * (px i - px j) + (wy i - wy j) * (py i - py j) ∧
      (wx i - wx j) ^ 2 + (wy i - wy j) ^ 2 ≤
        4 * K * ((wx i - wx j) * (px i - px j) + (wy i - wy j) * (py i - py j))) :
    let ux : Ω → ℝ := fun s => e s * (ξx s - px (v s))
    let uy : Ω → ℝ := fun s => e s * (ξy s - py (v s))
    let D2 : ℝ := ∑ s : Ω, π s * (ux s ^ 2 + uy s ^ 2)
    ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
      wy (v s) * (ξy t - ξy s * e t))) ≤ K * D2 := by
  intro ux uy D2
  have hP_nonneg : ∀ s t, 0 ≤ π s * T s t := fun s t => mul_nonneg (hπ_nonneg s) (hT_nonneg s t)
  have hinc : ∑ s : Ω, ∑ t : Ω, π s * T s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) ≤ 2 * D2 := by
    have hsplit : ∀ f : Ω → ℝ,
        ∑ s : Ω, ∑ t : Ω, π s * T s t * (f t - f s) ^ 2 =
          2 * (∑ s : Ω, π s * f s ^ 2) - 2 * piInner π f (matVec T f) := by
      intro f
      have hA : ∑ s : Ω, ∑ t : Ω, π s * T s t * f s ^ 2 = ∑ s : Ω, π s * f s ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : ∑ t : Ω, π s * T s t * f s ^ 2 = (π s * f s ^ 2) * ∑ t : Ω, T s t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        rw [h1, hT_row s, mul_one]
      have hB : ∑ s : Ω, ∑ t : Ω, π s * T s t * f t ^ 2 = ∑ s : Ω, π s * f s ^ 2 := by
        calc ∑ s : Ω, ∑ t : Ω, π s * T s t * f t ^ 2
            = ∑ s : Ω, ∑ t : Ω, π t * T t s * f t ^ 2 :=
                Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hT_rev s t]
          _ = ∑ t : Ω, ∑ s : Ω, π t * T t s * f t ^ 2 := Finset.sum_comm
          _ = ∑ t : Ω, π t * f t ^ 2 := hA
      have hC : ∑ s : Ω, ∑ t : Ω, π s * T s t * (f s * f t) = piInner π f (matVec T f) := by
        unfold piInner matVec
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hexp : ∑ s : Ω, ∑ t : Ω, π s * T s t * (f t - f s) ^ 2 =
          (∑ s : Ω, ∑ t : Ω, π s * T s t * f t ^ 2)
          - 2 * (∑ s : Ω, ∑ t : Ω, π s * T s t * (f s * f t))
          + (∑ s : Ω, ∑ t : Ω, π s * T s t * f s ^ 2) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hexp, hA, hB, hC]
      ring
    have hsum : ∑ s : Ω, ∑ t : Ω, π s * T s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) =
        (∑ s : Ω, ∑ t : Ω, π s * T s t * (ux t - ux s) ^ 2) +
        (∑ s : Ω, ∑ t : Ω, π s * T s t * (uy t - uy s) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hD2_split : D2 = (∑ s : Ω, π s * ux s ^ 2) + (∑ s : Ω, π s * uy s ^ 2) := by
      dsimp only [D2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum, hsplit ux, hsplit uy, hD2_split]
    linarith [hT_psd ux, hT_psd uy]
  -- Reuse the pointwise symmetrization and completed square from `strict_rounding_exchange`
  have hterm_cc : ∀ s t : Ω,
      e s * (wx (v s) * (ξx t - ξx s * e t) + wy (v s) * (ξy t - ξy s * e t)) =
      e s * e t * (wx (v s) * (ξx t - ξx s) + wy (v s) * (ξy t - ξy s)) := by
    intro s t
    rcases he_bool s with hs0 | hs1 <;> rcases he_bool t with ht0 | ht1
    · rw [hs0, ht0]; ring
    · rw [hs0, ht1]; ring
    · rw [hs1, ht0, (hξ_supp t ht0).1, (hξ_supp t ht0).2]; ring
    · rw [hs1, ht1]; ring
  have hsym_id :
      ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
        wy (v s) * (ξy t - ξy s * e t))) =
      (1 / 2 : ℝ) * ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t *
        ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
    simp_rw [hterm_cc]
    have hswap : ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
        wy (v s) * (ξy t - ξy s))) =
        ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
          wy (v t) * (ξy t - ξy s))) := by
      calc ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
            wy (v s) * (ξy t - ξy s)))
          = ∑ t : Ω, ∑ s : Ω, π s * T s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
              wy (v s) * (ξy t - ξy s))) := Finset.sum_comm
        _ = ∑ s : Ω, ∑ t : Ω, π t * T t s * (e t * e s * (wx (v t) * (ξx s - ξx t) +
              wy (v t) * (ξy s - ξy t))) := rfl
        _ = ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
              wy (v t) * (ξy t - ξy s))) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [hT_rev t s]; ring
    have hcomb : (∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
          wy (v s) * (ξy t - ξy s)))) +
        (∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
          wy (v t) * (ξy t - ξy s)))) =
        ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t *
          ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hpointwise : ∀ s t : Ω,
      (1 / 2 : ℝ) * (e s * e t *
        ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) ≤
      (K / 2) * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) := by
    intro s t
    rcases he_bool s with hs0 | hs1
    · rw [hs0]; simp only [zero_mul, mul_zero]; exact mul_nonneg (by linarith) (by positivity)
    · rcases he_bool t with ht0 | ht1
      · rw [ht0]; simp only [zero_mul, mul_zero]; exact mul_nonneg (by linarith only [hK_nonneg]) (by positivity)
      · have huxs : ux s = ξx s - px (v s) := by dsimp only [ux]; rw [hs1, one_mul]
        have huys : uy s = ξy s - py (v s) := by dsimp only [uy]; rw [hs1, one_mul]
        have huxt : ux t = ξx t - px (v t) := by dsimp only [ux]; rw [ht1, one_mul]
        have huyt : uy t = ξy t - py (v t) := by dsimp only [uy]; rw [ht1, one_mul]
        rw [hs1, ht1, one_mul, one_mul, huxs, huys, huxt, huyt]
        by_cases hvv : v s = v t
        · rw [hvv]; simp only [sub_self, zero_mul, add_zero, mul_zero]
          exact mul_nonneg (by linarith only [hK_nonneg]) (by positivity)
        · have hA := (hmon (v s) (v t) hvv).1
          have hW := (hmon (v s) (v t) hvv).2
          set A := (wx (v s) - wx (v t)) * (px (v s) - px (v t)) +
            (wy (v s) - wy (v t)) * (py (v s) - py (v t))
          set dx := (ξx t - px (v t)) - (ξx s - px (v s))
          set dy := (ξy t - py (v t)) - (ξy s - py (v s))
          set dwx := wx (v s) - wx (v t)
          set dwy := wy (v s) - wy (v t)
          have hdecomp : dwx * (ξx t - ξx s) + dwy * (ξy t - ξy s) =
              -A + (dwx * dx + dwy * dy) := by dsimp only [A, dx, dy, dwx, dwy]; ring
          rw [hdecomp]
          have hcs : (dwx * dx + dwy * dy) ^ 2 ≤ (dwx ^ 2 + dwy ^ 2) * (dx ^ 2 + dy ^ 2) := by
            have : (dwx ^ 2 + dwy ^ 2) * (dx ^ 2 + dy ^ 2) - (dwx * dx + dwy * dy) ^ 2 =
                (dwx * dy - dwy * dx) ^ 2 := by ring
            linarith only [this, sq_nonneg (dwx * dy - dwy * dx)]
          have hcomp : dwx * dx + dwy * dy ≤ A + K * (dx ^ 2 + dy ^ 2) := by
            have h4 : (dwx * dx + dwy * dy) ^ 2 ≤ 4 * A * (K * (dx ^ 2 + dy ^ 2)) := by
              have hmul := mul_le_mul_of_nonneg_right hW (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
              have heq : 4 * K * A * (dx ^ 2 + dy ^ 2) = 4 * A * (K * (dx ^ 2 + dy ^ 2)) := by ring
              linarith only [hcs, hmul, heq]
            have hA_nn : 0 ≤ A := le_of_lt hA
            have hK_nn : 0 ≤ K * (dx ^ 2 + dy ^ 2) :=
              mul_nonneg hK_nonneg (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
            have hsq_le : (dwx * dx + dwy * dy) ^ 2 ≤ (A + K * (dx ^ 2 + dy ^ 2)) ^ 2 := by
              have hid : (A + K * (dx ^ 2 + dy ^ 2)) ^ 2 - 4 * A * (K * (dx ^ 2 + dy ^ 2)) =
                  (A - K * (dx ^ 2 + dy ^ 2)) ^ 2 := by ring
              linarith only [h4, hid, sq_nonneg (A - K * (dx ^ 2 + dy ^ 2))]
            have hsum_nn : 0 ≤ A + K * (dx ^ 2 + dy ^ 2) := add_nonneg hA_nn hK_nn
            have habs : |dwx * dx + dwy * dy| ≤ A + K * (dx ^ 2 + dy ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hsum_nn]
              exact Real.sqrt_le_sqrt hsq_le
            exact le_trans (le_abs_self _) habs
          linarith only [hcomp]
  rw [hsym_id]
  have h1 : (1 / 2 : ℝ) * ∑ s : Ω, ∑ t : Ω, π s * T s t * (e s * e t *
      ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) ≤
      (K / 2) * ∑ s : Ω, ∑ t : Ω, π s * T s t * ((ux t - ux s) ^ 2 + (uy t - uy s) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hpt := mul_le_mul_of_nonneg_left (hpointwise s t) (hP_nonneg s t)
    linarith
  nlinarith

/-- **Weakly monotone first-moment work bound (eq. `eq:weak-first-moment-work`):**
Whenever `A_{ij} = (w_i - w_j) · (p_i - p_j) ≥ 0` and `|w_i - w_j| ≤ M`, any exchange-symmetric
pair satisfies `E[w(e_0, v_0) · (ξ_h - ξ_0 e_h)] ≤ M · E|u|`. -/
theorem weak_first_moment_work {Ω : Type*} [Fintype Ω] {N : ℕ}
    {P : Ω → Ω → ℝ} {e ξx ξy : Ω → ℝ} {v : Ω → Fin N}
    {px py wx wy : Fin N → ℝ} {M : ℝ}
    (hP_nonneg : ∀ s t, 0 ≤ P s t)
    (hP_symm : ∀ s t, P s t = P t s)
    (hM_nonneg : 0 ≤ M)
    (he_bool : ∀ s, e s = 0 ∨ e s = 1)
    (hξ_supp : ∀ s, e s = 0 → ξx s = 0 ∧ ξy s = 0)
    (hweak : ∀ i j : Fin N, 0 ≤ (wx i - wx j) * (px i - px j) + (wy i - wy j) * (py i - py j))
    (hM : ∀ i j : Fin N, (wx i - wx j) ^ 2 + (wy i - wy j) ^ 2 ≤ M ^ 2) :
    let ux : Ω → ℝ := fun s => e s * (ξx s - px (v s))
    let uy : Ω → ℝ := fun s => e s * (ξy s - py (v s))
    let U : ℝ := ∑ s : Ω, (∑ t : Ω, P s t) * Real.sqrt (ux s ^ 2 + uy s ^ 2)
    ∑ s : Ω, ∑ t : Ω, P s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
      wy (v s) * (ξy t - ξy s * e t))) ≤ M * U := by
  intro ux uy U
  have hterm_cc : ∀ s t : Ω,
      e s * (wx (v s) * (ξx t - ξx s * e t) + wy (v s) * (ξy t - ξy s * e t)) =
      e s * e t * (wx (v s) * (ξx t - ξx s) + wy (v s) * (ξy t - ξy s)) := by
    intro s t
    rcases he_bool s with hs0 | hs1 <;> rcases he_bool t with ht0 | ht1
    · rw [hs0, ht0]; ring
    · rw [hs0, ht1]; ring
    · rw [hs1, ht0, (hξ_supp t ht0).1, (hξ_supp t ht0).2]; ring
    · rw [hs1, ht1]; ring
  have hsym_id :
      ∑ s : Ω, ∑ t : Ω, P s t * (e s * (wx (v s) * (ξx t - ξx s * e t) +
        wy (v s) * (ξy t - ξy s * e t))) =
      (1 / 2 : ℝ) * ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
        ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
    simp_rw [hterm_cc]
    have hswap : ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
        wy (v s) * (ξy t - ξy s))) =
        ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
          wy (v t) * (ξy t - ξy s))) := by
      calc ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
            wy (v s) * (ξy t - ξy s)))
          = ∑ t : Ω, ∑ s : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
              wy (v s) * (ξy t - ξy s))) := Finset.sum_comm
        _ = ∑ s : Ω, ∑ t : Ω, P t s * (e t * e s * (wx (v t) * (ξx s - ξx t) +
              wy (v t) * (ξy s - ξy t))) := rfl
        _ = ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
              wy (v t) * (ξy t - ξy s))) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [hP_symm t s]; ring
    have hcomb : (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (wx (v s) * (ξx t - ξx s) +
          wy (v s) * (ξy t - ξy s)))) +
        (∑ s : Ω, ∑ t : Ω, P s t * (e s * e t * (-wx (v t) * (ξx t - ξx s) -
          wy (v t) * (ξy t - ξy s)))) =
        ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
          ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hpointwise : ∀ s t : Ω,
      e s * e t * ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s)) ≤
        M * (Real.sqrt (ux s ^ 2 + uy s ^ 2) + Real.sqrt (ux t ^ 2 + uy t ^ 2)) := by
    intro s t
    rcases he_bool s with hs0 | hs1
    · rw [hs0]; simp only [zero_mul]
      exact mul_nonneg hM_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rcases he_bool t with ht0 | ht1
      · rw [ht0]; simp only [zero_mul, mul_zero]
        exact mul_nonneg hM_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · have huxs : ux s = ξx s - px (v s) := by dsimp only [ux]; rw [hs1, one_mul]
        have huys : uy s = ξy s - py (v s) := by dsimp only [uy]; rw [hs1, one_mul]
        have huxt : ux t = ξx t - px (v t) := by dsimp only [ux]; rw [ht1, one_mul]
        have huyt : uy t = ξy t - py (v t) := by dsimp only [uy]; rw [ht1, one_mul]
        rw [hs1, ht1, one_mul, one_mul]
        set dwx := wx (v s) - wx (v t)
        set dwy := wy (v s) - wy (v t)
        have hdecomp : dwx * (ξx t - ξx s) + dwy * (ξy t - ξy s) =
            -((wx (v s) - wx (v t)) * (px (v s) - px (v t)) +
              (wy (v s) - wy (v t)) * (py (v s) - py (v t)))
            + (dwx * ux t + dwy * uy t) + (-(dwx * ux s + dwy * uy s)) := by
          rw [huxs, huys, huxt, huyt]; dsimp only [dwx, dwy]; ring
        rw [hdecomp]
        have hcs_t : dwx * ux t + dwy * uy t ≤ M * Real.sqrt (ux t ^ 2 + uy t ^ 2) := by
          have h1 : (dwx * ux t + dwy * uy t) ^ 2 ≤ (dwx ^ 2 + dwy ^ 2) * (ux t ^ 2 + uy t ^ 2) := by
            have : (dwx ^ 2 + dwy ^ 2) * (ux t ^ 2 + uy t ^ 2) - (dwx * ux t + dwy * uy t) ^ 2 =
                (dwx * uy t - dwy * ux t) ^ 2 := by ring
            linarith only [this, sq_nonneg (dwx * uy t - dwy * ux t)]
          have h2 : (dwx ^ 2 + dwy ^ 2) * (ux t ^ 2 + uy t ^ 2) ≤
              M ^ 2 * (ux t ^ 2 + uy t ^ 2) :=
            mul_le_mul_of_nonneg_right (hM (v s) (v t)) (by positivity)
          have h3 : (M * Real.sqrt (ux t ^ 2 + uy t ^ 2)) ^ 2 = M ^ 2 * (ux t ^ 2 + uy t ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith only [h1, h2, h3, mul_nonneg hM_nonneg (Real.sqrt_nonneg (ux t ^ 2 + uy t ^ 2))]
        have hcs_s : -(dwx * ux s + dwy * uy s) ≤ M * Real.sqrt (ux s ^ 2 + uy s ^ 2) := by
          have h1 : (-(dwx * ux s + dwy * uy s)) ^ 2 ≤ (dwx ^ 2 + dwy ^ 2) * (ux s ^ 2 + uy s ^ 2) := by
            have : (dwx ^ 2 + dwy ^ 2) * (ux s ^ 2 + uy s ^ 2) - (-(dwx * ux s + dwy * uy s)) ^ 2 =
                (dwx * uy s - dwy * ux s) ^ 2 := by ring
            linarith only [this, sq_nonneg (dwx * uy s - dwy * ux s)]
          have h2 : (dwx ^ 2 + dwy ^ 2) * (ux s ^ 2 + uy s ^ 2) ≤
              M ^ 2 * (ux s ^ 2 + uy s ^ 2) :=
            mul_le_mul_of_nonneg_right (hM (v s) (v t)) (by positivity)
          have h3 : (M * Real.sqrt (ux s ^ 2 + uy s ^ 2)) ^ 2 = M ^ 2 * (ux s ^ 2 + uy s ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith only [h1, h2, h3, mul_nonneg hM_nonneg (Real.sqrt_nonneg (ux s ^ 2 + uy s ^ 2))]
        linarith only [hcs_t, hcs_s, hweak (v s) (v t)]
  rw [hsym_id]
  have h1 : ∑ s : Ω, ∑ t : Ω, P s t * (e s * e t *
      ((wx (v s) - wx (v t)) * (ξx t - ξx s) + (wy (v s) - wy (v t)) * (ξy t - ξy s))) ≤
      ∑ s : Ω, ∑ t : Ω, P s t * (M * (Real.sqrt (ux s ^ 2 + uy s ^ 2) +
        Real.sqrt (ux t ^ 2 + uy t ^ 2))) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hpointwise s t) (hP_nonneg s t)
  have hleft_U : ∑ s : Ω, ∑ t : Ω, P s t * Real.sqrt (ux s ^ 2 + uy s ^ 2) = U := by
    dsimp only [U]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  have hright_U : ∑ s : Ω, ∑ t : Ω, P s t * Real.sqrt (ux t ^ 2 + uy t ^ 2) = U := by
    calc ∑ s : Ω, ∑ t : Ω, P s t * Real.sqrt (ux t ^ 2 + uy t ^ 2)
        = ∑ t : Ω, ∑ s : Ω, P t s * Real.sqrt (ux t ^ 2 + uy t ^ 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by rw [hP_symm s t]
      _ = U := by
            dsimp only [U]
            refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  have hsum_eq : ∑ s : Ω, ∑ t : Ω, P s t * (M * (Real.sqrt (ux s ^ 2 + uy s ^ 2) +
      Real.sqrt (ux t ^ 2 + uy t ^ 2))) = 2 * M * U := by
    have hexp : ∑ s : Ω, ∑ t : Ω, P s t * (M * (Real.sqrt (ux s ^ 2 + uy s ^ 2) +
        Real.sqrt (ux t ^ 2 + uy t ^ 2))) =
        M * (∑ s : Ω, ∑ t : Ω, P s t * Real.sqrt (ux s ^ 2 + uy s ^ 2)) +
        M * (∑ s : Ω, ∑ t : Ω, P s t * Real.sqrt (ux t ^ 2 + uy t ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hexp, hleft_U, hright_U]
    ring
  linarith

/-- **Corollary E.2 (Observed finite-lag transition penalty — scalar inequality step,
eqs. `eq:observed-transition-penalty` and `eq:observed-transition-affine`):**
From the retained negative work bound `W_h ≤ -(ϑ/2) G_h + K D^2 / (1 - ϑ)`,
`G_h ≥ 2 ρ (E_v - p_h)`, `E_v ≥ 0`, `D^2 ≤ S`, `0 ≤ Ψ_h`, and the triangle inequality
`√Ψ_h ≤ √E_v + √S` (for the seminorm of `I - T_h`), both the nonlinear bound
`W_h ≤ K S / (1 - ϑ) - ϑ ρ max(0, max(0, √Ψ_h - √S)^2 - p_h)` and the affine bound
`W_h ≤ -ϑ ρ (Ψ_h / (1 + b) - p_h) + (K / (1 - ϑ) + ϑ ρ / b) S` follow for `0 ≤ ϑ < 1`, `b > 0`. -/
theorem observed_transition_penalty_bounds
    {Wh Gh Ev Ψh ph D2 S K ρ ϑ : ℝ}
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hD2S : D2 ≤ S) (hS0 : 0 ≤ S) (hEv0 : 0 ≤ Ev) (hΨ0 : 0 ≤ Ψh)
    (hWh : Wh ≤ -(ϑ / 2) * Gh + K * D2 / (1 - ϑ))
    (hGh : 2 * ρ * (Ev - ph) ≤ Gh) (hGh0 : 0 ≤ Gh)
    (htri : Real.sqrt Ψh ≤ Real.sqrt Ev + Real.sqrt S) :
    Wh ≤ K * S / (1 - ϑ) - ϑ * ρ * max 0 ((max 0 (Real.sqrt Ψh - Real.sqrt S)) ^ 2 - ph) ∧
    ∀ b : ℝ, 0 < b →
      Wh ≤ -ϑ * ρ * (Ψh / (1 + b) - ph) + (K / (1 - ϑ) + ϑ * ρ / b) * S := by
  have h1mϑ : 0 < 1 - ϑ := by linarith
  have hKS : K * D2 / (1 - ϑ) ≤ K * S / (1 - ϑ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD2S hK) (le_of_lt h1mϑ)
  have hEv_ge : (max 0 (Real.sqrt Ψh - Real.sqrt S)) ^ 2 ≤ Ev := by
    by_cases h : Real.sqrt Ψh - Real.sqrt S ≤ 0
    · rw [max_eq_left h]; norm_num; exact hEv0
    · push_neg at h
      rw [max_eq_right (le_of_lt h)]
      have h1 : Real.sqrt Ψh - Real.sqrt S ≤ Real.sqrt Ev := by linarith
      have h2 : (Real.sqrt Ψh - Real.sqrt S) ^ 2 ≤ (Real.sqrt Ev) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h) h1 2
      rwa [Real.sq_sqrt hEv0] at h2
  refine ⟨?_, ?_⟩
  · by_cases hpos : (max 0 (Real.sqrt Ψh - Real.sqrt S)) ^ 2 - ph ≤ 0
    · rw [max_eq_left hpos, mul_zero, sub_zero]
      have hterm : -(ϑ / 2) * Gh ≤ 0 := by nlinarith
      linarith
    · push_neg at hpos
      rw [max_eq_right (le_of_lt hpos)]
      have h1 : 2 * ρ * ((max 0 (Real.sqrt Ψh - Real.sqrt S)) ^ 2 - ph) ≤ Gh := by nlinarith
      have h2 : -(ϑ / 2) * Gh ≤ -ϑ * ρ * ((max 0 (Real.sqrt Ψh - Real.sqrt S)) ^ 2 - ph) := by
        nlinarith
      linarith
  · intro b hb
    have h1b : 0 < 1 + b := by linarith
    have hyoung : Ψh ≤ (1 + b) * Ev + (1 + 1 / b) * S := by
      have hsq : Ψh ≤ (Real.sqrt Ev + Real.sqrt S) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg Ψh) htri 2
        rwa [Real.sq_sqrt hΨ0] at this
      have hexp : (Real.sqrt Ev + Real.sqrt S) ^ 2 =
          Ev + S + 2 * (Real.sqrt Ev * Real.sqrt S) := by
        rw [add_sq, Real.sq_sqrt hEv0, Real.sq_sqrt hS0]; ring
      have h2ab : 2 * (Real.sqrt Ev * Real.sqrt S) ≤ b * Ev + (1 / b) * S := by
        have hsq_b : 0 ≤ (Real.sqrt b * Real.sqrt Ev - (1 / Real.sqrt b) * Real.sqrt S) ^ 2 :=
          sq_nonneg _
        have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
        have hsb_ne : Real.sqrt b ≠ 0 := ne_of_gt hsb_pos
        have hcancel : Real.sqrt b * (1 / Real.sqrt b) = 1 := by
          rw [mul_one_div, div_self hsb_ne]
        have hsq_expand : (Real.sqrt b * Real.sqrt Ev - (1 / Real.sqrt b) * Real.sqrt S) ^ 2 =
            b * Ev + (1 / b) * S - 2 * (Real.sqrt Ev * Real.sqrt S) := by
          have hinv : (1 / Real.sqrt b) ^ 2 = 1 / b := by
            rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hb)]
          calc (Real.sqrt b * Real.sqrt Ev - (1 / Real.sqrt b) * Real.sqrt S) ^ 2
              = (Real.sqrt b) ^ 2 * (Real.sqrt Ev) ^ 2 + (1 / Real.sqrt b) ^ 2 * (Real.sqrt S) ^ 2
                - 2 * (Real.sqrt b * (1 / Real.sqrt b)) * (Real.sqrt Ev * Real.sqrt S) := by ring
            _ = b * Ev + (1 / b) * S - 2 * 1 * (Real.sqrt Ev * Real.sqrt S) := by
                  rw [Real.sq_sqrt (le_of_lt hb), Real.sq_sqrt hEv0, hinv, Real.sq_sqrt hS0, hcancel]
            _ = b * Ev + (1 / b) * S - 2 * (Real.sqrt Ev * Real.sqrt S) := by ring
        linarith
      linarith
    have hEv_div : Ψh / (1 + b) - S / b ≤ Ev := by
      have hdiv : Ψh / (1 + b) ≤ Ev + S / b := by
        rw [div_le_iff₀ h1b]
        have : (Ev + S / b) * (1 + b) = (1 + b) * Ev + (1 + 1 / b) * S := by
          have hb_ne : b ≠ 0 := ne_of_gt hb
          calc (Ev + S / b) * (1 + b) = (1 + b) * Ev + S / b + S * (b / b) := by ring
            _ = (1 + b) * Ev + S / b + S * 1 := by rw [div_self hb_ne]
            _ = (1 + b) * Ev + (1 + 1 / b) * S := by ring
        linarith
      linarith
    have hGh_lo : 2 * ρ * (Ψh / (1 + b) - ph - S / b) ≤ Gh := by nlinarith
    have hW1 : -(ϑ / 2) * Gh ≤ -ϑ * ρ * (Ψh / (1 + b) - ph) + (ϑ * ρ / b) * S := by
      have : -(ϑ / 2) * (2 * ρ * (Ψh / (1 + b) - ph - S / b)) =
          -ϑ * ρ * (Ψh / (1 + b) - ph) + (ϑ * ρ / b) * S := by ring
      nlinarith
    have hKS_eq : K * S / (1 - ϑ) = K / (1 - ϑ) * S := by ring
    linarith

end DualFieldStability

section QuadraticCancellationAndEquilibriumBound

/-- Exact finite-lag quadratic drift `H_h(ξ) = c_h + B_h ξ - ξ (k_h · ξ)` (eq. `eq:certificate-lag-drift`). -/
def lagDriftX (cx Bxx Bxy kx ky x y : ℝ) : ℝ :=
  cx + Bxx * x + Bxy * y - x * (kx * x + ky * y)

def lagDriftY (cy Byx Byy kx ky x y : ℝ) : ℝ :=
  cy + Byx * x + Byy * y - y * (kx * x + ky * y)

/-- Quadratic interpolant `q_h(x, y) = d0 + d1 x + d2 y + d3 x^2 + d4 x y`. -/
def quadInterp (d0 d1 d2 d3 d4 x y : ℝ) : ℝ :=
  d0 + d1 * x + d2 * y + d3 * x ^ 2 + d4 * x * y

/-- **Exact quadratic cancellation identity (Appendix E.2):**
Whenever `q_h(p_i) = w_i · H_h(p_i)`, expanding `q_h(p_i + u) - w_i · H_h(p_i + u)` around
`p_i` cancels the constant term identically, leaving `ℓ_i · u + u^T M_i u`. -/
theorem quadratic_cancellation_identity
    {cx cy Bxx Bxy Byx Byy kx ky d0 d1 d2 d3 d4 px py wx wy ux uy : ℝ}
    (hinterp : quadInterp d0 d1 d2 d3 d4 px py =
      wx * lagDriftX cx Bxx Bxy kx ky px py + wy * lagDriftY cy Byx Byy kx ky px py) :
    let lx := (d1 + 2 * d3 * px + d4 * py) - (Bxx * wx + Byx * wy)
      + (wx * px + wy * py) * kx + (kx * px + ky * py) * wx
    let ly := (d2 + d4 * px) - (Bxy * wx + Byy * wy)
      + (wx * px + wy * py) * ky + (kx * px + ky * py) * wy
    let Mxx := d3 + wx * kx
    let Mxy := d4 / 2 + (wx * ky + kx * wy) / 2
    let Myy := wy * ky
    quadInterp d0 d1 d2 d3 d4 (px + ux) (py + uy) -
      (wx * lagDriftX cx Bxx Bxy kx ky (px + ux) (py + uy) +
       wy * lagDriftY cy Byx Byy kx ky (px + ux) (py + uy)) =
      lx * ux + ly * uy + Mxx * ux ^ 2 + 2 * Mxy * ux * uy + Myy * uy ^ 2 := by
  unfold quadInterp lagDriftX lagDriftY at hinterp ⊢
  linarith [show
    (d0 + d1 * (px + ux) + d2 * (py + uy) + d3 * (px + ux) ^ 2 + d4 * (px + ux) * (py + uy))
    - (wx * (cx + Bxx * (px + ux) + Bxy * (py + uy) - (px + ux) * (kx * (px + ux) + ky * (py + uy)))
      + wy * (cy + Byx * (px + ux) + Byy * (py + uy) - (py + uy) * (kx * (px + ux) + ky * (py + uy))))
    - ((d0 + d1 * px + d2 * py + d3 * px ^ 2 + d4 * px * py)
      - (wx * (cx + Bxx * px + Bxy * py - px * (kx * px + ky * py))
        + wy * (cy + Byx * px + Byy * py - py * (kx * px + ky * py)))) =
    ((d1 + 2 * d3 * px + d4 * py) - (Bxx * wx + Byx * wy)
      + (wx * px + wy * py) * kx + (kx * px + ky * py) * wx) * ux +
    ((d2 + d4 * px) - (Bxy * wx + Byy * wy)
      + (wx * px + wy * py) * ky + (kx * px + ky * py) * wy) * uy +
    (d3 + wx * kx) * ux ^ 2 +
    2 * (d4 / 2 + (wx * ky + kx * wy) / 2) * ux * uy +
    (wy * ky) * uy ^ 2 by ring]

/-- Dual-field geometric bounds for `w_i = y_i` (Appendix E.2 & `check_certificate.py` Section B):
- `A_{ij} = (w_i - w_j) · (p_i - p_j) ≥ 0` (weak monotonicity)
- `|w_i - w_j|^2 ≤ 490 < 23^2`
- `|w_i|^2 ≤ 490 < 491`
- `|w_i|^2 + (w_i · p_i)^2 ≤ 539 < 540`. -/
lemma dual_field_certificate_bounds :
    (∀ i j : Fin 5, 0 ≤ (dualX i - dualX j) * (vertexX i - vertexX j) +
      (dualY i - dualY j) * (vertexY i - vertexY j)) ∧
    (∀ i j : Fin 5, (dualX i - dualX j) ^ 2 + (dualY i - dualY j) ^ 2 ≤ 23 ^ 2) ∧
    (∀ i : Fin 5, dualX i ^ 2 + dualY i ^ 2 ≤ 491) ∧
    (∀ i : Fin 5, dualX i ^ 2 + dualY i ^ 2 +
      (dualX i * vertexX i + dualY i * vertexY i) ^ 2 ≤ 540) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [dualX, dualY, vertexX, vertexY] <;> norm_num
  · fin_cases i <;> fin_cases j <;> dsimp only [dualX, dualY] <;> norm_num
  · fin_cases i <;> dsimp only [dualX, dualY] <;> norm_num
  · fin_cases i <;> dsimp only [dualX, dualY, vertexX, vertexY] <;> norm_num

set_option maxHeartbeats 800000 in
/-- **Universal equilibrium upper bound (Appendix E.2, eq. `eq:certificate-equilibrium-bound`):**
For ANY finite stationary detailed-balance competitor `(Ω, π, T_h)` (unrestricted state count,
rates, topology, or reducibility) with core indicator `e`, nonnegative conditional probe
features `f_1..f_5` on the core (`ξ_x = (f_2 - f_1)/4`, `ξ_y = 1 - (f_1 + f_2)/4`), actual
finite-lag residuals `(R_e, R_x, R_y)` obeying `T_h ξ - ξ T_h e = H_h(ξ) + R_{(x,y)} - ξ R_e`
on the core (eq. `eq:certificate-probe-cancellation`), and any `(H_h, q_h)` satisfying the
rational cancellation bounds (`|ℓ_i|^2 ≤ (36 h)^2`, `u^T M_i u ≤ 12 h |u|^2`):
`E_core[q_h(ξ) / h] - C_δ δ - C_G A_G - C_R R ≤ 1/96`. -/
theorem universal_equilibrium_upper_bound {Ω : Type*} [Fintype Ω]
    {π : Ω → ℝ} {Th : Ω → Ω → ℝ} {e : Ω → ℝ}
    {f0 f1 f2 f3 f4 Re Rx Ry : Ω → ℝ}
    {cx cy Bxx Bxy Byx Byy kx ky d0 d1 d2 d3 d4 : ℝ}
    (hπ_nonneg : ∀ s, 0 ≤ π s)
    (hπ_sum : ∑ s : Ω, π s = 1)
    (hTh_nonneg : ∀ s t, 0 ≤ Th s t)
    (hTh_row : ∀ s, ∑ t : Ω, Th s t = 1)
    (hTh_rev : ∀ s t, π s * Th s t = π t * Th t s)
    (he_bool : ∀ s, e s = 0 ∨ e s = 1)
    (hf_nonneg : ∀ s, 0 ≤ f0 s ∧ 0 ≤ f1 s ∧ 0 ≤ f2 s ∧ 0 ≤ f3 s ∧ 0 ≤ f4 s)
    -- Residual identity `eq:certificate-probe-cancellation` on core states
    (hres_x : ∀ s, e s = 1 →
      let ξx := fun u => e u * ((f1 u - f0 u) / 4)
      let ξy := fun u => e u * (1 - (f0 u + f1 u) / 4)
      (∑ t : Ω, Th s t * (ξx t - ξx s * e t)) =
        lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) + Rx s - ξx s * Re s)
    (hres_y : ∀ s, e s = 1 →
      let ξx := fun u => e u * ((f1 u - f0 u) / 4)
      let ξy := fun u => e u * (1 - (f0 u + f1 u) / 4)
      (∑ t : Ω, Th s t * (ξy t - ξy s * e t)) =
        lagDriftY cy Byx Byy kx ky (ξx s) (ξy s) + Ry s - ξy s * Re s)
    -- Rational cancellation bounds `eq:certificate-coefficient-bounds` at `h = 10^-3`
    (hcancel_bound : ∀ (i : Fin 5) (ux uy : ℝ),
      quadInterp d0 d1 d2 d3 d4 (vertexX i + ux) (vertexY i + uy) -
        (dualX i * lagDriftX cx Bxx Bxy kx ky (vertexX i + ux) (vertexY i + uy) +
         dualY i * lagDriftY cy Byx Byy kx ky (vertexX i + ux) (vertexY i + uy)) ≤
        (36 * (1 / 1000 : ℝ)) * Real.sqrt (ux ^ 2 + uy ^ 2) +
        (12 * (1 / 1000 : ℝ)) * (ux ^ 2 + uy ^ 2)) :
    let h : ℝ := 1 / 1000
    let t : ℝ := 1 / 10000000
    let βt : ℝ := 25 / 2352 / t + 25 / 32
    let at_ : ℝ := 275 / 9408 / t + 225 / 256
    let Cδ : ℝ := 63843
    let CG : ℝ := (23 / h + 36) * at_ + (12 + 12 / h) * βt
    let CR : ℝ := 491 / (48 * h) + 12960 / h ^ 2
    let ξx : Ω → ℝ := fun s => e s * ((f1 s - f0 s) / 4)
    let ξy : Ω → ℝ := fun s => e s * (1 - (f0 s + f1 s) / 4)
    let r3 : Ω → ℝ := fun s => e s * (f2 s - facetG 2 (ξx s) (ξy s))
    let r4 : Ω → ℝ := fun s => e s * (f3 s - facetG 3 (ξx s) (ξy s))
    let r5 : Ω → ℝ := fun s => e s * (f4 s - facetG 4 (ξx s) (ξy s))
    let γ3 : Ω → ℝ := fun s => r3 s + 147 / 5 * t * e s
    let γ4 : Ω → ℝ := fun s => r4 s + 842 / 25 * t * e s - 2 * t * ξy s
    let γ5 : Ω → ℝ := fun s => r5 s + 147 / 5 * t * e s
    let δ : ℝ := ∑ s : Ω, π s * (e s - (ξx s ^ 2 + ξy s ^ 2))
    let AG : ℝ := ∑ s : Ω, π s * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2)
    let calR : ℝ := ∑ s : Ω, π s * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)
    (∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) / h)) -
      Cδ * δ - CG * AG - CR * calR ≤ 1 / 96 := by
  intro h t βt at_ Cδ CG CR ξx ξy r3 r4 r5 γ3 γ4 γ5 δ AG calR
  -- Nearest vertex rule `v : Ω → Fin 5` via finite minimization over `Fin 5`
  have hv_exists : ∀ s : Ω, ∃ i : Fin 5, ∀ j : Fin 5,
      (ξx s - vertexX i) ^ 2 + (ξy s - vertexY i) ^ 2 ≤
        (ξx s - vertexX j) ^ 2 + (ξy s - vertexY j) ^ 2 := by
    intro s
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin 5))
      (fun j => (ξx s - vertexX j) ^ 2 + (ξy s - vertexY j) ^ 2) ⟨0, Finset.mem_univ 0⟩ with
      ⟨i, _, hi⟩
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  let v : Ω → Fin 5 := fun s => Classical.choose (hv_exists s)
  have hv_min : ∀ (s : Ω) (j : Fin 5),
      (ξx s - vertexX (v s)) ^ 2 + (ξy s - vertexY (v s)) ^ 2 ≤
        (ξx s - vertexX j) ^ 2 + (ξy s - vertexY j) ^ 2 := fun s =>
    Classical.choose_spec (hv_exists s)
  let ux : Ω → ℝ := fun s => e s * (ξx s - vertexX (v s))
  let uy : Ω → ℝ := fun s => e s * (ξy s - vertexY (v s))
  let D2 : ℝ := ∑ s : Ω, π s * (ux s ^ 2 + uy s ^ 2)
  let U : ℝ := ∑ s : Ω, π s * Real.sqrt (ux s ^ 2 + uy s ^ 2)
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun s _ => mul_nonneg (hπ_nonneg s) (by positivity)
  have hcalR_nn : 0 ≤ calR := Finset.sum_nonneg fun s _ => mul_nonneg (hπ_nonneg s) (by positivity)
  -- Step 1: Averaged rounding bounds `D^2 ≤ δ + β_t A_G` and `U ≤ (9/4) δ + a_t A_G` (eq. `eq:certificate-rounding`)
  have hrounding_pt : ∀ s : Ω,
      ux s ^ 2 + uy s ^ 2 ≤
        (e s - (ξx s ^ 2 + ξy s ^ 2)) + βt * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) ∧
      Real.sqrt (ux s ^ 2 + uy s ^ 2) ≤
        9 / 4 * (e s - (ξx s ^ 2 + ξy s ^ 2)) + at_ * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) := by
    intro s
    rcases he_bool s with hs0 | hs1
    · have hux0 : ux s = 0 := by dsimp only [ux]; rw [hs0, zero_mul]
      have huy0 : uy s = 0 := by dsimp only [uy]; rw [hs0, zero_mul]
      have hξx0 : ξx s = 0 := by dsimp only [ξx]; rw [hs0, zero_mul]
      have hξy0 : ξy s = 0 := by dsimp only [ξy]; rw [hs0, zero_mul]
      have hβ_pos : 0 ≤ βt := by dsimp only [βt, t]; norm_num
      have ha_pos : 0 ≤ at_ := by dsimp only [at_, t]; norm_num
      rw [hux0, huy0, hξx0, hξy0, hs0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self,
        Real.sqrt_zero, mul_zero, zero_add]
      exact ⟨mul_nonneg hβ_pos (by positivity), mul_nonneg ha_pos (by positivity)⟩
    · have hξx_s : ξx s = (f1 s - f0 s) / 4 := by dsimp only [ξx]; rw [hs1, one_mul]
      have hξy_s : ξy s = 1 - (f0 s + f1 s) / 4 := by dsimp only [ξy]; rw [hs1, one_mul]
      have hg0 : 0 ≤ facetG 0 (ξx s) (ξy s) := by
        unfold facetG; dsimp only [facetB, facetMx, facetMy]; rw [hξx_s, hξy_s]
        linarith [(hf_nonneg s).1]
      have hg1 : 0 ≤ facetG 1 (ξx s) (ξy s) := by
        unfold facetG; dsimp only [facetB, facetMx, facetMy]; rw [hξx_s, hξy_s]
        linarith [(hf_nonneg s).2.1]
      have hg2 : -r3 s ≤ facetG 2 (ξx s) (ξy s) := by
        dsimp only [r3]; rw [hs1, one_mul]; linarith [(hf_nonneg s).2.2.1]
      have hg3 : -r4 s ≤ facetG 3 (ξx s) (ξy s) := by
        dsimp only [r4]; rw [hs1, one_mul]; linarith [(hf_nonneg s).2.2.2.1]
      have hg4 : -r5 s ≤ facetG 4 (ξx s) (ξy s) := by
        dsimp only [r5]; rw [hs1, one_mul]; linarith [(hf_nonneg s).2.2.2.2]
      have hpt := pointwise_rounding_bounds hg0 hg1 hg2 hg3 hg4 (hv_min s)
      dsimp only at hpt
      set ηf := max 0 (max (r3 s) (max (r4 s) (r5 s)))
      have hcmin_pos : 0 < 147 / 5 * t := by dsimp only [t]; norm_num
      have h3b := shifted_pos_bounds (r := r3 s) (c := 147 / 5 * t) hcmin_pos (le_refl _)
      have h5b := shifted_pos_bounds (r := r5 s) (c := 147 / 5 * t) hcmin_pos (le_refl _)
      have hξy_le1 : ξy s ≤ 1 := by rw [hξy_s]; linarith [(hf_nonneg s).1, (hf_nonneg s).2.1]
      have hc4_ge : 147 / 5 * t ≤ 842 / 25 * t - 2 * t * ξy s := by
        dsimp only [t]; linarith only [hξy_le1]
      have h4b := shifted_pos_bounds (r := r4 s) (c := 842 / 25 * t - 2 * t * ξy s) hcmin_pos hc4_ge
      have hγ3 : r3 s + 147 / 5 * t = γ3 s := by dsimp only [γ3]; rw [hs1, mul_one]
      have hγ4 : r4 s + (842 / 25 * t - 2 * t * ξy s) = γ4 s := by
        dsimp only [γ4]; rw [hs1, mul_one]; ring
      have hγ5 : r5 s + 147 / 5 * t = γ5 s := by dsimp only [γ5]; rw [hs1, mul_one]
      rw [hγ3] at h3b; rw [hγ4] at h4b; rw [hγ5] at h5b
      have hη_le1 : ηf ≤ (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) / (4 * (147 / 5 * t)) := by
        have hsum_ge : max (r3 s) 0 + max (r4 s) 0 + max (r5 s) 0 ≤
            (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) / (4 * (147 / 5 * t)) := by
          have : γ3 s ^ 2 / (4 * (147 / 5 * t)) + γ4 s ^ 2 / (4 * (147 / 5 * t)) +
              γ5 s ^ 2 / (4 * (147 / 5 * t)) =
              (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) / (4 * (147 / 5 * t)) := by ring
          linarith [h3b.1, h4b.1, h5b.1]
        have hη_sum : ηf ≤ max (r3 s) 0 + max (r4 s) 0 + max (r5 s) 0 := by
          dsimp only [ηf]
          refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
          · linarith [le_max_right (r3 s) 0, le_max_right (r4 s) 0, le_max_right (r5 s) 0]
          · linarith [le_max_left (r3 s) 0, le_max_right (r4 s) 0, le_max_right (r5 s) 0]
          · linarith [le_max_right (r3 s) 0, le_max_left (r4 s) 0, le_max_right (r5 s) 0]
          · linarith [le_max_right (r3 s) 0, le_max_right (r4 s) 0, le_max_left (r5 s) 0]
        linarith
      have hη_le2 : ηf ^ 2 ≤ γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2 := by
        have hη_sq_le : ηf ^ 2 ≤ (max (r3 s) 0) ^ 2 + (max (r4 s) 0) ^ 2 + (max (r5 s) 0) ^ 2 := by
          have h0 : 0 ≤ ηf := le_max_left _ _
          have hcase : ηf = 0 ∨ ηf = r3 s ∨ ηf = r4 s ∨ ηf = r5 s := by
            dsimp only [ηf]
            rcases max_choice 0 (max (r3 s) (max (r4 s) (r5 s))) with h | h
            · left; exact h
            · right
              rcases max_choice (r3 s) (max (r4 s) (r5 s)) with h1 | h1
              · left; rw [h, h1]
              · right
                rcases max_choice (r4 s) (r5 s) with h2 | h2
                · left; rw [h, h1, h2]
                · right; rw [h, h1, h2]
          rcases hcase with h | h | h | h
          · rw [h, zero_pow (by norm_num)]; positivity
          · have hr3 : 0 ≤ r3 s := by linarith only [h, h0]
            have : max (r3 s) 0 = r3 s := max_eq_left hr3
            rw [h, this]; linarith only [sq_nonneg (max (r4 s) 0), sq_nonneg (max (r5 s) 0)]
          · have hr4 : 0 ≤ r4 s := by linarith only [h, h0]
            have : max (r4 s) 0 = r4 s := max_eq_left hr4
            rw [h, this]; linarith only [sq_nonneg (max (r3 s) 0), sq_nonneg (max (r5 s) 0)]
          · have hr5 : 0 ≤ r5 s := by linarith only [h, h0]
            have : max (r5 s) 0 = r5 s := max_eq_left hr5
            rw [h, this]; linarith only [sq_nonneg (max (r3 s) 0), sq_nonneg (max (r4 s) 0)]
        linarith only [hη_sq_le, h3b.2, h4b.2, h5b.2]
      have hux : ux s = ξx s - vertexX (v s) := by dsimp only [ux]; rw [hs1, one_mul]
      have huy : uy s = ξy s - vertexY (v s) := by dsimp only [uy]; rw [hs1, one_mul]
      rw [hux, huy, hs1]
      have hβ_eq : 5 / 4 * (1 / (4 * (147 / 5 * t))) + 25 / 32 = βt := by
        dsimp only [βt, t]; norm_num
      have ha_eq : 55 / 16 * (1 / (4 * (147 / 5 * t))) + 225 / 256 = at_ := by
        dsimp only [at_, t]; norm_num
      refine ⟨?_, ?_⟩
      · have h1 : 5 / 4 * ηf + 25 / 32 * ηf ^ 2 ≤ βt * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) := by
          have : 5 / 4 * ((γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) / (4 * (147 / 5 * t))) +
              25 / 32 * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) =
              (5 / 4 * (1 / (4 * (147 / 5 * t))) + 25 / 32) * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) := by
            ring
          rw [← hβ_eq]; linarith only [this, hη_le1, hη_le2]
        calc (ξx s - vertexX (v s)) ^ 2 + (ξy s - vertexY (v s)) ^ 2
            ≤ 1 - (ξx s ^ 2 + ξy s ^ 2) + 5 / 4 * ηf + 25 / 32 * ηf ^ 2 := hpt.1
          _ = 1 - (ξx s ^ 2 + ξy s ^ 2) + (5 / 4 * ηf + 25 / 32 * ηf ^ 2) := by ring
          _ ≤ 1 - (ξx s ^ 2 + ξy s ^ 2) + βt * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) :=
              add_le_add (le_refl _) h1
      · have h1 : 55 / 16 * ηf + 225 / 256 * ηf ^ 2 ≤ at_ * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) := by
          have : 55 / 16 * ((γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) / (4 * (147 / 5 * t))) +
              225 / 256 * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) =
              (55 / 16 * (1 / (4 * (147 / 5 * t))) + 225 / 256) * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) := by
            ring
          rw [← ha_eq]; linarith only [this, hη_le1, hη_le2]
        calc Real.sqrt ((ξx s - vertexX (v s)) ^ 2 + (ξy s - vertexY (v s)) ^ 2)
            ≤ 9 / 4 * (1 - (ξx s ^ 2 + ξy s ^ 2)) + 55 / 16 * ηf + 225 / 256 * ηf ^ 2 := hpt.2
          _ = 9 / 4 * (1 - (ξx s ^ 2 + ξy s ^ 2)) + (55 / 16 * ηf + 225 / 256 * ηf ^ 2) := by ring
          _ ≤ 9 / 4 * (1 - (ξx s ^ 2 + ξy s ^ 2)) + at_ * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2) :=
              add_le_add (le_refl _) h1
  have hD2_le : D2 ≤ δ + βt * AG := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (hrounding_pt s).1 (hπ_nonneg s)
    have hRHS : ∑ s : Ω, π s * ((e s - (ξx s ^ 2 + ξy s ^ 2)) +
        βt * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2)) = δ + βt * AG := by
      dsimp only [δ, AG]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hU_le : U ≤ 9 / 4 * δ + at_ * AG := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (hrounding_pt s).2 (hπ_nonneg s)
    have hRHS : ∑ s : Ω, π s * (9 / 4 * (e s - (ξx s ^ 2 + ξy s ^ 2)) +
        at_ * (γ3 s ^ 2 + γ4 s ^ 2 + γ5 s ^ 2)) = 9 / 4 * δ + at_ * AG := by
      dsimp only [δ, AG]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  -- Step 2: Weak first-moment work bound `W_h ≤ 23 U`
  have hwork : ∑ s : Ω, ∑ t' : Ω, (π s * Th s t') * (e s * (dualX (v s) * (ξx t' - ξx s * e t') +
      dualY (v s) * (ξy t' - ξy s * e t'))) ≤ 23 * U := by
    have hw := weak_first_moment_work
      (P := fun s t' => π s * Th s t') (e := e) (ξx := ξx) (ξy := ξy)
      (v := v) (px := vertexX) (py := vertexY) (wx := dualX) (wy := dualY) (M := 23)
      (fun s t' => mul_nonneg (hπ_nonneg s) (hTh_nonneg s t'))
      hTh_rev (by norm_num) he_bool
      (fun s hs0 => ⟨by dsimp only [ξx]; rw [hs0, zero_mul], by dsimp only [ξy]; rw [hs0, zero_mul]⟩)
      dual_field_certificate_bounds.1 dual_field_certificate_bounds.2.1
    have hU_eq : ∑ s : Ω, (∑ t' : Ω, π s * Th s t') * Real.sqrt (ux s ^ 2 + uy s ^ 2) = U := by
      dsimp only [U]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, hTh_row s, mul_one]
    change ∑ s : Ω, ∑ t' : Ω, (π s * Th s t') * (e s * (dualX (v s) * (ξx t' - ξx s * e t') +
      dualY (v s) * (ξy t' - ξy s * e t'))) ≤
      23 * ∑ s : Ω, (∑ t' : Ω, π s * Th s t') * Real.sqrt (ux s ^ 2 + uy s ^ 2) at hw
    rw [hU_eq] at hw
    exact hw
  -- Step 3: Residual pairing bound `E_core[-w_i · (R_(x,y) - ξ R_e)] ≤ √540 √R + √491 D √R`
  have hres_pair :
      ∑ s : Ω, π s * e s * (-(dualX (v s) * (Rx s - ξx s * Re s) +
        dualY (v s) * (Ry s - ξy s * Re s))) ≤
      Real.sqrt 540 * Real.sqrt calR + Real.sqrt 491 * Real.sqrt D2 * Real.sqrt calR := by
    -- Pointwise Cauchy-Schwarz split into vertex term `≤ √540 |R|` and error term `≤ √491 |u| |R|`
    have hpt : ∀ s : Ω,
        e s * (-(dualX (v s) * (Rx s - ξx s * Re s) + dualY (v s) * (Ry s - ξy s * Re s))) ≤
        (Real.sqrt 540 + Real.sqrt 491 * Real.sqrt (ux s ^ 2 + uy s ^ 2)) *
          Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
      intro s
      rcases he_bool s with hs0 | hs1
      · rw [hs0, zero_mul]
        exact mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
      · have hux : ux s = ξx s - vertexX (v s) := by dsimp only [ux]; rw [hs1, one_mul]
        have huy : uy s = ξy s - vertexY (v s) := by dsimp only [uy]; rw [hs1, one_mul]
        rw [hs1, one_mul]
        set wx := dualX (v s)
        set wy := dualY (v s)
        set wp := wx * vertexX (v s) + wy * vertexY (v s)
        set wu := wx * ux s + wy * uy s
        have hsplit : -(wx * (Rx s - ξx s * Re s) + wy * (Ry s - ξy s * Re s)) =
            (wp * Re s - wx * Rx s - wy * Ry s) + wu * Re s := by
          dsimp only [wp, wu]; rw [hux, huy]; ring
        rw [hsplit]
        have h1 : wp * Re s - wx * Rx s - wy * Ry s ≤
            Real.sqrt 540 * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
          have hcs3 : (wp * Re s - wx * Rx s - wy * Ry s) ^ 2 ≤
              (wp ^ 2 + wx ^ 2 + wy ^ 2) * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
            have : (wp ^ 2 + wx ^ 2 + wy ^ 2) * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) -
                (wp * Re s - wx * Rx s - wy * Ry s) ^ 2 =
                (wp * Rx s + wx * Re s) ^ 2 + (wp * Ry s + wy * Re s) ^ 2 +
                (wx * Ry s - wy * Rx s) ^ 2 := by ring
            linarith only [this, sq_nonneg (wp * Rx s + wx * Re s), sq_nonneg (wp * Ry s + wy * Re s),
              sq_nonneg (wx * Ry s - wy * Rx s)]
          have hw540 : wp ^ 2 + wx ^ 2 + wy ^ 2 ≤ 540 := by
            have := dual_field_certificate_bounds.2.2.2 (v s)
            dsimp only [wp, wx, wy]; linarith only [this]
          have hbound : (wp * Re s - wx * Rx s - wy * Ry s) ^ 2 ≤
              540 * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) :=
            le_trans hcs3 (mul_le_mul_of_nonneg_right hw540 (by positivity))
          have hsq : (Real.sqrt 540 * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) ^ 2 =
              540 * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          nlinarith only [hbound, hsq, mul_nonneg (Real.sqrt_nonneg 540)
            (Real.sqrt_nonneg (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2))]
        have h2 : wu * Re s ≤ Real.sqrt 491 * Real.sqrt (ux s ^ 2 + uy s ^ 2) *
            Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
          have hwu_sq : wu ^ 2 ≤ 491 * (ux s ^ 2 + uy s ^ 2) := by
            have hcs2 : wu ^ 2 ≤ (wx ^ 2 + wy ^ 2) * (ux s ^ 2 + uy s ^ 2) := by
              dsimp only [wu]
              have : (wx ^ 2 + wy ^ 2) * (ux s ^ 2 + uy s ^ 2) - (wx * ux s + wy * uy s) ^ 2 =
                  (wx * uy s - wy * ux s) ^ 2 := by ring
              linarith only [this, sq_nonneg (wx * uy s - wy * ux s)]
            exact le_trans hcs2
              (mul_le_mul_of_nonneg_right (dual_field_certificate_bounds.2.2.1 (v s)) (by positivity))
          have hRe_sq : Re s ^ 2 ≤ Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2 := by
            linarith only [sq_nonneg (Rx s), sq_nonneg (Ry s)]
          have hprod : (wu * Re s) ^ 2 ≤
              (491 * (ux s ^ 2 + uy s ^ 2)) * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
            rw [mul_pow]
            exact mul_le_mul hwu_sq hRe_sq (sq_nonneg _) (by positivity)
          have hsq : (Real.sqrt 491 * Real.sqrt (ux s ^ 2 + uy s ^ 2) *
              Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) ^ 2 =
              (491 * (ux s ^ 2 + uy s ^ 2)) * (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith only [hprod, hsq, mul_nonneg (mul_nonneg (Real.sqrt_nonneg 491)
            (Real.sqrt_nonneg (ux s ^ 2 + uy s ^ 2)))
            (Real.sqrt_nonneg (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2))]
        linarith only [h1, h2]
    -- Finite-sum Cauchy-Schwarz in `L^2(π)`
    have hcs_pi : ∀ a b : Ω → ℝ,
        (∑ s : Ω, π s * a s * b s) ^ 2 ≤
          (∑ s : Ω, π s * a s ^ 2) * (∑ s : Ω, π s * b s ^ 2) := by
      intro a b
      have hnn : 0 ≤ ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s * b t' - a t' * b s) ^ 2 :=
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t' _ =>
          mul_nonneg (mul_nonneg (hπ_nonneg s) (hπ_nonneg t')) (sq_nonneg _)
      have hexp : ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s * b t' - a t' * b s) ^ 2 =
          2 * ((∑ s : Ω, π s * a s ^ 2) * (∑ t' : Ω, π t' * b t' ^ 2) -
            (∑ s : Ω, π s * a s * b s) ^ 2) := by
        have hA : (∑ s : Ω, π s * a s ^ 2) * (∑ t' : Ω, π t' * b t' ^ 2) =
            ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s ^ 2 * b t' ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => by ring
        have hB : (∑ s : Ω, π s * a s * b s) ^ 2 =
            ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s * b t' * (a t' * b s)) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => by ring
        have hC : ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a t' ^ 2 * b s ^ 2) =
            ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s ^ 2 * b t' ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => by ring
        have hsplit : ∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s * b t' - a t' * b s) ^ 2 =
            (∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s ^ 2 * b t' ^ 2))
            - 2 * (∑ s : Ω, ∑ t' : Ω, π s * π t' * (a s * b t' * (a t' * b s)))
            + (∑ s : Ω, ∑ t' : Ω, π s * π t' * (a t' ^ 2 * b s ^ 2)) := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t' _ => by ring
        rw [hsplit, hC, ← hA, ← hB]
        ring
      linarith
    have hsum1 : ∑ s : Ω, π s * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) ≤ Real.sqrt calR := by
      have hcs := hcs_pi (fun _ => 1) (fun s => Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2))
      have hL : ∑ s : Ω, π s * 1 * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) =
          ∑ s : Ω, π s * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) :=
        Finset.sum_congr rfl fun s _ => by ring
      have h1 : ∑ s : Ω, π s * (1 : ℝ) ^ 2 = 1 := by simp only [one_pow, mul_one, hπ_sum]
      have h2 : ∑ s : Ω, π s * (Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) ^ 2 = calR := by
        dsimp only [calR]
        refine Finset.sum_congr rfl fun s _ => by rw [Real.sq_sqrt (by positivity)]
      rw [hL, h1, h2, one_mul] at hcs
      have hsq : (Real.sqrt calR) ^ 2 = calR := Real.sq_sqrt hcalR_nn
      nlinarith only [hcs, hsq, Real.sqrt_nonneg calR]
    have hsum2 : ∑ s : Ω, π s * Real.sqrt (ux s ^ 2 + uy s ^ 2) *
        Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2) ≤ Real.sqrt D2 * Real.sqrt calR := by
      have hcs := hcs_pi (fun s => Real.sqrt (ux s ^ 2 + uy s ^ 2))
        (fun s => Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2))
      have h1 : ∑ s : Ω, π s * (Real.sqrt (ux s ^ 2 + uy s ^ 2)) ^ 2 = D2 := by
        dsimp only [D2]
        refine Finset.sum_congr rfl fun s _ => by rw [Real.sq_sqrt (by positivity)]
      have h2 : ∑ s : Ω, π s * (Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) ^ 2 = calR := by
        dsimp only [calR]
        refine Finset.sum_congr rfl fun s _ => by rw [Real.sq_sqrt (by positivity)]
      rw [h1, h2] at hcs
      have hsq : (Real.sqrt D2 * Real.sqrt calR) ^ 2 = D2 * calR := by
        rw [mul_pow, Real.sq_sqrt hD2_nn, Real.sq_sqrt hcalR_nn]
      nlinarith only [hcs, hsq, mul_nonneg (Real.sqrt_nonneg D2) (Real.sqrt_nonneg calR)]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (hpt s) (hπ_nonneg s)
    have hRHS_eq : ∑ s : Ω, π s * ((Real.sqrt 540 + Real.sqrt 491 * Real.sqrt (ux s ^ 2 + uy s ^ 2)) *
        Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) =
        Real.sqrt 540 * (∑ s : Ω, π s * Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) +
        Real.sqrt 491 * (∑ s : Ω, π s * Real.sqrt (ux s ^ 2 + uy s ^ 2) *
          Real.sqrt (Re s ^ 2 + Rx s ^ 2 + Ry s ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hLHS_eq : ∑ s : Ω, π s * e s * (-(dualX (v s) * (Rx s - ξx s * Re s) +
        dualY (v s) * (Ry s - ξy s * Re s))) =
        ∑ s : Ω, π s * (e s * (-(dualX (v s) * (Rx s - ξx s * Re s) +
          dualY (v s) * (Ry s - ξy s * Re s)))) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hLHS_eq]
    nlinarith only [hle, hRHS_eq, hsum1, hsum2, Real.sqrt_nonneg 540, Real.sqrt_nonneg 491]
  -- Step 4: Assemble `eq:certificate-euler-dual` and complete the squares
  have hcore_q : ∑ s : Ω, π s * e s * quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) ≤
      (23 + 36 * h) * U + (12 * h) * D2 +
      Real.sqrt 540 * Real.sqrt calR + Real.sqrt 491 * Real.sqrt D2 * Real.sqrt calR := by
    have hsplit : ∑ s : Ω, π s * e s * quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) =
        (∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) -
          (dualX (v s) * lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) +
           dualY (v s) * lagDriftY cy Byx Byy kx ky (ξx s) (ξy s)))) +
        (∑ s : Ω, ∑ t' : Ω, (π s * Th s t') * (e s * (dualX (v s) * (ξx t' - ξx s * e t') +
          dualY (v s) * (ξy t' - ξy s * e t')))) +
        (∑ s : Ω, π s * e s * (-(dualX (v s) * (Rx s - ξx s * Re s) +
          dualY (v s) * (Ry s - ξy s * Re s)))) := by
      have hres_sum :
          ∑ s : Ω, ∑ t' : Ω, (π s * Th s t') * (e s * (dualX (v s) * (ξx t' - ξx s * e t') +
            dualY (v s) * (ξy t' - ξy s * e t'))) =
          ∑ s : Ω, π s * e s *
            (dualX (v s) * (lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) + Rx s - ξx s * Re s) +
             dualY (v s) * (lagDriftY cy Byx Byy kx ky (ξx s) (ξy s) + Ry s - ξy s * Re s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases he_bool s with hs0 | hs1
        · rw [hs0]
          simp only [zero_mul, mul_zero, Finset.sum_const_zero]
        · rw [hs1, mul_one]
          simp_rw [one_mul]
          have h1 : ∑ t' : Ω, π s * Th s t' *
              (dualX (v s) * (ξx t' - ξx s * e t') + dualY (v s) * (ξy t' - ξy s * e t')) =
              π s * (dualX (v s) * (∑ t' : Ω, Th s t' * (ξx t' - ξx s * e t')) +
                dualY (v s) * (∑ t' : Ω, Th s t' * (ξy t' - ξy s * e t'))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => by ring
          rw [h1, hres_x s hs1, hres_y s hs1]
      rw [hres_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hcancel_sum : ∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) -
          (dualX (v s) * lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) +
           dualY (v s) * lagDriftY cy Byx Byy kx ky (ξx s) (ξy s))) ≤
        (36 * h) * U + (12 * h) * D2 := by
      have hpt : ∀ s : Ω,
          e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) -
            (dualX (v s) * lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) +
             dualY (v s) * lagDriftY cy Byx Byy kx ky (ξx s) (ξy s))) ≤
          (36 * h) * Real.sqrt (ux s ^ 2 + uy s ^ 2) + (12 * h) * (ux s ^ 2 + uy s ^ 2) := by
        intro s
        rcases he_bool s with hs0 | hs1
        · rw [hs0, zero_mul]
          have hh : 0 ≤ h := by dsimp only [h]; norm_num
          positivity
        · have hux : ux s = ξx s - vertexX (v s) := by dsimp only [ux]; rw [hs1, one_mul]
          have huy : uy s = ξy s - vertexY (v s) := by dsimp only [uy]; rw [hs1, one_mul]
          rw [hs1, one_mul]
          have hx_eq : ξx s = vertexX (v s) + ux s := by linarith
          have hy_eq : ξy s = vertexY (v s) + uy s := by linarith
          rw [hx_eq, hy_eq]
          exact hcancel_bound (v s) (ux s) (uy s)
      have hle := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
        mul_le_mul_of_nonneg_left (hpt s) (hπ_nonneg s)
      have hL : ∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) -
            (dualX (v s) * lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) +
             dualY (v s) * lagDriftY cy Byx Byy kx ky (ξx s) (ξy s))) =
          ∑ s : Ω, π s * (e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) -
            (dualX (v s) * lagDriftX cx Bxx Bxy kx ky (ξx s) (ξy s) +
             dualY (v s) * lagDriftY cy Byx Byy kx ky (ξx s) (ξy s)))) :=
        Finset.sum_congr rfl fun s _ => by ring
      have hR : ∑ s : Ω, π s * ((36 * h) * Real.sqrt (ux s ^ 2 + uy s ^ 2) +
            (12 * h) * (ux s ^ 2 + uy s ^ 2)) =
          (36 * h) * U + (12 * h) * D2 := by
        dsimp only [U, D2]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      linarith
    linarith
  -- Step 5: Divide by `h` and apply Young's inequality twice
  have hh_pos : 0 < h := by dsimp only [h]; norm_num
  have hdiv_q : ∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) / h) =
      (∑ s : Ω, π s * e s * quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s)) / h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hyoung1 : Real.sqrt 491 * Real.sqrt D2 * Real.sqrt calR ≤ 12 * D2 + 491 / 48 * calR := by
    have hsq : 0 ≤ (Real.sqrt 12 * Real.sqrt D2 - Real.sqrt (491 / 48) * Real.sqrt calR) ^ 2 :=
      sq_nonneg _
    have hprod : 2 * (Real.sqrt 12 * Real.sqrt (491 / 48)) = Real.sqrt 491 := by
      have h1 : Real.sqrt 12 * Real.sqrt (491 / 48) = Real.sqrt (12 * (491 / 48)) :=
        (Real.sqrt_mul (by norm_num) _).symm
      have h2 : (12 : ℝ) * (491 / 48) = 491 / 4 := by norm_num
      have h3 : Real.sqrt (491 / 4) = Real.sqrt 491 / 2 := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1, h2, h3]
      ring
    have hexp : (Real.sqrt 12 * Real.sqrt D2 - Real.sqrt (491 / 48) * Real.sqrt calR) ^ 2 =
        12 * D2 + 491 / 48 * calR - Real.sqrt 491 * Real.sqrt D2 * Real.sqrt calR := by
      calc (Real.sqrt 12 * Real.sqrt D2 - Real.sqrt (491 / 48) * Real.sqrt calR) ^ 2
          = (Real.sqrt 12) ^ 2 * (Real.sqrt D2) ^ 2 +
            (Real.sqrt (491 / 48)) ^ 2 * (Real.sqrt calR) ^ 2 -
            (2 * (Real.sqrt 12 * Real.sqrt (491 / 48))) * (Real.sqrt D2 * Real.sqrt calR) := by ring
        _ = 12 * D2 + 491 / 48 * calR - Real.sqrt 491 * (Real.sqrt D2 * Real.sqrt calR) := by
              rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hD2_nn,
                Real.sq_sqrt (by norm_num), Real.sq_sqrt hcalR_nn, hprod]
        _ = 12 * D2 + 491 / 48 * calR - Real.sqrt 491 * Real.sqrt D2 * Real.sqrt calR := by ring
    linarith
  have hyoung2 : Real.sqrt 540 / h * Real.sqrt calR ≤ 1 / 96 + 12960 / h ^ 2 * calR := by
    have hsq : 0 ≤ (Real.sqrt (1 / 96) - Real.sqrt (12960 / h ^ 2) * Real.sqrt calR) ^ 2 :=
      sq_nonneg _
    have hprod : 2 * (Real.sqrt (1 / 96) * Real.sqrt (12960 / h ^ 2)) = Real.sqrt 540 / h := by
      have h1 : Real.sqrt (1 / 96) * Real.sqrt (12960 / h ^ 2) =
          Real.sqrt ((1 / 96) * (12960 / h ^ 2)) := (Real.sqrt_mul (by norm_num) _).symm
      have h2 : (1 / 96 : ℝ) * (12960 / h ^ 2) = 540 / (4 * h ^ 2) := by ring
      have h3 : Real.sqrt (540 / (4 * h ^ 2)) = Real.sqrt 540 / (2 * h) := by
        rw [Real.sqrt_div (by norm_num), show (4 * h ^ 2 : ℝ) = (2 * h) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      rw [h1, h2, h3]
      ring
    have hexp : (Real.sqrt (1 / 96) - Real.sqrt (12960 / h ^ 2) * Real.sqrt calR) ^ 2 =
        1 / 96 + 12960 / h ^ 2 * calR - Real.sqrt 540 / h * Real.sqrt calR := by
      calc (Real.sqrt (1 / 96) - Real.sqrt (12960 / h ^ 2) * Real.sqrt calR) ^ 2
          = (Real.sqrt (1 / 96)) ^ 2 + (Real.sqrt (12960 / h ^ 2)) ^ 2 * (Real.sqrt calR) ^ 2 -
            (2 * (Real.sqrt (1 / 96) * Real.sqrt (12960 / h ^ 2))) * Real.sqrt calR := by ring
        _ = 1 / 96 + 12960 / h ^ 2 * calR - Real.sqrt 540 / h * Real.sqrt calR := by
              rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
                Real.sq_sqrt hcalR_nn, hprod]
    linarith
  have hcore_div : ∑ s : Ω, π s * e s * (quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s) / h) ≤
      (23 / h + 36) * U + (12 + 12 / h) * D2 + 1 / 96 + CR * calR := by
    rw [hdiv_q]
    have h1 : (∑ s : Ω, π s * e s * quadInterp d0 d1 d2 d3 d4 (ξx s) (ξy s)) / h ≤
        ((23 + 36 * h) * U + (12 * h) * D2 +
          Real.sqrt 540 * Real.sqrt calR + (12 * D2 + 491 / 48 * calR)) / h :=
      div_le_div_of_nonneg_right (hcore_q.trans (add_le_add (le_refl _) hyoung1)) (le_of_lt hh_pos)
    have h2 : ((23 + 36 * h) * U + (12 * h) * D2 +
          Real.sqrt 540 * Real.sqrt calR + (12 * D2 + 491 / 48 * calR)) / h =
        (23 / h + 36) * U + (12 + 12 / h) * D2 +
        Real.sqrt 540 / h * Real.sqrt calR + 491 / (48 * h) * calR := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      rw [div_eq_iff hh_ne]
      symm
      calc ((23 / h + 36) * U + (12 + 12 / h) * D2 +
            Real.sqrt 540 / h * Real.sqrt calR + 491 / (48 * h) * calR) * h
          = (23 * (h / h) + 36 * h) * U + (12 * h + 12 * (h / h)) * D2 +
            Real.sqrt 540 * (h / h) * Real.sqrt calR + (491 / 48) * (h / h) * calR := by ring
        _ = (23 * 1 + 36 * h) * U + (12 * h + 12 * 1) * D2 +
            Real.sqrt 540 * 1 * Real.sqrt calR + (491 / 48) * 1 * calR := by rw [div_self hh_ne]
        _ = (23 + 36 * h) * U + (12 * h) * D2 +
            Real.sqrt 540 * Real.sqrt calR + (12 * D2 + 491 / 48 * calR) := by ring
    have hCR_eq : 491 / (48 * h) * calR + 12960 / h ^ 2 * calR = CR * calR := by
      dsimp only [CR]; ring
    linarith
  have hcU_pos : 0 ≤ 23 / h + 36 := by dsimp only [h]; norm_num
  have hcD_pos : 0 ≤ 12 + 12 / h := by dsimp only [h]; norm_num
  have hCδ_cancel : (23 / h + 36) * (9 / 4) + (12 + 12 / h) = Cδ := by
    dsimp only [h, Cδ]; norm_num
  have hCG_eq : (23 / h + 36) * at_ + (12 + 12 / h) * βt = CG := rfl
  have hsub : (23 / h + 36) * U + (12 + 12 / h) * D2 ≤ Cδ * δ + CG * AG := by
    have h1 := mul_le_mul_of_nonneg_left hU_le hcU_pos
    have h2 := mul_le_mul_of_nonneg_left hD2_le hcD_pos
    have hsum_id : (23 / h + 36) * (9 / 4 * δ + at_ * AG) + (12 + 12 / h) * (δ + βt * AG) =
        Cδ * δ + CG * AG := by
      rw [← hCδ_cancel, ← hCG_eq]
      ring
    linarith
  linarith

end QuadraticCancellationAndEquilibriumBound

section FractionalTransfer

/-- **Lemma E.3 (Scalar secant slope bound for `x ↦ x^α`, `lem:fractional-prediction-transfer`):**
For `0 < α ≤ 1`, `0 < a_* ≤ a ≤ 1`, and `0 ≤ x ≤ 1`:
`|x^α - a^α| ≤ a_*^(α - 1) * |x - a|`, with exact equality at `x = 0, a = a_*`. -/
theorem fractional_secant_bound {α astar a x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha_star : 0 < astar) (ha_le : astar ≤ a) (hx0 : 0 ≤ x) :
    |x ^ α - a ^ α| ≤ astar ^ (α - 1) * |x - a| := by
  have ha0 : 0 < a := lt_of_lt_of_le ha_star ha_le
  have hmono_coeff : a ^ (α - 1) ≤ astar ^ (α - 1) := by
    have h1 : astar ^ (1 - α) ≤ a ^ (1 - α) :=
      Real.rpow_le_rpow (le_of_lt ha_star) ha_le (by linarith)
    have hneg_a : a ^ (α - 1) = (a ^ (1 - α))⁻¹ := by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt ha0)]
    have hneg_s : astar ^ (α - 1) = (astar ^ (1 - α))⁻¹ := by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt ha_star)]
    rw [hneg_a, hneg_s]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_star (1 - α)) h1
  have hbound_a : |x ^ α - a ^ α| ≤ a ^ (α - 1) * |x - a| := by
    rcases le_total x a with hxa | hax
    · have hpow_le : x ^ α ≤ a ^ α := Real.rpow_le_rpow hx0 hxa (le_of_lt hα0)
      rw [abs_of_nonpos (sub_nonpos.mpr hpow_le), abs_of_nonpos (sub_nonpos.mpr hxa)]
      -- Need `a^α - x^α ≤ a^(α-1) * (a - x)`, i.e. `a^(α-1) * x ≤ x^α`
      have hprod : a ^ (α - 1) * a = a ^ α := by
        rw [Real.rpow_sub ha0, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt ha0)]
      have hkey : a ^ (α - 1) * x ≤ x ^ α := by
        rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · rw [mul_zero, Real.zero_rpow (ne_of_gt hα0)]
        · have hdiv_le : (x / a) ^ (1 - α) ≤ 1 :=
            Real.rpow_le_one (div_nonneg (le_of_lt hx_pos) (le_of_lt ha0))
              ((div_le_one ha0).mpr hxa) (by linarith)
          have hrew : (x / a) ^ (1 - α) = a ^ (α - 1) * x / x ^ α := by
            rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt ha0) (1 - α)]
            have hxa1 : x ^ (1 - α) = x / x ^ α := by
              rw [Real.rpow_sub hx_pos, Real.rpow_one]
            have ha1 : a ^ (1 - α) = (a ^ (α - 1))⁻¹ := by
              rw [show (1 - α) = -(α - 1) by ring, Real.rpow_neg (le_of_lt ha0)]
            rw [hxa1, ha1, div_inv_eq_mul]
            ring
          rw [hrew, div_le_one (Real.rpow_pos_of_pos hx_pos α)] at hdiv_le
          exact hdiv_le
      linarith
    · have hx_pos : 0 < x := lt_of_lt_of_le ha0 hax
      have hpow_le : a ^ α ≤ x ^ α := Real.rpow_le_rpow (le_of_lt ha0) hax (le_of_lt hα0)
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_le), abs_of_nonneg (sub_nonneg.mpr hax)]
      -- Need `x^α - a^α ≤ a^(α-1) * (x - a)`, i.e. `x^α ≤ a^(α-1) * x`
      have hprod : a ^ (α - 1) * a = a ^ α := by
        rw [Real.rpow_sub ha0, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt ha0)]
      have hkey : x ^ α ≤ a ^ (α - 1) * x := by
        have hdiv_ge : 1 ≤ (x / a) ^ (1 - α) :=
          Real.one_le_rpow ((one_le_div ha0).mpr hax) (by linarith)
        have hrew : (x / a) ^ (1 - α) = a ^ (α - 1) * x / x ^ α := by
          rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt ha0) (1 - α)]
          have hxa1 : x ^ (1 - α) = x / x ^ α := by
            rw [Real.rpow_sub hx_pos, Real.rpow_one]
          have ha1 : a ^ (1 - α) = (a ^ (α - 1))⁻¹ := by
            rw [show (1 - α) = -(α - 1) by ring, Real.rpow_neg (le_of_lt ha0)]
          rw [hxa1, ha1, div_inv_eq_mul]
          ring
        rw [hrew, one_le_div (Real.rpow_pos_of_pos hx_pos α)] at hdiv_ge
        exact hdiv_ge
      linarith
  exact le_trans hbound_a (mul_le_mul_of_nonneg_right hmono_coeff (abs_nonneg _))

/-- **Lemma E.3 (Finite-dimensional Hilbert-Schmidt transfer bound in eigenbases,
eq. `eq:fractional-prediction-transfer`):**
In joint orthonormal eigenbases of `T` (eigenvalues `λ_k ≥ 0`) and `A` (eigenvalues `a_j ≥ a_* > 0`),
`‖T^α U - U A^α‖_HS^2 ≤ (a_*^(α - 1))^2 ‖T U - U A‖_HS^2`. -/
theorem fractional_transfer_hs {n m : ℕ} {α astar : ℝ}
    {lam : Fin n → ℝ} {a : Fin m → ℝ} {U : Fin n → Fin m → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha_star : 0 < astar)
    (hlam : ∀ k : Fin n, 0 ≤ lam k) (ha : ∀ j : Fin m, astar ≤ a j) :
    ∑ k : Fin n, ∑ j : Fin m, ((lam k ^ α - a j ^ α) * U k j) ^ 2 ≤
      (astar ^ (α - 1)) ^ 2 * ∑ k : Fin n, ∑ j : Fin m, ((lam k - a j) * U k j) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsec := fractional_secant_bound hα0 hα1 ha_star (ha j) (hlam k)
  have hsq : (lam k ^ α - a j ^ α) ^ 2 ≤ (astar ^ (α - 1)) ^ 2 * (lam k - a j) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsec 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    exact h1
  calc ((lam k ^ α - a j ^ α) * U k j) ^ 2
      = (lam k ^ α - a j ^ α) ^ 2 * U k j ^ 2 := by ring
    _ ≤ ((astar ^ (α - 1)) ^ 2 * (lam k - a j) ^ 2) * U k j ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (astar ^ (α - 1)) ^ 2 * ((lam k - a j) * U k j) ^ 2 := by ring

end FractionalTransfer

end CompletePositivityRealizations
