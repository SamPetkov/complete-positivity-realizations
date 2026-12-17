import CompletePositivityRealizations.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Affinity inequality, Theorem 4.1 dissipation chain, and sharp CP contraction
(Theorem 4.1, Proposition 4.2, Appendix F, Proposition H.1)

Formalizes:
- Nonlinear function `F_cp(v) = √v artanh(√v)` (`eq:F`): nonnegativity, `F_cp(v) ≥ v`,
  monotonicity, and convexity on `[0, 1)`.
- **Elementary affinity / Jeffreys divergence inequality** (`jeffreys_ge_four_F_affinity`,
  Appendix F, eq. `eq:Jeffreys`) and its sharpness (`jeffreys_affinity_sharp`).
- **Theorem 4.1 algebraic core (`dissipation_witness_chain`, eqs. `eq:gram`--`eq:chain`):**
  AM-GM completely positive minorant, `4 F_cp(Δ_cp(S)) ≤ 4 F_cp(δ) ≤ ∑ π_x J(a_x, b_x)`,
  copositive dual bound `4 v_W ≤ 4 F_cp(v_W) ≤ 4 F_cp(Δ_cp(S))`, and the `2/τ` entropy-production
  implication.
- **Proposition 4.2 (`deletionDeficit_coarsening_le`, eq. `eq:contraction`)** and
  **Proposition H.1 (`sharp_channel_contraction`, `pair_deletionDeficit_exact`,
  eq. `eq:sharp-channel-contraction`)**: sharp contraction of `Δ_cp` under matched
  row-stochastic relabeling channels.
-/

namespace CompletePositivityRealizations

open scoped BigOperators

section CalculusAndJensen

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (heq : a = b) :
    HasDerivAt f b x := heq ▸ h

/-- Monotonicity on `[a, b]` from nonnegative `HasDerivAt` on `(a, b)`. -/
lemma mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · rcases exists_hasDerivAt_eq_slope f f' hlt hfc hff' with ⟨c, hc, hslope⟩
    have h0 : 0 ≤ (f b - f a) / (b - a) := by rw [← hslope]; exact hnonneg c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    rcases div_nonneg_iff.mp h0 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Pairwise convexity on `[a, b]` from monotone nondecreasing `HasDerivAt` on `(a, b)`. -/
lemma convex_pair_of_hasDerivAt_mono {f f' : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hmono : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → f' x ≤ f' y) :
    f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp only [sub_zero, one_mul, zero_mul, add_zero, le_refl]
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simp only [sub_self, zero_mul, one_mul, zero_add, le_refl]
    · set z := (1 - t) * a + t * b
      have haz : a < z := by dsimp only [z]; nlinarith
      have hzb : z < b := by dsimp only [z]; nlinarith
      have hfc1 : ContinuousOn f (Set.Icc a z) :=
        hfc.mono (fun x hx => ⟨hx.1, le_trans hx.2 (le_of_lt hzb)⟩)
      have hfc2 : ContinuousOn f (Set.Icc z b) :=
        hfc.mono (fun x hx => ⟨le_trans (le_of_lt haz) hx.1, hx.2⟩)
      have hff1 : ∀ x ∈ Set.Ioo a z, HasDerivAt f (f' x) x := fun x hx =>
        hff' x ⟨hx.1, lt_trans hx.2 hzb⟩
      have hff2 : ∀ x ∈ Set.Ioo z b, HasDerivAt f (f' x) x := fun x hx =>
        hff' x ⟨lt_trans haz hx.1, hx.2⟩
      rcases exists_hasDerivAt_eq_slope f f' haz hfc1 hff1 with ⟨c1, hc1, hs1⟩
      rcases exists_hasDerivAt_eq_slope f f' hzb hfc2 hff2 with ⟨c2, hc2, hs2⟩
      have hc1_mem : c1 ∈ Set.Ioo a b := ⟨hc1.1, lt_trans hc1.2 hzb⟩
      have hc2_mem : c2 ∈ Set.Ioo a b := ⟨lt_trans haz hc2.1, hc2.2⟩
      have hle_slope : (f z - f a) / (z - a) ≤ (f b - f z) / (b - z) := by
        rw [← hs1, ← hs2]
        exact hmono c1 hc1_mem c2 hc2_mem (le_of_lt (lt_trans hc1.2 hc2.1))
      have hza : z - a = t * (b - a) := by dsimp only [z]; ring
      have hbz : b - z = (1 - t) * (b - a) := by dsimp only [z]; ring
      have hza_pos : 0 < z - a := sub_pos.mpr haz
      have hbz_pos : 0 < b - z := sub_pos.mpr hzb
      have hmul : (f z - f a) * (b - z) ≤ (f b - f z) * (z - a) := by
        have h1 := (div_le_iff₀ hza_pos).mp hle_slope
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hbz_pos)
        have h3 : (f b - f z) / (b - z) * (z - a) * (b - z) = (f b - f z) * (z - a) := by
          calc (f b - f z) / (b - z) * (z - a) * (b - z)
              = ((f b - f z) / (b - z) * (b - z)) * (z - a) := by ring
            _ = (f b - f z) * (z - a) := by rw [div_mul_cancel₀ _ (ne_of_gt hbz_pos)]
        linarith
      rw [hza, hbz] at hmul
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_fac : (b - a) * (f z) ≤ (b - a) * ((1 - t) * f a + t * f b) := by linarith
      exact le_of_mul_le_mul_left hba_fac hba_pos

/-- Finite-sum Jensen's inequality from pairwise convexity on a convex predicate `P`. -/
lemma jensen_finset_sum {ι : Type*} [DecidableEq ι] {P : ℝ → Prop} {f : ℝ → ℝ}
    (hP_conv : ∀ a b t : ℝ, P a → P b → 0 ≤ t → t ≤ 1 → P ((1 - t) * a + t * b))
    (hf_conv : ∀ a b t : ℝ, P a → P b → 0 ≤ t → t ≤ 1 →
      f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b)
    (s : Finset ι) {w x : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, P (x i)) :
    P (∑ i ∈ s, w i * x i) ∧ f (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * f (x i) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
      simp only [Finset.sum_empty] at hw_sum
      norm_num at hw_sum
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha] at hw_sum
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a t)
      have hPa : P (x a) := hx a (Finset.mem_insert_self a t)
      have hwt_nn : 0 ≤ ∑ i ∈ t, w i :=
        Finset.sum_nonneg fun i hi => hw_nn i (Finset.mem_insert_of_mem hi)
      rcases eq_or_lt_of_le hwt_nn with hwt0 | hwt_pos
      · have hwa1 : w a = 1 := by linarith
        have hwi0 : ∀ i ∈ t, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hw_nn i (Finset.mem_insert_of_mem hi))).mp
            hwt0.symm
        have hsumx : ∑ i ∈ t, w i * x i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul]
        have hsumf : ∑ i ∈ t, w i * f (x i) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul]
        rw [hwa1, one_mul, one_mul, hsumx, add_zero, hsumf, add_zero]
        exact ⟨hPa, le_refl _⟩
      · set W := ∑ i ∈ t, w i
        have hW_ne : W ≠ 0 := ne_of_gt hwt_pos
        let w' : ι → ℝ := fun i => w i / W
        have hw'_nn : ∀ i ∈ t, 0 ≤ w' i := fun i hi =>
          div_nonneg (hw_nn i (Finset.mem_insert_of_mem hi)) (le_of_lt hwt_pos)
        have hw'_sum : ∑ i ∈ t, w' i = 1 := by
          dsimp only [w']; rw [← Finset.sum_div, div_self hW_ne]
        have hxt : ∀ i ∈ t, P (x i) := fun i hi => hx i (Finset.mem_insert_of_mem hi)
        rcases ih hw'_nn hw'_sum hxt with ⟨hPt, hft⟩
        set y := ∑ i ∈ t, w' i * x i
        have hsumx : ∑ i ∈ t, w i * x i = W * y := by
          dsimp only [y, w']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          calc w i * x i = (w i / W * W) * x i := by rw [div_mul_cancel₀ _ hW_ne]
            _ = W * (w i / W * x i) := by ring
        have hsumf : ∑ i ∈ t, w i * f (x i) = W * ∑ i ∈ t, w' i * f (x i) := by
          dsimp only [w']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          calc w i * f (x i) = (w i / W * W) * f (x i) := by rw [div_mul_cancel₀ _ hW_ne]
            _ = W * (w i / W * f (x i)) := by ring
        have h1mW : 1 - W = w a := by linarith
        have hW_le1 : W ≤ 1 := by linarith
        have hcomb_x : w a * x a + ∑ i ∈ t, w i * x i = (1 - W) * x a + W * y := by
          rw [h1mW, hsumx]
        rw [hcomb_x]
        refine ⟨hP_conv (x a) y W hPa hPt (le_of_lt hwt_pos) hW_le1, ?_⟩
        have hstep := hf_conv (x a) y W hPa hPt (le_of_lt hwt_pos) hW_le1
        have hmul := mul_le_mul_of_nonneg_left hft (le_of_lt hwt_pos)
        have hfa : (1 - W) * f (x a) = w a * f (x a) := by rw [h1mW]
        rw [hsumf]
        linarith

end CalculusAndJensen

section NonlinearFAndAffinity

/-- Nonlinear dissipation function `F(v) = √v artanh(√v) = (1/2) √v (log(1 + √v) - log(1 - √v))`
on `0 ≤ v < 1` (eq. `eq:F`). -/
noncomputable def F_cp (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt v * (Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v))

/-- Auxiliary affinity function `h(u) = F(1 - u^2) = √(1 - u^2) artanh(√(1 - u^2))`
on `0 < u ≤ 1` (Appendix F). -/
noncomputable def h_aff (u : ℝ) : ℝ :=
  F_cp (1 - u ^ 2)

lemma F_cp_zero : F_cp 0 = 0 := by
  unfold F_cp
  simp only [Real.sqrt_zero, mul_zero, zero_mul]

lemma F_cp_eq_log_div {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    F_cp v = (1 / 2 : ℝ) * Real.sqrt v * Real.log ((1 + Real.sqrt v) / (1 - Real.sqrt v)) := by
  unfold F_cp
  have hs_lt : Real.sqrt v < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hv0 hv1
  have hs_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]

/-- Auxiliary scalar bound: `2 x ≤ log(1 + x) - log(1 - x)` for `0 ≤ x < 1`. -/
lemma two_mul_le_log_ratio {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  let φ : ℝ → ℝ := fun y => Real.log (1 + y) - Real.log (1 - y) - 2 * y
  let φ' : ℝ → ℝ := fun y => 2 * y ^ 2 / (1 - y * y)
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt φ (φ' y) y := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx1
    have h1py_ne : 1 + y ≠ 0 := ne_of_gt (by linarith)
    have h1my_ne : 1 - y ≠ 0 := ne_of_gt (by linarith)
    have hden_ne : 1 - y * y ≠ 0 := ne_of_gt (by nlinarith)
    have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have h1 := ((hasDerivAt_const y (1 : ℝ)).add hid).log h1py_ne
    have h2 := ((hasDerivAt_const y (1 : ℝ)).sub hid).log h1my_ne
    have h3 : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
      simpa only [mul_one] using hid.const_mul 2
    have hcomb := (h1.sub h2).sub h3
    refine hasDerivAt_eq hcomb ?_
    dsimp only [φ', Pi.add_apply, Pi.sub_apply]
    have hfrac : (0 + 1) / (1 + y) - (0 - 1) / (1 - y) = 2 / (1 - y * y) := by
      rw [div_sub_div _ _ h1py_ne h1my_ne]
      have hmul : (1 + y) * (1 - y) = 1 - y * y := by ring
      rw [hmul]; congr 1; ring
    rw [hfrac, eq_div_iff hden_ne]
    calc (2 / (1 - y * y) - 2) * (1 - y * y)
        = (2 / (1 - y * y)) * (1 - y * y) - 2 * (1 - y * y) := by ring
      _ = 2 - 2 * (1 - y * y) := by rw [div_mul_cancel₀ _ hden_ne]
      _ = 2 * y ^ 2 := by ring
  have h0 : φ 0 = 0 := by dsimp only [φ]; norm_num [Real.log_one]
  have hle : φ 0 ≤ φ x := by
    refine mono_of_hasDerivAt_nonneg (f' := φ') hx0 ?_ ?_ ?_
    · intro y hy; exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy; exact hderiv y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    · intro y hy
      dsimp only [φ']
      have hy1 : y < 1 := lt_trans hy.2 hx1
      have hden : 0 < 1 - y * y := by nlinarith [hy.1]
      exact div_nonneg (by positivity) (le_of_lt hden)
  dsimp only [φ] at hle
  linarith

/-- Linear lower bound `v ≤ F_cp(v)` for `0 ≤ v < 1` (eq. `eq:dualbound`). -/
theorem F_cp_ge_id {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : v ≤ F_cp v := by
  unfold F_cp
  have hs_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hs_lt : Real.sqrt v < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hv0 hv1
  have hlog := two_mul_le_log_ratio hs_nn hs_lt
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (1 / 2 : ℝ) * Real.sqrt v)
  have hsq : (1 / 2 : ℝ) * Real.sqrt v * (2 * Real.sqrt v) = v := by
    calc (1 / 2 : ℝ) * Real.sqrt v * (2 * Real.sqrt v)
        = Real.sqrt v * Real.sqrt v := by ring
      _ = v := Real.mul_self_sqrt hv0
  linarith

lemma F_cp_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : 0 ≤ F_cp v :=
  le_trans hv0 (F_cp_ge_id hv0 hv1)

lemma F_cp_continuousOn {b : ℝ} (hb : b < 1) : ContinuousOn F_cp (Set.Icc 0 b) := by
  intro v hv
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v < 1 := lt_of_le_of_lt hv.2 hb
  have hs_lt : Real.sqrt v < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hv0 hv1
  have hs_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hsqrt : ContinuousAt Real.sqrt v := Real.continuous_sqrt.continuousAt
  have h1 : ContinuousAt (fun y : ℝ => (1 / 2 : ℝ) * Real.sqrt y) v :=
    continuousAt_const.mul hsqrt
  have h2 : ContinuousAt (fun y : ℝ => Real.log (1 + Real.sqrt y)) v :=
    (continuousAt_const.add hsqrt).log (ne_of_gt (show 0 < 1 + Real.sqrt v by linarith))
  have h3 : ContinuousAt (fun y : ℝ => Real.log (1 - Real.sqrt y)) v :=
    (continuousAt_const.sub hsqrt).log (ne_of_gt (show 0 < 1 - Real.sqrt v by linarith))
  exact (h1.mul (h2.sub h3)).continuousWithinAt

lemma F_cp_hasDerivAt {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt F_cp
      ((Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v)) / (4 * Real.sqrt v) +
        1 / (2 * (1 - v))) v := by
  have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hs_ne : Real.sqrt v ≠ 0 := ne_of_gt hs_pos
  have hs_lt : Real.sqrt v < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hv0) hv1
  have h1ps_ne : 1 + Real.sqrt v ≠ 0 := ne_of_gt (by linarith)
  have h1ms_ne : 1 - Real.sqrt v ≠ 0 := ne_of_gt (by linarith)
  have h1mv_ne : 1 - v ≠ 0 := ne_of_gt (by linarith)
  have hs_sq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt (le_of_lt hv0)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt v)) v :=
    (hasDerivAt_id v).sqrt (ne_of_gt hv0)
  have hA : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.sqrt y)
      ((1 / 2 : ℝ) * (1 / (2 * Real.sqrt v))) v := hsqrt.const_mul (1 / 2 : ℝ)
  have hlp : HasDerivAt (fun y : ℝ => Real.log (1 + Real.sqrt y))
      ((0 + 1 / (2 * Real.sqrt v)) / (1 + Real.sqrt v)) v :=
    ((hasDerivAt_const v (1 : ℝ)).add hsqrt).log h1ps_ne
  have hlm : HasDerivAt (fun y : ℝ => Real.log (1 - Real.sqrt y))
      ((0 - 1 / (2 * Real.sqrt v)) / (1 - Real.sqrt v)) v :=
    ((hasDerivAt_const v (1 : ℝ)).sub hsqrt).log h1ms_ne
  have hcomb := hA.mul (hlp.sub hlm)
  refine hasDerivAt_eq hcomb ?_
  change (1 / 2 : ℝ) * (1 / (2 * Real.sqrt v)) * (Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v)) +
      (1 / 2 : ℝ) * Real.sqrt v * ((0 + 1 / (2 * Real.sqrt v)) / (1 + Real.sqrt v) -
        (0 - 1 / (2 * Real.sqrt v)) / (1 - Real.sqrt v)) =
      (Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v)) / (4 * Real.sqrt v) +
        1 / (2 * (1 - v))
  have hfrac : (0 + 1 / (2 * Real.sqrt v)) / (1 + Real.sqrt v) -
      (0 - 1 / (2 * Real.sqrt v)) / (1 - Real.sqrt v) =
      1 / (Real.sqrt v * (1 - v)) := by
    have hmul : (1 + Real.sqrt v) * (1 - Real.sqrt v) = 1 - v := by nlinarith [hs_sq]
    rw [div_sub_div _ _ h1ps_ne h1ms_ne, hmul]
    rw [div_eq_div_iff h1mv_ne (mul_ne_zero hs_ne h1mv_ne)]
    have hcancel : (1 / (2 * Real.sqrt v)) * (2 * Real.sqrt v) = 1 :=
      one_div_mul_cancel (mul_ne_zero (by norm_num) hs_ne)
    calc ((0 + 1 / (2 * Real.sqrt v)) * (1 - Real.sqrt v) -
          (1 + Real.sqrt v) * (0 - 1 / (2 * Real.sqrt v))) * (Real.sqrt v * (1 - v))
        = (1 / (2 * Real.sqrt v) * (2 * Real.sqrt v)) * (1 - v) := by ring
      _ = 1 * (1 - v) := by rw [hcancel]
  rw [hfrac]
  have hterm2 : (1 / 2 : ℝ) * Real.sqrt v * (1 / (Real.sqrt v * (1 - v))) = 1 / (2 * (1 - v)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) h1mv_ne)]
    have hcancel : Real.sqrt v / (Real.sqrt v * (1 - v)) * (1 - v) = 1 := by
      have : Real.sqrt v * (1 - v) ≠ 0 := mul_ne_zero hs_ne h1mv_ne
      calc Real.sqrt v / (Real.sqrt v * (1 - v)) * (1 - v)
          = (Real.sqrt v * (1 - v)) / (Real.sqrt v * (1 - v)) := by ring
        _ = 1 := div_self this
    calc (1 / 2 : ℝ) * Real.sqrt v * (1 / (Real.sqrt v * (1 - v))) * (2 * (1 - v))
        = Real.sqrt v / (Real.sqrt v * (1 - v)) * (1 - v) := by ring
      _ = 1 := hcancel
  rw [hterm2]
  have hterm1 : (1 / 2 : ℝ) * (1 / (2 * Real.sqrt v)) *
      (Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v)) =
      (Real.log (1 + Real.sqrt v) - Real.log (1 - Real.sqrt v)) / (4 * Real.sqrt v) := by
    have h4s : (1 / 2 : ℝ) * (1 / (2 * Real.sqrt v)) = 1 / (4 * Real.sqrt v) := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs_ne))
        (mul_ne_zero (by norm_num) hs_ne)]
      ring
    rw [h4s]
    ring
  rw [hterm1]

/-- Monotonicity of `F_cp` on `[0, 1)`. -/
theorem F_cp_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    F_cp u ≤ F_cp v := by
  refine mono_of_hasDerivAt_nonneg huv
    ((F_cp_continuousOn hv1).mono (fun x hx => ⟨le_trans hu0 hx.1, hx.2⟩))
    (fun x hx => F_cp_hasDerivAt (lt_of_le_of_lt hu0 hx.1) (lt_trans hx.2 hv1)) ?_
  intro x hx
  have hx0 : 0 < x := lt_of_le_of_lt hu0 hx.1
  have hx1 : x < 1 := lt_trans hx.2 hv1
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs_lt : Real.sqrt x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hx0) hx1
  have hlog : 0 ≤ Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x) :=
    le_trans (by linarith) (two_mul_le_log_ratio (le_of_lt hs_pos) hs_lt)
  exact add_nonneg (div_nonneg hlog (by linarith)) (div_nonneg (by norm_num) (by linarith))

/-- Convexity of `F_cp` on `[0, 1)` (Appendix F / Section 4): finite-sum Jensen's inequality. -/
theorem F_cp_jensen_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {w x : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) :
    F_cp (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * F_cp (x i) := by
  -- Show `g(y) = F_cp'(y^2) = (log(1+y) - log(1-y))/(4y) + 1/(2(1-y^2))` is increasing on `(0, 1)`
  have hg_mono : ∀ y1 y2 : ℝ, 0 < y1 → y1 ≤ y2 → y2 < 1 →
      (Real.log (1 + y1) - Real.log (1 - y1)) / (4 * y1) + 1 / (2 * (1 - y1 * y1)) ≤
      (Real.log (1 + y2) - Real.log (1 - y2)) / (4 * y2) + 1 / (2 * (1 - y2 * y2)) := by
    intro y1 y2 hy1 h12 hy2
    let g : ℝ → ℝ := fun y => (Real.log (1 + y) - Real.log (1 - y)) / (4 * y) + 1 / (2 * (1 - y * y))
    let N : ℝ → ℝ := fun y => 2 * y * (1 + y * y) / (1 - y * y) ^ 2 - (Real.log (1 + y) - Real.log (1 - y))
    have hN_nn : ∀ y : ℝ, 0 ≤ y → y < 1 → 0 ≤ N y := by
      intro y hy0 hy1'
      let N' : ℝ → ℝ := fun z => 16 * z ^ 2 / (1 - z * z) ^ 3
      have hNd : ∀ z ∈ Set.Icc (0 : ℝ) y, HasDerivAt N (N' z) z := by
        intro z hz
        have hz0 : 0 ≤ z := hz.1
        have hz1 : z < 1 := lt_of_le_of_lt hz.2 hy1'
        have h1pz_ne : 1 + z ≠ 0 := ne_of_gt (by linarith)
        have h1mz_ne : 1 - z ≠ 0 := ne_of_gt (by linarith)
        have hden : 0 < 1 - z * z := by nlinarith
        have hden_ne : 1 - z * z ≠ 0 := ne_of_gt hden
        have hid : HasDerivAt (fun w : ℝ => w) 1 z := hasDerivAt_id z
        have hsq : HasDerivAt (fun w : ℝ => w * w) (2 * z) z :=
          hasDerivAt_eq (hid.mul hid) (by ring)
        have hnum : HasDerivAt (fun w : ℝ => 2 * w * (1 + w * w)) (2 + 6 * z * z) z := by
          have h1 : HasDerivAt (fun w : ℝ => 2 * w) 2 z := by
            simpa only [mul_one] using hid.const_mul 2
          have h2 : HasDerivAt (fun w : ℝ => 1 + w * w) (2 * z) z :=
            hasDerivAt_eq ((hasDerivAt_const z (1 : ℝ)).add hsq) (by ring)
          exact hasDerivAt_eq (h1.mul h2) (by ring)
        have h1mz2 : HasDerivAt (fun w : ℝ => 1 - w * w) (-(2 * z)) z :=
          hasDerivAt_eq ((hasDerivAt_const z (1 : ℝ)).sub hsq) (by ring)
        have hden_d : HasDerivAt (fun w : ℝ => (1 - w * w) * (1 - w * w))
            (-4 * z * (1 - z * z)) z :=
          hasDerivAt_eq (h1mz2.mul h1mz2) (by ring)
        have hq : HasDerivAt (fun w : ℝ => 2 * w * (1 + w * w) / ((1 - w * w) * (1 - w * w)))
            (((2 + 6 * z * z) * ((1 - z * z) * (1 - z * z)) -
              (2 * z * (1 + z * z)) * (-4 * z * (1 - z * z))) /
              ((1 - z * z) * (1 - z * z)) ^ 2) z :=
          hnum.div hden_d (mul_ne_zero hden_ne hden_ne)
        have hlp := ((hasDerivAt_const z (1 : ℝ)).add hid).log h1pz_ne
        have hlm := ((hasDerivAt_const z (1 : ℝ)).sub hid).log h1mz_ne
        have hq_sq : (fun w : ℝ => 2 * w * (1 + w * w) / (1 - w * w) ^ 2) =
            (fun w : ℝ => 2 * w * (1 + w * w) / ((1 - w * w) * (1 - w * w))) := by
          funext w; rw [sq]
        have hcomb := hq.sub (hlp.sub hlm)
        rw [← hq_sq] at hcomb
        refine hasDerivAt_eq hcomb ?_
        dsimp only [N', Pi.add_apply, Pi.sub_apply]
        have hlog_sub : (0 + 1) / (1 + z) - (0 - 1) / (1 - z) = 2 / (1 - z * z) := by
          rw [div_sub_div _ _ h1pz_ne h1mz_ne]
          have : (1 + z) * (1 - z) = 1 - z * z := by ring
          rw [this]; congr 1; ring
        rw [hlog_sub]
        have hden3_ne : (1 - z * z) ^ 3 ≠ 0 := pow_ne_zero 3 hden_ne
        have hden4_ne : ((1 - z * z) * (1 - z * z)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (mul_ne_zero hden_ne hden_ne)
        rw [div_sub_div _ _ hden4_ne hden_ne, div_eq_div_iff (mul_ne_zero hden4_ne hden_ne) hden3_ne]
        ring
      have hN0 : N 0 = 0 := by dsimp only [N]; norm_num [Real.log_one]
      rw [← hN0]
      refine mono_of_hasDerivAt_nonneg (f' := N') hy0 ?_ ?_ ?_
      · intro z hz; exact (hNd z hz).continuousAt.continuousWithinAt
      · intro z hz; exact hNd z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      · intro z hz
        dsimp only [N']
        have hz1 : z < 1 := lt_trans hz.2 hy1'
        have hden : 0 < 1 - z * z := by nlinarith [hz.1]
        exact div_nonneg (by positivity) (pow_nonneg (le_of_lt hden) 3)
    have hg_deriv : ∀ y ∈ Set.Icc y1 y2, HasDerivAt g (N y / (4 * y ^ 2)) y := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le hy1 hy.1
      have hy1' : y < 1 := lt_of_le_of_lt hy.2 hy2
      have h1py_ne : 1 + y ≠ 0 := ne_of_gt (by linarith)
      have h1my_ne : 1 - y ≠ 0 := ne_of_gt (by linarith)
      have hden_ne : 1 - y * y ≠ 0 := ne_of_gt (by nlinarith)
      have h4y_ne : 4 * y ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hy0)
      have hid : HasDerivAt (fun w : ℝ => w) 1 y := hasDerivAt_id y
      have hlp := ((hasDerivAt_const y (1 : ℝ)).add hid).log h1py_ne
      have hlm := ((hasDerivAt_const y (1 : ℝ)).sub hid).log h1my_ne
      have h4 : HasDerivAt (fun w : ℝ => 4 * w) 4 y := by
        simpa only [mul_one] using hid.const_mul 4
      have h1 := (hlp.sub hlm).div h4 h4y_ne
      have h2den : HasDerivAt (fun w : ℝ => 2 * (1 - w * w)) (-4 * y) y := by
        have hsq : HasDerivAt (fun w : ℝ => w * w) (2 * y) y :=
          hasDerivAt_eq (hid.mul hid) (by ring)
        have h1m : HasDerivAt (fun w : ℝ => 1 - w * w) (-(2 * y)) y :=
          hasDerivAt_eq ((hasDerivAt_const y (1 : ℝ)).sub hsq) (by ring)
        exact hasDerivAt_eq (h1m.const_mul 2) (by ring)
      have h2 := (hasDerivAt_const y (1 : ℝ)).div h2den (mul_ne_zero (by norm_num) hden_ne)
      have hcomb := h1.add h2
      refine hasDerivAt_eq hcomb ?_
      dsimp only [N]
      change (((0 + 1) / (1 + y) - (0 - 1) / (1 - y)) * (4 * y) -
          (Real.log (1 + y) - Real.log (1 - y)) * 4) / (4 * y) ^ 2 +
          (0 * (2 * (1 - y * y)) - 1 * (-4 * y)) / (2 * (1 - y * y)) ^ 2 =
          (2 * y * (1 + y * y) / (1 - y * y) ^ 2 - (Real.log (1 + y) - Real.log (1 - y))) / (4 * y ^ 2)
      have hlog_sub : (0 + 1) / (1 + y) - (0 - 1) / (1 - y) = 2 / (1 - y * y) := by
        rw [div_sub_div _ _ h1py_ne h1my_ne]
        have : (1 + y) * (1 - y) = 1 - y * y := by ring
        rw [this]; congr 1; ring
      rw [hlog_sub]
      have h4y2_ne : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt hy0))
      have hden2_ne : (1 - y * y) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
      have h2d2_ne : (2 * (1 - y * y)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hden_ne)
      have h4y_sq_ne : (4 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h4y_ne
      have hpart1 : (2 / (1 - y * y) * (4 * y) - (Real.log (1 + y) - Real.log (1 - y)) * 4) / (4 * y) ^ 2 =
          2 / (4 * y * (1 - y * y)) - (Real.log (1 + y) - Real.log (1 - y)) / (4 * y ^ 2) := by
        rw [div_sub_div _ _ (mul_ne_zero h4y_ne hden_ne) h4y2_ne]
        rw [div_eq_div_iff h4y_sq_ne (mul_ne_zero (mul_ne_zero h4y_ne hden_ne) h4y2_ne)]
        have hc : 2 / (1 - y * y) * (1 - y * y) = 2 := div_mul_cancel₀ 2 hden_ne
        calc (2 / (1 - y * y) * (4 * y) - (Real.log (1 + y) - Real.log (1 - y)) * 4) *
              (4 * y * (1 - y * y) * (4 * y ^ 2))
            = (2 / (1 - y * y) * (1 - y * y)) * (64 * y ^ 4) -
              (Real.log (1 + y) - Real.log (1 - y)) * (64 * y ^ 3 * (1 - y * y)) := by ring
          _ = 2 * (64 * y ^ 4) - (Real.log (1 + y) - Real.log (1 - y)) * (64 * y ^ 3 * (1 - y * y)) := by
                rw [hc]
          _ = (2 * (4 * y ^ 2) - 4 * y * (1 - y * y) * (Real.log (1 + y) - Real.log (1 - y))) *
              (4 * y) ^ 2 := by ring
      have hpart2 : 2 / (4 * y * (1 - y * y)) + (0 * (2 * (1 - y * y)) - 1 * (-4 * y)) / (2 * (1 - y * y)) ^ 2 =
          2 * y * (1 + y * y) / (1 - y * y) ^ 2 / (4 * y ^ 2) := by
        rw [div_add_div _ _ (mul_ne_zero h4y_ne hden_ne) h2d2_ne, div_div]
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h4y_ne hden_ne) h2d2_ne) (mul_ne_zero hden2_ne h4y2_ne)]
        ring
      have hsub : (2 * y * (1 + y * y) / (1 - y * y) ^ 2 - (Real.log (1 + y) - Real.log (1 - y))) /
          (4 * y ^ 2) =
          2 * y * (1 + y * y) / (1 - y * y) ^ 2 / (4 * y ^ 2) -
          (Real.log (1 + y) - Real.log (1 - y)) / (4 * y ^ 2) := sub_div _ _ _
      rw [hpart1, hsub]
      linarith
    refine mono_of_hasDerivAt_nonneg (f := g) (f' := fun y => N y / (4 * y ^ 2)) h12 ?_ ?_ ?_
    · intro y hy; exact (hg_deriv y hy).continuousAt.continuousWithinAt
    · intro y hy; exact hg_deriv y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    · intro y hy
      exact div_nonneg (hN_nn y (le_of_lt (lt_trans hy1 hy.1)) (lt_trans hy.2 hy2)) (by positivity)
  have hpair : ∀ a b t : ℝ, (0 ≤ a ∧ a < 1) → (0 ≤ b ∧ b < 1) → 0 ≤ t → t ≤ 1 →
      F_cp ((1 - t) * a + t * b) ≤ (1 - t) * F_cp a + t * F_cp b := by
    intro a b t ha hb ht0 ht1
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine convex_pair_of_hasDerivAt_mono hab ht0 ht1
        ((F_cp_continuousOn hb.2).mono (fun z hz => ⟨le_trans ha.1 hz.1, hz.2⟩))
        (fun z hz => F_cp_hasDerivAt (lt_of_le_of_lt ha.1 hz.1) (lt_trans hz.2 hb.2)) ?_
      intro u hu v hv huv
      have hu0 : 0 < u := lt_of_le_of_lt ha.1 hu.1
      have hv1 : v < 1 := lt_trans hv.2 hb.2
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have hsv : Real.sqrt v < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt (lt_of_lt_of_le hu0 huv)) hv1
      have h1 := hg_mono (Real.sqrt u) (Real.sqrt v) hsu (Real.sqrt_le_sqrt huv) hsv
      rw [Real.mul_self_sqrt (le_of_lt hu0), Real.mul_self_sqrt (le_of_lt (lt_of_lt_of_le hu0 huv))] at h1
      exact h1
    · have : (1 - t) * a + t * a = a := by ring
      rw [this]; linarith
    · have h1 := convex_pair_of_hasDerivAt_mono hba (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
        ((F_cp_continuousOn ha.2).mono (fun z hz => ⟨le_trans hb.1 hz.1, hz.2⟩))
        (fun z hz => F_cp_hasDerivAt (lt_of_le_of_lt hb.1 hz.1) (lt_trans hz.2 ha.2)) ?_
      · have heq1 : (1 - (1 - t)) * b + (1 - t) * a = (1 - t) * a + t * b := by ring
        have heq2 : (1 - (1 - t)) * F_cp b + (1 - t) * F_cp a = (1 - t) * F_cp a + t * F_cp b := by ring
        rw [heq1, heq2] at h1
        exact h1
      · intro u hu v hv huv
        have hu0 : 0 < u := lt_of_le_of_lt hb.1 hu.1
        have hv1 : v < 1 := lt_trans hv.2 ha.2
        have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have hsv : Real.sqrt v < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt (lt_of_lt_of_le hu0 huv)) hv1
        have h2 := hg_mono (Real.sqrt u) (Real.sqrt v) hsu (Real.sqrt_le_sqrt huv) hsv
        rw [Real.mul_self_sqrt (le_of_lt hu0), Real.mul_self_sqrt (le_of_lt (lt_of_lt_of_le hu0 huv))] at h2
        exact h2
  have hP_conv : ∀ a b t : ℝ, (0 ≤ a ∧ a < 1) → (0 ≤ b ∧ b < 1) → 0 ≤ t → t ≤ 1 →
      0 ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b < 1 := fun a b t ha hb ht0 ht1 =>
    ⟨by nlinarith [ha.1, hb.1], by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith [ha.2]
      · nlinarith [ha.2, hb.2]⟩
  exact (jensen_finset_sum hP_conv hpair s hw_nn hw_sum (fun i hi => ⟨hx0 i hi, hx1 i hi⟩)).2

/-- Convexity of `h_aff(u) = F_cp(1 - u^2)` on `(0, 1]` (Appendix F): finite-sum Jensen's
inequality. -/
theorem h_aff_jensen_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {w x : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hx0 : ∀ i ∈ s, 0 < x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    h_aff (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * h_aff (x i) := by
  have hh_cont : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → ContinuousOn h_aff (Set.Icc a b) := by
    intro a b ha _ hb
    intro u hu
    have hF := F_cp_continuousOn (b := 1 - a ^ 2) (by nlinarith)
    have hcomp : ContinuousOn (fun y => F_cp (1 - y ^ 2)) (Set.Icc a b) :=
      hF.comp (continuousOn_const.sub (continuousOn_id.pow 2))
        (fun y hy => ⟨by nlinarith [hy.1, hy.2, ha, hb], by nlinarith [hy.1, ha]⟩)
    exact hcomp u hu
  have hh_deriv : ∀ u : ℝ, 0 < u → u < 1 →
      HasDerivAt h_aff
        (-u * (Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log (1 - Real.sqrt (1 - u ^ 2))) /
          (2 * Real.sqrt (1 - u ^ 2)) - 1 / u) u := by
    intro u hu0 hu1
    have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
    have h1mu2_lt1 : 1 - u ^ 2 < 1 := by nlinarith
    have hf := F_cp_hasDerivAt h1mu2_pos h1mu2_lt1
    have hg : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * u) u := by
      have hid : HasDerivAt (fun y : ℝ => y) 1 u := hasDerivAt_id u
      have hsq : HasDerivAt (fun y : ℝ => y * y) (2 * u) u :=
        hasDerivAt_eq (hid.mul hid) (by ring)
      have h1 : (fun y : ℝ => 1 - y ^ 2) = (fun y : ℝ => 1 - y * y) := by
        funext y; rw [sq]
      rw [h1]
      exact hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).sub hsq) (by ring)
    have hcomp := hf.comp u hg
    refine hasDerivAt_eq hcomp ?_
    have hu_ne : u ≠ 0 := ne_of_gt hu0
    have hs_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mu2_pos)
    have hden : 1 - (1 - u ^ 2) = u ^ 2 := by ring
    rw [hden]
    have hterm2 : 1 / (2 * u ^ 2) * (-2 * u) = -(1 / u) := by
      rw [eq_neg_iff_add_eq_zero]
      have : 1 / (2 * u ^ 2) * (-2 * u) + 1 / u = (u * (-2 + 2)) / (2 * u ^ 2) := by
        rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne))]
        have h1 : 1 / (2 * u ^ 2) * (2 * u ^ 2) = 1 :=
          one_div_mul_cancel (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne))
        have h2 : 1 / u * u = 1 := one_div_mul_cancel hu_ne
        calc (1 / (2 * u ^ 2) * (-2 * u) + 1 / u) * (2 * u ^ 2)
            = (1 / (2 * u ^ 2) * (2 * u ^ 2)) * (-2 * u) + (1 / u * u) * (2 * u) := by ring
          _ = 1 * (-2 * u) + 1 * (2 * u) := by rw [h1, h2]
          _ = u * (-2 + 2) := by ring
      rw [this]; ring
    have hterm1 :
        (Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log (1 - Real.sqrt (1 - u ^ 2))) /
          (4 * Real.sqrt (1 - u ^ 2)) * (-2 * u) =
        -u * (Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log (1 - Real.sqrt (1 - u ^ 2))) /
          (2 * Real.sqrt (1 - u ^ 2)) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hs_ne)
        (mul_ne_zero (by norm_num) hs_ne)]
      ring
    rw [add_mul, hterm1, hterm2]
    ring
  -- Show `h_aff'` is increasing on `(0, 1)` (equivalently `φ(θ) = -(√(1-θ^2)/(2θ)) log(...) - 1/√(1-θ^2)` is decreasing in `θ ∈ (0, 1)`)
  have hh_deriv_mono : ∀ u1 u2 : ℝ, 0 < u1 → u1 ≤ u2 → u2 < 1 →
      -u1 * (Real.log (1 + Real.sqrt (1 - u1 ^ 2)) - Real.log (1 - Real.sqrt (1 - u1 ^ 2))) /
        (2 * Real.sqrt (1 - u1 ^ 2)) - 1 / u1 ≤
      -u2 * (Real.log (1 + Real.sqrt (1 - u2 ^ 2)) - Real.log (1 - Real.sqrt (1 - u2 ^ 2))) /
        (2 * Real.sqrt (1 - u2 ^ 2)) - 1 / u2 := by
    intro u1 u2 hu1 h12 hu2
    -- Auxiliary inequality `M(θ) = θ/(1-θ^2) - (1/2)(log(1+θ) - log(1-θ)) ≥ 0` on `[0, 1)`
    have hM_nn : ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        0 ≤ θ / (1 - θ * θ) - (1 / 2 : ℝ) * (Real.log (1 + θ) - Real.log (1 - θ)) := by
      intro θ hθ0 hθ1
      let M : ℝ → ℝ := fun z => z / (1 - z * z) - (1 / 2 : ℝ) * (Real.log (1 + z) - Real.log (1 - z))
      let M' : ℝ → ℝ := fun z => 2 * z ^ 2 / (1 - z * z) ^ 2
      have hMd : ∀ z ∈ Set.Icc (0 : ℝ) θ, HasDerivAt M (M' z) z := by
        intro z hz
        have hz0 : 0 ≤ z := hz.1
        have hz1 : z < 1 := lt_of_le_of_lt hz.2 hθ1
        have h1pz_ne : 1 + z ≠ 0 := ne_of_gt (by linarith)
        have h1mz_ne : 1 - z ≠ 0 := ne_of_gt (by linarith)
        have hden_ne : 1 - z * z ≠ 0 := ne_of_gt (by nlinarith)
        have hid : HasDerivAt (fun w : ℝ => w) 1 z := hasDerivAt_id z
        have h1mz2 : HasDerivAt (fun w : ℝ => 1 - w * w) (-(2 * z)) z :=
          hasDerivAt_eq ((hasDerivAt_const z (1 : ℝ)).sub (hid.mul hid)) (by ring)
        have hq := hid.div h1mz2 hden_ne
        have hlp := ((hasDerivAt_const z (1 : ℝ)).add hid).log h1pz_ne
        have hlm := ((hasDerivAt_const z (1 : ℝ)).sub hid).log h1mz_ne
        have hcomb := hq.sub ((hlp.sub hlm).const_mul (1 / 2 : ℝ))
        refine hasDerivAt_eq hcomb ?_
        dsimp only [M', Pi.add_apply, Pi.sub_apply]
        have hlog_sub : (0 + 1) / (1 + z) - (0 - 1) / (1 - z) = 2 / (1 - z * z) := by
          rw [div_sub_div _ _ h1pz_ne h1mz_ne]
          have : (1 + z) * (1 - z) = 1 - z * z := by ring
          rw [this]; congr 1; ring
        rw [hlog_sub]
        have hden2_ne : (1 - z * z) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
        have h1 : (1 / 2 : ℝ) * (2 / (1 - z * z)) = 1 / (1 - z * z) := by ring
        rw [h1, div_sub_div _ _ hden2_ne hden_ne, div_eq_div_iff (mul_ne_zero hden2_ne hden_ne) hden2_ne]
        ring
      have hM0 : M 0 = 0 := by dsimp only [M]; norm_num [Real.log_one]
      rw [← hM0]
      refine mono_of_hasDerivAt_nonneg (f' := M') hθ0 ?_ ?_ ?_
      · intro z hz; exact (hMd z hz).continuousAt.continuousWithinAt
      · intro z hz; exact hMd z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      · intro z _; dsimp only [M']; positivity
    -- Differentiate `h'` directly on `[u1, u2] ⊂ (0, 1)`
    let h' : ℝ → ℝ := fun u =>
      -u * (Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log (1 - Real.sqrt (1 - u ^ 2))) /
        (2 * Real.sqrt (1 - u ^ 2)) - 1 / u
    let h'' : ℝ → ℝ := fun u =>
      (Real.sqrt (1 - u ^ 2) / (1 - (1 - u ^ 2)) -
        (1 / 2 : ℝ) * (Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log (1 - Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 3
    have hh'_deriv : ∀ u ∈ Set.Icc u1 u2, HasDerivAt h' (h'' u) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hu1 hu.1
      have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu2
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
      set θ := Real.sqrt (1 - u ^ 2)
      have hθ_pos : 0 < θ := Real.sqrt_pos.mpr h1mu2_pos
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
      have hθ_lt : θ < 1 := by
        show Real.sqrt (1 - u ^ 2) < 1
        exact lt_of_lt_of_eq (Real.sqrt_lt_sqrt (le_of_lt h1mu2_pos) (by nlinarith [sq_pos_of_pos hu0]))
          Real.sqrt_one
      have hθ_sq : θ ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1mu2_pos)
      have h1pθ_ne : 1 + θ ≠ 0 := ne_of_gt (by linarith)
      have h1mθ_ne : 1 - θ ≠ 0 := ne_of_gt (by linarith)
      have hid : HasDerivAt (fun y : ℝ => y) 1 u := hasDerivAt_id u
      have hθ_d : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-u / θ) u := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * u) u := by
          have : (fun y : ℝ => 1 - y ^ 2) = (fun y : ℝ => 1 - y * y) := by funext y; rw [sq]
          rw [this]
          exact hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).sub (hid.mul hid)) (by ring)
        have h2 := h1.sqrt (ne_of_gt h1mu2_pos)
        refine hasDerivAt_eq h2 ?_
        change (-2 * u) / (2 * θ) = -u / θ
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hθ_ne) hθ_ne]
        ring
      have hlog_d : HasDerivAt
          (fun y : ℝ => Real.log (1 + Real.sqrt (1 - y ^ 2)) - Real.log (1 - Real.sqrt (1 - y ^ 2)))
          (-2 / (u * θ)) u := by
        have hlp := ((hasDerivAt_const u (1 : ℝ)).add hθ_d).log h1pθ_ne
        have hlm := ((hasDerivAt_const u (1 : ℝ)).sub hθ_d).log h1mθ_ne
        refine hasDerivAt_eq (hlp.sub hlm) ?_
        change (0 + -u / θ) / (1 + θ) - (0 - -u / θ) / (1 - θ) = -2 / (u * θ)
        rw [div_sub_div _ _ h1pθ_ne h1mθ_ne]
        have hmul : (1 + θ) * (1 - θ) = u ^ 2 := by nlinarith [hθ_sq]
        rw [hmul, div_eq_div_iff (pow_ne_zero 2 hu_ne) (mul_ne_zero hu_ne hθ_ne)]
        have hcancel : (-u / θ) * θ = -u := div_mul_cancel₀ (-u) hθ_ne
        calc ((0 + -u / θ) * (1 - θ) - (1 + θ) * (0 - -u / θ)) * (u * θ)
            = 2 * ((-u / θ) * θ) * u := by ring
          _ = 2 * (-u) * u := by rw [hcancel]
          _ = -2 * u ^ 2 := by ring
      have hfrac_d : HasDerivAt (fun y : ℝ => -y / (2 * Real.sqrt (1 - y ^ 2)))
          (-1 / (2 * θ ^ 3)) u := by
        have hnum := hid.neg
        have hden := hθ_d.const_mul (2 : ℝ)
        have hq := hnum.div hden (mul_ne_zero (by norm_num) hθ_ne)
        refine hasDerivAt_eq hq ?_
        change (-1 * (2 * θ) - -u * (2 * (-u / θ))) / (2 * θ) ^ 2 = -1 / (2 * θ ^ 3)
        rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hθ_ne))
          (mul_ne_zero (by norm_num) (pow_ne_zero 3 hθ_ne))]
        have hcancel : (-u / θ) * θ = -u := div_mul_cancel₀ (-u) hθ_ne
        calc (-1 * (2 * θ) - -u * (2 * (-u / θ))) * (2 * θ ^ 3)
            = -4 * θ ^ 4 + 4 * u * ((-u / θ) * θ) * θ ^ 2 := by ring
          _ = -4 * θ ^ 4 + 4 * u * (-u) * θ ^ 2 := by rw [hcancel]
          _ = -4 * (θ ^ 2 + u ^ 2) * θ ^ 2 := by ring
          _ = -4 * 1 * θ ^ 2 := by rw [show θ ^ 2 + u ^ 2 = 1 by linarith]
          _ = -1 * (2 * θ) ^ 2 := by ring
      have hinv_d : HasDerivAt (fun y : ℝ => 1 / y) (-1 / u ^ 2) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).div hid hu_ne
        exact hasDerivAt_eq h (by ring)
      have hprod := hfrac_d.mul hlog_d
      have hrew : h' = fun y : ℝ =>
          (-y / (2 * Real.sqrt (1 - y ^ 2))) *
            (Real.log (1 + Real.sqrt (1 - y ^ 2)) - Real.log (1 - Real.sqrt (1 - y ^ 2))) - 1 / y := by
        funext y; dsimp only [h']; ring
      rw [hrew]
      refine hasDerivAt_eq (hprod.sub hinv_d) ?_
      dsimp only [h'']
      change (-1 / (2 * θ ^ 3)) * (Real.log (1 + θ) - Real.log (1 - θ)) +
          (-u / (2 * θ)) * (-2 / (u * θ)) - (-1 / u ^ 2) =
          (θ / (1 - (1 - u ^ 2)) - (1 / 2 : ℝ) * (Real.log (1 + θ) - Real.log (1 - θ))) / θ ^ 3
      have hterm_u : (-u / (2 * θ)) * (-2 / (u * θ)) - (-1 / u ^ 2) = 1 / (u ^ 2 * θ ^ 2) := by
        have h1 : (-u / (2 * θ)) * (-2 / (u * θ)) = 1 / θ ^ 2 := by
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hθ_ne)
            (mul_ne_zero hu_ne hθ_ne)) (pow_ne_zero 2 hθ_ne)]
          ring
        rw [h1, neg_div, sub_neg_eq_add, div_add_div _ _ (pow_ne_zero 2 hθ_ne) (pow_ne_zero 2 hu_ne)]
        rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hθ_ne) (pow_ne_zero 2 hu_ne))
          (mul_ne_zero (pow_ne_zero 2 hu_ne) (pow_ne_zero 2 hθ_ne))]
        have hsum : u ^ 2 + θ ^ 2 = 1 := by linarith [hθ_sq]
        calc (1 * u ^ 2 + θ ^ 2 * 1) * (u ^ 2 * θ ^ 2)
            = (u ^ 2 + θ ^ 2) * (u ^ 2 * θ ^ 2) := by ring
          _ = 1 * (u ^ 2 * θ ^ 2) := by rw [hsum]
          _ = 1 * (θ ^ 2 * u ^ 2) := by ring
      have hRHS_split : (θ / (1 - (1 - u ^ 2)) -
            (1 / 2 : ℝ) * (Real.log (1 + θ) - Real.log (1 - θ))) / θ ^ 3 =
          1 / (u ^ 2 * θ ^ 2) - (1 / (2 * θ ^ 3)) * (Real.log (1 + θ) - Real.log (1 - θ)) := by
        rw [sub_div]
        have h1 : θ / (1 - (1 - u ^ 2)) / θ ^ 3 = 1 / (u ^ 2 * θ ^ 2) := by
          rw [show 1 - (1 - u ^ 2) = u ^ 2 by ring, div_div]
          rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hu_ne) (pow_ne_zero 3 hθ_ne))
            (mul_ne_zero (pow_ne_zero 2 hu_ne) (pow_ne_zero 2 hθ_ne))]
          ring
        rw [h1, mul_div_right_comm, div_div]
      rw [hRHS_split, neg_div]
      linarith [hterm_u]
    refine mono_of_hasDerivAt_nonneg (f := h') (f' := h'') h12 ?_ ?_ ?_
    · intro u hu; exact (hh'_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu; exact hh'_deriv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    · intro u hu
      dsimp only [h'']
      have hu0 : 0 < u := lt_trans hu1 hu.1
      have hu1' : u < 1 := lt_trans hu.2 hu2
      have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
      set θ := Real.sqrt (1 - u ^ 2)
      have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
      have hθ_lt : θ < 1 := by
        dsimp only [θ]
        calc Real.sqrt (1 - u ^ 2) < Real.sqrt 1 :=
              Real.sqrt_lt_sqrt (le_of_lt h1mu2_pos) (by nlinarith)
          _ = 1 := Real.sqrt_one
      have hθ_sq : θ * θ = 1 - u ^ 2 := Real.mul_self_sqrt (le_of_lt h1mu2_pos)
      have hM := hM_nn θ hθ_nn hθ_lt
      rw [hθ_sq] at hM
      exact div_nonneg hM (pow_nonneg hθ_nn 3)
  have hpair : ∀ a b t : ℝ, (0 < a ∧ a ≤ 1) → (0 < b ∧ b ≤ 1) → 0 ≤ t → t ≤ 1 →
      h_aff ((1 - t) * a + t * b) ≤ (1 - t) * h_aff a + t * h_aff b := by
    intro a b t ha hb ht0 ht1
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact convex_pair_of_hasDerivAt_mono hab ht0 ht1
        (hh_cont a b ha.1 (le_of_lt hab) hb.2)
        (fun u hu => hh_deriv u (lt_trans ha.1 hu.1) (lt_of_lt_of_le hu.2 hb.2))
        (fun u hu v hv huv => hh_deriv_mono u v (lt_trans ha.1 hu.1) huv (lt_of_lt_of_le hv.2 hb.2))
    · have : (1 - t) * a + t * a = a := by ring
      rw [this]; linarith
    · have h1 := convex_pair_of_hasDerivAt_mono hba (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
        (hh_cont b a hb.1 (le_of_lt hba) ha.2)
        (fun u hu => hh_deriv u (lt_trans hb.1 hu.1) (lt_of_lt_of_le hu.2 ha.2))
        (fun u hu v hv huv => hh_deriv_mono u v (lt_trans hb.1 hu.1) huv (lt_of_lt_of_le hv.2 ha.2))
      have heq1 : (1 - (1 - t)) * b + (1 - t) * a = (1 - t) * a + t * b := by ring
      have heq2 : (1 - (1 - t)) * h_aff b + (1 - t) * h_aff a = (1 - t) * h_aff a + t * h_aff b := by ring
      rw [heq1, heq2] at h1
      exact h1
  have hP_conv : ∀ a b t : ℝ, (0 < a ∧ a ≤ 1) → (0 < b ∧ b ≤ 1) → 0 ≤ t → t ≤ 1 →
      0 < (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ 1 := fun a b t ha hb ht0 ht1 => by
    refine ⟨?_, by nlinarith [ha.2, hb.2]⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact ha.1
    · nlinarith [ha.1, hb.1]
  exact (jensen_finset_sum hP_conv hpair s hw_nn hw_sum (fun i hi => ⟨hx0 i hi, hx1 i hi⟩)).2

/-- Symmetrized Kullback--Leibler (Jeffreys) divergence `J(p, q) = ∑_i (p_i - q_i) log(p_i / q_i)`. -/
noncomputable def jeffreysDiv {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (p i - q i) * Real.log (p i / q i)

/-- Bhattacharyya / Hellinger affinity `H(p, q) = ∑_i √(p_i q_i)`. -/
noncomputable def hellingerAffinity {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Real.sqrt (p i * q i)

/-- **Elementary affinity / Jeffreys divergence inequality (Appendix F, eq. `eq:Jeffreys`):**
For any strictly positive probability distributions `p, q` on `Fin m`:
`4 F_cp(1 - H(p, q)^2) ≤ J(p, q)`. -/
theorem jeffreys_ge_four_F_affinity {m : ℕ} {p q : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hp_sum : ∑ i : Fin m, p i = 1) (hq_sum : ∑ i : Fin m, q i = 1) :
    4 * F_cp (1 - hellingerAffinity p q ^ 2) ≤ jeffreysDiv p q := by
  let r : Fin m → ℝ := fun i => (p i + q i) / 2
  let u : Fin m → ℝ := fun i => 2 * Real.sqrt (p i * q i) / (p i + q i)
  have hr_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ r i := fun i _ => by
    dsimp only [r]; linarith [hp_pos i, hq_pos i]
  have hr_sum : ∑ i : Fin m, r i = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp_sum, hq_sum]
    norm_num
  have hu_pos : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < u i := fun i _ =>
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (hp_pos i) (hq_pos i))))
      (by linarith [hp_pos i, hq_pos i])
  have hu_le1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), u i ≤ 1 := fun i _ => by
    dsimp only [u]
    rw [div_le_one (by linarith [hp_pos i, hq_pos i])]
    have hsq : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
        p i + q i - 2 * Real.sqrt (p i * q i) := by
      rw [sub_sq, Real.sq_sqrt (le_of_lt (hp_pos i)), Real.sq_sqrt (le_of_lt (hq_pos i)),
        mul_assoc, ← Real.sqrt_mul (le_of_lt (hp_pos i))]
      ring
    linarith
  have havg : ∑ i : Fin m, r i * u i = hellingerAffinity p q := by
    unfold hellingerAffinity
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [r, u]
    have hden : p i + q i ≠ 0 := ne_of_gt (by linarith [hp_pos i, hq_pos i])
    calc (p i + q i) / 2 * (2 * Real.sqrt (p i * q i) / (p i + q i))
        = ((p i + q i) / (p i + q i)) * Real.sqrt (p i * q i) := by ring
      _ = 1 * Real.sqrt (p i * q i) := by rw [div_self hden]
      _ = Real.sqrt (p i * q i) := one_mul _
  have hterm : ∀ i : Fin m, 4 * (r i * h_aff (u i)) = (p i - q i) * Real.log (p i / q i) := by
    intro i
    dsimp only [r, u, h_aff]
    unfold F_cp
    have hpq_pos : 0 < p i + q i := by linarith [hp_pos i, hq_pos i]
    have hpq_ne : p i + q i ≠ 0 := ne_of_gt hpq_pos
    have h1mu2 : 1 - (2 * Real.sqrt (p i * q i) / (p i + q i)) ^ 2 =
        (|p i - q i| / (p i + q i)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt (mul_pos (hp_pos i) (hq_pos i))), sq_abs]
      rw [one_sub_div (pow_ne_zero 2 hpq_ne)]
      congr 1; ring
    have hsqrt_eq : Real.sqrt (1 - (2 * Real.sqrt (p i * q i) / (p i + q i)) ^ 2) =
        |p i - q i| / (p i + q i) := by
      rw [h1mu2, Real.sqrt_sq (div_nonneg (abs_nonneg _) (le_of_lt hpq_pos))]
    rw [hsqrt_eq]
    rcases le_total (q i) (p i) with hqp | hpq
    · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
      have h1p : 1 + (p i - q i) / (p i + q i) = 2 * p i / (p i + q i) := by
        rw [one_add_div hpq_ne]; congr 1; ring
      have h1m : 1 - (p i - q i) / (p i + q i) = 2 * q i / (p i + q i) := by
        rw [one_sub_div hpq_ne]; congr 1; ring
      rw [h1p, h1m]
      have hlog : Real.log (2 * p i / (p i + q i)) - Real.log (2 * q i / (p i + q i)) =
          Real.log (p i / q i) := by
        rw [← Real.log_div (ne_of_gt (div_pos (by linarith [hp_pos i]) hpq_pos))
          (ne_of_gt (div_pos (by linarith [hq_pos i]) hpq_pos))]
        congr 1
        rw [div_eq_div_iff (ne_of_gt (div_pos (by linarith [hq_pos i]) hpq_pos)) (ne_of_gt (hq_pos i))]
        ring
      rw [hlog]
      have hcancel : (p i + q i) * ((p i - q i) / (p i + q i)) = p i - q i :=
        mul_div_cancel₀ _ hpq_ne
      calc 4 * ((p i + q i) / 2 * ((1 / 2 : ℝ) * ((p i - q i) / (p i + q i)) * Real.log (p i / q i)))
          = ((p i + q i) * ((p i - q i) / (p i + q i))) * Real.log (p i / q i) := by ring
        _ = (p i - q i) * Real.log (p i / q i) := by rw [hcancel]
    · rw [abs_of_nonpos (sub_nonpos.mpr hpq)]
      have h1p : 1 + -(p i - q i) / (p i + q i) = 2 * q i / (p i + q i) := by
        rw [one_add_div hpq_ne]; congr 1; ring
      have h1m : 1 - -(p i - q i) / (p i + q i) = 2 * p i / (p i + q i) := by
        rw [one_sub_div hpq_ne]; congr 1; ring
      rw [h1p, h1m]
      have hlog : Real.log (2 * q i / (p i + q i)) - Real.log (2 * p i / (p i + q i)) =
          -Real.log (p i / q i) := by
        rw [← Real.log_div (ne_of_gt (div_pos (by linarith [hq_pos i]) hpq_pos))
          (ne_of_gt (div_pos (by linarith [hp_pos i]) hpq_pos)),
          ← Real.log_inv]
        congr 1
        rw [inv_div, div_eq_div_iff (ne_of_gt (div_pos (by linarith [hp_pos i]) hpq_pos)) (ne_of_gt (hp_pos i))]
        ring
      rw [hlog]
      have hcancel : (p i + q i) * (-(p i - q i) / (p i + q i)) = -(p i - q i) :=
        mul_div_cancel₀ _ hpq_ne
      calc 4 * ((p i + q i) / 2 * ((1 / 2 : ℝ) * (-(p i - q i) / (p i + q i)) * -Real.log (p i / q i)))
          = -((p i + q i) * (-(p i - q i) / (p i + q i))) * Real.log (p i / q i) := by ring
        _ = -(-(p i - q i)) * Real.log (p i / q i) := by rw [hcancel]
        _ = (p i - q i) * Real.log (p i / q i) := by ring
  have hjensen := h_aff_jensen_sum Finset.univ hr_nn hr_sum hu_pos hu_le1
  rw [havg] at hjensen
  have hsum : 4 * ∑ i : Fin m, r i * h_aff (u i) = jeffreysDiv p q := by
    unfold jeffreysDiv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  change F_cp (1 - hellingerAffinity p q ^ 2) ≤ ∑ i : Fin m, r i * h_aff (u i) at hjensen
  linarith

/-- Sharpness of `eq:Jeffreys` on the binary pair `p = ((1+r)/2, (1-r)/2)`, `q = ((1-r)/2, (1+r)/2)`
(Appendix F). -/
theorem jeffreys_affinity_sharp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let p : Fin 2 → ℝ := fun i => match i with | 0 => (1 + r) / 2 | 1 => (1 - r) / 2
    let q : Fin 2 → ℝ := fun i => match i with | 0 => (1 - r) / 2 | 1 => (1 + r) / 2
    1 - hellingerAffinity p q ^ 2 = r ^ 2 ∧
    jeffreysDiv p q = 4 * F_cp (1 - hellingerAffinity p q ^ 2) := by
  intro p q
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have hH : hellingerAffinity p q = Real.sqrt (1 - r ^ 2) := by
    unfold hellingerAffinity
    rw [sum_fin2]
    dsimp only [p, q]
    have h1 : (1 + r) / 2 * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by ring
    have h2 : (1 - r) / 2 * ((1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
    rw [h1, h2, Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have h1mH2 : 1 - hellingerAffinity p q ^ 2 = r ^ 2 := by
    rw [hH, Real.sq_sqrt (by nlinarith)]
    ring
  refine ⟨h1mH2, ?_⟩
  rw [h1mH2]
  unfold jeffreysDiv F_cp
  rw [sum_fin2, Real.sqrt_sq hr0]
  dsimp only [p, q]
  have hdiv1 : (1 + r) / 2 / ((1 - r) / 2) = (1 + r) / (1 - r) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt h1mr)]; ring
  have hdiv2 : (1 - r) / 2 / ((1 + r) / 2) = (1 - r) / (1 + r) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt h1pr)]; ring
  rw [hdiv1, hdiv2, Real.log_div (ne_of_gt h1pr) (ne_of_gt h1mr),
    Real.log_div (ne_of_gt h1mr) (ne_of_gt h1pr)]
  ring

end NonlinearFAndAffinity

section Theorem41Chain

/-- **Theorem 4.1 (Algebraic core of the finite-window dissipation witness,
eqs. `eq:gram`--`eq:chain` and `eq:main`--`eq:dualbound`):**
Given finite midpoint weights `π` and positive conditional past/future classifier laws `a_x, b_x`,
let `M = ∑_x π_x a_x b_x^T` and `S = (M + M^T)/2`. Then:
1. The AM-GM Gram matrix `G = ∑_x π_x z_x z_x^T` (`z_{xi} = √(a_{xi} b_{xi})`) is completely
   positive, satisfies `0 ≤ G ≤ S`, `G_{ii} = S_{ii}`, and gives `Δ_cp(S) ≤ δ := ∑_x π_x (1 - H_x^2) < 1`.
2. `4 F_cp(Δ_cp(S)) ≤ 4 F_cp(δ) ≤ ∑_x π_x J(a_x, b_x)`.
3. For any copositive witness `W ≥ -1`, `v_W = max(0, -⟨W, M⟩)` satisfies `0 ≤ v_W ≤ Δ_cp(S) < 1`
   and `4 v_W ≤ 4 F_cp(v_W) ≤ 4 F_cp(Δ_cp(S)) ≤ ∑_x π_x J(a_x, b_x)`.
4. At equilibrium (`a_x = b_x`), `M` is completely positive and `Δ_cp(S) = 0`. -/
theorem dissipation_witness_chain {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {π : Ω → ℝ} {a b : Ω → Fin m → ℝ}
    (hπ_nn : ∀ x, 0 ≤ π x) (hπ_sum : ∑ x : Ω, π x = 1)
    (ha_pos : ∀ x i, 0 < a x i) (hb_pos : ∀ x i, 0 < b x i)
    (ha_sum : ∀ x, ∑ i : Fin m, a x i = 1) (hb_sum : ∀ x, ∑ i : Fin m, b x i = 1) :
    let M : Fin m → Fin m → ℝ := fun i j => ∑ x : Ω, π x * a x i * b x j
    let S : Fin m → Fin m → ℝ := fun i j => (M i j + M j i) / 2
    let δ : ℝ := ∑ x : Ω, π x * (1 - hellingerAffinity (a x) (b x) ^ 2)
    0 ≤ deletionDeficit S ∧
    deletionDeficit S ≤ δ ∧
    δ < 1 ∧
    4 * F_cp (deletionDeficit S) ≤ 4 * F_cp δ ∧
    4 * F_cp δ ≤ ∑ x : Ω, π x * jeffreysDiv (a x) (b x) ∧
    (∀ W : Fin m → Fin m → ℝ, IsCopositive W → (∀ i j, -1 ≤ W i j) →
      let vW := max 0 (-matInner W M)
      0 ≤ vW ∧ vW ≤ deletionDeficit S ∧
      4 * vW ≤ 4 * F_cp vW ∧ 4 * F_cp vW ≤ ∑ x : Ω, π x * jeffreysDiv (a x) (b x)) ∧
    ((∀ x i, a x i = b x i) → IsCompletelyPositive M ∧ deletionDeficit S = 0) := by
  intro M S δ
  have hM_nn : IsEntrywiseNonneg M := fun i j =>
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (hπ_nn x) (le_of_lt (ha_pos x i))) (le_of_lt (hb_pos x j))
  have hS_nn : IsEntrywiseNonneg S := fun i j => by
    dsimp only [S]; linarith [hM_nn i j, hM_nn j i]
  have hM_mass : totalMass M = 1 := by
    unfold totalMass
    dsimp only [M]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ x : Ω, π x * a x i * b x j
        = ∑ x : Ω, π x * ((∑ i : Fin m, a x i) * (∑ j : Fin m, b x j)) := by
            trans ∑ i : Fin m, ∑ x : Ω, ∑ j : Fin m, π x * a x i * b x j
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x : Ω, π x * (1 * 1) := by
            refine Finset.sum_congr rfl fun x _ => by rw [ha_sum x, hb_sum x]
      _ = 1 := by simp only [mul_one, hπ_sum]
  have hS_mass : totalMass S = 1 := by
    unfold totalMass
    dsimp only [S]
    have hswap : ∑ i : Fin m, ∑ j : Fin m, M j i = totalMass M := Finset.sum_comm
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, (M i j + M j i) / 2 =
        (totalMass M + ∑ i : Fin m, ∑ j : Fin m, M j i) / 2 := by
      unfold totalMass
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [hsplit, hswap, hM_mass]
    norm_num
  -- AM-GM Gram minorant `G`
  let G : Fin m → Fin m → ℝ := fun i j =>
    ∑ x : Ω, π x * Real.sqrt (a x i * b x i) * Real.sqrt (a x j * b x j)
  have hG_cp : IsCompletelyPositive G := by
    let e := Fintype.equivFin Ω
    refine ⟨Fintype.card Ω, fun r i => Real.sqrt (π (e.symm r)) * Real.sqrt (a (e.symm r) i * b (e.symm r) i),
      fun r i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun i j => ?_⟩
    dsimp only [G]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : Real.sqrt (π (e.symm r)) * Real.sqrt (π (e.symm r)) = π (e.symm r) :=
      Real.mul_self_sqrt (hπ_nn (e.symm r))
    calc π (e.symm r) * Real.sqrt (a (e.symm r) i * b (e.symm r) i) *
            Real.sqrt (a (e.symm r) j * b (e.symm r) j)
        = (Real.sqrt (π (e.symm r)) * Real.sqrt (π (e.symm r))) *
            Real.sqrt (a (e.symm r) i * b (e.symm r) i) *
            Real.sqrt (a (e.symm r) j * b (e.symm r) j) := by rw [hsq]
      _ = _ := by ring
  have hGS : ∀ i j : Fin m, G i j ≤ S i j := by
    intro i j
    dsimp only [G, S, M]
    have hS_rew : ((∑ x : Ω, π x * a x i * b x j) + ∑ x : Ω, π x * a x j * b x i) / 2 =
        ∑ x : Ω, π x * ((a x i * b x j + a x j * b x i) / 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hS_rew]
    refine Finset.sum_le_sum fun x _ => ?_
    have hamgm : Real.sqrt (a x i * b x i) * Real.sqrt (a x j * b x j) ≤
        (a x i * b x j + a x j * b x i) / 2 := by
      have hsq : 0 ≤ (Real.sqrt (a x i * b x j) - Real.sqrt (a x j * b x i)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (a x i * b x i) * Real.sqrt (a x j * b x j) =
          Real.sqrt (a x i * b x j) * Real.sqrt (a x j * b x i) := by
        rw [← Real.sqrt_mul (le_of_lt (mul_pos (ha_pos x i) (hb_pos x i))),
          ← Real.sqrt_mul (le_of_lt (mul_pos (ha_pos x i) (hb_pos x j)))]
        congr 1; ring
      have hexp : (Real.sqrt (a x i * b x j) - Real.sqrt (a x j * b x i)) ^ 2 =
          a x i * b x j + a x j * b x i -
          2 * (Real.sqrt (a x i * b x j) * Real.sqrt (a x j * b x i)) := by
        rw [sub_sq, Real.sq_sqrt (le_of_lt (mul_pos (ha_pos x i) (hb_pos x j))),
          Real.sq_sqrt (le_of_lt (mul_pos (ha_pos x j) (hb_pos x i)))]
        ring
      linarith
    have := mul_le_mul_of_nonneg_left hamgm (hπ_nn x)
    linarith
  have hG_mass : 1 - totalMass G = δ := by
    have hG_tot : totalMass G = ∑ x : Ω, π x * hellingerAffinity (a x) (b x) ^ 2 := by
      unfold totalMass hellingerAffinity
      dsimp only [G]
      trans ∑ i : Fin m, ∑ x : Ω, ∑ j : Fin m,
        π x * Real.sqrt (a x i * b x i) * Real.sqrt (a x j * b x j)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hG_tot]
    dsimp only [δ]
    have h1 : ∑ x : Ω, π x * (1 - hellingerAffinity (a x) (b x) ^ 2) =
        (∑ x : Ω, π x) - ∑ x : Ω, π x * hellingerAffinity (a x) (b x) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hπ_sum]
  have hΔ_nn : 0 ≤ deletionDeficit S := deletionDeficit_nonneg hS_nn hS_mass
  have hΔ_le_δ : deletionDeficit S ≤ δ := by
    rw [← hG_mass]; exact deletionDeficit_le_of_minorant hG_cp hGS
  -- Check `0 < H_x ≤ 1`, hence `0 ≤ 1 - H_x^2 < 1` and `δ < 1`
  have hH_bounds : ∀ x : Ω, 0 < hellingerAffinity (a x) (b x) ∧ hellingerAffinity (a x) (b x) ≤ 1 := by
    intro x
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      subst hm0
      have h0 := ha_sum x
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      norm_num at h0
    have hpos : 0 < hellingerAffinity (a x) (b x) := by
      unfold hellingerAffinity
      exact Finset.sum_pos (fun i _ => Real.sqrt_pos.mpr (mul_pos (ha_pos x i) (hb_pos x i)))
        ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hle1 : hellingerAffinity (a x) (b x) ≤ 1 := by
      unfold hellingerAffinity
      have hterm : ∀ i : Fin m, Real.sqrt (a x i * b x i) ≤ (a x i + b x i) / 2 := fun i => by
        have hsq : 0 ≤ (Real.sqrt (a x i) - Real.sqrt (b x i)) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt (a x i) - Real.sqrt (b x i)) ^ 2 =
            a x i + b x i - 2 * Real.sqrt (a x i * b x i) := by
          rw [sub_sq, Real.sq_sqrt (le_of_lt (ha_pos x i)), Real.sq_sqrt (le_of_lt (hb_pos x i)),
            mul_assoc, ← Real.sqrt_mul (le_of_lt (ha_pos x i))]
          ring
        linarith
      calc ∑ i : Fin m, Real.sqrt (a x i * b x i)
          ≤ ∑ i : Fin m, (a x i + b x i) / 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = ((∑ i : Fin m, a x i) + ∑ i : Fin m, b x i) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = 1 := by rw [ha_sum x, hb_sum x]; norm_num
    exact ⟨hpos, hle1⟩
  have hδ_lt1 : δ < 1 := by
    have hH2_pos : 0 < ∑ x : Ω, π x * hellingerAffinity (a x) (b x) ^ 2 := by
      have hexists : ∃ x : Ω, 0 < π x := by
        by_contra h
        push_neg at h
        have h0 : ∑ x : Ω, π x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hπ_nn x)
        linarith
      rcases hexists with ⟨x0, hx0⟩
      refine lt_of_lt_of_le (mul_pos hx0 (sq_pos_of_pos (hH_bounds x0).1)) ?_
      exact Finset.single_le_sum (f := fun x => π x * hellingerAffinity (a x) (b x) ^ 2)
        (fun x _ => mul_nonneg (hπ_nn x) (sq_nonneg _)) (Finset.mem_univ x0)
    have h1 : δ = 1 - ∑ x : Ω, π x * hellingerAffinity (a x) (b x) ^ 2 := by
      dsimp only [δ]
      have : ∑ x : Ω, π x * (1 - hellingerAffinity (a x) (b x) ^ 2) =
          (∑ x : Ω, π x) - ∑ x : Ω, π x * hellingerAffinity (a x) (b x) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, hπ_sum]
    linarith
  have hF_mono : 4 * F_cp (deletionDeficit S) ≤ 4 * F_cp δ :=
    mul_le_mul_of_nonneg_left (F_cp_mono hΔ_nn hΔ_le_δ hδ_lt1) (by norm_num)
  have hF_jensen : 4 * F_cp δ ≤ ∑ x : Ω, π x * jeffreysDiv (a x) (b x) := by
    have hj := F_cp_jensen_sum (x := fun x => 1 - hellingerAffinity (a x) (b x) ^ 2)
      Finset.univ (fun x _ => hπ_nn x) hπ_sum
      (fun x _ => by nlinarith [(hH_bounds x).1, (hH_bounds x).2])
      (fun x _ => by nlinarith [sq_pos_of_pos (hH_bounds x).1])
    have hsum_le : 4 * ∑ x : Ω, π x * F_cp (1 - hellingerAffinity (a x) (b x) ^ 2) ≤
        ∑ x : Ω, π x * jeffreysDiv (a x) (b x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have haff := jeffreys_ge_four_F_affinity (ha_pos x) (hb_pos x) (ha_sum x) (hb_sum x)
      have hmul := mul_le_mul_of_nonneg_left haff (hπ_nn x)
      linarith
    linarith
  refine ⟨hΔ_nn, hΔ_le_δ, hδ_lt1, hF_mono, hF_jensen, ?_, ?_⟩
  · intro W hW hW_ge
    have hWM_eq : matInner W M = matInner W S := by
      unfold matInner
      dsimp only [S]
      have hswap : ∑ i : Fin m, ∑ j : Fin m, W i j * M j i = ∑ i : Fin m, ∑ j : Fin m, W i j * M i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hW.1 i j]
      have hsplit : ∑ i : Fin m, ∑ j : Fin m, W i j * ((M i j + M j i) / 2) =
          ((∑ i : Fin m, ∑ j : Fin m, W i j * M i j) + ∑ i : Fin m, ∑ j : Fin m, W i j * M j i) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hswap]; ring
    have hv_nn : 0 ≤ max 0 (-matInner W M) := le_max_left _ _
    have hv_le : max 0 (-matInner W M) ≤ deletionDeficit S := by
      rw [hWM_eq]; exact weak_duality_deletionDeficit hS_nn hS_mass hW hW_ge
    have hv_lt1 : max 0 (-matInner W M) < 1 := lt_of_le_of_lt (le_trans hv_le hΔ_le_δ) hδ_lt1
    have hv_F : 4 * max 0 (-matInner W M) ≤ 4 * F_cp (max 0 (-matInner W M)) :=
      mul_le_mul_of_nonneg_left (F_cp_ge_id hv_nn hv_lt1) (by norm_num)
    have hFv_le : 4 * F_cp (max 0 (-matInner W M)) ≤ 4 * F_cp (deletionDeficit S) :=
      mul_le_mul_of_nonneg_left (F_cp_mono hv_nn hv_le (lt_of_le_of_lt hΔ_le_δ hδ_lt1)) (by norm_num)
    exact ⟨hv_nn, hv_le, hv_F, le_trans hFv_le (le_trans hF_mono hF_jensen)⟩
  · intro heq
    have hMG : M = G := by
      ext i j
      dsimp only [M, G]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [heq x i, heq x j, Real.sqrt_mul_self (le_of_lt (hb_pos x i)),
        Real.sqrt_mul_self (le_of_lt (hb_pos x j))]
    have hM_cp : IsCompletelyPositive M := by rw [hMG]; exact hG_cp
    have hSM : S = M := by
      ext i j
      dsimp only [S]
      rw [hM_cp.symm i j]
      ring
    refine ⟨hM_cp, ?_⟩
    rw [hSM]
    exact deletionDeficit_eq_zero_of_cp hM_cp hM_mass

end Theorem41Chain

section CoarseningAndSharpContraction

/-- Output motif matrix `K^T S K` under a matched row-stochastic channel `K` (eq. `eq:contraction`). -/
def channelOutput {m n : ℕ} (K : Fin m → Fin n → ℝ) (S : Fin m → Fin m → ℝ) (a b : Fin n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, K i a * S i j * K j b

lemma channelOutput_totalMass {m n : ℕ} {K : Fin m → Fin n → ℝ}
    (hK_row : ∀ i : Fin m, ∑ a : Fin n, K i a = 1) (S : Fin m → Fin m → ℝ) :
    totalMass (channelOutput K S) = totalMass S := by
  unfold totalMass channelOutput
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin m, ∑ j : Fin m, K i a * S i j * K j b
      = ∑ i : Fin m, ∑ j : Fin m, S i j * ((∑ a : Fin n, K i a) * (∑ b : Fin n, K j b)) := by
          trans ∑ a : Fin n, ∑ i : Fin m, ∑ b : Fin n, ∑ j : Fin m, K i a * S i j * K j b
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            trans ∑ a : Fin n, ∑ j : Fin m, ∑ b : Fin n, K i a * S i j * K j b
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin m, S i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hK_row i, hK_row j, mul_one, mul_one]

/-- **Proposition 4.2 (Coarsening contraction, eq. `eq:contraction`):**
For any entrywise nonnegative matrix `S` and row-stochastic channel `K ≥ 0`:
`Δ_cp(K^T S K) ≤ Δ_cp(S)`. -/
theorem deletionDeficit_coarsening_le {m n : ℕ} {S : Fin m → Fin m → ℝ} {K : Fin m → Fin n → ℝ}
    (hS : IsEntrywiseNonneg S) (hK_nn : ∀ i a, 0 ≤ K i a) (hK_row : ∀ i, ∑ a : Fin n, K i a = 1) :
    deletionDeficit (channelOutput K S) ≤ deletionDeficit S := by
  unfold deletionDeficit
  have hle : sSup (cpMinorantMassSet S) ≤ sSup (cpMinorantMassSet (channelOutput K S)) := by
    refine csSup_le (cpMinorantMassSet_nonempty hS) ?_
    rintro t ⟨G, hG_cp, _, hGS, rfl⟩
    refine le_csSup (cpMinorantMassSet_bddAbove (channelOutput K S)) ?_
    refine ⟨channelOutput K G, hG_cp.congruence hK_nn, (hG_cp.congruence hK_nn).nonneg, ?_, ?_⟩
    · intro a b
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGS i j) (hK_nn i a)) (hK_nn j b)
    · exact (channelOutput_totalMass hK_row G).symm
  linarith

/-- Exact deletion deficit of a symmetrized probability-vector outer product
`A = (p q^T + q p^T) / 2` (Appendix H proof of Proposition H.1):
`Δ_cp(A) = 1 - (∑_a √(p_a q_a))^2`. -/
theorem pair_deletionDeficit_exact {n : ℕ} {p q : Fin n → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ a, 0 ≤ q a) :
    let A : Fin n → Fin n → ℝ := fun a b => (p a * q b + q a * p b) / 2
    deletionDeficit A = 1 - (∑ a : Fin n, Real.sqrt (p a * q a)) ^ 2 := by
  intro A
  have hA_nn : IsEntrywiseNonneg A := fun a b => by
    dsimp only [A]
    have h1 := mul_nonneg (hp_nn a) (hq_nn b)
    have h2 := mul_nonneg (hq_nn a) (hp_nn b)
    linarith
  -- Primal rank-one minorant `v v^T` with `v_a = √(p_a q_a)` attains mass `(∑ √(p_a q_a))^2`
  let v : Fin n → ℝ := fun a => Real.sqrt (p a * q a)
  have hvv_cp : IsCompletelyPositive (fun a b => v a * v b) :=
    IsCompletelyPositive.rankOne (fun a => Real.sqrt_nonneg _)
  have hvv_le : ∀ a b : Fin n, v a * v b ≤ A a b := by
    intro a b
    dsimp only [v, A]
    have hsq : 0 ≤ (Real.sqrt (p a * q b) - Real.sqrt (q a * p b)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt (p a * q a) * Real.sqrt (p b * q b) =
        Real.sqrt (p a * q b) * Real.sqrt (q a * p b) := by
      rw [← Real.sqrt_mul (mul_nonneg (hp_nn a) (hq_nn a)),
        ← Real.sqrt_mul (mul_nonneg (hp_nn a) (hq_nn b))]
      congr 1; ring
    have hexp : (Real.sqrt (p a * q b) - Real.sqrt (q a * p b)) ^ 2 =
        p a * q b + q a * p b - 2 * (Real.sqrt (p a * q b) * Real.sqrt (q a * p b)) := by
      rw [sub_sq, Real.sq_sqrt (mul_nonneg (hp_nn a) (hq_nn b)),
        Real.sq_sqrt (mul_nonneg (hq_nn a) (hp_nn b))]
      ring
    linarith
  have hvv_mass : totalMass (fun a b => v a * v b) = (∑ a : Fin n, Real.sqrt (p a * q a)) ^ 2 := by
    unfold totalMass
    dsimp only [v]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hle : deletionDeficit A ≤ 1 - (∑ a : Fin n, Real.sqrt (p a * q a)) ^ 2 := by
    rw [← hvv_mass]; exact deletionDeficit_le_of_minorant hvv_cp hvv_le
  -- Upper bound on every feasible CP minorant `H ≤ A` via entrywise Cauchy-Schwarz
  have hsup_le : sSup (cpMinorantMassSet A) ≤ (∑ a : Fin n, Real.sqrt (p a * q a)) ^ 2 := by
    refine csSup_le (cpMinorantMassSet_nonempty hA_nn) ?_
    rintro t ⟨H, hH_cp, _, hHA, rfl⟩
    have hdiag : ∀ a : Fin n, H a a ≤ p a * q a := fun a => by
      have := hHA a a; dsimp only [A] at this; linarith
    have hentry : ∀ a b : Fin n, H a b ≤ Real.sqrt (p a * q a) * Real.sqrt (p b * q b) := fun a b => by
      have h1 := hH_cp.entry_le_sqrt_diag_mul a b
      have h2 : H a a * H b b ≤ (p a * q a) * (p b * q b) :=
        mul_le_mul (hdiag a) (hdiag b) (hH_cp.nonneg b b) (mul_nonneg (hp_nn a) (hq_nn a))
      have h3 := le_trans h1 (Real.sqrt_le_sqrt h2)
      rwa [Real.sqrt_mul (mul_nonneg (hp_nn a) (hq_nn a))] at h3
    calc totalMass H = ∑ a : Fin n, ∑ b : Fin n, H a b := rfl
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, Real.sqrt (p a * q a) * Real.sqrt (p b * q b) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
      _ = (∑ a : Fin n, Real.sqrt (p a * q a)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  unfold deletionDeficit at hle ⊢
  linarith

/-- **Proposition H.1 (Sharp contraction under matched relabeling,
eq. `eq:sharp-channel-contraction`):**
For any symmetric nonnegative matrix `S` of total mass `1`, row-stochastic channel `K ≥ 0`,
and uniform row-affinity contraction coefficient `c` satisfying
`1 - (∑_a √(K_{ia} K_{ja}))^2 ≤ c` for all `i, j`:
1. `Δ_cp(K^T S K) ≤ c · Δ_cp(S)`.
2. For any distinct `i ≠ j`, the pure off-diagonal probability matrix
   `S_{ij} = (e_i e_j^T + e_j e_i^T)/2` has `Δ_cp(S_{ij}) = 1` and
   `Δ_cp(K^T S_{ij} K) = 1 - (∑_a √(K_{ia} K_{ja}))^2`, establishing exact sharpness. -/
theorem sharp_channel_contraction {m n : ℕ} {S : Fin m → Fin m → ℝ} {K : Fin m → Fin n → ℝ} {c : ℝ}
    (hS_symm : IsSymmetric S) (hS_nn : IsEntrywiseNonneg S) (hS_mass : totalMass S = 1)
    (hK_nn : ∀ i a, 0 ≤ K i a) (hK_row : ∀ i, ∑ a : Fin n, K i a = 1)
    (hc : ∀ i j : Fin m, 1 - (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2 ≤ c) :
    deletionDeficit (channelOutput K S) ≤ c * deletionDeficit S ∧
    ∀ i j : Fin m, i ≠ j →
      let Sij : Fin m → Fin m → ℝ := fun p q =>
        (if p = i ∧ q = j then (1 / 2 : ℝ) else 0) + (if p = j ∧ q = i then (1 / 2 : ℝ) else 0)
      deletionDeficit Sij = 1 ∧
      deletionDeficit (channelOutput K Sij) = 1 - (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2 := by
  -- Step 1: Prove `0 ≤ c` (from a diagonal pair `i = i` when `m > 0`, or vacuously `totalMass S = 1` implies `m > 0`)
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    unfold totalMass at hS_mass
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hS_mass
    norm_num at hS_mass
  have hc_nn : 0 ≤ c := by
    have h0 := hc ⟨0, hm_pos⟩ ⟨0, hm_pos⟩
    have hsum : ∑ a : Fin n, Real.sqrt (K ⟨0, hm_pos⟩ a * K ⟨0, hm_pos⟩ a) = 1 := by
      have h1 : ∑ a : Fin n, Real.sqrt (K ⟨0, hm_pos⟩ a * K ⟨0, hm_pos⟩ a) =
          ∑ a : Fin n, K ⟨0, hm_pos⟩ a :=
        Finset.sum_congr rfl fun a _ => Real.sqrt_mul_self (hK_nn ⟨0, hm_pos⟩ a)
      rw [h1, hK_row ⟨0, hm_pos⟩]
    rw [hsum] at h0
    linarith
  -- Step 2: For any feasible CP minorant `G ≤ S`, saturate its diagonal and add the AM-GM minorant `B`
  have hminorant_step : ∀ G : Fin m → Fin m → ℝ,
      IsCompletelyPositive G → (∀ i j, G i j ≤ S i j) →
      deletionDeficit (channelOutput K S) ≤ c * (1 - totalMass G) := by
    intro G hG_cp hGS
    -- Saturate diagonal: `G' = G + diag(S_{ii} - G_{ii})`
    let D : Fin m → Fin m → ℝ := fun i j => if i = j then S i i - G i i else 0
    have hD_cp : IsCompletelyPositive D := by
      have hdecomp : D = fun i j => ∑ k : Fin m,
          (if i = k then Real.sqrt (S k k - G k k) else 0) *
          (if j = k then Real.sqrt (S k k - G k k) else 0) := by
        ext i j
        dsimp only [D]
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, if_pos rfl, Real.mul_self_sqrt (sub_nonneg.mpr (hGS i i))]
          · rw [if_neg hij, if_neg (Ne.symm hij), mul_zero]
        · intro k _ hki; rw [if_neg (Ne.symm hki), zero_mul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hdecomp]
      exact IsCompletelyPositive.sum_fin fun k =>
        IsCompletelyPositive.rankOne fun i => by split_ifs <;> positivity
    let G' : Fin m → Fin m → ℝ := fun i j => G i j + D i j
    have hG'_cp : IsCompletelyPositive G' := hG_cp.add hD_cp
    let E : Fin m → Fin m → ℝ := fun i j => S i j - G' i j
    have hE_symm : IsSymmetric E := fun i j => by
      dsimp only [E, G', D]
      rw [hS_symm i j, hG_cp.symm i j]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]
    have hE_nn : IsEntrywiseNonneg E := fun i j => by
      dsimp only [E, G', D]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]; linarith
      · rw [if_neg hij]; linarith [hGS i j]
    have hG'_ge : totalMass G ≤ totalMass G' := by
      unfold totalMass
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      dsimp only [G', D]
      split_ifs with hij
      · subst hij; linarith [hGS i i]
      · linarith
    -- AM-GM output minorant `B a b = ∑_i ∑_j E_{ij} √(K_{ia} K_{ja}) √(K_{ib} K_{jb})`
    let B : Fin n → Fin n → ℝ := fun a b =>
      ∑ i : Fin m, ∑ j : Fin m, E i j * (Real.sqrt (K i a * K j a) * Real.sqrt (K i b * K j b))
    have hB_cp : IsCompletelyPositive B := by
      refine IsCompletelyPositive.sum_fin fun i => IsCompletelyPositive.sum_fin fun j => ?_
      exact (IsCompletelyPositive.rankOne (fun a => Real.sqrt_nonneg _)).smul (hE_nn i j)
    have hB_le : ∀ a b : Fin n, B a b ≤ channelOutput K E a b := by
      intro a b
      dsimp only [B, channelOutput]
      have hsym_E : ∑ i : Fin m, ∑ j : Fin m, K i a * E i j * K j b =
          ∑ i : Fin m, ∑ j : Fin m, E i j * ((K i a * K j b + K j a * K i b) / 2) := by
        have hswap : ∑ i : Fin m, ∑ j : Fin m, E i j * (K j a * K i b) =
            ∑ i : Fin m, ∑ j : Fin m, E i j * (K i a * K j b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [hE_symm i j]
        have hsplit : ∑ i : Fin m, ∑ j : Fin m, E i j * ((K i a * K j b + K j a * K i b) / 2) =
            ((∑ i : Fin m, ∑ j : Fin m, E i j * (K i a * K j b)) +
             ∑ i : Fin m, ∑ j : Fin m, E i j * (K j a * K i b)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hswap]
        have hrew : ∑ i : Fin m, ∑ j : Fin m, K i a * E i j * K j b =
            ∑ i : Fin m, ∑ j : Fin m, E i j * (K i a * K j b) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]; ring
      rw [hsym_E]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hE_nn i j)
      have hsq : 0 ≤ (Real.sqrt (K i a * K j b) - Real.sqrt (K j a * K i b)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (K i a * K j a) * Real.sqrt (K i b * K j b) =
          Real.sqrt (K i a * K j b) * Real.sqrt (K j a * K i b) := by
        rw [← Real.sqrt_mul (mul_nonneg (hK_nn i a) (hK_nn j a)),
          ← Real.sqrt_mul (mul_nonneg (hK_nn i a) (hK_nn j b))]
        congr 1; ring
      have hexp : (Real.sqrt (K i a * K j b) - Real.sqrt (K j a * K i b)) ^ 2 =
          K i a * K j b + K j a * K i b -
          2 * (Real.sqrt (K i a * K j b) * Real.sqrt (K j a * K i b)) := by
        rw [sub_sq, Real.sq_sqrt (mul_nonneg (hK_nn i a) (hK_nn j b)),
          Real.sq_sqrt (mul_nonneg (hK_nn j a) (hK_nn i b))]
        ring
      linarith
    let Gout : Fin n → Fin n → ℝ := fun a b => channelOutput K G' a b + B a b
    have hGout_cp : IsCompletelyPositive Gout := (hG'_cp.congruence hK_nn).add hB_cp
    have hGout_le : ∀ a b : Fin n, Gout a b ≤ channelOutput K S a b := by
      intro a b
      have hsum : channelOutput K G' a b + channelOutput K E a b = channelOutput K S a b := by
        unfold channelOutput
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [E]; ring
      linarith [hB_le a b]
    have hB_mass : totalMass B = ∑ i : Fin m, ∑ j : Fin m,
        E i j * (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2 := by
      unfold totalMass
      dsimp only [B]
      trans ∑ a : Fin n, ∑ i : Fin m, ∑ b : Fin n, ∑ j : Fin m,
        E i j * (Real.sqrt (K i a * K j a) * Real.sqrt (K i b * K j b))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        trans ∑ a : Fin n, ∑ j : Fin m, ∑ b : Fin n,
          E i j * (Real.sqrt (K i a * K j a) * Real.sqrt (K i b * K j b))
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    have hE_mass : totalMass E = 1 - totalMass G' := by
      have h1 : totalMass E = totalMass S - totalMass G' := by
        unfold totalMass
        dsimp only [E]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
      rw [h1, hS_mass]
    have hGout_mass : totalMass Gout = totalMass G' + totalMass B := by
      rw [← channelOutput_totalMass hK_row G']
      unfold totalMass
      dsimp only [Gout]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_add_distrib]
    have hdel_le : 1 - totalMass Gout ≤ c * (1 - totalMass G') := by
      have hdiff : 1 - totalMass Gout =
          ∑ i : Fin m, ∑ j : Fin m, E i j * (1 - (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2) := by
        have h1m : 1 - totalMass Gout = totalMass E - totalMass B := by
          linarith only [hGout_mass, hE_mass]
        rw [h1m, hB_mass]
        unfold totalMass
        have h1 : (∑ i : Fin m, ∑ j : Fin m, E i j) -
            ∑ i : Fin m, ∑ j : Fin m, E i j * (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, E i j * (1 - (∑ a : Fin n, Real.sqrt (K i a * K j a)) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hdiff, ← hE_mass]
      unfold totalMass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hc i j) (hE_nn i j)
      linarith
    have hstep1 := deletionDeficit_le_of_minorant hGout_cp hGout_le
    have hstep2 : c * (1 - totalMass G') ≤ c * (1 - totalMass G) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_nn
    linarith
  -- Take supremum over all feasible minorants `G` of `S`
  have hmain : deletionDeficit (channelOutput K S) ≤ c * deletionDeficit S := by
    rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
    · have h0 := hminorant_step (fun _ _ => 0) (IsCompletelyPositive.zero m) hS_nn
      linarith
    · unfold deletionDeficit
      have hsup : sSup (cpMinorantMassSet S) ≤ 1 - deletionDeficit (channelOutput K S) / c := by
        refine csSup_le (cpMinorantMassSet_nonempty hS_nn) ?_
        rintro t ⟨G, hG_cp, _, hGS, rfl⟩
        have h1 := hminorant_step G hG_cp hGS
        have h2 : deletionDeficit (channelOutput K S) / c ≤ 1 - totalMass G :=
          (div_le_iff₀ hc_pos).mpr (by linarith)
        linarith
      have h3 : deletionDeficit (channelOutput K S) / c ≤ 1 - sSup (cpMinorantMassSet S) := by linarith
      have h4 := (div_le_iff₀ hc_pos).mp h3
      unfold deletionDeficit at h4
      linarith
  refine ⟨hmain, ?_⟩
  -- Sharpness on `S_{ij} = (e_i e_j^T + e_j e_i^T)/2`
  intro i j hij Sij
  have hSij_pair : Sij = fun p q =>
      ((if p = i then (1 : ℝ) else 0) * (if q = j then 1 else 0) +
       (if p = j then (1 : ℝ) else 0) * (if q = i then 1 else 0)) / 2 := by
    ext p q
    dsimp only [Sij]
    by_cases h1 : p = i ∧ q = j
    · rcases h1 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => hij h.1), if_pos rfl, if_pos rfl,
        if_neg hij, if_neg (Ne.symm hij)]
      norm_num
    · rw [if_neg h1]
      by_cases h2 : p = j ∧ q = i
      · rcases h2 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, if_neg (Ne.symm hij), if_neg hij]
        norm_num
      · rw [if_neg h2]
        have ha : (if p = i then (1 : ℝ) else 0) * (if q = j then 1 else 0) = 0 := by
          split_ifs with hp hq
          · exact (h1 ⟨hp, hq⟩).elim
          · ring
          · ring
          · ring
        have hb : (if p = j then (1 : ℝ) else 0) * (if q = i then 1 else 0) = 0 := by
          split_ifs with hp hq
          · exact (h2 ⟨hp, hq⟩).elim
          · ring
          · ring
          · ring
        rw [ha, hb]; norm_num
  have hS_del : deletionDeficit Sij = 1 := by
    rw [hSij_pair]
    have h1 := pair_deletionDeficit_exact
      (p := fun p : Fin m => if p = i then (1 : ℝ) else 0)
      (q := fun p : Fin m => if p = j then (1 : ℝ) else 0)
      (fun p => by split_ifs <;> norm_num) (fun p => by split_ifs <;> norm_num)
    have hzero : ∑ a : Fin m, Real.sqrt ((if a = i then (1 : ℝ) else 0) * (if a = j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        by_cases hai : a = i
        · subst hai; rw [if_pos rfl, if_neg hij, mul_zero, Real.sqrt_zero]
        · rw [if_neg hai, zero_mul, Real.sqrt_zero]
    rw [hzero] at h1
    linarith
  have hKS_eq : channelOutput K Sij = fun a b => (K i a * K j b + K j a * K i b) / 2 := by
    ext a b
    unfold channelOutput
    dsimp only [Sij]
    have hsplit : ∑ p : Fin m, ∑ q : Fin m,
        K p a * ((if p = i ∧ q = j then (1 / 2 : ℝ) else 0) +
          (if p = j ∧ q = i then (1 / 2 : ℝ) else 0)) * K q b =
        (∑ p : Fin m, ∑ q : Fin m, K p a * (if p = i ∧ q = j then (1 / 2 : ℝ) else 0) * K q b) +
        (∑ p : Fin m, ∑ q : Fin m, K p a * (if p = j ∧ q = i then (1 / 2 : ℝ) else 0) * K q b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hT1 : ∑ p : Fin m, ∑ q : Fin m, K p a * (if p = i ∧ q = j then (1 / 2 : ℝ) else 0) * K q b =
        K i a * K j b / 2 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [if_pos ⟨rfl, rfl⟩]; ring
        · intro q _ hq; rw [if_neg (fun h => hq h.2)]; ring
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hp h.1)]; ring
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hT2 : ∑ p : Fin m, ∑ q : Fin m, K p a * (if p = j ∧ q = i then (1 / 2 : ℝ) else 0) * K q b =
        K j a * K i b / 2 := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · rw [if_pos ⟨rfl, rfl⟩]; ring
        · intro q _ hq; rw [if_neg (fun h => hq h.2)]; ring
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hp h.1)]; ring
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hT1, hT2]
    ring
  refine ⟨hS_del, ?_⟩
  rw [hKS_eq]
  exact pair_deletionDeficit_exact (hK_nn i) (hK_nn j)

end CoarseningAndSharpContraction

end CompletePositivityRealizations
