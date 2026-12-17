import CompletePositivityRealizations.SeparationGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Explicit seven-time separation certificate and dissipation floor (Theorem 3.5 / Appendix E)

Formalizes:
- Exact rational certificate parameters `h, t, c_min, β_t, a_t, C_δ, C_G, C_R, B, c, η, T`
  and dissipation floor `8 η^2 / T` (`eq:certificate-parameters`, `eq:certificate-normalization`,
  Sections B & E of `paper/anc/check_certificate.py`), including exact rational enclosures of
  `η ≈ 1.2398 × 10^{-26}` and `8 η^2 / T ≈ 6.1475 × 10^{-49}`.
- Exact target lower bound `E_P L_obs > 1/25` from the four printed target-enclosure endpoints
  (`eq:certificate-target-moments`, `eq:certificate-target-bound`).
- **Analytic pointwise word normalization** (`word_normalization_all_words`): for every
  seven-letter word in `{a, b_1, ..., b_5}^7`, `|L_obs| ≤ B` and `0 ≤ W ≤ 1`
  (Appendix E.3, eq. `eq:certificate-normalization`).
- **Reversibilization KL inequality** (`reversibilization_scalar_kl_le`,
  `reversibilization_ctmc_kl_le`, Appendix E.5, eq. `eq:revbar-kl-bound`):
  `a log(2a/(a+b)) + b log(2b/(a+b)) ≤ (1/4)(a - b) log(a/b)` for all `a, b > 0`.
- **Theorem 3.5 assembly (`certificate_separation_and_dissipation_floor`)**: uniform separation
  `E_P W ≥ c + η`, `E_{P'} W ≤ c`, cylinder metric gap `D(P, P') ≥ 2^{-m_0} η > 0`, and
  explicit entropy-production floor `σ(Q) ≥ 8 η^2 / T > 0`.
-/

namespace CompletePositivityRealizations

open scoped BigOperators

noncomputable section

section CertificateParameters

def certH : ℝ := 1 / 1000
def certT : ℝ := 1 / 10000000
def certCmin : ℝ := 147 / 5 * certT
def certBetaT : ℝ := 25 / 2352 / certT + 25 / 32
def certAT : ℝ := 275 / 9408 / certT + 225 / 256
def certCdelta : ℝ := 63843
def certCG : ℝ := (23 / certH + 36) * certAT + (12 + 12 / certH) * certBetaT
def certCR : ℝ := 491 / (48 * certH) + 12960 / certH ^ 2
def certB : ℝ :=
  (60 + 3 * certCdelta + (1 + 7 * certT) ^ 2 * certCG + 121 / 400 * certCR) / certT ^ 2
def certC : ℝ := 1 / 2 + 1 / (192 * certB)
def certEta : ℝ := 71 / (4800 * certB)
def certSpanT : ℝ := 2 * (certH + certT)
def certDissipationFloor : ℝ := 8 * certEta ^ 2 / certSpanT

/-- Exact rational identities and decimal enclosures of the certificate parameters
(Appendix E & Sections B, E of `paper/anc/check_certificate.py`). -/
theorem certificate_parameter_identities :
    certBetaT = 5 / (16 * certCmin) + 25 / 32 ∧
    certAT = 55 / (64 * certCmin) + 225 / 256 ∧
    (23 / certH + 36) * (9 / 4) + (12 + 12 / certH) = certCdelta ∧
    0 < certB ∧
    certC = (1 / 96 + certB) / (2 * certB) ∧
    certEta = (1 / 25 + certB) / (2 * certB) - certC ∧
    0 < certEta ∧
    (12397 / 10 ^ 30 : ℝ) < certEta ∧ certEta < (12399 / 10 ^ 30 : ℝ) ∧
    (61474 / 10 ^ 53 : ℝ) < certDissipationFloor ∧
      certDissipationFloor < (61476 / 10 ^ 53 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [certDissipationFloor, certSpanT, certEta, certC, certB, certCR, certCG,
      certCdelta, certAT, certBetaT, certCmin, certT, certH] <;>
    norm_num

/-- Deduction of `E_P L_obs > 1/25` from the four printed rational endpoints of
eq. `eq:certificate-target-moments` (`check_certificate.py` Section C). -/
theorem target_lower_bound_from_endpoints
    {Eq_h δ AG calR : ℝ}
    (hq : (1134506396 / 10 ^ 10 : ℝ) < Eq_h)
    (hδ : δ < (1137856 / 10 ^ 12 : ℝ))
    (hAG : AG < (551524 / 10 ^ 29 : ℝ))
    (hR : calR < (821447 / 10 ^ 22 : ℝ)) :
    (1 / 25 : ℝ) < Eq_h - certCdelta * δ - certCG * AG - certCR * calR := by
  have hCδ_pos : 0 < certCdelta := by dsimp only [certCdelta]; norm_num
  have hCG_pos : 0 < certCG := by
    dsimp only [certCG, certAT, certBetaT, certT, certH]; norm_num
  have hCR_pos : 0 < certCR := by dsimp only [certCR, certH]; norm_num
  have hnum : (1 / 25 : ℝ) <
      (1134506396 / 10 ^ 10 : ℝ) - certCdelta * (1137856 / 10 ^ 12 : ℝ) -
      certCG * (551524 / 10 ^ 29 : ℝ) - certCR * (821447 / 10 ^ 22 : ℝ) := by
    dsimp only [certCdelta, certCG, certCR, certAT, certBetaT, certT, certH]
    norm_num
  nlinarith

end CertificateParameters

section WordNormalization

/-- Observed indicator of core label `a` (`0 : Fin 6`). -/
def obsCore : Fin 6 → ℝ
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0

/-- Observed short-lag probe jump rate `F_l = 1_{Y_0 = a, Y_t = b_l} / t` (eq. `eq:certificate-features`). -/
def obsProbeF (l : Fin 5) (ya yb : Fin 6) : ℝ :=
  match ya with
  | 0 =>
    match l, yb with
    | 0, 1 => 1 / certT | 0, 0 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0
    | 1, 2 => 1 / certT | 1, 0 => 0 | 1, 1 => 0 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0
    | 2, 3 => 1 / certT | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 4 => 0 | 2, 5 => 0
    | 3, 4 => 1 / certT | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 0 | 3, 5 => 0
    | 4, 5 => 1 / certT | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 0
  | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0

/-- Observed 8-component feature vector `F = (e, F_x, F_y, e_1, ..., e_5)` of a pair `(Y_0, Y_t)`
(eq. `eq:certificate-features`, `check_certificate.py` `basis`). -/
def wordBasis (ya yb : Fin 6) : Fin 8 → ℝ
  | 0 => obsCore ya
  | 1 => (obsProbeF 1 ya yb - obsProbeF 0 ya yb) / 4
  | 2 => obsCore ya - (obsProbeF 0 ya yb + obsProbeF 1 ya yb) / 4
  | 3 => match ya with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0
  | 4 => match ya with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 0
  | 5 => match ya with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 0
  | 6 => match ya with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0
  | 7 => match ya with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1

/-- Observed shifted facet residuals `G_3, G_4, G_5` (eq. `eq:certificate-signed-facets`). -/
def wordG (ya yb : Fin 6) : Fin 3 → ℝ
  | 0 => (obsProbeF 2 ya yb - facetB 2 * wordBasis ya yb 0
      - facetMx 2 * wordBasis ya yb 1 - facetMy 2 * wordBasis ya yb 2)
      + 147 / 5 * certT * wordBasis ya yb 0
  | 1 => (obsProbeF 3 ya yb - facetB 3 * wordBasis ya yb 0
      - facetMx 3 * wordBasis ya yb 1 - facetMy 3 * wordBasis ya yb 2)
      + 842 / 25 * certT * wordBasis ya yb 0 - 2 * certT * wordBasis ya yb 2
  | 2 => (obsProbeF 4 ya yb - facetB 4 * wordBasis ya yb 0
      - facetMx 4 * wordBasis ya yb 1 - facetMy 4 * wordBasis ya yb 2)
      + 147 / 5 * certT * wordBasis ya yb 0

/-- Observed finite-lag action residuals `F_{R,j}` (`j = e, x, y`, eq. `eq:certificate-euler`). -/
def wordFR (Ah : Fin 8 → Fin 8 → ℝ) (y0 yt yh yht : Fin 6) (j : Fin 3) : ℝ :=
  wordBasis yh yht (Fin.castAdd 5 j) - ∑ i : Fin 8, Ah i (Fin.castAdd 5 j) * wordBasis y0 yt i

/-- Raw seven-time observed score `L_obs` on a seven-letter word
`(Y_{-h-t}, Y_{-h}, Y_{-t}, Y_0, Y_t, Y_h, Y_{h+t})` (eq. `eq:certificate-score`). -/
def wordLobs (Ah : Fin 8 → Fin 8 → ℝ) (d : Fin 5 → ℝ)
    (ymht ymh ymt y0 yt yh yht : Fin 6) : ℝ :=
  let vF := wordBasis y0 yt
  let vP := wordBasis y0 ymt
  let qObs := d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2 +
    d 3 * (vP 1 * vF 1) + d 4 * (vP 1 * vF 2)
  let deltaObs := vF 0 - vP 1 * vF 1 - vP 2 * vF 2
  let gObs := ∑ k : Fin 3, wordG y0 ymt k * wordG y0 yt k
  let rObs := ∑ j : Fin 3, wordFR Ah y0 ymt ymh ymht j * wordFR Ah y0 yt yh yht j
  qObs / certH - certCdelta * deltaObs - certCG * gObs - certCR * rObs

/-- Normalized `[0, 1]`-valued seven-time word statistic `W = (L_obs + B) / (2 B)`
(eq. `eq:certificate-normalization`). -/
def wordW (Ah : Fin 8 → Fin 8 → ℝ) (d : Fin 5 → ℝ)
    (ymht ymh ymt y0 yt yh yht : Fin 6) : ℝ :=
  (wordLobs Ah d ymht ymh ymt y0 yt yh yht + certB) / (2 * certB)

lemma wordBasis_entry_abs_le (ya yb : Fin 6) (i : Fin 8) :
    |wordBasis ya yb i| ≤ 1 / (4 * certT) := by
  fin_cases ya <;> fin_cases yb <;> fin_cases i <;>
    dsimp only [wordBasis, obsCore, obsProbeF, certT] <;> norm_num

lemma wordBasis_core_diam_sq (y0 yt yh yht : Fin 6) :
    (wordBasis yh yht 0 - wordBasis y0 yt 0) ^ 2 +
    (wordBasis yh yht 1 - wordBasis y0 yt 1) ^ 2 +
    (wordBasis yh yht 2 - wordBasis y0 yt 2) ^ 2 ≤ (1 / (2 * certT)) ^ 2 := by
  -- Only 4 possible values in `V_t` for `(wordBasis ya yb 0, 1, 2)`
  have hVt : ∀ ya yb : Fin 6,
      (wordBasis ya yb 0 = 0 ∧ wordBasis ya yb 1 = 0 ∧ wordBasis ya yb 2 = 0) ∨
      (wordBasis ya yb 0 = 1 ∧ wordBasis ya yb 1 = 0 ∧ wordBasis ya yb 2 = 1) ∨
      (wordBasis ya yb 0 = 1 ∧ wordBasis ya yb 1 = -1 / (4 * certT) ∧
        wordBasis ya yb 2 = 1 - 1 / (4 * certT)) ∨
      (wordBasis ya yb 0 = 1 ∧ wordBasis ya yb 1 = 1 / (4 * certT) ∧
        wordBasis ya yb 2 = 1 - 1 / (4 * certT)) := by
    intro ya yb
    fin_cases ya <;> fin_cases yb
    all_goals
      (dsimp only [wordBasis, obsCore, obsProbeF, certT]
       first
       | (left; refine ⟨?_, ?_, ?_⟩ <;> (norm_num; done))
       | (right; left; refine ⟨?_, ?_, ?_⟩ <;> (norm_num; done))
       | (right; right; left; refine ⟨?_, ?_, ?_⟩ <;> (norm_num; done))
       | (right; right; right; refine ⟨?_, ?_, ?_⟩ <;> (norm_num; done)))
  rcases hVt y0 yt with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
    rcases hVt yh yht with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;>
    rw [a0, a1, a2, b0, b1, b2] <;> dsimp only [certT] <;> norm_num

lemma wordG_norm_sq_le (ya yb : Fin 6) :
    ∑ k : Fin 3, wordG ya yb k ^ 2 ≤ ((1 + 7 * certT) / certT) ^ 2 := by
  rw [sum_fin3]
  fin_cases ya <;> fin_cases yb <;>
    dsimp only [wordG, wordBasis, obsCore, obsProbeF, facetB, facetMx, facetMy, certT] <;>
    norm_num

lemma wordFR_norm_sq_le {Ah : Fin 8 → Fin 8 → ℝ}
    (hAh : ∀ j : Fin 3,
      ∑ i : Fin 8, |Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)| ≤ 1 / 10)
    (y0 yt yh yht : Fin 6) :
    ∑ j : Fin 3, wordFR Ah y0 yt yh yht j ^ 2 ≤ (11 / (20 * certT)) ^ 2 := by
  let Δ : Fin 3 → ℝ := fun j =>
    wordBasis yh yht (Fin.castAdd 5 j) - wordBasis y0 yt (Fin.castAdd 5 j)
  let E : Fin 3 → ℝ := fun j =>
    ∑ i : Fin 8, (Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)) *
      wordBasis y0 yt i
  have hFR_eq : ∀ j : Fin 3, wordFR Ah y0 yt yh yht j = Δ j - E j := by
    intro j
    unfold wordFR
    dsimp only [Δ, E]
    have hsplit : ∑ i : Fin 8, (Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)) *
        wordBasis y0 yt i =
        (∑ i : Fin 8, Ah i (Fin.castAdd 5 j) * wordBasis y0 yt i) -
        wordBasis y0 yt (Fin.castAdd 5 j) := by
      have h1 : ∑ i : Fin 8, (Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)) *
          wordBasis y0 yt i =
          (∑ i : Fin 8, Ah i (Fin.castAdd 5 j) * wordBasis y0 yt i) -
          ∑ i : Fin 8, (if i = Fin.castAdd 5 j then (1 : ℝ) else 0) * wordBasis y0 yt i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      congr 1
      rw [Finset.sum_eq_single (Fin.castAdd 5 j)]
      · rw [if_pos rfl, one_mul]
      · intro i _ hi; rw [if_neg hi, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit]
    ring
  have hΔ_sq : ∑ j : Fin 3, Δ j ^ 2 ≤ (1 / (2 * certT)) ^ 2 := by
    rw [sum_fin3]
    exact wordBasis_core_diam_sq y0 yt yh yht
  have hE_entry : ∀ j : Fin 3, |E j| ≤ 1 / (40 * certT) := by
    intro j
    dsimp only [E]
    have htri := Finset.abs_sum_le_sum_abs
      (fun i : Fin 8 => (Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)) *
        wordBasis y0 yt i) Finset.univ
    have hterm : ∑ i : Fin 8, |(Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)) *
        wordBasis y0 yt i| ≤
        (∑ i : Fin 8, |Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)|) *
        (1 / (4 * certT)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (wordBasis_entry_abs_le y0 yt i) (abs_nonneg _)
    have h1 : (∑ i : Fin 8, |Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)|) *
        (1 / (4 * certT)) ≤ (1 / 10) * (1 / (4 * certT)) :=
      mul_le_mul_of_nonneg_right (hAh j) (by dsimp only [certT]; norm_num)
    have h2 : (1 / 10 : ℝ) * (1 / (4 * certT)) = 1 / (40 * certT) := by ring
    linarith
  have hE_sq : ∑ j : Fin 3, E j ^ 2 ≤ (1 / (20 * certT)) ^ 2 := by
    rw [sum_fin3]
    have h0 : E 0 ^ 2 ≤ (1 / (40 * certT)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_entry 0) 2
    have h1 : E 1 ^ 2 ≤ (1 / (40 * certT)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_entry 1) 2
    have h2 : E 2 ^ 2 ≤ (1 / (40 * certT)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_entry 2) 2
    have h3 : 3 * (1 / (40 * certT)) ^ 2 ≤ (1 / (20 * certT)) ^ 2 := by
      dsimp only [certT]; norm_num
    linarith
  -- Minkowski inequality in `ℝ^3`: `‖Δ - E‖ ≤ ‖Δ‖ + ‖E‖ ≤ 1/(2t) + 1/(20t) = 11/(20t)`
  have hcs3 : ∀ a b : Fin 3 → ℝ,
      (∑ j : Fin 3, a j * b j) ^ 2 ≤ (∑ j : Fin 3, a j ^ 2) * (∑ j : Fin 3, b j ^ 2) := by
    intro a b
    rw [sum_fin3, sum_fin3, sum_fin3]
    have hdiff : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 := by
      ring
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  have hcross : -(∑ j : Fin 3, Δ j * E j) ≤ (1 / (2 * certT)) * (1 / (20 * certT)) := by
    have hsq1 : (-(∑ j : Fin 3, Δ j * E j)) ^ 2 ≤
        (1 / (2 * certT)) ^ 2 * (1 / (20 * certT)) ^ 2 := by
      rw [neg_sq]
      exact le_trans (hcs3 Δ E)
        (mul_le_mul hΔ_sq hE_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hpos : 0 ≤ (1 / (2 * certT)) * (1 / (20 * certT)) := by dsimp only [certT]; norm_num
    nlinarith [show ((1 / (2 * certT)) * (1 / (20 * certT))) ^ 2 =
      (1 / (2 * certT)) ^ 2 * (1 / (20 * certT)) ^ 2 by ring]
  have hexp : ∑ j : Fin 3, wordFR Ah y0 yt yh yht j ^ 2 =
      (∑ j : Fin 3, Δ j ^ 2) - 2 * (∑ j : Fin 3, Δ j * E j) + (∑ j : Fin 3, E j ^ 2) := by
    simp_rw [hFR_eq]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have hcomb : (1 / (2 * certT)) ^ 2 + 2 * ((1 / (2 * certT)) * (1 / (20 * certT))) +
      (1 / (20 * certT)) ^ 2 = (11 / (20 * certT)) ^ 2 := by ring
  linarith

/-- **Analytic pointwise word normalization on ALL `6^7` words (Appendix E.3,
eq. `eq:certificate-normalization`):**
For any `(A_h, d)` satisfying `‖A_h - I‖_1 ≤ 1/10` on columns `e, x, y` and `∑ |d_r| ≤ 60 h`,
every seven-letter word over `{a, b_1, ..., b_5}` satisfies `|L_obs| ≤ B` and `0 ≤ W ≤ 1`. -/
theorem word_normalization_all_words {Ah : Fin 8 → Fin 8 → ℝ} {d : Fin 5 → ℝ}
    (hAh : ∀ j : Fin 3,
      ∑ i : Fin 8, |Ah i (Fin.castAdd 5 j) - (if i = Fin.castAdd 5 j then 1 else 0)| ≤ 1 / 10)
    (hd : ∑ r : Fin 5, |d r| ≤ 60 * certH)
    (ymht ymh ymt y0 yt yh yht : Fin 6) :
    |wordLobs Ah d ymht ymh ymt y0 yt yh yht| ≤ certB ∧
    0 ≤ wordW Ah d ymht ymh ymt y0 yt yh yht ∧
    wordW Ah d ymht ymh ymt y0 yt yh yht ≤ 1 := by
  have hcs3 : ∀ a b : Fin 3 → ℝ, ∀ M : ℝ, 0 ≤ M →
      (∑ k : Fin 3, a k ^ 2) ≤ M ^ 2 → (∑ k : Fin 3, b k ^ 2) ≤ M ^ 2 →
      |∑ k : Fin 3, a k * b k| ≤ M ^ 2 := by
    intro a b M hM ha hb
    have hcs : (∑ k : Fin 3, a k * b k) ^ 2 ≤ (∑ k : Fin 3, a k ^ 2) * (∑ k : Fin 3, b k ^ 2) := by
      rw [sum_fin3, sum_fin3, sum_fin3]
      have hdiff : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
          (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 1 * b 2 - a 2 * b 1) ^ 2 := by ring
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 1 * b 2 - a 2 * b 1)]
    have hle : (∑ k : Fin 3, a k * b k) ^ 2 ≤ (M ^ 2) ^ 2 := by
      have ha_nn : 0 ≤ ∑ k : Fin 3, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb_nn : 0 ≤ ∑ k : Fin 3, b k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := mul_le_mul ha hb hb_nn (sq_nonneg M)
      linarith [show M ^ 2 * M ^ 2 = (M ^ 2) ^ 2 by ring]
    rw [← sq_abs] at hle
    nlinarith [abs_nonneg (∑ k : Fin 3, a k * b k), sq_nonneg M]
  -- Bound the four pieces of `wordLobs`
  set vF := wordBasis y0 yt
  set vP := wordBasis y0 ymt
  have hM_entry : ∀ i : Fin 8, |vF i| ≤ 1 / (4 * certT) ∧ |vP i| ≤ 1 / (4 * certT) := fun i =>
    ⟨wordBasis_entry_abs_le y0 yt i, wordBasis_entry_abs_le y0 ymt i⟩
  have hq_bound : |(d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2 +
      d 3 * (vP 1 * vF 1) + d 4 * (vP 1 * vF 2)) / certH| ≤ 60 / certT ^ 2 := by
    have ht_inv : (1 / (4 * certT)) ≤ 1 / certT ^ 2 := by dsimp only [certT]; norm_num
    have ht_sq : (1 / (4 * certT)) * (1 / (4 * certT)) ≤ 1 / certT ^ 2 := by
      dsimp only [certT]; norm_num
    have h0 : |vF 0| ≤ 1 / certT ^ 2 := le_trans (hM_entry 0).1 ht_inv
    have h1 : |vF 1| ≤ 1 / certT ^ 2 := le_trans (hM_entry 1).1 ht_inv
    have h2 : |vF 2| ≤ 1 / certT ^ 2 := le_trans (hM_entry 2).1 ht_inv
    have h3 : |vP 1 * vF 1| ≤ 1 / certT ^ 2 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul (hM_entry 1).2 (hM_entry 1).1 (abs_nonneg _) (by dsimp only [certT]; norm_num)) ht_sq
    have h4 : |vP 1 * vF 2| ≤ 1 / certT ^ 2 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul (hM_entry 1).2 (hM_entry 2).1 (abs_nonneg _) (by dsimp only [certT]; norm_num)) ht_sq
    have hnum : |d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2 + d 3 * (vP 1 * vF 1) + d 4 * (vP 1 * vF 2)| ≤
        (∑ r : Fin 5, |d r|) * (1 / certT ^ 2) := by
      rw [sum_fin5]
      have ht1 := abs_add_le (d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2 + d 3 * (vP 1 * vF 1))
        (d 4 * (vP 1 * vF 2))
      have ht2 := abs_add_le (d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2) (d 3 * (vP 1 * vF 1))
      have ht3 := abs_add_le (d 0 * vF 0 + d 1 * vF 1) (d 2 * vF 2)
      have ht4 := abs_add_le (d 0 * vF 0) (d 1 * vF 1)
      have hm0 : |d 0 * vF 0| ≤ |d 0| * (1 / certT ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      have hm1 : |d 1 * vF 1| ≤ |d 1| * (1 / certT ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have hm2 : |d 2 * vF 2| ≤ |d 2| * (1 / certT ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hm3 : |d 3 * (vP 1 * vF 1)| ≤ |d 3| * (1 / certT ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have hm4 : |d 4 * (vP 1 * vF 2)| ≤ |d 4| * (1 / certT ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      linarith
    have hh_pos : 0 < certH := by dsimp only [certH]; norm_num
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    have hprod : (∑ r : Fin 5, |d r|) * (1 / certT ^ 2) ≤ (60 * certH) * (1 / certT ^ 2) :=
      mul_le_mul_of_nonneg_right hd (by dsimp only [certT]; norm_num)
    have heq : (60 * certH) * (1 / certT ^ 2) = 60 / certT ^ 2 * certH := by ring
    linarith
  have hδ_bound : |vF 0 - vP 1 * vF 1 - vP 2 * vF 2| ≤ 3 / certT ^ 2 := by
    have ht1 := abs_sub (vF 0 - vP 1 * vF 1) (vP 2 * vF 2)
    have ht2 := abs_sub (vF 0) (vP 1 * vF 1)
    have h0 : |vF 0| ≤ 1 / (4 * certT) := (hM_entry 0).1
    have h1 : |vP 1 * vF 1| ≤ (1 / (4 * certT)) * (1 / (4 * certT)) := by
      rw [abs_mul]; exact mul_le_mul (hM_entry 1).2 (hM_entry 1).1 (abs_nonneg _) (by dsimp only [certT]; norm_num)
    have h2 : |vP 2 * vF 2| ≤ (1 / (4 * certT)) * (1 / (4 * certT)) := by
      rw [abs_mul]; exact mul_le_mul (hM_entry 2).2 (hM_entry 2).1 (abs_nonneg _) (by dsimp only [certT]; norm_num)
    have hnum : 1 / (4 * certT) + 2 * ((1 / (4 * certT)) * (1 / (4 * certT))) ≤ 3 / certT ^ 2 := by
      dsimp only [certT]; norm_num
    linarith
  have hG_bound : |∑ k : Fin 3, wordG y0 ymt k * wordG y0 yt k| ≤ (1 + 7 * certT) ^ 2 / certT ^ 2 := by
    have h1 := hcs3 (wordG y0 ymt) (wordG y0 yt) ((1 + 7 * certT) / certT)
      (by dsimp only [certT]; norm_num) (wordG_norm_sq_le y0 ymt) (wordG_norm_sq_le y0 yt)
    have hsq : ((1 + 7 * certT) / certT) ^ 2 = (1 + 7 * certT) ^ 2 / certT ^ 2 := div_pow _ _ 2
    rwa [hsq] at h1
  have hR_bound : |∑ j : Fin 3, wordFR Ah y0 ymt ymh ymht j * wordFR Ah y0 yt yh yht j| ≤
      121 / (400 * certT ^ 2) := by
    have h1 := hcs3 (wordFR Ah y0 ymt ymh ymht) (wordFR Ah y0 yt yh yht) (11 / (20 * certT))
      (by dsimp only [certT]; norm_num) (wordFR_norm_sq_le hAh y0 ymt ymh ymht)
      (wordFR_norm_sq_le hAh y0 yt yh yht)
    have hsq : (11 / (20 * certT)) ^ 2 = 121 / (400 * certT ^ 2) := by ring
    rwa [hsq] at h1
  have hL_le_B : |wordLobs Ah d ymht ymh ymt y0 yt yh yht| ≤ certB := by
    unfold wordLobs
    have hCδ_nn : 0 ≤ certCdelta := by dsimp only [certCdelta]; norm_num
    have hCG_nn : 0 ≤ certCG := by dsimp only [certCG, certAT, certBetaT, certT, certH]; norm_num
    have hCR_nn : 0 ≤ certCR := by dsimp only [certCR, certH]; norm_num
    set qTerm := (d 0 * vF 0 + d 1 * vF 1 + d 2 * vF 2 +
      d 3 * (vP 1 * vF 1) + d 4 * (vP 1 * vF 2)) / certH
    set dTerm := vF 0 - vP 1 * vF 1 - vP 2 * vF 2
    set gTerm := ∑ k : Fin 3, wordG y0 ymt k * wordG y0 yt k
    set rTerm := ∑ j : Fin 3, wordFR Ah y0 ymt ymh ymht j * wordFR Ah y0 yt yh yht j
    have ht1 := abs_sub (qTerm - certCdelta * dTerm - certCG * gTerm) (certCR * rTerm)
    have ht2 := abs_sub (qTerm - certCdelta * dTerm) (certCG * gTerm)
    have ht3 := abs_sub qTerm (certCdelta * dTerm)
    have hm1 : |certCdelta * dTerm| ≤ certCdelta * (3 / certT ^ 2) := by
      rw [abs_mul, abs_of_nonneg hCδ_nn]; exact mul_le_mul_of_nonneg_left hδ_bound hCδ_nn
    have hm2 : |certCG * gTerm| ≤ certCG * ((1 + 7 * certT) ^ 2 / certT ^ 2) := by
      rw [abs_mul, abs_of_nonneg hCG_nn]; exact mul_le_mul_of_nonneg_left hG_bound hCG_nn
    have hm3 : |certCR * rTerm| ≤ certCR * (121 / (400 * certT ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hCR_nn]; exact mul_le_mul_of_nonneg_left hR_bound hCR_nn
    have hBeq : 60 / certT ^ 2 + certCdelta * (3 / certT ^ 2) +
        certCG * ((1 + 7 * certT) ^ 2 / certT ^ 2) + certCR * (121 / (400 * certT ^ 2)) = certB := by
      unfold certB; ring
    linarith
  have hB_pos : 0 < certB := certificate_parameter_identities.2.2.2.1
  have hbounds := abs_le.mp hL_le_B
  refine ⟨hL_le_B, ?_, ?_⟩
  · unfold wordW
    exact div_nonneg (by linarith) (by linarith)
  · unfold wordW
    rw [div_le_one (by linarith)]
    linarith

end WordNormalization

section ReversibilizationKL

/-- Helper monotonicity on `[a, b]` from `HasDerivAt f (f' x) x` with `0 ≤ f' x` on `(a, b)`,
proved directly from Lagrange's mean value theorem `exists_hasDerivAt_eq_slope`. -/
lemma monotone_step_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · rcases exists_hasDerivAt_eq_slope f f' hlt hfc hff' with ⟨c, hc, hslope⟩
    have h0 : 0 ≤ (f b - f a) / (b - a) := by rw [← hslope]; exact hnonneg c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    have h1 := (div_nonneg_iff.mp h0)
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Scalar reversibilization KL inequality (Appendix E.5, eq. `eq:revbar-kl-bound`):**
For all `a, b > 0`:
`a log(2a/(a+b)) + b log(2b/(a+b)) ≤ (1/4)(a - b) log(a/b)`. -/
theorem reversibilization_scalar_kl_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) ≤
      (1 / 4 : ℝ) * (a - b) * Real.log (a / b) := by
  -- Reduce to `g(z) = -(2 + z) log(1 + z) - (2 - z) log(1 - z) ≥ 0` on `z ∈ [0, 1)`
  have hg_nonneg : ∀ z : ℝ, 0 ≤ z → z < 1 →
      0 ≤ -(2 + z) * Real.log (1 + z) - (2 - z) * Real.log (1 - z) := by
    intro z hz0 hz1
    let g : ℝ → ℝ := fun y => -(2 + y) * Real.log (1 + y) - (2 - y) * Real.log (1 - y)
    let g1 : ℝ → ℝ := fun y => 2 * y / (1 - y * y) - Real.log (1 + y) + Real.log (1 - y)
    let g2 : ℝ → ℝ := fun y => 4 * y ^ 2 / (1 - y * y) ^ 2
    have hg1_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z, HasDerivAt g1 (g2 x) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hz1
      have h1px : 0 < 1 + x := by linarith
      have h1mx : 0 < 1 - x := by linarith
      have hden : 0 < 1 - x * x := by nlinarith
      have h1px_ne : 1 + x ≠ 0 := ne_of_gt h1px
      have h1mx_ne : 1 - x ≠ 0 := ne_of_gt h1mx
      have hden_ne : 1 - x * x ≠ 0 := ne_of_gt hden
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hnum : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa only [mul_one] using hid.const_mul 2
      have hsq : HasDerivAt (fun y : ℝ => 1 - y * y) (-(2 * x)) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hid.mul hid)
        have hEq : 0 - (1 * x + x * 1) = -(2 * x) := by ring
        rw [← hEq]; exact h
      have hq : HasDerivAt (fun y : ℝ => 2 * y / (1 - y * y))
          ((2 * (1 - x * x) - 2 * x * (-(2 * x))) / (1 - x * x) ^ 2) x :=
        hnum.div hsq hden_ne
      have hlp : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((0 + 1) / (1 + x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).add hid).log h1px_ne
      have hlm : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub hid).log h1mx_ne
      have hcomb := (hq.sub hlp).add hlm
      have hEq : (2 * (1 - x * x) - 2 * x * -(2 * x)) / (1 - x * x) ^ 2 - (0 + 1) / (1 + x) +
          (0 - 1) / (1 - x) = g2 x := by
        dsimp only [g2]
        have h1 : (0 + 1) / (1 + x) - (0 - 1) / (1 - x) = 2 / (1 - x * x) := by
          have hmul : (1 + x) * (1 - x) = 1 - x * x := by ring
          rw [div_sub_div _ _ h1px_ne h1mx_ne, hmul]
          congr 1; ring
        have h2 : (2 * (1 - x * x) - 2 * x * -(2 * x)) / (1 - x * x) ^ 2 - 2 / (1 - x * x) =
            4 * x ^ 2 / (1 - x * x) ^ 2 := by
          have hsq_ne : (1 - x * x) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
          rw [div_sub_div _ _ hsq_ne hden_ne, div_eq_div_iff (mul_ne_zero hsq_ne hden_ne) hsq_ne]
          ring
        linarith
      rw [← hEq]; exact hcomb
    have hg1_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) z, 0 ≤ g1 x := by
      intro x hx
      have h0 : g1 0 = 0 := by
        dsimp only [g1]
        norm_num [Real.log_one]
      rw [← h0]
      refine monotone_step_of_hasDerivAt_nonneg (f' := g2) hx.1 ?_ ?_ ?_
      · intro y hy
        exact (hg1_deriv y ⟨hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt
      · intro y hy
        exact hg1_deriv y ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩
      · intro y _
        dsimp only [g2]
        positivity
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z, HasDerivAt g (g1 x) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hz1
      have h1px_ne : 1 + x ≠ 0 := ne_of_gt (by linarith)
      have h1mx_ne : 1 - x ≠ 0 := ne_of_gt (by linarith)
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have ha1 : HasDerivAt (fun y : ℝ => -(2 + y)) (-1) x := by
        have h := ((hasDerivAt_const x (2 : ℝ)).add hid).neg
        have hEq : -(0 + 1 : ℝ) = -1 := by ring
        rw [← hEq]; exact h
      have ha2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((0 + 1) / (1 + x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).add hid).log h1px_ne
      have hb1 : HasDerivAt (fun y : ℝ => 2 - y) (-1) x := by
        have h := (hasDerivAt_const x (2 : ℝ)).sub hid
        have hEq : (0 - 1 : ℝ) = -1 := by ring
        rw [← hEq]; exact h
      have hb2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub hid).log h1mx_ne
      have hcomb := (ha1.mul ha2).sub (hb1.mul hb2)
      have hEq : (-1 * Real.log (1 + x) + -(2 + x) * ((0 + 1) / (1 + x))) -
          (-1 * Real.log (1 - x) + (2 - x) * ((0 - 1) / (1 - x))) = g1 x := by
        dsimp only [g1]
        have hfrac : -(2 + x) * ((0 + 1) / (1 + x)) - (2 - x) * ((0 - 1) / (1 - x)) =
            2 * x / (1 - x * x) := by
          have h1 : -(2 + x) * ((0 + 1) / (1 + x)) = -(2 + x) / (1 + x) := by ring
          have h2 : (2 - x) * ((0 - 1) / (1 - x)) = -(2 - x) / (1 - x) := by ring
          rw [h1, h2, div_sub_div _ _ h1px_ne h1mx_ne]
          have hmul : (1 + x) * (1 - x) = 1 - x * x := by ring
          rw [hmul]
          congr 1; ring
        linarith
      rw [← hEq]; exact hcomb
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      norm_num [Real.log_one]
    have hle : g 0 ≤ g z := by
      refine monotone_step_of_hasDerivAt_nonneg (f' := g1) hz0 ?_ ?_ ?_
      · intro y hy
        exact (hg_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy
        exact hg_deriv y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      · intro y hy
        exact hg1_nonneg y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    linarith
  -- Apply `hg_nonneg` to `z = |a - b| / (a + b) ∈ [0, 1)`
  have hmain_ge : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ x →
      x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y)) ≤
        (1 / 4 : ℝ) * (x - y) * Real.log (x / y) := by
    intro x y hx hy hyx
    set s := x + y
    have hs : 0 < s := by dsimp only [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs
    set z := (x - y) / s
    have hz0 : 0 ≤ z := div_nonneg (by linarith) (le_of_lt hs)
    have hz1 : z < 1 := by
      dsimp only [z, s]
      rw [div_lt_one hs]
      linarith
    have h1pz : 1 + z = 2 * x / s := by
      dsimp only [z, s]
      rw [one_add_div hs_ne]
      congr 1; ring
    have h1mz : 1 - z = 2 * y / s := by
      dsimp only [z, s]
      rw [one_sub_div hs_ne]
      congr 1; ring
    have hdiv_eq : x / y = (1 + z) / (1 - z) := by
      rw [h1pz, h1mz, div_eq_div_iff (ne_of_gt hy) (ne_of_gt (div_pos (by linarith) hs))]
      ring
    have hx_eq : x = s / 2 * (1 + z) := by
      rw [h1pz, div_mul_div_comm, eq_div_iff (ne_of_gt (by linarith : (0 : ℝ) < 2 * s))]
      ring
    have hy_eq : y = s / 2 * (1 - z) := by
      rw [h1mz, div_mul_div_comm, eq_div_iff (ne_of_gt (by linarith : (0 : ℝ) < 2 * s))]
      ring
    have hxy_eq : x - y = s * z := by
      dsimp only [z]
      exact (mul_div_cancel₀ (x - y) hs_ne).symm
    have hlog_div : Real.log (x / y) = Real.log (1 + z) - Real.log (1 - z) := by
      rw [hdiv_eq, Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hdiff : (1 / 4 : ℝ) * (x - y) * Real.log (x / y) -
        (x * Real.log (2 * x / s) + y * Real.log (2 * y / s)) =
        (s / 4) * (-(2 + z) * Real.log (1 + z) - (2 - z) * Real.log (1 - z)) := by
      rw [← h1pz, ← h1mz, hlog_div, hxy_eq]
      nth_rw 1 [hx_eq]
      nth_rw 1 [hy_eq]
      ring
    have hnn := mul_nonneg (by linarith : 0 ≤ s / 4) (hg_nonneg z hz0 hz1)
    linarith
  rcases le_total b a with hba | hab
  · exact hmain_ge a b ha hb hba
  · have h := hmain_ge b a hb ha hab
    have hsym_r : (1 / 4 : ℝ) * (b - a) * Real.log (b / a) =
        (1 / 4 : ℝ) * (a - b) * Real.log (a / b) := by
      have hlog : Real.log (b / a) = -Real.log (a / b) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog]; ring
    have hsym_l : b * Real.log (2 * b / (b + a)) + a * Real.log (2 * a / (b + a)) =
        a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) := by
      rw [add_comm b a]; ring
    linarith

/-- Finite-interval reversibilization KL upper bound for any finite CTMC `(Q, π)`
(eqs. `eq:revbar-kl`--`eq:revbar-kl-bound`). -/
theorem reversibilization_ctmc_kl_le {Ω : Type*} [Fintype Ω]
    (Q : Ω → Ω → ℝ) (π : Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (T / 2) * ∑ i : Ω, ∑ j : Ω,
      (if 0 < π i * Q i j ∧ 0 < π j * Q j i then
        π i * Q i j * Real.log (2 * (π i * Q i j) / (π i * Q i j + π j * Q j i)) +
        π j * Q j i * Real.log (2 * (π j * Q j i) / (π i * Q i j + π j * Q j i))
      else 0) ≤
    T * entropyProduction Q π / 4 := by
  unfold entropyProduction
  have hsum : ∑ i : Ω, ∑ j : Ω,
      (if 0 < π i * Q i j ∧ 0 < π j * Q j i then
        π i * Q i j * Real.log (2 * (π i * Q i j) / (π i * Q i j + π j * Q j i)) +
        π j * Q j i * Real.log (2 * (π j * Q j i) / (π i * Q i j + π j * Q j i))
      else 0) ≤
      (1 / 4 : ℝ) * ∑ i : Ω, ∑ j : Ω,
      (if 0 < π i * Q i j ∧ 0 < π j * Q j i then
        (π i * Q i j - π j * Q j i) * Real.log ((π i * Q i j) / (π j * Q j i))
      else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · have h1 := reversibilization_scalar_kl_le h.1 h.2
      rw [mul_assoc (1 / 4 : ℝ)] at h1
      exact h1
    · rw [mul_zero]
  nlinarith

/-- **Theorem 3.5 assembly (Separation, cylinder-metric gap, and dissipation floor):**
Given `E_P L_obs ≥ 1/25` on the target law and `E_{P'} L_obs ≤ 1/96` on an equilibrium law `P'`,
the normalized score `W = (L_obs + B) / (2 B)` satisfies `E_P W ≥ c + η` and `E_{P'} W ≤ c`.
Consequently any total-variation bound `tv ≥ E_P W - E_{P'} W` yields `tv ≥ η`, cylinder metric
gap `2^{-m_0} η > 0`, and—combined with Pinsker and reversibilization `tv ≤ √(T σ / 8)`—the
explicit entropy-production floor `σ ≥ 8 η^2 / T > 0`. -/
theorem certificate_separation_and_dissipation_floor
    {EL_target EL_eq tv σ : ℝ} {m0 : ℕ}
    (hTarget : (1 / 25 : ℝ) ≤ EL_target)
    (hEq : EL_eq ≤ (1 / 96 : ℝ))
    (htv : (EL_target + certB) / (2 * certB) - (EL_eq + certB) / (2 * certB) ≤ tv)
    (hpinsker : tv ≤ Real.sqrt (certSpanT * σ / 8))
    (hσ_nonneg : 0 ≤ σ) :
    let EW_target := (EL_target + certB) / (2 * certB)
    let EW_eq := (EL_eq + certB) / (2 * certB)
    certC + certEta ≤ EW_target ∧
    EW_eq ≤ certC ∧
    certEta ≤ tv ∧
    0 < (2 : ℝ)⁻¹ ^ m0 * certEta ∧
    (2 : ℝ)⁻¹ ^ m0 * certEta ≤ (2 : ℝ)⁻¹ ^ m0 * tv ∧
    0 < certDissipationFloor ∧
    certDissipationFloor ≤ σ := by
  intro EW_target EW_eq
  have hparams := certificate_parameter_identities
  have hB_pos : 0 < certB := hparams.2.2.2.1
  have hC_eq : certC = (1 / 96 + certB) / (2 * certB) := hparams.2.2.2.2.1
  have hEta_eq : certEta = (1 / 25 + certB) / (2 * certB) - certC := hparams.2.2.2.2.2.1
  have hEta_pos : 0 < certEta := hparams.2.2.2.2.2.2.1
  have hT_pos : 0 < certSpanT := by dsimp only [certSpanT, certH, certT]; norm_num
  have hW_target : certC + certEta ≤ EW_target := by
    have h1 : certC + certEta = (1 / 25 + certB) / (2 * certB) := by linarith
    rw [h1]
    dsimp only [EW_target]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hW_eq : EW_eq ≤ certC := by
    rw [hC_eq]
    dsimp only [EW_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hη_le_tv : certEta ≤ tv := by linarith
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ m0 := pow_pos (by norm_num) m0
  have hfloor_pos : 0 < certDissipationFloor := by
    unfold certDissipationFloor
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hEta_pos)) hT_pos
  have hfloor_le : certDissipationFloor ≤ σ := by
    have hsq : certEta ^ 2 ≤ certSpanT * σ / 8 := by
      have h1 : certEta ^ 2 ≤ (Real.sqrt (certSpanT * σ / 8)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hEta_pos) (le_trans hη_le_tv hpinsker) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    unfold certDissipationFloor
    rw [div_le_iff₀ hT_pos]
    linarith
  exact ⟨hW_target, hW_eq, hη_le_tv, mul_pos hpow_pos hEta_pos,
    mul_le_mul_of_nonneg_left hη_le_tv (le_of_lt hpow_pos), hfloor_pos, hfloor_le⟩

end ReversibilizationKL

end

end CompletePositivityRealizations
