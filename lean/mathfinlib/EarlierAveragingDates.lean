/-
Copyright (c) 2027 Hamada Samalous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamada Samalous
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Laws.Strassen
public import Mathlib.Probability.Martingale.Basic
import MathFinLib.Probability.Laws.MartingaleCouplingApproximation
import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Earlier averaging dates in the robust price of an Asian option

Let `X` be a martingale and `s ≤ t ≤ T`. A convex payoff of the average `a X_s + b X_T` is at most
as expensive as the same payoff of `a y + b z` under some martingale coupling of the laws of `X_t`
and `X_T`, and one coupling serves all convex payoffs at once. So the two-date optimiser for the
quoted dates `t` and `T` also covers every averaging date before `t`. This is Conjecture 5.4 of
Stebegg. The laws are general, and the expectations may be `+∞`.

The proof exchanges final prices between two copies of the path. Let `(Y, Z)` and `(Y', Z')` be two
copies of `(X_t, X_T)` that are independent given `X_s`.

* By Jensen's inequality `a X_s + b Z` is at most as expensive as `a Y' + b Z`.
* Where `Y < Y'` and `Z < Z'`, a coin decides whether the final prices stay where they are or change
  places; where the order is the opposite, they change places. The coin depends on `(Y, Y')` only,
  and it is chosen such that both copies are martingales again.
* The higher price at `t` then meets the higher final price, so by convexity no payoff loses, and
  the laws of `X_t` and `X_T` have not changed.

## Main results

* `exists_isMartingaleCoupling_erealIntegral_le`: one martingale coupling for all convex
  payoffs.
* `asian_twoDate_optimiser_dominates`: an optimiser for the two quoted dates dominates every earlier
  averaging date (Stebegg's Conjecture 5.4).

## References

* [F. Stebegg, *Model-independent pricing of Asian options via optimal martingale
  transport*][Stebegg2014], Conjecture 5.4
* [H. Samalous, *Model-independent price bounds for Asian options with several
  maturities*][Samalous2026], Corollary 1 and Lemmas 1 and 2
* [B. Rubtsov, *Earlier averaging dates in the robust pricing of Asian options*][Rubtsov2026],
  Theorem 1, an independent proof with monotone martingale kernels

## Tags

Asian option, martingale optimal transport, martingale coupling, convex order, robust pricing,
MSC 91G20, MSC 60G42, MSC 49Q22, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

/-! ### Convex functions and extended expectations -/

/-- The increments of a convex function over intervals of the same length increase. -/
private lemma convex_cross {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {u u' v v' : ℝ} (hu : u ≤ u')
    (hv : v ≤ v') : φ (u' + v) + φ (u + v') ≤ φ (u + v) + φ (u' + v') := by
  rcases hu.eq_or_lt with rfl | hu
  · linarith
  have hd : 0 < (u' - u) + (v' - v) := by linarith
  have ha : 0 ≤ (v' - v) / ((u' - u) + (v' - v)) := div_nonneg (sub_nonneg.2 hv) hd.le
  have hb : 0 ≤ (u' - u) / ((u' - u) + (v' - v)) := div_nonneg (sub_nonneg.2 hu.le) hd.le
  have hab : (v' - v) / ((u' - u) + (v' - v)) + (u' - u) / ((u' - u) + (v' - v)) = 1 := by
    field_simp; ring
  have h1 := hφ.2 (mem_univ (u + v)) (mem_univ (u' + v')) ha hb hab
  have h2 := hφ.2 (mem_univ (u + v)) (mem_univ (u' + v')) hb ha (by rw [add_comm]; exact hab)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (v' - v) / ((u' - u) + (v' - v)) * (u + v) +
      (u' - u) / ((u' - u) + (v' - v)) * (u' + v') = u' + v := by field_simp; ring
  have e2 : (u' - u) / ((u' - u) + (v' - v)) * (u + v) +
      (v' - v) / ((u' - u) + (v' - v)) * (u' + v') = u + v' := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 (A : ℝ) : (v' - v) / ((u' - u) + (v' - v)) * A +
      (u' - u) / ((u' - u) + (v' - v)) * A = A := by rw [← add_mul, hab, one_mul]
  linarith [h3 (φ (u + v)), h3 (φ (u' + v'))]

/-- The extended expectation of a nonnegative function plus an integrable one. -/
private lemma erealIntegral_add_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → ℝ} (hg : AEMeasurable g P) (hg0 : ∀ ω, 0 ≤ g ω) (hh : Integrable h P) :
    erealIntegral P (fun ω ↦ ((g ω + h ω : ℝ) : EReal)) =
      ((∫⁻ ω, ENNReal.ofReal (g ω) ∂P : ℝ≥0∞) : EReal) + ((∫ ω, h ω ∂P : ℝ) : EReal) := by
  have hn : ∫⁻ ω, ENNReal.ofReal (-h ω) ∂P ≠ ∞ := hh.neg.lintegral_lt_top.ne
  by_cases hi : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P = ∞
  · have h1 : ∫⁻ ω, ENNReal.ofReal (g ω + h ω) ∂P = ∞ := by
      by_contra hne
      refine absurd ?_ (ENNReal.add_ne_top.2 ⟨hne, hn⟩)
      have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (-h ω)) P :=
        hh.1.aemeasurable.neg.ennreal_ofReal
      rw [← top_le_iff, ← hi, ← lintegral_add_right' _ hm]
      refine lintegral_mono fun ω ↦ ?_
      calc ENNReal.ofReal (g ω) = ENNReal.ofReal ((g ω + h ω) + -h ω) := by ring_nf
        _ ≤ _ := ENNReal.ofReal_add_le
    have h2 : ∫⁻ ω, ENNReal.ofReal (-(g ω + h ω)) ∂P ≠ ∞ := by
      refine ((lintegral_mono fun ω ↦ ?_).trans_lt hn.lt_top).ne
      exact ENNReal.ofReal_le_ofReal (by linarith [hg0 ω])
    have h3 : erealIntegral P (fun ω ↦ ((g ω + h ω : ℝ) : EReal)) =
        ((∫⁻ ω, ENNReal.ofReal (g ω + h ω) ∂P : ℝ≥0∞) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-(g ω + h ω)) ∂P : ℝ≥0∞) : EReal) := rfl
    rw [h3, h1, hi, EReal.coe_ennreal_top]
    lift ∫⁻ ω, ENNReal.ofReal (-(g ω + h ω)) ∂P to NNReal using h2 with c
    rw [EReal.top_add_coe]
    exact EReal.top_sub_coe c
  · have hgi : Integrable g P := by
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall hg0)]
      exact lt_top_iff_ne_top.2 hi
    have h3 : Integrable (fun ω ↦ g ω + h ω) P := hgi.add hh
    rw [erealIntegral_coe h3, integral_add hgi hh, EReal.coe_add,
      ← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall hg0),
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hg0)]

/-- Jensen's inequality for a nonnegative convex function, whether or not its mean is finite. -/
private lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hφ0 : ∀ s, 0 ≤ φ s)
    {f : α → ℝ} (hf : Integrable f ρ) :
    ENNReal.ofReal (φ (∫ x, f x ∂ρ)) ≤ ∫⁻ x, ENNReal.ofReal (φ (f x)) ∂ρ := by
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  by_cases hi : ∫⁻ x, ENNReal.ofReal (φ (f x)) ∂ρ = ∞
  · rw [hi]; exact le_top
  have hg : Integrable (fun x ↦ φ (f x)) ρ := by
    refine ⟨hc.comp_aestronglyMeasurable hf.1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ hφ0 _)]
    exact lt_top_iff_ne_top.2 hi
  rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun x ↦ hφ0 _)]
  exact ENNReal.ofReal_le_ofReal (hφ.map_integral_le hc.continuousOn isClosed_univ
    (.of_forall fun x ↦ mem_univ _) hf hg)

/-! ### The exchange

Here `N` is the joint law of `((y, z), (y', z'))`: two copies of the prices at two dates. -/

section Exchange

variable {N : Measure ((ℝ × ℝ) × (ℝ × ℝ))}

/-- Changing the places of the two copies in an integral. -/
private lemma swap_setIntegral (hsw : N.map Prod.swap = N) (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (B : Set (ℝ × ℝ)) :
    ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, F ω ∂N =
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' (Prod.swap ⁻¹' B), F ω.swap ∂N := by
  have h : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → _) N N := ⟨measurable_swap, hsw⟩
  exact (h.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F _).symm

private lemma swap_lintegral (hsw : N.map Prod.swap = N) (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂N = ∫⁻ ω, F ω.swap ∂N := by
  have h : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → _) N N := ⟨measurable_swap, hsw⟩
  exact (h.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding F).symm

private lemma swap_integrable (hsw : N.map Prod.swap = N) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : Integrable F N) :
    Integrable (fun ω ↦ F ω.swap) N := by
  have h : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → _) N N := ⟨measurable_swap, hsw⟩
  exact (h.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hF

/-- What holds for the first copy holds for the second. -/
private lemma swap_mean (hsw : N.map Prod.swap = N)
    (hm : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.2 ∂N =
        ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.1 ∂N)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.2.2 ∂N =
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.2.1 ∂N := by
  rw [swap_setIntegral hsw (fun ω ↦ ω.2.2) B, swap_setIntegral hsw (fun ω ↦ ω.2.1) B]
  exact hm _ (measurable_swap hB)

/-- The information in the two earlier prices. -/
private abbrev early : MeasurableSpace ((ℝ × ℝ) × (ℝ × ℝ)) :=
  MeasurableSpace.comap (fun ω ↦ (ω.1.1, ω.2.1)) inferInstance

/-- The coin: `c ω` is the probability with which the two later prices stay where they are. It does
not depend on the order of the copies, it is positive only where the prices are ordered in the same
way at both dates (or the earlier prices agree), and on average the exchange makes up exactly for
the difference of the earlier prices. -/
private lemma exists_coin [IsProbabilityMeasure N] (hsw : N.map Prod.swap = N)
    (hy : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.1) N)
    (hz : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) N)
    (hm : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.2 ∂N =
        ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.1 ∂N) :
    ∃ c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable c ∧ (∀ ω, 0 ≤ c ω) ∧ (∀ ω, c ω ≤ 1) ∧
      (∀ ω, c ω.swap = c ω) ∧
      (∀ ω, c ω ≠ 0 → (ω.1.1 ≤ ω.2.1 ∧ ω.1.2 ≤ ω.2.2) ∨ (ω.2.1 ≤ ω.1.1 ∧ ω.2.2 ≤ ω.1.2) ∨
        ω.1.1 = ω.2.1) ∧
      ∀ B : Set (ℝ × ℝ), MeasurableSet B →
        ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N =
          ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, (ω.2.1 - ω.1.1) ∂N := by
  classical
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun ω ↦ (ω.1.1, ω.2.1) with hG
  have hGm : Measurable G := by fun_prop
  have hmle : early ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × (ℝ × ℝ))) := hGm.comap_le
  have hy' : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1) N := swap_integrable hsw hy
  have hz' : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2) N := swap_integrable hsw hz
  have hm' : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in G ⁻¹' B, ω.2.2 ∂N = ∫ ω in G ⁻¹' B, ω.2.1 ∂N := swap_mean hsw hm
  have hzz : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2 - ω.1.2) N := hz'.sub hz
  have hyy : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1 - ω.1.1) N := hy'.sub hy
  set pos : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ max (ω.2.2 - ω.1.2) 0 with hpos
  have hposi : Integrable pos N := hzz.pos_part
  set e : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := N[pos | early] with he
  have hdm : Measurable[early] fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1 - ω.1.1 :=
    (measurable_snd.sub measurable_fst).comp (comap_measurable G)
  have hdiff : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1 - ω.1.1) =ᵐ[N]
      N[fun ω ↦ ω.2.2 - ω.1.2 | early] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmle hzz (fun _ _ _ ↦ hyy.integrableOn) ?_
      hdm.stronglyMeasurable.aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ -
    rw [integral_sub hy'.integrableOn hy.integrableOn,
      integral_sub hz'.integrableOn hz.integrableOn,
      hm B hB, hm' B hB]
  have hle : ∀ᵐ ω ∂N, ω.2.1 - ω.1.1 ≤ e ω := by
    filter_upwards [hdiff, condExp_mono (m := early) hzz hposi (.of_forall fun ω ↦ le_max_left _ _)]
      with ω h1 h2
    exact h1.le.trans h2
  have hem : StronglyMeasurable[early] e := stronglyMeasurable_condExp
  set θ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ max 0 (min 1 ((ω.2.1 - ω.1.1) / e ω)) with hθ
  have hθ0 : ∀ ω, 0 ≤ θ ω := fun ω ↦ le_max_left _ _
  have hθ1 : ∀ ω, θ ω ≤ 1 := fun ω ↦ max_le zero_le_one (min_le_left _ _)
  have hθmm : Measurable[early] θ :=
    measurable_const.max (measurable_const.min (hdm.div hem.measurable))
  have hθm : Measurable θ := hθmm.mono hmle le_rfl
  have hθe : ∀ᵐ ω ∂N, ω.1.1 < ω.2.1 → θ ω * e ω = ω.2.1 - ω.1.1 := by
    filter_upwards [hle] with ω h hlt
    have h0 : 0 < ω.2.1 - ω.1.1 := sub_pos.2 hlt
    have he0 : 0 < e ω := h0.trans_le h
    have h1 : (ω.2.1 - ω.1.1) / e ω ≤ 1 := (div_le_one he0).2 h
    simp only [hθ, min_eq_right h1, max_eq_right (div_nonneg h0.le he0.le)]
    field_simp
  let c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦
    if ω.1.1 = ω.2.1 then 1
    else if ω.1.1 < ω.2.1 then (if ω.1.2 < ω.2.2 then θ ω else 0)
    else (if ω.2.2 < ω.1.2 then θ ω.swap else 0)
  have hcm : Measurable c := by
    refine Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ ?_)
    · exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) hθm measurable_const
    · exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (hθm.comp measurable_swap)
        measurable_const
  have hc0 : ∀ ω, 0 ≤ c ω := by
    intro ω
    simp only [c]
    split_ifs <;> first | exact zero_le_one | exact hθ0 _ | exact le_rfl
  have hc1 : ∀ ω, c ω ≤ 1 := by
    intro ω
    simp only [c]
    split_ifs <;> first | exact le_rfl | exact hθ1 _ | exact zero_le_one
  have hcs : ∀ ω, c ω.swap = c ω := by
    intro ω
    simp only [c, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
    rcases lt_trichotomy ω.1.1 ω.2.1 with h | h | h
    · simp only [h.ne', h.not_gt, h.ne, h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
    · simp only [h.ne', h.not_gt, h.ne, h, ↓reduceIte]
  have hci : Integrable (fun ω ↦ c ω * (ω.2.2 - ω.1.2)) N :=
    hzz.bdd_mul hcm.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hc1 ω)
  have hθpos : Integrable (θ * pos) N :=
    hposi.bdd_mul hθm.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ0 ω)]; exact hθ1 ω)
  -- the earlier price of the first copy is lower
  have key : ∀ B : Set (ℝ × ℝ), MeasurableSet B → (∀ p ∈ B, p.1 < p.2) →
      ∫ ω in G ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N = ∫ ω in G ⁻¹' B, (ω.2.1 - ω.1.1) ∂N := by
    intro B hB hlt
    have hs : MeasurableSet[early] (G ⁻¹' B) := ⟨B, hB, rfl⟩
    calc ∫ ω in G ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N = ∫ ω in G ⁻¹' B, (θ * pos) ω ∂N := by
          refine setIntegral_congr_fun (hmle _ hs) fun ω hω ↦ ?_
          have h : ω.1.1 < ω.2.1 := hlt _ hω
          simp only [c, Pi.mul_apply, hpos, h.ne, h, ↓reduceIte]
          split_ifs with h2
          · rw [max_eq_left (sub_nonneg.2 h2.le)]
          · rw [max_eq_right (sub_nonpos.2 (not_lt.1 h2)), zero_mul, mul_zero]
      _ = ∫ ω in G ⁻¹' B, (N[θ * pos | early]) ω ∂N := (setIntegral_condExp hmle hθpos hs).symm
      _ = ∫ ω in G ⁻¹' B, (θ * e) ω ∂N := by
          refine setIntegral_congr_ae (hmle _ hs) ?_
          filter_upwards [condExp_stronglyMeasurable_mul_of_bound hmle hθmm.stronglyMeasurable
            hposi 1 (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hθ0 ω)]; exact hθ1 ω)] with ω h _ using h
      _ = _ := by
          refine setIntegral_congr_ae (hmle _ hs) ?_
          filter_upwards [hθe] with ω h hω using h (hlt _ hω)
  -- it is higher
  have key' : ∀ B : Set (ℝ × ℝ), MeasurableSet B → (∀ p ∈ B, p.2 < p.1) →
      ∫ ω in G ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N = ∫ ω in G ⁻¹' B, (ω.2.1 - ω.1.1) ∂N := by
    intro B hB hlt
    have h := key (Prod.swap ⁻¹' B) (measurable_swap hB) fun p hp ↦ hlt _ hp
    have h1 := swap_setIntegral hsw (fun ω ↦ c ω * (ω.2.2 - ω.1.2)) B
    have h2 := swap_setIntegral hsw (fun ω ↦ ω.2.1 - ω.1.1) B
    rw [h1, h2]
    have e1 : ∀ ω : (ℝ × ℝ) × (ℝ × ℝ), c ω.swap * (ω.swap.2.2 - ω.swap.1.2) =
        -(c ω * (ω.2.2 - ω.1.2)) := fun ω ↦ by
      rw [hcs, Prod.fst_swap, Prod.snd_swap]; ring
    have e2 : ∀ ω : (ℝ × ℝ) × (ℝ × ℝ), ω.swap.2.1 - ω.swap.1.1 = -(ω.2.1 - ω.1.1) := fun ω ↦ by
      rw [Prod.fst_swap, Prod.snd_swap]; ring
    simp_rw [e1, e2, integral_neg]
    rw [neg_inj]
    exact h
  -- they agree
  have key0 : ∀ B : Set (ℝ × ℝ), MeasurableSet B → (∀ p ∈ B, p.1 = p.2) →
      ∫ ω in G ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N = ∫ ω in G ⁻¹' B, (ω.2.1 - ω.1.1) ∂N := by
    intro B hB heq
    have h1 : ∫ ω in G ⁻¹' B, c ω * (ω.2.2 - ω.1.2) ∂N = ∫ ω in G ⁻¹' B, (ω.2.2 - ω.1.2) ∂N := by
      refine setIntegral_congr_fun (hGm hB) fun ω hω ↦ ?_
      have h : ω.1.1 = ω.2.1 := heq _ hω
      simp only [c, h, ↓reduceIte, one_mul]
    rw [h1, integral_sub hy'.integrableOn hy.integrableOn,
      integral_sub hz'.integrableOn hz.integrableOn,
      hm B hB, hm' B hB]
  refine ⟨c, hcm, hc0, hc1, hcs, ?_, ?_⟩
  · intro ω hω
    rcases lt_trichotomy ω.1.1 ω.2.1 with h | h | h
    · simp only [c, h.ne, h, ↓reduceIte] at hω
      split_ifs at hω with h2
      · exact .inl ⟨h.le, h2.le⟩
      · exact absurd rfl hω
    · exact .inr (.inr h)
    · simp only [c, h.ne', h.not_gt, ↓reduceIte] at hω
      split_ifs at hω with h2
      · exact .inr (.inl ⟨h.le, h2.le⟩)
      · exact absurd rfl hω
  · intro B hB
    have hl : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hg : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have split : ∀ F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Integrable F N → ∫ ω in G ⁻¹' B, F ω ∂N =
        ∫ ω in G ⁻¹' (B ∩ {p | p.1 < p.2}), F ω ∂N +
          (∫ ω in G ⁻¹' ((B \ {p | p.1 < p.2}) ∩ {p | p.2 < p.1}), F ω ∂N +
          ∫ ω in G ⁻¹' ((B \ {p | p.1 < p.2}) \ {p | p.2 < p.1}), F ω ∂N) := by
      intro F hF
      have h1 := integral_inter_add_sdiff (s := G ⁻¹' B) (hGm hl) hF.integrableOn
      have h2 := integral_inter_add_sdiff (s := G ⁻¹' (B \ {p | p.1 < p.2})) (hGm hg)
        hF.integrableOn
      exact h1.symm.trans (congrArg _ h2.symm)
    rw [split _ hci, split _ hyy, key _ (hB.inter hl) fun p hp ↦ hp.2,
      key' _ ((hB.diff hl).inter hg) fun p hp ↦ hp.2,
      key0 _ ((hB.diff hl).diff hg) fun p hp ↦ le_antisymm (not_lt.1 hp.2) (not_lt.1 hp.1.2)]

/-- The new joint law of the earlier and the later price: the later price of the first copy is kept
with probability `c`, and otherwise the later price of the second copy takes its place. -/
private noncomputable def mixLaw (N : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) :
    Measure (ℝ × ℝ) :=
  (N.withDensity fun ω ↦ ENNReal.ofReal (c ω)).map (fun ω ↦ (ω.1.1, ω.1.2)) +
  (N.withDensity fun ω ↦ ENNReal.ofReal (1 - c ω)).map (fun ω ↦ (ω.1.1, ω.2.2))

private lemma lintegral_mixLaw {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hc : Measurable c) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, f p ∂(mixLaw N c) =
      ∫⁻ ω, (ENNReal.ofReal (c ω) * f (ω.1.1, ω.1.2) +
        ENNReal.ofReal (1 - c ω) * f (ω.1.1, ω.2.2)) ∂N := by
  have hc1 : Measurable fun ω ↦ ENNReal.ofReal (c ω) := by fun_prop
  have hc2 : Measurable fun ω ↦ ENNReal.ofReal (1 - c ω) := by fun_prop
  have hf1 : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (ω.1.1, ω.1.2) := by fun_prop
  have hf2 : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (ω.1.1, ω.2.2) := by fun_prop
  rw [mixLaw, lintegral_add_measure, lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hc1 hf1,
    lintegral_withDensity_eq_lintegral_mul _ hc2 hf2,
    ← lintegral_add_left (hc1.mul hf1)]
  rfl

private lemma integral_mixLaw {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hc : Measurable c) (h0 : ∀ ω, 0 ≤ c ω)
    (h1 : ∀ ω, c ω ≤ 1) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg1 : Integrable (fun ω ↦ g (ω.1.1, ω.1.2)) N)
    (hg2 : Integrable (fun ω ↦ g (ω.1.1, ω.2.2)) N) :
    Integrable g (mixLaw N c) ∧ ∫ p, g p ∂(mixLaw N c) =
      ∫ ω, (c ω * g (ω.1.1, ω.1.2) + (1 - c ω) * g (ω.1.1, ω.2.2)) ∂N := by
  have hc1 : Measurable fun ω ↦ ENNReal.ofReal (c ω) := by fun_prop
  have hc2 : Measurable fun ω ↦ ENNReal.ofReal (1 - c ω) := by fun_prop
  have hi1 : Integrable (fun ω ↦ c ω * g (ω.1.1, ω.1.2)) N :=
    hg1.bdd_mul hc.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω)
  have hi2 : Integrable (fun ω ↦ (1 - c ω) * g (ω.1.1, ω.2.2)) N :=
    hg2.bdd_mul (measurable_const.sub hc).aestronglyMeasurable (c := 1) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (h1 ω))]; linarith [h0 ω])
  have e1 : ∀ ω, (ENNReal.ofReal (c ω)).toReal • g (ω.1.1, ω.1.2) =
      c ω * g (ω.1.1, ω.1.2) := fun ω ↦ by
    rw [ENNReal.toReal_ofReal (h0 ω), smul_eq_mul]
  have e2 : ∀ ω, (ENNReal.ofReal (1 - c ω)).toReal • g (ω.1.1, ω.2.2) =
      (1 - c ω) * g (ω.1.1, ω.2.2) := fun ω ↦ by
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (h1 ω)), smul_eq_mul]
  have hj1 : Integrable g ((N.withDensity fun ω ↦ ENNReal.ofReal (c ω)).map
      fun ω ↦ (ω.1.1, ω.1.2)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (by fun_prop),
      integrable_withDensity_iff_integrable_smul' hc1 (.of_forall fun ω ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply, e1]
    exact hi1
  have hj2 : Integrable g ((N.withDensity fun ω ↦ ENNReal.ofReal (1 - c ω)).map
      fun ω ↦ (ω.1.1, ω.2.2)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (by fun_prop),
      integrable_withDensity_iff_integrable_smul' hc2 (.of_forall fun ω ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply, e2]
    exact hi2
  refine ⟨hj1.add_measure hj2, ?_⟩
  rw [mixLaw, integral_add_measure hj1 hj2, integral_map (by fun_prop) hg.aestronglyMeasurable,
    integral_map (by fun_prop) hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hc1 (.of_forall fun ω ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hc2 (.of_forall fun ω ↦ ENNReal.ofReal_lt_top),
    integral_add hi1 hi2]
  simp only [e1, e2]

/-- The exchange. Let the two copies be interchangeable, and let the later price of each copy be
fair given both earlier prices. Then there is a one-step martingale with the same two laws for which
the sum of its own two prices is at least as expensive as the sum of the later price and the earlier
price of the other copy, for every nonnegative convex payoff. -/
private lemma exchange [IsProbabilityMeasure N] (hsw : N.map Prod.swap = N)
    (hy : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.1) N)
    (hz : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) N)
    (hm : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.2 ∂N =
        ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.1 ∂N) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCoupling (N.map fun ω ↦ ω.1.1) (N.map fun ω ↦ ω.1.2) π ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → (∀ s, 0 ≤ φ s) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ∫⁻ ω, ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)) ∂N ≤
          ∫⁻ p, ENNReal.ofReal (φ (a * p.1 + b * p.2)) ∂π := by
  obtain ⟨c, hcm, hc0, hc1, hcs, hco, hce⟩ := exists_coin hsw hy hz hm
  have hm' := swap_mean hsw hm
  have hy' : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1) N := swap_integrable hsw hy
  have hz' : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2) N := swap_integrable hsw hz
  have hone : ∀ ω, ENNReal.ofReal (c ω) + ENNReal.ofReal (1 - c ω) = 1 := fun ω ↦ by
    rw [← ENNReal.ofReal_add (hc0 ω) (sub_nonneg.2 (hc1 ω)), add_sub_cancel, ENNReal.ofReal_one]
  have hfst : (mixLaw N c).map Prod.fst = N.map fun ω ↦ ω.1.1 := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf measurable_fst, lintegral_map hf (by fun_prop),
      lintegral_mixLaw hcm (f := fun p ↦ f p.1) (by fun_prop)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← add_mul, hone, one_mul]
  have hsnd : (mixLaw N c).map Prod.snd = N.map fun ω ↦ ω.1.2 := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have h1 : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (c ω) * f ω.1.2 := by fun_prop
    rw [lintegral_map hf measurable_snd, lintegral_map hf (by fun_prop),
      lintegral_mixLaw hcm (f := fun p ↦ f p.2) (by fun_prop), lintegral_add_left h1,
      swap_lintegral hsw fun ω ↦ ENNReal.ofReal (1 - c ω) * f ω.2.2, ← lintegral_add_left h1]
    refine lintegral_congr fun ω ↦ ?_
    rw [hcs, Prod.snd_swap, ← add_mul, hone, one_mul]
  have hprob : IsProbabilityMeasure (mixLaw N c) := by
    refine ⟨?_⟩
    have h : (mixLaw N c).map Prod.fst univ = 1 := by
      rw [hfst, Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]
    rwa [Measure.map_apply measurable_fst .univ, preimage_univ] at h
  have hfi : Integrable (Prod.fst : ℝ × ℝ → ℝ) (mixLaw N c) :=
    (integral_mixLaw hcm hc0 hc1 measurable_fst hy hy).1
  have hsi : Integrable (Prod.snd : ℝ × ℝ → ℝ) (mixLaw N c) :=
    (integral_mixLaw hcm hc0 hc1 measurable_snd hz hz').1
  have hp : IsProbabilityMeasure (N.map fun ω ↦ ω.1.1) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hμ : Integrable id (N.map fun ω ↦ ω.1.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 hy
  have hν : Integrable id (N.map fun ω ↦ ω.1.2) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 hz
  refine ⟨mixLaw N c, (isMartingaleCoupling_iff_condExp hμ hν).2 ⟨hfst, hsnd, ?_⟩, ?_⟩
  · -- the martingale property
    have hle : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤
        (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hsi (fun _ _ _ ↦ hfi.integrableOn) ?_
      (comap_measurable _).stronglyMeasurable.aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ -
    have hA' : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A) := measurable_fst hA
    rw [eq_comm, ← sub_eq_zero, ← integral_sub hsi.integrableOn hfi.integrableOn,
      ← integral_indicator hA']
    have hg : Measurable (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A).indicator fun p : ℝ × ℝ ↦ p.2 - p.1) :=
      (measurable_snd.sub measurable_fst).indicator hA'
    have hS : MeasurableSet ((fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1)) ⁻¹' (Prod.fst ⁻¹' A)) :=
      (by fun_prop : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1)) hA'
    have h1 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A).indicator (fun p : ℝ × ℝ ↦ p.2 - p.1) (ω.1.1, ω.1.2)) N :=
      (hz.sub hy).indicator hS
    have h2 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A).indicator (fun p : ℝ × ℝ ↦ p.2 - p.1) (ω.1.1, ω.2.2)) N :=
      (hz'.sub hy).indicator hS
    rw [(integral_mixLaw hcm hc0 hc1 hg h1 h2).2]
    have hci : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ c ω * (ω.2.2 - ω.1.2)) N :=
      (hz'.sub hz).bdd_mul hcm.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hc1 ω)
    have h3 : ∫ ω, (c ω * ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A).indicator
          (fun p : ℝ × ℝ ↦ p.2 - p.1) (ω.1.1, ω.1.2) +
        (1 - c ω) * ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A).indicator
          (fun p : ℝ × ℝ ↦ p.2 - p.1) (ω.1.1, ω.2.2)) ∂N =
        ∫ ω in (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1)) ⁻¹' (Prod.fst ⁻¹' A),
          ((ω.2.2 - ω.2.1) + ((ω.2.1 - ω.1.1) - c ω * (ω.2.2 - ω.1.2))) ∂N := by
      rw [← integral_indicator hS]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases h : ω.1.1 ∈ A
      · simp only [indicator, mem_preimage, h, ↓reduceIte]
        ring
      · simp only [indicator, mem_preimage, h, ↓reduceIte, mul_zero, add_zero]
    have i1 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2 - ω.2.1) N := hz'.sub hy'
    have i2 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1 - ω.1.1) N := hy'.sub hy
    have i3 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1 - ω.1.1 - c ω * (ω.2.2 - ω.1.2)) N :=
      i2.sub hci
    rw [h3, integral_add i1.integrableOn i3.integrableOn,
      integral_sub hz'.integrableOn hy'.integrableOn, integral_sub i2.integrableOn hci.integrableOn,
      hm' _ hA', hce _ hA', sub_self, sub_self, add_zero]
  · -- no convex payoff loses
    intro φ hφ hφ0 a b ha hb
    have hφm : Measurable φ :=
      (continuousOn_univ.1 (hφ.continuousOn isOpen_univ)).measurable
    rw [lintegral_mixLaw hcm (f := fun p ↦ ENNReal.ofReal (φ (a * p.1 + b * p.2))) (by fun_prop)]
    set L := ∫⁻ ω, ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)) ∂N with hL
    set R := ∫⁻ ω, (ENNReal.ofReal (c ω) * ENNReal.ofReal (φ (a * ω.1.1 + b * ω.1.2)) +
      ENNReal.ofReal (1 - c ω) * ENNReal.ofReal (φ (a * ω.1.1 + b * ω.2.2))) ∂N with hR
    have hL' : L = ∫⁻ ω, ENNReal.ofReal (φ (a * ω.1.1 + b * ω.2.2)) ∂N := swap_lintegral hsw _
    have hR' : R = ∫⁻ ω, (ENNReal.ofReal (c ω) * ENNReal.ofReal (φ (a * ω.2.1 + b * ω.2.2)) +
        ENNReal.ofReal (1 - c ω) * ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2))) ∂N := by
      rw [hR, swap_lintegral hsw]
      simp only [hcs, Prod.fst_swap, Prod.snd_swap]
    have h2 : 2 * L ≤ 2 * R := by
      calc 2 * L = ∫⁻ ω, (ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)) +
            ENNReal.ofReal (φ (a * ω.1.1 + b * ω.2.2))) ∂N := by
            rw [two_mul, lintegral_add_left (by fun_prop), ← hL, ← hL']
        _ ≤ ∫⁻ ω, ((ENNReal.ofReal (c ω) * ENNReal.ofReal (φ (a * ω.1.1 + b * ω.1.2)) +
              ENNReal.ofReal (1 - c ω) * ENNReal.ofReal (φ (a * ω.1.1 + b * ω.2.2))) +
            (ENNReal.ofReal (c ω) * ENNReal.ofReal (φ (a * ω.2.1 + b * ω.2.2)) +
              ENNReal.ofReal (1 - c ω) * ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)))) ∂N := by
            refine lintegral_mono fun ω ↦ ?_
            have hc' : 0 ≤ 1 - c ω := sub_nonneg.2 (hc1 ω)
            simp only [← ENNReal.ofReal_mul (hc0 ω), ← ENNReal.ofReal_mul hc']
            rw [← ENNReal.ofReal_add (hφ0 _) (hφ0 _),
              ← ENNReal.ofReal_add (mul_nonneg (hc0 ω) (hφ0 _)) (mul_nonneg hc' (hφ0 _)),
              ← ENNReal.ofReal_add (mul_nonneg (hc0 ω) (hφ0 _)) (mul_nonneg hc' (hφ0 _)),
              ← ENNReal.ofReal_add
                (add_nonneg (mul_nonneg (hc0 ω) (hφ0 _)) (mul_nonneg hc' (hφ0 _)))
                (add_nonneg (mul_nonneg (hc0 ω) (hφ0 _)) (mul_nonneg hc' (hφ0 _)))]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases h0 : c ω = 0
            · rw [h0]; linarith
            have h1 : φ (a * ω.2.1 + b * ω.1.2) + φ (a * ω.1.1 + b * ω.2.2) ≤
                φ (a * ω.1.1 + b * ω.1.2) + φ (a * ω.2.1 + b * ω.2.2) := by
              rcases hco ω h0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3
              · exact convex_cross hφ (mul_le_mul_of_nonneg_left h3 ha)
                  (mul_le_mul_of_nonneg_left h4 hb)
              · have := convex_cross hφ (mul_le_mul_of_nonneg_left h3 ha)
                  (mul_le_mul_of_nonneg_left h4 hb)
                linarith
              · rw [h3]
            nlinarith [mul_nonneg (hc0 ω) (sub_nonneg.2 h1)]
        _ = 2 * R := by
            rw [two_mul, lintegral_add_left (by fun_prop), ← hR, ← hR']
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

end Exchange

/-! ### Two copies that are independent given the early price -/

section Copies

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {W : Ω → ℝ × ℝ}

private lemma measurable_inner (κ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κ]
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a : ℝ × (ℝ × ℝ) ↦ ∫⁻ q, f (a.2, q) ∂(κ a.1) := by
  have h : Measurable (Function.uncurry fun (a : ℝ × (ℝ × ℝ)) (q : ℝ × ℝ) ↦ f (a.2, q)) := by
    fun_prop
  exact h.lintegral_kernel_prod_right (κ := κ.comap (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) measurable_fst)

/-- Two copies of the later prices `W` that are independent of each other given the early price
`X`. -/
private noncomputable def copies (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ × ℝ)
    (hX : Measurable X) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (P ⊗ₘ ((condDistrib W X P).comap X hX)).map fun a ↦ (W a.1, a.2)

private lemma copies_prob (hX : Measurable X) (hW : Measurable W) :
    IsProbabilityMeasure (copies P W hX) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Means under the law of the two copies. -/
private lemma lintegral_copies (hX : Measurable X) (hW : Measurable W)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(copies P W hX) = ∫⁻ ω, ∫⁻ q, F (W ω, q) ∂(condDistrib W X P (X ω)) ∂P := by
  rw [copies, lintegral_map hF (by fun_prop),
    Measure.lintegral_compProd (f := fun a : Ω × (ℝ × ℝ) ↦ F (W a.1, a.2)) (by fun_prop)]
  rfl

/-- Disintegration of the law of `(X, W)`. -/
private lemma lintegral_joint (hX : Measurable X) (hW : Measurable W) {G : ℝ × (ℝ × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G (X ω, W ω) ∂P = ∫⁻ ω, ∫⁻ p, G (X ω, p) ∂(condDistrib W X P (X ω)) ∂P := by
  have h := compProd_map_condDistrib (μ := P) (X := X) (Y := W) hX.aemeasurable hW.aemeasurable
  have h1 : ∫⁻ ω, G (X ω, W ω) ∂P = ∫⁻ a, G a ∂(P.map fun ω ↦ (X ω, W ω)) :=
    (lintegral_map hG (by fun_prop)).symm
  rw [h1, ← h, Measure.lintegral_compProd hG]
  exact lintegral_map (f := fun x ↦ ∫⁻ p, G (x, p) ∂(condDistrib W X P x))
    hG.lintegral_kernel_prod_right' hX

/-- The two copies can change places. -/
private lemma copies_swap (hX : Measurable X) (hW : Measurable W) :
    (copies P W hX).map Prod.swap = copies P W hX := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hf' : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ f ω.swap := by fun_prop
  rw [lintegral_map hf measurable_swap, lintegral_copies hX hW hf', lintegral_copies hX hW hf]
  have e1 := lintegral_joint (P := P) hX hW (measurable_inner (condDistrib W X P) hf')
  have e2 := lintegral_joint (P := P) hX hW (measurable_inner (condDistrib W X P) hf)
  have e3 : ∀ ω, ∫⁻ p, ∫⁻ q, f (q, p) ∂(condDistrib W X P (X ω)) ∂(condDistrib W X P (X ω)) =
      ∫⁻ p, ∫⁻ q, f (p, q) ∂(condDistrib W X P (X ω)) ∂(condDistrib W X P (X ω)) := fun ω ↦
    lintegral_lintegral_swap (f := fun p q ↦ f (q, p)) (by fun_prop)
  simp only [Prod.swap_prod_mk] at e1 ⊢
  rw [e1, e2]
  exact lintegral_congr e3

/-- Each copy has the law of `W`. -/
private lemma copies_fst (hX : Measurable X) (hW : Measurable W) :
    (copies P W hX).map Prod.fst = P.map W := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_fst, lintegral_copies hX hW (F := fun ω ↦ f ω.1) (by fun_prop),
    lintegral_map hf hW]
  refine lintegral_congr fun ω ↦ ?_
  simp only [lintegral_const, measure_univ, mul_one]

private lemma integral_copies (hX : Measurable X) (hW : Measurable W) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : Integrable F (copies P W hX)) :
    ∫ ω, F ω ∂(copies P W hX) = ∫ ω, ∫ q, F (W ω, q) ∂(condDistrib W X P (X ω)) ∂P := by
  have hm : Measurable fun a : Ω × (ℝ × ℝ) ↦ (W a.1, a.2) := by fun_prop
  have hi : Integrable (fun a : Ω × (ℝ × ℝ) ↦ F (W a.1, a.2))
      (P ⊗ₘ ((condDistrib W X P).comap X hX)) := (integrable_map_measure hF.1 hm.aemeasurable).1 hF
  rw [copies, integral_map hm.aemeasurable hF.1, Measure.integral_compProd hi]
  rfl

end Copies

/-! ### Three prices of a martingale -/

/-- Three prices. For a martingale with prices `X, Y, Z` at three dates there is the law `π` of a
one-step martingale with the laws of `Y` and `Z`, such that for every nonnegative convex payoff of
`a X + b Z` the payoff of `a Y + b Z` under `π` is at least as expensive. -/
private lemma three_prices {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXi : Integrable X P) (hYi : Integrable Y P) (hZi : Integrable Z P)
    (h1 : ∀ A : Set ℝ, MeasurableSet A → ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, X ω ∂P)
    (h2 : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' B, Z ω ∂P = ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' B, Y ω ∂P) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCoupling (P.map Y) (P.map Z) π ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → (∀ s, 0 ≤ φ s) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ∫⁻ ω, ENNReal.ofReal (φ (a * X ω + b * Z ω)) ∂P ≤
          ∫⁻ p, ENNReal.ofReal (φ (a * p.1 + b * p.2)) ∂π := by
  set W : Ω → ℝ × ℝ := fun ω ↦ (Y ω, Z ω) with hWdef
  have hW : Measurable W := hY.prodMk hZ
  set κ : Kernel ℝ (ℝ × ℝ) := condDistrib W X P with hκ
  have hp : IsProbabilityMeasure (copies P W hX) := copies_prob hX hW
  have hf := copies_fst (P := P) hX hW
  have hy : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.1) (copies P W hX) := by
    have h : Integrable (Prod.fst : ℝ × ℝ → ℝ) ((copies P W hX).map Prod.fst) := by
      rw [hf]
      exact (integrable_map_measure measurable_fst.aestronglyMeasurable hW.aemeasurable).2 hYi
    exact (integrable_map_measure measurable_fst.aestronglyMeasurable
      measurable_fst.aemeasurable).1 h
  have hz : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) (copies P W hX) := by
    have h : Integrable (Prod.snd : ℝ × ℝ → ℝ) ((copies P W hX).map Prod.fst) := by
      rw [hf]
      exact (integrable_map_measure measurable_snd.aestronglyMeasurable hW.aemeasurable).2 hZi
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable
      measurable_fst.aemeasurable).1 h
  -- the later price of a copy is fair given both earlier prices
  have hm : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.2 ∂(copies P W hX) =
        ∫ ω in (fun ω ↦ (ω.1.1, ω.2.1)) ⁻¹' B, ω.1.1 ∂(copies P W hX) := by
    intro B hB
    have hG : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1) := by fun_prop
    have hzy : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2 - ω.1.1) (copies P W hX) := hz.sub hy
    rw [← sub_eq_zero, ← integral_sub hz.integrableOn hy.integrableOn, ← integral_indicator (hG hB),
      integral_copies hX hW (hzy.indicator (hG hB))]
    -- the probability, given `X = x`, that the second copy makes `(y, y')` lie in `B`
    let H : ℝ × ℝ → ℝ := fun r ↦ (κ r.1).real {q | (r.2, q.1) ∈ B}
    have hHm : Measurable H := by
      have ht : MeasurableSet {b : (ℝ × ℝ) × (ℝ × ℝ) | (b.1.2, b.2.1) ∈ B} :=
        (by fun_prop : Measurable fun b : (ℝ × ℝ) × (ℝ × ℝ) ↦ (b.1.2, b.2.1)) hB
      exact (Kernel.measurable_kernel_prodMk_left
        (κ := κ.comap (Prod.fst : ℝ × ℝ → ℝ) measurable_fst) ht).ennreal_toReal
    have hin : ∀ ω, ∫ q, ((fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1)) ⁻¹' B).indicator
        (fun ω ↦ ω.1.2 - ω.1.1) (W ω, q) ∂(κ (X ω)) = H (X ω, Y ω) * (Z ω - Y ω) := by
      intro ω
      have hs : MeasurableSet {q : ℝ × ℝ | (Y ω, q.1) ∈ B} :=
        (by fun_prop : Measurable fun q : ℝ × ℝ ↦ (Y ω, q.1)) hB
      have := integral_indicator_const (μ := κ (X ω)) (Z ω - Y ω) hs
      rw [smul_eq_mul] at this
      exact this
    have hV : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk hY
    have hle : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
      hV.comap_le
    have hZY : Integrable (fun ω ↦ Z ω - Y ω) P := hZi.sub hYi
    have hzero : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[P]
        P[fun ω ↦ Z ω - Y ω | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hle hZY
        (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_ aestronglyMeasurable_const
      rintro _ ⟨C, hC, rfl⟩ -
      rw [integral_sub hZi.integrableOn hYi.integrableOn, h2 C hC, sub_self, integral_zero]
    have hHs : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
        fun ω ↦ H (X ω, Y ω) := (hHm.comp (comap_measurable _)).stronglyMeasurable
    have hHb : ∀ ω, ‖H (X ω, Y ω)‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    calc ∫ ω, ∫ q, ((fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1, ω.2.1)) ⁻¹' B).indicator
          (fun ω ↦ ω.1.2 - ω.1.1) (W ω, q) ∂(κ (X ω)) ∂P
        = ∫ ω, ((fun ω ↦ H (X ω, Y ω)) * fun ω ↦ Z ω - Y ω) ω ∂P :=
          integral_congr_ae (.of_forall hin)
      _ = ∫ ω, (P[(fun ω ↦ H (X ω, Y ω)) * fun ω ↦ Z ω - Y ω |
            MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]) ω ∂P :=
          (integral_condExp hle).symm
      _ = ∫ _, (0 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_stronglyMeasurable_mul_of_bound hle hHs hZY 1
            (.of_forall hHb), hzero] with ω e1 e2
          rw [e1, Pi.mul_apply, ← e2, mul_zero]
      _ = 0 := integral_zero _ _
  obtain ⟨π, hπ, hπφ⟩ := exchange (copies_swap hX hW) hy hz hm
  have l1 : (copies P W hX).map (fun ω ↦ ω.1.1) = P.map Y := by
    have h : (copies P W hX).map (fun ω ↦ ω.1.1) = ((copies P W hX).map Prod.fst).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    rw [h, hf, Measure.map_map measurable_fst hW]
    rfl
  have l2 : (copies P W hX).map (fun ω ↦ ω.1.2) = P.map Z := by
    have h : (copies P W hX).map (fun ω ↦ ω.1.2) = ((copies P W hX).map Prod.fst).map Prod.snd :=
      (Measure.map_map measurable_snd measurable_fst).symm
    rw [h, hf, Measure.map_map measurable_snd hW]
    rfl
  rw [l1, l2] at hπ
  refine ⟨π, hπ, fun φ hφ hφ0 a b ha hb ↦ ?_⟩
  have hφm : Measurable φ := (continuousOn_univ.1 (hφ.continuousOn isOpen_univ)).measurable
  -- the mean of `Y` given `X`
  have hmean : ∀ᵐ ω ∂P, ∫ q, q.1 ∂(κ (X ω)) = X ω := by
    have hXX : X =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hYi
        (fun _ _ _ ↦ hXi.integrableOn) ?_
        (comap_measurable X).stronglyMeasurable.aestronglyMeasurable
      rintro _ ⟨A, hA, rfl⟩ -
      exact (h1 A hA).symm
    filter_upwards [hXX, condExp_ae_eq_integral_condDistrib (μ := P) (Y := W) (f := Prod.fst) hX
      hW.aemeasurable measurable_fst.stronglyMeasurable hYi] with ω e1 e2
    exact e2.symm.trans e1.symm
  have hint : ∀ᵐ ω ∂P, Integrable (fun q : ℝ × ℝ ↦ q.1) (κ (X ω)) := by
    refine Integrable.condDistrib_ae (f := fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) hX.aemeasurable
      hW.aemeasurable ?_
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hYi
  calc ∫⁻ ω, ENNReal.ofReal (φ (a * X ω + b * Z ω)) ∂P
      ≤ ∫⁻ ω, ∫⁻ q, ENNReal.ofReal (φ (a * q.1 + b * (W ω).2)) ∂(κ (X ω)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmean, hint] with ω e1 e2
        have hi : Integrable (fun q : ℝ × ℝ ↦ a * q.1 + b * Z ω) (κ (X ω)) :=
          (e2.const_mul a).add (integrable_const _)
        have h3 := ofReal_integral_le_lintegral hφ hφ0 hi
        rw [integral_add (e2.const_mul a) (integrable_const _), integral_const_mul, e1,
          integral_const, probReal_univ, one_smul] at h3
        exact h3
    _ = ∫⁻ ω, ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)) ∂(copies P W hX) :=
        (lintegral_copies hX hW (F := fun ω ↦ ENNReal.ofReal (φ (a * ω.2.1 + b * ω.1.2)))
          (by fun_prop)).symm
    _ ≤ _ := hπφ φ hφ hφ0 a b ha hb

/-- `three_prices` for every convex payoff, with extended expectations. -/
private lemma three_prices_erealIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXi : Integrable X P) (hYi : Integrable Y P) (hZi : Integrable Z P)
    (h1 : ∀ A : Set ℝ, MeasurableSet A → ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, X ω ∂P)
    (h2 : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' B, Z ω ∂P = ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' B, Y ω ∂P) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCoupling (P.map Y) (P.map Z) π ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        erealIntegral P (fun ω ↦ ((φ (a * X ω + b * Z ω) : ℝ) : EReal)) ≤
          erealIntegral π (fun p ↦ ((φ (a * p.1 + b * p.2) : ℝ) : EReal)) := by
  obtain ⟨π, hπ, hπφ⟩ := three_prices hX hY hZ hXi hYi hZi h1 h2
  refine ⟨π, hπ, fun φ hφ a b ha hb ↦ ?_⟩
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  -- a line below `φ`
  obtain ⟨α, β, hl⟩ := hφ.exists_affine_le_real isClosed_univ
    (hc.lowerSemicontinuous.lowerSemicontinuousOn _)
  have hl' : ∀ s, α * s + β ≤ φ s := fun s ↦ hl s (mem_univ s)
  set ψ : ℝ → ℝ := fun s ↦ φ s - (α * s + β) with hψ
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s ↦ sub_nonneg.2 (hl' s)
  have hψc : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun x _ y _ r s hr hs hrs ↦ ?_⟩
    have h := hφ.2 (mem_univ x) (mem_univ y) hr hs hrs
    simp only [smul_eq_mul, hψ] at h ⊢
    have e : α * (r * x + s * y) + β = r * (α * x + β) + s * (α * y + β) := by
      linear_combination (-β) * hrs
    linarith
  have hψm : Measurable ψ := by fun_prop
  -- integrability and means under `π`
  have hμ : Integrable id (P.map Y) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hY.aemeasurable).2 hYi
  have hν : Integrable id (P.map Z) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable).2 hZi
  have hpY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1) π := hπ.integrable_fst hμ
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2) π := hπ.integrable_snd hν
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have m1 : ∫ p, p.1 ∂π = ∫ ω, X ω ∂P := by
    have h := integral_map (μ := π) (f := fun x : ℝ ↦ x) measurable_fst.aemeasurable
      measurable_id.aestronglyMeasurable
    have h' := integral_map (μ := P) (f := fun x : ℝ ↦ x) hY.aemeasurable
      measurable_id.aestronglyMeasurable
    rw [show π.map Prod.fst = P.map Y from hπ.fst] at h
    have h3 := h1 univ .univ
    rw [preimage_univ, setIntegral_univ, setIntegral_univ] at h3
    rw [← h, h', h3]
  have m2 : ∫ p, p.2 ∂π = ∫ ω, Z ω ∂P := by
    have h := integral_map (μ := π) (f := fun x : ℝ ↦ x) measurable_snd.aemeasurable
      measurable_id.aestronglyMeasurable
    have h' := integral_map (μ := P) (f := fun x : ℝ ↦ x) hZ.aemeasurable
      measurable_id.aestronglyMeasurable
    rw [show π.map Prod.snd = P.map Z from hπ.snd] at h
    rw [← h, h']
  have j1 : Integrable (fun ω ↦ a * X ω + b * Z ω) P := (hXi.const_mul a).add (hZi.const_mul b)
  have j2 : Integrable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) π :=
    (hp1.const_mul a).add (hp2.const_mul b)
  have i1 : Integrable (fun ω ↦ α * (a * X ω + b * Z ω) + β) P :=
    (j1.const_mul α).add (integrable_const β)
  have i2 : Integrable (fun p : ℝ × ℝ ↦ α * (a * p.1 + b * p.2) + β) π :=
    (j2.const_mul α).add (integrable_const β)
  have e1 : ∀ s, φ s = ψ s + (α * s + β) := fun s ↦ by simp only [hψ]; ring
  have e3 : ∫ ω, (α * (a * X ω + b * Z ω) + β) ∂P = ∫ p, (α * (a * p.1 + b * p.2) + β) ∂π := by
    rw [integral_add (j1.const_mul α) (integrable_const β),
      integral_add (j2.const_mul α) (integrable_const β),
      integral_const_mul, integral_const_mul, integral_add (hXi.const_mul a) (hZi.const_mul b),
      integral_add (hp1.const_mul a) (hp2.const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, m1, m2, integral_const, integral_const, probReal_univ,
      probReal_univ]
  have l1 : erealIntegral P (fun ω ↦ ((φ (a * X ω + b * Z ω) : ℝ) : EReal)) =
      ((∫⁻ ω, ENNReal.ofReal (ψ (a * X ω + b * Z ω)) ∂P : ℝ≥0∞) : EReal) +
        ((∫ ω, (α * (a * X ω + b * Z ω) + β) ∂P : ℝ) : EReal) := by
    rw [← erealIntegral_add_integrable (by fun_prop) (fun ω ↦ hψ0 _) i1]
    simp only [← e1]
  have l2 : erealIntegral π (fun p ↦ ((φ (a * p.1 + b * p.2) : ℝ) : EReal)) =
      ((∫⁻ p, ENNReal.ofReal (ψ (a * p.1 + b * p.2)) ∂π : ℝ≥0∞) : EReal) +
        ((∫ p, (α * (a * p.1 + b * p.2) + β) ∂π : ℝ) : EReal) := by
    rw [← erealIntegral_add_integrable (by fun_prop) (fun p ↦ hψ0 _) i2]
    simp only [← e1]
  rw [l1, l2, e3]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hπφ ψ hψc hψ0 a b ha hb)) le_rfl

/-! ### The theorems -/

/-- **One martingale coupling for all convex payoffs.** For a martingale `X` and dates `s ≤ t ≤ T`
there is a martingale coupling `π` of the laws of `X t` and `X T` such that for every convex `φ` and
all weights `a, b ≥ 0` the expectation of `φ (a X_s + b X_T)` is at most that of `φ (a y + b z)`
under `π`. The expectations may be `+∞`. -/
theorem exists_isMartingaleCoupling_erealIntegral_le {Ω ι : Type*} [Preorder ι]
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ι m0}
    {X : ι → Ω → ℝ} (hX : Martingale X ℱ P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCoupling (P.map (X t)) (P.map (X T)) π ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        erealIntegral P (fun ω ↦ ((φ (a * X s ω + b * X T ω) : ℝ) : EReal)) ≤
          erealIntegral π (fun p ↦ ((φ (a * p.1 + b * p.2) : ℝ) : EReal)) := by
  have hm (i) : Measurable (X i) := ((hX.1 i).mono (ℱ.le i)).measurable
  have hs : Measurable[ℱ t] (X s) := ((hX.1 s).mono (ℱ.mono hst)).measurable
  exact three_prices_erealIntegral (hm s) (hm t) (hm T) (hX.integrable s) (hX.integrable t)
    (hX.integrable T) (fun A hA ↦ (hX.setIntegral_eq hst ((hX.1 s).measurable hA)).symm)
    (fun B hB ↦ (hX.setIntegral_eq htT ((hs.prodMk (hX.1 t).measurable) hB)).symm)

/-- **The two-date Asian optimiser dominates earlier averaging dates** (Stebegg 2014, Conjecture
5.4; catalogue record MF-OP-055). Let `X` be a martingale on `[0, T]` and `0 < t₁ < T`, let `φ` be
convex, and let `π` maximise the expectation of `φ (t₁ x + (T - t₁) y)` over the martingale
couplings of the laws of `X t₁` and `X T`. Then the expectation of `φ (t₁ X_t + (T - t₁) X_T)` is at
most the one under `π`, for every `t ∈ [0, t₁]`. The expectations may be `+∞`. -/
theorem asian_twoDate_optimiser_dominates {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {t₁ T : ℝ} (h0 : 0 < t₁) (h1 : t₁ < T)
    {ℱ : Filtration (Icc (0 : ℝ) T) m0} {X : Icc (0 : ℝ) T → Ω → ℝ} (hX : Martingale X ℱ P)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {π : Measure (ℝ × ℝ)}
    (hπ : IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
        (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π ∧
      ∀ π', IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
          (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π' →
        erealIntegral π' (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) ≤
          erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    erealIntegral P (fun ω ↦ ((φ (t₁ * X ⟨t, ht0, ht.trans h1.le⟩ ω +
        (T - t₁) * X ⟨T, (h0.trans h1).le, le_rfl⟩ ω) : ℝ) : EReal)) ≤
      erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) := by
  obtain ⟨π', hπ', h⟩ := exists_isMartingaleCoupling_erealIntegral_le hX
    (s := ⟨t, ht0, ht.trans h1.le⟩) (t := ⟨t₁, h0.le, h1.le⟩) (T := ⟨T, (h0.trans h1).le, le_rfl⟩)
    ht h1.le
  exact (h φ hφ t₁ (T - t₁) h0.le (sub_nonneg.2 h1.le)).trans (hπ.2 π' hπ')

end MathFinLib
