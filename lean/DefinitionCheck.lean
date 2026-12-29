import AsianHedge
import LowestPrice
import Models

/-!
Check of the definitions.  No output means that every example below was accepted.

1, 2.  `Asian` and `Simple` unfold, by definition, to the hedging inequalities of the paper.
3.     The alternation "there is a position, for all next prices" is the same as a strategy of past prices.
4-6.   The definitions are not vacuous: both sides can hold, and both can fail.
7.     `lowest_two`, stated for `-φ`, is Theorem 4 of the paper for subhedging `φ` with `(c; b₁, b₂)`.
8, 9.  `Mart` says "mean over a martingale with finitely many values": one date and two dates written out.
10.    The lists of dates, weights and quoted prices in `highest_price`, written out for an example.
11.    `highest_price` for one averaging date before each of two maturities, in plain sums.
-/

open AsianHedge Set

-- 1, 2: two maturities, two observations in the first period, one in the second
example (φ : ℝ → ℝ) (v₁ v₂ v₃ u c : ℝ) (b₁ b₂ : ℝ → ℝ) :
    Asian (fun s _ => φ s) [([v₁, v₂], b₁), ([v₃], b₂)] 0 u c ↔
    ∃ d₀ : ℝ, ∀ z₁ : ℝ, ∃ d₁ : ℝ, ∀ z₂ : ℝ, ∃ d₂ : ℝ, ∀ x₁ : ℝ, ∃ d₃ : ℝ, ∀ z₃ : ℝ, ∃ d₄ : ℝ, ∀ x₂ : ℝ,
      φ (0 + v₁ * z₁ + v₂ * z₂ + v₃ * z₃) ≤
        c + d₀ * (z₁ - u) + d₁ * (z₂ - z₁) + d₂ * (x₁ - z₂) + b₁ x₁ + d₃ * (z₃ - x₁) + d₄ * (x₂ - z₃) + b₂ x₂ :=
  Iff.rfl

example (φ : ℝ → ℝ) (v₁ v₂ v₃ u c : ℝ) (b₁ b₂ : ℝ → ℝ) :
    Simple (fun s _ => φ s) [([v₁, v₂], b₁), ([v₃], b₂)] 0 u c ↔
    ∃ d₀ : ℝ, ∀ x₁ : ℝ, ∃ d₁ : ℝ, ∀ x₂ : ℝ,
      φ (0 + [v₁, v₂].sum * x₁ + [v₃].sum * x₂) ≤ c + d₀ * (x₁ - u) + b₁ x₁ + d₁ * (x₂ - x₁) + b₂ x₂ :=
  Iff.rfl

-- 3
example (φ : ℝ → ℝ) (v₁ v₂ u c : ℝ) (b₁ b₂ : ℝ → ℝ) :
    Asian (fun s _ => φ s) [([v₁], b₁), ([v₂], b₂)] 0 u c ↔
    ∃ (d₀ : ℝ) (d₁ : ℝ → ℝ) (d₂ : ℝ → ℝ → ℝ) (d₃ : ℝ → ℝ → ℝ → ℝ), ∀ z₁ x₁ z₂ x₂ : ℝ,
      φ (0 + v₁ * z₁ + v₂ * z₂) ≤ c + d₀ * (z₁ - u) + d₁ z₁ * (x₁ - z₁) + b₁ x₁
        + d₂ z₁ x₁ * (z₂ - x₁) + d₃ z₁ x₁ z₂ * (x₂ - z₂) + b₂ x₂ := by
  constructor
  · rintro ⟨d₀, h⟩
    choose d₁ h using h
    choose d₂ h using h
    choose d₃ h using h
    exact ⟨d₀, d₁, d₂, d₃, fun z₁ x₁ z₂ x₂ => h z₁ x₁ z₂ x₂⟩
  · rintro ⟨d₀, d₁, d₂, d₃, h⟩
    exact ⟨d₀, fun z₁ => ⟨d₁ z₁, fun x₁ => ⟨d₂ z₁ x₁, fun z₂ => ⟨d₃ z₁ x₁ z₂, fun x₂ => h z₁ x₁ z₂ x₂⟩⟩⟩⟩

-- 4-6
example : Simple (fun s _ => |s|) [([1], fun x => |x|)] 0 0 0 := ⟨0, fun x => by simp [Simple]⟩
example : Asian (fun s _ => |s|) [([1], fun x => |x|)] 0 0 0 := by
  refine (asian_iff_simple (φ := fun s => |s|) ?_ _ (by simp) 0 0).2 ⟨0, fun x => by simp [Simple]⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [smul_eq_mul]
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
example : ¬ Simple (fun s _ => |s|) [([1], fun _ => 0)] 0 0 0 := by
  rintro ⟨d, h⟩
  have h1 := h 1; have h2 := h (-1)
  simp [Simple] at h1 h2
  linarith

-- 7: subhedging φ with (c; b₁, b₂) is the authors' statement for -φ with (-c; -b₁, -b₂)
example {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (v₁ v₂ v₃ u c : ℝ) (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) (h₃ : 0 ≤ v₃)
    (b₁ b₂ : ℝ → ℝ) :
    (∃ d₀ : ℝ, ∀ z₁ : ℝ, ∃ d₁ : ℝ, ∀ z₂ : ℝ, ∃ d₂ : ℝ, ∀ x₁ : ℝ, ∃ d₃ : ℝ, ∀ z₃ : ℝ, ∃ d₄ : ℝ, ∀ x₂ : ℝ,
      c + d₀ * (z₁ - u) + d₁ * (z₂ - z₁) + d₂ * (x₁ - z₂) + b₁ x₁ + d₃ * (z₃ - x₁) + d₄ * (x₂ - z₃) + b₂ x₂
        ≤ φ (v₁ * z₁ + v₂ * z₂ + v₃ * z₃)) ↔
    (∃ d₀ : ℝ, ∀ z : ℝ, ∃ d₁ : ℝ, ∀ x₁ : ℝ, ∃ d₂ : ℝ, ∀ x₂ : ℝ,
      c + d₀ * (z - u) + d₁ * (x₁ - z) + b₁ x₁ + d₂ * (x₂ - x₁) + b₂ x₂ ≤ φ ((v₁ + v₂) * z + v₃ * x₁)) := by
  have key := lowest_two hφ (ws₁ := [v₁, v₂]) (ws₂ := [v₃]) (by simp [h₁, h₂]) (by simp [h₃])
    (fun x => -b₁ x) (fun x => -b₂ x) u (-c)
  have neg : ∀ P : ℝ → Prop, (∃ d, P d) ↔ ∃ d, P (-d) := fun P =>
    ⟨fun ⟨d, h⟩ => ⟨-d, by simpa using h⟩, fun ⟨d, h⟩ => ⟨-d, h⟩⟩
  constructor
  · rintro ⟨d₀, h⟩
    have : Asian (fun s _ => -φ s) [([v₁, v₂], fun x => -b₁ x), ([v₃], fun x => -b₂ x)] 0 u (-c) := by
      refine ⟨-d₀, fun z₁ => ?_⟩
      obtain ⟨d₁, h⟩ := h z₁; refine ⟨-d₁, fun z₂ => ?_⟩
      obtain ⟨d₂, h⟩ := h z₂; refine ⟨-d₂, fun x₁ => ?_⟩
      obtain ⟨d₃, h⟩ := h x₁; refine ⟨-d₃, fun z₃ => ?_⟩
      obtain ⟨d₄, h⟩ := h z₃; refine ⟨-d₄, fun x₂ => ?_⟩
      have := h x₂
      show -φ (0 + v₁ * z₁ + v₂ * z₂ + v₃ * z₃) ≤ _
      rw [show 0 + v₁ * z₁ + v₂ * z₂ + v₃ * z₃ = v₁ * z₁ + v₂ * z₂ + v₃ * z₃ by ring]
      linarith
    obtain ⟨d₀, h⟩ := key.1 this
    refine ⟨-d₀, fun z => ?_⟩
    obtain ⟨d₁, h⟩ := h z; refine ⟨-d₁, fun x₁ => ?_⟩
    obtain ⟨d₂, h⟩ := h x₁; refine ⟨-d₂, fun x₂ => ?_⟩
    have := h x₂
    simp only [List.sum_cons, List.sum_nil, add_zero] at this
    linarith
  · rintro ⟨d₀, h⟩
    have : Asian (fun s _ => -φ s) [([v₁, v₂], fun x => -b₁ x), ([v₃], fun x => -b₂ x)] 0 u (-c) := by
      refine key.2 ⟨-d₀, fun z => ?_⟩
      obtain ⟨d₁, h⟩ := h z; refine ⟨-d₁, fun x₁ => ?_⟩
      obtain ⟨d₂, h⟩ := h x₁; refine ⟨-d₂, fun x₂ => ?_⟩
      have := h x₂
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linarith
    obtain ⟨d₀, h⟩ := this
    refine ⟨-d₀, fun z₁ => ?_⟩
    obtain ⟨d₁, h⟩ := h z₁; refine ⟨-d₁, fun z₂ => ?_⟩
    obtain ⟨d₂, h⟩ := h z₂; refine ⟨-d₂, fun x₁ => ?_⟩
    obtain ⟨d₃, h⟩ := h x₁; refine ⟨-d₃, fun z₃ => ?_⟩
    obtain ⟨d₄, h⟩ := h z₃; refine ⟨-d₄, fun x₂ => ?_⟩
    have h5 : -φ (0 + v₁ * z₁ + v₂ * z₂ + v₃ * z₃) ≤ _ := h x₂
    rw [show 0 + v₁ * z₁ + v₂ * z₂ + v₃ * z₃ = v₁ * z₁ + v₂ * z₂ + v₃ * z₃ by ring] at h5
    simp only at h5
    linarith

-- 8: one date.  Prices `x i` with probabilities `q i` and mean `u`
example (u : ℝ) (E : (List ℝ → ℝ) → ℝ) :
    Mart 1 u E ↔ ∃ (ι : Type) (_ : Fintype ι) (q x : ι → ℝ), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i * x i = u ∧ E = fun G => ∑ i, q i * G [x i] := by
  constructor
  · rintro ⟨ι, h, q, x, E', hq, h1, hu, hE, rfl⟩
    refine ⟨ι, h, q, x, hq, h1, hu, ?_⟩
    funext G
    exact Finset.sum_congr rfl fun i _ => by rw [show E' i = fun G => G [] from hE i]
  · rintro ⟨ι, h, q, x, hq, h1, hu, rfl⟩
    exact ⟨ι, h, q, x, fun _ G => G [], hq, h1, hu, fun _ => rfl, rfl⟩

-- 9: two dates.  After `x i` the prices `y i j` with probabilities `r i j` and mean `x i`
example {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] (u : ℝ) (q x : ι → ℝ) (r y : ∀ i, κ i → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (hu : ∑ i, q i * x i = u) (hr : ∀ i j, 0 ≤ r i j)
    (hr1 : ∀ i, ∑ j, r i j = 1) (hx : ∀ i, ∑ j, r i j * y i j = x i) :
    Mart 2 u fun G => ∑ i, q i * ∑ j, r i j * G [x i, y i j] :=
  ⟨ι, inferInstance, q, x, fun i G => ∑ j, r i j * G [y i j], hq, h1, hu, fun i =>
    ⟨κ i, inferInstance, r i, y i, fun _ G => G [], hr i, hr1 i, hx i, fun _ => rfl, rfl⟩, rfl⟩

-- 10: averaging weights 1, 2 on two dates before the first maturity and 3 on it; 4 before the second maturity
example (z₁ z₂ x₁ z₃ x₂ : ℝ) :
    weights [([1, 2], 3), ([4], 0)] = [1, 2, 3, 4, 0] ∧ sums [([1, 2], 3), ([4], 0)] = [1 + 2 + 3, 4 + 0] ∧
      quoted [([1, 2], 3), ([4], 0)] [z₁, z₂, x₁, z₃, x₂] = [x₁, x₂] ∧
      dot [1, 2, 3, 4, 0] [z₁, z₂, x₁, z₃, x₂] = 1 * z₁ + (2 * z₂ + (3 * x₁ + (4 * z₃ + (0 * x₂ + 0)))) := by
  refine ⟨by simp [weights], by simp [sums], rfl, rfl⟩

-- 11: a martingale z i, x i j, … given by its mean `E`; weights w₁, w₂ on one date before each maturity
example (w₁ w₂ u : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (E : (List ℝ → ℝ) → ℝ) (hE : Mart 4 u E) :
    ∃ F : (List ℝ → ℝ) → ℝ, Mart 2 u F ∧
      (∀ f : ℝ → ℝ, F (fun p => f (p.getD 0 0)) = E fun p => f (p.getD 1 0)) ∧
      (∀ f : ℝ → ℝ, F (fun p => f (p.getD 1 0)) = E fun p => f (p.getD 3 0)) ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
        E (fun p => φ (w₁ * p.getD 0 0 + w₂ * p.getD 2 0)) ≤ F fun p => φ (w₁ * p.getD 0 0 + w₂ * p.getD 1 0) := by
  have hE' : Mart (weights [([w₁], 0), ([w₂], 0)]).length u E := hE
  obtain ⟨F, hF, hlaw, hφ⟩ := highest_price [([w₁], 0), ([w₂], 0)] (by simp [h₁, h₂]) u E hE'
  have four : ∀ p : List ℝ, p.length = 4 → ∃ a b c d, p = [a, b, c, d] := fun p hp => by
    match p, hp with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine ⟨F, hF, fun f => ?_, fun f => ?_, fun φ hc => ?_⟩
  · rw [hlaw 0 f]
    refine hE.congr fun p hp => ?_
    obtain ⟨a, b, c, d, rfl⟩ := four p hp
    rfl
  · rw [hlaw 1 f]
    refine hE.congr fun p hp => ?_
    obtain ⟨a, b, c, d, rfl⟩ := four p hp
    rfl
  · refine le_trans (le_of_eq (hE.congr fun p hp => ?_)) ((hφ φ hc).trans (le_of_eq (hF.congr fun p hp => ?_)))
    · obtain ⟨a, b, c, d, rfl⟩ := four p hp
      simp [weights, dot]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hp
      simp [sums, dot]
