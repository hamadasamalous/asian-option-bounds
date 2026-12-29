import AsianHedge

/-!
# The lowest price of an Asian option

A trader who wants `cash + static payoffs + trading gains ≤ φ (weighted sum)` superhedges `-φ`.
So everything is stated with `Asian` for payoffs `-φ`.

`lowest_two`: with two maturities `t₁ < T`, all observations before `t₁` can be replaced by ONE
observation `z` that carries their whole weight, and all observations in `(t₁, T)` by the price at `t₁`.

`lowest_one`: the same with one maturity `T` whose price has a weight of its own in the average.
-/

open Set

namespace AsianHedge

/-- If `g - f` is nonincreasing, so is the difference of the concave envelopes. -/
theorem env_sub_anti {f g : ℝ → ℝ} (hf : HasLine f) (hg : HasLine g)
    (h : Antitone fun x => g x - f x) : Antitone fun y => env g y - env f y := by
  intro y y' hyy'
  have h' : Monotone fun x => f x - g x := by
    intro x x' hx
    have := h hx
    simp only at this ⊢
    linarith
  have := env_sub_mono hg hf h' hyy'
  simp only at this ⊢
  linarith

theorem env_concave {f : ℝ → ℝ} (hf : HasLine f) {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    (b - y) * env f a + (y - a) * env f b ≤ (b - a) * env f y := by
  obtain ⟨p, hp⟩ := env_line hf y
  have h1 : env f a ≤ env f y + p * (a - y) := env_le (p := p) fun x => by linarith [hp x]
  have h2 : env f b ≤ env f y + p * (b - y) := env_le (p := p) fun x => by linarith [hp x]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hb),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ha)]

/-- **Merging two observations.** `T y x` is concave in `x`, and its increments in `y` are
nonincreasing in `x`. A line above the diagonal `y ↦ T y y` gives a line above `z' ↦ T y z'`,
where `y` is the average of `z` (weight `1 - l`) and `z'` (weight `l`). -/
theorem merge_step {T : ℝ → ℝ → ℝ} {z p c δ l : ℝ}
    (hconc : ∀ a b y, a ≤ y → y ≤ b → (b - y) * T z a + (y - a) * T z b ≤ (b - a) * T z y)
    (hline : ∀ x, T z x ≤ T z z + p * (x - z))
    (hanti : ∀ y y', y ≤ y' → Antitone fun x => T y' x - T y x)
    (hdiag : ∀ y, T y y ≤ c + δ * (y - z)) (h0 : 0 ≤ l) (h1 : l ≤ 1) (z' : ℝ) :
    T (z + l * (z' - z)) z' ≤ c + (l * δ + (1 - l) * p) * (z' - z) := by
  set y := z + l * (z' - z) with hy
  have hd := hdiag y
  have key : T y z' ≤ T y y + (T z z' - T z y) ∧ T z z' - T z y ≤ p * (z' - y) := by
    rcases lt_trichotomy z z' with hz | hz | hz
    · have hzy : z ≤ y := by rw [hy]; nlinarith
      have hyz : y ≤ z' := by rw [hy]; nlinarith
      have a1 := hanti z y hzy hyz
      have a2 := hconc z z' y hzy hyz
      have a3 := hline z'
      simp only at a1
      refine ⟨by linarith, ?_⟩
      have a4 : (z' - y) * T z z' ≤ (z' - y) * (T z z + p * (z' - z)) :=
        mul_le_mul_of_nonneg_left a3 (by linarith)
      have a5 : (T z z' - T z y) * (z' - z) ≤ (p * (z' - y)) * (z' - z) := by nlinarith
      exact le_of_mul_le_mul_right a5 (by linarith)
    · subst hz
      have : y = z := by rw [hy]; ring
      rw [this]; simp
    · have hzy : y ≤ z := by rw [hy]; nlinarith
      have hyz : z' ≤ y := by rw [hy]; nlinarith
      have a1 := hanti y z hzy hyz
      have a2 := hconc z' z y hyz hzy
      have a3 := hline z'
      simp only at a1
      refine ⟨by linarith, ?_⟩
      have a4 : (y - z') * T z z' ≤ (y - z') * (T z z + p * (z' - z)) :=
        mul_le_mul_of_nonneg_left a3 (by linarith)
      have a5 : (T z z' - T z y) * (z - z') ≤ (p * (z' - y)) * (z - z') := by nlinarith
      exact le_of_mul_le_mul_right a5 (by linarith)
  have e1 : y - z = l * (z' - z) := by rw [hy]; ring
  have e2 : z' - y = (1 - l) * (z' - z) := by rw [hy]; ring
  have k1 := key.1
  have k2 := key.2
  rw [e2] at k2
  rw [e1] at hd
  nlinarith

/-- **One observation is enough.** `V` needs only increments in the running sum that are nonincreasing
in the price (no convexity). If a trader who sees one price with the whole weight can hedge, then a
trader who sees all the prices one after the other can. -/
theorem observe_of_one {V : ℝ → ℝ → ℝ} (hV : ∀ s s', s ≤ s' → Antitone fun x => V s' x - V s x)
    (b : ℝ → ℝ) (K : ℝ → ℝ → ℝ → Prop)
    (hK : ∀ s y c, HasLine (fun x => V s x - b x) → env (fun x => V s x - b x) y ≤ c → K s y c) :
    ∀ (ws : List ℝ), (∀ w ∈ ws, 0 ≤ w) → ∀ s y c δ,
      (∀ z, HasLine fun x => V (s + ws.sum * z) x - b x) →
      (∀ z, env (fun x => V (s + ws.sum * z) x - b x) z ≤ c + δ * (z - y)) → Observe K ws s y c
  | [], _, s, y, c, δ, hl, h => by
      have h1 := hl y
      have h2 := h y
      simp only [List.sum_nil, zero_mul, add_zero, sub_self, mul_zero] at h1 h2
      exact hK s y c h1 h2
  | v :: ws, hw, s, y, c, δ, hl, h => by
      simp only [List.sum_cons] at hl h
      have hv : 0 ≤ v := hw v List.mem_cons_self
      have hω : 0 ≤ ws.sum := List.sum_nonneg fun w h' => hw w (List.mem_cons_of_mem _ h')
      have hws : ∀ w ∈ ws, 0 ≤ w := fun w h' => hw w (List.mem_cons_of_mem _ h')
      refine ⟨δ, fun z => ?_⟩
      rcases eq_or_lt_of_le (show 0 ≤ v + ws.sum by linarith) with h0 | h0
      · have hv0 : v = 0 := by linarith
        have hω0 : ws.sum = 0 := by linarith
        refine observe_of_one hV b K hK ws hws _ _ _ δ (fun z' => ?_) fun z' => ?_
        · have := hl z'
          simpa [hv0, hω0] using this
        · have := h z'
          simp only [hv0, hω0, add_zero, zero_mul] at this ⊢
          linarith
      · -- state after the observation, written with the average of `z` and `z'`
        have hsum : ∀ z', s + v * z + ws.sum * z'
            = s + (v + ws.sum) * (z + ws.sum / (v + ws.sum) * (z' - z)) := by
          intro z'; field_simp; ring
        obtain ⟨p, hp⟩ := env_line (hl z) z
        have hm := fun z' => merge_step
          (T := fun y x => env (fun x' => V (s + (v + ws.sum) * y) x' - b x') x)
          (z := z) (p := p) (c := c + δ * (z - y)) (δ := δ) (l := ws.sum / (v + ws.sum))
          (fun a b' y' ha hb => env_concave (hl z) ha hb)
          (fun x => env_le (p := p) fun x' => by linarith [hp x'])
          (fun y₁ y₂ hy => env_sub_anti (hl y₁) (hl y₂) (by
            intro x x' hx
            have := hV (s + (v + ws.sum) * y₁) (s + (v + ws.sum) * y₂) (by nlinarith) hx
            simp only at this ⊢
            linarith))
          (fun y' => by have := h y'; linarith)
          (div_nonneg hω h0.le) ((div_le_one h0).2 (by linarith)) z'
        refine observe_of_one hV b K hK ws hws _ _ _
          (ws.sum / (v + ws.sum) * δ + (1 - ws.sum / (v + ws.sum)) * p) (fun z' => ?_) fun z' => ?_
        · rw [hsum z']; exact hl _
        · rw [hsum z']; exact hm z'

/-- After the last quoted date before `T` the price may as well stand still: hedging the remaining
observations costs nothing when the payoff is concave in the sum. -/
theorem observe_still {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {b : ℝ → ℝ} (hb : HasLine fun x => -b x) :
    ∀ (ws : List ℝ), (∀ w ∈ ws, 0 ≤ w) → ∀ s x c,
      -φ (s + ws.sum * x) + env (fun x => -b x) x ≤ c →
      Observe (fun s' y' c' => ∃ Δ : ℝ, ∀ x₂ : ℝ, -φ s' ≤ c' + Δ * (x₂ - y') + b x₂) ws s x c
  | [], _, s, x, c, h => by
      obtain ⟨p, hp⟩ := env_line hb x
      refine ⟨p, fun x₂ => ?_⟩
      have := hp x₂
      simp only [List.sum_nil, zero_mul, add_zero] at h
      linarith
  | v :: ws, hw, s, x, c, h => by
      simp only [List.sum_cons] at h
      obtain ⟨r, hr⟩ : ∃ r, ∀ z, (-φ (s + (v + ws.sum) * z) + env (fun x => -b x) z) ≤
          (-φ (s + (v + ws.sum) * x) + env (fun x => -b x) x) + r * (z - x) := by
        apply exists_line (le_refl _)
        intro a d ha hd
        have had : 0 < d - a := by linarith
        have k := hφ.2 (mem_univ (s + (v + ws.sum) * a)) (mem_univ (s + (v + ws.sum) * d))
          (show 0 ≤ (d - x) / (d - a) from div_nonneg (by linarith) had.le)
          (show 0 ≤ (x - a) / (d - a) from div_nonneg (by linarith) had.le)
          (by field_simp; ring)
        have e : ((d - x) / (d - a)) • (s + (v + ws.sum) * a) + ((x - a) / (d - a)) •
            (s + (v + ws.sum) * d) = s + (v + ws.sum) * x := by
          simp only [smul_eq_mul]; field_simp; ring
        rw [e] at k
        simp only [smul_eq_mul] at k
        have k' := mul_le_mul_of_nonneg_right k had.le
        have e' : ((d - x) / (d - a) * φ (s + (v + ws.sum) * a)
            + (x - a) / (d - a) * φ (s + (v + ws.sum) * d)) * (d - a)
            = (d - x) * φ (s + (v + ws.sum) * a) + (x - a) * φ (s + (v + ws.sum) * d) := by
          field_simp
        rw [e'] at k'
        have hc := env_concave hb ha.le hd.le
        nlinarith
      refine ⟨r, fun z => observe_still hφ hb ws (fun w h' => hw w (List.mem_cons_of_mem _ h')) _ _ _ ?_⟩
      have := hr z
      have e : s + v * z + ws.sum * z = s + (v + ws.sum) * z := by ring
      rw [e]
      linarith

/-- If all observations equal the starting price, nothing is earned. -/
theorem observe_same {K : ℝ → ℝ → ℝ → Prop} : ∀ (ws : List ℝ) (s y c : ℝ),
    Observe K ws s y c → K (s + ws.sum * y) y c
  | [], s, y, c, h => by simpa [Observe] using h
  | w :: ws, s, y, c, ⟨Δ, h⟩ => by
      have := observe_same ws _ _ _ (h y)
      simp only [sub_self, mul_zero, add_zero] at this
      convert this using 1
      rw [List.sum_cons]; ring

/-- **Lowest price, two maturities.** Static payoffs `b₁`, `b₂` and cash `c` superhedge
`-φ (weighted sum)` for the Asian option with observation weights `ws₁` before `t₁` and `ws₂` between
`t₁` and `T` if and only if they superhedge `-φ (w₁ z + w₂ x₁)`: one early price `z`, then the price at
`t₁`. -/
theorem lowest_two {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {ws₁ ws₂ : List ℝ}
    (h₁ : ∀ w ∈ ws₁, 0 ≤ w) (h₂ : ∀ w ∈ ws₂, 0 ≤ w) (b₁ b₂ : ℝ → ℝ) (u c : ℝ) :
    Asian (fun s _ => -φ s) [(ws₁, b₁), (ws₂, b₂)] 0 u c ↔
      ∃ Δ₀ : ℝ, ∀ z : ℝ, ∃ Δ₁ : ℝ, ∀ x₁ : ℝ, ∃ Δ₂ : ℝ, ∀ x₂ : ℝ,
        -φ (ws₁.sum * z + ws₂.sum * x₁) ≤
          c + Δ₀ * (z - u) + Δ₁ * (x₁ - z) + b₁ x₁ + Δ₂ * (x₂ - x₁) + b₂ x₂ := by
  constructor
  · intro h
    -- first period: all observations equal
    have first : ∃ Δ₀ : ℝ, ∀ z : ℝ, ∃ Δ₁ : ℝ, ∀ x₁ : ℝ,
        Asian (fun s _ => -φ s) [(ws₂, b₂)] (ws₁.sum * z) x₁
          (c + Δ₀ * (z - u) + Δ₁ * (x₁ - z) + b₁ x₁) := by
      cases ws₁ with
      | nil =>
          obtain ⟨Δ, h⟩ := h
          refine ⟨Δ, fun z => ⟨Δ, fun x₁ => ?_⟩⟩
          have := h x₁
          simp only [List.sum_nil, zero_mul]
          convert this using 1
          ring
      | cons w ws =>
          obtain ⟨Δ₀, h⟩ := h
          refine ⟨Δ₀, fun z => ?_⟩
          obtain ⟨Δ₁, h'⟩ := observe_same ws _ _ _ (h z)
          refine ⟨Δ₁, fun x₁ => ?_⟩
          have := h' x₁
          convert this using 1
          rw [List.sum_cons]; ring
    obtain ⟨Δ₀, h⟩ := first
    refine ⟨Δ₀, fun z => ?_⟩
    obtain ⟨Δ₁, h⟩ := h z
    refine ⟨Δ₁, fun x₁ => ?_⟩
    obtain ⟨Δ₂, h'⟩ := observe_same ws₂ _ _ _ (h x₁)
    exact ⟨Δ₂, fun x₂ => h' x₂⟩
  · rintro ⟨Δ₀, h⟩
    have hb : HasLine fun x => -b₂ x := by
      obtain ⟨Δ₁, h'⟩ := h u
      obtain ⟨Δ₂, h''⟩ := h' u
      exact ⟨c + Δ₀ * (u - u) + Δ₁ * (u - u) + b₁ u - Δ₂ * u + φ (ws₁.sum * u + ws₂.sum * u), Δ₂,
        fun x => by have := h'' x; linarith⟩
    -- value just after `t₁`
    have hV : ∀ s s', s ≤ s' → Antitone fun x =>
        (-φ (s' + ws₂.sum * x) + env (fun x => -b₂ x) x) -
          (-φ (s + ws₂.sum * x) + env (fun x => -b₂ x) x) := by
      intro s s' hs x x' hx
      have hω : 0 ≤ ws₂.sum := List.sum_nonneg h₂
      have k := convex_incr hφ (u := s + ws₂.sum * x) (v := s' + ws₂.sum * x)
        (t := ws₂.sum * (x' - x)) (by linarith) (mul_nonneg hω (by linarith)) (mem_univ _) (mem_univ _)
      have e1 : s + ws₂.sum * x + ws₂.sum * (x' - x) = s + ws₂.sum * x' := by ring
      have e2 : s' + ws₂.sum * x + ws₂.sum * (x' - x) = s' + ws₂.sum * x' := by ring
      rw [e1, e2] at k
      simp only
      linarith
    have one : ∀ z, ∃ Δ₁, ∀ x₁, -φ (0 + ws₁.sum * z + ws₂.sum * x₁) + env (fun x => -b₂ x) x₁ - b₁ x₁ ≤
        (c + Δ₀ * (z - u)) + Δ₁ * (x₁ - z) := by
      intro z
      obtain ⟨Δ₁, h'⟩ := h z
      refine ⟨Δ₁, fun x₁ => ?_⟩
      obtain ⟨Δ₂, h''⟩ := h' x₁
      have : env (fun x => -b₂ x) x₁ ≤
          c + Δ₀ * (z - u) + Δ₁ * (x₁ - z) + b₁ x₁ + φ (ws₁.sum * z + ws₂.sum * x₁) :=
        env_le (p := Δ₂) fun x₂ => by have := h'' x₂; linarith
      rw [zero_add]
      linarith
    refine observe_of_one hV b₁ _ ?_ ws₁ h₁ 0 u c Δ₀ (fun z => ?_) fun z => ?_
    · intro s y c' hl hc
      obtain ⟨p, hp⟩ := env_line hl y
      refine ⟨p, fun x₁ => observe_still hφ hb ws₂ h₂ _ _ _ ?_⟩
      have := hp x₁
      linarith
    · obtain ⟨Δ₁, h'⟩ := one z
      exact ⟨c + Δ₀ * (z - u) - Δ₁ * z, Δ₁, fun x₁ => by linarith [h' x₁]⟩
    · obtain ⟨Δ₁, h'⟩ := one z
      exact env_le (p := Δ₁) h'

/-- **Lowest price, one maturity `T` that is itself an averaging date** with weight `w`. The
observations before `T` can be replaced by one early price `z` that carries their whole weight. -/
theorem lowest_one {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {ws : List ℝ} (h₁ : ∀ v ∈ ws, 0 ≤ v)
    {w : ℝ} (hw : 0 ≤ w) (b : ℝ → ℝ) (u c : ℝ) :
    Asian (fun s x => -φ (s + w * x)) [(ws, b)] 0 u c ↔
      ∃ Δ₀ : ℝ, ∀ z : ℝ, ∃ Δ₁ : ℝ, ∀ x : ℝ,
        -φ (ws.sum * z + w * x) ≤ c + Δ₀ * (z - u) + Δ₁ * (x - z) + b x := by
  constructor
  · intro h
    cases ws with
    | nil =>
        obtain ⟨Δ, h⟩ := h
        refine ⟨Δ, fun z => ⟨Δ, fun x => ?_⟩⟩
        have := h x
        simp only [Asian] at this
        simp only [List.sum_nil, zero_mul]
        linarith
    | cons v ws =>
        obtain ⟨Δ₀, h⟩ := h
        refine ⟨Δ₀, fun z => ?_⟩
        obtain ⟨Δ₁, h'⟩ := observe_same ws _ _ _ (h z)
        refine ⟨Δ₁, fun x => ?_⟩
        have := h' x
        simp only [Asian] at this
        have e : (v :: ws).sum * z + w * x = 0 + v * z + ws.sum * z + w * x := by
          rw [List.sum_cons]; ring
        rw [e]
        linarith
  · rintro ⟨Δ₀, h⟩
    have hV : ∀ s s', s ≤ s' → Antitone fun x => -φ (s' + w * x) - -φ (s + w * x) := by
      intro s s' hs x x' hx
      have k := convex_incr hφ (u := s + w * x) (v := s' + w * x)
        (t := w * (x' - x)) (by linarith) (mul_nonneg hw (by linarith)) (mem_univ _) (mem_univ _)
      have e1 : s + w * x + w * (x' - x) = s + w * x' := by ring
      have e2 : s' + w * x + w * (x' - x) = s' + w * x' := by ring
      rw [e1, e2] at k
      simp only
      linarith
    refine observe_of_one hV b _ ?_ ws h₁ 0 u c Δ₀ (fun z => ?_) fun z => ?_
    · intro s y c' hl hc
      obtain ⟨p, hp⟩ := env_line hl y
      refine ⟨p, fun x => ?_⟩
      have := hp x
      simp only [Asian]
      linarith
    · obtain ⟨Δ₁, h'⟩ := h z
      exact ⟨c + Δ₀ * (z - u) - Δ₁ * z, Δ₁, fun x => by rw [zero_add]; linarith [h' x]⟩
    · obtain ⟨Δ₁, h'⟩ := h z
      exact env_le (p := Δ₁) fun x => by rw [zero_add]; linarith [h' x]

end AsianHedge
