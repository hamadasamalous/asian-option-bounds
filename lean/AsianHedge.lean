import Mathlib

/-!
# Superhedging an Asian option when vanilla options with several maturities are traded

A *schedule* is a list of periods.  A period is a pair `(ws, b)`:
* `ws` is the list of averaging weights of the observations made inside the period, in time order;
* `b` is the payoff, at the maturity that ends the period, of the static vanilla position.

State of the trader: running weighted sum `s`, current price `y`, cash `c`.
Between two events the trader holds a number of shares chosen from the past only; this is what the
alternation `∃ position, ∀ next price` says.

* `Asian V L s y c`: whatever the prices at all observations and maturities, the trader ends with at
  least `V (running sum) (last price)`.
* `Simple V L s y c`: the same when every period has a single observation, made at its maturity.

Main result `asian_iff_simple`: for a payoff `φ (weighted sum)` with `φ` convex and weights `≥ 0`,
exactly the same static positions and initial cash are enough for the Asian option and for the simple
payoff in which every weight of a period is moved to the maturity that ends the period.

Also here: `asian_iff_simple_general` (payoffs that also depend on the last price),
`price_le_of_simple` (what the hedge implies for expected payoffs in finitely branching models),
`convexity_needed` and `nonneg_weights_needed` (the assumptions cannot be dropped).
-/

open Set

namespace AsianHedge

/-! ### Lines above a function -/

/-- If every chord of `f` across `y` passes below `e`, some line through `(y, e)` lies above `f`. -/
theorem exists_line {f : ℝ → ℝ} {y e : ℝ} (hy : f y ≤ e)
    (h : ∀ a b, a < y → y < b → (b - y) * f a + (y - a) * f b ≤ (b - a) * e) :
    ∃ p, ∀ x, f x ≤ e + p * (x - y) := by
  let S : Set ℝ := {r | ∃ b, y < b ∧ r = (f b - e) / (b - y)}
  have hne : S.Nonempty := ⟨_, y + 1, by linarith, rfl⟩
  have hub : ∀ a, a < y → ∀ r ∈ S, r ≤ (e - f a) / (y - a) := by
    rintro a ha r ⟨b, hb, rfl⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [h a b ha hb]
  have hbdd : BddAbove S := ⟨_, hub (y - 1) (by linarith)⟩
  refine ⟨sSup S, fun x => ?_⟩
  rcases lt_trichotomy x y with hx | rfl | hx
  · have h1 : sSup S ≤ (e - f x) / (y - x) := csSup_le hne (hub x hx)
    have h2 : sSup S * (y - x) ≤ e - f x := (le_div_iff₀ (by linarith)).1 h1
    nlinarith
  · simpa using hy
  · have h1 : (f x - e) / (x - y) ≤ sSup S := le_csSup hbdd ⟨x, hx, rfl⟩
    have h2 : f x - e ≤ sSup S * (x - y) := (div_le_iff₀ (by linarith)).1 h1
    linarith

/-- `f` lies below some line. -/
def HasLine (f : ℝ → ℝ) : Prop := ∃ r p, ∀ x, f x ≤ r + p * x

/-- Concave envelope: the smallest value at `y` of a line above `f`. -/
noncomputable def env (f : ℝ → ℝ) (y : ℝ) : ℝ := sInf {r | ∃ p, ∀ x, f x ≤ r + p * (x - y)}

theorem env_le {f : ℝ → ℝ} {y r p : ℝ} (h : ∀ x, f x ≤ r + p * (x - y)) : env f y ≤ r := by
  refine csInf_le ⟨f y, ?_⟩ ⟨p, h⟩
  rintro r' ⟨p', hp'⟩
  simpa using hp' y

/-- The envelope is attained by a line above `f`. -/
theorem env_line {f : ℝ → ℝ} (hf : HasLine f) (y : ℝ) :
    ∃ p, ∀ x, f x ≤ env f y + p * (x - y) := by
  have hne : {r | ∃ p, ∀ x, f x ≤ r + p * (x - y)}.Nonempty := by
    obtain ⟨r, p, h⟩ := hf
    exact ⟨r + p * y, p, fun x => by linarith [h x]⟩
  apply exists_line
  · refine le_csInf hne ?_
    rintro r ⟨p, hp⟩
    simpa using hp y
  · intro a b ha hb
    have h1 : ((b - y) * f a + (y - a) * f b) / (b - a) ≤ env f y := by
      refine le_csInf hne ?_
      rintro r ⟨p, hp⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (hp a) (by linarith : (0:ℝ) ≤ b - y),
        mul_le_mul_of_nonneg_left (hp b) (by linarith : (0:ℝ) ≤ y - a)]
    rw [div_le_iff₀ (by linarith)] at h1
    linarith

/-- A nondecreasing function and a decreasing line cross at one level. -/
theorem exists_level {D : ℝ → ℝ} (hD : Monotone D) {α κ : ℝ} (hκ : 0 < κ) :
    ∃ c, ∀ z, (D z ≤ c ∧ c ≤ α - κ * z) ∨ (c ≤ D z ∧ α - κ * z ≤ c) := by
  let A : Set ℝ := {z | D z ≤ α - κ * z}
  have hne : A.Nonempty := by
    refine ⟨min 0 ((α - D 0) / κ), ?_⟩
    have h1 : D (min 0 ((α - D 0) / κ)) ≤ D 0 := hD (min_le_left _ _)
    have h2 : κ * min 0 ((α - D 0) / κ) ≤ α - D 0 := by
      calc κ * min 0 ((α - D 0) / κ) ≤ κ * ((α - D 0) / κ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
        _ = α - D 0 := by field_simp
    show D _ ≤ _
    linarith
  have hbdd : BddAbove A := by
    refine ⟨max 0 ((α - D 0) / κ), fun z hz => ?_⟩
    by_contra hcon
    push Not at hcon
    have h0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hcon
    have h1 : (α - D 0) / κ < z := lt_of_le_of_lt (le_max_right _ _) hcon
    have h2 : α - D 0 < z * κ := (div_lt_iff₀ hκ).1 h1
    have h3 : D 0 ≤ D z := hD h0.le
    have h4 : D z ≤ α - κ * z := hz
    nlinarith
  set z₀ := sSup A with hz₀
  refine ⟨α - κ * z₀, fun z => ?_⟩
  rcases lt_trichotomy z z₀ with hz | rfl | hz
  · left
    refine ⟨?_, by nlinarith⟩
    by_contra hcon
    push Not at hcon
    have hpos : 0 < (D z - (α - κ * z₀)) / κ := div_pos (by linarith) hκ
    obtain ⟨a, haA, ha⟩ := exists_lt_of_lt_csSup hne
      (show max z (z₀ - (D z - (α - κ * z₀)) / κ) < sSup A from
        max_lt hz (by rw [← hz₀]; linarith))
    have h1 : z < a := lt_of_le_of_lt (le_max_left _ _) ha
    have h2 : z₀ - (D z - (α - κ * z₀)) / κ < a := lt_of_le_of_lt (le_max_right _ _) ha
    have h3 : z₀ - a < (D z - (α - κ * z₀)) / κ := by linarith
    have h4 : (z₀ - a) * κ < D z - (α - κ * z₀) := (lt_div_iff₀ hκ).1 h3
    have h5 : D z ≤ D a := hD h1.le
    have h6 : D a ≤ α - κ * a := haA
    nlinarith
  · rcases le_total (D (sSup A)) (α - κ * sSup A) with h | h
    · exact Or.inl ⟨h, le_refl _⟩
    · exact Or.inr ⟨h, le_refl _⟩
  · right
    refine ⟨?_, by nlinarith⟩
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ((α - κ * z₀) - D z) / κ := div_pos (by linarith) hκ
    obtain ⟨a, ha1, ha2⟩ := exists_between
      (show z₀ < min z (z₀ + ((α - κ * z₀) - D z) / κ) from lt_min hz (by linarith))
    have h1 : a < z := lt_of_lt_of_le ha2 (min_le_left _ _)
    have h2 : a < z₀ + ((α - κ * z₀) - D z) / κ := lt_of_lt_of_le ha2 (min_le_right _ _)
    have h3 : a - z₀ < ((α - κ * z₀) - D z) / κ := by linarith
    have h4 : (a - z₀) * κ < (α - κ * z₀) - D z := (lt_div_iff₀ hκ).1 h3
    have h5 : D a ≤ D z := hD h1.le
    have h6 : a ∉ A := fun hA => absurd (le_csSup hbdd hA) (by rw [← hz₀]; linarith)
    have h7 : α - κ * a < D a := not_le.1 h6
    nlinarith

/-- **Key lemma.** If `g - f` is nondecreasing, so is the difference of the concave envelopes. -/
theorem env_sub_mono {f g : ℝ → ℝ} (hf : HasLine f) (hg : HasLine g)
    (h : Monotone fun x => g x - f x) : Monotone fun y => env g y - env f y := by
  intro y y' hyy'
  obtain ⟨p, hp⟩ := env_line hg y'
  obtain ⟨q, hq⟩ := env_line hf y
  suffices H : env g y + env f y' ≤ env g y' + env f y by
    show env g y - env f y ≤ env g y' - env f y'
    linarith
  rcases le_or_gt q p with hqp | hpq
  · have h1 : env g y ≤ env g y' + p * (y - y') :=
      env_le (p := p) fun x => by linarith [hp x]
    have h2 : env f y' ≤ env f y + q * (y' - y) :=
      env_le (p := q) fun x => by linarith [hq x]
    nlinarith
  · obtain ⟨c, hc⟩ := exists_level h (α := env g y' - p * y' - env f y + q * y)
      (κ := q - p) (by linarith)
    have h1 : env g y ≤ env f y + c := by
      refine env_le (p := q) fun x => ?_
      rcases hc x with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith [hq x]
      · linarith [hp x]
    have h2 : env f y' ≤ env g y' - c := by
      refine env_le (p := p) fun x => ?_
      rcases hc x with ⟨-, h1⟩ | ⟨h2, -⟩
      · linarith [hq x]
      · linarith [hp x]
    linarith

/-! ### The class of value functions -/

/-- Convex in the running sum, with increments in the running sum that are nondecreasing in the price. -/
structure GoodOn (I : Set ℝ) (V : ℝ → ℝ → ℝ) : Prop where
  conv : ∀ x, ConvexOn ℝ I fun s => V s x
  mono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → Monotone fun x => V s' x - V s x

/-- Increments of a convex function are nondecreasing. -/
theorem convex_incr {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h) {u v t : ℝ} (huv : u ≤ v)
    (ht : 0 ≤ t) (hu : u ∈ I) (hvt : v + t ∈ I) : h v + h (u + t) ≤ h u + h (v + t) := by
  rcases eq_or_lt_of_le (show 0 ≤ v - u + t by linarith) with h0 | h0
  · have h1 : v = u := by linarith
    have h2 : t = 0 := by linarith
    subst h1; subst h2; simp
  · have e1 : (t / (v - u + t)) • u + ((v - u) / (v - u + t)) • (v + t) = v := by
      simp only [smul_eq_mul]; field_simp; ring
    have e2 : ((v - u) / (v - u + t)) • u + (t / (v - u + t)) • (v + t) = u + t := by
      simp only [smul_eq_mul]; field_simp; ring
    have s1 : t / (v - u + t) + (v - u) / (v - u + t) = 1 := by field_simp; ring
    have p1 : 0 ≤ t / (v - u + t) := by positivity
    have p2 : 0 ≤ (v - u) / (v - u + t) := div_nonneg (by linarith) h0.le
    have k1 := hh.2 hu hvt p1 p2 s1
    have k2 := hh.2 hu hvt p2 p1 (by linarith)
    rw [e1] at k1
    rw [e2] at k2
    simp only [smul_eq_mul] at k1 k2
    have k3 : t / (v - u + t) * h u + (v - u) / (v - u + t) * h u = h u := by
      rw [← add_mul, s1, one_mul]
    have k4 : t / (v - u + t) * h (v + t) + (v - u) / (v - u + t) * h (v + t) = h (v + t) := by
      rw [← add_mul, s1, one_mul]
    linarith

/-- Payoff at a maturity if the whole weight `w` is put on the price at that maturity. -/
def merged (V : ℝ → ℝ → ℝ) (w : ℝ) (b : ℝ → ℝ) (s x : ℝ) : ℝ := V (s + w * x) x - b x

/-- The running sums for which the period can be superhedged. -/
def nextDom (I : Set ℝ) (V : ℝ → ℝ → ℝ) (w : ℝ) (b : ℝ → ℝ) : Set ℝ :=
  {s | (∀ x, s + w * x ∈ I) ∧ HasLine (merged V w b s)}

/-- **The class is preserved** by one period of the backward recursion. -/
theorem GoodOn.next {I : Set ℝ} {V : ℝ → ℝ → ℝ} (hV : GoodOn I V) {w : ℝ} (hw : 0 ≤ w)
    (b : ℝ → ℝ) : GoodOn (nextDom I V w b) fun s y => env (merged V w b s) y := by
  have key : ∀ s₀ ∈ nextDom I V w b, ∀ s₁ ∈ nextDom I V w b, ∀ a₀ a₁ : ℝ, 0 ≤ a₀ → 0 ≤ a₁ →
      a₀ + a₁ = 1 → ∀ x, a₀ * s₀ + a₁ * s₁ + w * x ∈ I ∧
        merged V w b (a₀ * s₀ + a₁ * s₁) x ≤ a₀ * merged V w b s₀ x + a₁ * merged V w b s₁ x := by
    intro s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha x
    have e : a₀ • (s₀ + w * x) + a₁ • (s₁ + w * x) = a₀ * s₀ + a₁ * s₁ + w * x := by
      simp only [smul_eq_mul]
      have : a₀ * (w * x) + a₁ * (w * x) = w * x := by rw [← add_mul, ha, one_mul]
      linarith
    have k1 := (hV.conv x).1 (h₀.1 x) (h₁.1 x) ha₀ ha₁ ha
    have k2 := (hV.conv x).2 (h₀.1 x) (h₁.1 x) ha₀ ha₁ ha
    rw [e] at k1 k2
    refine ⟨k1, ?_⟩
    simp only [smul_eq_mul] at k2
    have : a₀ * b x + a₁ * b x = b x := by rw [← add_mul, ha, one_mul]
    simp only [merged]
    linarith
  refine ⟨fun y => ⟨?_, ?_⟩, ?_⟩
  · intro s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha
    simp only [smul_eq_mul]
    refine ⟨fun x => (key s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha x).1, ?_⟩
    obtain ⟨r₀, p₀, hl₀⟩ := h₀.2
    obtain ⟨r₁, p₁, hl₁⟩ := h₁.2
    refine ⟨a₀ * r₀ + a₁ * r₁, a₀ * p₀ + a₁ * p₁, fun x => ?_⟩
    have := (key s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha x).2
    nlinarith [mul_le_mul_of_nonneg_left (hl₀ x) ha₀, mul_le_mul_of_nonneg_left (hl₁ x) ha₁]
  · intro s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha
    simp only [smul_eq_mul]
    obtain ⟨p₀, hl₀⟩ := env_line h₀.2 y
    obtain ⟨p₁, hl₁⟩ := env_line h₁.2 y
    refine env_le (p := a₀ * p₀ + a₁ * p₁) fun x => ?_
    have := (key s₀ h₀ s₁ h₁ a₀ a₁ ha₀ ha₁ ha x).2
    nlinarith [mul_le_mul_of_nonneg_left (hl₀ x) ha₀, mul_le_mul_of_nonneg_left (hl₁ x) ha₁]
  · intro s hs s' hs' hss'
    refine env_sub_mono hs.2 hs'.2 ?_
    intro x x' hxx'
    have h1 := hV.mono (s + w * x) (hs.1 x) (s' + w * x) (hs'.1 x) (by linarith) hxx'
    have h2 := convex_incr (hV.conv x') (u := s + w * x) (v := s' + w * x) (t := w * (x' - x))
      (by linarith) (mul_nonneg hw (by linarith)) (hs.1 x)
      (by have := hs'.1 x'; convert this using 1; ring)
    have e1 : s + w * x + w * (x' - x) = s + w * x' := by ring
    have e2 : s' + w * x + w * (x' - x) = s' + w * x' := by ring
    rw [e1, e2] at h2
    simp only [merged]
    simp only at h1
    linarith

/-- **One observation.** Moving the weight `w` from the price `z` seen now to the price `x` at the
maturity costs nothing: the loss is at most linear in `x - z`. -/
theorem GoodOn.observe {I : Set ℝ} {V : ℝ → ℝ → ℝ} (hV : GoodOn I V) {w ω : ℝ} (hw : 0 ≤ w)
    (hω : 0 ≤ ω) {s : ℝ} (hs : ∀ x, s + (w + ω) * x ∈ I) (z : ℝ) :
    (∀ x, s + w * z + ω * x ∈ I) ∧
      ∃ γ, ∀ x, V (s + w * z + ω * x) x + γ * (x - z) ≤ V (s + (w + ω) * x) x := by
  have hI := (hV.conv 0).1
  -- a point between two points of `I`
  have mem : ∀ a b : ℝ, s + w * a + ω * b ∈ I := by
    intro a b
    rcases eq_or_lt_of_le (show 0 ≤ w + ω by linarith) with h0 | h0
    · have h1 : w = 0 := by linarith
      have h2 : ω = 0 := by linarith
      have := hs 0
      subst h1; subst h2; simpa using this
    · have := hs ((w * a + ω * b) / (w + ω))
      convert this using 1
      field_simp
      ring
  refine ⟨fun x => mem z x, ?_⟩
  -- supporting line at `z` of the concave function `t ↦ - V (s + w t + ω z) z`
  obtain ⟨p, hp⟩ : ∃ p, ∀ x, -V (s + w * x + ω * z) z ≤ -V (s + w * z + ω * z) z + p * (x - z) := by
    apply exists_line (le_refl _)
    intro a b ha hb
    have hab : 0 < b - a := by linarith
    have k := (hV.conv z).2 (mem a z) (mem b z)
      (show 0 ≤ (b - z) / (b - a) from div_nonneg (by linarith) hab.le)
      (show 0 ≤ (z - a) / (b - a) from div_nonneg (by linarith) hab.le)
      (by field_simp; ring)
    have e : ((b - z) / (b - a)) • (s + w * a + ω * z) + ((z - a) / (b - a)) • (s + w * b + ω * z)
        = s + w * z + ω * z := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at k
    simp only [smul_eq_mul] at k
    have k' : V (s + w * z + ω * z) z * (b - a) ≤
        (b - z) * V (s + w * a + ω * z) z + (z - a) * V (s + w * b + ω * z) z := by
      have := mul_le_mul_of_nonneg_right k hab.le
      have e' : ((b - z) / (b - a) * V (s + w * a + ω * z) z
          + (z - a) / (b - a) * V (s + w * b + ω * z) z) * (b - a)
          = (b - z) * V (s + w * a + ω * z) z + (z - a) * V (s + w * b + ω * z) z := by
        field_simp
      linarith
    linarith
  refine ⟨-p, fun x => ?_⟩
  have hx := hp x
  have e0 : s + (w + ω) * x = s + w * x + ω * x := by ring
  rw [e0]
  rcases le_total z x with hzx | hxz
  · -- price goes up
    have h1 := hV.mono (s + w * z + ω * x) (mem z x) (s + w * x + ω * x) (mem x x)
      (by nlinarith) hzx
    have h2 := convex_incr (hV.conv z) (u := s + w * z + ω * z) (v := s + w * x + ω * z)
      (t := ω * (x - z)) (by nlinarith) (mul_nonneg hω (by linarith)) (mem z z)
      (by have := mem x x; convert this using 1; ring)
    have e1 : s + w * z + ω * z + ω * (x - z) = s + w * z + ω * x := by ring
    have e2 : s + w * x + ω * z + ω * (x - z) = s + w * x + ω * x := by ring
    rw [e1, e2] at h2
    simp only at h1
    linarith
  · -- price goes down
    have h1 := hV.mono (s + w * x + ω * x) (mem x x) (s + w * z + ω * x) (mem z x)
      (by nlinarith) hxz
    have h2 := convex_incr (hV.conv z) (u := s + w * x + ω * x) (v := s + w * z + ω * x)
      (t := ω * (z - x)) (by nlinarith) (mul_nonneg hω (by linarith)) (mem x x)
      (by have := mem z z; convert this using 1; ring)
    have e1 : s + w * x + ω * x + ω * (z - x) = s + w * x + ω * z := by ring
    have e2 : s + w * z + ω * x + ω * (z - x) = s + w * z + ω * z := by ring
    rw [e1, e2] at h2
    simp only at h1
    linarith

/-! ### The two hedging problems -/

/-- Weights of the observations inside a period, and static payoff at the maturity that ends it. -/
abbrev Period := List ℝ × (ℝ → ℝ)

/-- Trading through the observations of one period; `K` is what must be possible afterwards. -/
def Observe (K : ℝ → ℝ → ℝ → Prop) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], s, y, c => K s y c
  | w :: ws, s, y, c => ∃ Δ : ℝ, ∀ z : ℝ, Observe K ws (s + w * z) z (c + Δ * (z - y))

/-- The Asian option can be superhedged from running sum `s`, price `y` and cash `c`. -/
def Asian (V : ℝ → ℝ → ℝ) : List Period → ℝ → ℝ → ℝ → Prop
  | [], s, y, c => V s y ≤ c
  | (ws, b) :: L, s, y, c =>
      Observe (fun s' y' c' => ∃ Δ : ℝ, ∀ x : ℝ, Asian V L s' x (c' + Δ * (x - y') + b x)) ws s y c

/-- The simple payoff: every weight of a period is put on the price at the maturity that ends it. -/
def Simple (V : ℝ → ℝ → ℝ) : List Period → ℝ → ℝ → ℝ → Prop
  | [], s, y, c => V s y ≤ c
  | (ws, b) :: L, s, y, c =>
      ∃ Δ : ℝ, ∀ x : ℝ, Simple V L (s + ws.sum * x) x (c + Δ * (x - y) + b x)

/-! ### Value function of the simple problem -/

noncomputable def val (V : ℝ → ℝ → ℝ) : List Period → ℝ → ℝ → ℝ
  | [] => V
  | (ws, b) :: L => fun s y => env (merged (val V L) ws.sum b s) y

noncomputable def dom (V : ℝ → ℝ → ℝ) : List Period → Set ℝ
  | [] => univ
  | (ws, b) :: L => nextDom (dom V L) (val V L) ws.sum b

theorem good_val {V : ℝ → ℝ → ℝ} (hV : GoodOn univ V) :
    ∀ L : List Period, (∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w) → GoodOn (dom V L) (val V L)
  | [], _ => hV
  | (ws, b) :: L, h => by
      have ih := good_val hV L fun P hP => h P (List.mem_cons_of_mem _ hP)
      exact ih.next (List.sum_nonneg fun w hw => h (ws, b) List.mem_cons_self w hw) b

theorem simple_iff_val {V : ℝ → ℝ → ℝ} :
    ∀ (L : List Period) (s y c : ℝ), Simple V L s y c ↔ s ∈ dom V L ∧ val V L s y ≤ c
  | [], s, y, c => by simp [Simple, dom, val]
  | (ws, b) :: L, s, y, c => by
      constructor
      · rintro ⟨Δ, h⟩
        have h' := fun x => (simple_iff_val L _ _ _).1 (h x)
        refine ⟨⟨fun x => (h' x).1, c - Δ * y, Δ, fun x => ?_⟩, ?_⟩
        · have := (h' x).2
          simp only [merged]; linarith
        · refine env_le (p := Δ) fun x => ?_
          have := (h' x).2
          simp only [merged]; linarith
      · rintro ⟨hs, hc⟩
        obtain ⟨p, hp⟩ := env_line hs.2 y
        refine ⟨p, fun x => (simple_iff_val L _ _ _).2 ⟨hs.1 x, ?_⟩⟩
        have h1 := hp x
        have h2 : env (merged (val V L) ws.sum b s) y ≤ c := hc
        simp only [merged] at h1 h2
        linarith

/-- Trading through the observations of one period keeps the cash above the value function of the
simple problem with the remaining weights merged. -/
theorem observe_of_env {I : Set ℝ} {V : ℝ → ℝ → ℝ} (hV : GoodOn I V) (b : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → Prop)
    (hK : ∀ s y c, s ∈ nextDom I V 0 b → env (merged V 0 b s) y ≤ c → K s y c) :
    ∀ (ws : List ℝ), (∀ w ∈ ws, 0 ≤ w) → ∀ s y c, s ∈ nextDom I V ws.sum b →
      env (merged V ws.sum b s) y ≤ c → Observe K ws s y c
  | [], _, s, y, c, hs, hc => by
      simpa [Observe] using hK s y c (by simpa using hs) (by simpa using hc)
  | w :: ws, h, s, y, c, hs, hc => by
      rw [List.sum_cons] at hs hc
      have hw : 0 ≤ w := h w List.mem_cons_self
      have hω : 0 ≤ ws.sum := List.sum_nonneg fun v hv => h v (List.mem_cons_of_mem _ hv)
      obtain ⟨p, hp⟩ := env_line hs.2 y
      refine ⟨p, fun z => ?_⟩
      obtain ⟨hmem, γ, hγ⟩ := hV.observe hw hω hs.1 z
      obtain ⟨q, hq⟩ := env_line hs.2 z
      have hz : env (merged V (w + ws.sum) b s) z ≤ env (merged V (w + ws.sum) b s) y + p * (z - y) :=
        env_le (p := p) fun x => by linarith [hp x]
      have line : ∀ x, merged V ws.sum b (s + w * z) x ≤
          env (merged V (w + ws.sum) b s) z + (q - γ) * (x - z) := by
        intro x
        have h1 := hγ x
        have h2 := hq x
        simp only [merged] at h2 ⊢
        linarith
      refine observe_of_env hV b K hK ws (fun v hv => h v (List.mem_cons_of_mem _ hv)) _ _ _
        ⟨hmem, env (merged V (w + ws.sum) b s) z - (q - γ) * z, q - γ, fun x => by
          linarith [line x]⟩ ?_
      exact (env_le line).trans (by linarith)

theorem asian_of_val {V : ℝ → ℝ → ℝ} (hV : GoodOn univ V) :
    ∀ L : List Period, (∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w) → ∀ s y c, s ∈ dom V L → val V L s y ≤ c →
      Asian V L s y c
  | [], _, s, y, c, _, hc => hc
  | (ws, b) :: L, h, s, y, c, hs, hc => by
      have hL : ∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w := fun P hP => h P (List.mem_cons_of_mem _ hP)
      refine observe_of_env (good_val hV L hL) b _ ?_ ws (h (ws, b) List.mem_cons_self) s y c hs hc
      intro s' y' c' hs' hc'
      obtain ⟨p, hp⟩ := env_line hs'.2 y'
      refine ⟨p, fun x => asian_of_val hV L hL _ _ _ (by simpa using hs'.1 x) ?_⟩
      have h1 := hp x
      simp only [merged, zero_mul, add_zero] at h1 hc'
      linarith

/-- If all observations of a period are made at the price of its maturity, the Asian problem is the
simple one. -/
theorem observe_const {K : ℝ → ℝ → ℝ → Prop} : ∀ (ws : List ℝ) (s y c : ℝ),
    Observe K ws s y c → ∀ x, ∃ Δ : ℝ, (ws = [] ∧ K s y c) ∨
      (ws ≠ [] ∧ K (s + ws.sum * x) x (c + Δ * (x - y)))
  | [], s, y, c, h, _ => ⟨0, Or.inl ⟨rfl, h⟩⟩
  | w :: ws, s, y, c, ⟨Δ, h⟩, x => by
      refine ⟨Δ, Or.inr ⟨by simp, ?_⟩⟩
      obtain ⟨Δ', h' | h'⟩ := observe_const ws _ _ _ (h x) x
      · obtain ⟨rfl, h'⟩ := h'
        simpa using h'
      · have := h'.2
        simp only [sub_self, mul_zero, add_zero] at this
        convert this using 1
        rw [List.sum_cons]; ring

/-- The position taken at the start of the period can be chosen before the path is known. -/
theorem simple_of_asian {V : ℝ → ℝ → ℝ} :
    ∀ (L : List Period) (s y c : ℝ), Asian V L s y c → Simple V L s y c
  | [], _, _, _, h => h
  | ([], b) :: L, s, y, c, h => by
      obtain ⟨Δ, h⟩ := h
      refine ⟨Δ, fun x => ?_⟩
      simpa using simple_of_asian L _ _ _ (h x)
  | (w :: ws, b) :: L, s, y, c, h => by
      obtain ⟨Δ, h⟩ := h
      refine ⟨Δ, fun x => simple_of_asian L _ _ _ ?_⟩
      obtain ⟨Δ', h' | h'⟩ := observe_const ws _ _ _ (h x) x
      · obtain ⟨rfl, Δ'', h''⟩ := h'
        simpa using h'' x
      · obtain ⟨-, Δ'', h''⟩ := h'
        have := h'' x
        simp only [sub_self, mul_zero, add_zero] at this
        convert this using 1
        rw [List.sum_cons]; ring

/-- General form: payoffs `V (weighted sum) (last price)` that are convex in the sum and whose
increments in the sum are nondecreasing in the last price. -/
theorem asian_iff_simple_general {V : ℝ → ℝ → ℝ} (hV : GoodOn univ V) (L : List Period)
    (hL : ∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w) (s y c : ℝ) : Asian V L s y c ↔ Simple V L s y c := by
  refine ⟨simple_of_asian L s y c, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := (simple_iff_val L s y c).1 h
  exact asian_of_val hV L hL s y c h1 h2

/-- **Main theorem.** For a convex payoff of the weighted sum, with weights `≥ 0`, any number of
maturities and any number of observations between them: the Asian option and the simple payoff are
superhedged by exactly the same static positions and initial cash. -/
theorem asian_iff_simple {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (L : List Period)
    (hL : ∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w) (u c : ℝ) :
    Asian (fun s _ => φ s) L 0 u c ↔ Simple (fun s _ => φ s) L 0 u c :=
  asian_iff_simple_general
    ⟨fun _ => hφ, fun _ _ _ _ _ => by intro x x' _; simp⟩ L hL 0 u c

/-! ### Meaning of `Asian`: it bounds the price in every model

`Reach V L s y v`: from running sum `s` and price `y` some martingale model with finitely many
branches at each step gives `E [V (final sum) (final price) - (static payoffs)] = v`. -/

/-- `v` is the mean of the values `K x` over a law with finitely many atoms `x` and mean `y`. -/
def Mean (K : ℝ → ℝ → Prop) (y v : ℝ) : Prop :=
  ∃ (n : ℕ) (q x a : Fin n → ℝ), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i, q i * x i = y ∧
    (∀ i, K (x i) (a i)) ∧ v = ∑ i, q i * a i

def ReachObs (K : ℝ → ℝ → ℝ → Prop) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], s, y, v => K s y v
  | w :: ws, s, y, v => Mean (fun z a => ReachObs K ws (s + w * z) z a) y v

def Reach (V : ℝ → ℝ → ℝ) : List Period → ℝ → ℝ → ℝ → Prop
  | [], s, y, v => v = V s y
  | (ws, b) :: L, s, y, v =>
      ReachObs (fun s' y' v' => Mean (fun x a => Reach V L s' x (a + b x)) y' v') ws s y v

theorem mean_le {K : ℝ → ℝ → Prop} {y v c Δ : ℝ} (h : Mean K y v)
    (hK : ∀ x a, K x a → a ≤ c + Δ * (x - y)) : v ≤ c := by
  obtain ⟨n, q, x, a, hq, h1, hy, ha, rfl⟩ := h
  calc ∑ i, q i * a i ≤ ∑ i, q i * (c + Δ * (x i - y)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK _ _ (ha i)) (hq i)
    _ = (c - Δ * y) * ∑ i, q i + Δ * ∑ i, q i * x i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = c := by rw [h1, hy]; ring

theorem reachObs_le {K : ℝ → ℝ → ℝ → Prop} {R : ℝ → ℝ → ℝ → Prop}
    (hKR : ∀ s y c v, K s y c → R s y v → v ≤ c) :
    ∀ (ws : List ℝ) (s y c v : ℝ), Observe K ws s y c → ReachObs R ws s y v → v ≤ c
  | [], s, y, c, v, h, h' => hKR s y c v h h'
  | _ :: ws, _, _, _, _, ⟨_, h⟩, h' =>
      mean_le h' fun z _ ha => reachObs_le hKR ws _ _ _ _ (h z) ha

/-- A superhedge costs at least the expected payoff in every model (weak duality). -/
theorem reach_le_of_asian {V : ℝ → ℝ → ℝ} :
    ∀ (L : List Period) (s y c v : ℝ), Asian V L s y c → Reach V L s y v → v ≤ c
  | [], s, y, c, v, h, h' => by rw [show v = V s y from h']; exact h
  | (ws, b) :: L, s, y, c, v, h, h' => by
      refine reachObs_le ?_ ws s y c v h h'
      rintro s' y' c' v' ⟨Δ, hΔ⟩ hR
      refine mean_le (Δ := Δ) hR fun x a ha => ?_
      have := reach_le_of_asian L _ _ _ _ (hΔ x) ha
      linarith

/-- **Consequence for prices.** If a static position and cash `c` superhedge the simple payoff, no
martingale model prices the Asian option minus the static payoffs above `c`. -/
theorem price_le_of_simple {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (L : List Period)
    (hL : ∀ P ∈ L, ∀ w ∈ P.1, 0 ≤ w) {u c v : ℝ} (h : Simple (fun s _ => φ s) L 0 u c)
    (hv : Reach (fun s _ => φ s) L 0 u v) : v ≤ c :=
  reach_le_of_asian L 0 u c v ((asian_iff_simple hφ L hL u c).2 h) hv

/-! ### The assumptions cannot be dropped -/

/-- Without convexity the statement is false: payoff `-(price)²`, one maturity. -/
theorem convexity_needed :
    Simple (fun s _ => -s ^ 2) [([1], fun x => -x ^ 2)] 0 0 0 ∧
      ¬ Asian (fun s _ => -s ^ 2) [([1], fun x => -x ^ 2)] 0 0 0 := by
  constructor
  · refine ⟨0, fun x => ?_⟩
    simp [Simple]
  · rintro ⟨p, h⟩
    obtain ⟨δ, h⟩ := h 0
    have h1 := h (|δ| + 1)
    simp only [Asian] at h1
    have h2 : δ * (|δ| + 1) ≤ |δ| * (|δ| + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self δ) (by positivity)
    nlinarith [abs_nonneg δ]

/-- With a negative weight the statement is false: payoff `(X₂ - X₁)²`, two maturities. -/
theorem nonneg_weights_needed :
    Simple (fun s _ => s ^ 2) [([-1], fun x => -x ^ 2), ([1], fun x => x ^ 2)] 0 0 0 ∧
      ¬ Asian (fun s _ => s ^ 2) [([-1], fun x => -x ^ 2), ([1], fun x => x ^ 2)] 0 0 0 := by
  constructor
  · refine ⟨0, fun x₁ => ⟨-2 * x₁, fun x₂ => ?_⟩⟩
    simp only [Simple, List.sum_cons, List.sum_nil]
    nlinarith
  · rintro ⟨p, h⟩
    obtain ⟨δ, h⟩ := h 0
    obtain ⟨p', h⟩ := h (|δ| + 1)
    obtain ⟨δ', h⟩ := h (|δ| + 1)
    have h1 := h (|δ| + 1)
    simp only [Asian] at h1
    have h2 : δ * (|δ| + 1) ≤ |δ| * (|δ| + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self δ) (by positivity)
    nlinarith [abs_nonneg δ]

end AsianHedge
