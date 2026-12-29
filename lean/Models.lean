import AsianHedge

/-!
# The price theorems for finitely many dates and prices with finitely many values

`Mart k y E` says that `E G` is the mean of `G (X₁, …, X_k)` for a martingale `X₁, …, X_k` with finitely
many values that starts at the price `y`.

* `highest_price`: for every model there is a martingale on the maturities alone, with the same law at each
  maturity, that makes the Asian option at least as expensive for every convex payoff at once, if all averaging
  weights are moved to the next maturity (Theorem 1 of the paper).
* `lowest_price`: with one maturity in the averaging period one early price is enough (Theorem 3).
-/

open Set

namespace AsianHedge

/-- Weighted sum of a list of prices. -/
def dot : List ℝ → List ℝ → ℝ
  | w :: ws, x :: p => w * x + dot ws p
  | _, _ => 0

/-- Last price of a path that starts at `y`. -/
def last : ℝ → List ℝ → ℝ
  | y, [] => y
  | _, x :: p => last x p

/-- `E G` is the mean of `G (X₁, …, X_k)` for a martingale with finitely many values that starts at `y`. -/
def Mart : ℕ → ℝ → ((List ℝ → ℝ) → ℝ) → Prop
  | 0, _, E => E = fun G => G []
  | k + 1, y, E => ∃ (ι : Type) (_ : Fintype ι) (q x : ι → ℝ) (E' : ι → (List ℝ → ℝ) → ℝ),
      (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i, q i * x i = y ∧ (∀ i, Mart k (x i) (E' i)) ∧
      E = fun G => ∑ i, q i * E' i fun p => G (x i :: p)

theorem Mart.linear : ∀ {k : ℕ} {y : ℝ} {E : (List ℝ → ℝ) → ℝ}, Mart k y E → ∀ (α β : ℝ) (G H : List ℝ → ℝ),
    E (fun p => α * G p + β * H p) = α * E G + β * E H
  | 0, _, _, h, α, β, G, H => by subst h; rfl
  | k + 1, _, _, ⟨ι, _, q, x, E', _, _, _, hE, rfl⟩, α, β, G, H => by
      simp only [fun i => (hE i).linear α β (fun p => G (x i :: p)) fun p => H (x i :: p)]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem Mart.mono : ∀ {k : ℕ} {y : ℝ} {E : (List ℝ → ℝ) → ℝ}, Mart k y E → ∀ {G H : List ℝ → ℝ},
    (∀ p, G p ≤ H p) → E G ≤ E H
  | 0, _, _, h, G, H, hGH => by subst h; exact hGH []
  | k + 1, _, _, ⟨ι, _, q, x, E', hq, _, _, hE, rfl⟩, G, H, hGH =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hE i).mono fun p => hGH (x i :: p)) (hq i)

theorem Mart.const : ∀ {k : ℕ} {y : ℝ} {E : (List ℝ → ℝ) → ℝ}, Mart k y E → ∀ c : ℝ, E (fun _ => c) = c
  | 0, _, _, h, c => by subst h; rfl
  | k + 1, _, _, ⟨ι, _, q, x, E', _, h1, _, hE, rfl⟩, c => by
      simp only [fun i => (hE i).const c]
      rw [← Finset.sum_mul, h1, one_mul]

theorem Mart.sum {κ : Type} [Fintype κ] (r : κ → ℝ) : ∀ {k : ℕ} {y : ℝ} {E : (List ℝ → ℝ) → ℝ}, Mart k y E →
    ∀ G : κ → List ℝ → ℝ, E (fun p => ∑ j, r j * G j p) = ∑ j, r j * E (G j)
  | 0, _, _, h, G => by subst h; rfl
  | k + 1, _, _, ⟨ι, _, q, x, E', _, _, _, hE, rfl⟩, G => by
      simp only [fun i => (hE i).sum r fun j p => G j (x i :: p), Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Mixtures of martingales that start at the same price. -/
theorem Mart.mix {κ : Type} [Fintype κ] {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) :
    ∀ {k : ℕ} {y : ℝ} {E : κ → (List ℝ → ℝ) → ℝ}, (∀ j, Mart k y (E j)) → Mart k y fun G => ∑ j, r j * E j G
  | 0, y, E, h => by
      have : ∀ j, E j = fun G => G [] := h
      show (fun G => ∑ j, r j * E j G) = fun G => G []
      funext G
      simp only [this]
      rw [← Finset.sum_mul, h1, one_mul]
  | k + 1, y, E, h => by
      choose ι hι q x E' hq hq1 hy hE hEq using h
      refine ⟨Σ j, ι j, inferInstance, fun a => r a.1 * q a.1 a.2, fun a => x a.1 a.2, fun a => E' a.1 a.2,
        fun a => mul_nonneg (hr _) (hq _ _), ?_, ?_, fun a => hE _ _, ?_⟩
      · rw [Fintype.sum_sigma]
        simp only [← Finset.mul_sum, hq1, mul_one, h1]
      · rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum, hy]
        rw [← Finset.sum_mul, h1, one_mul]
      · funext G
        rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hEq j]

theorem Mart.congr : ∀ {k : ℕ} {y : ℝ} {E : (List ℝ → ℝ) → ℝ}, Mart k y E → ∀ {G H : List ℝ → ℝ},
    (∀ p, p.length = k → G p = H p) → E G = E H
  | 0, _, _, h, G, H, hGH => by subst h; exact hGH [] rfl
  | k + 1, _, _, ⟨ι, _, q, x, E', _, _, _, hE, rfl⟩, G, H, hGH =>
      Finset.sum_congr rfl fun i _ => by
        rw [(hE i).congr fun p hp => hGH (x i :: p) (by simp [hp])]

/-- Mixtures of martingales that start at different prices. -/
theorem Mart.mix_mean {κ : Type} [Fintype κ] {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1)
    {k : ℕ} {y : κ → ℝ} {E : κ → (List ℝ → ℝ) → ℝ} (h : ∀ j, Mart (k + 1) (y j) (E j)) :
    Mart (k + 1) (∑ j, r j * y j) fun G => ∑ j, r j * E j G := by
  choose ι hι q x E' hq hq1 hy hE hEq using h
  refine ⟨Σ j, ι j, inferInstance, fun a => r a.1 * q a.1 a.2, fun a => x a.1 a.2, fun a => E' a.1 a.2,
    fun a => mul_nonneg (hr _) (hq _ _), ?_, ?_, fun a => hE _ _, ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, hq1, mul_one, h1]
  · rw [Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum, hy]
  · funext G
    rw [Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hEq j]

/-- Mixture of two. -/
theorem Mart.mix₂ {k : ℕ} {y l : ℝ} {E F : (List ℝ → ℝ) → ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hE : Mart k y E)
    (hF : Mart k y F) : Mart k y fun G => l * E G + (1 - l) * F G := by
  have := Mart.mix (κ := Bool) (r := fun b => cond b l (1 - l)) (k := k) (y := y) (E := fun b => cond b E F)
    (by rintro (_ | _) <;> simp [h0, h1]) (by simp) (by rintro (_ | _); exacts [hF, hE])
  simpa using this

theorem GoodOn.shift {V : ℝ → ℝ → ℝ} (hV : GoodOn univ V) (a : ℝ) : GoodOn univ fun s x => V (a + s) x := by
  refine ⟨fun x => ?_, fun s _ s' _ h => hV.2 (a + s) trivial (a + s') trivial (by linarith)⟩
  have := (hV.1 x).translate_right a
  simpa [Function.comp_def] using this

/-- Two paths in the wrong order: the higher running sum `d` stands with the lower price `y`, the lower sum
`c` with the higher price `y'`.  Exchanging later prices between them puts them in the right order. -/
def Swap (ws : List ℝ) : Prop := ∀ y y' c d : ℝ, y ≤ y' → c ≤ d → ∀ E E' : (List ℝ → ℝ) → ℝ,
  Mart ws.length y E → Mart ws.length y' E' → ∃ F F' : (List ℝ → ℝ) → ℝ,
    Mart ws.length y F ∧ Mart ws.length y' F' ∧
    (∀ (j : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD j 0)) + F' (fun p => f (p.getD j 0)) =
      E (fun p => f (p.getD j 0)) + E' fun p => f (p.getD j 0)) ∧
    ∀ V, GoodOn univ V →
      E (fun p => V (d + dot ws p) (last y p)) + E' (fun p => V (c + dot ws p) (last y' p)) ≤
      F (fun p => V (c + dot ws p) (last y p)) + F' fun p => V (d + dot ws p) (last y' p)

/-- The same with any two sums `a`, `b` between `c` and `d` that have the sum `c + d`. -/
theorem Swap.spread {ws : List ℝ} (hS : Swap ws) {y y' a b c d : ℝ} (hy : y ≤ y') (hca : c ≤ a) (had : a ≤ d)
    (hab : a + b = c + d) {E E' : (List ℝ → ℝ) → ℝ} (hE : Mart ws.length y E) (hE' : Mart ws.length y' E') :
    ∃ F F' : (List ℝ → ℝ) → ℝ, Mart ws.length y F ∧ Mart ws.length y' F' ∧
    (∀ (j : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD j 0)) + F' (fun p => f (p.getD j 0)) =
      E (fun p => f (p.getD j 0)) + E' fun p => f (p.getD j 0)) ∧
    ∀ V, GoodOn univ V →
      E (fun p => V (a + dot ws p) (last y p)) + E' (fun p => V (b + dot ws p) (last y' p)) ≤
      F (fun p => V (c + dot ws p) (last y p)) + F' fun p => V (d + dot ws p) (last y' p) := by
  rcases eq_or_lt_of_le (hca.trans had) with hcd | hcd
  · have h1 : a = c := by linarith
    have h2 : b = d := by linarith
    subst h1; subst h2
    exact ⟨E, E', hE, hE', fun _ _ => rfl, fun V _ => le_rfl⟩
  obtain ⟨F, F', hF, hF', hm, hV⟩ := hS y y' c d hy hcd.le E E' hE hE'
  have hpos : 0 < d - c := by linarith
  set l := (d - a) / (d - c) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hpos.le
  have hl1 : l ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hla : a = l * c + (1 - l) * d := by rw [hl]; field_simp; ring
  have hlb : b = (1 - l) * c + l * d := by linarith
  refine ⟨_, _, hE.mix₂ hl0 hl1 hF, hE'.mix₂ hl0 hl1 hF', fun j f => ?_, fun V hG => ?_⟩
  · have := hm j f
    linear_combination (1 - l) * this
  · have conv : ∀ s x, V (a + s) x ≤ l * V (c + s) x + (1 - l) * V (d + s) x := fun s x => by
      have := (hG.1 x).2 (mem_univ (c + s)) (mem_univ (d + s)) hl0 (by linarith : 0 ≤ 1 - l) (by ring)
      simp only [smul_eq_mul] at this
      convert this using 2
      rw [hla]; ring
    have conv' : ∀ s x, V (b + s) x ≤ (1 - l) * V (c + s) x + l * V (d + s) x := fun s x => by
      have := (hG.1 x).2 (mem_univ (c + s)) (mem_univ (d + s)) (by linarith : 0 ≤ 1 - l) hl0 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 2
      rw [hlb]; ring
    have h1 := (hE.mono fun p => conv (dot ws p) (last y p)).trans_eq (hE.linear _ _ _ _)
    have h2 := (hE'.mono fun p => conv' (dot ws p) (last y' p)).trans_eq (hE'.linear _ _ _ _)
    have h3 := mul_le_mul_of_nonneg_left (hV V hG) (by linarith : 0 ≤ 1 - l)
    linarith

theorem swap : ∀ ws : List ℝ, (∀ w ∈ ws, 0 ≤ w) → Swap ws
  | [], _ => by
      intro y y' c d hy hcd E E' hE hE'
      have h1 : E = fun G => G [] := hE
      have h2 : E' = fun G => G [] := hE'
      subst h1; subst h2
      refine ⟨_, _, hE, hE', fun _ _ => rfl, fun V hV => ?_⟩
      have := hV.mono c trivial d trivial hcd hy
      simp only [dot, last, add_zero] at this ⊢
      linarith
  | w :: ws, hw => by
      intro y y' c d hy hcd E E' hE hE'
      have hw0 : 0 ≤ w := hw w List.mem_cons_self
      have hS : Swap ws := swap ws fun v hv => hw v (List.mem_cons_of_mem _ hv)
      rcases eq_or_lt_of_le hy with rfl | hy
      · exact ⟨E', E, hE', hE, fun _ _ => add_comm _ _, fun V _ => (add_comm _ _).le⟩
      obtain ⟨ι, _, q, x, A, hq, hq1, hqy, hA, rfl⟩ := hE
      obtain ⟨κ, _, r, z, B, hr, hr1, hry, hB, rfl⟩ := hE'
      -- exchange for a pair of next prices in the wrong order
      have key : ∀ i j, ∃ F F' : (List ℝ → ℝ) → ℝ, x i < z j →
          Mart ws.length (x i) F ∧ Mart ws.length (z j) F' ∧
          (∀ (m : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD m 0)) + F' (fun p => f (p.getD m 0)) =
            A i (fun p => f (p.getD m 0)) + B j fun p => f (p.getD m 0)) ∧
          ∀ V, GoodOn univ V →
            A i (fun p => V (d + w * x i + dot ws p) (last (x i) p)) +
              B j (fun p => V (c + w * z j + dot ws p) (last (z j) p)) ≤
            F (fun p => V (c + w * x i + dot ws p) (last (x i) p)) +
              F' fun p => V (d + w * z j + dot ws p) (last (z j) p) := fun i j => by
        by_cases h : x i < z j
        · have h' : w * x i ≤ w * z j := mul_le_mul_of_nonneg_left h.le hw0
          obtain ⟨F, F', h1, h2, h3, h4⟩ := hS.spread (a := d + w * x i) (b := c + w * z j)
            (c := c + w * x i) (d := d + w * z j) h.le (by linarith) (by linarith) (by ring) (hA i) (hB j)
          exact ⟨F, F', fun _ => ⟨h1, h2, h3, h4⟩⟩
        · exact ⟨A i, B j, fun h' => absurd h' h⟩
      choose F F' hF using key
      -- the probability of an exchange
      set e := ∑ i, ∑ j, q i * r j * max (z j - x i) 0 with he
      have hdiff : ∑ i, ∑ j, q i * r j * (z j - x i) = y' - y := by
        have h1 : ∀ i, ∑ j, q i * r j * (z j - x i) = q i * y' - q i * x i := fun i => by
          calc ∑ j, q i * r j * (z j - x i) = q i * ∑ j, r j * z j - q i * x i * ∑ j, r j := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = q i * y' - q i * x i := by rw [hry, hr1, mul_one]
        simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, hqy]
      have hle : y' - y ≤ e := by
        rw [← hdiff]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (hq i) (hr j))
      have hepos : 0 < e := by linarith
      set θ := (y' - y) / e with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hepos.le
      have hθ1 : θ ≤ 1 := (div_le_one hepos).2 hle
      have hθe : θ * e = y' - y := div_mul_cancel₀ _ hepos.ne'
      let τ : ι → κ → ℝ := fun i j => if x i < z j then θ else 0
      have hτ0 : ∀ i j, 0 ≤ τ i j := fun i j => by dsimp only [τ]; split_ifs <;> linarith
      have hτ1 : ∀ i j, τ i j ≤ 1 := fun i j => by dsimp only [τ]; split_ifs <;> linarith
      have hτe : ∑ i, ∑ j, q i * r j * (τ i j * (z j - x i)) = y' - y := by
        rw [← hθe, he, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [τ]
        split_ifs with h
        · rw [max_eq_left (by linarith)]; ring
        · rw [max_eq_right (by linarith)]; ring
      have tot : ∑ i, ∑ j, q i * r j = 1 := by
        simp only [← Finset.mul_sum, hr1, mul_one, hq1]
      have sumq : ∀ g : ι → ℝ, ∑ i, ∑ j, q i * r j * g i = ∑ i, q i * g i := fun g =>
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hr1, mul_one]
      have sumr : ∀ g : κ → ℝ, ∑ i, ∑ j, q i * r j * g j = ∑ j, r j * g j := fun g => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hq1, one_mul]
      -- the two new laws: `inl` after an exchange, `inr` without
      refine ⟨fun G => ∑ s : (ι × κ) ⊕ (ι × κ), Sum.elim (fun a => q a.1 * r a.2 * τ a.1 a.2)
            (fun a => q a.1 * r a.2 * (1 - τ a.1 a.2)) s *
            Sum.elim (fun a => if x a.1 < z a.2 then F a.1 a.2 else A a.1) (fun a => B a.2) s
              fun p => G (Sum.elim (fun a => x a.1) (fun a => z a.2) s :: p),
          fun G => ∑ s : (ι × κ) ⊕ (ι × κ), Sum.elim (fun a => q a.1 * r a.2 * τ a.1 a.2)
            (fun a => q a.1 * r a.2 * (1 - τ a.1 a.2)) s *
            Sum.elim (fun a => if x a.1 < z a.2 then F' a.1 a.2 else B a.2) (fun a => A a.1) s
              fun p => G (Sum.elim (fun a => z a.2) (fun a => x a.1) s :: p), ?_, ?_, ?_, ?_⟩
      · refine ⟨_, _, _, _, _, ?_, ?_, ?_, ?_, rfl⟩
        · rintro (a | a)
          · exact mul_nonneg (mul_nonneg (hq _) (hr _)) (hτ0 _ _)
          · exact mul_nonneg (mul_nonneg (hq _) (hr _)) (by linarith [hτ1 a.1 a.2])
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
          rw [← Finset.sum_add_distrib]
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) tot
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
          have h1 := sumr z
          rw [hry] at h1
          have : ∑ i, ∑ j, q i * r j * τ i j * x i + ∑ i, ∑ j, q i * r j * (1 - τ i j) * z j
              = ∑ i, ∑ j, q i * r j * z j - ∑ i, ∑ j, q i * r j * (τ i j * (z j - x i)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, h1, hτe]; ring
        · rintro (a | a)
          · simp only [Sum.elim_inl]
            split_ifs with h
            · exact (hF _ _ h).1
            · exact hA _
          · exact hB _
      · refine ⟨_, _, _, _, _, ?_, ?_, ?_, ?_, rfl⟩
        · rintro (a | a)
          · exact mul_nonneg (mul_nonneg (hq _) (hr _)) (hτ0 _ _)
          · exact mul_nonneg (mul_nonneg (hq _) (hr _)) (by linarith [hτ1 a.1 a.2])
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
          rw [← Finset.sum_add_distrib]
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) tot
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
          have h1 := sumq x
          rw [hqy] at h1
          have : ∑ i, ∑ j, q i * r j * τ i j * z j + ∑ i, ∑ j, q i * r j * (1 - τ i j) * x i
              = ∑ i, ∑ j, q i * r j * x i + ∑ i, ∑ j, q i * r j * (τ i j * (z j - x i)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, h1, hτe]; ring
        · rintro (a | a)
          · simp only [Sum.elim_inl]
            split_ifs with h
            · exact (hF _ _ h).2.1
            · exact hB _
          · exact hA _
      · -- the laws at every later date
        intro m f
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
        rw [← sumq fun i => A i fun p => f ((x i :: p).getD m 0),
          ← sumr fun j => B j fun p => f ((z j :: p).getD m 0)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : x i < z j
        · simp only [ite_eq_left h, τ]
          rcases m with _ | m
          · simp only [List.getD_cons_zero, (hA i).const, (hB j).const, (hF i j h).1.const,
              (hF i j h).2.1.const]
            ring
          · simp only [List.getD_cons_succ]
            linear_combination q i * r j * θ * (hF i j h).2.2.1 m f
        · simp only [ite_eq_right h, τ]
          ring
      · -- the payoff
        intro V hV
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, dot, last,
          ← add_assoc]
        rw [← sumq fun i => A i fun p => V (d + w * x i + dot ws p) (last (x i) p),
          ← sumr fun j => B j fun p => V (c + w * z j + dot ws p) (last (z j) p)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hqr := mul_nonneg (hq i) (hr j)
        by_cases h : x i < z j
        · simp only [ite_eq_left h, τ]
          have := mul_le_mul_of_nonneg_left ((hF i j h).2.2.2 V hV) (mul_nonneg hqr hθ0)
          linarith
        · simp only [ite_eq_right h, τ]
          linarith

/-- **Moving one weight.** A martingale starts at the price `z` and has the weights `v', ws` on its prices
`X, Y₁, Y₂, …`.  A weight `v` on `z` can be moved to `X`, after an exchange of the prices later than `X`.
(Compare `X` with an independent copy of itself.) -/
theorem move {ws : List ℝ} (hws : ∀ a ∈ ws, 0 ≤ a) {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') {z : ℝ}
    {E₀ : (List ℝ → ℝ) → ℝ} (hE₀ : Mart (ws.length + 1) z E₀) :
    ∃ G₀ : (List ℝ → ℝ) → ℝ, Mart (ws.length + 1) z G₀ ∧
      (∀ (m : ℕ) (f : ℝ → ℝ), G₀ (fun p => f (p.getD m 0)) = E₀ fun p => f (p.getD m 0)) ∧
      ∀ V, GoodOn univ V → E₀ (fun p => V (v * z + dot (v' :: ws) p) (last z p)) ≤
        G₀ fun p => V (dot ((v + v') :: ws) p) (last z p) := by
  obtain ⟨κ, _, q, x, E, hq, h1, hz, hE, rfl⟩ := hE₀
  have hS : Swap ws := swap ws hws
  have key : ∀ i j, ∃ F F' : (List ℝ → ℝ) → ℝ, x i < x j →
      Mart ws.length (x i) F ∧ Mart ws.length (x j) F' ∧
      (∀ (m : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD m 0)) + F' (fun p => f (p.getD m 0)) =
        E i (fun p => f (p.getD m 0)) + E j fun p => f (p.getD m 0)) ∧
      ∀ V, GoodOn univ V →
        E i (fun p => V (v * x j + v' * x i + dot ws p) (last (x i) p)) +
          E j (fun p => V (v * x i + v' * x j + dot ws p) (last (x j) p)) ≤
        F (fun p => V ((v + v') * x i + dot ws p) (last (x i) p)) +
          F' fun p => V ((v + v') * x j + dot ws p) (last (x j) p) := fun i j => by
    by_cases h : x i < x j
    · obtain ⟨F, F', hF⟩ := hS.spread (a := v * x j + v' * x i) (b := v * x i + v' * x j)
        (c := (v + v') * x i) (d := (v + v') * x j) h.le (by nlinarith) (by nlinarith) (by ring) (hE i) (hE j)
      exact ⟨F, F', fun _ => hF⟩
    · exact ⟨E i, E j, fun h' => absurd h' h⟩
  choose F F' hF using key
  let G : κ → κ → (List ℝ → ℝ) → ℝ := fun i j =>
    if x i < x j then F i j else if x j < x i then F' j i else E i
  have hG : ∀ i j, Mart ws.length (x i) (G i j) := fun i j => by
    dsimp only [G]
    split_ifs with h h'
    · exact (hF i j h).1
    · exact (hF j i h').2.1
    · exact hE i
  have hm : ∀ (m : ℕ) (f : ℝ → ℝ) i j, G i j (fun p => f (p.getD m 0)) + G j i (fun p => f (p.getD m 0)) =
      E i (fun p => f (p.getD m 0)) + E j fun p => f (p.getD m 0) := fun m f i j => by
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · have := (hF i j h).2.2.1 m f
      simpa only [G, ite_eq_left h, ite_eq_right h.not_gt] using this
    · simp only [G, h, lt_irrefl, ite_false]
    · have := (hF j i h).2.2.1 m f
      simp only [G, ite_eq_left h, ite_eq_right h.not_gt]
      linarith
  have hp : ∀ V, GoodOn univ V → ∀ i j,
      E i (fun p => V (v * x j + v' * x i + dot ws p) (last (x i) p)) +
        E j (fun p => V (v * x i + v' * x j + dot ws p) (last (x j) p)) ≤
      G i j (fun p => V ((v + v') * x i + dot ws p) (last (x i) p)) +
        G j i fun p => V ((v + v') * x j + dot ws p) (last (x j) p) := fun V hV i j => by
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · have := (hF i j h).2.2.2 V hV
      simpa only [G, ite_eq_left h, ite_eq_right h.not_gt] using this
    · simp only [G, h, lt_irrefl, ite_false, add_mul]; exact le_rfl
    · have := (hF j i h).2.2.2 V hV
      simp only [G, ite_eq_left h, ite_eq_right h.not_gt]
      linarith
  -- a double sum does not change if the two copies are exchanged
  have flip : ∀ A : κ → κ → ℝ, ∑ i, ∑ j, q i * q j * A i j = ∑ i, ∑ j, q i * q j * A j i := fun A => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have double : ∀ A : κ → κ → ℝ, 2 * ∑ i, ∑ j, q i * q j * A i j = ∑ i, ∑ j, q i * q j * (A i j + A j i) :=
    fun A => by
      rw [two_mul]
      nth_rewrite 2 [flip A]
      simp only [← Finset.sum_add_distrib, mul_add]
  have single : ∀ g : κ → ℝ, ∑ i, ∑ j, q i * q j * g i = ∑ i, q i * g i := fun g =>
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
  have nest : ∀ A : κ → κ → ℝ, ∑ i, q i * ∑ j, q j * A i j = ∑ i, ∑ j, q i * q j * A i j := fun A =>
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hmix : ∀ i, Mart ws.length (x i) fun H => ∑ j, q j * G i j H := fun i => Mart.mix hq h1 (hG i)
  refine ⟨_, ⟨κ, inferInstance, q, x, fun i H => ∑ j, q j * G i j H, hq, h1, hz, hmix, rfl⟩,
    fun m f => ?_, fun V hV => ?_⟩
  · beta_reduce
    rcases m with _ | m
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := (hmix i).const (f (x i))
      simp only [List.getD_cons_zero, (hE i).const]
      simpa using congrArg (q i * ·) this
    · simp only [List.getD_cons_succ]
      have a1 := double fun i j => G i j fun p => f (p.getD m 0)
      have a2 := double fun i _ => E i fun p => f (p.getD m 0)
      simp only [hm] at a1
      rw [nest, ← single]
      linarith
  · beta_reduce
    simp only [dot, last]
    have a1 := double fun i j => G i j fun p => V ((v + v') * x i + dot ws p) (last (x i) p)
    have a2 := double fun i j => E i fun p => V (v * x j + v' * x i + dot ws p) (last (x i) p)
    have a3 : ∑ i, ∑ j, q i * q j * (E i (fun p => V (v * x j + v' * x i + dot ws p) (last (x i) p)) +
          E j fun p => V (v * x i + v' * x j + dot ws p) (last (x j) p)) ≤
        ∑ i, ∑ j, q i * q j * (G i j (fun p => V ((v + v') * x i + dot ws p) (last (x i) p)) +
          G j i fun p => V ((v + v') * x j + dot ws p) (last (x j) p)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hp V hV i j) (mul_nonneg (hq i) (hq j))
    have jensen : ∀ i, E i (fun p => V (v * z + (v' * x i + dot ws p)) (last (x i) p)) ≤
        ∑ j, q j * E i fun p => V (v * x j + v' * x i + dot ws p) (last (x i) p) := fun i => by
      rw [← (hE i).sum q fun j p => V (v * x j + v' * x i + dot ws p) (last (x i) p)]
      refine (hE i).mono fun p => ?_
      have := (hV.conv (last (x i) p)).map_sum_le (t := Finset.univ) (w := q)
        (p := fun j => v * x j + v' * x i + dot ws p) (fun j _ => hq j) h1 fun j _ => mem_univ _
      simp only [smul_eq_mul] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      have e : ∑ j, q j * (v * x j + v' * x i + dot ws p) =
          v * ∑ j, q j * x j + (v' * x i + dot ws p) * ∑ j, q j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, h1, hz, mul_one]
    have a4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (jensen i) (hq i)
    rw [nest] at a4 ⊢
    linarith

/-- Dates of a price theorem.  For every maturity: the averaging weights of the dates since the last maturity
and before this one, in time order, and the averaging weight of the maturity itself. -/
abbrev Dates := List (List ℝ × ℝ)

/-- The averaging weights of all dates, in time order. -/
def weights (L : Dates) : List ℝ := L.flatMap fun P => P.1 ++ [P.2]

/-- For every maturity the sum of the weights since the last maturity. -/
def sums (L : Dates) : List ℝ := L.map fun P => P.1.sum + P.2

/-- The prices at the maturities in a path of prices at all dates. -/
def quoted : Dates → List ℝ → List ℝ
  | ([], _) :: L, x :: p => x :: quoted L p
  | (_ :: vs, v') :: L, _ :: p => quoted ((vs, v') :: L) p
  | _, _ => []

/-- General form of `highest_price`: payoffs `V (weighted sum) (last price)` that are convex in the sum and
whose increments in the sum are nondecreasing in the last price. -/
theorem highest_price_general : ∀ (L : Dates), (∀ P ∈ L, (∀ v ∈ P.1, 0 ≤ v) ∧ 0 ≤ P.2) → ∀ (u : ℝ)
    (E : (List ℝ → ℝ) → ℝ), Mart (weights L).length u E → ∃ F : (List ℝ → ℝ) → ℝ, Mart L.length u F ∧
      (∀ (i : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD i 0)) = E fun p => f ((quoted L p).getD i 0)) ∧
      ∀ V, GoodOn univ V → E (fun p => V (dot (weights L) p) (last u p)) ≤
        F fun p => V (dot (sums L) p) (last u p) := by
  intro L
  induction L with
  | nil =>
      intro _ u E hE
      have h : E = fun G => G [] := hE
      subst h
      exact ⟨_, hE, fun _ _ => rfl, fun V _ => le_rfl⟩
  | cons P L IHL =>
      obtain ⟨vs, v'⟩ := P
      induction vs with
      | nil =>
          intro hL u E hE
          have hv' : 0 ≤ v' := (hL _ List.mem_cons_self).2
          have hw : weights (([], v') :: L) = v' :: weights L := by simp [weights]
          rw [hw] at hE ⊢
          obtain ⟨ι, _, q, x, A, hq, h1, hu, hA, rfl⟩ := hE
          choose F hF hFm hFV using fun i =>
            IHL (fun P hP => hL P (List.mem_cons_of_mem _ hP)) (x i) (A i) (hA i)
          refine ⟨_, ⟨ι, inferInstance, q, x, F, hq, h1, hu, hF, rfl⟩, fun i f => ?_, fun V hV => ?_⟩
          · refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            rcases i with _ | i
            · simp only [quoted, List.getD_cons_zero, (hF k).const, (hA k).const]
            · simp only [quoted, List.getD_cons_succ]
              exact hFm k i f
          · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hq k)
            have := hFV k _ (hV.shift (v' * x k))
            simpa [dot, last, sums] using this
      | cons v vs IHv =>
          intro hL u E hE
          have h0 := hL _ List.mem_cons_self
          have hw : weights ((v :: vs, v') :: L) = v :: weights ((vs, v') :: L) := by simp [weights]
          rw [hw] at hE ⊢
          obtain ⟨ι, _, q, z, A, hq, h1, hu, hA, rfl⟩ := hE
          have hL' : ∀ P ∈ (vs, v') :: L, (∀ a ∈ P.1, 0 ≤ a) ∧ 0 ≤ P.2 := fun P hP => by
            rcases List.mem_cons.1 hP with rfl | hP
            · exact ⟨fun a ha => h0.1 a (List.mem_cons_of_mem _ ha), h0.2⟩
            · exact hL P (List.mem_cons_of_mem _ hP)
          choose F hF hFm hFV using fun i => IHv hL' (z i) (A i) (hA i)
          have hsum : ∀ a ∈ sums L, 0 ≤ a := fun a ha => by
            obtain ⟨P, hP, rfl⟩ := List.mem_map.1 ha
            have := hL P (List.mem_cons_of_mem _ hP)
            exact add_nonneg (List.sum_nonneg this.1) this.2
          have hlen : (sums L).length = L.length := by simp [sums]
          have hF' : ∀ i, Mart ((sums L).length + 1) (z i) (F i) := fun i => by rw [hlen]; exact hF i
          choose G hG hGm hGV using fun i => move hsum (h0.1 v List.mem_cons_self)
            (add_nonneg (List.sum_nonneg fun a ha => h0.1 a (List.mem_cons_of_mem _ ha)) h0.2 : 0 ≤ vs.sum + v')
            (hF' i)
          have hmix := Mart.mix_mean hq h1 hG
          rw [hu, hlen] at hmix
          refine ⟨_, hmix, fun i f => ?_, fun V hV => ?_⟩
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [hGm k i f, hFm k i f]
            simp only [quoted]
          · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hq k)
            have a1 := hFV k _ (hV.shift (v * z k))
            have a2 := hGV k V hV
            have e : ∀ p : List ℝ, p.length = L.length + 1 → ∀ y, last (z k) p = last y p := fun p hp y => by
              obtain ⟨a, p', rfl⟩ := List.exists_cons_of_length_eq_add_one hp
              rfl
            have hG' : Mart (L.length + 1) (z k) (G k) := hlen ▸ hG k
            have a3 : G k (fun p => V (dot ((v + (vs.sum + v')) :: sums L) p) (last (z k) p)) =
                G k fun p => V (dot (sums ((v :: vs, v') :: L)) p) (last u p) :=
              hG'.congr fun p hp => by
                rw [e p hp u]
                simp [sums, add_assoc]
            rw [← a3]
            simp only [dot, last]
            exact a1.trans a2

/-- **Highest price (Theorem 1 for finitely many averaging dates and prices with finitely many values).**
Take any martingale at the dates `L` that starts at `u`, and weights `≥ 0`.  There is a martingale at the
maturities alone that starts at `u`, has the same law at every maturity, and satisfies
`E φ (average over all dates) ≤ F φ (∑ wᵢ Yᵢ)` for every convex `φ`, where `wᵢ` is the sum of the weights
since the last maturity. -/
theorem highest_price (L : Dates) (hL : ∀ P ∈ L, (∀ v ∈ P.1, 0 ≤ v) ∧ 0 ≤ P.2) (u : ℝ)
    (E : (List ℝ → ℝ) → ℝ) (hE : Mart (weights L).length u E) :
    ∃ F : (List ℝ → ℝ) → ℝ, Mart L.length u F ∧
      (∀ (i : ℕ) (f : ℝ → ℝ), F (fun p => f (p.getD i 0)) = E fun p => f ((quoted L p).getD i 0)) ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → E (fun p => φ (dot (weights L) p)) ≤ F fun p => φ (dot (sums L) p) := by
  obtain ⟨F, h1, h2, h3⟩ := highest_price_general L hL u E hE
  exact ⟨F, h1, h2, fun φ hφ => h3 (fun s _ => φ s)
    ⟨fun _ => hφ, fun _ _ _ _ _ => by intro x x' _; simp⟩⟩

/-! ### The lowest price -/

/-- Two laws of a last price, with means `y ≤ y'`.  After an exchange the first has the mean `y'` and the
second the mean `y`.  The exchange lowers every payoff pair `T`, `T'` for which `T' - T` is nondecreasing. -/
theorem swap_last {y y' : ℝ} (hy : y ≤ y') {E E' : (List ℝ → ℝ) → ℝ} (hE : Mart 1 y E) (hE' : Mart 1 y' E') :
    ∃ F F' : (List ℝ → ℝ) → ℝ, Mart 1 y' F ∧ Mart 1 y F' ∧
      (∀ f : ℝ → ℝ, F (fun p => f (p.getD 0 0)) + F' (fun p => f (p.getD 0 0)) =
        E (fun p => f (p.getD 0 0)) + E' fun p => f (p.getD 0 0)) ∧
      ∀ T T' : ℝ → ℝ, Monotone (fun r => T' r - T r) →
        F (fun p => T (p.getD 0 0)) + F' (fun p => T' (p.getD 0 0)) ≤
        E (fun p => T (p.getD 0 0)) + E' fun p => T' (p.getD 0 0) := by
  obtain ⟨F, F', hF, hF', hm, hV⟩ := swap [0] (by simp) y y' 0 1 hy zero_le_one E E' hE hE'
  refine ⟨F', F, hF', hF, fun f => ?_, fun T T' hT => ?_⟩
  · have := hm 0 f
    linarith
  · have hgood : GoodOn univ fun s r => -T' r + s * (T' r - T r) := by
      refine ⟨fun x => ⟨convex_univ, fun a _ b _ α β _ _ hαβ => le_of_eq ?_⟩, fun s _ s' _ h r r' hr => ?_⟩
      · simp only [smul_eq_mul]
        linear_combination (T' x) * hαβ
      · have := mul_le_mul_of_nonneg_left (hT hr) (sub_nonneg.2 h)
        simp only at this ⊢
        linarith
    have h := hV _ hgood
    have ev : ∀ {x a : ℝ} {D : (List ℝ → ℝ) → ℝ}, Mart 1 x D → ∀ g : ℝ → ℝ → ℝ,
        D (fun p => g (a + dot [0] p) (last x p)) = D fun p => g a (p.getD 0 0) := fun {x a D} hD g =>
      hD.congr fun p hp => by
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hp
        simp [dot, last]
    rw [ev hE fun s r => -T' r + s * (T' r - T r), ev hE' fun s r => -T' r + s * (T' r - T r),
      ev hF fun s r => -T' r + s * (T' r - T r), ev hF' fun s r => -T' r + s * (T' r - T r)] at h
    have neg : ∀ {x : ℝ} {D : (List ℝ → ℝ) → ℝ}, Mart 1 x D → ∀ g : ℝ → ℝ,
        D (fun p => -g (p.getD 0 0)) = -D fun p => g (p.getD 0 0) := fun hD g => by
      have := hD.linear (-1) 0 (fun p => g (p.getD 0 0)) fun _ => 0
      simpa using this
    have e1 : ∀ r, -T' r + 1 * (T' r - T r) = -T r := fun r => by ring
    have e2 : ∀ r, -T' r + 0 * (T' r - T r) = -T' r := fun r => by ring
    simp only [e1, e2] at h
    rw [neg hE, neg hE', neg hF, neg hF'] at h
    linarith

/-- **Merging two early prices.** The price is `x` first and then `z j` with probability `r j`; `B j` is the law
of the last price after `z j`.  The laws can be changed so that the last price after `z j` has the mean
`l z j + (1 - l) x`.  All payoffs `T j` whose differences increase with `z j` get cheaper or stay the same. -/
theorem merge {κ : Type} [Fintype κ] {r z : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) {x l : ℝ}
    (hx : ∑ j, r j * z j = x) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {B : κ → (List ℝ → ℝ) → ℝ}
    (hB : ∀ j, Mart 1 (z j) (B j)) :
    ∃ C : κ → (List ℝ → ℝ) → ℝ, (∀ j, Mart 1 (l * z j + (1 - l) * x) (C j)) ∧
      (∀ f : ℝ → ℝ, ∑ j, r j * C j (fun p => f (p.getD 0 0)) = ∑ j, r j * B j fun p => f (p.getD 0 0)) ∧
      ∀ T : κ → ℝ → ℝ, (∀ j k, z j ≤ z k → Monotone fun a => T k a - T j a) →
        ∑ j, r j * C j (fun p => T j (p.getD 0 0)) ≤ ∑ j, r j * B j fun p => T j (p.getD 0 0) := by
  have key : ∀ j k, ∃ F F' : (List ℝ → ℝ) → ℝ, z j < z k → Mart 1 (z k) F ∧ Mart 1 (z j) F' ∧
      (∀ f : ℝ → ℝ, F (fun p => f (p.getD 0 0)) + F' (fun p => f (p.getD 0 0)) =
        B j (fun p => f (p.getD 0 0)) + B k fun p => f (p.getD 0 0)) ∧
      ∀ T T' : ℝ → ℝ, Monotone (fun a => T' a - T a) →
        F (fun p => T (p.getD 0 0)) + F' (fun p => T' (p.getD 0 0)) ≤
        B j (fun p => T (p.getD 0 0)) + B k fun p => T' (p.getD 0 0) := fun j k => by
    by_cases h : z j < z k
    · obtain ⟨F, F', hF⟩ := swap_last h.le (hB j) (hB k)
      exact ⟨F, F', fun _ => hF⟩
    · exact ⟨B j, B k, fun h' => absurd h' h⟩
  choose F F' hF using key
  -- the last price that stands with `z j` when it is compared with an independent copy equal to `z k`
  let D : κ → κ → (List ℝ → ℝ) → ℝ := fun j k =>
    if z j < z k then F j k else if z k < z j then F' k j else B j
  have hD : ∀ j k, Mart 1 (z k) (D j k) := fun j k => by
    dsimp only [D]
    split_ifs with h h'
    · exact (hF j k h).1
    · exact (hF k j h').2.1
    · rw [le_antisymm (not_lt.1 h) (not_lt.1 h')]; exact hB j
  have hm : ∀ (f : ℝ → ℝ) j k, D j k (fun p => f (p.getD 0 0)) + D k j (fun p => f (p.getD 0 0)) =
      B j (fun p => f (p.getD 0 0)) + B k fun p => f (p.getD 0 0) := fun f j k => by
    rcases lt_trichotomy (z j) (z k) with h | h | h
    · have := (hF j k h).2.2.1 f
      simpa only [D, ite_eq_left h, ite_eq_right h.not_gt] using this
    · simp only [D, h, lt_irrefl, ite_false]
    · have := (hF k j h).2.2.1 f
      simp only [D, ite_eq_left h, ite_eq_right h.not_gt]
      linarith
  have hp : ∀ T : κ → ℝ → ℝ, (∀ j k, z j ≤ z k → Monotone fun a => T k a - T j a) → ∀ j k,
      D j k (fun p => T j (p.getD 0 0)) + D k j (fun p => T k (p.getD 0 0)) ≤
      B j (fun p => T j (p.getD 0 0)) + B k fun p => T k (p.getD 0 0) := fun T hT j k => by
    rcases lt_trichotomy (z j) (z k) with h | h | h
    · have := (hF j k h).2.2.2 _ _ (hT j k h.le)
      simpa only [D, ite_eq_left h, ite_eq_right h.not_gt] using this
    · simp only [D, h, lt_irrefl, ite_false]; exact le_rfl
    · have := (hF k j h).2.2.2 _ _ (hT k j h.le)
      simp only [D, ite_eq_left h, ite_eq_right h.not_gt]
      linarith
  have flip : ∀ A : κ → κ → ℝ, ∑ i, ∑ j, r i * r j * A i j = ∑ i, ∑ j, r i * r j * A j i := fun A => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have double : ∀ A : κ → κ → ℝ, 2 * ∑ i, ∑ j, r i * r j * A i j = ∑ i, ∑ j, r i * r j * (A i j + A j i) :=
    fun A => by
      rw [two_mul]
      nth_rewrite 2 [flip A]
      simp only [← Finset.sum_add_distrib, mul_add]
  have single : ∀ g : κ → ℝ, ∑ i, ∑ j, r i * r j * g i = ∑ i, r i * g i := fun g =>
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
  have nest : ∀ A : κ → κ → ℝ, ∑ i, r i * ∑ j, r j * A i j = ∑ i, ∑ j, r i * r j * A i j := fun A =>
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have split : ∀ a b : κ → ℝ, ∑ j, r j * (l * a j + (1 - l) * b j) =
      l * ∑ j, r j * a j + (1 - l) * ∑ j, r j * b j := fun a b => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun j G => l * B j G + (1 - l) * ∑ k, r k * D j k G, fun j => ?_, fun f => ?_, fun T hT => ?_⟩
  · have h2 := Mart.mix_mean hr h1 (hD j)
    rw [hx] at h2
    have := Mart.mix_mean (κ := Bool) (r := fun b => cond b l (1 - l)) (y := fun b => cond b (z j) x)
      (E := fun b => cond b (B j) fun G => ∑ k, r k * D j k G)
      (by rintro (_ | _) <;> simp [hl0, hl1]) (by simp) (by rintro (_ | _); exacts [h2, hB j])
    simpa using this
  · have a1 := double fun j k => D j k fun p => f (p.getD 0 0)
    have a2 := double fun j _ => B j fun p => f (p.getD 0 0)
    simp only [hm] at a1
    rw [split, nest, ← single fun j => B j fun p => f (p.getD 0 0)]
    have : ∑ i, ∑ j, r i * r j * D i j (fun p => f (p.getD 0 0)) =
        ∑ i, ∑ j, r i * r j * B i fun p => f (p.getD 0 0) := by linarith
    rw [this]; ring
  · have a1 := double fun j k => D j k fun p => T j (p.getD 0 0)
    have a2 := double fun j _ => B j fun p => T j (p.getD 0 0)
    have a3 : ∑ j, ∑ k, r j * r k * (D j k (fun p => T j (p.getD 0 0)) + D k j fun p => T k (p.getD 0 0)) ≤
        ∑ j, ∑ k, r j * r k * (B j (fun p => T j (p.getD 0 0)) + B k fun p => T k (p.getD 0 0)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hp T hT j k) (mul_nonneg (hr j) (hr k))
    rw [split, nest, ← single fun j => B j fun p => T j (p.getD 0 0)]
    have : ∑ i, ∑ j, r i * r j * D i j (fun p => T i (p.getD 0 0)) ≤
        ∑ i, ∑ j, r i * r j * B i fun p => T i (p.getD 0 0) := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - l)
    linarith

/-- **Lowest price (Theorem 3 for finitely many averaging dates and prices with finitely many values).** Take a
martingale `Z₁, …, Z_m, ξ` with finitely many values that starts at `u`, and weights `v₁, …, v_m > 0` with sum
`v`.  There is a martingale `Z, ξ'` that starts at `u`, in which `v Z` has the law of `∑ vⱼ Zⱼ` and `ξ'` the law
of `ξ`, such that `E φ (v Z + w ξ') ≤ E φ (∑ vⱼ Zⱼ + w ξ)` for every convex `φ`. -/
theorem lowest_price : ∀ (vs : List ℝ), vs ≠ [] → (∀ v ∈ vs, 0 < v) → ∀ {w : ℝ}, 0 ≤ w → ∀ (u : ℝ)
    (E : (List ℝ → ℝ) → ℝ), Mart (vs.length + 1) u E → ∃ F : (List ℝ → ℝ) → ℝ, Mart 2 u F ∧
      (∀ f : ℝ → ℝ, F (fun p => f (vs.sum * p.getD 0 0)) = E fun p => f (dot vs p)) ∧
      (∀ f : ℝ → ℝ, F (fun p => f (p.getD 1 0)) = E fun p => f (p.getD vs.length 0)) ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → F (fun p => φ (vs.sum * p.getD 0 0 + w * p.getD 1 0)) ≤
        E fun p => φ (dot vs p + w * p.getD vs.length 0)
  | [], h, _, _, _, _, _, _ => absurd rfl h
  | [v], _, _, w, _, u, E, hE => by
      have hE' : Mart 2 u E := hE
      have two : ∀ p : List ℝ, p.length = 2 → dot [v] p = [v].sum * p.getD 0 0 := fun p hp => by
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hp
        simp [dot]
      refine ⟨E, hE', fun f => hE'.congr fun p hp => by rw [two p hp], fun f => rfl, fun φ _ =>
        le_of_eq (hE'.congr fun p hp => by rw [two p hp]; rfl)⟩
  | v :: v' :: vs', _, hv, w, hw, u, E, hE => by
      set vs := v' :: vs' with hvs
      obtain ⟨ι, _, q, x, A, hq, hq1, hqu, hA, rfl⟩ := hE
      have hv0 : 0 < v := hv v List.mem_cons_self
      have hv' : ∀ a ∈ vs, 0 < a := fun a ha => hv a (List.mem_cons_of_mem _ ha)
      have hS : 0 < vs.sum := List.sum_pos _ hv' (by simp [hvs])
      choose F hF hF1 hF2 hF3 using fun i => lowest_price vs (by simp [hvs]) hv' hw (x i) (A i) (hA i)
      choose κ hκ r z B hr hr1 hrx hB hFB using hF
      set S := vs.sum with hSdef
      have hpos : 0 < v + S := by linarith
      set l := S / (v + S) with hl
      have hl0 : 0 ≤ l := div_nonneg hS.le hpos.le
      have hl1 : l ≤ 1 := (div_le_one hpos).2 (by linarith)
      have hy : ∀ a b : ℝ, (v + S) * (l * b + (1 - l) * a) = v * a + S * b := fun a b => by
        rw [hl]; field_simp; ring
      choose C hC hC1 hC2 using fun i => merge (hr i) (hr1 i) (hrx i) hl0 hl1 (hB i)
      refine ⟨fun H => ∑ a : Σ i, κ i, q a.1 * r a.1 a.2 * C a.1 a.2 fun p =>
          H ((l * z a.1 a.2 + (1 - l) * x a.1) :: p),
        ⟨_, inferInstance, _, _, _, fun a => mul_nonneg (hq _) (hr _ _), ?_, ?_, fun a => hC _ _, rfl⟩,
        fun f => ?_, fun f => ?_, fun φ hφ => ?_⟩
      · rw [Fintype.sum_sigma]
        simp only [← Finset.mul_sum, hr1, mul_one, hq1]
      · rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [← hqu]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        calc ∑ j, r i j * (l * z i j + (1 - l) * x i)
            = l * ∑ j, r i j * z i j + (1 - l) * x i * ∑ j, r i j := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i := by rw [hrx, hr1]; ring
      · beta_reduce
        rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum, List.getD_cons_zero, List.sum_cons, dot]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← hF1 i fun a => f (v * x i + a), hFB i]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.getD_cons_zero, (hC i j).const, (hB i j).const]
        rw [← hSdef, hy]
      · beta_reduce
        rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum, List.length_cons, List.getD_cons_succ]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [hC1 i f]
        have := hF2 i f
        rw [hFB i] at this
        simpa [hvs] using this
      · beta_reduce
        rw [Fintype.sum_sigma]
        simp only [mul_assoc, ← Finset.mul_sum, List.length_cons, List.getD_cons_succ, List.getD_cons_zero,
          List.sum_cons, dot]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
        have h3 := hF3 i (fun a => φ (v * x i + a)) (by
          have := hφ.translate_right (v * x i)
          simpa [Function.comp_def] using this)
        rw [hFB i] at h3
        have h4 := hC2 i (fun j a => φ (v * x i + (S * z i j + w * a))) fun j k hjk a b hab => by
          have := convex_incr hφ (u := v * x i + (S * z i j + w * a)) (v := v * x i + (S * z i k + w * a))
            (t := w * b - w * a) (by nlinarith) (by nlinarith) (mem_univ _) (mem_univ _)
          have e1 : v * x i + (S * z i j + w * a) + (w * b - w * a) = v * x i + (S * z i j + w * b) := by ring
          have e2 : v * x i + (S * z i k + w * a) + (w * b - w * a) = v * x i + (S * z i k + w * b) := by ring
          rw [e1, e2] at this
          simp only
          linarith
        refine le_trans (le_of_eq ?_) (h4.trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))))
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hSdef]
          simp only [hy]
          congr 1; refine congrArg _ (funext fun p => ?_); congr 1; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [List.getD_cons_zero, List.getD_cons_succ]
        · refine congrArg _ (funext fun p => ?_)
          simp only [hvs, List.length_cons]
          congr 1; ring

end AsianHedge
