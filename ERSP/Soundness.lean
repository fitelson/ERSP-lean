import ERSP.Basic
import ERSP.Pairs

/-!
# Soundness of ERS-P

For every Boolean algebra `B` with a strictly positive finitely additive
probability `m`, the algebra of disjoint pairs over `B`, with the trivalent
ratio as `Q`, satisfies the fourteen postulates of ERS-P.  The condition acts
through its non-falsity region: `Q x z = m.rho x.t x.f (z.f)ᶜ`.

Moreover the bilateral indistinguishability relation of this model is the
identity (`Model.eq_of_biEq`).
-/

open TriOps

variable {B : Type} [BooleanAlgebra B]

/-! ## The ratio `κ` of a region on a region -/

namespace PosMeasure

variable (m : PosMeasure B)

open Classical in
/-- `kap a c` is the measure of `a` relative to `c`, and `1` if `c` is empty. -/
noncomputable def kap (a c : B) : ℝ :=
  if c = ⊥ then 1 else m.μ (c ⊓ a) / m.μ c

theorem kap_of_eq {a c : B} (h : c = ⊥) : m.kap a c = 1 := if_pos h

theorem kap_of_ne {a c : B} (h : c ≠ ⊥) : m.kap a c = m.μ (c ⊓ a) / m.μ c := if_neg h

/-- The ratio of a complemented pair `(fᶜ, f)` is a `κ`. -/
theorem rho_compl_left (f c : B) : m.rho fᶜ f c = m.kap fᶜ c := by
  unfold rho kap
  rw [compl_sup_eq_top, inf_top_eq]

/-- The ratio of the pair `(⊥, ⊤)`. -/
theorem rho_bot_top_of_ne {c : B} (h : c ≠ ⊥) : m.rho ⊥ ⊤ c = 0 := by
  rw [m.rho_of_ne (by rw [bot_sup_eq, inf_top_eq]; exact h), inf_bot_eq, m.bot, zero_div]

theorem rho_bot_cond (t f : B) : m.rho t f ⊥ = 1 := m.rho_of_eq (bot_inf_eq _)

theorem kap_self (a : B) : m.kap a a = 1 := by
  by_cases ha : a = ⊥
  · exact m.kap_of_eq ha
  · rw [m.kap_of_ne ha, inf_idem, div_self (ne_of_gt (m.pos_of_ne ha))]

theorem kap_inf_le (a b c : B) : m.kap (a ⊓ b) c ≤ m.kap a c := by
  by_cases hc : c = ⊥
  · rw [m.kap_of_eq hc, m.kap_of_eq hc]
  · have hpos := m.pos_of_ne hc
    have hle : m.μ (c ⊓ (a ⊓ b)) ≤ m.μ (c ⊓ a) :=
      m.mono (inf_le_inf_left c inf_le_left)
    rw [m.kap_of_ne hc, m.kap_of_ne hc]
    gcongr

theorem kap_add_compl (a : B) {c : B} (hc : c ≠ ⊥) : m.kap a c + m.kap aᶜ c = 1 := by
  rw [m.kap_of_ne hc, m.kap_of_ne hc, ← add_div, m.split,
    div_self (ne_of_gt (m.pos_of_ne hc))]

/-- The product law: `κ(a ⊓ b, c) = κ(a, b ⊓ c) · κ(b, c)`. -/
theorem kap_mul (a b c : B) : m.kap (a ⊓ b) c = m.kap a (b ⊓ c) * m.kap b c := by
  by_cases hc : c = ⊥
  · rw [m.kap_of_eq hc, m.kap_of_eq (by rw [hc, inf_bot_eq]), m.kap_of_eq hc, one_mul]
  · have hpos := m.pos_of_ne hc
    by_cases hbc : b ⊓ c = ⊥
    · have e1 : c ⊓ (a ⊓ b) = ⊥ := by
        rw [inf_comm a b, ← inf_assoc, inf_comm c b, hbc, bot_inf_eq]
      have e2 : c ⊓ b = ⊥ := by rw [inf_comm]; exact hbc
      rw [m.kap_of_ne hc, m.kap_of_eq hbc, m.kap_of_ne hc, e1, e2, m.bot, zero_div,
        mul_zero]
    · have hpos' := m.pos_of_ne hbc
      have e1 : c ⊓ (a ⊓ b) = b ⊓ c ⊓ a := by
        rw [inf_comm a b, ← inf_assoc, inf_comm c b]
      have e2 : c ⊓ b = b ⊓ c := inf_comm _ _
      rw [m.kap_of_ne hc, m.kap_of_ne hbc, m.kap_of_ne hc, e1, e2]
      field_simp

/-- The product law in terms of falsity regions. -/
theorem kap_mul' (a b c : B) :
    m.kap (a ⊔ b)ᶜ cᶜ = m.kap aᶜ (b ⊔ c)ᶜ * m.kap bᶜ cᶜ := by
  rw [compl_sup, compl_sup]
  exact m.kap_mul _ _ _

include m in
theorem top_ne_bot : (⊤ : B) ≠ ⊥ := by
  intro h
  have ht := m.top
  rw [h, m.bot] at ht
  exact zero_ne_one ht

/-- The measure content of T1: non-false plus non-true is one plus void. -/
theorem kap_T1 {t f : B} (h : t ⊓ f = ⊥) {c : B} (hc : c ≠ ⊥) :
    m.kap fᶜ c + m.kap tᶜ c = 1 + m.kap (f ⊔ t)ᶜ c := by
  have hpos := m.pos_of_ne hc
  have s1 := m.split c f
  have s2 := m.split c t
  have s3 := m.split c (f ⊔ t)
  have s4 := m.add_inf c t f h
  rw [sup_comm t f] at s4
  rw [m.kap_of_ne hc, m.kap_of_ne hc, m.kap_of_ne hc]
  field_simp
  linarith

/-- The measure content of T2: the ratio rescales truth by the valued region. -/
theorem rho_T2 (t f : B) {c : B} (hc : c ≠ ⊥) :
    m.rho t f c * (1 - m.kap (f ⊔ t)ᶜ c) = 1 - m.kap tᶜ c ∧
      (m.kap (f ⊔ t)ᶜ c = 1 → m.rho t f c = 1) := by
  have hpos := m.pos_of_ne hc
  have s2 := m.split c t
  have s3 := m.split c (t ⊔ f)
  rw [sup_comm f t, m.kap_of_ne hc, m.kap_of_ne hc]
  by_cases hd : c ⊓ (t ⊔ f) = ⊥
  · have ht : c ⊓ t = ⊥ := by
      apply le_bot_iff.mp
      rw [← hd]
      exact inf_le_inf_left c le_sup_left
    rw [hd, m.bot] at s3
    rw [ht, m.bot] at s2
    have e3 : m.μ (c ⊓ (t ⊔ f)ᶜ) = m.μ c := by linarith
    have e2 : m.μ (c ⊓ tᶜ) = m.μ c := by linarith
    rw [m.rho_of_eq hd, e3, e2, div_self (ne_of_gt hpos)]
    exact ⟨by ring, fun _ => rfl⟩
  · have hpos' := m.pos_of_ne hd
    have e3 : m.μ (c ⊓ (t ⊔ f)ᶜ) = m.μ c - m.μ (c ⊓ (t ⊔ f)) := by linarith
    have e2 : m.μ (c ⊓ tᶜ) = m.μ c - m.μ (c ⊓ t) := by linarith
    rw [m.rho_of_ne hd, e3, e2]
    constructor
    · field_simp
      ring
    · intro hu
      exfalso
      rw [div_eq_one_iff_eq (ne_of_gt hpos)] at hu
      linarith

end PosMeasure

/-! ## Boolean identities for the void regions -/

section BoolId

theorem sup_inf_compl_absorb (F T : B) : F ⊔ T ⊓ Fᶜ = F ⊔ T := by
  rw [sup_inf_left, sup_compl_eq_top, inf_top_eq]

/-- The valued region of a quasi-conjunction is the union of the valued regions. -/
theorem valued_conj (t f t' f' : B) :
    (f ⊔ f') ⊔ (t ⊔ t') ⊓ (f ⊔ f')ᶜ = (f ⊔ t) ⊔ (f' ⊔ t') := by
  rw [sup_inf_compl_absorb, sup_sup_sup_comm]

/-- The valued region of a quasi-disjunction is the union of the valued regions. -/
theorem valued_disj (t f t' f' : B) :
    (f ⊔ f') ⊓ (t ⊔ t')ᶜ ⊔ (t ⊔ t') = (f ⊔ t) ⊔ (f' ⊔ t') := by
  rw [sup_comm, sup_inf_compl_absorb, sup_comm (t ⊔ t'), sup_sup_sup_comm]

end BoolId

/-! ## The model -/

/-- The pair algebra over `B`, tagged with the measure that interprets `Q`. -/
def Model (_m : PosMeasure B) : Type := Pair B

namespace Model

variable {m : PosMeasure B}

noncomputable instance instTriOps : TriOps (Model m) where
  Q x z := m.rho (Pair.t x) (Pair.f x) (Pair.f z)ᶜ
  neg := Pair.neg
  conj := Pair.conj
  disj := Pair.disj
  cond := Pair.cond
  zero := Pair.zero
  one := Pair.one

/-- The truth region of an element of the model. -/
abbrev tt (x : Model m) : B := Pair.t x

/-- The falsity region of an element of the model. -/
abbrev ff (x : Model m) : B := Pair.f x

theorem ext' {x y : Model m} (ht : tt x = tt y) (hf : ff x = ff y) : x = y :=
  Pair.ext ht hf

theorem Q_eq (x z : Model m) : Q x z = m.rho (tt x) (ff x) (ff z)ᶜ := rfl

/-! ### Coordinates of the operations -/

theorem zero_t : tt (zero : Model m) = ⊥ := rfl
theorem zero_f : ff (zero : Model m) = ⊤ := rfl
theorem one_t : tt (one : Model m) = ⊤ := rfl
theorem one_f : ff (one : Model m) = ⊥ := rfl
theorem neg_t (x : Model m) : tt (neg x) = ff x := rfl
theorem neg_f (x : Model m) : ff (neg x) = tt x := rfl
theorem conj_t (x y : Model m) : tt (conj x y) = (tt x ⊔ tt y) ⊓ (ff x ⊔ ff y)ᶜ := rfl
theorem conj_f (x y : Model m) : ff (conj x y) = ff x ⊔ ff y := rfl
theorem disj_t (x y : Model m) : tt (disj x y) = tt x ⊔ tt y := rfl
theorem disj_f (x y : Model m) : ff (disj x y) = (ff x ⊔ ff y) ⊓ (tt x ⊔ tt y)ᶜ := rfl
theorem cond_t (y x : Model m) : tt (cond y x) = (ff y)ᶜ ⊓ tt x := rfl
theorem cond_f (y x : Model m) : ff (cond y x) = (ff y)ᶜ ⊓ ff x := rfl

theorem conj_one_t (x : Model m) : tt (conj x one) = (ff x)ᶜ := by
  rw [conj_t, one_t, one_f, sup_top_eq, sup_bot_eq, top_inf_eq]

theorem conj_one_f (x : Model m) : ff (conj x one) = ff x := by
  rw [conj_f, one_f, sup_bot_eq]

/-- `prime x` is false exactly where `x` is not false. -/
theorem prime_f (x : Model m) : ff (prime x) = (ff x)ᶜ := by
  rw [neg_f, conj_one_t]

/-- `vd x` is false exactly where `x` has a value. -/
theorem vd_f (x : Model m) : ff (vd x) = ff x ⊔ tt x := rfl

/-! ### The basic formulas -/

/-- `Nf x z` is the ratio of the non-falsity region of `x` on that of `z`. -/
theorem Nf_eq (x z : Model m) : Nf x z = m.kap (ff x)ᶜ (ff z)ᶜ := by
  rw [Nf, Q_eq, conj_one_t, conj_one_f, m.rho_compl_left]

/-- A condition is null exactly when its non-falsity region is empty. -/
theorem null_iff (z : Model m) : Null z ↔ (ff z)ᶜ = ⊥ := by
  rw [Null, Q_eq, zero_t, zero_f]
  constructor
  · intro h
    by_contra hc
    exact h (m.rho_bot_top_of_ne hc)
  · intro h
    rw [h, m.rho_bot_cond]
    exact one_ne_zero

theorem not_null_iff (z : Model m) : ¬ Null z ↔ (ff z)ᶜ ≠ ⊥ :=
  not_congr (null_iff z)

/-- `U x z` is the ratio of the void region of `x` on the non-falsity region of `z`. -/
theorem U_eq (x z : Model m) : U x z = m.kap (ff x ⊔ tt x)ᶜ (ff z)ᶜ := by
  rw [U, Nf_eq, vd_f]

/-- A quasi-conjunction is valued exactly where one of its parts is; so its void
region is the meet of the void regions. -/
theorem vd_conj_f (x y : Model m) :
    ff (vd (conj x y)) = (ff x ⊔ tt x) ⊔ (ff y ⊔ tt y) := by
  rw [vd_f, conj_f, conj_t, valued_conj]

/-- A quasi-disjunction is valued exactly where one of its parts is; so its void
region is the meet of the void regions. -/
theorem vd_disj_f (x y : Model m) :
    ff (vd (disj x y)) = (ff x ⊔ tt x) ⊔ (ff y ⊔ tt y) := by
  rw [vd_f, disj_f, disj_t, valued_disj]

/-! ### Every region is the non-falsity region of a condition -/

/-- The bivalent element that is true on `c` and false elsewhere. -/
def ofRegion (c : B) : Model m := (⟨c, cᶜ, inf_compl_eq_bot⟩ : Pair B)

theorem ofRegion_nf (c : B) : (ff (ofRegion c : Model m))ᶜ = c := compl_compl c

/-! ### The Popper axioms P1–P6 -/

theorem P1 : Q (zero : Model m) one = 0 := by
  rw [Q_eq, zero_t, zero_f, one_f, compl_bot]
  exact m.rho_bot_top_of_ne m.top_ne_bot

theorem P2 (x : Model m) : Nf x x = 1 := by
  rw [Nf_eq]
  exact m.kap_self _

theorem P3 (x y z : Model m) : Nf (conj x y) z ≤ Nf x z := by
  rw [Nf_eq, Nf_eq, conj_f, compl_sup]
  exact m.kap_inf_le _ _ _

theorem P4 (x y z : Model m) : Nf (conj x y) z = Nf x (conj y z) * Nf y z := by
  rw [Nf_eq, Nf_eq, Nf_eq, conj_f, conj_f, compl_sup, compl_sup]
  exact m.kap_mul _ _ _

theorem P5 (x z : Model m) (hz : ¬ Null z) : Nf x z + Nf (prime x) z = 1 := by
  rw [Nf_eq, Nf_eq, prime_f]
  exact m.kap_add_compl _ ((not_null_iff z).mp hz)

theorem P6 (x z : Model m) (hz : Null z) : Q x z = 1 := by
  rw [Q_eq, (null_iff z).mp hz]
  exact m.rho_bot_cond _ _

/-! ### The trivalent axioms T1, T2 -/

theorem T1 (x z : Model m) (hz : ¬ Null z) : Nf x z + Nf (neg x) z = 1 + U x z := by
  rw [U_eq, Nf_eq, Nf_eq, neg_f]
  exact m.kap_T1 (Pair.disjoint x) ((not_null_iff z).mp hz)

theorem T2 (x z : Model m) (hz : ¬ Null z) :
    Q x z * (1 - U x z) = Tr x z ∧ (U x z = 1 → Q x z = 1) := by
  rw [Tr, U_eq, Nf_eq, neg_f, Q_eq]
  exact m.rho_T2 _ _ ((not_null_iff z).mp hz)

/-! ### The connective axioms C1–C3 -/

theorem neg_neg' (x : Model m) : neg (neg x) = x := ext' rfl rfl

theorem C1 (x z : Model m) : Nf (neg (neg x)) z = Nf x z := by
  rw [neg_neg']

theorem C2 (x y z : Model m) : Q (cond y x) z = Q x (conj z y) := by
  rw [Q_eq, Q_eq, cond_t, cond_f, conj_f, compl_sup]
  exact (m.rho_restrict _ _ _ _).symm

theorem C3 (x y z : Model m) : Q (neg (cond y x)) z = Q (neg x) (conj z y) := by
  rw [Q_eq, Q_eq, neg_t, neg_f, neg_t, neg_f, cond_t, cond_f, conj_f, compl_sup]
  exact (m.rho_restrict _ _ _ _).symm

/-! ### The connective axioms C4–C6: three instances of the product law -/

theorem C4 (x y z : Model m) : U (conj x y) z = U x (conj (vd y) z) * U y z := by
  have e1 : U (conj x y) z = m.kap ((ff x ⊔ tt x) ⊔ (ff y ⊔ tt y))ᶜ (ff z)ᶜ := by
    rw [U, Nf_eq, vd_conj_f]
  have e2 : U x (conj (vd y) z) = m.kap (ff x ⊔ tt x)ᶜ ((ff y ⊔ tt y) ⊔ ff z)ᶜ := by
    rw [U_eq, conj_f (vd y) z, vd_f]
  rw [e1, e2, U_eq y z]
  exact m.kap_mul' _ _ _

theorem C5 (x y z : Model m) :
    Nf (neg (disj x y)) z = Nf (neg x) (conj (neg y) z) * Nf (neg y) z := by
  have e1 : Nf (neg (disj x y)) z = m.kap (tt x ⊔ tt y)ᶜ (ff z)ᶜ := by
    rw [Nf_eq, neg_f, disj_t]
  have e2 : Nf (neg x) (conj (neg y) z) = m.kap (tt x)ᶜ (tt y ⊔ ff z)ᶜ := by
    rw [Nf_eq, conj_f (neg y) z, neg_f x, neg_f y]
  have e3 : Nf (neg y) z = m.kap (tt y)ᶜ (ff z)ᶜ := by
    rw [Nf_eq, neg_f]
  rw [e1, e2, e3]
  exact m.kap_mul' _ _ _

theorem C6 (x y z : Model m) : U (disj x y) z = U x (conj (vd y) z) * U y z := by
  have e1 : U (disj x y) z = m.kap ((ff x ⊔ tt x) ⊔ (ff y ⊔ tt y))ᶜ (ff z)ᶜ := by
    rw [U, Nf_eq, vd_disj_f]
  have e2 : U x (conj (vd y) z) = m.kap (ff x ⊔ tt x)ᶜ ((ff y ⊔ tt y) ⊔ ff z)ᶜ := by
    rw [U_eq, conj_f (vd y) z, vd_f]
  rw [e1, e2, U_eq y z]
  exact m.kap_mul' _ _ _

/-! ### Soundness -/

/-- **Soundness.**  The pair algebra over a Boolean algebra with a strictly
positive probability, with the trivalent ratio as `Q`, is a model of ERS-P. -/
noncomputable instance instERSP (m : PosMeasure B) : ERSP (Model m) where
  toTriOps := instTriOps
  P1 := P1
  P2 := P2
  P3 := P3
  P4 := P4
  P5 := P5
  P6 := P6
  T1 := T1
  T2 := T2
  C1 := C1
  C2 := C2
  C3 := C3
  C4 := C4
  C5 := C5
  C6 := C6

/-! ### Bilateral indistinguishability is identity -/

/-- If `x` and `y` have the same probability under every condition, and so do
their negations, then `x = y`. -/
theorem eq_of_biEq (x y : Model m)
    (h : ∀ z, Q x z = Q y z ∧ Q (neg x) z = Q (neg y) z) : x = y := by
  have h1 : ∀ c, m.rho (tt x) (ff x) c = m.rho (tt y) (ff y) c := by
    intro c
    have hc := (h (ofRegion c)).1
    rwa [Q_eq, Q_eq, ofRegion_nf] at hc
  have h2 : ∀ c, m.rho (ff x) (tt x) c = m.rho (ff y) (tt y) c := by
    intro c
    have hc := (h (ofRegion c)).2
    rwa [Q_eq, Q_eq, neg_t, neg_f, neg_t, neg_f, ofRegion_nf] at hc
  have hf := m.false_eq (Pair.disjoint x) (Pair.disjoint y) h1
  have ht := m.false_eq (Pair.disjoint (Pair.neg x)) (Pair.disjoint (Pair.neg y)) h2
  exact ext' ht hf

end Model

#print axioms Model.instERSP
#print axioms Model.eq_of_biEq
