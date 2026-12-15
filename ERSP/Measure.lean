import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Strictly positive measures on a Boolean algebra, and the trivalent ratio

`rho t f c` is the ERS ratio of a truth/falsity pair `(t, f)` on the
region `c`: the measure of `c ⊓ t` divided by the measure of
`c ⊓ (t ⊔ f)`, and `1` if the latter region is empty.
-/

/-- A strictly positive finitely additive probability on a Boolean algebra. -/
structure PosMeasure (B : Type) [BooleanAlgebra B] where
  μ : B → ℝ
  nonneg : ∀ a, 0 ≤ μ a
  top : μ ⊤ = 1
  add : ∀ a b, a ⊓ b = ⊥ → μ (a ⊔ b) = μ a + μ b
  pos : ∀ a, μ a = 0 → a = ⊥

namespace PosMeasure

variable {B : Type} [BooleanAlgebra B] (m : PosMeasure B)

theorem bot : m.μ ⊥ = 0 := by
  have h := m.add ⊥ ⊥ (by rw [inf_idem])
  rw [sup_idem] at h
  linarith

theorem split (c a : B) : m.μ (c ⊓ a) + m.μ (c ⊓ aᶜ) = m.μ c := by
  have h := m.add (c ⊓ a) (c ⊓ aᶜ)
    (by rw [← inf_inf_distrib_left, inf_compl_eq_bot, inf_bot_eq])
  rw [sup_inf_inf_compl] at h
  linarith

theorem compl (a : B) : m.μ aᶜ = 1 - m.μ a := by
  have h := m.split ⊤ a
  rw [top_inf_eq, top_inf_eq, m.top] at h
  linarith

theorem mono {a b : B} (h : a ≤ b) : m.μ a ≤ m.μ b := by
  have h1 := m.split b a
  rw [inf_eq_right.mpr h] at h1
  have h2 := m.nonneg (b ⊓ aᶜ)
  linarith

theorem le_one (a : B) : m.μ a ≤ 1 := by
  have := m.mono (le_top : a ≤ ⊤)
  rwa [m.top] at this

theorem pos_of_ne {a : B} (h : a ≠ ⊥) : 0 < m.μ a :=
  lt_of_le_of_ne (m.nonneg a) (fun h' => h (m.pos a h'.symm))

theorem add_inf (c t f : B) (h : t ⊓ f = ⊥) :
    m.μ (c ⊓ t) + m.μ (c ⊓ f) = m.μ (c ⊓ (t ⊔ f)) := by
  have h1 := m.add (c ⊓ t) (c ⊓ f) (by rw [← inf_inf_distrib_left, h, inf_bot_eq])
  rw [← inf_sup_left] at h1
  linarith

open Classical in
/-- The trivalent ratio of the pair `(t, f)` on the region `c`. -/
noncomputable def rho (t f c : B) : ℝ :=
  if c ⊓ (t ⊔ f) = ⊥ then 1 else m.μ (c ⊓ t) / m.μ (c ⊓ (t ⊔ f))

theorem rho_of_eq {t f c : B} (h : c ⊓ (t ⊔ f) = ⊥) : m.rho t f c = 1 :=
  if_pos h

theorem rho_of_ne {t f c : B} (h : c ⊓ (t ⊔ f) ≠ ⊥) :
    m.rho t f c = m.μ (c ⊓ t) / m.μ (c ⊓ (t ⊔ f)) :=
  if_neg h

/-- Restricting the condition is restricting the pair. -/
theorem rho_restrict (t f c e : B) : m.rho t f (c ⊓ e) = m.rho (e ⊓ t) (e ⊓ f) c := by
  have e1 : c ⊓ e ⊓ (t ⊔ f) = c ⊓ (e ⊓ t ⊔ e ⊓ f) := by rw [inf_assoc, inf_sup_left e]
  have e2 : c ⊓ e ⊓ t = c ⊓ (e ⊓ t) := inf_assoc _ _ _
  unfold rho
  rw [e1, e2]

/-- A sentence nowhere false under c has probability one, even if it
has no determinate cases there. -/
theorem rho_no_false {t f c : B} (h : c ⊓ f = ⊥) : m.rho t f c = 1 := by
  by_cases hd : c ⊓ (t ⊔ f) = ⊥
  · exact m.rho_of_eq hd
  rw [m.rho_of_ne hd, inf_sup_left, h, sup_bot_eq]
  rw [inf_sup_left, h, sup_bot_eq] at hd
  exact div_self (m.pos_of_ne hd).ne'

/-- Test for a difference of falsity regions with c = f ⊓ f'ᶜ. -/
theorem false_le {t f t' f' : B} (ht : t ⊓ f = ⊥)
    (h : ∀ c, m.rho t f c = m.rho t' f' c) : f ≤ f' := by
  by_contra hn
  let c := f ⊓ f'ᶜ
  have hc : c ≠ ⊥ := fun e => hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr e))
  have h1 : c ⊓ t = ⊥ := by unfold c; rw [inf_right_comm, inf_comm f t, ht, bot_inf_eq]
  have h2 : c ⊓ f' = ⊥ := by unfold c; rw [inf_assoc, compl_inf_eq_bot, inf_bot_eq]
  have hd : c ⊓ (t ⊔ f) = c := inf_eq_left.mpr (inf_le_left.trans le_sup_right)
  have hr := h c
  rw [m.rho_of_ne (by rw [hd]; exact hc), h1, m.bot, zero_div, m.rho_no_false h2] at hr
  exact zero_ne_one hr

theorem false_eq {t f t' f' : B} (ht : t ⊓ f = ⊥) (ht' : t' ⊓ f' = ⊥)
    (h : ∀ c, m.rho t f c = m.rho t' f' c) : f = f' :=
  le_antisymm (m.false_le ht h) (m.false_le ht' fun c => (h c).symm)

end PosMeasure
