import ERSP.Derivation
import ERSP.Pairs

namespace Derivation
open TriOps WeakNumerical WithC2 WithC23 ERSP
variable {S : Type} [ERSP S]

def rel (S : Type) [ERSP S] : Setoid S where
  r := Same
  iseqv := ⟨reflN, fun h => h.symm, fun h k => h.trans k⟩
abbrev B (S : Type) [ERSP S] := Quotient (rel S)
abbrev cls (x : S) : B S := Quotient.mk (rel S) x
theorem cls_eq_iff (x y : S) : cls x = cls y ↔ Same x y := ⟨Quotient.exact, Quot.sound⟩
theorem cls_surj (c : B S) : ∃ x : S, cls x = c := Quotient.exists_rep c
instance : Min (B S) := ⟨Quotient.map₂ conj fun {_ _} h {_ _} k => L030 h k⟩
instance : Max (B S) := ⟨Quotient.map₂ sum fun {_ _} h {_ _} k => sumEq h k⟩
instance : Compl (B S) := ⟨Quotient.map prime fun {_ _} h => L034 h⟩
theorem cls_conj (x y : S) : cls (conj x y) = cls x ⊓ cls y := rfl
theorem cls_prime (x : S) : cls (prime x) = (cls x)ᶜ := rfl
noncomputable instance : Lattice (B S) :=
  Lattice.mk'
    (by intro a b; induction a,b using Quotient.inductionOn₂ with | _ x y => exact Quot.sound (L048 x y).1)
    (by intro a b c; induction a,b,c using Quotient.inductionOn₃ with | _ x y z => exact Quot.sound (L049 x y z))
    (by intro a b; induction a,b using Quotient.inductionOn₂ with | _ x y => exact Quot.sound (swap x y))
    (by intro a b c; induction a,b,c using Quotient.inductionOn₃ with | _ x y z => exact Quot.sound (L028 x y z))
    (by intro a b; induction a,b using Quotient.inductionOn₂ with | _ x y => exact Quot.sound (L050 x y).2)
    (by intro a b; induction a,b using Quotient.inductionOn₂ with | _ x y => exact Quot.sound (L050 x y).1)
noncomputable instance : DistribLattice (B S) :=
  DistribLattice.ofInfSupLe fun a b c => by
    rw [inf_comm, inf_comm a b, inf_comm a c]
    induction b,c,a using Quotient.inductionOn₃ with
    | _ x y z => exact le_of_eq ((cls_eq_iff _ _).mpr (L053 x y z))
instance : Top (B S) := ⟨cls (i S)⟩
instance : Bot (B S) := ⟨cls (o S)⟩
noncomputable instance : BooleanAlgebra (B S) where
  compl := (·ᶜ)
  sdiff := fun x y => x ⊓ yᶜ
  himp := fun x y => y ⊔ xᶜ
  inf_compl_le_bot := by
    intro a
    obtain ⟨x,rfl⟩ := cls_surj a
    exact le_of_eq ((cls_eq_iff _ _).mpr ((swap _ _).trans (L041 x)))
  top_le_sup_compl := by
    intro a
    obtain ⟨x,rfl⟩ := cls_surj a
    exact le_of_eq ((cls_eq_iff _ _).mpr (L054 x).1.symm)
  le_top := by
    intro a
    obtain ⟨x,rfl⟩ := cls_surj a
    exact inf_eq_left.mp ((cls_eq_iff _ _).mpr (L043 x))
  bot_le := by
    intro a
    obtain ⟨x,rfl⟩ := cls_surj a
    exact inf_eq_left.mp ((cls_eq_iff _ _).mpr (L055 x))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
/-- The numerical comparison is exactly the order induced on classes. -/
theorem order_iff (x y : S) : cls x ≤ cls y ↔ x ⪯ₙ y := by
  rw [← inf_eq_left, ← cls_conj, cls_eq_iff]
  exact ⟨fun h => h.symm.le.trans (L025 x y).2, meetEq⟩

theorem cls_one : cls (one : S) = ⊤ := (cls_eq_iff _ _).mpr L071
theorem null_iff (z : S) : Null z ↔ cls z = ⊥ := (L058 z).trans (cls_eq_iff _ _).symm
theorem top_ne_bot' : (⊤ : B S) ≠ ⊥ := by
  intro h
  have h0 : cls (zero : S) = ⊥ := eq_bot_iff.mpr (le_top.trans_eq h)
  have he := (cls_eq_iff _ _).mp (h0.trans (cls_one.trans h).symm)
  exact (L004 (S := S)).1 ((he one).trans (L004 (S := S)).2)
instance : Nontrivial (B S) := ⟨⟨⊤, ⊥, top_ne_bot'⟩⟩
noncomputable def mu : B S → ℝ := Quotient.lift (n one) (fun _ _ h => h one)
theorem mu_cls (x : S) : mu (cls x) = Nf x one := rfl
noncomputable def muM (S : Type) [ERSP S] : PosMeasure (B S) where
  μ := mu
  nonneg := by rintro a; obtain ⟨x,rfl⟩ := cls_surj a; exact L008 x one
  top := L042 one
  add := by
    intro a b h
    obtain ⟨x,rfl⟩ := cls_surj a
    obtain ⟨y,rfl⟩ := cls_surj b
    have he : n one (x ⋏ y) = 0 := (L088 _).mpr ((cls_eq_iff _ _).mp h)
    exact (L046 x y one).trans (by rw [he, sub_zero]; rfl)
  pos := by
    intro a h
    obtain ⟨x,rfl⟩ := cls_surj a
    exact (cls_eq_iff _ _).mpr ((L088 x).mp h)
theorem muM_apply (a : B S) : (muM S).μ a = mu a := rfl
theorem mu_bot : mu (⊥ : B S) = 0 := (muM S).bot
theorem Nf_mul_mu (x z : S) : Nf x z * mu (cls z) = mu (cls x ⊓ cls z) := L089 x z
theorem Nf_ratio (x z : S) (h : cls z ≠ ⊥) :
    Nf x z = mu (cls x ⊓ cls z) / mu (cls z) :=
  (eq_div_iff ((muM S).pos_of_ne h).ne').mpr (Nf_mul_mu x z)

/-- Part (b): uniqueness of the measure. -/
theorem mu_unique (ν : B S → ℝ) (h1 : ν ⊤ = 1)
    (h : ∀ x z : S, cls z ≠ ⊥ → Nf x z * ν (cls z) = ν (cls x ⊓ cls z)) :
    ∀ a, ν a = mu a := by
  intro a
  obtain ⟨x, rfl⟩ := cls_surj a
  have := h x one (by rw [cls_one]; exact top_ne_bot')
  rw [cls_one, h1, mul_one, inf_top_eq] at this
  rw [mu_cls, this]

theorem unique_measure : ∃! m : PosMeasure (B S), ∀ x z : S, cls z ≠ ⊥ →
    Nf x z = m.μ (cls x ⊓ cls z) / m.μ (cls z) := by
  refine ⟨muM S, Nf_ratio, ?_⟩
  intro m h
  have hh : m.μ = (muM S).μ := funext (mu_unique m.μ m.top fun x z hz =>
    (eq_div_iff (m.pos_of_ne hz).ne').mp (h x z hz))
  suffices ∀ a b : PosMeasure (B S), a.μ = b.μ → a = b from this _ _ hh
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl
  rfl

/-- The truth region of `x`. -/
abbrev tc (x : S) : B S := (cls (neg x))ᶜ

/-- The falsity region of `x`. -/
abbrev fc (x : S) : B S := (cls x)ᶜ

theorem cls_sup_neg (x : S) : cls x ⊔ cls (neg x) = ⊤ :=
  (cls_eq_iff _ _).mpr (L094 x)
theorem tc_inf_fc (x : S) : tc x ⊓ fc x = ⊥ := by
  show (cls (neg x))ᶜ ⊓ (cls x)ᶜ = ⊥
  rw [← compl_sup, sup_comm, cls_sup_neg, compl_top]

/-- The two fractions immediately preceding the use of T2 in Theorem 1(c). -/
theorem fractions (x z : S) (hc : cls z ≠ ⊥) :
    Tr x z = mu (cls z ⊓ tc x) / mu (cls z) ∧
    1 - U x z = mu (cls z ⊓ (tc x ⊔ fc x)) / mu (cls z) := by
  have aux (y : S) : 1 - Nf y z = mu (cls z ⊓ (cls y)ᶜ) / mu (cls z) := by
    have hs := (muM S).split (cls z) (cls y)
    simp only [muM_apply] at hs
    rw [eq_div_iff (show mu (cls z) ≠ 0 from ((muM S).pos_of_ne hc).ne'), sub_mul, Nf_mul_mu, inf_comm (cls y)]
    linarith
  have hd : tc x ⊔ fc x = (cls (vd x))ᶜ := by
    rw [vd, cls_conj, compl_inf, sup_comm]
  rw [hd]
  exact ⟨aux (neg x), aux (vd x)⟩

theorem Q_eq_rho (x z : S) : Q x z = (muM S).rho (tc x) (fc x) (cls z) := by
  by_cases hz : Null z
  · rw [P6 x z hz, (muM S).rho_of_eq (by rw [(null_iff z).mp hz, bot_inf_eq])]
  have hc := mt (null_iff z).mpr hz
  obtain ⟨hn,hd⟩ := fractions x z hc
  obtain ⟨h2,h2'⟩ := T2 x z hz
  by_cases h0 : cls z ⊓ (tc x ⊔ fc x) = ⊥
  · rw [(muM S).rho_of_eq h0]
    apply h2'
    rw [h0, mu_bot, zero_div] at hd
    exact (sub_eq_zero.mp hd).symm
  rw [(muM S).rho_of_ne h0, eq_div_iff ((muM S).pos_of_ne h0).ne']
  rw [hd, hn, ← mul_div_assoc] at h2
  exact (div_left_inj' ((muM S).pos_of_ne hc).ne').mp h2

theorem tc_neg (x : S) : tc (neg x) = fc x :=
  congrArg compl ((cls_eq_iff _ _).mpr (L090 x))

theorem fc_neg (x : S) : fc (neg x) = tc x := rfl
theorem coord_zero : tc (zero : S) = ⊥ ∧ fc (zero : S) = ⊤ := by
  have hf : fc (zero : S) = ⊤ := by
    by_contra h
    obtain ⟨z,hz⟩ := cls_surj (fc (zero : S))ᶜ
    have hn : ¬ Null z := fun k => h (compl_eq_bot.mp (hz.symm.trans ((null_iff _).mp k)))
    have he : Q (zero : S) z = 1 := by
      rw [Q_eq_rho, hz]
      exact (muM S).rho_no_false compl_inf_eq_bot
    exact one_ne_zero (he.symm.trans (not_not.mp hn))
  exact ⟨by simpa only [hf, inf_top_eq] using tc_inf_fc (zero : S), hf⟩
theorem cls_vd_conj (x y : S) : cls (vd (conj x y)) = cls (vd x) ⊓ cls (vd y) :=
  (cls_eq_iff _ _).mpr (L091 x y)
theorem cls_neg_one : cls (neg (one : S)) = ⊥ := by
  have h : (cls (one : S) ⊓ cls one) ⊓ (cls (one : S))ᶜ
      = (cls (one : S) ⊓ cls (neg one)) ⊓ (cls (one : S) ⊓ cls (neg one)) :=
    cls_vd_conj (one : S) one
  simp only [cls_one, top_inf_eq, compl_top, inf_bot_eq, inf_idem] at h
  exact h.symm

theorem coord_one : tc (one : S) = ⊤ ∧ fc (one : S) = ⊥ := by
  constructor
  · show (cls (neg (one : S)))ᶜ = ⊤
    rw [cls_neg_one, compl_bot]
  · show (cls (one : S))ᶜ = ⊥
    rw [cls_one, compl_top]
theorem coord_cond (y x : S) :
    tc (cond y x) = (fc y)ᶜ ⊓ tc x ∧ fc (cond y x) = (fc y)ᶜ ⊓ fc x := by
  have f := (cls_eq_iff _ _).mpr (L082 x y)
  have t := (cls_eq_iff _ _).mpr (L083 x y)
  unfold tc fc
  rw [t, f, cls_prime, cls_prime, cls_conj, cls_conj, cls_prime, cls_prime]
  simp only [compl_compl, and_self]
/-- A Boolean lemma: if `N ⊔ M = ⊤` and `N ⊓ M = N ⊓ J`, then `Mᶜ = N ⊓ Jᶜ`. -/
theorem compl_eq_of {α : Type} [BooleanAlgebra α] {N M J : α}
    (h1 : N ⊔ M = ⊤) (h2 : N ⊓ M = N ⊓ J) : Mᶜ = N ⊓ Jᶜ := by
  calc Mᶜ = Mᶜ ⊓ (N ⊔ M) := by rw [h1, inf_top_eq]
    _ = N ⊓ Mᶜ := by rw [inf_sup_left, compl_inf_eq_bot, sup_bot_eq, inf_comm]
    _ = N \ M := sdiff_eq.symm
    _ = N \ (N ⊓ M) := (sdiff_inf_self_left N M).symm
    _ = N \ (N ⊓ J) := by rw [h2]
    _ = N \ J := sdiff_inf_self_left N J
    _ = N ⊓ Jᶜ := sdiff_eq

theorem coord_conj (x y : S) :
    tc (conj x y) = (tc x ⊔ tc y) ⊓ (fc x ⊔ fc y)ᶜ ∧ fc (conj x y) = fc x ⊔ fc y := by
  constructor
  · have h2 : cls (conj x y) ⊓ cls (neg (conj x y))
        = cls (conj x y) ⊓ (cls (neg x) ⊓ cls (neg y)) := by
      have := cls_vd_conj x y
      rw [cls_conj, inf_inf_inf_comm]
      exact this
    have := compl_eq_of (cls_sup_neg (conj x y)) h2
    show (cls (neg (conj x y)))ᶜ = _
    rw [this, cls_conj, compl_inf, compl_sup, compl_compl, compl_compl, inf_comm]
  · show (cls x ⊓ cls y)ᶜ = _
    rw [compl_inf]

theorem cls_neg_disj (x y : S) : cls (neg (disj x y)) = cls (neg x) ⊓ cls (neg y) :=
  (cls_eq_iff _ _).mpr (L093 x y)
theorem cls_vd_disj (x y : S) : cls (vd (disj x y)) = cls (vd x) ⊓ cls (vd y) :=
  (cls_eq_iff _ _).mpr (L092 x y)
theorem coord_disj (x y : S) :
    tc (disj x y) = tc x ⊔ tc y ∧ fc (disj x y) = (fc x ⊔ fc y) ⊓ (tc x ⊔ tc y)ᶜ := by
  constructor
  · show (cls (neg (disj x y)))ᶜ = _
    rw [cls_neg_disj, compl_inf]
  · have h1 : cls (neg (disj x y)) ⊔ cls (disj x y) = ⊤ := by
      rw [sup_comm]
      exact cls_sup_neg (disj x y)
    have h2 : cls (neg (disj x y)) ⊓ cls (disj x y)
        = cls (neg (disj x y)) ⊓ (cls x ⊓ cls y) := by
      have := cls_vd_disj x y
      calc cls (neg (disj x y)) ⊓ cls (disj x y)
          = cls (disj x y) ⊓ cls (neg (disj x y)) := inf_comm _ _
        _ = (cls x ⊓ cls (neg x)) ⊓ (cls y ⊓ cls (neg y)) := this
        _ = (cls x ⊓ cls y) ⊓ (cls (neg x) ⊓ cls (neg y)) := inf_inf_inf_comm _ _ _ _
        _ = (cls (neg x) ⊓ cls (neg y)) ⊓ (cls x ⊓ cls y) := inf_comm _ _
        _ = cls (neg (disj x y)) ⊓ (cls x ⊓ cls y) := by rw [cls_neg_disj]
    have := compl_eq_of h1 h2
    show (cls (disj x y))ᶜ = _
    rw [this, cls_neg_disj, compl_inf, compl_sup, compl_compl, compl_compl, inf_comm]

/-- The coordinate map `β`. -/
noncomputable def beta (x : S) : Pair (B S) := ⟨tc x, fc x, tc_inf_fc x⟩

theorem beta_neg (x : S) : beta (neg x) = (beta x).neg :=
  Pair.ext (tc_neg x) (fc_neg x)

theorem beta_conj (x y : S) : beta (conj x y) = (beta x).conj (beta y) :=
  Pair.ext (coord_conj x y).1 (coord_conj x y).2

theorem beta_disj (x y : S) : beta (disj x y) = (beta x).disj (beta y) :=
  Pair.ext (coord_disj x y).1 (coord_disj x y).2

theorem beta_cond (y x : S) : beta (cond y x) = (beta y).cond (beta x) :=
  Pair.ext (coord_cond y x).1 (coord_cond y x).2

theorem beta_zero : beta (zero : S) = Pair.zero :=
  Pair.ext coord_zero.1 coord_zero.2

theorem beta_one : beta (one : S) = Pair.one :=
  Pair.ext coord_one.1 coord_one.2

/-- Part (c): `Q` is the trivalent ratio; the condition acts through its
non-falsity region. -/
theorem Q_eq (x z : S) :
    Q x z = (muM S).rho (beta x).t (beta x).f ((beta z).f)ᶜ := by
  rw [Q_eq_rho]
  show _ = (muM S).rho (tc x) (fc x) ((cls z)ᶜ)ᶜ
  rw [compl_compl]

theorem beta_conj_one (a : S) : beta (conj a one) = ⟨cls a, (cls a)ᶜ, inf_compl_eq_bot⟩ := by
  rw [beta_conj, beta_one]
  apply Pair.ext
  · show (tc a ⊔ ⊤) ⊓ (fc a ⊔ ⊥)ᶜ = cls a
    rw [sup_top_eq, sup_bot_eq, top_inf_eq, compl_compl]
  · show fc a ⊔ ⊥ = (cls a)ᶜ
    rw [sup_bot_eq]

theorem beta_surj : Function.Surjective (beta : S → Pair (B S)) := by
  rintro ⟨u, v, h⟩
  obtain ⟨a, rfl⟩ := cls_surj u
  obtain ⟨b, rfl⟩ := cls_surj v
  refine ⟨cond (disj (conj a one) (conj b one)) (conj a one), ?_⟩
  rw [beta_cond, beta_disj, beta_conj_one, beta_conj_one]
  have e : ((cls a)ᶜ ⊔ (cls b)ᶜ) ⊓ (cls a ⊔ cls b)ᶜ = (cls a ⊔ cls b)ᶜ :=
    inf_eq_right.mpr (by rw [compl_sup]; exact le_trans inf_le_left le_sup_left)
  apply Pair.ext
  · show (((cls a)ᶜ ⊔ (cls b)ᶜ) ⊓ (cls a ⊔ cls b)ᶜ)ᶜ ⊓ cls a = cls a
    rw [e, compl_compl]
    exact inf_eq_right.mpr le_sup_left
  · show (((cls a)ᶜ ⊔ (cls b)ᶜ) ⊓ (cls a ⊔ cls b)ᶜ)ᶜ ⊓ (cls a)ᶜ = cls b
    rw [e, compl_compl, inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
    exact inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr h))

theorem kernel (x y : S) : beta x = beta y ↔ Both x y := by
  constructor
  · intro h
    have ht : tc x = tc y := congrArg Pair.t h
    have hf : fc x = fc y := congrArg Pair.f h
    exact both_of ((cls_eq_iff _ _).mp (compl_injective hf))
      ((cls_eq_iff _ _).mp (compl_injective ht))
  · intro h
    obtain ⟨a,b⟩ := profiles h
    exact Pair.ext (congrArg compl ((cls_eq_iff _ _).mpr b))
      (congrArg compl ((cls_eq_iff _ _).mpr a))
def bilateral (S : Type) [ERSP S] : Setoid S where
  r := Both
  iseqv := ⟨fun _ => (kernel _ _).mp rfl, fun h => (kernel _ _).mp ((kernel _ _).mpr h).symm,
    fun h k => (kernel _ _).mp (((kernel _ _).mpr h).trans ((kernel _ _).mpr k))⟩
noncomputable def quotientEquiv (S : Type) [ERSP S] :
    Quotient (bilateral S) ≃ Pair (B S) :=
  Equiv.ofBijective (Quotient.lift beta (fun a b h => (kernel a b).mpr h)) (by
    constructor
    · intro u v
      induction u,v using Quotient.inductionOn₂ with
      | _ x y => exact fun h => Quotient.sound ((kernel x y).mp h)
    · intro p
      obtain ⟨x,h⟩ := beta_surj p
      exact ⟨Quotient.mk _ x,h⟩)
theorem quotientEquiv_mk (x : S) : quotientEquiv S (Quotient.mk _ x) = beta x := rfl

theorem substQ {x y z w : S} (h : Both x y) (k : Both z w) : Q x z = Q y w :=
  (h z).1.trans (L087 (fun a => (k a).1) y)

#print axioms quotientEquiv
#print axioms Q_eq
#print axioms mu_unique

end Derivation
