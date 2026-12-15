import ERSP.Basic

/-! Section 3. Numerical derivations before either quotient. -/
namespace Derivation
open TriOps WeakNumerical WithC2 WithC23 ERSP
variable {S : Type}
section BeforeConnectives
variable [WeakNumerical S]
abbrev q (z x : S) := Q x z
abbrev n (z x : S) := Nf x z
abbrev e (z : S) := n z (prime z)
abbrev o (S : Type) [WeakNumerical S] : S := conj (prime one) one
abbrev i (S : Type) [WeakNumerical S] : S := prime (o S)
abbrev sum (a b : S) := prime (conj (prime a) (prime b))
def Below (a b : S) := ∀ z, n z a ≤ n z b
def Same (a b : S) := ∀ z, n z a = n z b
def Both (a b : S) := ∀ z, q z a = q z b ∧ q z (neg a) = q z (neg b)
infix:60 " ⋏ " => TriOps.conj
infix:55 " ⊕ₛ " => sum
infix:50 " ≈ₙ " => Same
infix:50 " ⪯ₙ " => Below
infix:50 " ≈₂ " => Both

variable (x y z w a b c : S)
theorem L001 (h : q z zero = 0) : Tr zero z = 0 := by
  rw [← (T2 zero z (not_not.mpr h)).1, show Q zero z = 0 from h, zero_mul]
theorem L002 (h : q z zero = 0) : U zero z ≠ 1 :=
  fun hu => zero_ne_one (h.symm.trans ((T2 zero z (not_not.mpr h)).2 hu))
theorem L003 (h : q z zero = 0) : n z zero = U zero z ∧ U zero z ≠ 1 := by
  have ht := L001 z h
  unfold Tr at ht
  exact ⟨by unfold n; linarith [T1 zero z (not_not.mpr h)], L002 z h⟩
theorem L004 : n (one : S) zero ≠ 1 ∧ n (one : S) one = 1 := by
  obtain ⟨h,k⟩ := L003 (one : S) P1
  exact ⟨h.symm ▸ k, P2 _⟩
theorem L005 (h : Null z) : n z x = 1 := P6 _ _ h
theorem L006 (h : n z x ≠ 1) : e z = 0 := by
  have hz : ¬ Null z := fun hn => h (L005 x z hn)
  unfold e n
  linarith [P5 z z hz, P2 z]
theorem L007 (h : n z x ≠ 1) : n z (x ⋏ prime z) = 0 ∧ 0 ≤ n z x := by
  have hz : Nf (prime z) z = 0 := L006 x z h
  have he : Nf (x ⋏ prime z) z = 0 := by rw [P4, hz, mul_zero]
  exact ⟨he, he ▸ P3 x (prime z) z⟩
theorem L008 : 0 ≤ n z x := by
  by_cases h : n z x = 1
  · exact h.symm ▸ zero_le_one
  exact (L007 x z h).2
theorem L009 (h : ¬ Null z) : n z x = 1 - n z (prime x) ∧ n z x ≤ 1 := by
  have hb : 0 ≤ Nf (prime x) z := L008 _ _
  unfold n
  constructor <;> linarith [P5 x z h]
theorem L010 : 0 ≤ n z x ∧ n z x ≤ 1 := by
  refine ⟨L008 x z, ?_⟩
  by_cases h : Null z
  · exact (L005 x z h).le
  exact (L009 x z h).2
theorem L011 : n (x ⋏ y) x = 1 :=
  le_antisymm (L010 _ _).2 ((P2 (x ⋏ y)).symm.le.trans (P3 x y _))
theorem L012 : n z (x ⋏ x) = n z x := by
  rw [n, P4, show Nf x (x ⋏ z) = 1 from L011 x z, one_mul]
theorem L013 : n z (x ⋏ y) ≤ n z y := by
  rw [n, P4]
  exact mul_le_of_le_one_left (L008 y z) (L010 _ _).2
theorem L014 : n (x ⋏ y) y = 1 :=
  le_antisymm (L010 _ _).2 ((P2 (x ⋏ y)).symm.le.trans (L013 x y _))
theorem L015 : n (w ⋏ (x ⋏ y)) x = 1 :=
  le_antisymm (L010 _ _).2 ((L014 w (x ⋏ y)).symm.le.trans (P3 x y _))
theorem L016 : n (x ⋏ z) (x ⋏ y) = n (x ⋏ z) y := by
  rw [n, P4, show Nf x (y ⋏ (x ⋏ z)) = 1 from L015 x z y, one_mul]
theorem L017 : n z ((x ⋏ y) ⋏ x) = n z (y ⋏ x) := by
  exact (P4 _ _ _).trans ((congrArg (· * n z x) (L016 x y z)).trans (P4 y x z).symm)
theorem L018 : n z (y ⋏ x) ≤ n z (x ⋏ y) := (L017 x y z).symm.le.trans (P3 _ _ _)
theorem L019 : n z (x ⋏ y) = n z (y ⋏ x) := le_antisymm (L018 y x z) (L018 x y z)
theorem L020 : n z (x ⋏ z) = n z x := by
  rw [L019, n, P4, show Nf z (x ⋏ z) = 1 from L014 x z, one_mul]

variable {a b c x y z w}
theorem Below.trans (h : a ⪯ₙ b) (k : b ⪯ₙ c) : a ⪯ₙ c := fun z => (h z).trans (k z)
theorem Below.antisymm (h : a ⪯ₙ b) (k : b ⪯ₙ a) : a ≈ₙ b := fun z => le_antisymm (h z) (k z)
theorem Same.symm (h : a ≈ₙ b) : b ≈ₙ a := fun z => (h z).symm
theorem Same.trans (h : a ≈ₙ b) (k : b ≈ₙ c) : a ≈ₙ c := fun z => (h z).trans (k z)
theorem Same.le (h : a ≈ₙ b) : a ⪯ₙ b := fun z => (h z).le
theorem L021 (h : a ⪯ₙ b) (x z : S) : n (x ⋏ z) a ≤ n (x ⋏ z) b := h _
theorem L022 (h : a ⪯ₙ b) (x : S) : (a ⋏ x) ⪯ₙ (b ⋏ x) := by
  intro z
  unfold n
  rw [P4, P4 b]
  exact mul_le_mul_of_nonneg_right (L021 h x z) (L008 x z)
theorem L023 (h : a ⪯ₙ b) (x : S) : (x ⋏ a) ⪯ₙ (x ⋏ b) :=
  fun z => by rw [L019 x a, L019 x b]; exact L022 h x z
theorem L024 (h : a ⪯ₙ b) (k : a ⪯ₙ c) : a ⪯ₙ (b ⋏ c) :=
  fun z => (L012 a z).symm.le.trans ((L022 h a z).trans (L023 k b z))
theorem L025 (a b : S) : (a ⋏ b) ⪯ₙ a ∧ (a ⋏ b) ⪯ₙ b := ⟨P3 _ _, L013 _ _⟩
theorem reflN (a : S) : a ≈ₙ a := fun _ => rfl
theorem meetEq (h : a ⪯ₙ b) : (a ⋏ b) ≈ₙ a :=
  (L025 a b).1.antisymm (L024 (reflN a).le h)
theorem L026 (a b c : S) : ((a ⋏ b) ⋏ c) ⪯ₙ (a ⋏ (b ⋏ c)) := by
  obtain ⟨h,k⟩ := L025 (a ⋏ b) c
  exact L024 (h.trans (L025 a b).1) (L024 (h.trans (L025 a b).2) k)
theorem L027 (a b c : S) : (a ⋏ (b ⋏ c)) ⪯ₙ ((a ⋏ b) ⋏ c) := by
  obtain ⟨h,k⟩ := L025 a (b ⋏ c)
  exact L024 (L024 h (k.trans (L025 b c).1)) (k.trans (L025 b c).2)
theorem L028 (a b c : S) : ((a ⋏ b) ⋏ c) ≈ₙ (a ⋏ (b ⋏ c)) :=
  (L026 a b c).antisymm (L027 a b c)
theorem L029 (h : a ≈ₙ b) (x : S) : (a ⋏ x) ≈ₙ (b ⋏ x) :=
  (L022 h.le x).antisymm (L022 h.symm.le x)
theorem swap (a b : S) : (a ⋏ b) ≈ₙ (b ⋏ a) := L019 a b
theorem L030 (h : a ≈ₙ b) (k : x ≈ₙ y) : (a ⋏ x) ≈ₙ (b ⋏ y) :=
  (L029 h x).trans ((swap b x).trans ((L029 k b).trans (swap y b)))
theorem L031 (h : ¬ Null z) : e z = 0 := by
  unfold e n
  linarith [P5 z z h, P2 z]
theorem L032 (z : S) : e z = 1 ↔ Null z :=
  ⟨fun h hn => zero_ne_one ((L031 (z := z) (not_not.mpr hn)).symm.trans h), fun h => L005 _ _ h⟩
theorem L033 (a z : S) : n z a + n z (prime a) = 1 + e z := by
  by_cases h : Null z
  · rw [L005 _ _ h, L005 _ _ h, (L032 z).mpr h]
  rw [L031 h, add_zero]; exact P5 a z h
theorem L034 (h : a ≈ₙ b) : prime a ≈ₙ prime b :=
  fun z => by linarith [L033 a z, L033 b z, h z]
theorem L035 (a : S) : prime (prime a) ≈ₙ a :=
  fun z => by linarith [L033 a z, L033 (prime a) z]
theorem L036 (h : a ⪯ₙ b) : prime b ⪯ₙ prime a :=
  fun z => by linarith [L033 a z, L033 b z, h z]
theorem prod (a b z : S) : n z (a ⋏ b) = n (b ⋏ z) a * n z b := P4 _ _ _
theorem L037 (a b z : S) : n z (a ⋏ b) + n z (prime a ⋏ b) = (1 + e (b ⋏ z)) * n z b := by
  rw [prod, prod (prime a), ← add_mul, L033]
theorem L038 (z b : S) : n z (prime z ⋏ b) = e z := by
  by_cases h : Null z
  · exact (L005 _ _ h).trans ((L032 z).mpr h).symm
  exact le_antisymm (P3 _ _ _) (by rw [L031 h]; exact L008 _ _)
theorem L039 (a b z : S) : n z (a ⋏ b) + n z (prime a ⋏ b) = n z b + e z := by
  rw [L037, ← L037 z, L038, L019 z b, L020]
theorem L040 (a z : S) : n z (prime a ⋏ a) = e z := by
  linarith [L039 a a z, L012 a z]
theorem L041 (a : S) : (prime a ⋏ a) ≈ₙ o S := fun z => (L040 a z).trans (L040 one z).symm
theorem no (z : S) : n z (o S) = e z := L040 one z
theorem L042 (z : S) : n z (i S) = 1 := by
  unfold i
  linarith [L033 (o S) z, no z]
theorem L043 (a z : S) : n z (a ⋏ i S) = n z a := by rw [L019, prod, L042, one_mul]
theorem L044 (a b z : S) : n z (a ⋏ prime b) = n z a - n z (a ⋏ b) + e z := by
  rw [L019 a (prime b), L019 a b]; linarith [L039 b a z]
theorem L045 (a b z : S) : n z (prime a ⋏ prime b) = 1 - n z a - n z b + n z (a ⋏ b) + e z := by
  rw [L044]; linarith [L033 a z, L039 a b z]
theorem L046 (a b z : S) : n z (a ⊕ₛ b) = n z a + n z b - n z (a ⋏ b) := by
  unfold sum
  linarith [L033 (prime a ⋏ prime b) z, L045 a b z]
theorem L047 (h : a ≈ₙ b) (x : S) : (a ⊕ₛ x) ≈ₙ (b ⊕ₛ x) := L034 (L029 (L034 h) _)
theorem L048 (a b : S) : (a ⊕ₛ b) ≈ₙ (b ⊕ₛ a) ∧ (a ⊕ₛ a) ≈ₙ a := by
  constructor
  · intro z; rw [L046, L046 b, L019, add_comm]
  · intro z; rw [L046, L012]; ring
theorem L049 (a b c : S) : ((a ⊕ₛ b) ⊕ₛ c) ≈ₙ (a ⊕ₛ (b ⊕ₛ c)) :=
  L034 ((L030 (L035 _) (reflN _)).trans ((L028 _ _ _).trans (L030 (reflN _) (L035 _).symm)))
theorem L050 (a b : S) : (a ⋏ (a ⊕ₛ b)) ≈ₙ a ∧ (a ⊕ₛ (a ⋏ b)) ≈ₙ a := by
  constructor
  · apply meetEq; intro z; rw [L046]; linarith [(L025 a b).2 z]
  · intro z; rw [L046, L019 a (a ⋏ b), meetEq (L025 a b).1 z]; ring
theorem L051 (a b c z : S) : n z ((a ⊕ₛ b) ⋏ c) =
    n z (a ⋏ c) + n z (b ⋏ c) - n z ((a ⋏ b) ⋏ c) := by
  rw [prod, L046, prod a c, prod b c, prod (a ⋏ b) c]; ring
theorem L052 (a b c : S) : ((a ⋏ c) ⋏ (b ⋏ c)) ≈ₙ ((a ⋏ b) ⋏ c) := by
  have h := L025 (a ⋏ c) (b ⋏ c)
  have k := L025 (a ⋏ b) c
  exact (L024 (L024 (h.1.trans (L025 a c).1) (h.2.trans (L025 b c).1))
    (h.1.trans (L025 a c).2)).antisymm
    (L024 (L024 (k.1.trans (L025 a b).1) k.2) (L024 (k.1.trans (L025 a b).2) k.2))
theorem L053 (a b c : S) : ((a ⊕ₛ b) ⋏ c) ≈ₙ ((a ⋏ c) ⊕ₛ (b ⋏ c)) :=
  fun z => by rw [L051, L046, L052 a b c z]
theorem L054 (a : S) : (a ⊕ₛ prime a) ≈ₙ i S ∧ o S ⪯ₙ a ∧ a ⪯ₙ i S := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [L046, L033, L019, L040, L042]; ring
  · by_cases h : Null z
    · rw [L005 _ _ h, L005 _ _ h]
    rw [no, L031 h]; exact L008 _ _
  · rw [L042]; exact (L010 a z).2
/-- (54'): the decomposition used in Popper's Boolean conclusion. -/
theorem decomposition (a b : S) : ((a ⋏ b) ⊕ₛ (a ⋏ prime b)) ≈ₙ a := by
  let m := (a ⋏ b) ⋏ (a ⋏ prime b)
  have hm : m ⪯ₙ (prime b ⋏ b) :=
    L024 ((L025 _ _).2.trans (L025 _ _).2) ((L025 _ _).1.trans (L025 _ _).2)
  have h : m ≈ₙ o S := (hm.trans (L041 b).le).antisymm (L054 m).2.1
  intro z
  rw [L046, h z, no, L044]
  ring

theorem L055 (z : S) : (o S ⋏ z) ≈ₙ o S := meetEq (L054 z).2.1
/-- A common calculation in (67) and (78). No cancellation is needed. -/
theorem testOrder (h : ∀ z, n (a ⋏ z) b = 1) : a ⪯ₙ b := by
  intro z
  calc
    n z a = n z (b ⋏ a) := by rw [prod, h, one_mul]
    _ ≤ n z b := P3 _ _ _

end BeforeConnectives
section WithRestriction
variable [WithC2 S] {a b c x y z w : S}

/-- C2 supplies the order of factors needed by (57). -/
theorem L056 (h : Null z) (c : S) : Null (z ⋏ c) := by
  unfold Null
  rw [← C2, P6 _ _ h]
  exact one_ne_zero

/-- In the product expansion of n_c(o ∧ z), the relevant condition is
z ∧ c. We do not transfer across z ∧ c ≃ c ∧ z. -/
theorem L057 (h : Null z) (c : S) : n c (o S) = n c z := by
  rw [← L055 z c, prod, L005 _ _ (L056 h c), one_mul]
theorem L058 (z : S) : Null z ↔ z ≈ₙ o S := by
  refine ⟨fun h c => (L057 h c).symm, fun h => (L032 _).mp ?_⟩
  exact (no z).symm.trans ((h z).symm.trans (P2 _))
theorem L059 (x z : S) : 0 ≤ U x z ∧ U x z ≤ n z x ∧ n z x ≤ 1 :=
  ⟨L008 _ _, P3 _ _ _, (L010 _ _).2⟩
theorem L060 (x : S) (h : ¬ Null z) : q z x * (1 - U x z) = n z x - U x z := by
  unfold q n
  rw [(T2 x z h).1, Tr]
  linarith [T1 x z h]
theorem L061 (x z : S) : q z x = 1 ↔ n z x = 1 := by
  by_cases h : Null z
  · exact iff_of_true (P6 x z h) (L005 x z h)
  have he := L060 x h
  constructor
  · intro hx; rw [hx] at he; linarith
  · intro hx
    by_cases hu : U x z = 1
    · exact (T2 x z h).2 hu
    rw [hx] at he
    exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hu)) (he.trans (one_mul _).symm)
theorem L062 (h : n z x = 0) : q z x = 0 := by
  have hz : ¬ Null z := fun hn => zero_ne_one (h.symm.trans (L005 x z hn))
  have hu : U x z = 0 := le_antisymm ((L059 x z).2.1.trans h.le) (L059 x z).1
  simpa [hu, h] using L060 x hz
theorem L063 (x z : S) : 0 ≤ q z x ∧ q z x ≤ 1 := by
  by_cases h : Null z
  · rw [show q z x = 1 from P6 _ _ h]; simp
  obtain ⟨_,ha,hb⟩ := L059 x z
  by_cases hu : U x z = 1
  · rw [show q z x = 1 from (T2 x z h).2 hu]; simp
  have hp := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) hu)
  constructor
  · apply le_of_mul_le_mul_right _ hp; rw [zero_mul, L060 x h]; linarith
  · apply le_of_mul_le_mul_right _ hp; rw [one_mul, L060 x h]; linarith
theorem L064 (a b : S) : n (a ⋏ prime b) a = 1 ∧ n (a ⋏ prime b) (prime b) = 1 :=
  ⟨L011 _ _, L014 _ _⟩
theorem joint (h : n z b = 1) (k : n z (prime b) = 1) : z ≈ₙ o S :=
  (L058 z).mp ((L032 z).mp (by linarith [L033 b z]))
theorem L065 (h : a ⪯ₙ b) : (a ⋏ prime b) ≈ₙ o S :=
  joint (le_antisymm (L010 _ _).2 ((L064 a b).1.symm.le.trans (h _))) (L064 a b).2
theorem L066 (h : (a ⋏ prime b) ≈ₙ o S) : a ⪯ₙ b := by
  intro z
  have he := h z
  rw [L044, no] at he
  linarith [L013 a b z]
theorem L067 (a b : S) : a ⪯ₙ b ↔ ∀ z, n z a = 1 → n z b = 1 :=
  ⟨fun h z k => le_antisymm (L010 _ _).2 (k.symm.le.trans (h z)),
   fun h => testOrder fun z => h _ (L011 a z)⟩
theorem cert (h : ∀ z, n z a = 1 ↔ n z b = 1) : a ≈ₙ b :=
  ((L067 a b).mpr fun z => (h z).mp).antisymm ((L067 b a).mpr fun z => (h z).mpr)
theorem L068 (h : ∀ z, q z a = q z b) : a ≈ₙ b :=
  cert fun z => by rw [← L061, ← L061, h z]
theorem L069 (h : x ≈ₙ y) (k : neg x ≈ₙ neg y) (z : S) : q z x = q z y := by
  by_cases hz : Null z
  · exact (P6 _ _ hz).trans (P6 _ _ hz).symm
  have hu : U x z = U y z := L030 h k z
  by_cases he : U y z = 1
  · exact ((T2 x z hz).2 (hu.trans he)).trans ((T2 y z hz).2 he).symm
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm he))
  conv_lhs => rw [← hu, L060 x hz, h z, hu]
  exact (L060 y hz).symm

theorem L070 (z : S) : n z (z ⋏ one) = 1 := (L061 _ _).mp (P2 _)
theorem L071 : (one : S) ≈ₙ i S := by
  intro z; rw [L042]; exact le_antisymm (L010 _ _).2 ((L070 z).symm.le.trans (L013 _ _ _))
theorem L072 (y z : S) : q z (cond y zero) = q (z ⋏ y) zero := C2 _ _ _
theorem L073 (y z : S) : n z (cond y zero) = 1 ↔ (z ⋏ y) ≈ₙ o S := by
  rw [← L061, L072, ← L058]
  exact ⟨fun h => fun h0 => one_ne_zero (h.symm.trans h0), fun h => P6 _ _ h⟩
theorem L074 (y : S) : (cond y zero ⋏ y) ≈ₙ o S := (L073 _ _).mp (P2 _)
theorem L075 (y : S) : cond y zero ⪯ₙ prime y :=
  L066 ((L030 (reflN _) (L035 y)).trans (L074 y))
theorem L076 (h : a ⪯ₙ prime y) : (a ⋏ y) ≈ₙ o S :=
  (L030 (reflN a) (L035 y).symm).trans (L065 h)
theorem L077 (h : a ⪯ₙ prime y) : n a (cond y zero) = 1 := (L073 _ _).mpr (L076 h)
theorem L078 (y : S) : prime y ⪯ₙ cond y zero :=
  testOrder fun z => L077 (L025 (prime y) z).1
theorem L079 (y : S) : cond y zero ≈ₙ prime y := (L075 y).antisymm (L078 y)
theorem unitN (a : S) : (a ⋏ one) ≈ₙ a := (L030 (reflN a) L071).trans (L043 a)
/-- The false consequent yields the certainty test before regularity. -/
theorem L080 (x z : S) : n z x = 1 ↔ (prime x ⋏ z) ≈ₙ o S := by
  have hg : n z x = 1 ↔ n z (cond (prime x) zero) = 1 :=
    by rw [L079 (prime x) z, L035 x z]
  rw [hg, L073]
  exact ⟨fun h => (swap _ _).trans h, fun h => (swap _ _).trans h⟩
/-- (80'): in contrast with Popper's (E), certainty persists. -/
theorem persists (a b c : S) (h : n b a = 1) : n (b ⋏ c) a = 1 := by
  apply (L080 _ _).mpr
  have k := (L080 _ _).mp h
  exact (L028 _ _ _).symm.trans ((L029 k c).trans (L055 _))

theorem restr (x y z : S) :
    (prime x ⋏ (z ⋏ y)) ≈ₙ ((y ⋏ prime x) ⋏ z) :=
  (L030 (reflN _) (swap z y)).trans ((L028 _ _ _).symm.trans (L029 (swap _ _) _))
theorem L081 (x y z : S) : n z (cond y x) = 1 ↔ ((y ⋏ prime x) ⋏ z) ≈ₙ o S := by
  rw [← L061, q, C2, ← q, L061, L080]
  exact ⟨fun h => (restr _ _ _).symm.trans h, fun h => (restr _ _ _).trans h⟩
theorem testPrime (a z : S) : n z (prime a) = 1 ↔ (a ⋏ z) ≈ₙ o S := by
  rw [L080]
  exact ⟨fun h => (L029 (L035 a).symm z).trans h, fun h => (L029 (L035 a) z).trans h⟩
theorem L082 (x y : S) : cond y x ≈ₙ prime (y ⋏ prime x) :=
  cert fun z => (L081 x y z).trans (testPrime _ _).symm
end WithRestriction
section Substitution
variable [WithC23 S] {a b c x y z w : S}
theorem L083 (x y : S) : neg (cond y x) ≈ₙ prime (y ⋏ prime (neg x)) := by
  apply Same.trans _ (L082 (neg x) y)
  exact L068 (fun z => (C3 x y z).trans (C2 (neg x) y z).symm)
/-- P4 inserts the unit on the left. No use of the right unit for conditions. -/
theorem L084 (z x : S) : n (one ⋏ z) x = n z x := by
  have h := prod x one z
  rw [unitN x z, L071 z, L042, mul_one] at h
  exact h.symm

theorem L085 (z x : S) : q (one ⋏ z) x = q z x := by
  by_cases hz : Null z
  · have h := (L058 _).mpr ((swap _ _).trans ((unitN _).trans ((L058 _).mp hz)))
    exact (P6 _ _ h).trans (P6 _ _ hz).symm
  have hn : ¬Null (one ⋏ z) :=
    fun h => hz ((L058 _).mpr ((unitN z).symm.trans ((swap _ _).trans ((L058 _).mp h))))
  have hu : U x (one ⋏ z) = U x z := L084 _ _
  by_cases hv : U x z = 1
  · exact ((T2 x _ hn).2 (hu.trans hv)).trans ((T2 x _ hz).2 hv).symm
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hv))
  conv_lhs => rw [← hu, L060 _ hn, L084, hu]
  exact (L060 _ hz).symm

/-- Substitution in the condition is a consequence, not a postulate. -/
theorem L086 (a b : S) (h : ∀ z, Nf a z = Nf b z) (w : S) : Q w a = Q w b := by
  have s : a ≈ₙ b := h
  have r := (L082 w a).trans ((L034 (L029 s _)).trans (L082 w b).symm)
  have t := (L083 w a).trans ((L034 (L029 s _)).trans (L083 w b).symm)
  exact (L085 a w).symm.trans ((C2 w a one).symm.trans
    ((L069 r t one).trans ((C2 w b one).trans (L085 b w))))

theorem L087 (h : ∀ z, q z a = q z b) (w : S) : q a w = q b w :=
  L086 _ _ (L068 h) w

theorem L088 (y : S) : n one y = 0 ↔ y ≈ₙ o S := by
  constructor
  · intro h
    have e1 := L031 (z := (one : S)) (not_not.mpr P1)
    have hp : n one (prime y) = 1 := by linarith [L033 y one]
    exact (unitN y).symm.trans ((L029 (L035 y).symm _).trans ((L080 _ _).mp hp))
  · intro h; rw [h one, no, L031 (not_not.mpr P1)]

theorem L089 (x z : S) : n z x * n one z = n one (x ⋏ z) := by
  have h : n (z ⋏ one) x = n z x := L086 _ _ (unitN z) (x ⋏ one)
  rw [prod, h]
end Substitution

variable [ERSP S] {a b c x y z w : S}
theorem L090 (x : S) : neg (neg x) ≈ₙ x := C1 x
theorem L091 (x y : S) : vd (x ⋏ y) ≈ₙ (vd x ⋏ vd y) :=
  fun z => (C4 x y z).trans (prod _ _ _).symm
theorem L092 (x y : S) : vd (disj x y) ≈ₙ (vd x ⋏ vd y) :=
  fun z => (C6 x y z).trans (prod _ _ _).symm
theorem L093 (x y : S) : neg (disj x y) ≈ₙ (neg x ⋏ neg y) :=
  fun z => (C5 x y z).trans (prod _ _ _).symm
theorem L094 (x : S) : (x ⊕ₛ neg x) ≈ₙ i S := by
  intro z
  by_cases h : Null z
  · rw [L005 _ _ h, L005 _ _ h]
  rw [L046, L042]
  have he : n z x + n z (neg x) = 1 + n z (x ⋏ neg x) := T1 x z h
  linarith
/-- (94'): the two summands in (95) have null overlap. -/
theorem noOverlap (x : S) : (prime x ⋏ vd x) ≈ₙ o S :=
  ((L023 (L025 x (neg x)).1 (prime x)).trans (L041 x).le).antisymm
    (L054 _).2.1

theorem L095 (x : S) : neg x ≈ₙ (prime x ⊕ₛ vd x) := by
  intro z
  have hh := L094 x z
  rw [L046, L042] at hh
  have he := (noOverlap x z).trans (no z)
  unfold vd
  rw [L046, he]
  linarith [L033 x z]
theorem profiles (h : x ≈₂ y) : x ≈ₙ y ∧ neg x ≈ₙ neg y :=
  ⟨L068 fun z => (h z).1, L068 fun z => (h z).2⟩
theorem both_of (h : x ≈ₙ y) (k : neg x ≈ₙ neg y) : x ≈₂ y :=
  fun z => ⟨L069 h k z, L069 k ((L090 x).trans (h.trans (L090 y).symm)) z⟩
theorem L096 (x y : S) : x ≈₂ y ↔ x ≈ₙ y ∧ neg x ≈ₙ neg y :=
  ⟨profiles, fun h => both_of h.1 h.2⟩
theorem L097 (h : x ≈₂ y) : neg x ≈₂ neg y :=
  both_of (profiles h).2 ((L090 x).trans ((profiles h).1.trans (L090 y).symm))
theorem sumEq (h : a ≈ₙ b) (k : x ≈ₙ y) : (a ⊕ₛ x) ≈ₙ (b ⊕ₛ y) :=
  (L047 h _).trans ((L048 _ _).1.trans ((L047 k _).trans (L048 _ _).1))
theorem negEq (h : a ≈ₙ b) (k : vd a ≈ₙ vd b) : neg a ≈ₙ neg b :=
  (L095 a).trans ((sumEq (L034 h) k).trans (L095 b).symm)
theorem vdEq (h : x ≈₂ y) : vd x ≈ₙ vd y := L030 (profiles h).1 (profiles h).2
theorem vdNeg (u : S) : vd (neg u) ≈ₙ vd u :=
  (L030 (reflN _) (L090 u)).trans (swap _ _)
theorem L098 (h : x ≈₂ y) (k : a ≈₂ b) : (x ⋏ a) ≈₂ (y ⋏ b) := by
  have f := L030 (profiles h).1 (profiles k).1
  have v := (L091 x a).trans ((L030 (vdEq h) (vdEq k)).trans (L091 y b).symm)
  exact both_of f (negEq f v)
theorem L099 (h : x ≈₂ y) (k : a ≈₂ b) : disj x a ≈₂ disj y b := by
  have f := (L093 x a).trans ((L030 (profiles h).2 (profiles k).2).trans (L093 y b).symm)
  have v := (L092 x a).trans ((L030 (vdEq h) (vdEq k)).trans (L092 y b).symm)
  have nn := negEq f ((vdNeg _).trans (v.trans (vdNeg _).symm))
  exact both_of ((L090 _).symm.trans (nn.trans (L090 _))) f
theorem L100 (h : x ≈₂ y) (k : a ≈₂ b) : cond x a ≈₂ cond y b :=
  both_of ((L082 a x).trans ((L034 (L030 (profiles h).1 (L034 (profiles k).1))).trans (L082 b y).symm))
    ((L083 a x).trans ((L034 (L030 (profiles h).1 (L034 (profiles k).2))).trans (L083 b y).symm))

#print axioms L082
#print axioms L086
#print axioms L098
#print axioms L099
#print axioms L100

end Derivation
