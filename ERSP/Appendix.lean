import ERSP.Independence
import ERSP.Powers

/-! Appendix A. Here a possible world can have weight zero. In particular,
the witness to non-entailment need not survive passage to the support. -/
namespace Appendix
open Independence
abbrev Value := Fin 3
abbrev F : Value := 0
abbrev V : Value := 1
abbrev T : Value := 2
def neg (x : Value) := 2 - x
def arrow (x y : Value) := if x = F then V else y

/-- Identify the three-element factor in Section 6 with precisely these tables. -/
theorem factor_tables : ∀ x y : Value,
    let a := Powers.three.symm x
    let b := Powers.three.symm y
    Powers.three Pair.zero = F ∧ Powers.three Pair.one = T ∧
    Powers.three a.neg = neg x ∧ Powers.three (a.conj b) = meet x y ∧
    Powers.three (a.disj b) = join x y ∧ Powers.three (a.cond b) = arrow x y := by
  decide +kernel

theorem distributivity :
    meet T (join V F) = F ∧ join (meet T V) (meet T F) = T ∧
    join F (meet V T) = T ∧ meet (join F V) (join F T) = F ∧
    meet V (join V F) = F ∧ F ≠ V ∧ F ≠ T ∧ arrow F T = V := by decide

theorem tables : ∀ x y : Value,
    (join x y = T ↔ x = T ∨ y = T) ∧
    (join x y ≠ V ↔ x ≠ V ∨ y ≠ V) ∧
    (meet x y = T ↔ (x = T ∨ y = T) ∧ x ≠ F ∧ y ≠ F) ∧
    (neg (meet x y) ≠ F ↔ meet x y ≠ T) := by decide

noncomputable section
open Classical
variable {W : Type}
structure Credence (W : Type) where
  c : Set W → ℝ
  nonneg : ∀ E, 0 ≤ c E
  norm : c Set.univ = 1
  add : ∀ E G, Disjoint E G → c (E ∪ G) = c E + c G

variable (m : Credence W)
def truth (a : W → Value) := {w | a w = T}
def domain (a : W → Value) := {w | a w ≠ V}
def active (c : W → Value) := {w | c w ≠ F}
def p (c a : W → Value) :=
  if m.c (active c ∩ domain a) = 0 then 1
  else m.c (active c ∩ truth a) / m.c (active c ∩ domain a)
def entails (c a : W → Value) := ∀ w, c w ≠ F → a w ≠ F

/-- Removing any null event, in particular a world of weight zero, has
no effect on either quantity used by the totalized ratio. -/
theorem remove_null (N : Set W) (hn : m.c N = 0) (E : Set W) : m.c (E \ N) = m.c E := by
  have split (A B : Set W) : m.c A = m.c (A ∩ B) + m.c (A \ B) := by
    have h := m.add (A ∩ B) (A \ B) (Set.disjoint_left.mpr fun _ h k => k.2 h.2)
    rwa [show (A ∩ B) ∪ (A \ B) = A by ext; simp] at h
  have h := split N E
  rw [Set.inter_comm] at h
  linarith [split E N, m.nonneg (E ∩ N), m.nonneg (N \ E)]

theorem discard (N : Set W) (hn : m.c N = 0) (c a : W → Value) :
    p m c a = if m.c ((active c ∩ domain a) \ N) = 0 then 1
      else m.c ((active c ∩ truth a) \ N) / m.c ((active c ∩ domain a) \ N) := by
  rw [remove_null m N hn, remove_null m N hn]
  rfl

theorem conditional (c a : W → Value) :
    p m c a = p m (fun _ => T) (fun w => arrow (c w) (a w)) := by
  have hd : active (fun _ => T) ∩ domain (fun w => arrow (c w) (a w)) =
      active c ∩ domain a := by
    ext w
    by_cases h : c w = F <;> simp [active,domain,arrow,h,T,F,V]
  have ht : active (fun _ => T) ∩ truth (fun w => arrow (c w) (a w)) =
      active c ∩ truth a := by
    ext w
    by_cases h : c w = F <;> simp [active,truth,arrow,h,T,F,V]
  unfold p
  rw [hd, ht]

theorem additivity (c a b : W → Value)
    (same : ∀ w, c w ≠ F → (a w ≠ V ↔ b w ≠ V))
    (apart : ∀ w, c w ≠ F → a w = T → b w ≠ T) :
    let d := m.c (active c ∩ domain a)
    let u := fun w => join (a w) (b w)
    (0 < d → p m c u = p m c a + p m c b) ∧
    (d = 0 → p m c u = 1 ∧ p m c a = 1 ∧ p m c b = 1) := by
  let u := fun w => join (a w) (b w)
  have hb : active c ∩ domain b = active c ∩ domain a := by
    ext w
    exact and_congr_right (fun h => (same w h).symm)
  have hu : active c ∩ domain u = active c ∩ domain a := by
    ext w
    apply and_congr_right
    intro h
    exact (tables (a w) (b w)).2.1.trans (by rw [← same w h, or_self]; rfl)
  have ht : active c ∩ truth u = (active c ∩ truth a) ∪ (active c ∩ truth b) := by
    ext w
    exact (and_congr_right fun _ => (tables (a w) (b w)).1).trans and_or_left
  have hd : Disjoint (active c ∩ truth a) (active c ∩ truth b) :=
    Set.disjoint_left.mpr fun w h k => apart w h.1 h.2 k.2
  dsimp only
  unfold p
  rw [hb, hu, ht, m.add _ _ hd]
  exact ⟨fun h => by simp [h.ne', add_div], fun h => by simp [h]⟩

theorem principle5 (c a b : W → Value)
    (same : ∀ w, c w ≠ F → (a w ≠ V ↔ b w ≠ V))
    (excl : entails c (fun w => neg (meet (a w) (b w))))
    (hp : 0 < m.c (active c ∩ domain a)) :
    p m c (fun w => join (a w) (b w)) = p m c a + p m c b ∧
    ¬ entails c (fun w => meet (a w) (b w)) ∧ 0 < m.c (active c) := by
  have hn (w : W) (h : c w ≠ F) := (tables _ _).2.2.2.mp (excl w h)
  have hall : ∀ x y : Value, (x ≠ V ↔ y ≠ V) → x ≠ V → meet x y ≠ T → meet x y = F :=
    by decide
  refine ⟨(additivity m c a b same ?_).1 hp, ?_, ?_⟩
  · intro w h ha hb
    apply hn w h
    rw [ha,hb]; rfl
  · have h0 : m.c ∅ = 0 := by
      have hs := m.add ∅ ∅ (by simp)
      rw [Set.union_empty] at hs
      linarith
    obtain ⟨w,hc,ha⟩ := Set.nonempty_iff_ne_empty.mpr (show active c ∩ domain a ≠ ∅ from
      fun e => hp.ne' (by rw [e,h0]))
    exact fun e => e w hc (hall _ _ (same w hc) ha (hn w hc))
  · have hs := m.add (active c ∩ domain a) (active c \ domain a)
      (Set.disjoint_left.mpr fun _ h k => k.2 h.2)
    have hu : (active c ∩ domain a) ∪ (active c \ domain a) = active c := by ext; simp
    rw [hu] at hs
    rw [hs]
    exact add_pos_of_pos_of_nonneg hp (m.nonneg _)

def atFalse : Credence Bool where
  c E := if false ∈ E then 1 else 0
  nonneg _ := by split <;> norm_num
  norm := if_pos (Set.mem_univ _)
  add E G h := by
    have hn : false ∈ E → false ∉ G := fun k => Set.disjoint_left.mp h k
    by_cases he : false ∈ E <;> by_cases hg : false ∈ G <;> simp_all

def H (w : Bool) := if w then T else F
def A (w : Bool) := arrow (H w) T
def B (w : Bool) := arrow (H w) F
def C (_ : Bool) := T

theorem counter5 :
    0 < atFalse.c (active C) ∧ p atFalse C C = 1 ∧
    (∀ w, C w ≠ F → (A w ≠ V ↔ B w ≠ V)) ∧
    entails C (fun w => neg (meet (A w) (B w))) ∧
    ¬ entails C (fun w => meet (A w) (B w)) ∧
    p atFalse C (fun w => join (A w) (B w)) = 1 ∧
    p atFalse C A + p atFalse C B = 2 ∧ (1 : ℝ) ≠ 2 := by
  refine ⟨?_, ?_, by decide, by unfold entails; decide, by unfold entails; decide, ?_, ?_, by norm_num⟩
  all_goals norm_num [show T ≠ F by decide, show T ≠ V by decide, p, atFalse, active, truth, domain, A, B, C, H, arrow, join, show F ≠ T by decide, show V ≠ T by decide]

/-- Under the premises of 2', only positive false mass gives probability zero. -/
theorem repair2 (a b : W → Value) (ha : ∀ w, a w ≠ F) (hb : ∀ w, neg (b w) ≠ F) :
    p m a b = 0 ↔ 0 < m.c {w | b w = F} := by
  have casesB : ∀ x : Value, neg x ≠ F → (x = F ∨ x = V) := by decide
  have hd : active a ∩ domain b = {w | b w = F} := by
    ext w
    rcases casesB (b w) (hb w) with h|h <;> simp [active,domain,ha,h,show V ≠ F by decide,show F ≠ V by decide]
  have ht : active a ∩ truth b = ∅ := by
    ext w
    rcases casesB (b w) (hb w) with h|h <;> simp [truth,h,show V ≠ T by decide,show F ≠ T by decide]
  have h0 : m.c ∅ = 0 := by
    have h := m.add ∅ ∅ (by simp)
    rw [Set.union_empty] at h
    linarith
  rw [p,hd,ht,h0,zero_div]
  split
  · rename_i h; simp [h]
  · rename_i h; exact iff_of_true rfl (lt_of_le_of_ne (m.nonneg _) (Ne.symm h))

theorem counter2 :
    (∀ w, C w ≠ F ∧ neg (arrow F T) ≠ F) ∧
    atFalse.c (active C) > 0 ∧ atFalse.c (active C ∩ domain (fun _ => arrow F T)) = 0 ∧
    p atFalse C (fun _ => arrow F T) = 1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  all_goals norm_num [p, atFalse, active, domain, C, arrow, show T ≠ F by decide]

theorem unilateral : (∀ c : Bool → Value, p atFalse c C = p atFalse c (fun _ => V)) ∧
    p atFalse C (fun _ => neg T) = 0 ∧ p atFalse C (fun _ => neg V) = 1 := by
  have h0 : T ≠ F := by decide
  have h1 : T ≠ V := by decide
  refine ⟨fun c => ?_, ?_, ?_⟩
  · by_cases h : c false = F <;> simp [p, atFalse, active, domain, truth, C, h1, h]
  all_goals norm_num [show neg T = F by decide, show neg V = V by decide,
    show F ≠ V by decide, show F ≠ T by decide, p, atFalse, active, domain, truth, C, h0]

end
end Appendix
