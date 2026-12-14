/-
  BariczPonnusamy.lean
  Init-only Lean 4.36.0 formalization of the exact algebraic identities,
  polynomial positivity certificates, and structural lemmas in:
    Lluis Eriksson, "Complete Resolution of the Baricz-Ponnusamy Conjecture
    and Theorem 2 on Log-Convexity of I_nu(u) K_nu(u)"

  Zero external dependencies (Init-only), zero sorry/admit/native_decide,
  axioms strictly within {propext, Quot.sound}.
-/

namespace BariczPonnusamy

/-- Minimal linearly ordered commutative ring interface (captures R, Q, Z). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

section RingHelpers

variable {R : Type} [OrderedCommRing R]

local notation "zR" => OrderedCommRing.zero (R := R)
local notation "oR" => OrderedCommRing.one (R := R)
local infixl:65 " +ᵣ " => OrderedCommRing.add
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local infix:50 " ≤ᵣ " => OrderedCommRing.le
local infix:50 " <ᵣ " => OrderedCommRing.lt

def subR (a b : R) : R := a +ᵣ (-ᵣ b)
local infixl:65 " -ᵣ " => subR

theorem add_zero_r (a : R) : a +ᵣ zR = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem neg_add_r (a : R) : (-ᵣ a) +ᵣ a = zR := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_neg]

theorem add_mul_r (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.mul_add,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem mul_one_r (a : R) : a *ᵣ oR = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem mul_zero_r (a : R) : a *ᵣ zR = zR := by
  have h : a *ᵣ zR +ᵣ a *ᵣ zR = a *ᵣ zR := by
    rw [← OrderedCommRing.mul_add, OrderedCommRing.zero_add]
  have h2 : (a *ᵣ zR +ᵣ a *ᵣ zR) +ᵣ (-ᵣ (a *ᵣ zR)) = a *ᵣ zR +ᵣ (-ᵣ (a *ᵣ zR)) :=
    congrArg (fun x => x +ᵣ (-ᵣ (a *ᵣ zR))) h
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_neg, add_zero_r] at h2
  exact h2

theorem zero_mul_r (a : R) : zR *ᵣ a = zR := by
  rw [OrderedCommRing.mul_comm, mul_zero_r]

theorem neg_unique_r {a b : R} (h : a +ᵣ b = zR) : b = -ᵣ a := by
  calc b = zR +ᵣ b := (OrderedCommRing.zero_add b).symm
    _ = ((-ᵣ a) +ᵣ a) +ᵣ b := by rw [neg_add_r]
    _ = (-ᵣ a) +ᵣ (a +ᵣ b) := OrderedCommRing.add_assoc _ _ _
    _ = (-ᵣ a) +ᵣ zR := by rw [h]
    _ = -ᵣ a := add_zero_r _

theorem neg_neg_r (a : R) : -ᵣ (-ᵣ a) = a :=
  (neg_unique_r (neg_add_r a)).symm

theorem neg_add_distrib_r (a b : R) : -ᵣ (a +ᵣ b) = (-ᵣ a) +ᵣ (-ᵣ b) := by
  apply (neg_unique_r _).symm
  calc (a +ᵣ b) +ᵣ ((-ᵣ a) +ᵣ (-ᵣ b))
      = a +ᵣ (b +ᵣ ((-ᵣ a) +ᵣ (-ᵣ b))) := OrderedCommRing.add_assoc _ _ _
    _ = a +ᵣ (((-ᵣ a) +ᵣ (-ᵣ b)) +ᵣ b) := by rw [OrderedCommRing.add_comm b]
    _ = a +ᵣ ((-ᵣ a) +ᵣ ((-ᵣ b) +ᵣ b)) := by rw [OrderedCommRing.add_assoc]
    _ = a +ᵣ ((-ᵣ a) +ᵣ zR) := by rw [neg_add_r]
    _ = a +ᵣ (-ᵣ a) := by rw [add_zero_r]
    _ = zR := OrderedCommRing.add_neg a

theorem mul_neg_r (a b : R) : a *ᵣ (-ᵣ b) = -ᵣ (a *ᵣ b) := by
  apply neg_unique_r
  rw [← OrderedCommRing.mul_add, OrderedCommRing.add_neg, mul_zero_r]

theorem neg_mul_r (a b : R) : (-ᵣ a) *ᵣ b = -ᵣ (a *ᵣ b) := by
  rw [OrderedCommRing.mul_comm, mul_neg_r, OrderedCommRing.mul_comm]

theorem neg_mul_neg_r (a b : R) : (-ᵣ a) *ᵣ (-ᵣ b) = a *ᵣ b := by
  rw [neg_mul_r, mul_neg_r, neg_neg_r]

theorem le_of_lt_r {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt_r {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt_r {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.le_trans h1 (le_of_lt_r h2), ?_⟩
  intro hca
  exact not_le_of_lt_r h2 (OrderedCommRing.le_trans hca h1)

theorem lt_of_lt_of_le_r {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.le_trans (le_of_lt_r h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt_r h1 (OrderedCommRing.le_trans h2 hca)

theorem lt_trans_r {a b c : R} (h1 : a <ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c :=
  lt_of_lt_of_le_r h1 (le_of_lt_r h2)

theorem add_le_add_right_r {a b : R} (c : R) (h : a ≤ᵣ b) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left c h

theorem add_lt_add_left_r {a b : R} (c : R) (h : a <ᵣ b) : c +ᵣ a <ᵣ c +ᵣ b := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.add_le_add_left c (le_of_lt_r h), ?_⟩
  intro hle
  have hback := OrderedCommRing.add_le_add_left (-ᵣ c) hle
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      neg_add_r, OrderedCommRing.zero_add, OrderedCommRing.zero_add] at hback
  exact not_le_of_lt_r h hback

theorem add_lt_add_r {a b c d : R} (h1 : a <ᵣ b) (h2 : c <ᵣ d) : a +ᵣ c <ᵣ b +ᵣ d := by
  have h1' : a +ᵣ c <ᵣ b +ᵣ c := by
    rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
    exact add_lt_add_left_r c h1
  have h2' : b +ᵣ c <ᵣ b +ᵣ d := add_lt_add_left_r b h2
  exact lt_trans_r h1' h2'

theorem sub_pos_of_lt_r {a b : R} (h : a <ᵣ b) : zR <ᵣ b -ᵣ a := by
  have h1 := add_lt_add_left_r (-ᵣ a) h
  rw [neg_add_r, OrderedCommRing.add_comm (-ᵣ a) b] at h1
  exact h1

theorem lt_of_sub_pos_r {a b : R} (h : zR <ᵣ b -ᵣ a) : a <ᵣ b := by
  have h1 := add_lt_add_left_r a h
  rw [add_zero_r] at h1
  have hr : a +ᵣ (b -ᵣ a) = b := by
    unfold subR
    rw [OrderedCommRing.add_comm b (-ᵣ a), ← OrderedCommRing.add_assoc,
        OrderedCommRing.add_neg, OrderedCommRing.zero_add]
  rw [hr] at h1
  exact h1

theorem mul_lt_mul_of_pos_left_r {a b c : R} (hc : zR <ᵣ c) (hab : a <ᵣ b) :
    c *ᵣ a <ᵣ c *ᵣ b := by
  apply lt_of_sub_pos_r
  have hsub : c *ᵣ b -ᵣ c *ᵣ a = c *ᵣ (b -ᵣ a) := by
    unfold subR
    rw [OrderedCommRing.mul_add, mul_neg_r]
  rw [hsub]
  exact OrderedCommRing.mul_pos hc (sub_pos_of_lt_r hab)

theorem mul_lt_mul_of_pos_right_r {a b c : R} (hc : zR <ᵣ c) (hab : a <ᵣ b) :
    a *ᵣ c <ᵣ b *ᵣ c := by
  rw [OrderedCommRing.mul_comm a c, OrderedCommRing.mul_comm b c]
  exact mul_lt_mul_of_pos_left_r hc hab

theorem nonneg_of_neg_le_zero_r {a : R} (h : a ≤ᵣ zR) : zR ≤ᵣ -ᵣ a := by
  have h1 := OrderedCommRing.add_le_add_left (-ᵣ a) h
  rw [neg_add_r, add_zero_r] at h1
  exact h1

theorem pos_of_neg_lt_zero_r {a : R} (h : a <ᵣ zR) : zR <ᵣ -ᵣ a := by
  have h1 := add_lt_add_left_r (-ᵣ a) h
  rw [neg_add_r, add_zero_r] at h1
  exact h1

/--
  Theorem 2 (Structural Refutation Criterion on (-1, infinity)):
  If 0 < P_1 < P_0 and P_{-1} = P_1, then BOTH log-convexity (P_{-1} P_1 < P_0^2)
  and ordinary convexity (P_{-1} + P_1 < P_0 + P_0) fail strictly at the midpoint.
-/
theorem midpoint_refutation_criterion
    {P_m1 P_0 P_1 : R}
    (h_sym : P_m1 = P_1)
    (h_pos : zR <ᵣ P_1)
    (h_lt : P_1 <ᵣ P_0) :
    (P_m1 *ᵣ P_1 <ᵣ P_0 *ᵣ P_0) ∧ (P_m1 +ᵣ P_1 <ᵣ P_0 +ᵣ P_0) := by
  rw [h_sym]
  have h_p0_pos : zR <ᵣ P_0 := lt_trans_r h_pos h_lt
  have h_mul1 : P_1 *ᵣ P_1 <ᵣ P_1 *ᵣ P_0 := mul_lt_mul_of_pos_left_r h_pos h_lt
  have h_mul2 : P_1 *ᵣ P_0 <ᵣ P_0 *ᵣ P_0 := mul_lt_mul_of_pos_right_r h_p0_pos h_lt
  exact ⟨lt_trans_r h_mul1 h_mul2, add_lt_add_r h_lt h_lt⟩

end RingHelpers

/-- Exact unweighted recurrence identity (cleared form):
    From (h5) 2*nu*dP = u*(Pp - Pm) and
         (h6) 2*nu*d2P = 4*nu*P0 - (2*nu - 1)*Pm - (2*nu + 1)*Pp,
    we obtain 2*nu*(u*d2P + dP) = 2*nu*u*(2*P0 - Pm - Pp). -/
theorem unweighted_recurrence_identity
    (nu u Pm P0 Pp dP d2P : Int)
    (h5 : 2 * nu * dP = u * (Pp - Pm))
    (h6 : 2 * nu * d2P = 4 * nu * P0 - (2 * nu - 1) * Pm - (2 * nu + 1) * Pp) :
    2 * nu * (u * d2P + dP) = 2 * nu * u * (2 * P0 - Pm - Pp) := by
  have lhs_eq : 2 * nu * (u * d2P + dP) = u * (2 * nu * d2P) + 2 * nu * dP := by
    rw [Int.mul_add]
    have h1 : 2 * nu * (u * d2P) = u * (2 * nu * d2P) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * nu) u, Int.mul_assoc]
    rw [h1]
  rw [lhs_eq, h5, h6]
  rw [← Int.mul_add]
  have hd : 2 * nu * u * (2 * P0 - Pm - Pp) = u * (2 * nu * (2 * P0 - Pm - Pp)) := by
    rw [Int.mul_comm (2 * nu) u, Int.mul_assoc]
  rw [hd]
  apply congrArg (fun t => u * t)
  have ha : (2 * nu - 1) * Pm = 2 * nu * Pm - Pm := by
    rw [Int.sub_mul, Int.one_mul]
  have hb : (2 * nu + 1) * Pp = 2 * nu * Pp + Pp := by
    rw [Int.add_mul, Int.one_mul]
  have hc : 2 * nu * (2 * P0 - Pm - Pp) = 4 * nu * P0 - 2 * nu * Pm - 2 * nu * Pp := by
    rw [Int.mul_sub, Int.mul_sub]
    have h4 : 2 * nu * (2 * P0) = 4 * nu * P0 := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * nu) 2, ← Int.mul_assoc]
      have : 2 * 2 = (4 : Int) := rfl
      rw [this]
    rw [h4]
  rw [ha, hb, hc]
  omega

/-- Exact sharp weighted recurrence identity (Theorem 1):
    From (h5) and (h6),
    2*nu*(u*d2P + 2*dP) = u*(4*nu*P0 - (2*nu + 1)*Pm - (2*nu - 1)*Pp). -/
theorem sharp_weighted_recurrence_identity
    (nu u Pm P0 Pp dP d2P : Int)
    (h5 : 2 * nu * dP = u * (Pp - Pm))
    (h6 : 2 * nu * d2P = 4 * nu * P0 - (2 * nu - 1) * Pm - (2 * nu + 1) * Pp) :
    2 * nu * (u * d2P + 2 * dP) = u * (4 * nu * P0 - (2 * nu + 1) * Pm - (2 * nu - 1) * Pp) := by
  have lhs_eq : 2 * nu * (u * d2P + 2 * dP) = u * (2 * nu * d2P) + 2 * (2 * nu * dP) := by
    rw [Int.mul_add]
    have h1 : 2 * nu * (u * d2P) = u * (2 * nu * d2P) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * nu) u, Int.mul_assoc]
    have h2 : 2 * nu * (2 * dP) = 2 * (2 * nu * dP) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * nu) 2, Int.mul_assoc]
    rw [h1, h2]
  rw [lhs_eq, h5, h6]
  have h3 : 2 * (u * (Pp - Pm)) = u * (2 * (Pp - Pm)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 u, Int.mul_assoc]
  rw [h3, ← Int.mul_add]
  apply congrArg (fun t => u * t)
  have ha : (2 * nu - 1) * Pm = 2 * nu * Pm - Pm := by rw [Int.sub_mul, Int.one_mul]
  have hb : (2 * nu + 1) * Pp = 2 * nu * Pp + Pp := by rw [Int.add_mul, Int.one_mul]
  have hc : (2 * nu + 1) * Pm = 2 * nu * Pm + Pm := by rw [Int.add_mul, Int.one_mul]
  have hd : (2 * nu - 1) * Pp = 2 * nu * Pp - Pp := by rw [Int.sub_mul, Int.one_mul]
  rw [ha, hb, hc, hd]
  omega

/-- Hartman concavity implication for the sharp weighted inequality (Theorem 1):
    If nu > 0, u > 0, and (u*P)'' = u*d2P + 2*dP <= 0, then
    (2*nu + 1)*Pm + (2*nu - 1)*Pp >= 4*nu*P0 (and strict if (u*P)'' < 0). -/
theorem hartman_weighted_consequence
    (nu u Pm P0 Pp dP d2P : Int)
    (hnu : 0 < nu) (hu : 0 < u)
    (h5 : 2 * nu * dP = u * (Pp - Pm))
    (h6 : 2 * nu * d2P = 4 * nu * P0 - (2 * nu - 1) * Pm - (2 * nu + 1) * Pp)
    (h_hartman : u * d2P + 2 * dP < 0) :
    4 * nu * P0 < (2 * nu + 1) * Pm + (2 * nu - 1) * Pp := by
  have hid := sharp_weighted_recurrence_identity nu u Pm P0 Pp dP d2P h5 h6
  have h2nu : 0 < 2 * nu := by omega
  have hneg : 2 * nu * (u * d2P + 2 * dP) < 0 := by
    have hpos : 0 < 2 * nu * (-(u * d2P + 2 * dP)) :=
      Int.mul_pos h2nu (by omega)
    rw [Int.mul_neg] at hpos
    omega
  rw [hid] at hneg
  -- u * (4*nu*P0 - (2*nu+1)*Pm - (2*nu-1)*Pp) < 0 with u > 0
  by_cases hge : 4 * nu * P0 - (2 * nu + 1) * Pm - (2 * nu - 1) * Pp ≥ 0
  · have hnn : 0 ≤ u * (4 * nu * P0 - (2 * nu + 1) * Pm - (2 * nu - 1) * Pp) :=
      Int.mul_nonneg (by omega) hge
    omega
  · omega

/--
  Theorem 1 (Exact rational proof of e^2 > 7 for the nu = 1/2, u = 1 counterexample):
  Degree-5 Taylor partial sum of e^2 cleared by 15:
  15 * (1 + 2 + 2 + 4/3 + 2/3 + 4/15) = 15 + 30 + 30 + 20 + 10 + 4 = 109 > 105 = 15 * 7.
-/
theorem taylor_e2_gt_7_cleared :
    15 * 1 + 15 * 2 + 15 * 2 + 5 * 4 + 5 * 2 + 4 > 15 * 7 := by
  decide

/--
  Stage 3 (Lemma A(A4) polynomial certificate):
  With Q(S) = 3 * P(S) = 588*S^3 + 110*S^2 - 12*S + 24,
  for every S >= 0:
    (1) Q(S) > 0,
    (2) (1 + S) * Q(S)^2 - 576 = 4 * S^2 * (86436*S^5 + 118776*S^4 + 31837*S^3 + 5893*S^2 + 7752*S + 1212) >= 0.
-/
def Q_A4 (S : Int) : Int :=
  588 * S * S * S + 110 * S * S - 12 * S + 24

theorem lemma_A4_Q_pos (S : Int) (hS : 0 ≤ S) : 0 < Q_A4 S := by
  unfold Q_A4
  have h1 : 0 ≤ 588 * S * S * S := by
    have hS2 : 0 ≤ S * S := Int.mul_nonneg hS hS
    have hS3 : 0 ≤ S * S * S := Int.mul_nonneg hS2 hS
    have : 588 * S * S * S = 588 * (S * S * S) := by
      simp [Int.mul_assoc]
    rw [this]
    exact Int.mul_nonneg (by decide) hS3
  have h2 : 0 < 110 * S * S - 12 * S + 24 := by
    -- Multiply by 110: (110*S - 6)^2 + 2604 > 0
    have hsq : 0 ≤ (110 * S - 6) * (110 * S - 6) := by
      by_cases h : 0 ≤ 110 * S - 6
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ -(110 * S - 6) := by omega
        have := Int.mul_nonneg hn hn
        rw [Int.neg_mul_neg] at this
        exact this
    have hexp : 110 * (110 * S * S - 12 * S + 24) = (110 * S - 6) * (110 * S - 6) + 2604 := by
      have ha : (110 * S - 6) * (110 * S - 6) = 12100 * (S * S) - 1320 * S + 36 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : 110 * S * (110 * S) = 12100 * (S * S) := by
          calc 110 * S * (110 * S) = (110 * 110) * (S * S) := by
                rw [Int.mul_assoc, ← Int.mul_assoc S 110 S, Int.mul_comm S 110,
                    Int.mul_assoc 110 S S, ← Int.mul_assoc]
            _ = 12100 * (S * S) := rfl
        have t2 : 110 * S * 6 = 660 * S := by
          rw [Int.mul_comm (110 * S) 6, ← Int.mul_assoc]; rfl
        have t3 : 6 * (110 * S) = 660 * S := by
          rw [← Int.mul_assoc]; rfl
        rw [t1, t2, t3]
        omega
      have hb : 110 * (110 * S * S - 12 * S + 24) = 12100 * (S * S) - 1320 * S + 2640 := by
        rw [Int.mul_add, Int.mul_sub]
        have t1 : 110 * (110 * S * S) = 12100 * (S * S) := by
          calc 110 * (110 * S * S) = 110 * (110 * (S * S)) := by simp [Int.mul_assoc]
            _ = (110 * 110) * (S * S) := by rw [← Int.mul_assoc]
            _ = 12100 * (S * S) := rfl
        have t2 : 110 * (12 * S) = 1320 * S := by rw [← Int.mul_assoc]; rfl
        rw [t1, t2]
        omega
      rw [ha, hb]
      omega
    omega
  omega

/-- Helper: exact degree-7 polynomial expansion for Lemma A(A4) (1+S)*Q(S)^2 - 576. -/
theorem lemma_A4_poly_identity (S : Int) :
    (1 + S) * (Q_A4 S * Q_A4 S) - 576 =
    4 * (S * S) * (86436 * S * S * S * S * S + 118776 * S * S * S * S
      + 31837 * S * S * S + 5893 * S * S + 7752 * S + 1212) := by
  -- Use Horner representation to keep expansion short and transparent!
  -- Q_A4(S) = 24 + S*(-12 + S*(110 + S*588))
  -- Expand both sides explicitly in powers S^k (k = 0..7):
  let s2 := S * S
  let s3 := s2 * S
  let s4 := s3 * S
  let s5 := s4 * S
  let s6 := s5 * S
  let s7 := s6 * S
  have hQ : Q_A4 S = 588 * s3 + 110 * s2 - 12 * S + 24 := by
    unfold Q_A4; simp [s2, s3, Int.mul_assoc]
  -- Prove power multiplication rules:
  have p_s2 : S * S = s2 := rfl
  have p_s3 : s2 * S = s3 := rfl
  have p_s4 : s3 * S = s4 := rfl
  have p_s5 : s4 * S = s5 := rfl
  have p_s6 : s5 * S = s6 := rfl
  have p_s7 : s6 * S = s7 := rfl
  have p_22 : s2 * s2 = s4 := by simp [s2, s3, s4, Int.mul_assoc]
  have p_32 : s3 * s2 = s5 := by simp [s2, s3, s4, s5, Int.mul_assoc]
  have p_23 : s2 * s3 = s5 := by simp [s2, s3, s4, s5, Int.mul_assoc]
  have p_33 : s3 * s3 = s6 := by simp [s2, s3, s4, s5, s6, Int.mul_assoc]
  have p_24 : s2 * s4 = s6 := by simp [s2, s3, s4, s5, s6, Int.mul_assoc]
  have p_25 : s2 * s5 = s7 := by simp [s2, s3, s4, s5, s6, s7, Int.mul_assoc]
  have p_S2 : S * s2 = s3 := by rw [Int.mul_comm, p_s3]
  have p_S3 : S * s3 = s4 := by rw [Int.mul_comm, p_s4]
  have p_S4 : S * s4 = s5 := by rw [Int.mul_comm, p_s5]
  have p_S5 : S * s5 = s6 := by rw [Int.mul_comm, p_s6]
  have p_S6 : S * s6 = s7 := by rw [Int.mul_comm, p_s7]
  -- Step 1: Q_A4(S)^2 = 345744*s6 + 129360*s5 - 2012*s4 + 25584*s3 + 5424*s2 - 576*S + 576
  have hQ2 : Q_A4 S * Q_A4 S =
      345744 * s6 + 129360 * s5 - 2012 * s4 + 25584 * s3 + 5424 * s2 - 576 * S + 576 := by
    rw [hQ]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have c1 : (588 * s3) * (588 * s3) = 345744 * s6 := by
      calc (588 * s3) * (588 * s3) = (588 * 588) * (s3 * s3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s3 588 s3, Int.mul_comm s3 588,
                Int.mul_assoc 588 s3 s3, ← Int.mul_assoc]
        _ = 345744 * s6 := by rw [p_33]; rfl
    have c2 : (588 * s3) * (110 * s2) = 64680 * s5 := by
      calc (588 * s3) * (110 * s2) = (588 * 110) * (s3 * s2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s3 110 s2, Int.mul_comm s3 110,
                Int.mul_assoc 110 s3 s2, ← Int.mul_assoc]
        _ = 64680 * s5 := by rw [p_32]; rfl
    have c2' : (110 * s2) * (588 * s3) = 64680 * s5 := by
      rw [Int.mul_comm]; exact c2
    have c3 : (588 * s3) * (12 * S) = 7056 * s4 := by
      calc (588 * s3) * (12 * S) = (588 * 12) * (s3 * S) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s3 12 S, Int.mul_comm s3 12,
                Int.mul_assoc 12 s3 S, ← Int.mul_assoc]
        _ = 7056 * s4 := by rw [p_s4]; rfl
    have c3' : (12 * S) * (588 * s3) = 7056 * s4 := by rw [Int.mul_comm]; exact c3
    have c4 : (588 * s3) * 24 = 14112 * s3 := by
      rw [Int.mul_comm (588 * s3) 24, ← Int.mul_assoc]; rfl
    have c4' : 24 * (588 * s3) = 14112 * s3 := by rw [← Int.mul_assoc]; rfl
    have c5 : (110 * s2) * (110 * s2) = 12100 * s4 := by
      calc (110 * s2) * (110 * s2) = (110 * 110) * (s2 * s2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 110 s2, Int.mul_comm s2 110,
                Int.mul_assoc 110 s2 s2, ← Int.mul_assoc]
        _ = 12100 * s4 := by rw [p_22]; rfl
    have c6 : (110 * s2) * (12 * S) = 1320 * s3 := by
      calc (110 * s2) * (12 * S) = (110 * 12) * (s2 * S) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 12 S, Int.mul_comm s2 12,
                Int.mul_assoc 12 s2 S, ← Int.mul_assoc]
        _ = 1320 * s3 := by rw [p_s3]; rfl
    have c6' : (12 * S) * (110 * s2) = 1320 * s3 := by rw [Int.mul_comm]; exact c6
    have c7 : (110 * s2) * 24 = 2640 * s2 := by
      rw [Int.mul_comm (110 * s2) 24, ← Int.mul_assoc]; rfl
    have c7' : 24 * (110 * s2) = 2640 * s2 := by rw [← Int.mul_assoc]; rfl
    have c8 : (12 * S) * (12 * S) = 144 * s2 := by
      calc (12 * S) * (12 * S) = (12 * 12) * (S * S) := by
            rw [Int.mul_assoc, ← Int.mul_assoc S 12 S, Int.mul_comm S 12,
                Int.mul_assoc 12 S S, ← Int.mul_assoc]
        _ = 144 * s2 := by rw [p_s2]; rfl
    have c9 : (12 * S) * 24 = 288 * S := by
      rw [Int.mul_comm (12 * S) 24, ← Int.mul_assoc]; rfl
    have c9' : 24 * (12 * S) = 288 * S := by rw [← Int.mul_assoc]; rfl
    rw [c1, c2, c2', c3, c3', c4, c4', c5, c6, c6', c7, c7', c8, c9, c9']
    omega
  -- Step 2: Multiply by (1 + S) and subtract 576:
  rw [hQ2, Int.add_mul, Int.one_mul]
  have hS_Q2 : S * (345744 * s6 + 129360 * s5 - 2012 * s4 + 25584 * s3 + 5424 * s2 - 576 * S + 576) =
      345744 * s7 + 129360 * s6 - 2012 * s5 + 25584 * s4 + 5424 * s3 - 576 * s2 + 576 * S := by
    simp only [Int.mul_add, Int.mul_sub]
    have t1 : S * (345744 * s6) = 345744 * s7 := by
      rw [← Int.mul_assoc, Int.mul_comm S 345744, Int.mul_assoc, p_S6]
    have t2 : S * (129360 * s5) = 129360 * s6 := by
      rw [← Int.mul_assoc, Int.mul_comm S 129360, Int.mul_assoc, p_S5]
    have t3 : S * (2012 * s4) = 2012 * s5 := by
      rw [← Int.mul_assoc, Int.mul_comm S 2012, Int.mul_assoc, p_S4]
    have t4 : S * (25584 * s3) = 25584 * s4 := by
      rw [← Int.mul_assoc, Int.mul_comm S 25584, Int.mul_assoc, p_S3]
    have t5 : S * (5424 * s2) = 5424 * s3 := by
      rw [← Int.mul_assoc, Int.mul_comm S 5424, Int.mul_assoc, p_S2]
    have t6 : S * (576 * S) = 576 * s2 := by
      rw [← Int.mul_assoc, Int.mul_comm S 576, Int.mul_assoc, p_s2]
    have t7 : S * 576 = 576 * S := Int.mul_comm S 576
    rw [t1, t2, t3, t4, t5, t6, t7]
  have hRHS : 4 * (S * S) * (86436 * S * S * S * S * S + 118776 * S * S * S * S
      + 31837 * S * S * S + 5893 * S * S + 7752 * S + 1212) =
      345744 * s7 + 475104 * s6 + 127348 * s5 + 23572 * s4 + 31008 * s3 + 4848 * s2 := by
    have hinner : 86436 * S * S * S * S * S + 118776 * S * S * S * S
        + 31837 * S * S * S + 5893 * S * S + 7752 * S + 1212 =
        86436 * s5 + 118776 * s4 + 31837 * s3 + 5893 * s2 + 7752 * S + 1212 := by
      simp [s2, s3, s4, s5, Int.mul_assoc]
    rw [hinner, p_s2]
    simp only [Int.mul_add]
    have r1 : 4 * s2 * (86436 * s5) = 345744 * s7 := by
      calc 4 * s2 * (86436 * s5) = (4 * 86436) * (s2 * s5) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 86436 s5, Int.mul_comm s2 86436,
                Int.mul_assoc 86436 s2 s5, ← Int.mul_assoc]
        _ = 345744 * s7 := by rw [p_25]; rfl
    have r2 : 4 * s2 * (118776 * s4) = 475104 * s6 := by
      calc 4 * s2 * (118776 * s4) = (4 * 118776) * (s2 * s4) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 118776 s4, Int.mul_comm s2 118776,
                Int.mul_assoc 118776 s2 s4, ← Int.mul_assoc]
        _ = 475104 * s6 := by rw [p_24]; rfl
    have r3 : 4 * s2 * (31837 * s3) = 127348 * s5 := by
      calc 4 * s2 * (31837 * s3) = (4 * 31837) * (s2 * s3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 31837 s3, Int.mul_comm s2 31837,
                Int.mul_assoc 31837 s2 s3, ← Int.mul_assoc]
        _ = 127348 * s5 := by rw [p_23]; rfl
    have r4 : 4 * s2 * (5893 * s2) = 23572 * s4 := by
      calc 4 * s2 * (5893 * s2) = (4 * 5893) * (s2 * s2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 5893 s2, Int.mul_comm s2 5893,
                Int.mul_assoc 5893 s2 s2, ← Int.mul_assoc]
        _ = 23572 * s4 := by rw [p_22]; rfl
    have r5 : 4 * s2 * (7752 * S) = 31008 * s3 := by
      calc 4 * s2 * (7752 * S) = (4 * 7752) * (s2 * S) := by
            rw [Int.mul_assoc, ← Int.mul_assoc s2 7752 S, Int.mul_comm s2 7752,
                Int.mul_assoc 7752 s2 S, ← Int.mul_assoc]
        _ = 31008 * s3 := by rw [p_s3]; rfl
    have r6 : 4 * s2 * 1212 = 4848 * s2 := by
      rw [Int.mul_comm (4 * s2) 1212, ← Int.mul_assoc]; rfl
    rw [r1, r2, r3, r4, r5, r6]
  rw [hS_Q2, hRHS]
  omega

theorem lemma_A4_nonneg (S : Int) (hS : 0 ≤ S) :
    576 ≤ (1 + S) * (Q_A4 S * Q_A4 S) := by
  have hid := lemma_A4_poly_identity S
  have hS2 : 0 ≤ S * S := Int.mul_nonneg hS hS
  have hS3 : 0 ≤ S * S * S := Int.mul_nonneg hS2 hS
  have hS4 : 0 ≤ S * S * S * S := Int.mul_nonneg hS3 hS
  have hS5 : 0 ≤ S * S * S * S * S := Int.mul_nonneg hS4 hS
  have hfac : 0 ≤ 86436 * S * S * S * S * S + 118776 * S * S * S * S
      + 31837 * S * S * S + 5893 * S * S + 7752 * S + 1212 := by
    have t1 : 0 ≤ 86436 * S * S * S * S * S := by
      have : 86436 * S * S * S * S * S = 86436 * (S * S * S * S * S) := by simp [Int.mul_assoc]
      rw [this]; exact Int.mul_nonneg (by decide) hS5
    have t2 : 0 ≤ 118776 * S * S * S * S := by
      have : 118776 * S * S * S * S = 118776 * (S * S * S * S) := by simp [Int.mul_assoc]
      rw [this]; exact Int.mul_nonneg (by decide) hS4
    have t3 : 0 ≤ 31837 * S * S * S := by
      have : 31837 * S * S * S = 31837 * (S * S * S) := by simp [Int.mul_assoc]
      rw [this]; exact Int.mul_nonneg (by decide) hS3
    have t4 : 0 ≤ 5893 * S * S := by
      have : 5893 * S * S = 5893 * (S * S) := by simp [Int.mul_assoc]
      rw [this]; exact Int.mul_nonneg (by decide) hS2
    have t5 : 0 ≤ 7752 * S := Int.mul_nonneg (by decide) hS
    omega
  have hprod : 0 ≤ 4 * (S * S) * (86436 * S * S * S * S * S + 118776 * S * S * S * S
      + 31837 * S * S * S + 5893 * S * S + 7752 * S + 1212) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hS2) hfac
  omega

/--
  Stage 3 (All u >= 3 pure rational upper bound numerator negativity):
  N(u) = 3*u*(16*u^2 - 10*u + 15)*(40*u^3 + 5*u^2 + 15*u + 128)
       - 6*u^3*(8*u - 1)*(40*u^2 + 25*u - 8)
       + 2*(8*u - 1)*(40*u^3 + 5*u^2 + 15*u + 128)
  satisfies N(3 + v) = -(1920*v^5 + 25256*v^4 + 124401*v^3 + 277120*v^2 + 246163*v + 24316) < 0
  for every v >= 0.
-/
def N_large_u (u : Int) : Int :=
  3 * u * (16 * u * u - 10 * u + 15) * (40 * u * u * u + 5 * u * u + 15 * u + 128)
  - 6 * (u * u * u) * (8 * u - 1) * (40 * u * u + 25 * u - 8)
  + 2 * (8 * u - 1) * (40 * u * u * u + 5 * u * u + 15 * u + 128)

/-- Direct polynomial form of N_large_u(u) in u:
    N_large_u(u) = -1920*u^5 + 3544*u^4 + 5871*u^3 - 2935*u^2 + 7778*u - 256. -/
theorem N_large_u_expanded (u : Int) :
    N_large_u u = -1920 * u * u * u * u * u + 3544 * u * u * u * u
      + 5871 * u * u * u - 2935 * u * u + 7778 * u - 256 := by
  let u2 := u * u
  let u3 := u2 * u
  let u4 := u3 * u
  let u5 := u4 * u
  let u6 := u5 * u
  have p2 : u * u = u2 := rfl
  have p3 : u2 * u = u3 := rfl
  have p4 : u3 * u = u4 := rfl
  have p5 : u4 * u = u5 := rfl
  have p6 : u5 * u = u6 := rfl
  have pu2 : u * u2 = u3 := by rw [Int.mul_comm, p3]
  have pu3 : u * u3 = u4 := by rw [Int.mul_comm, p4]
  have pu4 : u * u4 = u5 := by rw [Int.mul_comm, p5]
  have p22 : u2 * u2 = u4 := by simp [u2, u3, u4, Int.mul_assoc]
  have p23 : u2 * u3 = u5 := by simp [u2, u3, u4, u5, Int.mul_assoc]
  have p32 : u3 * u2 = u5 := by simp [u2, u3, u4, u5, Int.mul_assoc]
  have p33 : u3 * u3 = u6 := by simp [u2, u3, u4, u5, u6, Int.mul_assoc]
  unfold N_large_u
  have hf1 : 3 * u * (16 * u * u - 10 * u + 15) = 48 * u3 - 30 * u2 + 45 * u := by
    have : 16 * u * u = 16 * u2 := by simp [u2, Int.mul_assoc]
    rw [this, Int.mul_add, Int.mul_sub]
    have a1 : 3 * u * (16 * u2) = 48 * u3 := by
      calc 3 * u * (16 * u2) = (3 * 16) * (u * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 16 u2, Int.mul_comm u 16,
                Int.mul_assoc 16 u u2, ← Int.mul_assoc]
        _ = 48 * u3 := by rw [pu2]; rfl
    have a2 : 3 * u * (10 * u) = 30 * u2 := by
      calc 3 * u * (10 * u) = (3 * 10) * (u * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 10 u, Int.mul_comm u 10,
                Int.mul_assoc 10 u u, ← Int.mul_assoc]
        _ = 30 * u2 := by rw [p2]; rfl
    have a3 : 3 * u * 15 = 45 * u := by rw [Int.mul_comm (3 * u) 15, ← Int.mul_assoc]; rfl
    rw [a1, a2, a3]
  have hden : 40 * u * u * u + 5 * u * u + 15 * u + 128 = 40 * u3 + 5 * u2 + 15 * u + 128 := by
    simp [u2, u3, Int.mul_assoc]
  have ht1 : (48 * u3 - 30 * u2 + 45 * u) * (40 * u3 + 5 * u2 + 15 * u + 128) =
      1920 * u6 - 960 * u5 + 2370 * u4 + 5919 * u3 - 3165 * u2 + 5760 * u := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
    have m1 : 48 * u3 * (40 * u3) = 1920 * u6 := by
      calc 48 * u3 * (40 * u3) = (48 * 40) * (u3 * u3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u3 40 u3, Int.mul_comm u3 40,
                Int.mul_assoc 40 u3 u3, ← Int.mul_assoc]
        _ = 1920 * u6 := by rw [p33]; rfl
    have m2 : 48 * u3 * (5 * u2) = 240 * u5 := by
      calc 48 * u3 * (5 * u2) = (48 * 5) * (u3 * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u3 5 u2, Int.mul_comm u3 5,
                Int.mul_assoc 5 u3 u2, ← Int.mul_assoc]
        _ = 240 * u5 := by rw [p32]; rfl
    have m3 : 48 * u3 * (15 * u) = 720 * u4 := by
      calc 48 * u3 * (15 * u) = (48 * 15) * (u3 * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u3 15 u, Int.mul_comm u3 15,
                Int.mul_assoc 15 u3 u, ← Int.mul_assoc]
        _ = 720 * u4 := by rw [p4]; rfl
    have m4 : 48 * u3 * 128 = 6144 * u3 := by rw [Int.mul_comm (48 * u3) 128, ← Int.mul_assoc]; rfl
    have m5 : 30 * u2 * (40 * u3) = 1200 * u5 := by
      calc 30 * u2 * (40 * u3) = (30 * 40) * (u2 * u3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u2 40 u3, Int.mul_comm u2 40,
                Int.mul_assoc 40 u2 u3, ← Int.mul_assoc]
        _ = 1200 * u5 := by rw [p23]; rfl
    have m6 : 30 * u2 * (5 * u2) = 150 * u4 := by
      calc 30 * u2 * (5 * u2) = (30 * 5) * (u2 * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u2 5 u2, Int.mul_comm u2 5,
                Int.mul_assoc 5 u2 u2, ← Int.mul_assoc]
        _ = 150 * u4 := by rw [p22]; rfl
    have m7 : 30 * u2 * (15 * u) = 450 * u3 := by
      calc 30 * u2 * (15 * u) = (30 * 15) * (u2 * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u2 15 u, Int.mul_comm u2 15,
                Int.mul_assoc 15 u2 u, ← Int.mul_assoc]
        _ = 450 * u3 := by rw [p3]; rfl
    have m8 : 30 * u2 * 128 = 3840 * u2 := by rw [Int.mul_comm (30 * u2) 128, ← Int.mul_assoc]; rfl
    have m9 : 45 * u * (40 * u3) = 1800 * u4 := by
      calc 45 * u * (40 * u3) = (45 * 40) * (u * u3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 40 u3, Int.mul_comm u 40,
                Int.mul_assoc 40 u u3, ← Int.mul_assoc]
        _ = 1800 * u4 := by rw [pu3]; rfl
    have m10 : 45 * u * (5 * u2) = 225 * u3 := by
      calc 45 * u * (5 * u2) = (45 * 5) * (u * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 5 u2, Int.mul_comm u 5,
                Int.mul_assoc 5 u u2, ← Int.mul_assoc]
        _ = 225 * u3 := by rw [pu2]; rfl
    have m11 : 45 * u * (15 * u) = 675 * u2 := by
      calc 45 * u * (15 * u) = (45 * 15) * (u * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 15 u, Int.mul_comm u 15,
                Int.mul_assoc 15 u u, ← Int.mul_assoc]
        _ = 675 * u2 := by rw [p2]; rfl
    have m12 : 45 * u * 128 = 5760 * u := by rw [Int.mul_comm (45 * u) 128, ← Int.mul_assoc]; rfl
    rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12]
    omega
  have ht2 : 6 * (u * u * u) * (8 * u - 1) * (40 * u * u + 25 * u - 8) =
      1920 * u6 + 960 * u5 - 534 * u4 + 48 * u3 := by
    have hf2 : 6 * (u * u * u) * (8 * u - 1) = 48 * u4 - 6 * u3 := by
      have : u * u * u = u3 := rfl
      rw [this, Int.mul_sub, Int.mul_one]
      have a1 : 6 * u3 * (8 * u) = 48 * u4 := by
        calc 6 * u3 * (8 * u) = (6 * 8) * (u3 * u) := by
              rw [Int.mul_assoc, ← Int.mul_assoc u3 8 u, Int.mul_comm u3 8,
                  Int.mul_assoc 8 u3 u, ← Int.mul_assoc]
          _ = 48 * u4 := by rw [p4]; rfl
      rw [a1]
    have hg2 : 40 * u * u + 25 * u - 8 = 40 * u2 + 25 * u - 8 := by simp [u2, Int.mul_assoc]
    rw [hf2, hg2]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have n1 : 48 * u4 * (40 * u2) = 1920 * u6 := by
      calc 48 * u4 * (40 * u2) = (48 * 40) * (u4 * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u4 40 u2, Int.mul_comm u4 40,
                Int.mul_assoc 40 u4 u2, ← Int.mul_assoc]
        _ = 1920 * u6 := by
            have : u4 * u2 = u6 := by simp [u2, u3, u4, u5, u6, Int.mul_assoc]
            rw [this]; rfl
    have n2 : 48 * u4 * (25 * u) = 1200 * u5 := by
      calc 48 * u4 * (25 * u) = (48 * 25) * (u4 * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u4 25 u, Int.mul_comm u4 25,
                Int.mul_assoc 25 u4 u, ← Int.mul_assoc]
        _ = 1200 * u5 := by rw [p5]; rfl
    have n3 : 48 * u4 * 8 = 384 * u4 := by rw [Int.mul_comm (48 * u4) 8, ← Int.mul_assoc]; rfl
    have n4 : 6 * u3 * (40 * u2) = 240 * u5 := by
      calc 6 * u3 * (40 * u2) = (6 * 40) * (u3 * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u3 40 u2, Int.mul_comm u3 40,
                Int.mul_assoc 40 u3 u2, ← Int.mul_assoc]
        _ = 240 * u5 := by rw [p32]; rfl
    have n5 : 6 * u3 * (25 * u) = 150 * u4 := by
      calc 6 * u3 * (25 * u) = (6 * 25) * (u3 * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u3 25 u, Int.mul_comm u3 25,
                Int.mul_assoc 25 u3 u, ← Int.mul_assoc]
        _ = 150 * u4 := by rw [p4]; rfl
    have n6 : 6 * u3 * 8 = 48 * u3 := by rw [Int.mul_comm (6 * u3) 8, ← Int.mul_assoc]; rfl
    rw [n1, n2, n3, n4, n5, n6]
    omega
  have ht3 : 2 * (8 * u - 1) * (40 * u3 + 5 * u2 + 15 * u + 128) =
      640 * u4 + 0 * u3 + 230 * u2 + 2018 * u - 256 := by
    have hf3 : 2 * (8 * u - 1) = 16 * u - 2 := by
      rw [Int.mul_sub]; have : 2 * (8 * u) = 16 * u := by rw [← Int.mul_assoc]; rfl
      rw [this]; rfl
    rw [hf3]
    simp only [Int.sub_mul, Int.mul_add]
    have k1 : 16 * u * (40 * u3) = 640 * u4 := by
      calc 16 * u * (40 * u3) = (16 * 40) * (u * u3) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 40 u3, Int.mul_comm u 40,
                Int.mul_assoc 40 u u3, ← Int.mul_assoc]
        _ = 640 * u4 := by rw [pu3]; rfl
    have k2 : 16 * u * (5 * u2) = 80 * u3 := by
      calc 16 * u * (5 * u2) = (16 * 5) * (u * u2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 5 u2, Int.mul_comm u 5,
                Int.mul_assoc 5 u u2, ← Int.mul_assoc]
        _ = 80 * u3 := by rw [pu2]; rfl
    have k3 : 16 * u * (15 * u) = 240 * u2 := by
      calc 16 * u * (15 * u) = (16 * 15) * (u * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 15 u, Int.mul_comm u 15,
                Int.mul_assoc 15 u u, ← Int.mul_assoc]
        _ = 240 * u2 := by rw [p2]; rfl
    have k4 : 16 * u * 128 = 2048 * u := by rw [Int.mul_comm (16 * u) 128, ← Int.mul_assoc]; rfl
    have k5 : 2 * (40 * u3) = 80 * u3 := by rw [← Int.mul_assoc]; rfl
    have k6 : 2 * (5 * u2) = 10 * u2 := by rw [← Int.mul_assoc]; rfl
    have k7 : 2 * (15 * u) = 30 * u := by rw [← Int.mul_assoc]; rfl
    rw [k1, k2, k3, k4, k5, k6, k7]
    omega
  rw [hf1, hden, ht1, ht2, ht3]
  have hrhs : -1920 * u * u * u * u * u + 3544 * u * u * u * u
      + 5871 * u * u * u - 2935 * u * u + 7778 * u - 256 =
      -1920 * u5 + 3544 * u4 + 5871 * u3 - 2935 * u2 + 7778 * u - 256 := by
    simp [u2, u3, u4, u5, Int.mul_assoc]
  rw [hrhs]
  omega

/-- Shifted identity N_large_u(3 + v) = -(1920 v^5 + 25256 v^4 + 124401 v^3 + 277120 v^2 + 246163 v + 24316). -/
theorem N_large_u_shifted (v : Int) :
    N_large_u (3 + v) =
      -(1920 * v * v * v * v * v + 25256 * v * v * v * v
        + 124401 * v * v * v + 277120 * v * v + 246163 * v + 24316) := by
  rw [N_large_u_expanded]
  let v2 := v * v
  let v3 := v2 * v
  let v4 := v3 * v
  let v5 := v4 * v
  have p2 : v * v = v2 := rfl
  have p3 : v2 * v = v3 := rfl
  have p4 : v3 * v = v4 := rfl
  have p5 : v4 * v = v5 := rfl
  have h2 : (3 + v) * (3 + v) = v2 + 6 * v + 9 := by
    simp only [Int.add_mul, Int.mul_add, p2]; omega
  have h3 : (3 + v) * (3 + v) * (3 + v) = v3 + 9 * v2 + 27 * v + 27 := by
    rw [h2]; simp only [Int.add_mul, Int.mul_add, p3]
    have a1 : v2 * 3 = 3 * v2 := Int.mul_comm v2 3
    have a2 : 6 * v * 3 = 18 * v := by rw [Int.mul_comm (6 * v) 3, ← Int.mul_assoc]; rfl
    have a3 : 6 * v * v = 6 * v2 := by rw [Int.mul_assoc, p2]
    rw [a1, a2, a3]; omega
  have h4 : (3 + v) * (3 + v) * (3 + v) * (3 + v) = v4 + 12 * v3 + 54 * v2 + 108 * v + 81 := by
    rw [h3]; simp only [Int.add_mul, Int.mul_add, p4]
    have a1 : v3 * 3 = 3 * v3 := Int.mul_comm v3 3
    have a2 : 9 * v2 * 3 = 27 * v2 := by rw [Int.mul_comm (9 * v2) 3, ← Int.mul_assoc]; rfl
    have a3 : 9 * v2 * v = 9 * v3 := by rw [Int.mul_assoc, p3]
    have a4 : 27 * v * 3 = 81 * v := by rw [Int.mul_comm (27 * v) 3, ← Int.mul_assoc]; rfl
    have a5 : 27 * v * v = 27 * v2 := by rw [Int.mul_assoc, p2]
    rw [a1, a2, a3, a4, a5]; omega
  have h5 : (3 + v) * (3 + v) * (3 + v) * (3 + v) * (3 + v) =
      v5 + 15 * v4 + 90 * v3 + 270 * v2 + 405 * v + 243 := by
    rw [h4]; simp only [Int.add_mul, Int.mul_add, p5]
    have a1 : v4 * 3 = 3 * v4 := Int.mul_comm v4 3
    have a2 : 12 * v3 * 3 = 36 * v3 := by rw [Int.mul_comm (12 * v3) 3, ← Int.mul_assoc]; rfl
    have a3 : 12 * v3 * v = 12 * v4 := by rw [Int.mul_assoc, p4]
    have a4 : 54 * v2 * 3 = 162 * v2 := by rw [Int.mul_comm (54 * v2) 3, ← Int.mul_assoc]; rfl
    have a5 : 54 * v2 * v = 54 * v3 := by rw [Int.mul_assoc, p3]
    have a6 : 108 * v * 3 = 324 * v := by rw [Int.mul_comm (108 * v) 3, ← Int.mul_assoc]; rfl
    have a7 : 108 * v * v = 108 * v2 := by rw [Int.mul_assoc, p2]
    rw [a1, a2, a3, a4, a5, a6, a7]; omega
  have s5 : -1920 * (3 + v) * (3 + v) * (3 + v) * (3 + v) * (3 + v) =
      -1920 * ((3 + v) * (3 + v) * (3 + v) * (3 + v) * (3 + v)) := by simp [Int.mul_assoc]
  have s4 : 3544 * (3 + v) * (3 + v) * (3 + v) * (3 + v) =
      3544 * ((3 + v) * (3 + v) * (3 + v) * (3 + v)) := by simp [Int.mul_assoc]
  have s3 : 5871 * (3 + v) * (3 + v) * (3 + v) =
      5871 * ((3 + v) * (3 + v) * (3 + v)) := by simp [Int.mul_assoc]
  have s2 : 2935 * (3 + v) * (3 + v) = 2935 * ((3 + v) * (3 + v)) := by simp [Int.mul_assoc]
  rw [s5, s4, s3, s2, h5, h4, h3, h2]
  have hrhs : -(1920 * v * v * v * v * v + 25256 * v * v * v * v
      + 124401 * v * v * v + 277120 * v * v + 246163 * v + 24316) =
      -(1920 * v5 + 25256 * v4 + 124401 * v3 + 277120 * v2 + 246163 * v + 24316) := by
    simp [v2, v3, v4, v5, Int.mul_assoc]
  rw [hrhs]
  simp only [Int.mul_add, ← Int.mul_assoc]
  omega

/-- Stage 3 final theorem: N_large_u(u) < 0 for every integer (and hence real via positivity of
    shifted coefficients) u >= 3. -/
theorem N_large_u_neg (v : Int) (hv : 0 ≤ v) : N_large_u (3 + v) < 0 := by
  rw [N_large_u_shifted]
  have hv2 : 0 ≤ v * v := Int.mul_nonneg hv hv
  have hv3 : 0 ≤ v * v * v := Int.mul_nonneg hv2 hv
  have hv4 : 0 ≤ v * v * v * v := Int.mul_nonneg hv3 hv
  have hv5 : 0 ≤ v * v * v * v * v := Int.mul_nonneg hv4 hv
  have t5 : 0 ≤ 1920 * v * v * v * v * v := by
    have : 1920 * v * v * v * v * v = 1920 * (v * v * v * v * v) := by simp [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (by decide) hv5
  have t4 : 0 ≤ 25256 * v * v * v * v := by
    have : 25256 * v * v * v * v = 25256 * (v * v * v * v) := by simp [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (by decide) hv4
  have t3 : 0 ≤ 124401 * v * v * v := by
    have : 124401 * v * v * v = 124401 * (v * v * v) := by simp [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (by decide) hv3
  have t2 : 0 ≤ 277120 * v * v := by
    have : 277120 * v * v = 277120 * (v * v) := by simp [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (by decide) hv2
  have t1 : 0 ≤ 246163 * v := Int.mul_nonneg (by decide) hv
  omega

/--
  Theorem 4 (Kontorovich-Lebedev Spectral Variance Identity):
  For any moments e1 = E[Y], e2 = E[Y^2] with var = e2 - e1^2:
    2*(4*e2 - e1) - 4*e1^2 = 2*(4*var + e1*(2*e1 - 1)).
-/
theorem spectral_variance_identity (e1 e2 : Int) :
    2 * (4 * e2 - e1) - 4 * (e1 * e1) =
    2 * (4 * (e2 - e1 * e1) + e1 * (2 * e1 - 1)) := by
  have h1 : e1 * (2 * e1 - 1) = 2 * (e1 * e1) - e1 := by
    rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm e1 2, Int.mul_assoc]
  rw [h1]
  omega

/--
  Stage 4 (QUAD-IBP Exact Boundary Cancellation):
  Shifting all three moments by the common boundary term b cancels b^2 identically
  and replaces (m0 + m2 + 2*m1) by (m0 - 2*m1 + m2).
-/
theorem quad_ibp_boundary_cancellation (m0 m1 m2 b : Int) :
    (m0 - b) * (m2 - b) - (m1 - b) * (m1 - b) =
    (m0 * m2 - m1 * m1) - b * (m0 - 2 * m1 + m2) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have h1 : b * m2 = m2 * b := Int.mul_comm b m2
  have h2 : m0 * b = b * m0 := Int.mul_comm m0 b
  have h3 : m1 * b = b * m1 := Int.mul_comm m1 b
  have h4 : b * (2 * m1) = 2 * (b * m1) := by
    rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
  rw [h1, h2, h3, h4]
  omega

/--
  Stage 6 (Cauchy Derivative Tail Domination):
  For all D, m, n, i : Nat with D + 1 >= m and i < m:
    (D + 1 + n - i) * (m - i) <= (D + 1 - i) * (n + m - i).
  Dividing by (D + 1 - i)*(m - i) > 0 gives
    (D + 1 + n - i)/(D + 1 - i) <= (n + m - i)/(m - i),
  justifying the exact Cauchy remainder bound used in verify_zero_float.py.
-/
theorem cauchy_derivative_tail_ratio (D m n i : Nat) (hDm : m ≤ D + 1) (hi : i < m) :
    (D + 1 + n - i) * (m - i) ≤ (D + 1 - i) * (n + m - i) := by
  -- Set a = D + 1 - i >= m - i = b > 0; then LHS = (a + n)*b, RHS = a*(b + n),
  -- RHS - LHS = n*(a - b) >= 0!
  have ha : D + 1 + n - i = (D + 1 - i) + n := by omega
  have hb : n + m - i = (m - i) + n := by omega
  rw [ha, hb, Nat.add_mul, Nat.mul_add]
  have hle : m - i ≤ D + 1 - i := by omega
  have hmul : n * (m - i) ≤ n * (D + 1 - i) := Nat.mul_le_mul_left n hle
  have hcomm1 : (D + 1 - i) * (m - i) = (D + 1 - i) * (m - i) := rfl
  have hcomm2 : (D + 1 - i) * n = n * (D + 1 - i) := Nat.mul_comm _ _
  rw [hcomm2]
  omega

end BariczPonnusamy
