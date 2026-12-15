import Std

/-!
A finite cutoff for Boolean combinations of integer difference comparisons.
The proof constructs a new pair of indices with the same truth values
for *all* permitted comparisons at once. No graph library is needed.
-/
namespace Ribbon

structure Line where
  a : Int
  b : Int

def Line.atK (w : Line) (k : Int) := w.a * k + w.b
def Line.small (w : Line) := -17 ≤ w.b ∧ w.b ≤ 17

/-- The sign of a line cannot change past the absolute constant bound. -/
theorem signStable {a b k t : Int} (bk : 0 < k) (bt : 0 < t)
    (hk : -k < b ∧ b < k) (ht : -t < b ∧ b < t)
    (source : 0 ≤ a * k + b) : 0 ≤ a * t + b := by
  by_cases h : a ≤ -1
  · have g := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ k by omega)
    rw [Int.neg_mul, Int.one_mul] at g
    omega
  by_cases e : a = 0
  · subst a
    simpa using source
  have g := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ t by omega)
  rw [Int.one_mul] at g
  omega

/-- Tightest admissible upper bound on a difference at k. -/
def Tight (k x : Int) (u : Line) : Prop :=
  u.small ∧ x ≤ u.atK k ∧
  ∀ v : Line, v.small → x ≤ v.atK k → u.atK k ≤ v.atK k

private theorem improve {k x : Int} (u : Line) (hu : u.small) (hx : x ≤ u.atK k) :
    ∃ w, Tight k x w := by
  by_cases best : ∀ v : Line, v.small → x ≤ v.atK k → u.atK k ≤ v.atK k
  · exact ⟨u, hu, hx, best⟩
  have next : ∃ v : Line, v.small ∧ x ≤ v.atK k ∧ v.atK k < u.atK k := by
    apply Classical.byContradiction; intro h
    apply best
    intro v hv hy
    apply Classical.byContradiction; intro hl
    exact h ⟨v, hv, hy, by omega⟩
  obtain ⟨v, hv, hy, _⟩ := next
  exact improve v hv hy
termination_by (u.atK k - x).toNat
decreasing_by omega

theorem tightExists (k x : Int) (hk : 64 ≤ k) : ∃ w, Tight k x w := by
  refine improve ⟨max 0 x, 0⟩ (by unfold Line.small; simp) ?_
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
    (show 0 ≤ max 0 x by omega)
  rw [Int.mul_one] at h
  simp only [Line.atK, Int.add_zero]
  omega

/-- Two-edge and three-edge cycle tests survive the change of parameter. -/
private theorem cycle2 {k t : Int} (hk : 64 ≤ k) (ht : 64 ≤ t)
    {u v : Line} (hu : u.small) (hv : v.small)
    (h : 0 ≤ u.atK k + v.atK k) : 0 ≤ u.atK t + v.atK t := by
  unfold Line.small at *
  unfold Line.atK at *
  have q := signStable (a := u.a + v.a) (b := u.b + v.b) (k := k) (t := t)
    (by omega) (by omega) (by omega) (by omega) (by rw [Int.add_mul]; omega)
  rw [Int.add_mul] at q
  omega

private theorem cycle3 {k t : Int} (hk : 64 ≤ k) (ht : 64 ≤ t)
    {u v w : Line} (hu : u.small) (hv : v.small) (hw : w.small)
    (h : 0 ≤ u.atK k + v.atK k + w.atK k) :
    0 ≤ u.atK t + v.atK t + w.atK t := by
  unfold Line.small at *
  unfold Line.atK at *
  have q := signStable (a := u.a + v.a + w.a) (b := u.b + v.b + w.b) (k := k) (t := t)
    (by omega) (by omega) (by omega) (by omega) (by rw [Int.add_mul, Int.add_mul]; omega)
  rw [Int.add_mul, Int.add_mul] at q
  omega

def Keeps (k t x y : Int) : Prop :=
  ∀ v : Line, v.small → x ≤ v.atK k → y ≤ v.atK t

private theorem keepsBound {k t x y : Int} (hk : 64 ≤ k) (ht : 64 ≤ t)
    {u : Line} (h : Tight k x u) (hy : y ≤ u.atK t) : Keeps k t x y := by
  intro v hv hx
  have cmp := h.2.2 v hv hx
  have hs := h.1
  unfold Line.small at hs hv
  unfold Line.atK at *
  have q := signStable (a := v.a + -u.a) (b := v.b - u.b) (k := k) (t := t)
    (by omega) (by omega) (by omega) (by omega) (by rw [Int.add_mul, Int.neg_mul]; omega)
  rw [Int.add_mul, Int.neg_mul] at q
  omega

private theorem realize (a b c d e f : Int)
    (ab : 0 ≤ a+b) (cd : 0 ≤ c+d) (ef : 0 ≤ e+f)
    (ceb : 0 ≤ c+e+b) (afd : 0 ≤ a+f+d) :
    ∃ x y : Int, x ≤ a ∧ -x ≤ b ∧ y ≤ c ∧ -y ≤ d ∧ x-y ≤ e ∧ y-x ≤ f := by
  exact ⟨min a (c+e), min c (a+f), by omega⟩

inductive Vertex | zero | i | j
def coord (x y : Int) : Vertex → Int
  | .zero => 0
  | .i => x
  | .j => y

/-- For every pair of indices at k we can transport all one-sided bounds to t. -/
theorem transport (k t x y : Int) (hk : 64 ≤ k) (ht : 64 ≤ t) :
    ∃ X Y : Int, ∀ p q : Vertex,
      Keeps k t (coord x y p - coord x y q) (coord X Y p - coord X Y q) := by
  obtain ⟨a, ha⟩ := tightExists k x hk
  obtain ⟨b, hb⟩ := tightExists k (-x) hk
  obtain ⟨c, hc⟩ := tightExists k y hk
  obtain ⟨d, hd⟩ := tightExists k (-y) hk
  obtain ⟨e, he⟩ := tightExists k (x-y) hk
  obtain ⟨f, hf⟩ := tightExists k (y-x) hk
  have ba := ha.2.1
  have bb := hb.2.1
  have bc := hc.2.1
  have bd := hd.2.1
  have be := he.2.1
  have bf := hf.2.1
  obtain ⟨X, Y, xa, xb, yc, yd, xe, yf⟩ := realize
    (a.atK t) (b.atK t) (c.atK t) (d.atK t) (e.atK t) (f.atK t)
    (cycle2 hk ht ha.1 hb.1 (by omega)) (cycle2 hk ht hc.1 hd.1 (by omega))
    (cycle2 hk ht he.1 hf.1 (by omega)) (cycle3 hk ht hc.1 he.1 hb.1 (by omega))
    (cycle3 hk ht ha.1 hf.1 hd.1 (by omega))
  have zz : Keeps k t 0 0 := by
    intro v hv h
    unfold Line.small at hv
    exact signStable (by omega) (by omega) (by omega) (by omega) h
  refine ⟨X, Y, ?_⟩
  intro p q
  cases p <;> cases q <;> simp only [coord, Int.sub_self, Int.zero_sub, Int.sub_zero]
  · exact zz
  · exact keepsBound hk ht hb xb
  · exact keepsBound hk ht hd yd
  · exact keepsBound hk ht ha xa
  · exact zz
  · exact keepsBound hk ht he xe
  · exact keepsBound hk ht hc yc
  · exact keepsBound hk ht hf yf
  · exact zz

/-- Strict negations use a constant of at most 17 instead of 16. -/
theorem preserveAtoms (k t x y : Int) (hk : 64 ≤ k) (ht : 64 ≤ t) :
    ∃ X Y : Int, ∀ (p q : Vertex) (a b : Int), -16 ≤ b → b ≤ 16 →
    (coord x y p - coord x y q ≤ a*k+b ↔ coord X Y p - coord X Y q ≤ a*t+b) := by
  obtain ⟨X,Y,h⟩ := transport k t x y hk ht
  refine ⟨X,Y,?_⟩
  intro p q a b lo hi
  constructor
  · exact h p q ⟨a,b⟩ (by unfold Line.small; dsimp; omega)
  · intro hle
    apply Classical.byContradiction; intro bad
    have h' := h q p ⟨-a,-b-1⟩ (by unfold Line.small; dsimp; omega)
    simp only [Line.atK, Int.neg_mul] at h'
    omega

/-- Finite Boolean combinations of the comparisons in Section 6. -/
inductive Test where
  | atom (p q : Vertex) (a b : Int) (lo : -16 ≤ b) (hi : b ≤ 16)
  | conj (f g : Test)
  | disj (f g : Test)
  | neg (f : Test)

def Test.holds (k x y : Int) : Test → Prop
  | .atom p q a b _ _ => coord x y p - coord x y q ≤ a*k+b
  | .conj f g => f.holds k x y ∧ g.holds k x y
  | .disj f g => f.holds k x y ∨ g.holds k x y
  | .neg f => ¬ f.holds k x y

theorem moveWitness (f : Test) (k t : Int) (hk : 64 ≤ k) (ht : 64 ≤ t)
    (hex : ∃ x y, f.holds k x y) : ∃ X Y, f.holds t X Y := by
  obtain ⟨x,y,h⟩ := hex
  obtain ⟨X,Y,hxy⟩ := preserveAtoms k t x y hk ht
  refine ⟨X,Y,?_⟩
  suffices iff : f.holds k x y ↔ f.holds t X Y from iff.mp h
  clear h
  induction f with
  | atom p q a b lo hi => exact hxy p q a b lo hi
  | conj _ _ u v => exact and_congr u v
  | disj _ _ u v => exact or_congr u v
  | neg _ u => exact not_congr u

/-- Lemma 4 of the paper. In particular one may take t = 64. -/
theorem differenceCutoff (f : Test) (k t : Int) (hk : 64 ≤ k) (ht : 64 ≤ t) :
    (∃ x y, f.holds k x y) ↔ (∃ X Y, f.holds t X Y) :=
  ⟨moveWitness f k t hk ht, moveWitness f t k ht hk⟩

#print axioms differenceCutoff
end Ribbon


namespace Ribbon
/-! Arithmetic used for the lower bound in Section 3. -/

/-- Relative order of two endpoints with slopes divisible by three.
Both bounds cover the projection onto the copy index as well. -/
theorem endpointOrder (a b c d k t : Int)
    (hb : -44 ≤ b ∧ b ≤ 44) (hd : -44 ≤ d ∧ d ≤ 44) (hk : 40 ≤ k) (ht : 40 ≤ t) :
    3*(a*k) + b ≤ 3*(c*k) + d ↔ 3*(a*t) + b ≤ 3*(c*t) + d := by
  suffices go : ∀ u v : Int, 40 ≤ u → 40 ≤ v →
      3*(a*u) + b ≤ 3*(c*u) + d → 3*(a*v) + b ≤ 3*(c*v) + d from
    ⟨go k t hk ht,go t k ht hk⟩
  intro u v hu hv h
  have g := signStable (a := c-a) (b := d-b) (k := 3*u) (t := 3*v)
    (by omega) (by omega) (by omega) (by omega)
  rw [Int.mul_left_comm, Int.sub_mul, Int.mul_left_comm (c-a) 3 v, Int.sub_mul] at g
  omega

/-- Once the Euler expression is quadratic, these three tests suffice. -/
theorem eulerQuadratic (a b c : Int) (v40 : a*40*40 + b*40 + c = 1)
    (v41 : a*41*41 + b*41 + c = 1) (v42 : a*42*42 + b*42 + c = 1) :
    ∀ k : Int, a*k*k + b*k + c = 1 := by
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  have hc : c = 1 := by omega
  intro k
  simp [ha,hb,hc]

#print axioms endpointOrder
#print axioms eulerQuadratic
end Ribbon
