import Std
/-!
Section 4, expressed for arbitrary tile placements and cells. In the intended
instance tiles are grid motions, occ is the set of occupied cells and halo
is the exterior Chebyshev neighbourhood. All quantifiers in Certificate
range over the whole placement space, not over a chosen four-layer patch.
-/
namespace Ribbon
variable {Tile Cell : Type}

structure Board (Tile Cell : Type) where
  occ : Tile → Cell → Prop
  halo : Tile → Cell → Prop
  outside : ∀ x p, halo x p → ¬ occ x p
  boundary : ∀ x, ∃ p, halo x p
  symmetric : ∀ x y, (∀ p, occ x p → ¬ occ y p) →
    (∃ p, halo x p ∧ occ y p) → (∃ p, halo y p ∧ occ x p)

def Board.apart (B : Board Tile Cell) (x y : Tile) : Prop :=
  ∀ p, B.occ x p → ¬ B.occ y p

def Board.touch (B : Board Tile Cell) (x y : Tile) : Prop :=
  B.apart x y ∧ ∃ p, B.halo x p ∧ B.occ y p

theorem Board.flip {B : Board Tile Cell} {x y : Tile} (h : B.touch x y) : B.touch y x :=
  ⟨fun p hy hx => h.1 p hx hy, B.symmetric x y h.1 h.2⟩

/-- A necessary condition for five coronas. Holes in the final layer are
permitted. The patch could even contain extra tiles or be infinite. -/
structure Patch (B : Board Tile Cell) where
  mem : Tile → Prop
  layer : Tile → Nat
  center : Tile
  center_mem : mem center
  center_zero : layer center = 0
  disjoint : ∀ {x y}, mem x → mem y → x ≠ y → B.apart x y
  fill : ∀ {x p}, mem x → layer x < 5 → B.halo x p →
    ∃ z, mem z ∧ B.occ z p ∧ layer z ≤ layer x + 1

/-- Zero encodes rank -1 in the text. All other ranks are positive. -/
structure Certificate (B : Board Tile Cell) where
  level : Tile → Tile → Nat
  rank : Tile → Tile → Nat
  witness : Tile → Tile → Cell
  levels : ∀ {x y}, B.touch x y → 1 ≤ level x y ∧ level x y ≤ 5
  reverse : ∀ {x y}, B.touch x y → rank x y = 0 →
    level x y < 5 ∧ level y x = level x y ∧ 0 < rank y x
  witness_ok : ∀ {x y}, B.touch x y → 0 < rank x y → B.halo x (witness x y)
  step : ∀ {x y z}, B.touch x y → 0 < rank x y → B.touch x z →
    B.occ z (witness x y) →
    level x z < level x y ∨
    (level x z = level x y ∧ 0 < rank x z ∧ rank x z < rank x y) ∨
    (y ≠ z ∧ (B.apart y z → B.touch y z ∧ level y z < level x y))

variable {B : Board Tile Cell} (P : Patch B) (C : Certificate B)

theorem Patch.contact (P : Patch B) {x z : Tile} {p : Cell}
    (hx : P.mem x) (hz : P.mem z) (hp : B.halo x p) (ho : B.occ z p) :
    B.touch x z := by
  have ne : x ≠ z := fun e => B.outside x p hp (e.symm ▸ ho)
  exact ⟨P.disjoint hx hz ne, p, hp, ho⟩

/-- Unique occupancy forces any neighbour to occur at most one layer later. -/
theorem Patch.near (P : Patch B) {x y : Tile}
    (hx : P.mem x) (hy : P.mem y) (hxy : B.touch x y) (hl : P.layer x < 5) :
    P.layer y ≤ P.layer x + 1 := by
  obtain ⟨p,hp,ho⟩ := hxy.2
  obtain ⟨z,hz,hzocc,hzlayer⟩ := P.fill hx hl hp
  have e : y = z := Classical.byContradiction fun ne => P.disjoint hy hz ne p ho hzocc
  exact e.symm ▸ hzlayer

/-- When both endpoints are sufficiently far inside, orient a contact so
that its rank is positive. This is the only use of the reversal rule here. -/
theorem orient {x y : Tile} (hx : P.mem x) (hy : P.mem y) (hxy : B.touch x y)
    (dx : P.layer x + C.level x y ≤ 5) (dy : P.layer y + C.level x y ≤ 5) :
    ∃ a b, P.mem a ∧ P.mem b ∧ B.touch a b ∧ 0 < C.rank a b ∧
      P.layer a + C.level a b ≤ 5 ∧ C.level a b = C.level x y := by
  by_cases pos : 0 < C.rank x y
  · exact ⟨x,y,hx,hy,hxy,pos,dx,rfl⟩
  obtain ⟨_,eq,pr⟩ := C.reverse hxy (by omega)
  exact ⟨y,x,hy,hx,Board.flip hxy,pr,by omega,eq⟩

/-- Every supposed positive contact requires another contact of strictly
smaller (level,rank), with sufficient interior depth. -/
theorem descent {x y : Tile} (hx : P.mem x) (hy : P.mem y) (hxy : B.touch x y)
    (pos : 0 < C.rank x y) (deep : P.layer x + C.level x y ≤ 5) : False := by
  have lo := (C.levels hxy).1
  have hl : P.layer x < 5 := by omega
  have dy := P.near hx hy hxy hl
  have hp := C.witness_ok hxy pos
  obtain ⟨z,hz,ho,dz⟩ := P.fill hx hl hp
  have hxz := P.contact hx hz hp ho
  rcases C.step hxy pos hxz ho with lt | ⟨eq,pz,r⟩ | ⟨ne,adj⟩
  · obtain ⟨a,b,ha,hb,hab,pr,dep,eq⟩ := orient P C hx hz hxz (by omega) (by omega)
    exact descent ha hb hab pr dep
  · exact descent hx hz hxz pz (by omega)
  · obtain ⟨hyz,lt⟩ := adj (P.disjoint hy hz ne)
    obtain ⟨a,b,ha,hb,hab,pr,dep,eq⟩ := orient P C hy hz hyz (by omega) (by omega)
    exact descent ha hb hab pr dep
termination_by (C.level x y, C.rank x y)
decreasing_by
  · apply Prod.Lex.left
    omega
  · rw [eq]
    exact Prod.Lex.right _ r
  · apply Prod.Lex.left
    omega

/-- Lemma 3. No patch with five layers can coexist with a valid certificate. -/
theorem noFive (C : Certificate B) : ¬ Nonempty (Patch B) := by
  rintro ⟨P⟩
  obtain ⟨p,hp⟩ := B.boundary P.center
  have zero := P.center_zero
  obtain ⟨y,hy,ho,hyl⟩ := P.fill P.center_mem (by omega) hp
  have hxy := P.contact P.center_mem hy hp ho
  have hi := (C.levels hxy).2
  by_cases pos : 0 < C.rank P.center y
  · exact descent P C P.center_mem hy hxy pos (by omega)
  obtain ⟨lt,eq,pr⟩ := C.reverse hxy (by omega)
  exact descent P C hy P.center_mem (Board.flip hxy) pr (by omega)

#print axioms noFive
end Ribbon

namespace Ribbon.Grid

abbrev Point := Int × Int

/-- Independent signs and an optional coordinate swap give the eight
grid orientations. The tile origin is translated to (tx,ty). -/
structure Motion where
  tx : Int
  ty : Int
  swap : Bool
  sx : Bool
  sy : Bool

def sign (s : Bool) (x : Int) := if s then -x else x

def localX (m : Motion) (p : Point) : Int :=
  sign m.sx (if m.swap then p.2 - m.ty else p.1 - m.tx)

def localY (m : Motion) (p : Point) : Int :=
  sign m.sy (if m.swap then p.1 - m.tx else p.2 - m.ty)

/-- The tile of Section 1, in cell coordinates, including the single end cell. -/
def ribbon (k : Nat) (x y : Int) : Prop :=
  let b : Int := if x % 3 = 2 then 1 else 0
  (0 ≤ x ∧ x ≤ 3 * (k : Int) ∧ b ≤ y ∧ y ≤ b + 2) ∨
    (x = 3 * (k : Int) + 1 ∧ y = 0)

def occ (k : Nat) (m : Motion) (p : Point) :=
  ribbon k (localX m p) (localY m p)

def near (p q : Point) : Prop :=
  p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1

def halo (k : Nat) (m : Motion) (p : Point) :=
  ¬ occ k m p ∧ ∃ q, occ k m q ∧ near p q

theorem edgeCell (k : Nat) (m : Motion) : ∃ p, halo k m p := by
  let step := if m.sx then (1 : Int) else -1
  let p := if m.swap then (m.tx, m.ty + step) else (m.tx + step, m.ty)
  refine ⟨p, ?_, (m.tx,m.ty), ?_, ?_⟩
  · have hx : localX m p = -1 := by
      cases hs : m.swap <;> cases hx : m.sx <;> simp [p, step, localX, sign, hs, hx] <;> omega
    unfold occ
    rw [hx]
    unfold ribbon
    omega
  · simp [occ, localX, localY, sign, ribbon]; omega
  · cases hs : m.swap <;> cases hx : m.sx <;> simp [p, step, near, hs, hx] <;> omega

def board (k : Nat) : Board Motion Point where
  occ := occ k
  halo := halo k
  outside := fun _ _ h => h.1
  boundary := edgeCell k
  symmetric := by
    rintro x y apart ⟨p,⟨_,q,hq,hnear⟩,hp⟩
    refine ⟨q,⟨apart q hq,p,hp,?_⟩,hq⟩
    unfold near at *
    omega

/-- The union of the first r layers including the centre at layer zero. -/
def covered (k : Nat) (mem : Motion → Prop) (layer : Motion → Nat)
    (r : Nat) (p : Point) : Prop :=
  ∃ m, mem m ∧ layer m ≤ r ∧ occ k m p

/-- Five successive coverings of the exterior halo of the whole preceding
patch. This relaxes the original problem by dropping the no-holes condition,
finiteness and the requirement that every new copy touch the earlier patch. -/
structure Five (k : Nat) where
  mem : Motion → Prop
  layer : Motion → Nat
  center : Motion
  center_mem : mem center
  center_zero : layer center = 0
  disjoint : ∀ {x y}, mem x → mem y → x ≠ y → ∀ p, occ k x p → ¬ occ k y p
  surround : ∀ r, r < 5 → ∀ p,
    (∃ q, covered k mem layer r q ∧ near p q) →
    ¬ covered k mem layer r p → covered k mem layer (r+1) p

def patchOfFive {k : Nat} (F : Five k) : Patch (board k) where
  mem := F.mem
  layer := F.layer
  center := F.center
  center_mem := F.center_mem
  center_zero := F.center_zero
  disjoint := F.disjoint
  fill := by
    intro x p hx hl hp
    change halo k x p at hp
    obtain ⟨_,q,hq,hn⟩ := hp
    by_cases inside : covered k F.mem F.layer (F.layer x) p
    · obtain ⟨z,hz,le,ho⟩ := inside
      exact ⟨z,hz,ho,by omega⟩
    · obtain ⟨z,hz,le,ho⟩ := F.surround (F.layer x) hl p
        ⟨q,⟨x,hx,Nat.le_refl _,hq⟩,hn⟩ inside
      exact ⟨z,hz,ho,le⟩

/-- Conditional on a valid certificate for the actual placements at k. -/
theorem noFiveRibbon (k : Nat) (C : Certificate (board k)) : ¬ Nonempty (Five k) :=
  fun ⟨F⟩ => noFive C ⟨patchOfFive F⟩

#print axioms noFiveRibbon
end Ribbon.Grid

namespace Ribbon.Grid

/-- Empty square just under the end cell, in the central tile's coordinates. -/
def notch (k : Nat) : Point := (3*(k : Int)+1,1)
def origin : Motion := ⟨0,0,false,false,false⟩

/-- All possible local coordinates of the cell placed on the notch.
Cases are in the paper's orientation order, with reflection before rotation.
The formula alone involves no contact labels or elimination certificate. -/
def candidates (k : Nat) (m : Motion) (x y : Int) : Prop :=
  let n := 3*(k : Int)
  match m.swap, m.sx, m.sy with
  | false, false, false => x = 0 ∧ y = 0
  | true,  false, true  => (x = 0 ∧ y = 2) ∨ (0 ≤ x ∧ x < n ∧ x % 3 = 2 ∧ y = 3)
  | false, true,  true  => (x = n ∧ y = 2) ∨ (x = n+1 ∧ y = 0)
  | true,  true,  false => 0 ≤ x ∧ x ≤ n+1 ∧ x % 3 = 1 ∧ y = 0
  | false, false, true  => x = 0 ∧ y = 2
  | true,  false, false => 0 ≤ x ∧ x ≤ n ∧ x % 3 = 0 ∧ y = 0
  | false, true,  false => x = n+1 ∧ y = 0
  | true,  true,  true  => 0 ≤ x ∧ x < n ∧ x % 3 = 2 ∧ y = 3

private theorem cellForm (k : Nat) (x y : Int) :
    ribbon k x y ↔
       (0 ≤ x ∧ x ≤ 3*(k : Int) ∧
         ((x%3 ≠ 2 ∧ 0 ≤ y ∧ y ≤ 2) ∨ (x%3 = 2 ∧ 1 ≤ y ∧ y ≤ 3))) ∨
       (x = 3*(k : Int)+1 ∧ y = 0) := by
  unfold ribbon
  by_cases h : x%3 = 2 <;> simp [h]

theorem notchInHalo (k : Nat) : halo k origin (notch k) := by
  refine ⟨?_, (3*(k : Int)+1,0), ?_, ?_⟩ <;>
    simp [occ, localX, localY, origin, notch, sign, near, cellForm] <;> omega

private theorem absent (k : Nat) (x y : Int) :
    (¬ ribbon k x y) ↔
    (x < 0 ∨ x > 3*(k : Int)+1 ∨ y < 0 ∨ y > 3 ∨
     (x = 3*(k : Int)+1 ∧ y ≠ 0) ∨ (x % 3 = 2 ∧ y = 0) ∨ (x % 3 ≠ 2 ∧ y = 3)) := by
  rw [cellForm]
  omega

set_option maxHeartbeats 1500000 in
/-- Four occupied cells adjacent to the notch suffice to restrict any covering tile. -/
theorem mustFit (k : Nat) (hk : 3 ≤ k) (m : Motion)
    (atTip : occ k m (notch k)) (apart : (board k).apart origin m) :
    candidates k m (localX m (notch k)) (localY m (notch k)) := by
  let n := 3*(k : Int)
  have a : ¬ occ k m (n,0) := apart (n,0) (by
    change occ k origin _
    simp [occ, origin, localX, localY, sign, cellForm, n] <;> omega)
  have b : ¬ occ k m (n,1) := apart (n,1) (by
    change occ k origin _
    simp [occ, origin, localX, localY, sign, cellForm, n] <;> omega)
  have c : ¬ occ k m (n,2) := apart (n,2) (by
    change occ k origin _
    simp [occ, origin, localX, localY, sign, cellForm, n] <;> omega)
  have d : ¬ occ k m (n+1,0) := apart (n+1,0) (by
    change occ k origin _
    simp [occ, origin, localX, localY, sign, cellForm, n] <;> omega)
  unfold occ at a b c d
  rw [absent] at a b c d
  clear apart
  rcases m with ⟨tx,ty,sw,sx,sy⟩
  cases sw <;> cases sx <;> cases sy <;>
    simp [occ,localX,localY,sign,cellForm,n,notch,candidates] at atTip a b c d ⊢
  · clear a b; omega
  · clear b; omega
  · clear a; omega
  · clear a b; omega
  · clear a c; omega
  · clear a c; omega
  · clear a c; omega
  · clear a b; omega

set_option maxHeartbeats 3000000 in
theorem allFit (k : Nat) (hk : 3 ≤ k) (m : Motion)
    (h : candidates k m (localX m (notch k)) (localY m (notch k))) :
    occ k m (notch k) ∧ (board k).apart origin m := by
  constructor
  · rcases m with ⟨tx,ty,sw,sx,sy⟩
    cases sw <;> cases sx <;> cases sy <;>
      simp [occ,localX,localY,sign,cellForm,notch,candidates] at h ⊢ <;> omega
  · rintro ⟨x,y⟩ ho hm
    change occ k origin (x,y) at ho
    change occ k m (x,y) at hm
    rcases m with ⟨tx,ty,sw,sx,sy⟩
    cases sw <;> cases sx <;> cases sy <;>
      simp [occ,localX,localY,sign,cellForm,notch,candidates,origin] at h ho hm <;> omega

theorem notchClassification (k : Nat) (hk : 3 ≤ k) (m : Motion) :
    (occ k m (notch k) ∧ (board k).apart origin m) ↔
    candidates k m (localX m (notch k)) (localY m (notch k)) :=
  ⟨fun h => mustFit k hk m h.1 h.2, allFit k hk m⟩

#print axioms notchClassification
end Ribbon.Grid

namespace Ribbon.Grid

/-- Eight exceptional motions followed by four runs of length k. -/
def place (k : Nat) (i : Int) : Motion :=
  let r : Int := k
  let n := 3*r
  if i = 0 then ⟨n+1,1,false,false,false⟩
  else if i = 1 then ⟨n+3,1,true,false,true⟩
  else if i = 2 then ⟨2*n+1,3,false,true,true⟩
  else if i = 3 then ⟨2*n+2,1,false,true,true⟩
  else if i = 4 then ⟨n+1,n+2,true,true,false⟩
  else if i = 5 then ⟨n+1,3,false,false,true⟩
  else if i = 6 then ⟨n+1,1-n,true,false,false⟩
  else if i = 7 then ⟨2*n+2,1,false,true,false⟩
  else if i < 8+r then ⟨n+4,-3*(i-8)-1,true,false,true⟩
  else if i < 8+2*r then ⟨n+1,2+3*(i-8-r),true,true,false⟩
  else if i < 8+3*r then ⟨n+1,1-3*(i-8-2*r),true,false,false⟩
  else ⟨n+4,3+3*(i-8-3*r),true,true,true⟩

def slot (k : Nat) (m : Motion) : Int :=
  let r : Int := k
  match m.swap, m.sx, m.sy with
  | false, false, false => 0
  | true,  false, true  => if m.ty = 1 then 1 else 8 + (-m.ty-1)/3
  | false, true,  true  => if m.ty = 3 then 2 else 3
  | true,  true,  false => if m.ty = 3*r+2 then 4 else 8+r+(m.ty-2)/3
  | false, false, true  => 5
  | true,  false, false => if m.ty = 1-3*r then 6 else 8+2*r+(1-m.ty)/3
  | false, true,  false => 7
  | true,  true,  true  => 8+3*r+(m.ty-3)/3

def listed (k : Nat) (m : Motion) :=
  candidates k m (localX m (notch k)) (localY m (notch k))

set_option maxHeartbeats 1800000 in
theorem encodePlace (k : Nat) (hk : 3 ≤ k) (i : Int)
    (lo : 0 ≤ i) (hi : i < 4*(k : Int)+8) :
    listed k (place k i) ∧ slot k (place k i) = i := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      (8 ≤ i ∧ i < 8+k) ∨ (8+(k : Int) ≤ i ∧ i < 8+2*k) ∨
      (8+2*(k : Int) ≤ i ∧ i < 8+3*k) ∨ 8+3*(k : Int) ≤ i := by omega
  rcases casesI with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals simp (disch := omega) only [place, ite_eq_left, ite_eq_right]
  all_goals simp [listed,candidates,slot,localX,localY,sign,notch] <;>
    (try split) <;> omega

set_option maxHeartbeats 3000000 in
theorem decodePlace (k : Nat) (hk : 3 ≤ k) (m : Motion) (h : listed k m) :
    0 ≤ slot k m ∧ slot k m < 4*(k : Int)+8 ∧ place k (slot k m) = m := by
  rcases m with ⟨tx,ty,sw,sx,sy⟩
  cases sw <;> cases sx <;> cases sy <;>
    simp [listed,candidates,localX,localY,sign,notch] at h <;> simp only [slot]
  all_goals try split
  all_goals refine ⟨by omega, by omega, ?_⟩
  all_goals simp (disch := omega) only [place, ite_eq_left, ite_eq_right, ite_true, Motion.mk.injEq, and_true]
  all_goals repeat' first | apply And.intro | rfl | omega

/-- Exact count, expressed by a bijection from the first 4k+8 indices
to the motions covering the notch without overlapping the central ribbon. -/
theorem notchCount (k : Nat) (hk : 3 ≤ k) :
    ∃ f : Fin (4*k+8) → Motion,
      (∀ i j, f i = f j → i = j) ∧
      ∀ m, (occ k m (notch k) ∧ (board k).apart origin m) ↔ ∃ i, f i = m := by
  refine ⟨fun i => place k (i.val : Int), ?_, ?_⟩
  · intro i j eq
    have h1 := (encodePlace k hk i.val (by omega) (by omega)).2
    have h2 := (encodePlace k hk j.val (by omega) (by omega)).2
    change place k i.val = place k j.val at eq
    rw [eq] at h1
    apply Fin.ext
    omega
  · intro m
    rw [notchClassification k hk]
    constructor
    · intro hm
      obtain ⟨lo,hi,he⟩ := decodePlace k hk m hm
      refine ⟨⟨(slot k m).toNat,by omega⟩, ?_⟩
      change place k (slot k m).toNat = m
      rwa [Int.toNat_of_nonneg lo]
    · rintro ⟨i,rfl⟩
      exact (encodePlace k hk i.val (by omega) (by omega)).1

#print axioms notchCount
end Ribbon.Grid

namespace Ribbon.Grid

/-- A five-layer patch whose centre is in standard position must use
one of the specific indexed placements, already by the first layer. -/
theorem forcedSlot (k : Nat) (hk : 3 ≤ k) (F : Five k) (hc : F.center = origin) :
    ∃ i : Fin (4*k+8), F.mem (place k i.val) ∧ F.layer (place k i.val) ≤ 1 := by
  let P := patchOfFive F
  have hm : P.mem origin := hc ▸ F.center_mem
  have hz : P.layer origin = 0 := hc ▸ F.center_zero
  have h : (board k).halo origin (notch k) := notchInHalo k
  obtain ⟨z,hzmem,ho,hl⟩ := P.fill hm (by omega) h
  have sep := (P.contact hm hzmem h ho).1
  have cand := mustFit k hk z ho sep
  obtain ⟨lo,hi,eq⟩ := decodePlace k hk z cand
  refine ⟨⟨(slot k z).toNat,by omega⟩, ?_⟩
  change P.mem (place k (slot k z).toNat) ∧ P.layer (place k (slot k z).toNat) ≤ 1
  rw [Int.toNat_of_nonneg lo,eq]
  exact ⟨hzmem, by omega⟩

#print axioms forcedSlot
end Ribbon.Grid

