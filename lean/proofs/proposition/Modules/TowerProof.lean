import Target
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

-- TowerJoin
namespace GridTower

abbrev Paint (h w s : ℕ) := Fin s → Set (Cell37448 h w)

structure Piece (h s : ℕ) where
  w : ℕ
  tag : Paint h w s

variable {h s t a b : ℕ}

def paste (A : Paint h a s) (B : Paint h b s) : Paint h (a+b) s :=
  fun i x => if e : x.2.val < a then (x.1,⟨x.2.val,e⟩) ∈ A i
    else (x.1,⟨x.2.val-a,by omega⟩) ∈ B i

theorem paste_all (C : Paint h (a+b) t) :
    ∃ A : Paint h a t, ∃ B : Paint h b t, paste A B = C := by
  let A : Paint h a t := fun i x => (x.1,⟨x.2.val,by omega⟩) ∈ C i
  let B : Paint h b t := fun i x => (x.1,⟨a+x.2.val,by omega⟩) ∈ C i
  refine ⟨A,B,?_⟩
  funext i
  ext x
  change paste A B i x ↔ _
  unfold paste
  split
  · rfl
  · change (x.1,⟨a+(x.2.val-a),_⟩) ∈ C i ↔ x ∈ C i
    apply iff_of_eq
    apply congrArg (fun z => z ∈ C i)
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))

def Piece.more (x : Piece h s) (A : Paint h x.w t) : Piece h (t+s) :=
  ⟨x.w,Fin.addCases A x.tag⟩

theorem paste_more (x y : Piece h s) (A : Paint h x.w t) (B : Paint h y.w t) :
    paste (x.more A).tag (y.more B).tag =
      Fin.addCases (paste A B) (paste x.tag y.tag) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    funext z <;> simp only [Piece.more,paste,Fin.addCases_left,Fin.addCases_right] <;> rfl

def rel {b : Bool} {k : ℕ} (p : Sentence37448 1 b k s) (x y : Piece h s) : Prop :=
  holds37448 (h := h) (w := x.w+y.w) (fun _ => 0) p (paste x.tag y.tag)

theorem project {b : Bool} {k : ℕ} (p : Sentence37448 1 (!b) k (t+s)) (x y : Piece h s) :
    (if b then rel (.block t p : Sentence37448 1 b (k+1) s) x y
      else ¬rel (.block t p : Sentence37448 1 b (k+1) s) x y) ↔
    ∃ A : Paint h x.w t, ∃ B : Paint h y.w t,
      if b then rel p (x.more A) (y.more B) else ¬rel p (x.more A) (y.more B) := by
  classical
  cases b <;> simp only [rel,holds37448, Bool.false_eq_true,ite_false,ite_true,not_forall]
  all_goals
    constructor
    · rintro ⟨C,hc⟩
      obtain ⟨A,B,rfl⟩ := paste_all C
      refine ⟨A,B,?_⟩
      rwa [paste_more]
    · rintro ⟨A,B,hc⟩
      rw [paste_more] at hc
      exact ⟨_,hc⟩

end GridTower

-- TowerRect
namespace GridTower

variable {h s t N : ℕ}

def Rect (N : ℕ) (R : Piece h s → Piece h s → Prop) : Prop :=
  ∃ L U : Fin N → Piece h s → Prop, ∀ x y, R x y ↔ ∃ i, L i x ∧ U i y

theorem by_type {α : Type} [Fintype α] {R : Piece h s → Piece h s → Prop}
    (n : Fintype.card α ≤ N) (g : Piece h s → α)
    (eq : ∀ x y, g x = g y → ∀ z, R x z → R y z) : Rect N R := by
  let f (x : Piece h s) := Fin.castLE n (Fintype.equivFin α (g x))
  refine ⟨fun i x => f x = i, fun i z => ∃ y, f y = i ∧ R y z,?_⟩
  intro x z
  constructor
  · exact fun hx => ⟨f x,rfl,x,rfl,hx⟩
  rintro ⟨i,a,y,b,r⟩
  apply eq y x _ z r
  apply (Fintype.equivFin α).injective
  exact Fin.ext (congrArg (fun i : Fin N => i.val) (b.trans a.symm))

theorem Rect.flip {R : Piece h s → Piece h s → Prop} (u : Rect N R) :
    Rect (2^N) (fun x y => ¬ R x y) := by
  classical
  obtain ⟨L,U,e⟩ := u
  let g (x : Piece h s) := Finset.univ.filter (fun i => L i x)
  apply by_type (g := g) (by simp)
  intro x y he z a b
  obtain ⟨i,h1,h2⟩ := (e y z).mp b
  have m : i ∈ g x := he.symm ▸ (show i ∈ g y by simp [g,h1])
  exact a ((e x z).mpr ⟨i,(Finset.mem_filter.mp m).2,h2⟩)

theorem Rect.proj {R : Piece h (t+s) → Piece h (t+s) → Prop}
    (u : Rect N R) :
    Rect N (fun x y : Piece h s => ∃ A : Paint h x.w t, ∃ B : Paint h y.w t,
      R (x.more A) (y.more B)) := by
  obtain ⟨L,U,e⟩ := u
  refine ⟨fun i x => ∃ A, L i (x.more A),fun i y => ∃ B, U i (y.more B),?_⟩
  intro x y
  constructor
  · rintro ⟨A,B,h⟩
    obtain ⟨i,a,b⟩ := (e _ _).mp h
    exact ⟨i,⟨A,a⟩,⟨B,b⟩⟩
  rintro ⟨i,⟨A,a⟩,⟨B,b⟩⟩
  exact ⟨A,B,(e _ _).mpr ⟨i,a,b⟩⟩

theorem Rect.width_bound {k : ℕ} {p : Sentence37448 1 true k 0} {F : ℕ → ℕ}
    (u : Rect N (rel (h := h) p)) (defn : defines37448 p F) (hh : 0 < h) : F h ≤ N := by
  let side (w : ℕ) : Piece h 0 := ⟨w,Fin.elim0⟩
  have eq (a b : ℕ) (hp : 0 < a+b) : rel p (side a) (side b) ↔ a+b = F h := by
    have z : paste (side a).tag (side b).tag = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    unfold rel
    rw [z]
    exact defn h (a+b) hh hp
  obtain ⟨L,U,e⟩ := u
  have pair (i : Fin (F h)) : ∃ v, L v (side i) ∧ U v (side (F h-i.val)) :=
    (e _ _).mp ((eq i (F h-i.val) (by omega)).mpr (by omega))
  choose g hg using pair
  have inj : Function.Injective g := by
    intro i j h
    have a := (hg i).1
    rw [h] at a
    have b := (e _ _).mpr ⟨_,a,(hg j).2⟩
    have := (eq i (F _-j.val) (by omega)).mp b
    omega
  simpa using Fintype.card_le_of_injective g inj

end GridTower

-- TowerProfile
namespace GridTower

variable {h s r D d : ℕ}

abbrev Pos (x : Piece h s) := Cell37448 h x.w

abbrev Diagram (s D r : ℕ) :=
  (Fin r → Fin r → Bool × Bool × Bool) ×
  (Fin r → Fin s → Bool) × (Fin r → Fin (D+1))

noncomputable def diag (D : ℕ) (x : Piece h s) (e : Fin r → Pos x) : Diagram s D r := by
  classical
  exact ⟨fun i j => (decide (e i = e j),
      decide ((e i).1 = (e j).1 ∧ (e i).2.val + 1 = (e j).2.val),
      decide ((e i).2 = (e j).2 ∧ (e i).1.val + 1 = (e j).1.val)),
    fun i a => decide (e i ∈ x.tag a),
    fun i => ⟨min D (x.w - (e i).2.val),by omega⟩⟩

def Kind (s D : ℕ) : ℕ → ℕ → Type
  | 0,r => Diagram s D r
  | d+1,r => Kind s D d r × Set (Kind s D d (r+1))

theorem kind_finite (s D d r : ℕ) : Finite (Kind s D d r) := by
  induction d generalizing r with
  | zero =>
    rw [Kind]
    infer_instance
  | succ d ih =>
    classical
    let fr : Fintype (Kind s D d r) := @Fintype.ofFinite _ (ih r)
    let fs : Fintype (Kind s D d (r+1)) := @Fintype.ofFinite _ (ih (r+1))
    rw [Kind]
    exact Fintype.finite inferInstance

noncomputable instance kindFintype (s D d r : ℕ) : Fintype (Kind s D d r) :=
  @Fintype.ofFinite _ (kind_finite s D d r)

noncomputable def profile (D : ℕ) (x : Piece h s) :
    (d : ℕ) → {r : ℕ} → (Fin r → Pos x) → Kind s D d r
  | 0,_,e => diag D x e
  | d+1,_,e => (profile D x d e,
      Set.range (fun u : Pos x => profile D x d (Fin.cases u e)))

variable {x y : Piece h s} {e : Fin r → Pos x} {f : Fin r → Pos y}

theorem shrink (m : profile D x (d+1) e = profile D y (d+1) f) :
    profile D x d e = profile D y d f := by
  rw [profile,profile] at m
  exact (Prod.mk.inj m).1

theorem extend_pos (m : profile D x (d+1) e = profile D y (d+1) f) (u : Pos x) :
    ∃ v : Pos y, profile D x d (Fin.cases u e) = profile D y d (Fin.cases v f) := by
  rw [profile,profile] at m
  have h := (Prod.mk.inj m).2
  have mem := Set.mem_range_self (f := fun z : Pos x => profile D x d (Fin.cases z e)) u
  rw [h] at mem
  obtain ⟨v,hv⟩ := mem
  exact ⟨v,hv.symm⟩

theorem atoms (m : profile D x d e = profile D y d f) : diag D x e = diag D y f := by
  induction d with
  | zero => exact m
  | succ d ih => exact ih (shrink m)

theorem pos_dist (m : profile D x d e = profile D y d f) (i : Fin r) :
    min D (x.w - (e i).2.val) = min D (y.w - (f i).2.val) :=
  congrArg (fun a : Diagram s D r => (a.2.2 i).val) (atoms m)

end GridTower

-- TowerBuffer
namespace GridTower

variable {h s D : ℕ}

abbrev Whole (x z : Piece h s) := Cell37448 h (x.w+z.w)
abbrev Strip (h s D : ℕ) := Fin D → Fin s → Fin h → Bool

noncomputable def strip (D : ℕ) (x : Piece h s) : Strip h s D := by
  classical
  exact fun j a i => decide (∃ c : Fin x.w, c.val + j.val + 1 = x.w ∧ (i,c) ∈ x.tag a)

def Close (l : ℕ) {x y z : Piece h s} (u : Whole x z) (v : Whole y z) : Prop :=
  u.1 = v.1 ∧ u.2.val + y.w = v.2.val + x.w ∧ x.w ≤ u.2.val+l

variable {x y z : Piece h s}

theorem close_tag {l : ℕ} (hl : l ≤ D) (e : strip D x = strip D y)
    {u : Whole x z} {v : Whole y z} (m : Close (x := x) (y := y) (z := z) l u v) (a : Fin s) :
    u ∈ paste x.tag z.tag a ↔ v ∈ paste y.tag z.tag a := by
  obtain ⟨r,c,b⟩ := m
  change paste x.tag z.tag a u ↔ paste y.tag z.tag a v
  unfold paste
  by_cases t : u.2.val < x.w
  · have tt : v.2.val < y.w := by omega
    rw [dite_eq_left t,dite_eq_left tt]
    let j : Fin D := ⟨x.w-u.2.val-1,by omega⟩
    have eq := congrArg (fun f : Strip h s D => f j a u.1) e
    simp only [strip,decide_eq_decide] at eq
    constructor
    · intro k
      obtain ⟨w,hw,h⟩ := eq.mp ⟨⟨u.2.val,t⟩,by dsimp [j]; omega,k⟩
      have we : w = ⟨v.2.val,tt⟩ := Fin.ext (by dsimp [j] at *; omega)
      rwa [← r,← we]
    intro k
    rw [← r] at k
    obtain ⟨w,hw,h⟩ := eq.mpr ⟨⟨v.2.val,tt⟩,by dsimp [j]; omega,k⟩
    have we : w = ⟨u.2.val,t⟩ := Fin.ext (by dsimp [j] at *; omega)
    rwa [← we]
  have tt : ¬ v.2.val < y.w := by omega
  rw [dite_eq_right t,dite_eq_right tt]
  apply iff_of_eq
  apply congrArg (fun w => w ∈ z.tag a)
  exact Prod.ext r (Fin.ext (by dsimp; omega))

def inLeft (z : Piece h s) (x : Piece h s) (u : Pos x) : Whole x z :=
  (u.1,⟨u.2.val,by omega⟩)

theorem left_tag (z : Piece h s) (a : Fin s) (u : Pos x) :
    inLeft z x u ∈ paste x.tag z.tag a ↔ u ∈ x.tag a := by
  change paste x.tag z.tag a (inLeft z x u) ↔ _
  unfold paste inLeft
  rw [dite_eq_left u.2.isLt]

end GridTower

-- TowerGame
namespace GridTower

variable {h s D d n r : ℕ} {x y z : Piece h s}

def Aligned (z : Piece h s) (l u : ℕ) (e : Fin n → Pos x) (f : Fin n → Pos y)
    (a : Whole x z) (b : Whole y z) :=
  Close (x := x) (y := y) (z := z) l a b ∨
    ∃ i, a = inLeft z x (e i) ∧ b = inLeft z y (f i) ∧
      (e i).2.val + u < x.w ∧ (f i).2.val + u < y.w

def Game (D d t : ℕ) (x y z : Piece h s)
    (a : Fin r → Whole x z) (b : Fin r → Whole y z) :=
  min D x.w = min D y.w ∧ strip D x = strip D y ∧
  ∃ l u, l+t ≤ u ∧ u ≤ D ∧ ∃ n, ∃ e : Fin n → Pos x, ∃ f : Fin n → Pos y,
    profile D x d e = profile D y d f ∧ ∀ i, Aligned z l u e f (a i) (b i)

def gapSize : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*gapSize k+1

variable {a : Fin r → Whole x z} {b : Fin r → Whole y z} {t : ℕ}

theorem Game.symm (m : Game D d t x y z a b) : Game D d t y x z b a := by
  obtain ⟨eq,st,l,u,lu,hu,n,e,f,p,q⟩ := m
  refine ⟨eq.symm,st.symm,l,u,lu,hu,n,f,e,p.symm,?_⟩
  intro i
  rcases q i with ⟨r,c,h⟩|⟨j,aa,bb,g,k⟩
  · exact Or.inl ⟨r.symm,c.symm,by omega⟩
  exact Or.inr ⟨j,bb,aa,k,g⟩

theorem Game.forth (m : Game D (d+1) (2*t+1) x y z a b) (v : Whole x z) :
    ∃ w : Whole y z, Game D d t x y z (Fin.cases v a) (Fin.cases w b) := by
  obtain ⟨eq,st,l,u,lu,hu,n,e,f,p,q⟩ := m
  by_cases near : x.w ≤ v.2.val + (l+t)
  · let w : Whole y z := (v.1,⟨v.2.val+y.w-x.w,by omega⟩)
    refine ⟨w,eq,st,l+t,u,by omega,hu,n,e,f,shrink p,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      exact Or.inl ⟨rfl,by dsimp [w]; omega,near⟩
    simp only [Fin.cases_succ]
    rcases q j with ⟨r,c,h⟩|h
    · exact Or.inl ⟨r,c,by omega⟩
    exact Or.inr h
  let v' : Pos x := (v.1,⟨v.2.val,by omega⟩)
  obtain ⟨w,g⟩ := extend_pos p v'
  have dist := pos_dist g 0
  simp only [Fin.cases_zero] at dist
  have dv : v'.2.val + (l+t) < x.w := by dsimp [v']; omega
  have dw : w.2.val + (l+t) < y.w := by omega
  refine ⟨inLeft z y w,eq,st,l,l+t,le_rfl,by omega,n+1,_,_,g,?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · refine Or.inr ⟨0,?_⟩
    simp only [Fin.cases_zero]
    exact ⟨rfl,trivial,dv,dw⟩
  simp only [Fin.cases_succ]
  rcases q j with h|⟨k,aa,bb,gx,gy⟩
  · exact Or.inl h
  refine Or.inr ⟨k.succ,?_⟩
  simp only [Fin.cases_succ]
  exact ⟨aa,bb,by omega,by omega⟩

end GridTower

-- TowerState
namespace GridTower

variable {h s D d : ℕ}

abbrev State (s D d h : ℕ) := (Fin (D+1) × Kind s D d 0) × Strip h s D

noncomputable def state (D d : ℕ) (x : Piece h s) : State s D d h :=
  ((⟨min D x.w,by omega⟩,profile D x d Fin.elim0),strip D x)

theorem state_size (s D d : ℕ) : ∃ C : ℕ, ∀ h : ℕ, 0 < h →
    Fintype.card (State s D d h) ≤ 2^(C*h) := by
  let n := Fintype.card (Fin (D+1) × Kind s D d 0)
  have exp (i : ℕ) : i < 2^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨n+D*s,?_⟩
  intro h hh
  unfold State
  rw [Fintype.card_prod]
  change n * Fintype.card (Strip h s D) ≤ _
  rw [Nat.add_mul,Nat.pow_add]
  apply Nat.mul_le_mul
  · exact (exp n).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hh))
  simp only [Strip,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← Nat.pow_mul]
  rw [Nat.mul_comm h s, Nat.mul_comm (s*h) D, Nat.mul_assoc]

theorem state_game {x y : Piece h s} (m : state D d x = state D d y)
    (z : Piece h s) (g : gapSize d ≤ D) :
    Game D d (gapSize d) x y z (r := 0) Fin.elim0 Fin.elim0 := by
  obtain ⟨u,v⟩ := Prod.mk.inj m
  obtain ⟨a,b⟩ := Prod.mk.inj u
  exact ⟨congrArg Fin.val a,v,0,D,by omega,le_rfl,0,Fin.elim0,Fin.elim0,b,
    fun i => Fin.elim0 i⟩

end GridTower

-- TowerAtoms
namespace GridTower

variable {h s D d r t : ℕ} {x y z : Piece h s}
    {a : Fin r → Whole x z} {b : Fin r → Whole y z}

theorem Game.labels (m : Game D d t x y z a b) (i : Fin r) (q : Fin s) :
    a i ∈ paste x.tag z.tag q ↔ b i ∈ paste y.tag z.tag q := by
  obtain ⟨_,st,l,u,lu,hu,n,e,f,p,g⟩ := m
  rcases g i with near | ⟨j,aj,bj,_,_⟩
  · exact close_tag (by omega) st near q
  rw [aj,bj,left_tag,left_tag]
  have eq := congrArg (fun A : Diagram s D n => A.2.1 j q) (atoms p)
  simpa only [diag,decide_eq_decide] using eq

theorem Game.binary (m : Game D d t x y z a b) (ht : 0 < t) (i j : Fin r) :
    (a i = a j ↔ b i = b j) ∧
    (((a i).1 = (a j).1 ∧ (a i).2.val + 1 = (a j).2.val) ↔
     ((b i).1 = (b j).1 ∧ (b i).2.val + 1 = (b j).2.val)) ∧
    (((a i).2 = (a j).2 ∧ (a i).1.val + 1 = (a j).1.val) ↔
     ((b i).2 = (b j).2 ∧ (b i).1.val + 1 = (b j).1.val)) := by
  obtain ⟨_,_,l,u,lu,_,n,e,f,p,g⟩ := m
  rcases g i with ⟨ri,ci,hi⟩ | ⟨v,av,bv,xv,yv⟩ <;>
    rcases g j with ⟨rj,cj,hj⟩ | ⟨w,aw,bw,xw,yw⟩
  · rw [Prod.ext_iff,Prod.ext_iff,ri,rj]
    omega
  · rw [aw,bw,Prod.ext_iff,Prod.ext_iff]
    simp only [inLeft,Fin.ext_iff]
    omega
  · rw [av,bv,Prod.ext_iff,Prod.ext_iff]
    simp only [inLeft,Fin.ext_iff]
    omega
  · rw [av,bv,aw,bw]
    have eq := congrArg (fun A : Diagram s D n => A.1 v w) (atoms p)
    simpa only [diag,Prod.mk.injEq,decide_eq_decide,inLeft,Prod.ext_iff,Fin.ext_iff] using eq

end GridTower

-- TowerPrefix
namespace GridTower

def BaseRect : Prop :=
  ∀ {s : ℕ} (p : Matrix37448 1 s 0) (b : Bool), ∃ C : ℕ, ∀ h : ℕ, 0 < h →
    Rect (2^(C*h)) (fun x y : Piece h s =>
      if b then rel (.body p : Sentence37448 1 true 0 s) x y
      else ¬rel (.body p : Sentence37448 1 true 0 s) x y)

private theorem block_rect {b : Bool} {h s t k N : ℕ}
    (p : Sentence37448 1 (!b) k (t+s))
    (u : Rect N (fun x y : Piece h (t+s) => if b then rel p x y else ¬rel p x y)) :
    Rect N (fun x y : Piece h s =>
      if b then rel (.block t p : Sentence37448 1 b (k+1) s) x y
      else ¬rel (.block t p : Sentence37448 1 b (k+1) s) x y) := by
  obtain ⟨L,U,e⟩ := u.proj (t := t) (s := s)
  exact ⟨L,U,fun x y => (project p x y).trans (e x y)⟩

theorem prefix_rect (base : BaseRect) {j s : ℕ} {b : Bool}
    (p : Sentence37448 1 b (j+1) s) :
    ∃ C : ℕ, ∀ h : ℕ, 0 < h →
      Rect (tower37448 (j+1) (C*h)) (fun x y : Piece h s =>
        if b then rel p x y else ¬rel p x y) := by
  induction j generalizing b s with
  | zero =>
    cases p with
    | block t q =>
      cases q with
      | body a =>
        obtain ⟨C,hC⟩ := base a b
        refine ⟨C,fun h hh => ?_⟩
        apply block_rect
        cases b <;> exact hC h hh
  | succ j ih =>
    cases p with
    | block t q =>
      obtain ⟨C,hC⟩ := ih q
      refine ⟨C,fun h hh => ?_⟩
      apply block_rect
      rw [tower37448]
      have hf := (hC h hh).flip
      cases b <;> simpa using hf

theorem lower (base : BaseRect) {j : ℕ} {F : ℕ → ℕ}
    (p : Sentence37448 1 true (j+1) 0) (hp : defines37448 p F) :
    ∃ C : ℕ, ∀ h : ℕ, 0 < h → F h ≤ tower37448 (j+1) (C*h) := by
  obtain ⟨C,hC⟩ := prefix_rect base p
  refine ⟨C, fun h hh => ?_⟩
  exact Rect.width_bound (p := p) (hC h hh) hp hh

end GridTower

-- TowerBase
namespace GridTower

variable {h s r D d : ℕ} {x y z : Piece h s}
  {a : Fin r → Whole x z} {b : Fin r → Whole y z}

def depth : {r : ℕ} → Matrix37448 1 s r → ℕ
  | _, .neg p => depth p
  | _, .conj p q => depth p + depth q
  | _, .someCell p => depth p + 1
  | _, _ => 0

theorem gap_pos (d : ℕ) : 0 < gapSize d := by
  cases d <;> rw [gapSize] <;> omega

theorem compare_matrix (p : Matrix37448 1 s r) (hd : depth p ≤ d)
    (m : Game D d (gapSize d) x y z a b) :
    interpret37448 (fun _ => 0) (paste x.tag z.tag) p a ↔
      interpret37448 (fun _ => 0) (paste y.tag z.tag) p b := by
  induction p generalizing d with
  | same i j =>
    rw [interpret37448,interpret37448]
    exact (m.binary (gap_pos d) i j).1
  | right i j =>
    rw [interpret37448,interpret37448]
    exact (m.binary (gap_pos d) i j).2.1
  | down i j =>
    rw [interpret37448,interpret37448]
    exact (m.binary (gap_pos d) i j).2.2
  | ink i c => rw [interpret37448,interpret37448]
  | marked i q =>
    rw [interpret37448,interpret37448]
    exact m.labels i q
  | neg p ih =>
    rw [interpret37448,interpret37448]
    exact not_congr (ih hd m)
  | conj p q ip iq =>
    rw [depth] at hd
    rw [interpret37448,interpret37448]
    exact and_congr (ip (d := d) (by omega) m) (iq (d := d) (by omega) m)
  | someCell p ih =>
    rw [depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [gapSize] at m
      rw [interpret37448,interpret37448]
      have g : depth p ≤ d := by omega
      constructor
      · rintro ⟨v,hv⟩
        obtain ⟨w,h⟩ := m.forth v
        exact ⟨w,(ih g h).mp hv⟩
      rintro ⟨w,hw⟩
      obtain ⟨v,h⟩ := m.symm.forth w
      exact ⟨v,(ih g h.symm).mpr hw⟩

theorem base_rect : BaseRect := by
  intro s p b
  let d := depth p
  let D := gapSize d
  obtain ⟨C,bound⟩ := state_size s D d
  refine ⟨C,?_⟩
  intro h hh
  apply by_type (bound h hh) (state D d)
  intro x y g z
  have m := state_game g z (le_refl D)
  have e := compare_matrix p (le_refl d) m
  cases b
  · exact fun h => fun k => h (e.mpr k)
  exact e.mp

end GridTower

-- TowerGrowth
namespace GridTower

def width : ℕ → ℕ → ℕ
  | 0, h => h
  | j+1, h => width j h * 2^(width j h)

-- The convention in which the first row of bits has no repeated blocks.
def width₁ : ℕ → ℕ → ℕ
  | 0, h => h
  | j+1, h => width j (2^h)

theorem width₁_step (j h : ℕ) :
    width₁ (j+2) h = width₁ (j+1) h * 2^(width₁ (j+1) h) := rfl

private theorem twice_le_pow (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem tower_strict (j : ℕ) {a b : ℕ} (h : a < b) :
    tower37448 j a < tower37448 j b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [tower37448, tower37448]
    exact Nat.pow_lt_pow_right (by decide) ih

theorem tower_mono (j : ℕ) {a b : ℕ} (h : a ≤ b) :
    tower37448 j a ≤ tower37448 j b := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strict j h)

theorem tower_shift (j h : ℕ) : tower37448 j (2^h) = tower37448 (j+1) h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (fun n : ℕ => (2 : ℕ)^n) ih

theorem width_pos (j : ℕ) {h : ℕ} (hh : 0 < h) : 0 < width j h := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    exact Nat.mul_pos ih (Nat.pow_pos (by decide : 0 < 2))

theorem width_lower (j : ℕ) {h : ℕ} (hh : 0 < h) : tower37448 j h ≤ width j h := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [tower37448, width]
    have hp : 1 ≤ width j h := width_pos j hh
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) ih
    have hm := Nat.mul_le_mul hp he
    rwa [Nat.one_mul] at hm

theorem width_upper (j h : ℕ) : 2 * width j h ≤ tower37448 j (2*h) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [width, tower37448, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (twice_le_pow _))
    rw [← Nat.pow_add, ← Nat.two_mul]
    exact Nat.pow_le_pow_right (by decide) ih

theorem width₁_lower (j : ℕ) (h : ℕ) : tower37448 j h ≤ width₁ j h := by
  cases j with
  | zero => exact Nat.le_refl _
  | succ j =>
    rw [width₁, ← tower_shift]
    exact width_lower j (Nat.pow_pos (by decide))

theorem width₁_le (j : ℕ) {h : ℕ} (hh : 0 < h) : width₁ j h ≤ width j h := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    cases j with
    | zero =>
      have hl := Nat.mul_le_mul_right (2^h) (show 1 ≤ h from hh)
      rw [Nat.one_mul] at hl
      exact hl
    | succ j =>
      rw [width₁_step, width]
      exact Nat.mul_le_mul ih (Nat.pow_le_pow_right (by decide) ih)

theorem growth (j : ℕ) :
    ∃ C N : ℕ, 0 < C ∧ ∀ h, N ≤ h →
      tower37448 j (h / C) ≤ width j h ∧ width j h ≤ tower37448 j (C * h) := by
  refine ⟨2, 1, by decide, ?_⟩
  intro h hh
  have hupper := width_upper j h
  exact ⟨Nat.le_trans (tower_mono j (Nat.div_le_self h 2)) (width_lower j hh), by omega⟩

theorem growth₁ (j : ℕ) :
    ∃ C N : ℕ, 0 < C ∧ ∀ h, N ≤ h →
      tower37448 j (h / C) ≤ width₁ j h ∧ width₁ j h ≤ tower37448 j (C * h) := by
  refine ⟨2, 1, by decide, ?_⟩
  intro h hh
  have hupper := width_upper j h
  have hle := width₁_le j hh
  exact ⟨Nat.le_trans (tower_mono j (Nat.div_le_self h 2)) (width₁_lower j h), by omega⟩

theorem tower_gap (j C N : ℕ) :
    ∃ h, N ≤ h ∧ tower37448 j (C*h) < tower37448 (j+1) h := by
  let t := C + N + 1
  have ht : C < t := by omega
  have hp := twice_le_pow t
  refine ⟨t+t, by omega, ?_⟩
  rw [← tower_shift]
  apply tower_strict
  rw [Nat.pow_add, Nat.mul_add, ← Nat.two_mul, ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by omega : 2*C < 2^t) (by omega : 0 < t))
    (Nat.mul_le_mul_left _ (by omega))

theorem gap (j C N : ℕ) : ∃ h, N ≤ h ∧ tower37448 j (C*h) < width (j+1) h := by
  obtain ⟨h, hn, he⟩ := tower_gap j C (N+1)
  exact ⟨h, by omega, Nat.lt_of_lt_of_le he (width_lower _ (by omega))⟩

theorem gap₁ (j C N : ℕ) : ∃ h, N ≤ h ∧ tower37448 j (C*h) < width₁ (j+1) h := by
  obtain ⟨h, hn, he⟩ := tower_gap j C N
  exact ⟨h, hn, Nat.lt_of_lt_of_le he (width₁_lower _ h)⟩

end GridTower

-- TowerMatch
namespace GridTower

variable {h w r : ℕ}

def Match (l u : ℕ) (x : Cell37448 h w) (y : Cell37448 h (w+1)) : Prop :=
  x.1 = y.1 ∧ ((x.2.val < l ∧ y.2.val = x.2.val) ∨
    (u ≤ x.2.val ∧ y.2.val = x.2.val+1))

def Link (l u : ℕ) (e : Fin r → Cell37448 h w) (f : Fin r → Cell37448 h (w+1)) : Prop :=
  ∀ i, Match l u (e i) (f i)

variable {e : Fin r → Cell37448 h w} {f : Fin r → Cell37448 h (w+1)}
  {l u t : ℕ}

theorem add_link (m : Link l u e f) {a b : ℕ} (la : l ≤ a) (bu : b ≤ u)
    {x : Cell37448 h w} {y : Cell37448 h (w+1)} (xy : Match a b x y) :
    Link a b (Fin.cases x e) (Fin.cases y f) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using xy
  simp only [Fin.cases_succ]
  obtain ⟨rj,hj⟩ := m j
  exact ⟨rj,by omega⟩

def Nearby (t : ℕ) (e : Fin r → Cell37448 h w) (f : Fin r → Cell37448 h (w+1)) :=
  ∃ l u, u ≤ w ∧ l+t ≤ u ∧ Link l u e f

theorem forth (m : Nearby (2*t+1) e f) (x : Cell37448 h w) :
    ∃ y : Cell37448 h (w+1), Nearby t (Fin.cases x e) (Fin.cases y f) := by
  obtain ⟨l,u,uw,g,b⟩ := m
  by_cases q : x.2.val < l+t
  · refine ⟨(x.1,⟨x.2.val,by omega⟩),l+t,u,uw,by omega,?_⟩
    exact add_link b (by omega) (Nat.le_refl _) ⟨rfl,Or.inl ⟨q,rfl⟩⟩
  refine ⟨(x.1,⟨x.2.val+1,by omega⟩),l,l+t,by omega,(Nat.le_refl _),?_⟩
  exact add_link b (Nat.le_refl _) (by omega) ⟨rfl,Or.inr ⟨by omega,rfl⟩⟩

theorem back (m : Nearby (2*t+1) e f) (y : Cell37448 h (w+1)) :
    ∃ x : Cell37448 h w, Nearby t (Fin.cases x e) (Fin.cases y f) := by
  obtain ⟨l,u,uw,g,b⟩ := m
  by_cases q : y.2.val ≤ l+t
  · refine ⟨(y.1,⟨y.2.val,by omega⟩),l+t+1,u,uw,by omega,?_⟩
    exact add_link b (by omega) (Nat.le_refl _) ⟨rfl,Or.inl ⟨by dsimp; omega,rfl⟩⟩
  refine ⟨(y.1,⟨y.2.val-1,by omega⟩),l,l+t,by omega,(Nat.le_refl _),?_⟩
  exact add_link b (Nat.le_refl _) (by omega) ⟨rfl,Or.inr ⟨by dsimp; omega,by dsimp; omega⟩⟩

end GridTower

-- TowerFirst
namespace GridTower

variable {h w r : ℕ} {e : Fin r → Cell37448 h w} {f : Fin r → Cell37448 h (w+1)}

def budget : {r : ℕ} → Matrix37448 1 0 r → ℕ
  | _, .neg p => budget p
  | _, .conj p q => budget p + budget q
  | _, .someCell p => 2*budget p + 1
  | _, _ => 1

theorem weaken {a b : ℕ} (m : Nearby a e f) (h : b ≤ a) : Nearby b e f := by
  obtain ⟨l,u,g,s,t⟩ := m
  exact ⟨l,u,g,by omega,t⟩

theorem fixed (m : Nearby 1 e f) (i j : Fin r) :
    ((e i).1 = (f i).1) ∧ ((e j).1 = (f j).1) ∧
    ((e i).2 = (e j).2 ↔ (f i).2 = (f j).2) ∧
    ((e i).2.val + 1 = (e j).2.val ↔ (f i).2.val + 1 = (f j).2.val) := by
  obtain ⟨l,u,_,gap,a⟩ := m
  obtain ⟨ri,ci⟩ := a i
  obtain ⟨rj,cj⟩ := a j
  exact ⟨ri,rj,by omega,by omega⟩

theorem indist (p : Matrix37448 1 0 r) (m : Nearby (budget p) e f) :
    interpret37448 (fun _ => 0) Fin.elim0 p e ↔
      interpret37448 (fun _ => 0) Fin.elim0 p f := by
  induction p with
  | same i j =>
    obtain ⟨a,b,c,_⟩ := fixed (by simpa [budget] using m) i j (e := e) (f := f)
    rw [interpret37448,interpret37448,Prod.ext_iff,Prod.ext_iff,a,b,c]
  | right i j =>
    obtain ⟨a,b,_,d⟩ := fixed (by simpa [budget] using m) i j (e := e) (f := f)
    rw [interpret37448,interpret37448,a,b,d]
  | down i j =>
    obtain ⟨a,b,c,_⟩ := fixed (by simpa [budget] using m) i j (e := e) (f := f)
    rw [interpret37448,interpret37448,a,b,c]
  | ink i c =>
    rw [interpret37448,interpret37448]
  | marked _ j => exact Fin.elim0 j
  | neg p ih =>
    rw [interpret37448,interpret37448]
    exact not_congr (ih (by simpa [budget] using m))
  | conj p q ip iq =>
    rw [budget] at m
    rw [interpret37448,interpret37448]
    exact and_congr (ip (weaken m (by omega))) (iq (weaken m (by omega)))
  | someCell p ih =>
    rw [budget] at m
    rw [interpret37448,interpret37448]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,xy⟩ := forth m x
      exact ⟨y,(ih xy).mp hx⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,xy⟩ := back m y
    exact ⟨x,(ih xy).mpr hy⟩

theorem bounded {F : ℕ → ℕ} (q : Sentence37448 1 true 0 0) (hq : defines37448 q F) :
    ∃ N, ∀ h : ℕ, 0 < h → F h ≤ N := by
  cases q with
  | body p =>
    refine ⟨budget p,?_⟩
    intro h hh
    by_contra! g
    have z := (hq h (F h) hh (by omega)).mpr rfl
    have m : Nearby (budget p) (h := h) (w := F h) (r := 0) Fin.elim0 Fin.elim0 :=
      ⟨0,F h,by omega,by omega,fun i => Fin.elim0 i⟩
    rw [holds37448] at z
    have y := (indist p m).mp z
    have bad := (hq h (F h+1) hh (by omega)).mp (by rwa [holds37448])
    omega

end GridTower

-- TowerLocalFO
namespace GridTower.LocalFO

open Matrix37448
abbrev M (s r : ℕ) := Matrix37448 1 s r

variable {s r h w : ℕ} {D : Image37448 h w 1}
  {U : Fin s → Set (Cell37448 h w)} {v : Fin r → Cell37448 h w}

def imp (p q : M s r) : M s r := neg (conj p (neg q))
def iffM (p q : M s r) : M s r := conj (imp p q) (imp q p)
def orM (p q : M s r) : M s r := imp (neg p) q
def allM (p : M s (r+1)) : M s r := neg (someCell (neg p))

theorem ev_neg (p : M s r) :
    interpret37448 D U (neg p) v ↔ ¬ interpret37448 D U p v := by rw [interpret37448]
theorem ev_conj (p q : M s r) :
    interpret37448 D U (conj p q) v ↔ interpret37448 D U p v ∧ interpret37448 D U q v :=
  by rw [interpret37448]
theorem ev_imp (p q : M s r) :
    interpret37448 D U (imp p q) v ↔ (interpret37448 D U p v → interpret37448 D U q v) := by
  simp [imp, ev_neg, ev_conj]
theorem ev_iff (p q : M s r) :
    interpret37448 D U (iffM p q) v ↔ (interpret37448 D U p v ↔ interpret37448 D U q v) := by
  rw [iffM, ev_conj, ev_imp, ev_imp ]
  exact iff_iff_implies_and_implies.symm
theorem ev_or (p q : M s r) :
    interpret37448 D U (orM p q) v ↔ (interpret37448 D U p v ∨ interpret37448 D U q v) := by
  rw [orM, ev_imp, ev_neg]
  exact ⟨fun f => or_iff_not_imp_left.mpr f, fun h => or_iff_not_imp_left.mp h⟩
theorem ev_all (p : M s (r+1)) :
    interpret37448 D U (allM p) v ↔
      ∀ z, interpret37448 D U p (Fin.cases z v) := by
  simp [allM, interpret37448]

def top (i : Fin r) : M s r := neg (someCell (down 0 i.succ))
def allTop (p : M s (r+1)) : M s r := allM (imp (top 0) p)
def exTop (p : M s (r+1)) : M s r := someCell (conj (top 0) p)
def vert (b : Fin s) : M s 0 :=
  allM (allM (imp (down 0 1) (iffM (marked 0 b) (marked 1 b))))

def cell (hh : 0 < h) (x : ℕ) (hx : x < w) : Cell37448 h w := (⟨0, hh⟩, ⟨x, hx⟩)
def read (hh : 0 < h) (S : Set (Cell37448 h w)) (x : ℕ) : Prop :=
  ∃ hx : x < w, cell hh x hx ∈ S

theorem read_eq (hh : 0 < h) (S : Set (Cell37448 h w)) (x : ℕ) (hx : x < w) :
    (cell hh x hx ∈ S) ↔ read hh S x :=
  ⟨fun h => ⟨hx,h⟩, fun ⟨_,h⟩ => h⟩

theorem ev_top (i : Fin r) : interpret37448 D U (top i) v ↔ (v i).1.val = 0 := by
  simp only [top, interpret37448, Fin.cases_zero, Fin.cases_succ]
  constructor
  · intro hn
    by_contra hne
    exact hn ⟨(⟨(v i).1.val-1, by omega⟩, (v i).2), rfl,
      Nat.sub_add_cancel (by omega)⟩
  · rintro h0 ⟨a, _, ha⟩
    omega

theorem ev_allTop (hh : 0 < h) (p : M s (r+1)) :
    interpret37448 D U (allTop p) v ↔
      ∀ x (hx : x < w), interpret37448 D U p (Fin.cases (cell hh x hx) v) := by
  simp only [allTop, ev_all, ev_imp, ev_top, Fin.cases_zero]
  constructor
  · exact fun f x hx => f (cell hh x hx) rfl
  · rintro f ⟨⟨x,hx⟩,⟨y,hy⟩⟩ (e : x = 0)
    subst x
    exact f y hy

theorem ev_exTop (hh : 0 < h) (p : M s (r+1)) :
    interpret37448 D U (exTop p) v ↔
      ∃ x, ∃ hx : x < w, interpret37448 D U p (Fin.cases (cell hh x hx) v) := by
  rw [exTop, interpret37448]
  simp only [ev_conj, ev_top, Fin.cases_zero]
  constructor
  · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩, (e : x = 0), h⟩
    subst x
    exact ⟨y,hy,h⟩
  · exact fun ⟨x,hx,h⟩ => ⟨cell hh x hx,rfl,h⟩

theorem ev_vert (hh : 0 < h) (b : Fin s) :
    interpret37448 D U (vert b) Fin.elim0 ↔
      ∀ z, z ∈ U b ↔ read hh (U b) z.2.val := by
  simp only [vert, ev_all, ev_imp, ev_iff, interpret37448, Fin.cases_zero]
  change (∀ a b' : Cell37448 h w, b'.2 = a.2 ∧ b'.1.val+1 = a.1.val →
    (b' ∈ U b ↔ a ∈ U b)) ↔ _
  constructor
  · intro f z
    obtain ⟨⟨i,hi⟩,⟨x,hx⟩⟩ := z
    induction i with
    | zero => exact read_eq hh _ _ _
    | succ i ih =>
      exact (f (⟨i+1,hi⟩,⟨x,hx⟩) (⟨i,by omega⟩,⟨x,hx⟩) ⟨rfl,rfl⟩).symm.trans
        (ih (by omega))
  · intro f a b' e
    rw [f b', f a, e.1]

end GridTower.LocalFO

-- TowerLocalSpan
namespace GridTower.LocalFO
open Matrix37448

variable {s r h w : ℕ} {D : Image37448 h w 1}
  {U : Fin s → Set (Cell37448 h w)} {v : Fin r → Cell37448 h w}

theorem ev_mark (i : Fin r) (b : Fin s) :
    interpret37448 D U (marked i b) v ↔ v i ∈ U b := by rw [interpret37448]
theorem ev_same (i j : Fin r) :
    interpret37448 D U (same i j) v ↔ v i = v j := by rw [interpret37448]
theorem ev_right (i j : Fin r) :
    interpret37448 D U (right i j) v ↔
      (v i).1 = (v j).1 ∧ (v i).2.val+1 = (v j).2.val := by rw [interpret37448]
theorem eq_cell {hh : 0 < h} {x y : ℕ} {hx : x < w} {hy : y < w} :
    cell hh x hx = cell hh y hy ↔ x = y := by simp [cell]

def spanM (I : Fin s) : M s 2 :=
  conj (marked 0 I) (allTop
    (iffM (marked 0 I)
      (orM (same 0 2) (exTop
        (conj (right 0 1) (conj (marked 0 I) (neg (same 0 2))))))))

def seg (x n : ℕ) : Set (Cell37448 h w) :=
  {z | x ≤ z.2.val ∧ z.2.val < x+n}

theorem chain (S : ℕ → Prop) {x y : ℕ} (hx : x < w) (hy : y < w) :
    (S y ∧ ∀ i < w, S i ↔ i = x ∨ (∃ j < w, j+1=i ∧ S j ∧ j ≠ y)) ↔
    x ≤ y ∧ ∀ i < w, S i ↔ x ≤ i ∧ i ≤ y := by
  constructor
  · rintro ⟨hs,step⟩
    have hreach (i : ℕ) (hi : i < w) (g : S i) : x ≤ i := by
      induction i with
      | zero =>
        rcases (step 0 hi).mp g with e | ⟨j,_,e,_⟩ <;> omega
      | succ i ih =>
        rcases (step _ hi).mp g with e | ⟨j,_,e,hj,_⟩
        · omega
        obtain rfl : j = i := by omega
        exact Nat.le_succ_of_le (ih (by omega) hj)
    have hxy := hreach y hy hs
    refine ⟨hxy, ?_⟩
    intro i hi
    induction i with
    | zero =>
      rw [step _ hi]
      constructor
      · rintro (e | ⟨j,_,e,_⟩) <;> omega
      · intro h
        exact Or.inl (by omega)
    | succ i ih =>
      rw [step _ hi]
      constructor
      · rintro (e | ⟨j,_,e,hj,hn⟩)
        · omega
        obtain rfl : j = i := by omega
        have := (ih (by omega)).mp hj
        omega
      · intro h
        by_cases e : i+1=x
        · exact Or.inl e
        exact Or.inr ⟨i,by omega,rfl,(ih (by omega)).mpr (by omega),by omega⟩
  · rintro ⟨hxy,hs⟩
    refine ⟨(hs y hy).mpr (by omega), ?_⟩
    intro i hi
    rw [hs _ hi]
    constructor
    · intro h
      by_cases e : i=x
      · exact Or.inl e
      exact Or.inr ⟨i-1,by omega,by omega,(hs _ (by omega : i-1 < w)).mpr (by omega),by omega⟩
    · rintro (e | ⟨j,hj,e,g,hn⟩)
      · omega
      have := (hs j hj).mp g
      omega

theorem ev_span (hh : 0 < h) (b : Fin s) {x y : ℕ} (hx : x < w) (hy : y < w) :
    interpret37448 D U (spanM b)
      (Fin.cases (cell hh y hy) (Fin.cases (cell hh x hx) Fin.elim0)) ↔
    x ≤ y ∧ ∀ i < w, read hh (U b) i ↔ x ≤ i ∧ i ≤ y := by
  rw [← chain (read hh (U b)) hx hy]
  simp only [spanM, ev_conj, ev_allTop hh, ev_iff, ev_or, ev_exTop hh,
    ev_neg, ev_same, ev_mark, ev_right, Fin.cases_zero,
    show (1 : Fin 4) = (0 : Fin 3).succ by rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ by rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ by rfl,
    show (1 : Fin 2) = (0 : Fin 1).succ by rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ by rfl,
    Fin.cases_succ, eq_cell, read_eq]
  simp [cell, and_left_comm, and_comm]

theorem seg_span (hh : 0 < h) (b : Fin s) {x y : ℕ} (hx : x < w) (hy : y < w) :
    (interpret37448 D U (vert b) Fin.elim0 ∧
      interpret37448 D U (spanM b)
        (Fin.cases (cell hh y hy) (Fin.cases (cell hh x hx) Fin.elim0))) ↔
    x ≤ y ∧ U b = seg x (y+1-x) := by
  rw [ev_vert hh, ev_span hh _ hx hy]
  constructor
  · rintro ⟨hc,hxy,hs⟩
    refine ⟨hxy, Set.ext fun z => ?_⟩
    rw [hc z, hs _ z.2.isLt]
    change _ ↔ x ≤ z.2.val ∧ z.2.val < x + (y+1-x)
    omega
  · rintro ⟨hxy,e⟩
    rw [e]
    refine ⟨?_,hxy,?_⟩
    · intro z
      rw [← read_eq hh _ _ z.2.isLt]
      rfl
    · intro i hi
      rw [← read_eq hh _ _ hi]
      change (x ≤ i ∧ i < x + (y+1-x)) ↔ _
      omega

end GridTower.LocalFO

-- TowerFlat
namespace GridTower

def start (E : ℕ → Prop) (x : ℕ) : Prop := x = 0 ∨ E (x-1)

def Flat (L w : ℕ) (E B C : ℕ → Prop) : Prop :=
  E (w-1) ∧ ∀ x < w,
    (E x ↔ (if x < L then x+1=L else start E (x+1-L))) ∧
    (x < L → ¬ B x) ∧ (start E x → C x) ∧
    (x+1 < w ∧ ¬ E x → (C (x+1) ↔ B x ∧ C x)) ∧
    (E x → (B x ∧ C x ↔ x+1=w)) ∧
    (x+L < w → (B (x+L) ↔ ¬ (B x ↔ C x)))

namespace Flat

variable {L w : ℕ} {E B C : ℕ → Prop}

private theorem atEnd (f : Flat L w E B C) (j i : ℕ) (hi : i < L)
    (hw : L*j+i < w) : E (L*j+i) ↔ i+1=L := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at hw ⊢
    rw [(f.2 i hw).1, ite_eq_left hi]
  | succ j ih =>
    rw [Nat.mul_succ] at hw ⊢
    rw [(f.2 _ hw).1, ite_eq_right (by omega : ¬ L*j+L+i < L), start,
      show L*j+L+i+1-L = L*j+i+1 by omega]
    simpa using ih (by omega)

private theorem atStart (f : Flat L w E B C) (hL : 0 < L) (j : ℕ)
    (hw : L*j < w) : start E (L*j) := by
  cases j with
  | zero => exact Or.inl (Nat.mul_zero _)
  | succ j =>
    rw [Nat.mul_succ] at hw ⊢
    right
    rw [show L*j+L-1 = L*j+(L-1) by omega]
    exact (f.atEnd j (L-1) (by omega) (by omega)).mpr (by omega)

def digit (i j : ℕ) : Prop := j / 2^i % 2 = 1

def carry (i j : ℕ) : Prop := (j+1) / 2^i = j / 2^i + 1

private theorem step (i j : ℕ) : (j+1) / 2^i = j / 2^i ∨ carry i j := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    unfold carry at *
    simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private theorem nextDigit (i j : ℕ) :
    digit i (j+1) ↔ ¬ (digit i j ↔ carry i j) := by
  have h := step i j
  unfold digit carry at *
  omega

private theorem nextCarry (i j : ℕ) :
    carry (i+1) j ↔ digit i j ∧ carry i j := by
  have h := step i j
  unfold digit carry at *
  simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private theorem firstCarry (i j : ℕ) (h : j < 2^i) :
    carry i j ↔ j+1 = 2^i := by
  unfold carry
  rw [Nat.div_eq_of_lt h]
  by_cases he : j+1 = 2^i
  · rw [he, Nat.div_self (by omega : 0 < 2^i)]
    simp
  rw [Nat.div_eq_of_lt (by omega : j+1 < 2^i)]
  omega

private theorem values (f : Flat L w E B C) (j i : ℕ) (hi : i < L) (hw : L*j+i < w) :
    (B (L*j+i) ↔ digit i j) ∧ (C (L*j+i) ↔ carry i j) := by
  have go (q : ℕ)
      (bits : ∀ u, u < L → L*q+u < w → (B (L*q+u) ↔ digit u q)) :
      ∀ u, u < L → L*q+u < w → (C (L*q+u) ↔ carry u q) := by
    intro u
    induction u with
    | zero =>
      intro hu hb
      exact iff_of_true ((f.2 _ hb).2.2.1 (f.atStart hu q hb)) (by simp [carry])
    | succ u ih =>
      intro hu hb
      have hu' : u < L := by omega
      have hb' : L*q+u < w := by omega
      have he : ¬ E (L*q+u) := fun e => (Nat.ne_of_lt hu) ((f.atEnd q u hu' hb').mp e)
      exact ((f.2 _ hb').2.2.2.1 ⟨hb, he⟩).trans
        ((and_congr (bits u hu' hb') (ih hu' hb')).trans (nextCarry u q).symm)
  have allBits : ∀ q u, u < L → L*q+u < w → (B (L*q+u) ↔ digit u q) := by
    intro q
    induction q with
    | zero =>
      intro u hu hb
      exact iff_of_false ((f.2 _ hb).2.1 (by simpa using hu)) (by simp [digit])
    | succ q ih =>
      intro u hu hb
      rw [Nat.mul_succ, show L*q+L+u = L*q+u+L by omega] at hb ⊢
      have hb' : L*q+u < w := by omega
      exact ((f.2 _ hb').2.2.2.2.2 hb).trans
        ((not_congr (iff_congr (ih u hu hb') (go q ih u hu hb'))).trans
          (nextDigit u q).symm)
  exact ⟨allBits j i hi hw, go j (allBits j) i hi hw⟩

private theorem overflow (f : Flat L w E B C) (hL : 0 < L) (j : ℕ) (hj : L*(j+1) ≤ w) :
    carry L j ↔ L*(j+1) = w := by
  rw [Nat.mul_succ] at hj ⊢
  have hl : L-1 < L := by omega
  have hb : L*j+(L-1) < w := by omega
  have he := (f.atEnd j (L-1) hl hb).mpr (by omega)
  have bot := (f.2 _ hb).2.2.2.2.1 he
  have bits := f.values j (L-1) hl hb
  have over := nextCarry (L-1) j
  rw [show L-1+1=L by omega] at over
  rw [show L*j+(L-1)+1 = L*j+L by omega] at bot
  exact over.trans ((and_congr bits.1.symm bits.2.symm).trans bot)

private theorem decomp (hL : 0 < L) (x : ℕ) :
    ∃ j i, i < L ∧ x = L*j+i := by
  refine ⟨x/L, x%L, Nat.mod_lt _ hL, ?_⟩
  rw [Nat.add_comm, Nat.mod_add_div]

private theorem necessary (f : Flat L w E B C) (hL : 0 < L) (hw : 0 < w) :
    w = L * 2^L := by
  obtain ⟨j,i,hi,hx⟩ := decomp hL (w-1)
  have he := f.1
  rw [hx] at he
  have hi' := (f.atEnd j i hi (by omega)).mp he
  have eq : L*(j+1) = w := by rw [Nat.mul_succ]; omega
  by_cases less : j < 2^L
  · have hj := (firstCarry L j less).mp ((f.overflow hL j (by omega)).mpr eq)
    rw [← hj, eq]
  have hp : 0 < 2^L := Nat.pow_pos (by decide)
  have hk : 2^L-1+1 = 2^L := by omega
  have hle : L*(2^L-1+1) ≤ w := by
    rw [← eq]
    exact Nat.mul_le_mul_left L (by omega)
  have h := (f.overflow hL (2^L-1) hle).mp ((firstCarry L (2^L-1) (by omega)).mpr hk)
  rwa [hk, eq_comm] at h

private def ends (L x : ℕ) := x % L + 1 = L
private def bits (L x : ℕ) := digit (x % L) (x / L)
private def carries (L x : ℕ) := carry (x % L) (x / L)

private theorem modAt {i : ℕ} (j : ℕ) (hi : i < L) : (L*j+i) % L = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private theorem divAt {i : ℕ} (j : ℕ) (hi : i < L) : (L*j+i) / L = j := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < L), Nat.div_eq_of_lt hi,
    Nat.zero_add]

private theorem startsAt (i j : ℕ) (hi : i < L) (hs : start (ends L) (L*j+i)) :
    i = 0 := by
  rcases hs with hz | hz
  · omega
  by_contra hn
  unfold ends at hz
  rw [show L*j+i-1 = L*j+(i-1) by omega, modAt j (by omega : i-1 < L)] at hz
  omega

private theorem correctEnd (i j : ℕ) (hi : i < L) :
    ends L (L*j+i) ↔ (if L*j+i < L then L*j+i+1=L else start (ends L) (L*j+i+1-L)) := by
  cases j with
  | zero => simp [ends, hi, Nat.mod_eq_of_lt hi]
  | succ j =>
    rw [Nat.mul_succ, ite_eq_right (by omega : ¬ L*j+L+i < L),
      show L*j+L+i+1-L = L*j+i+1 by omega, start]
    simp only [ends, ← Nat.mul_succ, modAt _ hi, Nat.add_sub_cancel,
      Nat.succ_ne_zero, false_or]

private theorem sufficient (hL : 0 < L) : Flat L (L*2^L) (ends L) (bits L) (carries L) := by
  have hp : 0 < 2^L := Nat.pow_pos (by decide)
  constructor
  · unfold ends
    have he : L*2^L = L*(2^L-1)+L := by
      rw [← Nat.mul_succ, show ((2 : ℕ)^L-1).succ = 2^L by omega]
    rw [he, show L*(2^L-1)+L-1 = L*(2^L-1)+(L-1) by omega,
      modAt _ (by omega : L-1 < L)]
    omega
  intro x hx
  obtain ⟨j,i,hi,rfl⟩ := decomp hL x
  refine ⟨correctEnd i j hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp [bits, digit, Nat.div_eq_of_lt h]
  · intro h
    have := startsAt i j hi h
    rw [carries, modAt _ hi, divAt _ hi, this]
    simp [carry]
  · rintro ⟨_, he⟩
    unfold ends at he
    rw [modAt _ hi] at he
    have hil : i+1 < L := by omega
    rw [Nat.add_assoc]
    simp only [bits, carries, modAt _ hi, divAt _ hi, modAt _ hil, divAt _ hil]
    exact nextCarry i j
  · intro he
    unfold ends at he
    rw [modAt _ hi] at he
    have hj : j < 2^L := by
      by_contra hn
      have := Nat.mul_le_mul_left L (by omega : 2^L ≤ j)
      omega
    simp only [bits, carries, modAt _ hi, divAt _ hi]
    rw [← nextCarry, he, firstCarry _ _ hj, Nat.add_assoc, he, ← Nat.mul_succ]
    exact ⟨fun h => congrArg (L * ·) h, Nat.eq_of_mul_eq_mul_left hL⟩
  · intro _
    rw [show L*j+i+L = L*(j+1)+i by rw [Nat.mul_succ]; omega]
    simp only [bits, carries, modAt _ hi, divAt _ hi]
    exact nextDigit i j

end Flat

theorem flat {L w : ℕ} (hL : 0 < L) (hw : 0 < w) :
    (∃ E B C : ℕ → Prop, Flat L w E B C) ↔ w = L * 2^L := by
  constructor
  · rintro ⟨E,B,C,f⟩
    exact f.necessary hL hw
  · rintro rfl
    exact ⟨_, _, _, Flat.sufficient hL⟩

end GridTower

-- TowerLocalBits
namespace GridTower.LocalFO
open Matrix37448

variable {s r h w : ℕ} {D : Image37448 h w 1}
  {U : Fin s → Set (Cell37448 h w)} {v : Fin r → Cell37448 h w}

def first (i : Fin r) : M s r := neg (exTop (right 0 i.succ))
def after (i : Fin r) : M s r := exTop (right i.succ 0)
def nextBit (i : Fin r) (b : Fin s) : M s r :=
  exTop (conj (right i.succ 0) (marked 0 b))
def beginBit (i : Fin r) (b : Fin s) : M s r :=
  orM (first i) (exTop (conj (right 0 i.succ) (marked 0 b)))

theorem ev_first (hh : 0 < h) (i : Fin r) :
    interpret37448 D U (first i) v ↔ ((v i).1.val = 0 → (v i).2.val = 0) := by
  simp only [first, ev_neg, ev_exTop hh, ev_right, Fin.cases_zero, Fin.cases_succ, cell]
  constructor
  · intro g e
    by_contra hn
    exact g ⟨(v i).2.val-1,by omega,Fin.ext e.symm,Nat.sub_add_cancel (by omega)⟩
  · rintro g ⟨x,_,he,eq⟩
    have := g (congrArg Fin.val he.symm)
    omega

theorem ev_after (hh : 0 < h) (i : Fin r) :
    interpret37448 D U (after i) v ↔ (v i).1.val = 0 ∧ (v i).2.val+1 < w := by
  simp only [after, ev_exTop hh, ev_right, Fin.cases_zero, Fin.cases_succ, cell]
  exact ⟨fun ⟨x,hx,he,e⟩ => ⟨congrArg Fin.val he,e.symm ▸ hx⟩,
    fun ⟨he,e⟩ => ⟨_,e,Fin.ext he,rfl⟩⟩

theorem ev_nextBit (hh : 0 < h) (i : Fin r) (b : Fin s) :
    interpret37448 D U (nextBit i b) v ↔
      (v i).1.val = 0 ∧ read hh (U b) ((v i).2.val+1) := by
  simp only [nextBit, ev_exTop hh, ev_conj, ev_right, ev_mark, Fin.cases_zero,
    Fin.cases_succ]
  constructor
  · rintro ⟨x,hx,⟨he,eq⟩,hm⟩
    change (v i).2.val+1 = x at eq
    subst x
    exact ⟨congrArg Fin.val he,hx,hm⟩
  · rintro ⟨he,hx,hm⟩
    exact ⟨_,hx,⟨Fin.ext he,rfl⟩,hm⟩

theorem ev_beginBit (hh : 0 < h) (i : Fin r) (b : Fin s) :
    interpret37448 D U (beginBit i b) v ↔
      ((v i).1.val = 0 → start (read hh (U b)) (v i).2.val) := by
  simp only [beginBit, ev_or, ev_first hh, ev_exTop hh, ev_conj, ev_right,
    ev_mark, Fin.cases_zero, Fin.cases_succ]
  constructor
  · rintro (f | ⟨x,hx,⟨_,eq⟩,hm⟩) he
    · exact Or.inl (f he)
    change x+1 = (v i).2.val at eq
    exact Or.inr (by rw [← eq]; exact ⟨hx,hm⟩)
  · intro f
    by_cases h0 : (v i).1.val = 0
    · rcases f h0 with e | ⟨hx,hm⟩
      · exact Or.inl (fun _ => e)
      by_cases e : (v i).2.val = 0
      · exact Or.inl (fun _ => e)
      exact Or.inr ⟨_,hx,⟨Fin.ext h0.symm,Nat.sub_add_cancel (by omega)⟩,hm⟩
    exact Or.inl (fun h => (h0 h).elim)

def localM : M 4 1 :=
  conj (imp (neg (after 0)) (marked 0 1))
  (conj (imp (marked 0 0) (conj (iffM (marked 0 1) (neg (nextBit 0 0))) (neg (marked 0 2))))
  (conj (imp (beginBit 0 1) (marked 0 3))
  (conj (imp (conj (after 0) (neg (marked 0 1)))
    (iffM (nextBit 0 3) (conj (marked 0 2) (marked 0 3))))
    (imp (marked 0 1) (iffM (conj (marked 0 2) (marked 0 3)) (neg (after 0)))))))

def checkM : M 5 2 :=
  conj (iffM (marked 0 2) (beginBit 1 2))
    (imp (after 0) (iffM (nextBit 0 3) (neg (iffM (marked 1 3) (marked 1 4)))))

def Rules (w : ℕ) (P E B C : ℕ → Prop) : Prop :=
  ∀ x < w, (¬ x+1 < w → E x) ∧
    (P x → (E x ↔ ¬ P (x+1)) ∧ ¬ B x) ∧
    (start E x → C x) ∧
    (x+1 < w ∧ ¬ E x → (C (x+1) ↔ B x ∧ C x)) ∧
    (E x → (B x ∧ C x ↔ ¬ x+1 < w))

def Check (w : ℕ) (E B C : ℕ → Prop) (x y : ℕ) : Prop :=
  (E y ↔ start E x) ∧ (y+1 < w → (B (y+1) ↔ ¬ (B x ↔ C x)))

theorem ev_local {U : Fin 4 → Set (Cell37448 h w)} (hh : 0 < h) :
    interpret37448 D U (allTop localM) Fin.elim0 ↔
      Rules w (read hh (U 0)) (read hh (U 1)) (read hh (U 2)) (read hh (U 3)) := by
  simp only [localM, ev_allTop hh, ev_conj, ev_neg, ev_iff, ev_imp, ev_mark,
    ev_after hh, ev_nextBit hh, ev_beginBit hh, Fin.cases_zero, read_eq]
  simp [Rules,cell]

theorem ev_check {U : Fin 4 → Set (Cell37448 h w)} (hh : 0 < h)
    (I : Set (Cell37448 h w)) {x y : ℕ} (hx : x < w) (hy : y < w) :
    interpret37448 D (Fin.cases I U) checkM
      (Fin.cases (cell hh y hy) (Fin.cases (cell hh x hx) Fin.elim0)) ↔
      Check w (read hh (U 1)) (read hh (U 2)) (read hh (U 3)) x y := by
  simp only [checkM, ev_conj, ev_neg, ev_iff, ev_imp, ev_mark, ev_after hh, ev_nextBit hh,
    ev_beginBit hh, Fin.cases_zero, show (1 : Fin 2) = (0 : Fin 1).succ by rfl,
    Fin.cases_succ, read_eq]
  simp [Check, cell]
  exact Iff.rfl

end GridTower.LocalFO

-- TowerLocalArith
namespace GridTower.LocalFO

variable {L w : ℕ} {P E B C : ℕ → Prop}

def Tests (L w : ℕ) (E B C : ℕ → Prop) : Prop :=
  ∀ x, x+L ≤ w → Check w E B C x (x+L-1)

theorem rules_flat (hL : 0 < L) (hw : 0 < w)
    (hp : ∀ i, P i ↔ i < L) (r : Rules w P E B C) (t : Tests L w E B C) :
    Flat L w E B C := by
  refine ⟨(r (w-1) (by omega)).1 (by omega), ?_⟩
  intro x hx
  obtain ⟨_,f,g,h,i⟩ := r x hx
  refine ⟨?_, fun h => (f ((hp x).mpr h)).2, g, h, ?_, ?_⟩
  · split
    next hlt =>
      rw [(f ((hp x).mpr hlt)).1, hp]
      omega
    next hge =>
      have eq := (t (x+1-L) (by omega)).1
      rwa [show x+1-L+L-1=x by omega] at eq
  · intro e
    rw [i e]
    omega
  · intro hz
    have eq := (t x (by omega)).2
    rw [show x+L-1+1=x+L by omega] at eq
    exact eq hz

theorem flat_rules (hL : 0 < L) (hw : 0 < w)
    {E' B' C' : ℕ → Prop} (e : ∀ x < w, E' x ↔ E x)
    (b : ∀ x < w, B' x ↔ B x) (c : ∀ x < w, C' x ↔ C x)
    (hp : ∀ i, P i ↔ i < L) (f : Flat L w E B C) :
    Rules w P E' B' C' ∧ Tests L w E' B' C' := by
  have st (x : ℕ) (hx : x < w) : start E' x ↔ start E x := by
    rw [start,start,e _ (by omega)]
  constructor
  · intro x hx
    obtain ⟨f₁,f₂,f₃,f₄,f₅,_⟩ := f.2 x hx
    rw [st x hx, e x hx, b x hx, c x hx, hp x, hp (x+1)]
    refine ⟨?_, ?_, f₃, ?_, ?_⟩
    · intro h
      rw [show x=w-1 by omega]
      exact f.1
    · intro h
      refine ⟨?_,f₂ h⟩
      rw [f₁,ite_eq_left h]
      omega
    · intro h
      rw [c (x+1) h.1]
      exact f₄ h
    · intro h
      rw [f₅ h]
      omega
  · intro x hx
    unfold Check
    rw [show x+L-1+1=x+L by omega,e (x+L-1) (by omega),
      st x (by omega), b x (by omega), c x (by omega)]
    constructor
    · rw [(f.2 (x+L-1) (by omega)).1]
      by_cases hz : x=0
      · subst x
        rw [ite_eq_left (by omega), start]
        simp [Nat.sub_add_cancel hL]
      rw [ite_eq_right (by omega),show x+L-1+1-L=x by omega]
    · intro h
      rw [b (x+L) h]
      exact (f.2 x (by omega)).2.2.2.2.2 h

end GridTower.LocalFO

-- TowerLocalTests
namespace GridTower.LocalFO
open Matrix37448

variable {s h w : ℕ} {D : Image37448 h w 1} {U : Fin s → Set (Cell37448 h w)}

def region (b : Fin s) (extra : M s 2) : M s 0 :=
  conj (vert b) (exTop (exTop (conj (spanM b) extra)))

def ok : M 4 0 := conj (region 0 (first 1)) (allTop localM)
def bad : M 5 0 := region 0 (neg checkM)

theorem ev_region (hh : 0 < h) (b : Fin s) (extra : M s 2) :
    interpret37448 D U (region b extra) Fin.elim0 ↔
    ∃ x n : ℕ, ∃ hn : 0 < n, ∃ hb : x+n ≤ w, U b = seg x n ∧
      interpret37448 D U extra
        (Fin.cases (cell hh (x+n-1) (by omega : x+n-1 < w))
          (Fin.cases (cell hh x (by omega : x < w)) Fin.elim0)) := by
  simp only [region,ev_conj,ev_exTop hh]
  constructor
  · rintro ⟨hc,x,hx,y,hy,hs,he⟩
    obtain ⟨hle,eq⟩ := (seg_span hh b hx hy).mp ⟨hc,hs⟩
    refine ⟨x,y+1-x,by omega,by omega,eq,?_⟩
    simpa only [show x+(y+1-x)-1=y by omega] using he
  · rintro ⟨x,n,hn,hb,eq,he⟩
    have hx : x < w := by omega
    have hy : x+n-1 < w := by omega
    obtain ⟨hc,hs⟩ := (seg_span (D := D) (U := U) hh b hx hy).mpr
      ⟨by omega,by rwa [show x+n-1+1-x=n by omega]⟩
    exact ⟨hc,x,hx,x+n-1,hy,hs,he⟩

theorem ev_ok {U : Fin 4 → Set (Cell37448 h w)} (hh : 0 < h) :
    interpret37448 D U ok Fin.elim0 ↔
    (∃ n : ℕ, 0 < n ∧ n ≤ w ∧ U 0 = seg 0 n) ∧
      Rules w (read hh (U 0)) (read hh (U 1)) (read hh (U 2)) (read hh (U 3)) := by
  rw [ok, ev_conj, ev_region hh, ev_local hh]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨x,n,hn,hb,eq,he⟩
    have hx : x = 0 := (ev_first hh _).mp he rfl
    subst x
    exact ⟨n,hn,by omega,eq⟩
  · rintro ⟨n,hn,hb,eq⟩
    exact ⟨0,n,hn,by omega,eq,(ev_first hh _).mpr (fun _ => rfl)⟩

theorem ev_bad {U : Fin 4 → Set (Cell37448 h w)} (hh : 0 < h)
    (I : Set (Cell37448 h w)) :
    interpret37448 D (Fin.cases I U) bad Fin.elim0 ↔
    ∃ x n : ℕ, 0 < n ∧ x+n ≤ w ∧ I = seg x n ∧
      ¬ Check w (read hh (U 1)) (read hh (U 2)) (read hh (U 3)) x (x+n-1) := by
  rw [bad, ev_region hh]
  constructor
  · rintro ⟨x,n,hn,hb,eq,he⟩
    rw [ev_neg, ev_check hh I] at he
    exact ⟨x,n,hn,hb,eq,he⟩
  · rintro ⟨x,n,hn,hb,eq,he⟩
    refine ⟨x,n,hn,hb,eq,?_⟩
    rw [ev_neg, ev_check hh I]
    exact he

end GridTower.LocalFO

-- TowerSyntax
namespace GridTower

def blank (h w : ℕ) : Image37448 h w 1 := fun _ => 0

namespace Prefix

variable {h w s t r k m n : ℕ} {b : Bool}

abbrev Env (h w s : ℕ) := Fin s → Set (Cell37448 h w)

def reindex (f : Fin s → Fin t) : {r : ℕ} → Matrix37448 1 s r → Matrix37448 1 t r
  | _, .same i j => .same i j
  | _, .right i j => .right i j
  | _, .down i j => .down i j
  | _, .ink i a => .ink i a
  | _, .marked i j => .marked i (f j)
  | _, .neg p => .neg (reindex f p)
  | _, .conj p q => .conj (reindex f p) (reindex f q)
  | _, .someCell p => .someCell (reindex f p)

theorem reindex_iff (f : Fin s → Fin t) (p : Matrix37448 1 s r)
    (U : Env h w t) (e : Fin r → Cell37448 h w) :
    interpret37448 (blank h w) U (reindex f p) e ↔
    interpret37448 (blank h w) (U ∘ f) p e := by
  induction p <;> simp [reindex, interpret37448, Function.comp_apply, *]

def liftMap (g : Fin m → Fin n) (f : Fin s → Fin t) : Fin (m+s) → Fin (n+t) :=
  Fin.addCases (fun i => Fin.castAdd t (g i)) (fun i => Fin.natAdd n (f i))

theorem liftMap_eq (g : Fin m → Fin n) (f : Fin s → Fin t)
    (X : Env h w n) (U : Env h w t) :
    (Fin.addCases X U : Env h w (n+t)) ∘ liftMap g f =
      (Fin.addCases (X ∘ g) (U ∘ f) : Env h w (m+s)) := by
  funext i
  cases i using Fin.addCases <;> simp only [Function.comp_apply, liftMap,
    Fin.addCases_left, Fin.addCases_right]

theorem splitBlock (P : Env h w m → Prop) (Q : Env h w n → Prop) (b : Bool) :
    (let R := fun X : Env h w (m+n) => P (X ∘ Fin.castAdd n) ∧ Q (X ∘ Fin.natAdd m)
     if b then ∃ X, R X else ∀ X, R X) ↔
    (if b then ∃ X, P X else ∀ X, P X) ∧ (if b then ∃ Y, Q Y else ∀ Y, Q Y) := by
  have left (X : Env h w m) (Y : Env h w n) :
      (Fin.addCases X Y : Env h w (m+n)) ∘ Fin.castAdd n = X :=
    by funext i; simp only [Function.comp_apply, Fin.addCases_left]
  have right (X : Env h w m) (Y : Env h w n) :
      (Fin.addCases X Y : Env h w (m+n)) ∘ Fin.natAdd m = Y :=
    by funext i; simp only [Function.comp_apply, Fin.addCases_right]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · intro a
      exact ⟨fun X => (left X (fun _ => ∅)) ▸ (a (Fin.addCases X (fun _ => ∅))).1,
             fun Y => (right (fun _ => ∅) Y) ▸ (a (Fin.addCases (fun _ => ∅) Y)).2⟩
    · exact fun a X => ⟨a.1 _, a.2 _⟩
  · constructor
    · rintro ⟨X,a,c⟩
      exact ⟨⟨_,a⟩,⟨_,c⟩⟩
    · rintro ⟨⟨X,a⟩,⟨Y,c⟩⟩
      refine ⟨Fin.addCases X Y, ?_⟩
      rw [left, right]
      exact ⟨a,c⟩

-- At each level the new block contains the two independent lists of variables.
theorem merge (p : Sentence37448 1 b k s) (q : Sentence37448 1 b k r)
    (f : Fin s → Fin t) (g : Fin r → Fin t) :
    ∃ a : Sentence37448 1 b k t, ∀ h w (U : Env h w t),
      holds37448 (blank h w) a U ↔
        holds37448 (blank h w) p (U ∘ f) ∧ holds37448 (blank h w) q (U ∘ g) := by
  induction p generalizing r t with
  | body p =>
    cases q with
    | body q =>
      refine ⟨.body (.conj (reindex f p) (reindex g q)), ?_⟩
      intro h w U
      simp only [holds37448, interpret37448, reindex_iff]
  | @block b k s m p ih =>
    cases q with
    | block n q =>
      obtain ⟨a, ha⟩ := ih q (liftMap (Fin.castAdd n) f) (liftMap (Fin.natAdd m) g)
      refine ⟨.block (m+n) a, ?_⟩
      intro h w U
      simp only [holds37448, ha, liftMap_eq]
      exact splitBlock (fun X => holds37448 (blank h w) p (Fin.addCases X (U ∘ f)))
        (fun Y => holds37448 (blank h w) q (Fin.addCases Y (U ∘ g))) b

theorem remap (p : Sentence37448 1 b k s) (f : Fin s → Fin t) :
    ∃ q : Sentence37448 1 b k t, ∀ h w (U : Env h w t),
      holds37448 (blank h w) q U ↔ holds37448 (blank h w) p (U ∘ f) := by
  obtain ⟨q,a⟩ := merge p p f f
  exact ⟨q,fun h w U => (a h w U).trans and_self_iff⟩

theorem extend (p : Sentence37448 1 b k s) :
    ∃ q : Sentence37448 1 b (k+1) s, ∀ h w (U : Env h w s),
      holds37448 (blank h w) q U ↔ holds37448 (blank h w) p U := by
  induction p with
  | @body b s p =>
    refine ⟨.block 0 (.body (reindex (Fin.natAdd 0) p)), ?_⟩
    intro h w U
    have e (V : Env h w 0) : (Fin.addCases V U : Env h w (0+s)) ∘ Fin.natAdd 0 = U := by
      funext i
      simp only [Function.comp_apply, Fin.addCases_right]
    cases b <;> simp only [holds37448, reindex_iff, e] <;> simp
  | block n p ih =>
    obtain ⟨q,a⟩ := ih
    refine ⟨.block n q, ?_⟩
    intro h w U
    simp only [holds37448, a]

theorem pad (p : Matrix37448 1 s 0) (b : Bool) (k : ℕ) :
    ∃ q : Sentence37448 1 b k s, ∀ h w (U : Env h w s),
      holds37448 (blank h w) q U ↔ interpret37448 (blank h w) U p Fin.elim0 := by
  induction k with
  | zero => exact ⟨.body p, fun _ _ _ => by rw [holds37448]⟩
  | succ k ih =>
    obtain ⟨q,a⟩ := ih
    obtain ⟨q',a'⟩ := extend q
    exact ⟨q', fun h w U => (a' h w U).trans (a h w U)⟩

theorem dual (p : Sentence37448 1 b k s) :
    ∃ q : Sentence37448 1 (!b) k s, ∀ h w (U : Env h w s),
      holds37448 (blank h w) q U ↔ ¬ holds37448 (blank h w) p U := by
  induction p with
  | body p =>
    exact ⟨.body (.neg p), fun _ _ _ => by simp only [holds37448, interpret37448]⟩
  | @block b k s n p ih =>
    obtain ⟨q,a⟩ := ih
    refine ⟨.block n q, ?_⟩
    intro h w U
    cases b <;> simp [holds37448, a]

def shift : Fin (n+(s+1)) → Fin ((n+1)+s) :=
  Fin.addCases (fun i => Fin.castAdd s i.succ)
    (Fin.cases (Fin.castAdd s (0 : Fin (n+1))) (Fin.natAdd (n+1)))

theorem shift_eq (X : Env h w (n+1)) (U : Env h w s) :
    (Fin.addCases X U : Env h w ((n+1)+s)) ∘ shift =
    (Fin.addCases (X ∘ Fin.succ) (Fin.cases (X 0) U) : Env h w (n+(s+1))) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [Function.comp_apply, shift, Fin.addCases_left]
  | right i =>
    cases i using Fin.cases <;> simp only [Function.comp_apply, shift, Fin.addCases_left,
      Fin.addCases_right, Fin.cases_zero, Fin.cases_succ]

theorem bindOne (p : Sentence37448 1 true (k+1) (s+1)) :
    ∃ q : Sentence37448 1 true (k+1) s, ∀ h w (U : Env h w s),
      holds37448 (blank h w) q U ↔ ∃ I : Set (Cell37448 h w),
        holds37448 (blank h w) p (Fin.cases I U) := by
  cases p with
  | block n p =>
    obtain ⟨q,a⟩ := remap p (shift (s := s) (n := n))
    refine ⟨.block (n+1) q, ?_⟩
    intro h w U
    simp only [holds37448, a, shift_eq, ite_true]
    constructor
    · exact fun ⟨X,hX⟩ => ⟨X 0, X ∘ Fin.succ, hX⟩
    · rintro ⟨I,X,hX⟩
      have e : (Fin.cases I X : Env h w (n+1)) ∘ Fin.succ = X := by
        funext i
        simp only [Function.comp_apply, Fin.cases_succ]
      refine ⟨Fin.cases I X, ?_⟩
      rw [e]
      exact hX

def restrictM (f : Fin s → Fin t) (d : Fin t) :
    {r : ℕ} → Matrix37448 1 s r → Matrix37448 1 t r
  | _, .same i j => .same i j
  | _, .right i j => .right i j
  | _, .down i j => .down i j
  | _, .ink i a => .ink i a
  | _, .marked i j => .marked i (f j)
  | _, .neg p => .neg (restrictM f d p)
  | _, .conj p q => .conj (restrictM f d p) (restrictM f d q)
  | _, .someCell p => .someCell (.conj (.marked 0 d) (restrictM f d p))

def restrictS : {b : Bool} → {k s t : ℕ} → (Fin s → Fin t) → Fin t →
    Sentence37448 1 b k s → Sentence37448 1 b k t
  | _, _, _, _, f, d, .body p => .body (restrictM f d p)
  | _, _, _, _, f, d, .block n p =>
    .block n (restrictS (liftMap id f) (Fin.natAdd n d) p)

theorem zeroEnv (U : Env h w s) :
    (Fin.addCases U Fin.elim0 : Env h w (s+0)) = U := by
  funext i
  change Fin.addCases (motive := fun _ => Set (Cell37448 h w)) U
    (Fin.elim0 : Env h w 0) (Fin.castAdd 0 i) = _
  rw [Fin.addCases_left]

theorem closePair (p : Sentence37448 1 true (k+1) s)
    (q : Sentence37448 1 false (k+1) s) :
    ∃ a : Sentence37448 1 true (k+2) 0, ∀ h w,
      holds37448 (blank h w) a Fin.elim0 ↔ ∃ U : Env h w s,
        holds37448 (blank h w) p U ∧ holds37448 (blank h w) q U := by
  cases p with
  | block n p =>
    obtain ⟨p',hp⟩ := extend p
    obtain ⟨r,hr⟩ := merge p' q id (Fin.natAdd n)
    refine ⟨.block (n+s) r, ?_⟩
    intro h w
    simp only [holds37448, zeroEnv, hr, Function.comp_id, hp, ite_true]
    constructor
    · rintro ⟨X,hX,hq⟩
      refine ⟨X ∘ Fin.natAdd n, ⟨X ∘ Fin.castAdd s, ?_⟩, hq⟩
      have e : (Fin.addCases (X ∘ Fin.castAdd s) (X ∘ Fin.natAdd n) : Env h w (n+s)) = X := by
        funext i
        cases i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right,
          Function.comp_apply]
      rw [e]
      exact hX
    · rintro ⟨U,⟨X,hX⟩,hq⟩
      refine ⟨Fin.addCases X U, hX, ?_⟩
      have e : (Fin.addCases X U : Env h w (n+s)) ∘ Fin.natAdd n = U := by
        funext i
        simp only [Function.comp_apply, Fin.addCases_right]
      change holds37448 (blank h w) q ((Fin.addCases X U : Env h w (n+s)) ∘ Fin.natAdd n)
      rw [e]
      exact hq

end Prefix

open Prefix

def withinGrid {k h w : ℕ} (p : Sentence37448 1 true k 0)
    (I : Set (Cell37448 h w)) : Prop :=
  holds37448 (blank h w) (restrictS Fin.elim0 (0 : Fin 1) p) (fun _ => I)

private theorem checked {k s : ℕ} (p : Sentence37448 1 true k 0)
    (i : Fin s) (test : Matrix37448 1 s 0) :
    ∃ q : Sentence37448 1 true k s, ∀ h w (U : Env h w s),
      holds37448 (blank h w) q U ↔
        interpret37448 (blank h w) U test Fin.elim0 ∧ withinGrid p (U i) := by
  obtain ⟨a,ha⟩ := pad test true k
  obtain ⟨q,hq⟩ := merge a (restrictS Fin.elim0 (0 : Fin 1) p) id (fun _ => i)
  refine ⟨q, ?_⟩
  intro h w U
  rw [hq, Function.comp_id, ha]
  rfl

theorem combineIntervals {j s : ℕ} (p : Sentence37448 1 true (j+1) 0)
    (i : Fin s) (ok : Matrix37448 1 s 0) (bad : Matrix37448 1 (s+1) 0) :
    ∃ q : Sentence37448 1 true (j+2) 0, ∀ h w,
      holds37448 (blank h w) q Fin.elim0 ↔ ∃ U : Env h w s,
        interpret37448 (blank h w) U ok Fin.elim0 ∧ withinGrid p (U i) ∧
        ¬ ∃ I : Set (Cell37448 h w),
          interpret37448 (blank h w) (Fin.cases I U) bad Fin.elim0 ∧ withinGrid p I := by
  obtain ⟨a,ha⟩ := checked p i ok
  obtain ⟨b,hb⟩ := checked p 0 bad
  obtain ⟨c,hc⟩ := bindOne b
  obtain ⟨d,hd⟩ := dual c
  obtain ⟨q,hq⟩ := closePair a d
  refine ⟨q, ?_⟩
  intro h w
  simp only [hq, ha, hd, hc, hb, Fin.cases_zero, and_assoc]

end GridTower

-- TowerSyntaxInterval
namespace GridTower
namespace Prefix

variable {h w x n s t r k : ℕ} {b : Bool}

def move (hb : x+n ≤ w) (z : Cell37448 h n) : Cell37448 h w :=
  (z.1, ⟨x+z.2.val, by omega⟩)

theorem move_inj (hb : x+n ≤ w) (a c : Cell37448 h n) :
    move hb a = move hb c ↔ a = c := by
  simp only [move, Prod.ext_iff, Fin.ext_iff, Nat.add_left_cancel_iff]

theorem move_range (hb : x+n ≤ w) (z : Cell37448 h w) :
    (x ≤ z.2.val ∧ z.2.val < x+n) ↔ ∃ a, move hb a = z := by
  constructor
  · intro hz
    refine ⟨(z.1, ⟨z.2.val-x, by omega⟩), ?_⟩
    apply Prod.ext
    · rfl
    apply Fin.ext
    simp only [move]
    omega
  · rintro ⟨a,rfl⟩
    simp only [move]
    omega

def pull (hb : x+n ≤ w) (U : Env h w s) : Env h n s :=
  fun i z => move hb z ∈ U i

theorem pull_onto (hb : x+n ≤ w) (U : Env h n s) :
    ∃ V : Env h w s, pull hb V = U := by
  refine ⟨fun i z => ∃ a, move hb a = z ∧ a ∈ U i, ?_⟩
  funext i
  apply Set.ext
  intro z
  change (∃ a, move hb a = move hb z ∧ a ∈ U i) ↔ _
  simp only [move_inj, exists_eq_left]

theorem movedCases (hb : x+n ≤ w) (z : Cell37448 h n) (e : Fin r → Cell37448 h n) :
    (Fin.cases (move hb z) (move hb ∘ e) : Fin (r+1) → Cell37448 h w) =
    move hb ∘ (Fin.cases z e : Fin (r+1) → Cell37448 h n) := by
  funext i
  cases i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply]

theorem restrictM_iff (hb : x+n ≤ w) (p : Matrix37448 1 s r) (f : Fin s → Fin t)
    (d : Fin t) (U : Env h w t) (e : Fin r → Cell37448 h n)
    (hd : ∀ z, z ∈ U d ↔ ∃ a, move hb a = z) :
    interpret37448 (blank h w) U (restrictM f d p) (move hb ∘ e) ↔
    interpret37448 (blank h n) (pull hb (U ∘ f)) p e := by
  induction p with
  | same i j => exact move_inj hb (e i) (e j)
  | right i j =>
    simp only [restrictM, interpret37448, Function.comp_apply, move, Nat.add_assoc,
      Nat.add_left_cancel_iff]
  | down i j =>
    simp only [restrictM, interpret37448, Function.comp_apply, move, Fin.ext_iff,
      Nat.add_left_cancel_iff]
  | ink i c => rfl
  | marked i j => rfl
  | neg p ih =>
    simp only [restrictM, interpret37448, ih]
  | conj p q ih jh =>
    simp only [restrictM, interpret37448, ih, jh]
  | someCell p ih =>
    simp only [restrictM, interpret37448, Fin.cases_zero]
    constructor
    · rintro ⟨y,hy,ht⟩
      obtain ⟨z,rfl⟩ := (hd y).mp hy
      rw [movedCases] at ht
      exact ⟨z,(ih _).mp ht⟩
    · rintro ⟨z,hz⟩
      refine ⟨move hb z, (hd _).mpr ⟨z,rfl⟩, ?_⟩
      rw [movedCases]
      exact (ih _).mpr hz

theorem pull_add (hb : x+n ≤ w) (V : Env h w r) (U : Env h w t)
    (f : Fin s → Fin t) :
    pull hb ((Fin.addCases V U : Env h w (r+t)) ∘ liftMap id f) =
    (Fin.addCases (pull hb V) (pull hb (U ∘ f)) : Env h n (r+s)) := by
  rw [liftMap_eq, Function.comp_id]
  funext i
  cases i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
    funext z <;> simp only [pull, Fin.addCases_left, Fin.addCases_right]

theorem restrictS_iff (hb : x+n ≤ w) (p : Sentence37448 1 b k s) (f : Fin s → Fin t)
    (d : Fin t) (U : Env h w t) (hd : ∀ z, z ∈ U d ↔ ∃ a, move hb a = z) :
    holds37448 (blank h w) (restrictS f d p) U ↔
    holds37448 (blank h n) p (pull hb (U ∘ f)) := by
  induction p generalizing t with
  | body p =>
    have e : (move hb ∘ (Fin.elim0 : Fin 0 → Cell37448 h n)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    simp only [restrictS, holds37448]
    exact e ▸ restrictM_iff hb p f d U Fin.elim0 hd
  | @block b k s m p ih =>
    have step (V : Env h w m) :
        holds37448 (blank h w) (restrictS (liftMap id f) (Fin.natAdd m d) p)
          (Fin.addCases V U) ↔ holds37448 (blank h n) p
            (Fin.addCases (pull hb V) (pull hb (U ∘ f))) := by
      have g : ∀ z, z ∈ (Fin.addCases V U : Env h w (m+t)) (Fin.natAdd m d) ↔
          ∃ a, move hb a = z := by
        simp only [Fin.addCases_right, hd, implies_true]
      exact (ih _ _ _ g).trans (by rw [pull_add])
    cases b <;> simp only [restrictS, holds37448, Bool.false_eq_true, ite_false, ite_true, step]
    · constructor
      · intro a X
        obtain ⟨V,rfl⟩ := pull_onto hb X
        exact a V
      · exact fun a V => a (pull hb V)
    · constructor
      · exact fun ⟨V,a⟩ => ⟨pull hb V,a⟩
      · rintro ⟨X,a⟩
        obtain ⟨V,rfl⟩ := pull_onto hb X
        exact ⟨V,a⟩

end Prefix

theorem withinGrid_iff {k h w x n : ℕ} (p : Sentence37448 1 true k 0) (hb : x+n ≤ w) :
    withinGrid p (fun z : Cell37448 h w => x ≤ z.2.val ∧ z.2.val < x+n) ↔
    holds37448 (blank h n) p Fin.elim0 := by
  let U : Prefix.Env h w 1 := fun _ z => x ≤ z.2.val ∧ z.2.val < x+n
  have e : Prefix.pull hb (U ∘ (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  exact (Prefix.restrictS_iff hb p Fin.elim0 0 U (Prefix.move_range hb)).trans (by rw [e])

end GridTower

-- TowerLocal
namespace GridTower
open LocalFO

private theorem read_seg {h w L : ℕ} (hh : 0 < h) (hl : L ≤ w) (i : ℕ) :
    read hh (seg 0 L : Set (Cell37448 h w)) i ↔ i < L := by
  constructor
  · rintro ⟨_,hs⟩
    change 0 ≤ i ∧ i < 0+L at hs
    omega
  · intro hi
    refine ⟨by omega,?_⟩
    change 0 ≤ i ∧ i < 0+L
    omega

private theorem read_pred {h w : ℕ} (hh : 0 < h) (A : ℕ → Prop) (i : ℕ) (hi : i < w) :
    read hh (fun z : Cell37448 h w => A z.2.val) i ↔ A i :=
  (read_eq hh _ i hi).symm

theorem next_level {j : ℕ} {L : ℕ → ℕ} (p : Sentence37448 1 true (j+1) 0)
    (hp : defines37448 p L) (hL : ∀ h, 0 < h → 0 < L h) :
    ∃ q : Sentence37448 1 true (j+2) 0, defines37448 q (fun h => L h * 2^(L h)) := by
  obtain ⟨q,hq⟩ := combineIntervals p (0 : Fin 4) ok bad
  refine ⟨q,?_⟩
  intro h w hh hw
  change holds37448 (blank h w) q Fin.elim0 ↔ w = L h * 2^(L h)
  have hl := hL h hh
  have spec (x n : ℕ) (hn : 0 < n) (hb : x+n ≤ w) :
      withinGrid p (seg x n : Set (Cell37448 h w)) ↔ n = L h :=
    (withinGrid_iff p hb).trans (hp h n hh hn)
  rw [hq h w]
  constructor
  · rintro ⟨U,hok,hpfx,hbad⟩
    obtain ⟨⟨n,hn,hb,eq⟩,r⟩ := (ev_ok hh).mp hok
    rw [eq] at hpfx
    have en := (spec 0 n hn (by omega)).mp hpfx
    subst n
    have hread : ∀ i, read hh (U 0) i ↔ i < L h := by
      rw [eq]
      exact read_seg hh hb
    apply (flat hl hw).mp
    refine ⟨_,_,_,rules_flat hl hw hread r ?_⟩
    intro x hx
    by_contra he
    apply hbad
    refine ⟨seg x (L h), (ev_bad hh _).mpr ?_, (spec x _ hl hx).mpr rfl⟩
    exact ⟨x,L h,hl,hx,rfl,he⟩
  · intro eq
    obtain ⟨E,B,C,f⟩ := (flat hl hw).mpr eq
    have hb : L h ≤ w := by
      rw [eq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    let U : Fin 4 → Set (Cell37448 h w) :=
      Fin.cases (seg 0 (L h))
        (Fin.cases (fun z => E z.2.val)
          (Fin.cases (fun z => B z.2.val) (fun _ z => C z.2.val)))
    have hread : ∀ i, read hh (U 0) i ↔ i < L h := read_seg hh hb
    have e : ∀ x < w, read hh (U 1) x ↔ E x := read_pred hh E
    have b : ∀ x < w, read hh (U 2) x ↔ B x := read_pred hh B
    have c : ∀ x < w, read hh (U 3) x ↔ C x := read_pred hh C
    obtain ⟨r,t⟩ := flat_rules hl hw e b c hread f
    refine ⟨U, (ev_ok hh).mpr ⟨⟨L h,hl,hb,rfl⟩,r⟩, (spec 0 _ hl (by omega)).mpr rfl, ?_⟩
    rintro ⟨I,hm,hi⟩
    obtain ⟨x,n,hn,hxn,he,hfail⟩ := (ev_bad hh I).mp hm
    rw [he] at hi
    have en := (spec x n hn hxn).mp hi
    subst n
    exact hfail (t x hxn)

end GridTower

-- TowerCounter
namespace GridTower
namespace Counter

def digit (i j : ℕ) : Prop := j / 2^i % 2 = 1

def carry (i j : ℕ) : Prop := (j+1) / 2^i = j / 2^i + 1

private theorem step (i j : ℕ) : (j+1) / 2^i = j / 2^i ∨ carry i j := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    unfold carry at *
    simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private theorem nextDigit (i j : ℕ) :
    digit i (j+1) ↔ ¬ (digit i j ↔ carry i j) := by
  have h := step i j
  unfold digit carry at *
  omega

private theorem nextCarry (i j : ℕ) :
    carry (i+1) j ↔ digit i j ∧ carry i j := by
  have h := step i j
  unfold digit carry at *
  simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private theorem firstCarry (i j : ℕ) (h : j < 2^i) :
    carry i j ↔ j+1 = 2^i := by
  unfold carry
  rw [Nat.div_eq_of_lt h]
  by_cases he : j+1 = 2^i
  · rw [he, Nat.div_self (by omega : 0 < 2^i)]
    simp
  rw [Nat.div_eq_of_lt (by omega : j+1 < 2^i)]
  omega

private theorem width {h w : ℕ} (hw : 0 < w) :
    (∀ j : Fin w, carry h j.val ↔ j.val+1 = w) ↔ w = 2^h := by
  constructor
  · intro he
    have hp : 0 < 2^h := Nat.pow_pos (by decide)
    by_cases hlt : w ≤ 2^h
    · let j : Fin w := ⟨w-1, by omega⟩
      exact (show w = j.val + 1 by dsimp [j]; omega).trans
        ((firstCarry h j.val (by omega)).mp ((he j).mpr (by dsimp [j]; omega)))
    let j : Fin w := ⟨2^h-1, by omega⟩
    have hje : j.val+1 = 2^h := by dsimp [j]; omega
    exact ((he j).mp ((firstCarry h j.val (by omega)).mpr hje)).symm.trans hje
  · rintro rfl j
    exact firstCarry h j.val j.isLt

abbrev M (r : ℕ) := Matrix37448 1 2 r
variable {r h w : ℕ}

def every (p : M (r+1)) : M r := .neg (.someCell (.neg p))
def imp (p q : M r) : M r := .neg (.conj p (.neg q))
def iffM (p q : M r) : M r := .conj (imp p q) (imp q p)

variable (P : Image37448 h w 1) (U : Fin 2 → Set (Cell37448 h w))

private theorem ev (p : M (r+1)) (e : Fin r → Cell37448 h w) :
    interpret37448 P U (every p) e ↔ ∀ x, interpret37448 P U p (Fin.cases x e) := by
  simp [every, interpret37448]

private theorem im (p q : M r) (e : Fin r → Cell37448 h w) :
    interpret37448 P U (imp p q) e ↔ (interpret37448 P U p e → interpret37448 P U q e) := by
  simp [imp, interpret37448]

private theorem eqv (p q : M r) (e : Fin r → Cell37448 h w) :
    interpret37448 P U (iffM p q) e ↔ (interpret37448 P U p e ↔ interpret37448 P U q e) := by
  simp only [iffM, interpret37448, im, iff_iff_implies_and_implies]

def left : M 1 := .neg (.someCell (.right 0 1))
def top : M 1 := .neg (.someCell (.down 0 1))
def bottom : M 1 := .neg (.someCell (.down 1 0))
def last : M 1 := .neg (.someCell (.right 1 0))

private theorem onLeft (e : Fin 1 → Cell37448 h w) :
    interpret37448 P U left e ↔ (e 0).2.val = 0 := by
  change (¬ ∃ y : Cell37448 h w, y.1 = (e 0).1 ∧ y.2.val+1 = (e 0).2.val) ↔ _
  constructor
  · intro he
    by_contra hn
    exact he ⟨((e 0).1, ⟨(e 0).2.val-1, by omega⟩), rfl, by dsimp; omega⟩
  · rintro he ⟨y, _, hy⟩
    omega

private theorem onTop (e : Fin 1 → Cell37448 h w) :
    interpret37448 P U top e ↔ (e 0).1.val = 0 := by
  change (¬ ∃ y : Cell37448 h w, y.2 = (e 0).2 ∧ y.1.val+1 = (e 0).1.val) ↔ _
  constructor
  · intro he
    by_contra hn
    exact he ⟨(⟨(e 0).1.val-1, by omega⟩, (e 0).2), rfl, by dsimp; omega⟩
  · rintro he ⟨y, _, hy⟩
    omega

private theorem onBottom (e : Fin 1 → Cell37448 h w) :
    interpret37448 P U bottom e ↔ (e 0).1.val+1 = h := by
  change (¬ ∃ y : Cell37448 h w, (e 0).2 = y.2 ∧ (e 0).1.val+1 = y.1.val) ↔ _
  constructor
  · intro he
    by_contra hn
    exact he ⟨(⟨(e 0).1.val+1, by omega⟩, (e 0).2), rfl, rfl⟩
  · rintro he ⟨y, _, hy⟩
    omega

private theorem onLast (e : Fin 1 → Cell37448 h w) :
    interpret37448 P U last e ↔ (e 0).2.val+1 = w := by
  change (¬ ∃ y : Cell37448 h w, (e 0).1 = y.1 ∧ (e 0).2.val+1 = y.2.val) ↔ _
  constructor
  · intro he
    by_contra hn
    exact he ⟨((e 0).1, ⟨(e 0).2.val+1, by omega⟩), rfl, rfl⟩
  · rintro he ⟨y, _, hy⟩
    omega

-- The lower-numbered row holds the less significant bit.
def matrix : M 0 :=
  every (.conj (imp left (.neg (.marked 0 0)))
    (.conj (imp top (.marked 0 1))
      (.conj (imp bottom (iffM (.conj (.marked 0 0) (.marked 0 1)) last))
        (every (.conj
          (imp (.right 1 0) (iffM (.marked 0 0) (.neg (iffM (.marked 1 0) (.marked 1 1)))))
          (imp (.down 1 0) (iffM (.marked 0 1) (.conj (.marked 1 0) (.marked 1 1)))))))))

def rules : Prop :=
  ∀ x : Cell37448 h w, (x.2.val = 0 → x ∉ U 0) ∧
    (x.1.val = 0 → x ∈ U 1) ∧
    (x.1.val+1 = h → (x ∈ U 0 ∧ x ∈ U 1 ↔ x.2.val+1 = w)) ∧
    ∀ y : Cell37448 h w,
      (x.1 = y.1 ∧ x.2.val+1 = y.2.val → (y ∈ U 0 ↔ ¬ (x ∈ U 0 ↔ x ∈ U 1))) ∧
      (x.2 = y.2 ∧ x.1.val+1 = y.1.val → (y ∈ U 1 ↔ x ∈ U 0 ∧ x ∈ U 1))

private theorem semantics :
    interpret37448 P U matrix Fin.elim0 ↔ rules U := by
  simp only [matrix, ev, im, eqv, onLeft, onTop, onBottom, onLast, interpret37448]
  rfl

private theorem column (ok : rules U) (i : Fin h) (j : Fin w) :
    ((i,j) ∈ U 0 ↔ digit i.val j.val) ∧ ((i,j) ∈ U 1 ↔ carry i.val j.val) := by
  have up (q : Fin w) (bits : ∀ u : Fin h, (u,q) ∈ U 0 ↔ digit u.val q.val) :
      ∀ u : Fin h, (u,q) ∈ U 1 ↔ carry u.val q.val := by
    rintro ⟨k,hk⟩
    induction k with
    | zero =>
      exact iff_of_true ((ok (⟨0,hk⟩,q)).2.1 rfl) (by simp [carry])
    | succ k ih =>
      let u : Fin h := ⟨k, by omega⟩
      have eq := ((ok (u,q)).2.2.2 (⟨k+1,hk⟩,q)).2 ⟨rfl,rfl⟩
      exact eq.trans ((and_congr (bits u) (ih u.isLt)).trans (nextCarry k q.val).symm)
  have allBits : ∀ q : Fin w, ∀ u : Fin h, (u,q) ∈ U 0 ↔ digit u.val q.val := by
    rintro ⟨k,hk⟩
    induction k with
    | zero =>
      intro u
      exact iff_of_false ((ok (u,⟨0,hk⟩)).1 rfl) (by simp [digit])
    | succ k ih =>
      intro u
      let q : Fin w := ⟨k, by omega⟩
      have eq := ((ok (u,q)).2.2.2 (u,⟨k+1,hk⟩)).1 ⟨rfl,rfl⟩
      exact eq.trans ((not_congr (iff_congr (ih q.isLt u) (up q (ih q.isLt) u))).trans
        (nextDigit u.val k).symm)
  exact ⟨allBits j i, up j (allBits j) i⟩

private theorem need (hh : 0 < h) (hw : 0 < w) (ok : rules U) : w = 2^h := by
  apply (width hw).mp
  intro j
  let i : Fin h := ⟨h-1, by omega⟩
  have he : i.val+1 = h := by dsimp [i]; omega
  have bot := (ok (i,j)).2.2.1 he
  have bits := column U ok i j
  have over := nextCarry i.val j.val
  rw [he] at over
  exact over.trans ((and_congr bits.1.symm bits.2.symm).trans bot)

def labels (h w : ℕ) : Fin 2 → Set (Cell37448 h w) :=
  fun s x => if s = 0 then digit x.1.val x.2.val else carry x.1.val x.2.val

private theorem sufficient (hw : 0 < w) (eq : w = 2^h) : rules (labels h w) := by
  intro x
  change (x.2.val = 0 → ¬ digit x.1.val x.2.val) ∧
    (x.1.val = 0 → carry x.1.val x.2.val) ∧
    (x.1.val+1 = h → (digit x.1.val x.2.val ∧ carry x.1.val x.2.val ↔ x.2.val+1 = w)) ∧
    ∀ y : Cell37448 h w,
      (x.1 = y.1 ∧ x.2.val+1 = y.2.val →
        (digit y.1.val y.2.val ↔ ¬ (digit x.1.val x.2.val ↔ carry x.1.val x.2.val))) ∧
      (x.2 = y.2 ∧ x.1.val+1 = y.1.val →
        (carry y.1.val y.2.val ↔ digit x.1.val x.2.val ∧ carry x.1.val x.2.val))
  refine ⟨fun h0 => by simp [digit,h0], fun h0 => by simp [carry,h0], ?_, ?_⟩
  · intro he
    rw [← nextCarry, he]
    exact (width hw).mpr eq x.2
  intro y
  constructor
  · rintro ⟨hi,hj⟩
    rw [← hi, ← hj]
    exact nextDigit _ _
  · rintro ⟨hj,hi⟩
    rw [← hj, ← hi]
    exact nextCarry _ _

def sentence : Sentence37448 1 true 1 0 := .block 2 (.body matrix)

private theorem evalSentence :
    holds37448 P sentence Fin.elim0 ↔ ∃ V : Fin 2 → Set (Cell37448 h w), rules V := by
  change (∃ V : Fin 2 → Set (Cell37448 h w),
    interpret37448 P (Fin.addCases V Fin.elim0) matrix Fin.elim0) ↔ _
  apply exists_congr
  intro V
  have he : (Fin.addCases V Fin.elim0 : Fin (2+0) → Set (Cell37448 h w)) = V := by
    funext i
    exact Fin.addCases_left i
  rw [he]
  exact semantics P V

end Counter

theorem counter : ∃ p : Sentence37448 1 true 1 0, defines37448 p (fun h => 2^h) := by
  refine ⟨Counter.sentence, ?_⟩
  intro h w hh hw
  rw [Counter.evalSentence]
  constructor
  · rintro ⟨V,ok⟩
    exact Counter.need V hh hw ok
  · exact fun he => ⟨Counter.labels h w, Counter.sufficient hw he⟩

end GridTower

-- TowerSolution
namespace GridTower

theorem positive (k h : ℕ) : 0 < width₁ (k+1) h :=
  width_pos k (Nat.pow_pos (by decide))

theorem upper (k : ℕ) : ∃ p : Sentence37448 1 true (k+1) 0,
    defines37448 p (width₁ (k+1)) := by
  induction k with
  | zero => exact counter
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    exact next_level p hp (fun h _ => positive k h)

theorem no_lower (k : ℕ) : ¬ ∃ q : Sentence37448 1 true k 0,
    defines37448 q (width₁ (k+1)) := by
  rintro ⟨q,hq⟩
  cases k with
  | zero =>
    obtain ⟨N,b⟩ := bounded q hq
    obtain ⟨h,g,e⟩ := gap₁ 0 1 (N+1)
    have := b h (by omega)
    rw [tower37448,Nat.one_mul] at e
    omega
  | succ k =>
    obtain ⟨C,hc⟩ := lower base_rect q hq
    obtain ⟨h,g,e⟩ := gap₁ (k+1) C 1
    exact e.not_ge (hc h g)

end GridTower
