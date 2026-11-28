import Mathlib

namespace OneJoin

/-- Names of vertices in a copy of the tree. Multiplicities detect overlaps. -/
abbrev V := Nat
abbrev Edge := Sym2 V
abbrev Edges := Multiset Edge

def edges : List V → Edges
  | a :: b :: t => {s(a,b)} + edges (b :: t)
  | _ => 0

private theorem edges_append (l r : List V) (a : V) :
    edges (l ++ a :: r) = edges (l ++ [a]) + edges (a :: r) := by
  induction l with
  | nil => simp [edges]
  | cons b l ih =>
    cases l with
    | nil => simp [edges]
    | cons c t => simpa [edges, add_assoc] using ih

private theorem edges_reverse (l : List V) : edges l.reverse = edges l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change edges (t.reverse ++ b :: [a]) = _
      rw [edges_append t.reverse [a] b]
      rw [List.reverse_cons] at ih
      rw [ih]
      simp [edges, Sym2.eq_swap, add_comm]

structure Net where
  first : V
  last : V
  verts : Multiset V
  links : Edges
  deriving DecidableEq

def join (x y : Net) : Net :=
  ⟨x.first, y.last, x.verts + y.verts, x.links + y.links + {s(x.last,y.first)}⟩

local infixl:65 " ⋆ " => join

private theorem join_assoc (x y z : Net) : (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z) := by
  cases x; cases y; cases z
  simp only [join, Net.mk.injEq, true_and]
  constructor <;> ac_rfl

def pathNet (a b : V) (p : List V) : Net := ⟨a,b,p,edges p⟩

/-- The enumeration a :: labels ++ [b] gives labels 1 through n, in order.
    p lists these same vertices in path order. -/
inductive Factor (single : Bool) : Net → Prop
  | permuted {a b : V} {labels p : List V} (h : p.Perm (a :: (labels ++ [b]))) :
      Factor single (pathNet a b p)
  | point (allow : single = true) (a : V) : Factor single (pathNet a a [a])

/-- Concatenation of the two label enumerations shifts right labels by left order. -/
inductive Chain (single : Bool) : Net → Prop
  | base {x} : Factor single x → Chain single x
  | append {x y} : Chain single x → Factor single y → Chain single (x ⋆ y)

structure Column where
  root : V
  arm : List V
  deriving DecidableEq

def col (c : Column) : Net := pathNet c.root c.root (c.root :: c.arm)
def bare (a : V) : Column := ⟨a, []⟩

/-- The arm edges and all consecutive spine edges. -/
def spine (c : Column) (t : List Column) : Net :=
  t.foldl (fun x d => x ⋆ col d) (col c)

private theorem fold_join (x y : Net) (t : List Column) :
    t.foldl (fun g c => g ⋆ col c) (x ⋆ y) =
      x ⋆ t.foldl (fun g c => g ⋆ col c) y := by
  induction t generalizing x y with
  | nil => rfl
  | cons c t ih => simp only [List.foldl_cons, join_assoc, ih]

private theorem spine_append (c d : Column) (s t : List Column) :
    spine c (s ++ d :: t) = spine c s ⋆ spine d t := by
  simp [spine, List.foldl_append, fold_join]

private theorem spine_cons (c d : Column) (t : List Column) :
    spine c (d :: t) = col c ⋆ spine d t := by
  exact spine_append c d [] t

private theorem from_arm (a b z : V) (left r : List V) :
    col ⟨a,left⟩ ⋆ pathNet b z (b :: r) =
      pathNet a z (left.reverse ++ a :: b :: r) := by
  have rev := edges_reverse (a :: left)
  rw [List.reverse_cons] at rev
  simp only [col, pathNet, join, Net.mk.injEq, true_and]
  constructor
  · have cons (v : V) (t : List V) : (↑(v :: t) : Multiset V) = {v} + ↑t := rfl
    simp only [← Multiset.coe_add, Multiset.coe_reverse, cons]
    ac_rfl
  · rw [edges_append left.reverse (b :: r) a, rev]
    simp only [edges]
    ac_rfl

private theorem segment (a b : V) (left mid right : List V) :
    spine ⟨a,left⟩ (mid.map bare ++ [⟨b,right⟩]) =
      pathNet a b (left.reverse ++ a :: (mid ++ b :: right)) := by
  induction mid generalizing a left with
  | nil => exact from_arm a b b left right
  | cons d t ih =>
    simp only [List.map_cons, List.cons_append, spine_cons]
    have h := ih d []
    change spine (bare d) _ = pathNet d b (d :: (t ++ b :: right)) at h
    rw [h]
    exact from_arm a d b left _


/-- A cut block records its path from one tip to the other; reversing it
    puts the incoming port before the outgoing port. -/
inductive Block (single : Bool) : List Column → Prop
  | path (a b : Column) (mid : List V) :
      Block single (a :: (mid.map bare ++ [b]))
  | point (allow : single = true) (a : V) : Block single [bare a]

private def Reads (w : List Column) (g : Net) : Prop :=
  ∃ c t, w = c :: t ∧ g = spine c t

private theorem reads_join {s t : List Column} {x y : Net}
    (hs : Reads s x) (ht : Reads t y) : Reads (s ++ t) (x ⋆ y) := by
  obtain ⟨c,l,rfl,rfl⟩ := hs
  obtain ⟨d,r,rfl,rfl⟩ := ht
  exact ⟨c, l ++ d :: r, rfl, (spine_append c d l r).symm⟩

private theorem path_reverse (a b : V) (p : List V) :
    pathNet a b p.reverse = pathNet a b p := by simp [pathNet, edges_reverse]

private theorem read_path (mode : Bool) (a b : V) (l m r : List V) :
    ∃ w, Block mode w ∧ Reads w (pathNet a b (l ++ a :: (m ++ b :: r))) := by
  refine ⟨_, .path ⟨a,l.reverse⟩ ⟨b,r⟩ m, _, _, rfl, ?_⟩
  simp [segment]

private theorem factor_block {mode : Bool} {g : Net} :
    Factor mode g ↔ ∃ w, Block mode w ∧ Reads w g := by
  constructor
  · intro h
    cases h with
    | point ok a => exact ⟨_, .point ok a, _, [], rfl, rfl⟩
    | @permuted a b labels p hp =>
      have ha : a ∈ p := hp.mem_iff.mpr (by simp)
      obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp ha
      have perm : (a :: (l ++ t)).Perm (a :: (labels ++ [b])) :=
        (List.perm_middle (a := a) (l₁ := l) (l₂ := t)).symm.trans hp
      have hb : b ∈ l ++ t := perm.cons_inv.mem_iff.mpr (by simp)
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hb
        rw [← path_reverse]
        simpa [List.reverse_append, List.append_assoc] using
          read_path mode a b t.reverse v.reverse u.reverse
      · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp hb
        exact read_path mode a b l m r
  · rintro ⟨w,h,c,t,eq,rfl⟩
    cases h with
    | point ok a =>
      cases eq
      exact .point ok a
    | path x y mid =>
      cases eq
      cases c with | mk a left =>
       cases y with | mk b right =>
        rw [segment]
        apply Factor.permuted (labels := left.reverse ++ mid ++ right)
        apply List.perm_iff_count.mpr
        intro v
        simp [List.count_cons, add_comm, add_left_comm]

/-- A nonempty partition into path blocks; its boundaries are the edges to cut. -/
def Cuts (mode : Bool) (w : List Column) : Prop :=
  ∃ blocks : List (List Column), blocks ≠ [] ∧
    (∀ b ∈ blocks, Block mode b) ∧ blocks.flatten = w

private theorem cuts_one {mode w} (h : Block mode w) : Cuts mode w :=
  ⟨[w], by simp, by simpa, by simp⟩

private theorem cuts_cat {mode s t} (hs : Cuts mode s) (ht : Cuts mode t) :
    Cuts mode (s ++ t) := by
  obtain ⟨bs,hb,hs,rfl⟩ := hs
  obtain ⟨cs,_,ht,rfl⟩ := ht
  exact ⟨bs ++ cs, by simp [hb], fun b h => (List.mem_append.mp h).elim (hs b) (ht b),
    List.flatten_append⟩

private theorem chain_cat {mode x y} (hx : Chain mode x) (hy : Chain mode y) :
    Chain mode (x ⋆ y) := by
  induction hy with
  | base h => exact .append hx h
  | append _ h ih => rw [← join_assoc]; exact .append ih h

private theorem blocks_chain {mode} (bs : List (List Column)) (hn : bs ≠ [])
    (hb : ∀ b ∈ bs, Block mode b) :
    ∃ g, Reads bs.flatten g ∧ Chain mode g := by
  induction bs with
  | nil => contradiction
  | cons w ws ih =>
    have hw := hb w (by simp)
    have nonempty : w ≠ [] := by cases hw <;> simp
    obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have read : Reads (c :: t) (spine c t) := ⟨_,_,rfl,rfl⟩
    have head := Chain.base (factor_block.mpr ⟨_,hw,read⟩)
    by_cases hws : ws = []
    · subst ws; exact ⟨_, by simpa using read, head⟩
    · obtain ⟨y,ry,cy⟩ := ih hws (fun b h => hb b (by simp [h]))
      exact ⟨_, reads_join read ry, chain_cat head cy⟩

private theorem reads_unique {s x y} (hx : Reads s x) (hy : Reads s y) : x = y := by
  obtain ⟨c,t,rfl,rfl⟩ := hx
  obtain ⟨d,r,h,rfl⟩ := hy
  cases h
  rfl

private theorem chain_cuts {mode g} :
    Chain mode g ↔ ∃ w, Cuts mode w ∧ Reads w g := by
  constructor
  · intro h
    induction h with
    | base h =>
      obtain ⟨w,b,r⟩ := factor_block.mp h
      exact ⟨w,cuts_one b,r⟩
    | append _ h ih =>
      obtain ⟨s,cs,rs⟩ := ih
      obtain ⟨t,bt,rt⟩ := factor_block.mp h
      exact ⟨_,cuts_cat cs (cuts_one bt), reads_join rs rt⟩
  · rintro ⟨w,⟨bs,hn,hb,rfl⟩,r⟩
    obtain ⟨x,rx,h⟩ := blocks_chain bs hn hb
    exact reads_unique rx r ▸ h


/-- An odd spine needs an empty arm. In the strict convention its
    zero-based position must be odd, so there is a neighbor on either side. -/
def ParityOK (mode : Bool) (w : List Column) : Prop :=
  (w ≠ [] ∧ w.length % 2 = 0) ∨
    ∃ l a r, w = l ++ bare a :: r ∧ l.length % 2 = r.length % 2 ∧
      (l.length % 2 = 1 ∨ mode = true)

private theorem block_parity {mode w} (h : Block mode w) : ParityOK mode w := by
  cases h with
  | point ok a => exact Or.inr ⟨[],a,[],rfl,rfl,Or.inr ok⟩
  | path c d m =>
    by_cases he : m.length % 2 = 0
    · left
      refine ⟨by simp, ?_⟩
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
      omega
    · cases m with
      | nil => contradiction
      | cons a t =>
        right
        refine ⟨[c],a,t.map bare ++ [d],rfl,?_,Or.inl rfl⟩
        simp only [List.length_append, List.length_map, List.length_cons,
          List.length_nil] at *
        omega

private theorem parity_cat {mode s t} (hs : ParityOK mode s) (ht : ParityOK mode t) :
    ParityOK mode (s ++ t) := by
  rcases hs with ⟨hn,he⟩ | ⟨l,a,r,rfl,hl,ok⟩ <;>
    rcases ht with ⟨hm,hf⟩ | ⟨i,b,j,rfl,hi,ok'⟩
  · exact Or.inl ⟨by simp [hn], by rw [List.length_append]; omega⟩
  · refine Or.inr ⟨s ++ i,b,j,by simp,?_,?_⟩
    · rw [List.length_append]; omega
    · rw [List.length_append]; rcases ok' with hh | hh <;> first | exact Or.inr hh | left; omega
  · refine Or.inr ⟨l,a,r ++ t,by simp,?_,ok⟩
    rw [List.length_append]; omega
  · left
    refine ⟨by simp, ?_⟩
    simp only [List.length_append, List.length_cons]
    omega

private theorem cuts_parity {mode w} (h : Cuts mode w) : ParityOK mode w := by
  obtain ⟨bs,hn,hb,rfl⟩ := h
  induction bs with
  | nil => contradiction
  | cons b t ih =>
    have head := block_parity (hb b (by simp))
    by_cases ht : t = []
    · subst t; simpa using head
    · exact parity_cat head (ih ht (fun x hx => hb x (by simp [hx])))

private theorem even_cuts (mode : Bool) (w : List Column) (hn : w ≠ [])
    (he : w.length % 2 = 0) : Cuts mode w := by
  match w with
  | [] => contradiction
  | [c] => simp at he
  | c :: d :: t =>
    have pair := cuts_one (Block.path (single := mode) c d [])
    by_cases ht : t = []
    · subst t; exact pair
    · have et : t.length % 2 = 0 := by simp only [List.length_cons] at he; omega
      exact cuts_cat pair (even_cuts mode t ht et)

private theorem pad_even {mode w} (h : Cuts mode w) (l r : List Column)
    (hl : l.length % 2 = 0) (hr : r.length % 2 = 0) :
    Cuts mode (l ++ w ++ r) := by
  have mid : Cuts mode (l ++ w) := by
    by_cases e : l = []
    · simpa [e] using h
    · exact cuts_cat (even_cuts mode l e hl) h
  by_cases e : r = []
  · simpa [e] using mid
  · exact cuts_cat mid (even_cuts mode r e hr)

private theorem parity_cuts {mode w} (h : ParityOK mode w) : Cuts mode w := by
  rcases h with ⟨hn,he⟩ | ⟨l,a,r,rfl,hl,ok⟩
  · exact even_cuts mode w hn he
  · by_cases he : l.length % 2 = 0
    · have allow : mode = true := ok.resolve_left (by omega)
      simpa [List.append_assoc] using pad_even (cuts_one (.point allow a)) l r he (by omega)
    · cases l using List.reverseRecOn with
      | nil => contradiction
      | append_singleton t c =>
        cases r with
        | nil => simp at hl he; omega
        | cons d u =>
          have et : t.length % 2 = 0 := by simp at he; omega
          have eu : u.length % 2 = 0 := by simp at hl; simp at he; omega
          have triple := cuts_one (Block.path (single := mode) c d [a])
          simpa [List.append_assoc] using pad_even triple t u et eu

/-- A graph is recorded by its vertices and its unordered edges. Identifiers
    are arbitrary distinct natural numbers; the author's labels are assigned
    in factor order. The equality on vertices rules out unused vertices. -/
structure Graph where
  vertices : Finset V
  links : Edges
  deriving DecidableEq

def Represents (g : Net) (T : Graph) : Prop :=
  g.verts = T.vertices.val ∧ g.links = T.links

/-- The i-th element (starting at 1) is the vertex carrying label i. -/
inductive LabelledPath (mode : Bool) : List V → Net → Prop
  | permuted {a b : V} {labels p : List V} (h : p.Perm (a :: (labels ++ [b]))) :
      LabelledPath mode (a :: (labels ++ [b])) (pathNet a b p)
  | point (allow : mode = true) (a : V) : LabelledPath mode [a] (pathNet a a [a])

inductive LabelledChain (mode : Bool) : List V → Net → Prop
  | base {l x} : LabelledPath mode l x → LabelledChain mode l x
  | append {l r x y} : LabelledChain mode l x → LabelledPath mode r y →
      LabelledChain mode (l ++ r) (x ⋆ y)

theorem join_label_offsets (l r : List V) :
    (∀ i (h : i < l.length), (l ++ r)[i]'(by simp; omega) = l[i]) ∧
    (∀ j (h : j < r.length), (l ++ r)[l.length+j]'(by simp; omega) = r[j]) := by
  constructor <;> intros <;> simp_all

private theorem forget_path {mode g} :
    Factor mode g ↔ ∃ l, LabelledPath mode l g := by
  constructor
  · intro h
    cases h with
    | permuted p => exact ⟨_,.permuted p⟩
    | point ok a => exact ⟨_,.point ok a⟩
  · rintro ⟨l,h⟩
    cases h with
    | permuted p => exact .permuted p
    | point ok a => exact .point ok a

private theorem forget_chain {mode g} :
    Chain mode g ↔ ∃ l, LabelledChain mode l g := by
  constructor
  · intro h
    induction h with
    | base h =>
      obtain ⟨_,p⟩ := forget_path.mp h
      exact ⟨_,.base p⟩
    | append _ h ih =>
      obtain ⟨_,p⟩ := forget_path.mp h
      obtain ⟨_,c⟩ := ih
      exact ⟨_,.append c p⟩
  · rintro ⟨l,h⟩
    induction h with
    | base h => exact .base (forget_path.mpr ⟨_,h⟩)
    | append _ h ih => exact .append ih (forget_path.mpr ⟨_,h⟩)

private def LabelInvariant (l : List V) (g : Net) : Prop :=
  l.head? = some g.first ∧ l.getLast? = some g.last ∧ (↑l : Multiset V) = g.verts

private theorem path_labels {mode l g} (h : LabelledPath mode l g) : LabelInvariant l g := by
  cases h with
  | point _ _ => exact ⟨rfl,rfl,rfl⟩
  | @permuted a b labels p hp =>
    refine ⟨rfl,?_,Multiset.coe_eq_coe.mpr hp.symm⟩
    change ((a :: labels) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem chain_labels {mode l g} (h : LabelledChain mode l g) :
    l.head? = some g.first ∧ l.getLast? = some g.last ∧ (↑l : Multiset V) = g.verts := by
  induction h with
  | base h => exact path_labels h
  | append _ h ih =>
    obtain ⟨hf,_,hv⟩ := ih
    obtain ⟨_,hl,hw⟩ := path_labels h
    simp [join, List.head?_append, List.getLast?_append, hf, hl, ← Multiset.coe_add, hv, hw]

theorem labels_span {mode l g T} (h : LabelledChain mode l g) (r : Represents g T) :
    l.Nodup ∧ l.toFinset = T.vertices ∧ l.length = T.vertices.card := by
  have hv := (chain_labels h).2.2.trans r.1
  have hn : l.Nodup := Multiset.coe_nodup.mp (hv ▸ T.vertices.nodup)
  refine ⟨hn,?_,?_⟩
  · ext v
    exact List.mem_toFinset.trans (show v ∈ (↑l : Multiset V) ↔ v ∈ T.vertices.val by rw [hv])
  · exact congrArg Multiset.card hv

def Generated (mode : Bool) (T : Graph) : Prop :=
  ∃ l g, LabelledChain mode l g ∧ Represents g T

private theorem generated_raw {mode T} :
    Generated mode T ↔ ∃ g, Chain mode g ∧ Represents g T :=
  ⟨fun ⟨_,g,h,r⟩ => ⟨g,forget_chain.mpr ⟨_,h⟩,r⟩, fun ⟨g,h,r⟩ => by
    obtain ⟨l,c⟩ := forget_chain.mp h
    exact ⟨l,g,c,r⟩⟩

/-- A path in either orientation can be listed with the entry before the exit. -/
def CutPiece (mode : Bool) (g : Net) : Prop :=
  (∃ a b l m r, g = pathNet a b (l ++ a :: (m ++ b :: r))) ∨
    (mode = true ∧ ∃ a, g = pathNet a a [a])

private theorem piece_factor {mode g} : CutPiece mode g ↔ Factor mode g := by
  constructor
  · rintro (⟨a,b,l,m,r,rfl⟩ | ⟨ok,a,rfl⟩)
    · exact factor_block.mpr (read_path mode a b l m r)
    · exact .point ok a
  · intro h
    obtain ⟨_,bl,c,t,eq,rfl⟩ := factor_block.mp h
    cases bl with
    | point ok a => cases eq; exact Or.inr ⟨ok,a,rfl⟩
    | path x y mid =>
      cases eq
      cases c with | mk a left =>
       cases y with | mk b right =>
        exact Or.inl ⟨a,b,left.reverse,mid,right,segment a b left mid right⟩

/-- Ordered path components, accumulated left to right. -/
inductive Pieces where
  | one (g : Net)
  | snoc (ps : Pieces) (g : Net)

def Pieces.first : Pieces → V
  | .one g => g.first
  | .snoc ps _ => ps.first

def Pieces.last : Pieces → V
  | .one g | .snoc _ g => g.last

def Pieces.vertices : Pieces → Multiset V
  | .one g => g.verts
  | .snoc ps g => ps.vertices + g.verts

def Pieces.internal : Pieces → Edges
  | .one g => g.links
  | .snoc ps g => ps.internal + g.links

def Pieces.bridges : Pieces → Edges
  | .one _ => 0
  | .snoc ps g => ps.bridges + {s(ps.last,g.first)}

def Pieces.valid (mode : Bool) : Pieces → Prop
  | .one g => CutPiece mode g
  | .snoc ps g => ps.valid mode ∧ CutPiece mode g

def CutDecomposition (mode : Bool) (T : Graph) : Prop :=
  ∃ ps : Pieces, ps.valid mode ∧ ps.vertices = T.vertices.val ∧
    ps.internal + ps.bridges = T.links

private def assembled (ps : Pieces) : Net :=
  ⟨ps.first,ps.last,ps.vertices,ps.internal + ps.bridges⟩

private theorem assemble_one (g : Net) : assembled (.one g) = g := by
  cases g; simp [assembled,Pieces.first,Pieces.last,Pieces.vertices,Pieces.internal,Pieces.bridges]

private theorem assemble_snoc (ps : Pieces) (g : Net) :
    assembled (.snoc ps g) = assembled ps ⋆ g := by
  simp only [assembled, Pieces.first, Pieces.last, Pieces.vertices, Pieces.internal,
    Pieces.bridges, join, Net.mk.injEq, true_and]
  ac_rfl

private theorem assembled_iff {mode g} :
    Chain mode g ↔ ∃ ps : Pieces, ps.valid mode ∧ assembled ps = g := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨.one _,piece_factor.mpr h,assemble_one _⟩
    | append _ h ih =>
      obtain ⟨ps,v,rfl⟩ := ih
      exact ⟨.snoc ps _,⟨v,piece_factor.mpr h⟩,assemble_snoc _ _⟩
  · rintro ⟨ps,v,rfl⟩
    induction ps with
    | one x => rw [assemble_one]; exact .base (piece_factor.mp v)
    | snoc ps x ih => rw [assemble_snoc]; exact .append (ih v.1) (piece_factor.mp v.2)

def SpineCriterion (mode : Bool) (T : Graph) : Prop :=
  ∃ c t, ParityOK mode (c :: t) ∧ Represents (spine c t) T

theorem generated_iff_cuts (mode : Bool) (T : Graph) :
    Generated mode T ↔ CutDecomposition mode T := by
  rw [generated_raw]
  constructor
  · rintro ⟨g,h,rep⟩
    obtain ⟨ps,v,rfl⟩ := assembled_iff.mp h
    exact ⟨ps,v,rep⟩
  · rintro ⟨ps,v,h⟩
    exact ⟨_,assembled_iff.mpr ⟨ps,v,rfl⟩,h⟩

theorem generated_iff_spine (mode : Bool) (T : Graph) :
    Generated mode T ↔ SpineCriterion mode T := by
  rw [generated_raw]
  constructor
  · rintro ⟨g,h,rep⟩
    obtain ⟨_,cuts,c,t,rfl,rfl⟩ := chain_cuts.mp h
    exact ⟨c,t,cuts_parity cuts,rep⟩
  · rintro ⟨c,t,h,rep⟩
    exact ⟨_,chain_cuts.mpr ⟨_,parity_cuts h,c,t,rfl,rfl⟩,rep⟩

/-- A subdivided subcubic caterpillar, presented by its spine and its arms. -/
def HasSpine (T : Graph) : Prop := ∃ c t, Represents (spine c t) T

private theorem same_fold {x y : Net} (hx : x.last = y.last)
    (hv : x.verts = y.verts) (he : x.links = y.links) (t : List Column) :
    let f := fun (g : Net) c => g ⋆ col c
    (t.foldl f x).verts = (t.foldl f y).verts ∧
      (t.foldl f x).links = (t.foldl f y).links := by
  induction t generalizing x y with
  | nil => exact ⟨hv,he⟩
  | cons c t ih =>
    apply ih (x := x ⋆ col c) (y := y ⋆ col c) rfl
    · simp [join,hv]
    · simp [join,hx,he]

private theorem extend_tip (a b : V) (arm : List V) (t : List Column) :
    (spine ⟨b,arm⟩ (bare a :: t)).verts = (spine ⟨a,b :: arm⟩ t).verts ∧
    (spine ⟨b,arm⟩ (bare a :: t)).links = (spine ⟨a,b :: arm⟩ t).links := by
  apply same_fold (x := col ⟨b,arm⟩ ⋆ col (bare a)) (y := col ⟨a,b :: arm⟩) (t := t) rfl
  · change (↑(b :: arm) : Multiset V) + {a} = {a} + ↑(b :: arm)
    exact add_comm _ _
  · change edges (b :: arm) + 0 + {s(b,a)} = {s(a,b)} + edges (b :: arm)
    rw [add_zero, (Sym2.eq_swap : s(b,a) = s(a,b)), add_comm]

theorem singleton_extended_iff (T : Graph) : Generated true T ↔ HasSpine T := by
  rw [generated_iff_spine]
  constructor
  · rintro ⟨c,t,_,r⟩; exact ⟨c,t,r⟩
  · rintro ⟨⟨a,arm⟩,t,rep⟩
    by_cases h : t.length % 2 = 1
    · exact ⟨_,t,Or.inl ⟨by simp,by simp only [List.length_cons]; omega⟩,rep⟩
    · cases arm with
      | nil => exact ⟨_,t,Or.inr ⟨[],a,t,rfl,by change 0 = _; omega,Or.inr rfl⟩,rep⟩
      | cons b r =>
        obtain ⟨hv,he⟩ := extend_tip a b r t
        exact ⟨_,_,Or.inl ⟨by simp,by simp only [List.length_cons]; omega⟩,
          hv.trans rep.1, he.trans rep.2⟩

/-- Name the vertices of any finite Mathlib simple graph injectively. -/
noncomputable def ofSimple {α : Type*} [Fintype α] (G : SimpleGraph α) (name : α ↪ V) : Graph := by
  classical
  exact ⟨Finset.univ.map name, (G.edgeFinset.map name.sym2Map).val⟩

theorem ofSimple_adj {α : Type*} [Fintype α] (G : SimpleGraph α) (name : α ↪ V) (a b : α) :
    s(name a,name b) ∈ (ofSimple G name).links ↔ G.Adj a b := by
  classical
  change name.sym2Map s(a,b) ∈ G.edgeFinset.map name.sym2Map ↔ _
  rw [Finset.mem_map', SimpleGraph.mem_edgeFinset]
  rfl

theorem finite_graph_classification {α : Type*} [Fintype α] (G : SimpleGraph α)
    (name : α ↪ V) (mode : Bool) :
    (Generated mode (ofSimple G name) ↔ CutDecomposition mode (ofSimple G name)) ∧
    (Generated mode (ofSimple G name) ↔ SpineCriterion mode (ofSimple G name)) :=
  ⟨generated_iff_cuts _ _, generated_iff_spine _ _⟩

theorem paper_path_example :
    LabelledPath false [1,2,3,4,5] (pathNet 1 5 [2,1,4,5,3]) :=
  .permuted (labels := [2,3,4]) (by decide)

/-- The source's nine-vertex example, with the labels printed in its figures. -/
def paperGraph : Graph :=
  ⟨{1,2,3,4,5,6,7,8,9},
    {s(1,2),s(2,4),s(4,3),s(8,5),s(5,6),s(6,7),s(7,9),s(4,5)}⟩

theorem paper_example : Generated false paperGraph := by
  have a : LabelledPath false [1,2,3,4] (pathNet 1 4 [1,2,4,3]) :=
    .permuted (labels := [2,3]) (by decide)
  have b : LabelledPath false [5,6,7,8,9] (pathNet 5 9 [8,5,6,7,9]) :=
    .permuted (labels := [6,7,8]) (by decide)
  refine ⟨_,_,.append (.base a) b,?_⟩
  change (_ = _) ∧ (_ = _)
  decide

#print axioms join_label_offsets
#print axioms chain_labels
#print axioms labels_span
#print axioms generated_iff_cuts
#print axioms generated_iff_spine
#print axioms singleton_extended_iff
#print axioms ofSimple_adj
#print axioms finite_graph_classification
#print axioms paper_path_example
#print axioms paper_example

end OneJoin
