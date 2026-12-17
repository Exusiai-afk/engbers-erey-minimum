import Extrema.Pieces
import Extrema.Rename
import Extrema.Second
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}
variable {X Y : Finset V} {w z u : V}
variable {H : Graph ℕ} {n k : ℕ}

/-- A partial labelling by the first n natural numbers. The parameter k
counts the vertices already used from the six spare edges. -/
def Layout (G P : Graph V) (t : ℕ) (w : V) (H : Graph ℕ) (n k : ℕ) : Prop :=
  ∃ X, Piece G P t X ∧ X.card = n ∧ (X ∩ verts (spare G P t)).card = k ∧
    ∃ f : ℕ → V, f 0 = w ∧ (range n).image f = X ∧
      ∀ e ∈ H, e ⊆ range n ∧ e.image f ∈ G

def addFour (H : Graph ℕ) (n : ℕ) : Graph ℕ :=
  insert {0,n} (insert {n,n+1} (insert {n+1,n+2}
    (insert {n+2,n+3} (insert {n+3,n} H))))

def startTwo : Graph ℕ := {{0,1}}
def startFour : Graph ℕ := {{0,1},{1,2},{2,3},{3,0}}

def put (f : ℕ → V) (n : ℕ) (x y : V) (i : ℕ) :=
  if i < n then f i else if i = n then x else y

omit [DecidableEq V] in
theorem put_old {f : ℕ → V} {i : ℕ} (h : i < n) :
    put f n x y i = f i := by simp [put,h]

theorem put_image (f : ℕ → V) :
    (range (n+2)).image (put f n x y) = (range n).image f ∪ {x,y} := by
  have eq : (range n).image (put f n x y) = (range n).image f :=
    image_congr fun _ h => put_old (mem_range.mp h)
  rw [range_add_one,range_add_one,image_insert,image_insert,eq]
  ext i
  simp [put]
  tauto

theorem keep_edges {f g : ℕ → V} {m : ℕ} (le : n ≤ m)
    (same : ∀ i < n, g i = f i)
    (old : ∀ e ∈ H, e ⊆ range n ∧ e.image f ∈ G) :
    ∀ e ∈ H, e ⊆ range m ∧ e.image g ∈ G := by
  intro e he
  obtain ⟨sub,eg⟩ := old e he
  exact ⟨sub.trans (range_mono le),by
    rw [show e.image g = e.image f from image_congr fun i h => same i (mem_range.mp (sub h))]
    exact eg⟩

theorem Layout.complete (l : Layout G P t w H n k) (h : Base H n) (edges : G.card = n+2) :
    CopyOf G H := by
  obtain ⟨X,_,cx,_,f,_,vs,inc⟩ := l
  have inj : Set.InjOn f (verts H) := by
    rw [h.vs]
    exact card_image_iff.mp (by rw [vs,cx,card_range])
  refine ⟨f,inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact (inc e he).2
  · unfold rename
    rw [card_image_iff.mpr (edge_inj inj (Subset.refl H)),h.edges,edges]

namespace Rooted
variable (q : Rooted G t P w)
include q

theorem init_two (no : w ∉ verts (spare G P t)) : Layout G P t w startTwo 2 0 := by
  obtain ⟨a,ma,p,d⟩ := q.line q.root no
  let f := put (fun _ => w) 0 w a
  refine ⟨_,p,q.simple _ (q.full.sub ma),by rw [disjoint_iff_inter_eq_empty.mp d];simp,
    f,rfl,?_,?_⟩
  · simpa using put_image (n:=0) (x:=w) (y:=a) (fun _ => w)
  · intro e he
    rw [startTwo,mem_singleton] at he
    subst e
    exact ⟨by decide,by simpa [f,put] using q.full.sub ma⟩

theorem init_four (m : w ∈ verts (spare G P t)) : Layout G P t w startFour 4 4 := by
  obtain ⟨a,b,y,d⟩ := q.tile m
  obtain ⟨p,c,s⟩ := q.box_data d
  let f := put (put (fun _ => w) 0 w a) 2 b y
  refine ⟨_,p,c,by rwa [inter_eq_left.mpr s],f,rfl,?_,?_⟩
  · change (range (2+2)).image (put _ 2 b y) = _
    rw [put_image,show 2 = 0+2 from rfl,put_image]
    simp [box,pair_comm y b]
  · have h1 := q.full.sub d.left
    have h2 := (in_spare.mp d.bottom).1
    have h3 := flip_pair (q.full.sub d.right)
    have h4 := flip_pair (in_spare.mp d.top).1
    intro e he
    simp only [startFour,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> constructor
    all_goals first | decide | simp [f,put,h1,h2,h3,h4]

theorem attach (l : Layout G P t w H n k) (pos : 0 < n) (lt : k < 12) :
    Layout G P t w (addFour H n) (n+4) (k+4) := by
  obtain ⟨X,p,c,used,f,fw,img,inc⟩ := l
  have wx : w ∈ X := img ▸ (fw ▸ mem_image_of_mem f (mem_range.mpr pos) : w ∈ (range n).image f)
  have no : ¬ verts (spare G P t) ⊆ X := by
    intro h
    rw [inter_eq_right.mpr h,q.spare_size] at used
    omega
  obtain ⟨i,im,ix⟩ := not_subset.mp no
  obtain ⟨a,b,y,tile⟩ := q.tile im
  obtain ⟨bp,_,bs⟩ := q.box_data tile
  have dis := tile.outside p ix
  obtain ⟨x,xe,bridge⟩ := q.access bp ⟨i,by simp [box]⟩ (fun h => disjoint_left.mp dis h wx)
  obtain ⟨a',b',y',d⟩ := q.tile (bs xe)
  obtain ⟨piece,c4,sub⟩ := q.box_data d
  have dis' := (d.outside p (fun h => disjoint_left.mp dis xe h)).symm
  let g := put (put f n x a') (n+2) b' y'
  have same : ∀ j < n, g j = f j := by
    intro j hj
    simp [g,put,hj,show j < n+2 by omega]
  have gw : g 0 = w := (same _ pos).trans fw
  refine ⟨_,p.combine piece,by rw [card_union_of_disjoint dis',c,c4],?_,g,gw,?_,?_⟩
  · rw [union_inter_distrib_right,inter_eq_left.mpr sub,
      card_union_of_disjoint (Disjoint.mono_left inter_subset_left dis'),used,c4]
  · unfold g
    rw [put_image,put_image,img,union_assoc,box,pair_comm b' y']
  · have h1 := q.full.sub d.left
    have h2 := (in_spare.mp d.bottom).1
    have h3 := flip_pair (q.full.sub d.right)
    have h4 := flip_pair (in_spare.mp d.top).1
    have u0 : g n = x := by simp [g,put]
    have u1 : g (n+1) = a' := by simp [g,put]
    have u2 : g (n+2) = b' := by simp [g,put]
    have u3 : g (n+3) = y' := by simp [g,put]
    intro e he
    simp only [addFour,mem_insert] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|old
    all_goals try exact keep_edges (by omega) same inc _ old
    all_goals constructor
    all_goals first | (simp [insert_subset_iff];done) |
      (simp only [image_insert,image_singleton,u0,u1,u2,u3,gw];assumption)

end Rooted
end Extrema
