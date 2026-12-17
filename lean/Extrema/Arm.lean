import Extrema.Insert

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {u v w : V}

theorem fresh_disj (h : u ∉ verts G) {e : Finset V} (he : e ∈ G) : u ∉ e :=
  fun hu => h (mem_verts.mpr ⟨_,he,hu⟩)

theorem fresh_pair (h : u ∉ verts G) (v : V) : ({u,v} : Finset V) ∉ G :=
  fun H => fresh_disj h H (by simp)

theorem isolated (hu : u ∉ verts G) (hv : v ∉ verts G) :
    (family (insert {u,v} G)).card = (family G).card ∧
    total (insert {u,v} G) = total G + (family G).card := by
  have empty : missFam G {u,v} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro M h
    obtain ⟨m,f,hf,x,hx,xf⟩ := mem_filter.mp h
    have fg := (mem_family.mp m).1 hf
    rcases (show x = u ∨ x = v by simpa using hx) with rfl|rfl
    · exact fresh_disj hu fg xf
    · exact fresh_disj hv fg xf
  have same : cut G {u,v} = G := by
    apply filter_true_of_mem
    intro f hf
    simp [fresh_disj hu hf, fresh_disj hv hf]
  have h := adjoin_stats (by simp : ({u,v} : Finset V).Nonempty) (fresh_pair hu v)
  simpa [same,empty] using h

/-- Add a two-edge arm at w with two new vertices u,v. -/
def arm (G : Graph V) (w u v : V) := insert ({u,w} : Finset V) (insert {u,v} G)

theorem cut_arm (uw : u ≠ w) (vw : v ≠ w) :
    cut (arm G w u v) {w} = insert {u,v} (cut G {w}) := by
  ext e
  simp [cut,arm]
  grind

theorem arm_stats (hu : u ∉ verts G) (hv : v ∉ verts G)
    (uw : u ≠ w) (vw : v ≠ w) :
    (family (arm G w u v)).card = (family G).card + (family (cut G {w})).card ∧
    total (arm G w u v) = total G + (family G).card +
      (total (cut G {w}) + (family (cut G {w})).card) ∧
    (family (cut (arm G w u v) {w})).card = (family (cut G {w})).card ∧
    total (cut (arm G w u v) {w}) = total (cut G {w}) + (family (cut G {w})).card := by
  have keep : missFam (insert {u,v} G) {u,w} = family (insert {u,v} G) := by
    apply filter_true_of_mem
    intro M hM
    have hm := mem_family.mp hM
    obtain ⟨f,hf,z,hz,zf⟩ := hm.2.2 _ (mem_insert_self _ _)
    rcases mem_insert.mp (hm.1 hf) with rfl|fg
    · exact ⟨_,hf,u,by simp,by simp⟩
    · simp at hz
      grind [fresh_disj]
  have eq : cut (insert {u,v} G) {u,w} = cut G {w} := by
    ext f
    simp [cut]
    grind [fresh_disj]
  have nw : ({u,w} : Finset V) ∉ insert {u,v} G := by
    intro h
    have he := (mem_insert.mp h).resolve_right (fresh_pair hu w)
    have hw : w ∈ ({u,v} : Finset V) := by rw [← he];simp
    simp [uw.symm,vw.symm] at hw
  have h := adjoin_stats (by simp : ({u,w} : Finset V).Nonempty) nw
  rw [keep,eq,(isolated hu hv).1] at h
  change _ ∧ total _ = total (insert {u,v} G) + _ at h
  rw [(isolated hu hv).2] at h
  have subset := verts_mono (show cut G {w} ⊆ G from filter_subset _ _)
  rw [cut_arm uw vw]
  exact ⟨h.1,h.2,isolated (fun hh => hu (subset hh)) (fun hh => hv (subset hh))⟩

end Extrema
