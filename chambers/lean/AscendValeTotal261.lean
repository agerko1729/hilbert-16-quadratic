import AscendValeJoint261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open ChamberWeakBound (label)
variable {f : Coeff} {b : Bool} {q : Params}

def Total (f : Coeff) (b : Bool) (x : Plane) :=
  (∀ u,Gate f b u → angle u=x → Tight u) ∧ (∀ u, Selected f b u → angle u=x → Fold f b u)

theorem Total.find (h : Total f b (angle p)) (hv : Gate f b p) (ht : Contact p) :
    ∃ q,Fold f b q ∧ angle q=angle p ∧ tag q≤tag p := by
  obtain ⟨q,hq,hh,hv⟩ := select hv ht h.1
  exact ⟨q,h.2 _ hq hh,hh,hv⟩

def Free (f : Coeff) (b : Bool) (p : Params) :=
  Gate f b p ∧ side p b ∧ Breach p (vertex p) ∧ 0<Shelf.grade p

theorem Fold.lower (h : Fold f b p) (hi : b=false ∨ SimpleZeros (model p)) :
    ∃ q, Free f b q ∧ angle q=angle p ∧ tag q<tag p := by
  have hg := h.contact.grows h.1.toMark
  obtain ⟨i,hh,hv,he⟩ := h.1.seats_down hg
  obtain ⟨s,hu,ht⟩ := ((h.freed hh he).and (descends h.1.toMark (hv hi) hg)).exists
  exact ⟨_,hu,rfl,ht⟩

theorem Fold.room (h : Fold f b p) {W : ℝ} (hw : tag p≤W)
    (he : ¬SimpleZeros (model p) → tag p<W) :
    ∃ q, Free f b q ∧ angle q=angle p ∧ tag q<W := by
  by_cases hs : SimpleZeros (model p)
  · obtain ⟨q,hq,hh,hv⟩ := h.lower (.inr hs)
    exact ⟨q,hq,hh,hv.trans_le hw⟩
  have hg := h.contact.grows h.1.toMark
  obtain ⟨i,hh,_,hj⟩ := h.1.seats_down hg
  have hv := (tag_cont h.1.toMark.toArea).eventually_mem (Iio_mem_nhds (he hs))
  have ht : ContinuousAt (fun s : ℝ => forward (-wind p i) (code p) s) 0 :=
    (forward_reg _ _).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  rw [←start (-wind p i) (code p)] at hv
  obtain ⟨s,hu,hv⟩ := ((h.freed hh hj).and ((ht.eventually hv).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,hu,rfl,hv⟩

def Landing (f : Coeff) (b : Bool) := ∃ p,Gate f b p ∧ Septic p

theorem Total.bottom (h : Total f b (angle p)) (hp : Fold f b p)
    (hfree : ∀ u, Fold f b u → angle u=angle p → b=false ∨ SimpleZeros (model u)) : Landing f b := by
  let g := Board.one hp.1.toMark
  let S := tiles f b {angle p} (label p)
  have hu : code p∈S := ⟨⟨rfl,hp.1,(value hp.1.toMark).le⟩,hp⟩
  have hc : ContinuousOn (fun u => tag (form u)) (closure S) :=
    fun _ hx => (tag_cont (g.touch hx).1.2.1.toMark.toArea).continuousWithinAt
  obtain ⟨x,hx,hm⟩ := g.tiled.exists_isMinOn ⟨_,subset_closure hu⟩ hc
  obtain ⟨⟨he,hg,hw⟩,ht⟩ := g.touch hx
  rcases ht.classify hg (h.1 _ hg he) with hh|hh
  swap;exact ⟨_,hg,hh⟩
  obtain ⟨q,hq,hidx,hv⟩ := hh.lower (hfree _ hh he)
  have ha : angle q=angle p := hidx.trans he
  have hh : Total f b (angle q) := ha.symm ▸ h
  obtain ⟨v,hv',he',ht⟩ := hh.find hq.1 (hq.1.contact (hh.1 _ hq.1 rfl) hq.2.2.2)
  have hd := ht.trans_lt hv
  have hi : code v∈S := ⟨⟨he'.trans ha,hv'.1,hd.le.trans hw⟩,hv'⟩
  exact (hd.not_ge (hm (subset_closure hi))).elim

end Chambers.Ascend.Basin.Vale
