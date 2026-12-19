import AscendValeFold261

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

open Peak (tail tail_le)
open FourCycles Confinement One.Stable
variable {f : Coeff} {b : Bool} {L R : ℝ}
theorem top_le (t : Stack p m) (hf : model p∈U) (ht : p.field.trace m<0)
    (hR : t.c<R) (hh : ∀ s∈Icc t.c R,HasRay p.field m s) (hr : 0≤δ p m R) : t.r≤R := by
  have he : δ p m t.c=0 := sub_eq_zero.mpr t.mid.fix
  obtain ⟨r,hr',he,hd⟩ := find_cross true (f:=δ p m) hR
    (fun x hx => ((hh x hx).regular t.mid.zero).1.sub analyticAt_id) ⟨he.le,hr⟩
  rcases t.all ⟨hh r hr',he⟩ with h|h|h
  · exact (t.lc.not_ge (h ▸ hr'.1)).elim
  · rw [h] at hd
    exact ((slopes t hf ht).2.1.not_ge hd).elim
  exact h ▸ hr'.2

theorem Harbor.summit (u : Harbor f b p) (h : Mark p) (hg : 0<Shelf.grade p)
    (hc : Cross p (vertex p) u.c) (hz : deriv (δ p (vertex p)) u.c=0) :
    Tendsto (fun n => (u.nests n).r) tail (𝓝 u.c) := by
  obtain ⟨L,R,w⟩ := cover_fold h hg hc hz
  have ht := u.toFleet.toParcel.tail_lands
  rw [u.here,u.atV] at ht
  have hh := hold_band ht h.zero w.span
  have hp := right_pos (f:=δ p (vertex p)) ((hc.ray.regular hc.zero).1.sub analyticAt_id)
    (sub_eq_zero.mpr hc.fix) hz (curve_positive h hg hc hz)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [u.paths.eventually (Ioi_mem_nhds ha)] with n hn using hn.trans (u.nests n).cr
  intro a ha
  obtain ⟨v,hv,hb,hb'⟩ := (hp.and (Ioo_mem_nhdsGT (lt_min ha w.between.2))).exists
  have hi := (lt_min_iff.mp hb')
  have hk := (relay ht h.zero (w.span v ⟨(w.between.1.trans hb).le,hi.2.le⟩) tendsto_const_nhds).1
  filter_upwards [hh,hk.eventually (Ioi_mem_nhds hv),u.paths.eventually (Ioo_mem_nhds w.between.1 hb)] with n hh hk he
  apply lt_of_le_of_lt _ hi.1
  exact top_le (u.nests n) (u.members n) (u.sink n) he.2
    (fun x hx => hh x ⟨he.1.le.trans hx.1,hx.2.trans hi.2.le⟩) hk.le

def widths (f : Coeff) (b : Bool) : Set (Patch × ℝ) :=
  {v | v.1∈dock f b ∧ ∃ m, (form v.1).field.trace m<0 ∧ ∃ t : Stack (form v.1) m,t.r-t.c=v.2}

def Touch (f : Coeff) (b : Bool) (p : Params) := (code p,(0:ℝ))∈closure (widths f b)

theorem Fold.touched (h : Fold f b p) : Touch f b p := by
  obtain ⟨u,hc,hz⟩ := h.2
  have ht := u.fields.mono_left tail_le
  rw [u.here] at ht
  have hg := u.summit h.1.toMark (h.contact.grows h.1.toMark) hc hz
  have hl := hg.sub u.paths
  rw [sub_self] at hl
  exact mem_closure_of_tendsto (ht.prodMk_nhds hl)
    (Eventually.of_forall fun n => ⟨u.docked n,_,u.sink n,u.nests n,rfl⟩)

end Chambers.Ascend.Basin.Vale
