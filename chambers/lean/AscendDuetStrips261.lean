import AscendDuetPalette261
import AscendDuetTraceLimit261

/-! All pairs incident to a strict dual septic lie in one
    coefficient chamber. Occupation is impossible on the low
    strip, tested at the one-half index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (Rail model)
open Shelf (Site)
variable {x y : U} {p r : Params} {v : Site} {u z : Plane}

theorem Tipped.touch (h : Tipped x p) (hp : LargerSide p) (ha : Place p (endA p)) : Touch x (tip p) := by
  obtain ⟨b,hb,hv⟩ := h
  have hc := (trim hp ha hb hv).2
  have ht : Continuous (ridge p (endA p)) := by unfold ridge;fun_prop
  apply isClosed_closure.mem_of_tendsto ((ht.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  exact (hc _ (Ioo_subset_Ioc_self ht)).1

theorem Contact.transfer (h : Contact x v) (hg : JoinedIn U y.val x.val) : Contact y v := by
  have he : nearChamber x ⊆ nearChamber y := fun _ hw=>⟨hw.1,hg.trans hw.2⟩
  exact ⟨closure_mono he h.1,h.2⟩

def Occurs (x : U) (z : Plane) := Tipped x (palette z)

theorem Occurs.near (h : Occurs x z) (hz : z∈area) : ∀ᶠw in 𝓝 z,Occurs x w := by
  obtain ⟨d,hd,hc⟩ := h
  exact ((series_cont hz d).eventually hc.persists).mono fun _ hh=>⟨d,hd,hh rfl⟩

theorem Occurs.keeps (hz : z∈area) (hc : ¬Bautin.wall z.2 z.1) (hn : ¬Occurs x z) :
    ∀ᶠw in 𝓝 z,w∈area → ¬Occurs x w := by
  by_cases ht : Touch x (series z 0)
  swap
  · filter_upwards [(series_cont hz 0).eventually (isClosed_closure.isOpen_compl.mem_nhds ht)] with w hh hw hr
    exact hh (Tipped.touch hr (palette_side hw) (palette_end hw))
  let h := (ridge_zone (palette_side hz) (palette_end hz) (b:=0) le_rfl).flat
  have hcarry := ht.present h (mt (wall_eq hz).mpr hc)
  obtain ⟨y,hy⟩ := Tipped.born hcarry (palette_side hz) (palette_end hz)
  filter_upwards [Occurs.near hy hz] with w hh hw hr
  have he := Tipped.same hr hh (palette_side hw) (palette_end hw)
  obtain ⟨d,hd,hv⟩ := hy
  exact hn ⟨d,hd,hv.transfer he⟩

theorem strip_area {i : Rail} (hi : i≠.high) (h : z∈i.strip) : z∈area := by
  cases i
  · exact (hi rfl).elim
  all_goals exact ⟨h.1,h.2.1⟩
theorem strip_free {i : Rail} (h : z∈i.strip) : ¬Bautin.wall z.2 z.1 :=
  h.2.2 _ ⟨min_le_left _ _,le_max_left _ _⟩

theorem Occurs.along (h : Occurs x z) {i : Rail} (hi : i≠.high) (hz : z∈i.strip) (hu : u∈i.strip) :
    Occurs x u := by
  let F := fun z : i.strip => Occurs x z.val
  have hp : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    by_cases hz : F z
    · filter_upwards [continuousAt_subtype_val.eventually (Occurs.near hz (strip_area hi z.2))] with y hy
      exact propext (iff_of_true hy hz)
    filter_upwards [continuousAt_subtype_val.eventually (Occurs.keeps (strip_area hi z.2) (strip_free z.2) hz)] with y hy
    exact propext (iff_of_false (hy (strip_area hi y.2)) hz)
  let _ := isPreconnected_iff_preconnectedSpace.mp i.joined.isConnected.2
  have he := hp.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨z,hz⟩:i.strip)) (mem_univ (⟨u,hu⟩:i.strip))
  exact he.mp h

theorem Occurs.strict (h : Occurs x z) (hz : z∈area) : ¬Bautin.wall z.2 z.1 ∧ 2/3<z.1 := by
  let k := (ridge_zone (palette_side hz) (palette_end hz) (b:=0) le_rfl).flat
  have hc := Tipped.occupied h (palette_side hz) (palette_end hz)
  obtain ⟨b,hb⟩ := k.bank hc
  refine ⟨mt (wall_eq hz).mp (hb.safe hc),?_⟩
  have he := tip_zero (palette_end hz)
  exact grade_high hb k.focus ((Shelf.grade_eq k.focus).symm.trans he).ge

theorem Occurs.far (h : Occurs x z) (hz : z∈area) : z∈Rail.far.strip := by
  obtain ⟨i,hi⟩ := Rail.cover hz.1 hz.2.1 hz.2.2.ne (h.strict hz).1
  cases i
  · exact (hz.2.2.not_gt hi.2.1).elim
  · have he := Rail.low.along hi.2.1
    have hv := (h.along (by decide) hi he).strict (strip_area (by decide) he)
    norm_num [Rail.start] at hv
  exact hi

theorem Tipped.far (h : Tipped x p) (hp : LargerSide p) (hq : 1/3<p.q) :
    Occurs x (tag p) ∧ tag p∈Rail.far.strip := by
  obtain ⟨d,hd,hv⟩ := h
  have hz : Occurs x (tag p) := ⟨d,hd,(show Contact x (series (tag p) d) by rwa [series_tag hp])⟩
  exact ⟨hz,hz.far (tag_mem hp hq)⟩

def Reached (x : U) := ∃p,LargerSide p ∧ 1/3<p.q ∧ Tipped x p

theorem Reached.equal (h : Reached x) (k : Reached y) : JoinedIn U x.val y.val := by
  obtain ⟨p,hp,hq,h⟩ := h
  obtain ⟨r,hr,hs,k⟩ := k
  obtain ⟨hx,ha⟩ := h.far hp hq
  obtain ⟨hy,hb⟩ := k.far hr hs
  have hc := tag_mem hp hq
  exact Tipped.same hx (hy.along (by decide) hb ha) (palette_side hc) (palette_end hc)

theorem Contact.tip (h : Contact x v) (hs : 0<Shelf.grade (param v)) : Reached x := by
  obtain ⟨b,hb⟩ := h.2.bed
  have hq := grade_high hb h.2.focus ((Shelf.grade_eq h.2.focus).symm.trans_ge hs.le)
  exact ⟨_,hb.region,lt_trans (by norm_num) hq,h.positive hs⟩

end Chambers.Ascend.Duets
