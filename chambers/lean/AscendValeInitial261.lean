import AscendValeProceed261
import AscendValeRaise261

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

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

open Peak (tail tail_le)
open FourCycles Saddle Restoration Confinement One.Stable
variable {E : ℝ}

def freight (h : Peak p E) : Parcel where
  chart := h.chart
  src := h.src
  range := h.range
  v := fun n=>fit p (h.v n)
  a := h.a
  fields := tendsto_const_nhds.prodMk_nhds h.fields
  marks := h.marks
  members := fun n=>(h.members n).2.2.1.target_mem
  nests := h.nests
  sink := h.sink

theorem initial (h : Win p) :
    (∃ b q,Gate (model p) b q ∧ angle q=angle p) ∨
    ∃ u : Peak p (footing p),u.chart.field.trace u.src<0 ∧ Nonempty u.Hold := by
  obtain ⟨hu,ha,m,ht,⟨t⟩⟩ := h
  obtain ⟨u⟩ := minimize (E:=footing p) (ha.toIndex.sink ha.pos (ha.theta.trans ha.back).le t ht) t ht hu (min_le_left _ _)
  rcases u.tr_le.eq_or_lt with he|he
  · obtain ⟨_,hm⟩ := u.range.at_vertex u.zero u.upper he
    obtain ⟨b,hb⟩ := dock_of (f:=model p) (freight u) hm fun n =>
      ⟨(u.members n).2.2.1,(u.members n).2.2.1.target_mem,(u.members n).2.2.2⟩
    exact .inl ⟨b,u.chart,hb,rfl⟩
  obtain ⟨φ,hφ,c,hc,hl⟩ := index_tight u.range.toIndex (freight u) rfl
  have hv := hc.resolve_left (fun hh=>he.ne hh.2)
  exact .inr ⟨u.subseq φ hφ,he,⟨⟨c,hv,hl⟩⟩⟩

theorem held_down {h : Peak p (footing p)} (u : h.Hold) (hs : h.chart.field.trace h.src<0) :
    ∃ J,Down h.chart h.src u.c J := by
  have ht := u.valid
  have hd := disk_return ht.periodic ht.surrounds ht.zero (horiz _) ht.ray.pos ht.launch_mem
  obtain ⟨L,R,hL,hl,hr,_,_,hw⟩ := sink_window ht hs ht.ray.pos le_rfl
  have hu : ∀ᶠ s in 𝓝[>] u.c,HasRay h.chart.field h.src s ∧ δ h.chart h.src s<0 := by
    filter_upwards [Ioo_mem_nhdsGT hr,
      ((isolated (enclosed_good ht.surrounds ht.zero) hs.ne ht.ray.pos hd).filter_mono (nhdsGT_le_nhdsNE _))]
      with s hv he
    refine ⟨hw _ ⟨ht.ray.pos.trans hv.1,hv.2.le⟩,(u.restricted ?_ ?_ (all_supported _) hs hl hv.1 ?_).lt_of_ne he⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    exact fun x hx=>hw x ⟨hL.trans_le hx.1,hx.2.trans hv.2.le⟩
  obtain ⟨J,_,hJ⟩ := down_range ht.ray.pos.le hr hd hu
  exact ⟨J,hJ⟩

theorem Pin.peak {h : Peak p E} (ha : Pin h.chart h.src a) :
    ∀ᶠ n in tail,a (code (fit p (h.v n)))=h.a n := by
  have ht := (freight h).fields.prodMk_nhds h.marks
  filter_upwards [(ht.mono_left tail_le).eventually ha.only] with n hn using hn (h.nests n).low.zero

theorem held_top {h : Peak p E} (u : h.Hold) (hJ : Down h.chart h.src u.c J) :
    ∀ᶠ n in tail,J<(h.nests n).r := by
  have hd := hJ.2.1
  let L := u.c/2
  have hL : 0<L := half_pos u.valid.ray.pos
  have hl : L<u.c := half_lt_self u.valid.ray.pos
  have hw (t : ℝ) (ht : t∈Icc L J) := hd.2.1 _ ⟨hL.trans_le ht.1,ht.2⟩
  have he := (relay (q:=fun n=>fit p (h.v n)) h.tail_lands h.zero (hw J ⟨(hl.trans hJ.1).le,le_rfl⟩)
    tendsto_const_nhds).1
  filter_upwards [hold_band (q:=fun n=>fit p (h.v n)) h.tail_lands h.zero hw,he.eventually (Iio_mem_nhds hd.2.2),
    u.cc.eventually (Ioi_mem_nhds hl)] with n hr hd hl
  let t:=h.nests n
  rcases lt_trichotomy J t.r with hv|hv|hv
  · exact hv
  · exact (hd.ne (hv.symm ▸ sub_eq_zero.mpr t.high.fix)).elim
  exact (hd.not_ge (outside t (h.members n).2.2.1.target_mem (h.sink n) hv
    (fun x hx=>hr _ ⟨(hl.trans t.cr).le.trans hx.1,hx.2⟩)).le).elim

theorem get_side (h : Area p) (hs : SimpleZeros (model p)) : ∃b,side p b := by
    rcases h.ne.lt_or_gt with hq|hq
    · refine ⟨false,0,⟨le_rfl,zero_le_one⟩,?_⟩
      have hp := h.pos
      have hk := h.t_pos
      simp only [well,zero_pow (by decide : 4≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
        mul_zero,sub_zero,zero_add,FourCycles.Confinement.c₂]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (sq_pos_of_pos hp)) (sq_pos_of_pos hk)
    exact h.choose_side hq hs

theorem held_seat (h : Peak p E) : ∃ b i,i∈Ioo (0:ℝ) 1 ∧ Seat h.chart b (raise i) ∧
    ∀ᶠ n in tail,side (fit p (h.v n)) b := by
  have hp : ∀ᶠ n in tail,side (fit p (h.v n)) true ∨ side (fit p (h.v n)) false := by
    apply Eventually.of_forall
    intro n
    obtain ⟨b,hb⟩ := pick_side ⟨(h.members n).2.2.1.target_mem,(h.members n).2.2.2⟩
    cases b
    · exact .inr hb
    exact .inl hb
  by_cases hs : SimpleZeros (model h.chart)
  · obtain ⟨b,hb⟩ := get_side h.range hs
    exact ⟨b,1/2,by norm_num,.inl hb,
      ((freight h).fields.mono_left tail_le).eventually (side_cont h.range.toIndex hb)⟩
  obtain ⟨v,c⟩ := h.range.crash h.zero h.upper h.positive hs
  have hr (b : Bool) : ∃ i∈Ioo (0:ℝ) 1,Seat h.chart b (raise i) := by
    obtain ⟨i,hi,hv⟩ := Crash.choose_raise c b
    exact ⟨i,hi,.inr ⟨v,c,hv⟩⟩
  rcases tail.eventually_or.mp hp with hp|hp
  · obtain ⟨i,hi,hh⟩ := hr true
    exact ⟨true,i,hi,hh,hp⟩
  obtain ⟨i,hi,hh⟩ := hr false
  exact ⟨false,i,hi,hh,hp⟩

end Chambers.Ascend.Basin.Vale
