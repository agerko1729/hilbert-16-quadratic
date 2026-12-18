import DuplexPortCurve261

/-! Maximal continuation of an external pulse along a fixed
generic integral curve reaches a weak mark whose second
focal quantity is positive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Ascend (fit sheet score)
open Two (Bay model)
variable {p : Params} {u x t : ℝ}

theorem usable_open (h : Wall p) (hv : Ready p) :
    ∀ᶠ z in 𝓝 (p.A,p.e),Wall (sheet p z) ∧ Ready (sheet p z) := by
  have hc : Continuous (fun z => model (sheet p z)) := (Ascend.fit_cont p).comp (Ascend.lift_continuous p)
  have ht := hc.tendsto (p.A,p.e)
  rw [h.focus.sheet_eq] at ht
  obtain ⟨b,_,_,hh⟩ := h.outline.near
  filter_upwards [ht.eventually hh,ht.eventually (eventually_eventually_nhds.mpr hv),
    continuousAt_fst.eventually_mem (Ioi_mem_nhds h.bay.A)] with z ha hb hp
  exact ⟨(ha _ (sheet_bay h.bay hp) rfl).wall (sheet_root h.bay hp),hb⟩

def active (p : Params) (u : ℝ) := {x | p.A≤x ∧ Wall (train p u x) ∧ Pulse (train p u x) ∧
    score (train p u x)<0 ∧ JoinedIn surface (model p) (model (train p u x))}

theorem continuous_train (h : Bay p) (u : ℝ) : Continuous (fun x => model (train p u x)) :=
  (Ascend.fit_cont p).comp (track_cont h u)
theorem track_pair (h : Bay p) (u : ℝ) : Continuous (fun x => (x,along p u x)) :=
  continuous_id.prodMk (track_cont h u).snd.fst

theorem active_advances (h : Bay p) (hx : x∈active p u) : ∃y∈active p u,x<y := by
  obtain ⟨ha,hg,hp,hn,hj⟩ := hx
  have hc := (track_pair h u).tendsto x
  have hh := hc.eventually (pulse_open hg hp)
  have hv := ((track_cont h u).tendsto x).eventually
    ((Ascend.score_cont p (track p u x) (h.A.trans_le ha)).eventually_mem (Iio_mem_nhds hn))
  obtain ⟨a,b,hx,hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hh.and hv)
  obtain ⟨y,hxy,hy⟩ := exists_between hx.2
  have hf (z : ℝ) (hz : z∈Icc x y) : Wall (train p u z) ∧ Pulse (train p u z) ∧ score (train p u z)<0 := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hl ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy⟩
    exact ⟨h₁,h₂,h₃⟩
  have h₁ := hf y (right_mem_Icc.mpr hxy.le)
  refine ⟨y,⟨ha.trans hxy.le,h₁.1,h₁.2.1,h₁.2.2,hj.trans ?_⟩,hxy⟩
  exact line hxy.le (continuous_train h u).continuousOn
    (fun z hz => ⟨(hf z hz).1,(hf z hz).1.pulse (hf z hz).2.1⟩)

theorem active_bound : active p u⊆Icc p.A (roof p) := by
  rintro x ⟨hx,hg,hp,_⟩
  obtain ⟨b,hb⟩ := hg.box hp
  exact ⟨hx,hb.radius.trans_eq (roof_eq hg.bay)⟩

theorem active_tip (h : Bay p) (ha : t∈closure (active p u))
    (ht : ∀x∈active p u,x≤t) (hh : Wall (train p u t)) (hv : Ready (train p u t)) :
    JoinedIn surface (model p) (model (train p u t)) := by
  have hc := ((track_pair h u).tendsto t).eventually (usable_open hh hv)
  obtain ⟨a,b,hx,hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  obtain ⟨x,hx',hu⟩ := mem_closure_iff.mp ha (Ioo a b) isOpen_Ioo hx
  apply hu.2.2.2.2.trans
  exact line (ht x hu) (continuous_train h u).continuousOn
    (fun y hy => hl ⟨hx'.1.trans_le hy.1,hy.2.trans_lt hx.2⟩)

theorem cloud_tip (h : Bay p) (ha : t∈closure (active p u)) : track p u t∈closure (cloud p) :=
  closure_minimal (show active p u⊆(track p u) ⁻¹' closure (cloud p) from
    fun _ hv => enters hv.2.1 hv.2.2.1 hv.1)
    (isClosed_closure.preimage (track_cont h u)) ha

theorem south_tip (ha : t∈closure (active p u)) (ht : ∀x∈active p u,x<t) :
    (t,0)∈closure {v : Plane | v.1<t ∧ v.2<0 ∧ Alive (fit (train p u t) (offset (track p u v.1) v.2))} := by
  let S := {v : Plane | v.1<t ∧ v.2<0 ∧ Alive (fit (train p u t) (offset (track p u v.1) v.2))}
  have hh : active p u⊆(fun x => (x,0)) ⁻¹' closure S := by
    intro x hx
    have hv := hx.2.1.south (hx.2.1.pulse hx.2.2.1)
    have hc : Continuous (fun s : ℝ => (x,s)) := by fun_prop
    apply mem_closure_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Iio 0)))
    filter_upwards [hv,self_mem_nhdsWithin] with s hs hn
    exact ⟨ht x hx,hn,hs⟩
  exact closure_minimal hh (isClosed_closure.preimage (by fun_prop)) ha

theorem leaves (h : Wall p) (hv : Pulse p) (hs : (active p u).Nonempty) (hu : score (train p u (roof p))≠0) :
    ∃a, Wall a ∧ Ready a ∧ 0≤score a ∧ JoinedIn surface (model p) (model a) := by
  have hc := closure_minimal (active_bound (p:=p) (u:=u)) isClosed_Icc
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hc).exists_isMaxOn
    (hs.mono subset_closure) continuous_id.continuousOn
  have hlt (x : ℝ) (hx : x∈active p u) : x<t := by
    obtain ⟨y,hy,hxy⟩ := active_advances h.bay hx
    exact hxy.trans_le (hmax (subset_closure hy))
  have hle := fun x hx => (hlt x hx).le
  have hy := h.bay.A.trans_le (hc ht).1
  obtain ⟨B,hB⟩ := h.box hv
  have hg := flow_pos h.bay hB.large (hc ht).2
  obtain ⟨hw,_⟩ := envelope h.bay hB (cloud_tip h.bay ht) (sheet_root h.bay (z:=(t,along p u t)) hy)
  change Wall (train p u t) at hw
  rcases lt_trichotomy (score (train p u t)) 0 with hn|hn|hn
  · have hf := hw.lt.mpr hn
    have hd : 0<(train p u t).direction.A := by
      change 0< -(p.k*t-1-p.q)/(1+t)
      unfold flow at hg
      exact div_pos (by linarith only [hg]) (add_pos zero_lt_one hy)
    have hp := hw.progress hf (f:=track p u) (t:=t) rfl (track_reg hg) (track_flow h.bay hy hg)
      (hw.forward hf hd) (south_tip ht hlt)
    exact (lt_irrefl t (hlt t ⟨(hc ht).1,hw,hp,hn,active_tip h.bay ht hle hw (hw.pulse hp)⟩)).elim
  · have he : t<roof p := (hc ht).2.lt_of_ne (fun he => hu (he ▸ hn))
    have hr := hw.before hn he
    exact ⟨_,hw,hr,hn.ge,active_tip h.bay ht hle hw hr⟩
  have hr := hw.first (hw.gt.mpr hn)
  exact ⟨_,hw,hr,hn.le,active_tip h.bay ht hle hw hr⟩
end Chambers.Fence.Port