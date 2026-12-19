import AscendValePoints261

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

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}
open FourCycles Restoration One.Stable Confinement
variable {b : Bool} {x : ℝ}
theorem simple' (h : ¬neutral (model p)) (t : Cross p m x) : deriv (Confinement.delta p.field m) x≠0 := by
  intro hn
  rw [delta_eq t.ray t.zero,sub_eq_zero] at hn
  obtain ⟨G,_,hr⟩ := t.ray.orbit t.zero t.fix
  apply h
  apply (Return.neutral_iff_return _).mpr
  rw [model_field]
  exact ⟨G,_,_,hr,hn⟩

theorem slopes' (t : Stack p m) (hu' : ¬neutral (model p)) (ht : p.field.trace m<0) :
    0<deriv (Confinement.delta p.field m) t.l ∧ deriv (Confinement.delta p.field m) t.c<0 ∧ 0<deriv (Confinement.delta p.field m) t.r := by
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := sink_window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have a : ZeroAt (Confinement.delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (Confinement.delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (Confinement.delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have he := And.intro (simple' hu' t.low) (And.intro (simple' hu' t.mid) (simple' hu' t.high))
  have hf : ∀ x∈Icc L R, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hu x hx).regular t.low.zero).1.sub analyticAt_id
  have hi {x : ℝ} (hx : x∈Icc L R) (hz : Confinement.delta p.field m x=0) := t.all ⟨hu x hx,hz⟩
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true hl
    (fun _ hx => hf _ ⟨hx.1,hx.2.trans a.1.2.le⟩) ⟨hleft.le,a.2.ge⟩
  have hex : x=t.l := by
    rcases hi ⟨hx.1,hx.2.trans a.1.2.le⟩ hzx with hh|hh|hh <;> linarith [hx.2,t.lc,t.cr]
  subst x
  have ha := lt_of_le_of_ne hdx he.1.symm
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.lc
    (fun _ hx => hf _ ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩) ⟨a.2.ge,b.2.le⟩
  have hex : x=t.c := by
    rcases hi ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩ hzx with hh|hh|hh
    · exact (ha.not_ge (hh ▸ hdx)).elim
    · exact hh
    linarith [hx.2,t.cr]
  subst x
  have hb := lt_of_le_of_ne hdx he.2.1
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.cr
    (fun _ hx => hf _ ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩) ⟨b.2.le,c.2.ge⟩
  have hex : x=t.r := by
    rcases hi ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩ hzx with hh|hh|hh
    · linarith [hx.1,t.lc]
    · exact (hb.not_ge (hh ▸ hdx)).elim
    exact hh
  subst x
  exact ⟨ha,hb,lt_of_le_of_ne hdx he.2.2.symm⟩



theorem three_here (hi : Index p) (ha : 0<p.A) (hb : 0≤p.β) (ht : p.field.trace m<0)
    (hm : p.field.eval m=0) (hy : 0<m.2) (hv : side p b)
    (hk : 3≤(p.field.hyperbolicNest m).encard) : Win p := by
  have hs : p.field.hyperbolicNest m⊆p.field.nest m := fun _ h=>h.1
  have h₃ := hk.trans (encard_mono hs)
  have hu := (theorem_1_1 p.field).1 m
  have he := (Set.finite_of_encard_le_coe (k:=3) hu).eq_of_subset_of_encard_le' hs (hu.trans hk)
  obtain ⟨t⟩ := stack hy hm ht.ne h₃
  have hip := hi.sink ha hb t ht
  have hn : ¬neutral (model p) := by
    apply Capture.nonneutral_of_hyperbolic
    rw [model_field]
    intro G hG
    exact (he.symm.subset (strong_orbit hG hm (horiz p) ht.ne (around t hip hG))).2
  obtain ⟨_,hc,hr⟩ := slopes' t hn ht
  obtain ⟨L,R,_,_,hR,_,_,hh⟩ := sink_window t.high ht t.mid.ray.pos t.cr.le
  obtain ⟨y,hh',hy'⟩ := ((after_rise (f:=δ p m) (sub_eq_zero.mpr t.high.fix) hr).and (Ioo_mem_nhdsGT hR)).exists
  obtain ⟨_,_,_,w⟩ := Basin.gain ht hm hy (t.cr.trans hy'.1)
    (fun _ hz=>hh _ ⟨t.mid.ray.pos.trans_le hz.1,hz.2.trans hy'.2.le⟩) hh' (sub_eq_zero.mpr t.mid.fix) hc
  exact side_win hi ha hb hv w

theorem nearby_three (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    ∀ᶠ z : Patch × Sites 3 in 𝓝 (code p,0), z.2∈ordered 3 →target B a z=0 →
      side (form z.1) b → Win (form z.1) := by
  obtain ⟨P,hP⟩ := order_exists h hs
  have hstep : 0<P.c*Hopf.flip (-1) 3 := by simpa [Hopf.flip] using hP
  have hv := Hopf.solved (m:=3) B (point_trace h) (point_zero' h) P hstep zero_lt_one
  have hi := h.toArea.toIndex
  have ht : ContinuousAt (fun z : Patch × Sites 3 => (input a z.1,z.2)) (code p,0) :=
    ((input_reg hi ha).continuousAt.comp_of_eq (show ContinuousAt (fun z : Patch × Sites 3=>z.1) (code p,0) from continuousAt_fst) rfl).prodMk continuousAt_snd
  rw [←input_base ha] at hv
  have hg : 0<(a (code p)).2 := by rw [ha.point];exact h.range.1
  have hh := (params_cont (v:=code p) hi h.range.1).2.1.eventually_mem (Ioi_mem_nhds (h.theta.trans h.toArea.back))
  filter_upwards [ht.eventually hv,continuousAt_fst.eventually (Index.stays (v:=code p) hi),
    continuousAt_fst.snd.fst.eventually_mem (Ioi_mem_nhds h.range.1),continuousAt_fst.eventually hh,
    continuousAt_fst.eventually (ha.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)),
    continuousAt_fst.eventually ha.trueAt] with z hz hi hA hb hy he ho ht hv
  have he' : vel (input a z.1).1 (input a z.1).2=0 := (evalu ..).symm.trans he
  obtain ⟨hs,hu⟩ := hz ho ht
  rw [Hopf.guide_self he'] at hs hu
  simp only [input,model_field] at hs hu
  have hn : (form z.1).field.trace (a z.1)<0 := by rw [trace];simpa using hs.2
  apply three_here hi hA hb.le hn he hy hv
  exact hu.trans (encard_mono (fun _ h=>h.1))

end Chambers.Ascend.Basin.Vale
