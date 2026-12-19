import KeelSplit261

/-! When two directions are needed only
    the frequent side of a labelled
    partition need support the path. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Part
variable {d:Site} {P:Site→Prop}
def Holds (P:Site→Prop) (f:Coeff) (v:Site):=∃ᶠ w in 𝓝 v,w.1=v.1 ∧ Label f w ∧ P w
def Shield (P:Site→Prop) (f:Coeff) (a:Site→Plane) (v d:Site):=∀ᶠ z:Site×ℝ in 𝓝 (v,0),
    (Label f z.1 ∧ P z.1) → 0<z.2 → Peak (line d z) a → Frame (line d z) a → F (line d z)∈U
structure Safety (P:Site→Prop) (f:Coeff) (a:Site→Plane) (v d:Site):Prop where
  margin:Margin v d
  wet:Frees v d
  room:Room v
  clear:Clears v d
  shield:Shield P f a v d

theorem Safety.forward (h:Safety P f a v d) (k:Peak v a) (ha:2<v.2.1) (hf:Blocked f):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ w in 𝓝 v, (Label f w ∧ P w) → Label f (line d (w,t)):=by
  have hg:=line_move v d
  have ht:∀ᶠ z:Site×ℝ in 𝓝 (v,0),ContinuousAt (F ∘ line d) z ∧
      ((Label f z.1 ∧ P z.1) → 0<z.2 → Initial (line d z) ∧ F (line d z)∈U):=by
    filter_upwards [hg.reg.eventually_analyticAt,hg.start.eventually (range_near k.well.mode),
      hg.start.eventually (Shoal.environment k),hg.start.eventually (continuousAt_snd.fst.eventually_const_lt ha),
      h.margin.active k,h.wet,h.clear.safe k hf,h.shield,hg.start.eventually (h.room.near k.well)] with z hc hr hk ha hm hd hi hs hL
    refine ⟨(works hr.2.2.1).comp hc.continuousAt,fun hl ht=>?_⟩
    have hh:=hd (hl.1.1.wet.damp hl.1.1.well) ht
    have he:=hm hl.1.1 ht
    have hv:=hk he.le
    have hn:Initial (line d z):=⟨⟨hv.well,hv.excess,ha,hh,hL.1,hL.2⟩,he⟩
    exact ⟨hn,hs hl ht hv ⟨hv,hh,he,hi hl.1 ht hn⟩⟩
  obtain ⟨T,hT,hp⟩:=Shoal.travel (P:={w |Label f w ∧ P w}) hg (ht.mono fun _ h=>
    ⟨h.1,fun hw ht=>⟨(h.2 hw ht).1.place,(h.2 hw ht).2⟩⟩)
  obtain ⟨R,hR,hr⟩:=Ascend.Motion.duration ht
  filter_upwards [Ioo_mem_nhdsGT hT,Ioo_mem_nhdsGT hR] with t ht hs
  filter_upwards [hp,hr] with w hp hr hw
  exact ⟨((hr t ⟨ht.1.le,hs.2.le⟩).2 hw ht.1).1,hw.1.2.trans (hp hw hw.1.2.target_mem _ ⟨ht.1,ht.2.le⟩).2⟩
def Leaks (P:Site→Prop) (f:Coeff) (a:Site→Plane) (d:Site) (w:Node×ℝ):=
  (Label f w.1.2 ∧ P w.1.2) ∧ 0<w.2 ∧ Unit a (line d (w.1.2,w.2)) w.1.1
def Shut (P:Site→Prop) (f:Coeff) (a:Site→Plane) (v d:Site) (x:ℝ):=∀ᶠ z in 𝓝 ((x,v),0),¬Leaks P f a d z
theorem guarded (k:Peak v a)
    (h:∀ x, ((x=0 ∧ (decode v).α=0 ∧ valueS v=0) ∨ Unit a v x) → Shut P f a v d x):
    Shield P f a v d:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  by_contra hn
  have hu:∀ᶠ z in (p:Filter (Site×ℝ)),∃ x,Peak (line d z) a ∧ Leaks P f a d ((x,z.1),z.2):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    obtain ⟨hh,ht,hk,hg,hu⟩:=hz
    obtain ⟨x,hx⟩:=hg.danger hu
    exact ⟨x,hk,hh,ht,hx⟩
  obtain ⟨r,hr⟩:=hu.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hh⟩:=border k ((line_move v d).start.mono_left hl) (hr.mono fun _ h=>⟨h.1,h.2.2.2⟩)
  have ht: Tendsto (fun z:Site×ℝ=>((r z,z.1),z.2)) p (𝓝 ((x,v),0)):=
    (hx.prodMk_nhds hi.fst_nhds).prodMk_nhds hi.snd_nhds
  obtain ⟨z,hz,he⟩:=(hr.and (ht.eventually (h x hh))).exists
  exact he hz.2
theorem Holds.approach (h:Holds P f v) (hf:Blocked f) (hd:Safety P f a v d) (k:Peak v a) (ha:2<v.2.1):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Settle f (line d (v,t)):=by
  filter_upwards [hd.forward k ha hf] with t ht
  have hc:Continuous (fun w:Site=>line d (w,t)):=by unfold line;fun_prop
  apply (hc.tendsto v).frequently
  refine (h.and_eventually ht).mono ?_
  rintro w ⟨⟨hw,hj⟩,he⟩
  exact ⟨by simp [line,hw],he hj⟩


end Part
end Chambers.Sct.Jump.Shoal.Keel